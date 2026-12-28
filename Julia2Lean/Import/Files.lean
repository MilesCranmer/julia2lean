import Lake.Toml.Load
import Lean.Elab.Command
import Lean.Util.Path

/-!
# Files and processes for `import_julia`

The folder `Julia_NAME_KEY` among the project's own compiled modules holds what was generated
from one Julia file. `KEY` is a hash of everything the result depends on. The folder appears
at once when it is complete and never changes, so any number of Lean files can use it. (Lean
looks for a module in the first folder of its search path that has the first part of the
module's name, so that part must differ between projects.)
-/

namespace J2L.Import

open Lean System

/-- The command that runs Julia: `$JULIA`, or `julia +1.13.3`. -/
def juliaCommand : IO (String × Array String) := do
  let words := ((← IO.getEnv "JULIA").getD "julia +1.13.3").splitOn " " |>.filter (· ≠ "")
  match words with
  | cmd :: args => return (cmd, args.toArray)
  | [] => throw <| IO.userError "the environment variable JULIA is empty"

/-- The folders above `p`, nearest first. -/
partial def foldersAbove (p : FilePath) : List FilePath :=
  match p.parent with
  | some d => if d == p then [] else d :: foldersAbove d
  | none => []

/-- The folder for compiled modules of the project that `file` belongs to: the entry of Lean's
search path that shares the deepest folder with it, and of those the least deep one, because
Lake keeps the packages a project uses inside the project. -/
def libraryFolder (file : FilePath) : IO FilePath := do
  let above := foldersAbove (← IO.FS.realPath file)
  let toolchain ← IO.FS.realPath (← getBuildDir)
  let mut best : Option (Nat × Nat × FilePath) := none
  for entry in ← searchPathRef.get do
    -- Lake lists the folder of a project before it exists.
    let entry ← if ← entry.pathExists then IO.FS.realPath entry else pure entry
    if toolchain.toString.isPrefixOf entry.toString then continue
    let outside := foldersAbove entry
    if let some i := above.findIdx? (outside.contains ·) then
      -- A project's folder has a name, unlike the root of the file system.
      let depth := outside.length
      if above[i]!.fileName.isSome && best.all (fun (i', depth', _) => i < i' || i == i' && depth < depth') then
        best := some (i, depth, entry)
  let some (_, _, entry) := best | throw <| IO.userError s!"{file} is not in a Lake project"
  return entry

/-- The project that the library folder `lib` belongs to: the nearest folder with a lakefile. -/
def projectFolder? (lib : FilePath) : IO (Option FilePath) :=
  (foldersAbove lib).findM? fun d => (d / "lakefile.toml").pathExists <||> (d / "lakefile.lean").pathExists

/-- The folder of the Julia2Lean sources, which has the translator. -/
def translatorFolder : IO FilePath := do
  let olean ← IO.FS.realPath (← findOLean `Julia2Lean.Import.Method)
  let some folder ← (foldersAbove olean).findM? fun d => (d / "translator" / "import.jl").pathExists
    | throw <| IO.userError s!"the translator that belongs to {olean} is missing"
  return folder / "translator"

/-! ## What the lakefile says -/

/-- Simplify an absolute path without following links. Lake tracks the path it was given. -/
def lexicalPath (path : FilePath) : FilePath :=
  let parts := path.components.foldl (init := []) fun parts part =>
    match part, parts with
    | ".", _ | "", _ :: _ => parts
    | "..", _ :: rest@(_ :: _) => rest
    | "..", _ => parts
    | _, _ => part :: parts
  mkFilePath parts.reverse

/-- What `lakefile.toml` says about `module` and the Julia file it reads. -/
inductive Tracking where
  /-- Lake builds `module` again when the Julia file changes. -/
  | tracked
  /-- Lake builds `module` and does not know about the Julia file. -/
  | untracked
  /-- Lake does not build `module`, so nothing about it can become stale. -/
  | notBuilt

open Lake.Toml in
def tracking (lakefile project julia : FilePath) (module : Name) : IO Tracking := do
  let input := Parser.mkInputContext (← IO.FS.readFile lakefile) lakefile.toString
  let .ok config ← (loadToml input).toBaseIO | throw <| IO.userError s!"{lakefile} is not valid"
  let targets := (tables config `input_file).map (true, ·) ++ (tables config `input_dir).map (false, ·)
  let inputs : Array String := targets.filterMap fun (isFile, target) => do
    let name ← (strings target `name)[0]?
    let path := lexicalPath (project / (((strings target `path)[0]?).getD name : String))
    guard (if isFile then path == julia else (foldersAbove julia).contains path && !target.contains `filter)
    return name
  let owners := (tables config `lean_lib ++ tables config `lean_exe).filter fun target =>
    -- `Laws.*` and `Laws.+` in `globs` mean the modules below `Laws`.
    let globs := (strings target `globs).map fun g => ((g.dropSuffix ".*").toString.dropSuffix ".+").toString
    let roots := strings target `roots ++ strings target `root
    let roots := if roots.isEmpty then strings target `name else roots
    (roots ++ globs).any fun r => r.toName.isPrefixOf module
  if owners.isEmpty then return .notBuilt
  return if owners.all fun target => (strings target `needs).any inputs.contains then .tracked else .untracked
where
  tables (config : Table) (kind : Name) : Array Table :=
    match config.find? kind with
    | some (.array _ values) => values.filterMap fun | .table _ t => some t | _ => none
    | _ => #[]
  strings (table : Table) (key : Name) : Array String :=
    match table.find? key with
    | some (.string _ s) => #[s]
    | some (.array _ values) => values.filterMap fun | .string _ s => some s | _ => none
    | _ => #[]

/-! ## Processes -/

structure Finished where
  exitCode : UInt32
  stdout : String
  stderr : String

structure Running where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  stdout : Task (Except IO.Error String)
  stderr : Task (Except IO.Error String)
  started : Nat
  /-- The exit code, once the process has ended and the system has forgotten it. -/
  exitCode : IO.Ref (Option UInt32)

def spawn (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO Running := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  return { child, started := ← IO.monoMsNow, exitCode := ← IO.mkRef none
           stdout := ← IO.asTask child.stdout.readToEnd .dedicated, stderr := ← IO.asTask child.stderr.readToEnd .dedicated }

def Running.ended? (r : Running) : IO (Option UInt32) := do
  if (← r.exitCode.get).isNone then r.exitCode.set (← r.child.tryWait)
  r.exitCode.get

def Running.kill (r : Running) : IO Unit := do
  if (← r.ended?).isNone then
    r.child.kill
    r.exitCode.set (some (← r.child.wait))

def Running.finished? (r : Running) : IO (Option Finished) := do
  let some exitCode ← r.ended? | return none
  return some { exitCode, stdout := ← IO.ofExcept r.stdout.get, stderr := ← IO.ofExcept r.stderr.get }

/-- Something to run, by name, once the jobs it `needs` have finished. -/
structure Job where
  name : Name
  needs : Array Name
  start : IO Running

/-- Run `jobs`, at most `atOnce` at a time and each for at most `seconds`. `none` in the
result means that a job was stopped. A failed job does not stop the others, except the ones
that need it, which are left out. -/
partial def runJobs (jobs : Array Job) (atOnce seconds : Nat) (cancelled : IO Bool) : IO (NameMap (Option Finished)) := do
  let rec loop (waiting : Array Job) (running : Array (Name × Running)) (done : NameMap (Option Finished)) := do
    if ← cancelled then
      for (_, r) in running do r.kill
      throw <| IO.userError "interrupted"
    let mut still := #[]
    let mut done := done
    for (name, r) in running do
      if let some f ← r.finished? then done := done.insert name (some f)
      else if (← IO.monoMsNow) - r.started > 1000 * seconds then
        r.kill
        done := done.insert name none
      else still := still.push (name, r)
    let succeeded (n : Name) : Bool := match done.find? n with
      | some (some f) => f.exitCode == 0
      | _ => false
    let mut later := #[]
    for job in waiting do
      if still.size < atOnce && job.needs.all succeeded then still := still.push (job.name, ← job.start)
      else if job.needs.all fun n => !done.contains n || succeeded n then later := later.push job
    if still.isEmpty && (later.isEmpty || later.size == waiting.size) then return done
    IO.sleep 10
    loop later still done
  loop jobs #[] {}

/-- Hash of the files at `paths`, in this order. -/
def hashFiles (paths : Array FilePath) (seed : UInt64) : IO UInt64 :=
  paths.foldlM (init := seed) fun h p => return mixHash h (hash (← IO.FS.readBinFile p))

def translatorHash (folder : FilePath) : IO UInt64 := do
  let files := (← folder.readDir).map (·.path) |>.filter (·.extension == some "jl") |>.qsort (·.toString < ·.toString)
  hashFiles files (hash (files.map (·.fileName)))

def hex (h : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

end J2L.Import
