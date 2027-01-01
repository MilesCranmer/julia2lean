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
def juliaCommand (project : String) : IO (String × Array String) := do
  let words := ((← IO.getEnv "JULIA").getD "julia +1.13.3").splitOn " " |>.filter (· ≠ "")
  match words with
  | cmd :: args => return (cmd, args.toArray.push s!"--project={project}")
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

open Lake.Toml

private def toml (path : FilePath) : IO Table := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let .ok config ← (loadToml input).toBaseIO | throw <| IO.userError s!"{path} is not valid TOML"
  return config

private def tables (config : Table) (kind : Name) : Array Table :=
  match config.find? kind with
  | some (.array _ values) => values.filterMap fun | .table _ t => some t | _ => none
  | _ => #[]

private def strings (table : Table) (key : Name) : Array String :=
  match table.find? key with
  | some (.string _ s) => #[s]
  | some (.array _ values) => values.filterMap fun | .string _ s => some s | _ => none
  | _ => #[]

structure LakeInput where
  name : String
  path : FilePath
  dir : Bool

/-- Each library or executable that builds the module has its own `needs`. -/
structure LakeInputs where
  root : FilePath
  targets : Array LakeInput
  needs : Array (Array String)

def lakeInputs (root : FilePath) (module : Name) : IO LakeInputs := do
  let config ← toml (root / "lakefile.toml")
  let targets := (tables config `input_file).map (false, ·) ++ (tables config `input_dir).map (true, ·)
  let targets := targets.filterMap fun (dir, target) => do
    let name ← (strings target `name)[0]?
    guard (!target.contains `filter)
    let path := lexicalPath (root / ((strings target `path)[0]?.getD name : String))
    return LakeInput.mk name path dir
  let owners := (tables config `lean_lib ++ tables config `lean_exe).filter fun target =>
    -- `Laws.*` and `Laws.+` in `globs` mean the modules below `Laws`.
    let globs := (strings target `globs).map fun g => ((g.dropSuffix ".*").toString.dropSuffix ".+").toString
    let roots := strings target `roots ++ strings target `root
    let roots := if roots.isEmpty then strings target `name else roots
    (roots ++ globs).any fun r => r.toName.isPrefixOf module
  return { root, targets, needs := owners.map (strings · `needs) }

/-- The manifest must be named explicitly. An input directory may contain many projects. -/
def LakeInputs.project? (i : LakeInputs) : IO (Option FilePath) := do
  let mut project := none
  for t in i.targets do
    unless !t.dir && t.path.fileName == some "Manifest.toml" && i.needs.any (·.contains t.name) do continue
    if project.isSome && project != t.path.parent then
      throw <| IO.userError "more than one Manifest.toml in `needs`: choose one Julia project per library"
    project := t.path.parent
  return project

private def inputPath (root path : FilePath) : String := Id.run do
  let mut up := ""
  for dir in root :: foldersAbove root do
    if let some rest := path.toString.dropPrefix? (dir.toString.push FilePath.pathSeparator) then
      return up ++ rest.toString
    up := up ++ "../"
  return path.toString

private def freshTargetName (used : Array String) (path : FilePath) (fallback : String) : String := Id.run do
  let sanitize (s : String) := String.ofList (s.toList.map fun c => if c == '/' || c.isWhitespace then '_' else c)
  let base := sanitize (path.fileName.getD fallback)
  if !used.contains base then return base
  let parent := (path.parent.bind (·.fileName)).getD ""
  let clean := String.ofList (parent.toList.filter fun c => c.isAlphanum || c == '_' || c == '-')
  if !clean.isEmpty then
    let candidate := s!"{clean}_{base}"
    if !used.contains candidate then return candidate
  let mut k := 2
  while used.contains s!"{base}_{k}" do k := k + 1
  return s!"{base}_{k}"

/-- Reuse targets that exist but are missing from `needs`. -/
def LakeInputs.instructions (i : LakeInputs) (paths : Array (FilePath × Bool)) : String := Id.run do
  let mut declarations := ""
  let mut missing := false
  let mut names := i.needs[0]?.getD #[]
  let mut used := i.targets.map (·.name)
  for (path, dir) in paths do
    let covers (t : LakeInput) := (t.path == path && t.dir == dir) ||
      (t.dir && path.fileName != some "Manifest.toml" && (foldersAbove path).contains t.path)
    if i.needs.all (fun ns => i.targets.any fun t => covers t && ns.contains t.name) && !i.needs.isEmpty then continue
    missing := true
    let p := inputPath i.root path
    let name := match i.targets.find? covers with
      | some t => t.name
      | none => freshTargetName used path p
    if !(i.targets.any covers) then
      used := used.push name
      declarations := declarations ++ s!"[[input_{if dir then "dir" else "file"}]]\nname = {repr name}\n"
      if p != name then declarations := declarations ++ s!"path = {repr p}\n"
      declarations := declarations ++ "\n"
    if !names.contains name then names := names.push name
  if !missing then return ""
  return s!"Add the missing inputs to lakefile.toml:\n\n{declarations}In the library's [[lean_lib]] or [[lean_exe]]:\n\nneeds = {repr names.toList}"

/-- Files and directories declared in every owning library's `needs`. -/
def LakeInputs.tracked (i : LakeInputs) : Array FilePath × Array FilePath := Id.run do
  let mut files := #[]
  let mut dirs := #[]
  if i.needs.isEmpty then return (files, dirs)
  for t in i.targets do
    if i.needs.all (·.contains t.name) then
      if t.dir then
        if !dirs.contains t.path then dirs := dirs.push t.path
      else
        if !files.contains t.path then files := files.push t.path
  return (files, dirs)

private def containsDir (parent child : FilePath) : Bool :=
  parent == child || (foldersAbove child).contains parent

/-- A package can load itself even when its manifest omits `path = "."`.
For any local package whose folder contains the Lean project (or is the active project itself),
track `src`, `ext` if present, and its `Project.toml` separately because Lake builds inside it. -/
def developmentInputs (project lakeRoot : FilePath) : IO (Array FilePath × Array FilePath) := do
  let manifest ← toml (project / "Manifest.toml")
  let deps := match manifest.find? `deps with
    | some (.table _ t) => t
    | _ => manifest  -- format 1
  let mut files := #[project / "Project.toml", project / "Manifest.toml"]
  let mut roots := #[]
  let mut split : Array FilePath := #[]
  if (← toml (project / "Project.toml")).contains `name then
    split := split.push project
  for name in deps.keys do
    for dep in tables deps name do
      if let some path := (strings dep `path)[0]? then
        let root := lexicalPath (project / (path : String))
        if root == project || containsDir root lakeRoot then
          if !split.contains root then split := split.push root
        else if !roots.contains root then
          roots := roots.push root
  for pkg in split do
    let proj := pkg / "Project.toml"
    if (← proj.pathExists) && !files.contains proj then files := files.push proj
    for dir in #[pkg / "src", pkg / "ext"] do
      if (← dir.isDir) && !roots.contains dir then roots := roots.push dir
  return (files, roots)

structure JuliaProject where
  /-- Julia's `--project` argument, also used by sample calls and `refute`. -/
  arg : String := "@stdlib"
  files : Array FilePath := #[]
  roots : Array FilePath := #[]
  lake : Option LakeInputs := none

def JuliaProject.writeTracked (p : JuliaProject) (path : FilePath) : IO Unit := do
  if p.arg == "@stdlib" then return
  let fmt (xs : Array FilePath) := ", ".intercalate (xs.toList.map fun x => reprStr x.toString)
  let check := if p.lake.isSome then "true" else "false"
  IO.FS.writeFile path s!"check = {check}\nfiles = [{fmt p.files}]\ndirs = [{fmt p.roots}]\n"

def JuliaProject.checkUntracked (p : JuliaProject) (path : FilePath) (module : Name) : IO (Option String) := do
  if !(← path.pathExists) then return none
  let .ok json := Json.parse (← IO.FS.readFile path)
    | throw <| IO.userError s!"{path} is not valid JSON"
  let .ok (raw : Array String) := fromJson? json
    | throw <| IO.userError s!"{path} is not a list of paths"
  if raw.isEmpty then return none
  let paths := raw.map FilePath.mk
  match p.lake with
  | some lake =>
    let entries ← paths.mapM fun f => return (f, ← f.isDir)
    let instructions := lake.instructions entries
    if instructions.isEmpty then return none
    return some s!"Lake does not know all the inputs of `{module}`, so it could reuse old proofs. {instructions}"
  | none =>
    let list := ", ".intercalate (raw.toList)
    return some s!"Lake does not know all the inputs of `{module}`, so it could reuse old proofs. Track these files in Lake and add them to `needs`: {list}"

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
  /-- The seconds it may take, if not those of all jobs. -/
  limit : Option Nat := none

/-- Run `jobs`, at most `atOnce` at a time and each for at most `seconds`. `none` in the
result means that a job was stopped. A failed job does not stop the others, except the ones
that need it, which are left out. The clock of a job stands still while it `idles`. -/
partial def runJobs (jobs : Array Job) (atOnce seconds : Nat) (cancelled : IO Bool)
    (idles : Name → IO Bool := fun _ => pure false) : IO (NameMap (Option Finished)) := do
  let rec loop (waiting : Array Job) (running : Array (Job × Running)) (done : NameMap (Option Finished)) (last : Nat) := do
    if ← cancelled then
      for (_, r) in running do r.kill
      throw <| IO.userError "interrupted"
    let mut still := #[]
    let mut done := done
    let now ← IO.monoMsNow
    for (job, r) in running do
      let r := if ← idles job.name then { r with started := r.started + (now - last) } else r
      if let some f ← r.finished? then done := done.insert job.name (some f)
      else if now - r.started > 1000 * job.limit.getD seconds then
        r.kill
        done := done.insert job.name none
      else still := still.push (job, r)
    let succeeded (n : Name) : Bool := match done.find? n with
      | some (some f) => f.exitCode == 0
      | _ => false
    let mut later := #[]
    for job in waiting do
      if still.size < atOnce && job.needs.all succeeded then still := still.push (job, ← job.start)
      else if job.needs.all fun n => !done.contains n || succeeded n then later := later.push job
    if still.isEmpty && (later.isEmpty || later.size == waiting.size) then return done
    IO.sleep 10
    loop later still done now
  loop jobs #[] {} (← IO.monoMsNow)

/-- Hash of the files at `paths`, in this order. -/
def hashFiles (paths : Array FilePath) (seed : UInt64) : IO UInt64 :=
  paths.foldlM (init := seed) fun h p => return mixHash h (hash (← IO.FS.readBinFile p))

def JuliaProject.fingerprint (p : JuliaProject) : IO UInt64 := do
  let mut files := p.files
  for root in p.roots do
    files := files ++ (← (← root.walkDir).filterM fun f => return !(← f.isDir))
  files := (files.qsort (·.toString < ·.toString)).toList.eraseDups.toArray
  hashFiles files (hash (p.arg, files.map (·.toString)))

def translatorHash (folder : FilePath) : IO UInt64 := do
  let files := (← folder.readDir).map (·.path) |>.filter (·.extension == some "jl") |>.qsort (·.toString < ·.toString)
  hashFiles files (hash (files.map (·.fileName)))

def hex (h : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

end J2L.Import
