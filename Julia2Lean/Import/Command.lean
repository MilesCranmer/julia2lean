import Lean.Elab.ParseImportsFast
import Julia2Lean.Import.Files
import Julia2Lean.Import.Method
import Julia2Lean.Import.Shared
import Julia2Lean.Import.ViewSyntax

/-!
# `import_julia "file.jl"`

1. Julia translates the file and runs its functions on sample inputs (`translator/import.jl`).
2. Lean compiles the result, one process per method (`Method.lean`), next to the project's
   own compiled modules.
3. The current file imports those modules. Lean allows imports only at the top of a file, so
   the command builds the environment anew, with more imports, and must therefore come before
   anything that changes the environment.

The kernel checks every theorem in step 2. A method without its theorem, that differs from
Julia on a defined sample, or that fails Julia's checks on the executed code (`Executed.lean`),
leaves no compiled module, so step 3 cannot add it.
-/

namespace J2L.Import

open Lean Elab Command System

register_option julia.timeLimit : Nat := {
  defValue := 300
  descr := "the seconds of work that `import_julia` may spend on one method before it refuses it"
}

/-- Work is counted in heartbeats, which are allocations of Lean. So whether a method is imported depends neither on
the machine nor on what else it does. The main thread of an import makes up to this many thousands of them in a second. -/
def heartbeatsPerSecond : Nat := 7500

/-- A process counts as stopped when the clock shows this many times its limit of work. -/
def patience : Nat := 20

/-- A recursive method can require a separate proof for every callee and constructor. -/
private def methodTimeLimit (options : Options) (hasViews : Bool) : Nat :=
  if hasViews && !options.contains `julia.timeLimit then 900 else julia.timeLimit.get options

register_option julia.checkLakefile : Bool := {
  defValue := true
  descr := "let `import_julia` fail when lakefile.toml does not name the Julia file as an input"
}

register_option julia.project : String := {
  defValue := ""
  descr := "Julia project folder relative to lakefile.lean, when julia.checkLakefile is false"
}

/-! ## What `translator/import.jl` writes -/

structure Argument where
  name : String
  type : String
  deriving FromJson

structure Candidate where
  name : Array String
  call : String
  f : String
  signature : String
  arguments : Array Argument
  /-- Does an argument or the result belong to a type that contains itself or that the user described? -/
  linked : Bool
  /-- The Lean type of the result of a linked method, or empty if Julia does not infer it. -/
  result : String
  /-- Some code that the method could reach and whose result Julia does not fix, and what to do. -/
  unfixed : String
  deriving FromJson

/-- Whether Julia could run a method on sample inputs. -/
structure Sampled where
  signature : String
  reason : String
  deriving FromJson

structure Refused where
  signature : String
  reason : String
  deriving FromJson, ToJson

structure Translation where
  methods : Array Candidate
  refused : Array Refused
  /-- What to check in the views. -/
  warnings : Array String
  cores : Nat
  /-- In GB. -/
  memory : Nat
  /-- Environment variables that make the process for the samples another session than the one that exported the file. -/
  other_session : Array (String × String)
  deriving FromJson

/-! ## What the folder of a finished import says -/

structure Imported where
  name : Array String
  signature : String
  module : String
  compared : Nat
  deriving FromJson, ToJson

structure Report where
  imported : Array Imported
  refused : Array Refused
  warnings : Array String := #[]
  deriving FromJson, ToJson

def leanName (parts : Array String) : Name := parts.foldl .str .anonymous

/-- A name as Lean code writes it, always quoted: `«at»` is a name and `at` is not. -/
def quoted (parts : Array String) : String := ".".intercalate (parts.toList.map fun s => s!"«{s}»")

/-- A name for the reader, quoted where Lean needs it. -/
def shown (env : Environment) (parts : Array String) : String :=
  ".".intercalate <| parts.toList.map fun s =>
    if (Parser.getTokenTable env).find? s |>.isSome then s!"«{s}»" else (Name.mkSimple s).toString

/-- The Lean file for method number `i`, which may take `limit` seconds of work. -/
def methodFile (module : Name) (i : Nat) (c : Candidate) (limit : Nat) : String :=
  let arguments := c.arguments.toList.map fun a => s!" («{a.name}» : {a.type})"
  let data := if c.linked then "Views" else "World"
  let result := if !c.linked then "" else if c.result.isEmpty then " returns _" else s!" returns ({c.result})"
  s!"import Julia2Lean.Import.Method
import {module}.{data}
import {module}.Shared
import {module}.Structs
import {module}.Tables

set_option maxRecDepth 100000
set_option maxHeartbeats {heartbeatsPerSecond * limit}
set_option linter.all false

open {module} in
julia_method {quoted c.name}{"".intercalate arguments}{result} := world {c.f} {repr c.call} \"Method{i}\" {repr c.signature}

julia_compare {quoted c.name} \"Method{i}.json\"
"

/-- The Lean file with what its methods share (`Shared.lean`), which may take `limit` seconds of work. -/
def sharedFile (module : Name) (limit : Nat) : String := s!"import Julia2Lean.Import.Shared
import {module}.World

set_option maxRecDepth 100000
set_option maxHeartbeats {heartbeatsPerSecond * limit}

julia_shared {module}.world
"

/-! ## The command -/

syntax (name := importJulia) "import_julia " str : command

/-- Fail unless nothing before this command changed the environment, which `import_julia`
builds anew. -/
partial def checkFirst (stx : Syntax) : CommandElabM Unit := do
  let some here := stx.getPos? | return
  let text := (← getFileMap).source
  let input := Parser.mkInputContext text (← getFileName)
  let (header, start, _) ← Parser.parseHeader input
  if header.raw[0].getNumArgs > 0 then
    throwError "`import_julia` does not work in a file that starts with `module`"
  let env ← getEnv
  let rec go (state : Parser.ModuleParserState) : CommandElabM Unit := do
    let (command, state, _) := Parser.parseCommand input { env, options := {} } state {}
    let some pos := command.getPos? | return
    if pos ≥ here then return
    unless command.getKind ∈ [``importJulia, ``Parser.Command.moduleDoc, ``Parser.Command.open, ``Parser.Command.set_option,
        ``Parser.Command.check, ``Parser.Command.print, ``Parser.Command.eval] do
      throwErrorAt command "`import_julia` must come right after the imports, before this command"
    go state
  go start

/-- Only a manifest named by the library can select an environment. -/
def checkLakefile (lib script : FilePath) : CommandElabM JuliaProject := do
  let module ← getMainModule
  let some root ← projectFolder? lib | return {}
  let check := julia.checkLakefile.get (← getOptions)
  let dsl ← (root / "lakefile.lean").pathExists
  let name := script.fileName.getD script.toString
  if dsl && check then
    throwError "`import_julia` cannot check lakefile.lean. Declare `{name}` with `input_file` and add that target \
      to the `needs` of the library containing `{module}`. Put `set_option julia.checkLakefile false` before \
      `import_julia` to confirm you have added both declarations."
  let inputs ← if dsl then pure none else some <$> lakeInputs root module
  let project ← match inputs with
    | some i => i.project?
    | none =>
      let path := julia.project.get (← getOptions)
      pure (if path.isEmpty then none else some (lexicalPath (root / path)))
  let mut env : JuliaProject := {}
  if let some dir := project then
    let (files, roots) ← developmentInputs dir root
    env := { arg := (dir / "Project.toml").toString, files, roots }
  if let some i := inputs then
    if check && !i.needs.isEmpty then
      let paths := (#[script] ++ env.files).map (·, false) ++ env.roots.map (·, true)
      let instructions := i.instructions paths
      if !instructions.isEmpty then
        throwError "Lake does not know all the inputs of `{module}`, so it could reuse old proofs. {instructions}"
      let (extraFiles, extraDirs) := i.tracked
      let files := extraFiles.foldl (init := env.files) fun fs f => if f == script || fs.contains f then fs else fs.push f
      let roots := extraDirs.foldl (init := env.roots) fun rs r => if rs.contains r then rs else rs.push r
      env := { env with files, roots, lake := some i }
  return env

/-- The nearest project is a suggestion for the error message, never an implicit input. -/
def projectHint (lib script : FilePath) : CommandElabM String := do
  let some root ← projectFolder? lib | return "Declare the Julia project in Lake."
  if ← (root / "lakefile.lean").pathExists then
    return "Set `julia.project` to the Julia project folder and add Project.toml, Manifest.toml and local packages to `needs`."
  let inputs ← lakeInputs root (← getMainModule)
  let dir := ((← (foldersAbove script).findM? fun d => (d / "Project.toml").pathExists).getD root)
  return inputs.instructions #[(dir / "Project.toml", false), (dir / "Manifest.toml", false)]

/-- The memory in GB that the process of one method may use. -/
def memoryLimit : Nat := 4

/-- After a panic Lean goes on with a default value. The default error message is a goal that no context knows. -/
def explainPanic (f : Finished) (error : String) : String :=
  if !error.contains "unknown goal" then error else
  let place := (f.stderr.splitOn "\n").findSome? fun line => (line.splitOn "PANIC at ")[1]?
  s!"its proof stops at a mistake in julia2lean{place.elim "" (s!" ({·})")}. Please report it with this function"

def errorsOf (f : Finished) : List String :=
  let errors := (f.stdout.splitOn "\n").filterMap fun line => do
    let m : SerialMessage ← (Json.parse line >>= fromJson?).toOption
    guard (m.severity matches .error)
    return explainPanic f m.data.trimAscii.toString
  let errors := if errors.isEmpty then [s!"Lean stopped with code {f.exitCode}: {(f.stderr.splitOn "\n").headD ""}"] else errors
  -- A background kernel check can report the cause after the command that failed.
  if errors.any (·.contains "excessive memory consumption") && !errors.any (·.contains "disagrees with Julia") then
    [s!"its proof takes more than {memoryLimit} GB of memory"]
  else errors

/-- Is `s` one of the namespaces `Julia`, `Julia2`, ..., for what has a name that Lean uses already? -/
def isJuliaSpace (s : String) : Bool := s.startsWith "Julia" && (s.drop 5).all Char.isDigit

/-- Names that a type of a Julia file can run into, because the Lean file already uses them. -/
structure InUse where
  /-- All names at the top level and, with their namespace, in `Julia`, `Julia2`, ... -/
  names : Array String
  /-- The modules of earlier imports with the types of Julia files. -/
  modules : Array Name

def InUse.top : Name → Option String
  | .str .anonymous s => some s
  | .str (.str .anonymous s) t => if isJuliaSpace s then some s!"{s}.{t}" else some s
  | .str p _ | .num p _ => top p
  | .anonymous => none

def InUse.of (env : Environment) : InUse :=
  let names := env.constants.fold (init := ({} : Std.HashSet String)) fun names n _ => match top n with
    | some s => names.insert s
    | none => names
  { names := names.toArray.qsort (· < ·)
    modules := env.header.moduleNames.filter fun m => (m matches .str _ "Structs" | .str _ "Views") && m.getRoot.toString.startsWith "Julia_" }

/-- Types of Julia itself that a program can use without their name. -/
def unnamedTypes : List String := ["Char", "Complex", "ComplexF16", "ComplexF32", "ComplexF64", "NamedTuple", "@NamedTuple", "Pair", "Rational", "StepRange", "StepRangeLen", "Tuple", "Type", "UnitRange"]

/-- The names and the modules that matter for this Julia code: those of the words in it. -/
def InUse.restrict (use : InUse) (env : Environment) (source : ByteArray) : InUse :=
  let text := (String.fromUTF8? source).getD ""
  let words := (text.map fun c => if c.isAlphanum || c == '_' || c.toNat > 127 then c else ' ').splitOn " "
  let words : Std.HashSet String := words.foldl (·.insert ·) {}
  let matters (type : String) : Bool :=
    let word := (type.splitOn "{").headD ""
    words.contains word || unnamedTypes.contains word || word.startsWith "Base."
  let linked := (juliaViews.getState env).toList.filterMap fun (type, _) => type.constName?
  let types := (dataTypes.getState env).foldl (init := linked) fun ts n _ => n :: ts
  let modules := types.foldl (init := #[]) fun ms n => match n, env.getModuleIdxFor? n with
    | .str _ s, some i =>
      let m := env.header.moduleNames[i]!
      if matters s && !ms.contains m then ms.push m else ms
    | _, _ => ms
  let type (name : String) : String := match name.splitOn "." with
    | space :: rest => if isJuliaSpace space && !rest.isEmpty then ".".intercalate rest else name
    | [] => name
  { names := use.names.filter (matters ∘ type), modules := use.modules.filter modules.contains }

/-- One import: the Julia file, the bytes it had when the command read it, and where the result
goes. Everything below works on a copy with these bytes, so editing the file meanwhile cannot
mix two versions. -/
structure ImportJob where
  script : FilePath
  project : JuliaProject
  fingerprint : UInt64
  source : ByteArray
  translator : FilePath
  views : Array ViewSpec
  use : InUse
  /-- The root of the modules that this import generates. -/
  module : Name
  /-- The project's folder for compiled modules, where the folder `module` appears once it is
  complete. -/
  lib : FilePath
  /-- Where `module` is built. The folder has a new name each time, so a process that survives
  an import that was killed cannot write to it. -/
  work : FilePath
  cancelled : IO Bool

namespace ImportJob

def folder (i : ImportJob) : FilePath := i.work / i.module.toString
def copy (i : ImportJob) : FilePath := i.folder / "source" / i.script.fileName.getD "source.jl"

/-- Lake rebuilds this module when the translator changes. Its clients rebuild only if the
compiled module changes too, so record the translator's contents in it. -/
def translatorRevision : UInt64 := by
  run_tac
    let rev ← translatorHash (← translatorFolder)
    (← Elab.Tactic.getMainGoal).assign (toExpr rev)

/-- The path matters even for identical bytes: Julia code can use `@__FILE__`. -/
def key (script : FilePath) (source : ByteArray) (fingerprint : UInt64) (translator : FilePath) (use : InUse) (env : Environment) (options : Options) : IO String := do
  let views := (viewSpecs.getState env).toList.map (·.2.module)
  let library ← env.header.moduleNames.filter (fun n => (`Julia2Lean).isPrefixOf n || views.contains n) |>.mapM findOLean
  let seed := hash (script.toString, source, fingerprint, Lean.versionString, methodTimeLimit options (!views.isEmpty),
    julia.stepLimit.get options, use.names, use.modules)
  return hex (← hashFiles library (mixHash seed (← translatorHash translator)))

def runJulia (i : ImportJob) (arguments : Array String) (env : Array (String × Option String) := #[]) : IO Running := do
  let (cmd, args) ← juliaCommand i.project.arg
  let args := args ++ #["--startup-file=no", (i.translator / "import.jl").toString] ++ arguments
  try spawn cmd args env catch _ => throw <| IO.userError (noJulia cmd)
where
  noJulia (cmd : String) : String := s!"could not run Julia as `{cmd}`. Install Julia 1.13.3 with `juliaup add 1.13.3`, \
    or set the environment variable JULIA to its path"

/-- Wait for Julia. Its message is the error. -/
def finish (i : ImportJob) (r : Running) : CommandElabM Unit := do
  match (← runJobs #[{ name := `julia, needs := #[], start := pure r }] 1 3600 i.cancelled).find? `julia with
  | some (some f) =>
    if f.exitCode == 0 then return
    -- What the forked child says when it cannot start the program.
    if f.stderr.startsWith "could not execute external process" then throwError runJulia.noJulia (← juliaCommand i.project.arg).1
    if i.project.arg == "@stdlib" && f.stderr.contains "ArgumentError: Package " then
      throwError "{f.stderr.trimAscii}\nNo Manifest.toml in `needs`. {← projectHint i.lib i.script}"
    throwError f.stderr.trimAscii.toString
  | _ => throwError "Julia took more than an hour"

def leanCommand : IO String :=
  return ((← getBuildDir) / "bin" / FilePath.addExtension "lean" FilePath.exeExtension).toString

/-- The flags that load the native code that Lake compiled this library to, after Lake's own, which it uses. Lean
interprets the library in a process that does not load it. -/
def nativeFlags : CommandElabM (Array String) := do
  let olean ← findOLean `Julia2Lean.Import.Command
  let some folder := (List.range 4).foldlM (fun p _ => p.parent) olean | return #[]
  let extension := if System.Platform.isWindows then "dll" else if System.Platform.isOSX then "dylib" else "so"
  let files := #[(← getLibDir (← findSysroot)) / s!"libLake_shared.{extension}", folder / s!"libjulia2lean_Julia2Lean.{extension}"]
  unless ← files.allM (·.pathExists) do return #[]
  let flags := files.map (s!"--load-dynlib={·}")
  let loaded ← IO.Process.output { cmd := ← leanCommand, args := flags.push "--stdin" }
  if loaded.exitCode == 0 then return flags
  logWarning m!"Imports take longer, because Lean cannot load the native code of julia2lean: {loaded.stderr.trimAscii}"
  return #[]

/-- Compile the generated module `m`. -/
def compile (i : ImportJob) (native : Array String) (m : Name) (needs : Array Name) : IO Job := do
  let path := System.SearchPath.toString (i.work :: (← searchPathRef.get))
  let args := native ++ #[s!"--root={i.work}", "--json", s!"-M{1024 * memoryLimit}", "-s524288",
    (modToFilePath i.work m "lean").toString, "-o", (modToFilePath i.work m "olean").toString]
  return { name := m, needs, start := spawn (← leanCommand) args #[("LEAN_PATH", some path)] }

/-- Did the process of `f` use up its work? -/
def outOfWork (f : Finished) : Bool := (errorsOf f).any (·.contains "maximum number of heartbeats")

/-- Compile the world: the code and types that the methods use, and what they share, for at most `limit` seconds of work.
The result says why there is no proof of what they share. -/
def compileWorld (i : ImportJob) (native : Array String) (atOnce limit : Nat) : CommandElabM (Option String) := do
  let shared := Name.str i.module "Shared"
  IO.FS.writeFile (modToFilePath i.work shared "lean") (sharedFile i.module limit)
  let files := (← i.folder.readDir).filter (·.path.extension == some "lean")
  let jobs ← files.mapM fun f => do
    let imports ← Lean.parseImports' (← IO.FS.readFile f.path) f.path.toString
    let name := Name.str i.module (f.path.fileStem.getD "")
    let needs := imports.imports.map (·.module) |>.filter i.module.isPrefixOf
    -- Only `Shared.lean` runs the interpreter's prover.
    if name == shared then return { ← i.compile native name needs with limit := some (patience * limit) }
    else i.compile #[] name needs
  let done ← runJobs jobs atOnce 3600 i.cancelled
  for job in jobs do
    if job.name == shared then continue
    if let some (some f) := done.find? job.name then
      if f.exitCode != 0 then throwError "{job.name} does not compile: {(errorsOf f).headD ""}"
  unless jobs.all fun job => done.contains job.name do throwError "the generated files do not compile"
  match done.find? shared with
  | some (some f) =>
    if f.exitCode == 0 then return none
    return some <| if outOfWork f then s!"its proof takes more than {limit} seconds of work" else (errorsOf f).headD ""
  | _ => return some s!"its proof has stopped"

/-- The methods whose proofs run code whose result Julia does not fix, or that need too much code
that was not exported. `checking` has looked at the code of each method as soon as its proof was there. -/
def unfixed (i : ImportJob) (checking : Running) : CommandElabM (Array Refused) := do
  IO.FS.writeFile (i.folder / "proved") ""
  i.finish checking
  ofExcept (Json.parse (← IO.FS.readFile (i.folder / "unfixed.json")) >>= fromJson?)

def read [FromJson α] (file : FilePath) : CommandElabM α := do
  ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

/-- Import each method in a process of its own, while `sampling` runs them in Julia. A process that has its proof waits
for what Julia returned. -/
def importMethods (i : ImportJob) (native : Array String) (methods : Array Candidate) (sampling checking : Running) (atOnce limit : Nat) : CommandElabM Report := do
  let modules := methods.mapIdx fun k _ => Name.str i.module s!"Method{k+1}"
  for c in methods, m in modules, k in [1:methods.size+1] do
    IO.FS.writeFile (modToFilePath i.work m "lean") (methodFile i.module k c limit)
  let failed : IO Bool := return (← sampling.ended?).any (· != 0)
  -- The proof is there, and Julia still runs the method.
  let idles (m : Name) : IO Bool :=
    return (← (modToFilePath i.work m "executed").pathExists) && !(← (modToFilePath i.work m "json").pathExists)
  let flags := native.push s!"-Djulia.stepLimit={julia.stepLimit.get (← getOptions)}"
  let done ← try runJobs (← modules.mapM fun m => i.compile flags m #[]) atOnce (patience * limit) (i.cancelled <||> failed) idles
    catch e => if ← failed then i.finish sampling
               throw e
  i.finish sampling
  let samples : Array Sampled ← read (i.folder / "samples.json")
  let remove (m : Name) (extensions : List String) : IO Unit := do
    for extension in extensions do
      let file := modToFilePath i.work m extension
      if ← file.pathExists then IO.FS.removeFile file
  -- A method that Julia cannot run is refused, whatever code its proof needs.
  for c in methods, m in modules do
    if samples.any fun s => s.signature == c.signature && !s.reason.isEmpty then remove m ["executed", "missing"]
  let unfixed ← i.unfixed checking
  let mut report : Report := { imported := #[], refused := #[] }
  for c in methods, m in modules do
    let some s := samples.find? (·.signature == c.signature) | throwError "no sample record for {c.signature}"
    let refused (reason : String) : Report := { report with refused := report.refused.push { signature := c.signature, reason } }
    let fromJulia? := if s.reason.isEmpty then (unfixed.find? (·.signature == c.signature)).map (·.reason)
      else some (if c.unfixed.isEmpty then s.reason else s!"{s.reason}. The likely cause: {c.unfixed}")
    if let some reason := fromJulia? then
      remove m ["olean", "lean"]
      report := refused reason
      continue
    match done.find? m with
    | some (some f) =>
      if f.exitCode == 0 then
        unless ← (modToFilePath i.work m "executed").pathExists do
          throwError "the import of {c.signature} does not say which code ran"
        let compared : Nat ← read (modToFilePath i.work m "compared")
        let new : Imported := { name := c.name, signature := c.signature, module := m.toString, compared }
        report := { report with imported := report.imported.push new }
      else
        let error := (errorsOf f).headD ""
        if (error.splitOn "disagrees with Julia").length > 1 then
          throwError "{error}. Nothing was imported: julia2lean has translated it wrongly, or Julia does not \
            always do the same with the same arguments"
        report := refused <| if outOfWork f then
          s!"it takes more than {limit} seconds of work. Raise the limit with `set_option julia.timeLimit`" else error
    | _ => report := refused "its process has stopped"
  return report

/-- The folders of earlier versions of a Julia file that stay. More than one, because Lean files
that import it with other options, or an older version from git, use folders of their own. -/
def versionsKept : Nat := 4

/-- Remove what was generated from old versions of the Julia file. -/
def removeOld (i : ImportJob) : IO Unit := do
  let versions ← (← i.lib.readDir).filterMapM fun d => do
    let path := d.path / "path"
    unless d.fileName.startsWith "Julia_" && (← path.pathExists) do return none
    unless (← IO.FS.readFile path) == i.script.toString do return none
    return some ((← path.metadata).modified, d.path)
  let newestFirst := versions.qsort fun a b => compare b.1 a.1 == .lt
  for (_, old) in newestFirst.toList.drop versionsKept do
    IO.FS.removeDirAll old

/-- A law must never silently refer to the declaration that already had this name. -/
def checkName (signature : String) (parts : Array String) : CommandElabM Unit := do
  let name := leanName parts
  let some (other, _) := (← liftCoreM (resolveGlobalName name)).find? (·.2.isEmpty) | return
  let owner ← match (juliaMethods.getState (← getEnv)).find? other with
    | some m => do
      let source ← IO.FS.readFile ((← findOLean m.module).parent.getD "." / "path")
      pure s!"the earlier import of `{m.call}` from {source}"
    | none => pure s!"the Lean declaration `{other}`"
  throwError "cannot import {signature}: `{name}` already refers to {owner}. Rename the Julia function and update its calls"

/-- `m` in the namespace `Julia` if its name is a declaration of Lean, and a sentence that says so. -/
def besideLean (m : Candidate) : CommandElabM (Candidate × Option String) := do
  let some (other, _) := (← liftCoreM (resolveGlobalName (leanName m.name))).find? (·.2.isEmpty) | return (m, none)
  if (juliaMethods.getState (← getEnv)).contains other then return (m, none)
  let name := #["Julia"] ++ m.name
  let env ← getEnv
  return ({ m with name }, s!"{m.signature} is imported as `{shown env name}`, because Lean has its own `{shown env m.name}`")

/-- Translate the file and import its methods. -/
def attempt (i : ImportJob) (native : Array String) (objects : Bool) : CommandElabM (Option Report) := do
  IO.FS.createDirAll (i.folder / "source")
  unless objects do IO.FS.writeFile (i.folder / "no_objects") ""
  IO.FS.writeBinFile i.copy i.source
  IO.FS.writeFile (i.folder / "project") i.project.arg
  IO.FS.writeFile (i.folder / "path") i.script.toString
  if !i.views.isEmpty then
    IO.FS.writeFile (i.folder / "views.toml") (String.join (i.views.toList.map (·.toml)))
  i.project.writeTracked (i.folder / "tracked.toml")
  IO.FS.writeFile (i.folder / "names.txt") ("\n".intercalate i.use.names.toList)
  let earlier ← i.use.modules.mapM fun m => return s!"{m}\t{(← findOLean m).withExtension "lean"}"
  IO.FS.writeFile (i.folder / "earlier.txt") ("\n".intercalate earlier.toList)
  i.finish (← i.runJulia #[i.copy.toString, i.script.toString, i.folder.toString, i.module.toString])
  if let some msg ← i.project.checkUntracked (i.folder / "untracked.json") (← getMainModule) then
    throwError msg
  let t : Translation ← read (i.folder / "import.json")
  let (methods, notices) := (← t.methods.mapM besideLean).unzip
  let t : Translation := { t with methods, warnings := t.warnings ++ notices.filterMap id }
  for m in t.methods do checkName m.signature m.name
  let mut report : Report := { imported := #[], refused := #[] }
  if !t.methods.isEmpty then
    let atOnce := max 1 (min t.cores (t.memory / 2))
    -- Julia runs the methods while Lean compiles their code and proves theorems about them.
    let sampling ← i.runJulia #["--samples", i.copy.toString, i.script.toString, i.folder.toString]
      (t.other_session.map fun (name, value) => (name, some value))
    try
      let limit := methodTimeLimit (← getOptions) (t.methods.any (·.linked))
      if let some why ← i.compileWorld native atOnce limit then
        if objects then return none
        throwError "{i.module}.Shared does not compile: {why}"
      let checking ← i.runJulia #["--check", i.copy.toString, i.script.toString, i.folder.toString, toString (← IO.Process.getPID)]
      try report ← i.importMethods native t.methods sampling checking atOnce limit
      finally checking.kill
    finally sampling.kill
  return some { report with refused := t.refused ++ report.refused, warnings := t.warnings }

/-- How often an import may start again because a method needs code that was not exported, or because there is no proof
of what the objects of the Julia session are. -/
def maxAttempts : Nat := 5

def generate (i : ImportJob) : CommandElabM Report := do
  let native ← nativeFlags
  let previous := i.folder / "previous"
  let mut objects := true
  let mut report? ← i.attempt native objects
  for _ in [1:maxAttempts] do
    if report?.isSome && !(← i.folder.readDir).any (·.path.extension == some "missing") then break
    -- Without the objects of the session, only the methods that read one are refused.
    objects := objects && report?.isSome
    -- The translator reads there what was missing.
    let old := i.work / "previous"
    IO.FS.rename i.folder old
    IO.FS.createDirAll i.folder
    IO.FS.rename old previous
    report? ← i.attempt native objects
  let some report := report? | throwError "there is no proof of what the objects of the Julia session are"
  if ← previous.pathExists then IO.FS.removeDirAll previous
  if (← i.project.fingerprint) != i.fingerprint then
    throwError "the Julia project changed during import. Run the build again"
  IO.FS.writeFile (i.folder / "report.json") (toJson report).pretty
  return report

/-- The result of the import, from an earlier one if there is one. -/
def report (i : ImportJob) : CommandElabM Report := do
  let done := i.lib / i.module.toString
  let earlier : CommandElabM (Option Report) := do
    unless ← done.pathExists do return none
    -- The folder's name has a hash of the source; this compares the source itself.
    unless (← IO.FS.readBinFile (done / "source" / i.copy.fileName.getD "")) == i.source do
      throwError "{done} belongs to another version of {i.script}. Delete it"
    let report : Report ← read (done / "report.json")
    for m in report.imported do checkName m.signature m.name
    return some report
  if let some r ← earlier then return r
  -- One process does the work, the others wait for it. The system frees the lock of a process that dies.
  let scratch := i.work.parent.getD i.lib
  IO.FS.createDirAll scratch
  let lock ← IO.FS.Handle.mk (scratch / s!"{i.module}.lock") .write
  while !(← lock.tryLock) do
    if ← i.cancelled then throwError "interrupted"
    IO.sleep 50
  try
    if let some r ← earlier then return r
    let r ← i.generate
    IO.FS.rename i.folder done
    i.removeOld
    return r
  finally
    -- This also removes what killed imports of the same file left.
    for d in ← scratch.readDir do
      if d.fileName.startsWith s!"{i.module}." && (← d.path.isDir) then
        try IO.FS.removeDirAll d.path catch _ => pure ()
    lock.unlock

end ImportJob

/-- The environment of this file with more imports. -/
unsafe def importAlso (modules : Array Name) : CommandElabM Environment := do
  let env ← getEnv
  enableInitializersExecution
  let new ← importModules (leakEnv := true) (loadExts := true) (env.header.imports ++ modules.map ({ module := · }))
    (← getOptions) env.header.trustLevel
  let new := (new.setMainModule env.mainModule).setModulePackage env.getModulePackage?
  let new := (aliasExtension.getEntries env).foldr (fun (a, n) e => addAlias e a n) new
  return (getMainModuleDoc env).foldl addMainModuleDoc new

@[command_elab importJulia] unsafe def elabImportJulia : CommandElab := fun stx => do
  let `(import_julia $file) := stx | throwUnsupportedSyntax
  checkFirst stx
  let here := FilePath.mk (← getFileName)
  let script := lexicalPath ((← IO.currentDir) / here.parent.getD "." / file.getString)
  unless (← script.pathExists) && !(← script.isDir) do
    throwErrorAt file "there is no file {file.getString} next to {here.fileName.getD "this file"}"
  if (← script.symlinkMetadata).type == .symlink then
    throwErrorAt file "{script} is a symbolic link. Import the file it points to and track that path in Lake"
  let source ← IO.FS.readBinFile script
  let lib ← libraryFolder here
  let project ← checkLakefile lib script
  let fingerprint ← project.fingerprint
  let translator ← translatorFolder
  let stem := String.ofList <| (script.fileStem.getD "").toList.filter fun c => c.isAlphanum || c == '_'
  let use := InUse.of (← getEnv)
  let relevant := use.restrict (← getEnv) source
  let module := Name.mkSimple s!"Julia_{stem}_{← ImportJob.key script source fingerprint translator relevant (← getEnv) (← getOptions)}"
  let cancel := (← read).cancelTk?
  let cancelled : IO Bool := do
    if ← IO.checkCanceled then return true
    match cancel with
    | some tk => tk.isSet
    | none => return false
  let report ← ImportJob.report {
    script, source, project, fingerprint, translator, module, lib, cancelled
    use := { use with modules := relevant.modules }
    views := (viewSpecs.getState (← getEnv)).toList.toArray.map (·.2)
    work := lib / ".julia" / s!"{module}.{← IO.Process.getPID}.{← IO.monoNanosNow}" }
  for w in report.warnings do logWarningAt file w
  for r in report.refused do
    logWarningAt file m!"{r.signature} not imported: {r.reason}"
  let new := report.imported
  if new.isEmpty then throwErrorAt file "no method of {file.getString} can be imported"
  let env ← importAlso (new.map (·.module.toName))
  for m in new do
    unless (env.find? (leanName m.name ++ `agrees)) matches some (.thmInfo _) do
      throwErrorAt file "`{leanName m.name}` has no theorem `agrees`"
    let some method := (juliaMethods.getState env).find? (leanName m.name) |
      throwErrorAt file "`{leanName m.name}` is not registered as a Julia method"
    unless method.undefined.isEmpty do
      let name := shown env m.name
      logWarningAt file m!"`{name}` can return `undefined`. `{name}.agrees` makes no claim on those inputs.{method.undefinedSites}"
  setEnv env
  -- The user's module name remains stable when the generated world's hash changes.
  if let some idx := env.getModuleIdx? (module ++ `Views) then
    for v in juliaViews.getModuleEntries env idx do
      -- A type that the import defines has its predicate next to it.
      unless module.isPrefixOf v.at_ do continue
      let root := v.at_.getPrefix
      let helpers := (if v.isObject then [v.object] else []) ++ [v.cases, root ++ `heapSize, root ++ `allocate]
      for n in helpers do
        modifyEnv (addAlias · (n.replacePrefix module .anonymous) n)
      for n in ([v.at_, v.mono, root ++ `exists, root ++ `exists_sized, v.at_ ++ `layout] ++ helpers).filter env.contains do
        modifyEnv (addAlias · (n.replacePrefix module env.mainModule) n)
  let names := ", ".intercalate (new.toList.map fun m => shown env m.name)
  logInfoAt file m!"imported {names}; compared with Julia on {new.foldl (· + ·.compared) 0} calls"

end J2L.Import
