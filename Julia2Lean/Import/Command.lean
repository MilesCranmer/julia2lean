import Lean.Elab.ParseImportsFast
import Julia2Lean.Import.Files
import Julia2Lean.Import.Method

/-!
# `import_julia "file.jl"`

1. Julia translates the file and runs its functions on sample inputs (`translator/import.jl`).
2. Lean compiles the result, one process per method (`Method.lean`), next to the project's
   own compiled modules.
3. The current file imports those modules. Lean allows imports only at the top of a file, so
   the command builds the environment anew, with more imports, and must therefore come before
   anything that changes the environment.

The kernel checks every theorem in step 2. A method without its theorem, or that differs from
Julia on a sample, leaves no compiled module, so step 3 cannot add it.
-/

namespace J2L.Import

open Lean Elab Command System

register_option julia.timeLimit : Nat := {
  defValue := 300
  descr := "the seconds `import_julia` may spend on one method before it refuses it"
}

register_option julia.checkLakefile : Bool := {
  defValue := true
  descr := "let `import_julia` fail when lakefile.toml does not name the Julia file as an input"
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
  deriving FromJson

/-- What Julia returned for a method on sample inputs. -/
structure Sampled where
  signature : String
  samples : Array Sample
  deriving FromJson

structure Refused where
  signature : String
  reason : String
  deriving FromJson, ToJson

structure Translation where
  methods : Array Candidate
  refused : Array Refused
  cores : Nat
  /-- In GB. -/
  memory : Nat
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
  deriving FromJson, ToJson

def leanName (parts : Array String) : Name := parts.foldl .str .anonymous

/-- A name as Lean code writes it, always quoted: `«at»` is a name and `at` is not. -/
def quoted (parts : Array String) : String := ".".intercalate (parts.toList.map fun s => s!"«{s}»")

/-- A name for the reader, quoted where Lean needs it. -/
def shown (env : Environment) (parts : Array String) : String :=
  ".".intercalate <| parts.toList.map fun s =>
    if (Parser.getTokenTable env).find? s |>.isSome then s!"«{s}»" else (Name.mkSimple s).toString

/-- The Lean file for method number `i`. -/
def methodFile (module : Name) (i : Nat) (c : Candidate) : String :=
  let arguments := c.arguments.toList.map fun a => s!" («{a.name}» : {a.type})"
  s!"import Julia2Lean.Import.Method
import {module}.World

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.all false

open {module} in
julia_method {quoted c.name}{"".intercalate arguments} := world {c.f} {repr c.call}

julia_compare {quoted c.name} \"Method{i}.json\"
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

/-- Fail unless Lake knows that this file depends on the Julia file. -/
def checkLakefile (lib script : FilePath) : CommandElabM Unit := do
  let module ← getMainModule
  if !julia.checkLakefile.get (← getOptions) then return
  let some project ← projectFolder? lib | return
  let name := script.fileName.getD script.toString
  if ← (project / "lakefile.lean").pathExists then
    throwError "`import_julia` cannot check lakefile.lean. Declare `{name}` with `input_file` and add that target \
      to the `needs` of the library containing `{module}`. Put `set_option julia.checkLakefile false` before \
      `import_julia` to confirm you have added both declarations."
  let toml := project / "lakefile.toml"
  if ← toml.pathExists then
    let .untracked ← tracking toml project script module | return
    let path := script.toString.dropPrefix (project.toString ++ "/") |>.toString
    let path := if path == name then "" else s!"\npath = {repr path}"
    throwError "Lake does not know that `{module}` depends on {name}, so it would not check `{module}` again when {name} changes. \
      Add this to lakefile.toml:\n\n[[input_file]]\nname = {repr name}{path}\n\n\
      and this line to the [[lean_lib]] of `{module}`:\n\nneeds = [{repr name}]"

def errorsOf (f : Finished) : List String :=
  let errors := (f.stdout.splitOn "\n").filterMap fun line => do
    let m : SerialMessage ← (Json.parse line >>= fromJson?).toOption
    guard (m.severity matches .error)
    return m.data.trimAscii.toString
  if errors.isEmpty then [s!"Lean stopped with code {f.exitCode}: {(f.stderr.splitOn "\n").headD ""}"] else errors

/-- One import: the Julia file, the bytes it had when the command read it, and where the result
goes. Everything below works on a copy with these bytes, so editing the file meanwhile cannot
mix two versions. -/
structure ImportJob where
  script : FilePath
  source : ByteArray
  translator : FilePath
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
def key (script : FilePath) (source : ByteArray) (translator : FilePath) (env : Environment) (options : Options) : IO String := do
  let library ← env.header.moduleNames.filter (`Julia2Lean).isPrefixOf |>.mapM findOLean
  let seed := hash (script.toString, source, Lean.versionString, julia.timeLimit.get options)
  return hex (← hashFiles library (mixHash seed (← translatorHash translator)))

def runJulia (i : ImportJob) (arguments : Array String) : IO Running := do
  let (cmd, args) ← juliaCommand
  let args := args ++ #["--startup-file=no", (i.translator / "import.jl").toString] ++ arguments
  try spawn cmd args catch _ => throw <| IO.userError (noJulia cmd)
where
  noJulia (cmd : String) : String := s!"could not run Julia as `{cmd}`. Install Julia 1.13.3 with `juliaup add 1.13.3`, \
    or set the environment variable JULIA to its path"

/-- Wait for Julia. Its message is the error. -/
def finish (i : ImportJob) (r : Running) : CommandElabM Unit := do
  match (← runJobs #[{ name := `julia, needs := #[], start := pure r }] 1 3600 i.cancelled).find? `julia with
  | some (some f) =>
    if f.exitCode == 0 then return
    -- What the forked child says when it cannot start the program.
    if f.stderr.startsWith "could not execute external process" then throwError runJulia.noJulia (← juliaCommand).1
    throwError f.stderr.trimAscii.toString
  | _ => throwError "Julia took more than an hour"

/-- Compile the generated module `m`. -/
def compile (i : ImportJob) (m : Name) (needs : Array Name) : IO Job := do
  let lean := (← getBuildDir) / "bin" / FilePath.addExtension "lean" FilePath.exeExtension
  let path := System.SearchPath.toString (i.work :: (← searchPathRef.get))
  let args := #[s!"--root={i.work}", "--json", "-M4096", "-s524288", (modToFilePath i.work m "lean").toString,
    "-o", (modToFilePath i.work m "olean").toString]
  return { name := m, needs, start := spawn lean.toString args #[("LEAN_PATH", some path)] }

/-- Compile the world: the code and types that the methods use. -/
def compileWorld (i : ImportJob) (atOnce : Nat) : CommandElabM Unit := do
  let files := (← i.folder.readDir).filter (·.path.extension == some "lean")
  let jobs ← files.mapM fun f => do
    let imports ← Lean.parseImports' (← IO.FS.readFile f.path) f.path.toString
    i.compile (.str i.module (f.path.fileStem.getD "")) (imports.imports.map (·.module) |>.filter i.module.isPrefixOf)
  let done ← runJobs jobs atOnce 3600 i.cancelled
  for job in jobs do
    if let some (some f) := done.find? job.name then
      if f.exitCode != 0 then throwError "{job.name} does not compile: {(errorsOf f).headD ""}"
  unless jobs.all fun job => done.contains job.name do throwError "the generated files do not compile"

/-- Import each method in a process of its own. -/
def importMethods (i : ImportJob) (methods : Array Candidate) (samples : Array Sampled) (atOnce : Nat) : CommandElabM Report := do
  let modules := methods.mapIdx fun k _ => Name.str i.module s!"Method{k+1}"
  let samplesOf (c : Candidate) : Array Sample := ((samples.find? (·.signature == c.signature)).map (·.samples)).getD #[]
  for c in methods, m in modules, k in [1:methods.size+1] do
    IO.FS.writeFile (modToFilePath i.work m "lean") (methodFile i.module k c)
    IO.FS.writeFile (modToFilePath i.work m "json") (toJson (samplesOf c)).compress
  let limit := julia.timeLimit.get (← getOptions)
  let done ← runJobs (← modules.mapM (i.compile · #[])) atOnce limit i.cancelled
  let mut report : Report := { imported := #[], refused := #[] }
  for c in methods, m in modules do
    let refused (reason : String) : Report := { report with refused := report.refused.push { signature := c.signature, reason } }
    match done.find? m with
    | some (some f) =>
      if f.exitCode == 0 then
        let new : Imported := { name := c.name, signature := c.signature, module := m.toString, compared := (samplesOf c).size }
        report := { report with imported := report.imported.push new }
      else
        let error := (errorsOf f).headD ""
        if (error.splitOn "disagrees with Julia").length > 1 then
          throwError "{error}. Nothing was imported: julia2lean has translated it wrongly, or Julia does not \
            always do the same with the same arguments"
        report := refused error
    | _ => report := refused s!"it took more than {limit} seconds. Raise the limit with `set_option julia.timeLimit`"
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

def read [FromJson α] (file : FilePath) : CommandElabM α := do
  ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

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

def generate (i : ImportJob) : CommandElabM Report := do
  IO.FS.createDirAll (i.folder / "source")
  IO.FS.writeBinFile i.copy i.source
  i.finish (← i.runJulia #[i.copy.toString, i.script.toString, i.folder.toString, i.module.toString])
  let t : Translation ← read (i.folder / "import.json")
  for m in t.methods do checkName m.signature m.name
  let mut report : Report := { imported := #[], refused := #[] }
  if !t.methods.isEmpty then
    let atOnce := max 1 (min t.cores (t.memory / 2))
    -- Julia runs the methods while Lean compiles their code.
    let sampling ← i.runJulia #["--samples", i.copy.toString, i.script.toString, i.folder.toString]
    try
      i.compileWorld atOnce
      i.finish sampling
    finally sampling.kill
    report ← i.importMethods t.methods (← read (i.folder / "samples.json")) atOnce
  report := { report with refused := t.refused ++ report.refused }
  IO.FS.writeFile (i.folder / "path") i.script.toString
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
  checkLakefile lib script
  let translator ← translatorFolder
  let stem := String.ofList <| (script.fileStem.getD "").toList.filter fun c => c.isAlphanum || c == '_'
  let module := Name.mkSimple s!"Julia_{stem}_{← ImportJob.key script source translator (← getEnv) (← getOptions)}"
  let cancel := (← read).cancelTk?
  let cancelled : IO Bool := do
    if ← IO.checkCanceled then return true
    match cancel with
    | some tk => tk.isSet
    | none => return false
  let report ← ImportJob.report {
    script, source, translator, module, lib, cancelled
    work := lib / ".julia" / s!"{module}.{← IO.Process.getPID}.{← IO.monoNanosNow}" }
  for r in report.refused do
    logWarningAt file m!"{r.signature} not imported: {r.reason}"
  let new := report.imported
  if new.isEmpty then throwErrorAt file "no method of {file.getString} can be imported"
  let env ← importAlso (new.map (·.module.toName))
  for m in new do
    unless (env.find? (leanName m.name ++ `agrees)) matches some (.thmInfo _) do
      throwErrorAt file "`{leanName m.name}` has no theorem `agrees`"
  setEnv env
  let names := ", ".intercalate (new.toList.map fun m => shown env m.name)
  logInfoAt file m!"imported {names}; compared with Julia on {new.foldl (· + ·.compared) 0} calls"

end J2L.Import
