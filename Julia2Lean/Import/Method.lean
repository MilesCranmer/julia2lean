import Julia2Lean.Import.Function

/-!
# One method of a Julia file

`import_julia` writes one Lean file per method and compiles it in a process of its own:

* `julia_method f (a : T) ... := world v "call"` defines the readable function `f` and proves
  `f.agrees`. `v` is the Julia function in `world`, and `call` is its name in Julia.
* `julia_compare f "file"` runs `f` on inputs that Julia ran, and fails on a difference.
-/

namespace J2L

/-- An imported method. -/
structure JuliaMethod where
  /-- The Lean function. -/
  name : Lean.Name
  /-- The function's name in Julia. -/
  call : String
  /-- The generated module that defines it. Next to it is the folder `source` with a copy of the
  Julia file. -/
  module : Lean.Name
  deriving Inhabited

open Lean in
initialize juliaMethods : SimplePersistentEnvExtension JuliaMethod (NameMap JuliaMethod) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.name x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.name x }

/-- A result as `translator/import.jl` writes it. -/
class JuliaText (α : Type) where
  text : α → String

instance : JuliaText Int8 := ⟨toString⟩
instance : JuliaText Int16 := ⟨toString⟩
instance : JuliaText Int32 := ⟨toString⟩
instance : JuliaText Int64 := ⟨toString⟩
instance : JuliaText UInt8 := ⟨toString⟩
instance : JuliaText UInt16 := ⟨toString⟩
instance : JuliaText UInt32 := ⟨toString⟩
instance : JuliaText UInt64 := ⟨toString⟩
instance : JuliaText Bool := ⟨toString⟩
instance {α : Type} [JuliaText α] : JuliaText (Except JuliaError α) where
  text
    | .ok x => JuliaText.text x
    | .error e => "throws " ++ e.typeName
instance {α : Type} [JuliaText α] : JuliaText (Option α) where
  text
    | some x => JuliaText.text x
    | none => "does not end"

namespace Import

open Lean Meta Elab Command Term

/-- The interpreter steps a method may take before the import gives up. -/
def maxSteps : Nat := 10000

syntax (name := juliaMethod) "julia_method " ident bracketedBinder* " := " ident term:max str : command

@[command_elab juliaMethod] def elabJuliaMethod : CommandElab := fun stx => do
  let `(julia_method $name $bs* := $world $f $call) := stx | throwUnsupportedSyntax
  let name := name.getId
  if (← getEnv).contains name then
    throwError "Lean already has something called `{name}`. Rename the Julia function"
  runTermElabM fun _ => withOptions (Elab.async.set · false) <| elabBinders bs fun params => do
    let world := Lean.mkConst (← realizeGlobalConstNoOverload world)
    let f ← instantiateMVars (← elabTermEnsuringType f (Lean.mkConst ``Val))
    addDecl (.defnDecl { name := name ++ `julia, levelParams := [], type := Lean.mkConst ``Val, value := f, hints := .abbrev, safety := .safe })
    discard <| defineFunction name params world (Lean.mkConst (name ++ `julia)) maxSteps
    let axioms ← collectAxioms (name ++ `agrees)
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "`{name}.agrees` depends on the axioms {axioms}"
  modifyEnv (juliaMethods.addEntry · { name, call := call.getString, module := (← getMainModule) })

/-! ## Comparison with Julia -/

/-- `f` with every loop stopped after `limit` passes. -/
partial def limitLoops (env : Environment) (limit : Expr) (e : Expr) : Expr :=
  e.replace fun e => match e.getAppFnArgs with
    | (``whileLoop, #[X, R, step, x]) => some (mkAppN (Lean.mkConst ``whileLoopUpTo) #[X, R, go step, limit, go x])
    | (``whileLoop?, #[X, R, step, x]) => some (mkAppN (Lean.mkConst ``whileLoop?UpTo) #[X, R, go step, limit, go x])
    | (c, args) => do
      -- A step with a loop of its own.
      guard (e.getAppFn.isConst && c.getString!.startsWith "step")
      let value ← (env.find? c).bind (·.value?)
      guard (value.find? fun v => v.isConstOf ``whileLoop || v.isConstOf ``whileLoop?).isSome
      return (go value).beta (args.map go)
where go := limitLoops env limit

/-- The passes a loop may take where Julia took `nanoseconds`: without optimization a pass
takes at least a cycle, so a call that ends in Julia ends within this limit. -/
def passes (nanoseconds : Nat) : Nat := 10000 + 10 * nanoseconds

structure Sample where
  arguments : Array String
  result : String
  nanoseconds : Nat
  deriving FromJson, ToJson

def number? (s : String) : Option Int := if s == "true" then some 1 else if s == "false" then some 0 else s.toInt?

syntax (name := juliaCompare) "julia_compare " ident str : command

@[command_elab juliaCompare] unsafe def elabJuliaCompare : CommandElab := fun stx => do
  let `(julia_compare $name $file) := stx | throwUnsupportedSyntax
  let name := name.getId
  let some folder := (System.FilePath.mk (← getFileName)).parent | throwError "no folder"
  let samples ← ofExcept (Json.parse (← IO.FS.readFile (folder / file.getString)) >>= fromJson? (α := Array Sample))
  if samples.isEmpty then
    throwError "no call of it ends quickly in Julia, so the import has nothing to compare it with"
  let some m := (juliaMethods.getState (← getEnv)).find? name | throwError "`{name}` is not imported"
  runTermElabM fun _ => do
    let some value := (← getConstInfo name).value? | throwError "`{name}` has no value"
    let results ← samples.mapM fun s => lambdaBoundedTelescope value s.arguments.size fun xs _ => do
      let args ← (xs.zip s.arguments).mapM fun (x, a) => do
        let ty ← inferType x
        let some a := number? a | throwError "`{a}` is not a number"
        if ty.isConstOf ``Bool then return toExpr (a == 1)
        if a < 0 then mkAppM ``Neg.neg #[← mkNumeral ty a.natAbs] else mkNumeral ty a.natAbs
      mkAppM ``JuliaText.text #[(limitLoops (← getEnv) (mkRawNatLit (passes s.nanoseconds)) value).beta args]
    let texts ← evalExpr (List String) (mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``String))
      (← mkListLit (Lean.mkConst ``String) results.toList)
    for s in samples, text in texts do
      if s.result != text then
        throwError "{name} disagrees with Julia at {m.call}({", ".intercalate s.arguments.toList}): {said s.result} in Julia, {said text} in Lean"
where
  said (s : String) : String := if s.startsWith "throws" || s.startsWith "does" then s!"it {s}" else s!"it is {s}"

end Import
end J2L
