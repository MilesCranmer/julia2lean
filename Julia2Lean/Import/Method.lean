import Julia2Lean.Import.Function
import Julia2Lean.Import.Summary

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
instance : JuliaText Float where
  text x := if x.isNaN then "NaN" else s!"reinterpret(Float64, UInt64({x.toBits}))"
instance : JuliaText Float32 where
  text x := if x.isNaN then "NaN32" else s!"reinterpret(Float32, UInt32({x.toBits}))"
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
  let n := name.getId
  if (← getEnv).contains n then
    throwError "Lean already has something called `{n}`. Rename the Julia function"
  let linked ← runTermElabM fun _ => withOptions (Elab.async.set · false) <| elabBinders bs fun params => do
    if ← params.anyM fun x => do return (← viewOf? (← inferType x)).isSome then return true
    let world := Lean.mkConst (← realizeGlobalConstNoOverload world)
    let f ← instantiateMVars (← elabTermEnsuringType f (Lean.mkConst ``Val))
    addDecl (.defnDecl { name := n ++ `julia, levelParams := [], type := Lean.mkConst ``Val, value := f, hints := .abbrev, safety := .safe })
    discard <| defineFunction n params world (Lean.mkConst (n ++ `julia)) maxSteps
    let axioms ← collectAxioms (n ++ `agrees)
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "`{n}.agrees` depends on the axioms {axioms}"
    return false
  if linked then
    elabCommand (← `(julia_function $name $bs* := $world $f))
    liftTermElabM do
      forallTelescope (← getConstInfo n).type fun _ result => do
        let value := if result.isAppOfArity ``Except 2 && result.appFn!.appArg!.isConstOf ``JuliaError then result.appArg! else result
        unless (← synthInstance? (mkApp (Lean.mkConst ``JuliaPrim) value)).isSome do
          throwError "it returns {result}; only numbers and Booleans can be imported"
  modifyEnv (juliaMethods.addEntry · { name := n, call := call.getString, module := (← getMainModule) })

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

def sampleArgument (ty a : Expr) : MetaM Expr := do
  if ty.isConstOf ``Bool then return ← mkAppM ``BEq.beq #[a, toExpr (1 : Int)]
  if ty.isConstOf ``Float then return mkApp (Lean.mkConst ``Float.ofBits) (mkApp (Lean.mkConst ``UInt64.ofInt) a)
  if ty.isConstOf ``Float32 then return mkApp (Lean.mkConst ``Float32.ofBits) (mkApp (Lean.mkConst ``UInt32.ofInt) a)
  return mkApp (Lean.mkConst (ty.constName! ++ `ofInt)) a

/-- Recover the actual return payload from the checked run. Lean's `Float` alone
cannot tell whether Julia preserved the sign of a NaN through an exact operation. -/
partial def rawReturn (run : Expr) (loops : List Expr := []) : MetaM Expr := do
  match run.consumeMData.getAppFnArgs with
  | (``ite, #[_, _, d, a, b]) =>
    let v ← kw d
    if v.isAppOf ``Decidable.isTrue then rawReturn a loops else
      if v.isAppOf ``Decidable.isFalse then rawReturn b loops else throwError "undecided Julia sample branch"
  | (``loop, #[_, _, body, x]) =>
    rawReturn (body.consumeMData.beta #[x]) (body.consumeMData :: loops)
  | (``Option.some, #[_, result]) =>
    let rec leave (r : Expr) (stack : List Expr) : MetaM Expr := do
      let body :: rest := stack | throwError "unexpected arrival outside a Julia loop"
      match (← kw r).getAppFnArgs with
      | (``Sum.inl, #[_, _, x]) => rawReturn (body.beta #[x]) stack
      | (``Sum.inr, #[_, _, t]) => leave t rest
      | _ => throwError "invalid loop result in Julia sample"
    match result.getAppFnArgs with
    | (``Sum.inl, #[_, _, t]) => leave t loops
    | (``Sum.inr, #[_, _, o]) =>
      let (``Outcome.returned, #[v]) := o.getAppFnArgs | throwError "Julia sample did not return a value"
      let (``Val.bits, #[_, _, b]) := v.getAppFnArgs | throwError "Julia sample did not return a number"
      return b
    | _ => throwError "invalid Julia sample result"
  | _ => throwError "no return in Julia sample"

def rawArgument (width bits : Nat) : Expr :=
  mkApp2 (Lean.mkConst ``BitVec.ofNat) (mkNatLit width) (mkNatLit bits)

def floatArgument (width bits : Nat) : String :=
  s!"reinterpret(Float{width}, UInt{width}({bits}))"

def nanBits? (julia lean : String) : Option Nat := do
  let [kind, encoded] := julia.splitOn ":" | none
  guard (kind == lean)
  let raw ← encoded.toNat?
  let n := if lean == "NaN" then 64 else 32
  guard (toString raw == encoded && raw < 2^n && isNaNBits n raw)
  return raw

private def sampleChoice (negative : Bool) (raw : Nat) : Option (Builtin → Nat → Nat → Bool × Nat) :=
  some fun _ _ _ => (negative, raw)

/-- Try the target's default choice first. Arithmetic may produce either sign of the
observed NaN payload, but later operations such as `abs` still have to match exactly. -/
def compareText (name : Name) (args : MetaM (Array Expr)) (julia lean : String) : MetaM Bool := do
  unless lean == "NaN" || lean == "NaN32" do return julia == lean
  let some raw := nanBits? julia lean | return false
  let proof := Lean.mkConst (name ++ `_run)
  let args ← args
  let matchesRaw (choice : Expr) : MetaM Bool := do
    let run ← inferType (mkAppN (mkApp2 proof choice (toExpr true)) args)
    let b ← rawReturn run.appArg!
    let bits ← kw (← mkAppM ``BitVec.toNat #[b])
    return bits.rawNatLit? == some raw
  let option ← whnf (← inferType proof).bindingDomain!
  if ← matchesRaw (← mkNone option.appArg!) then return true
  for neg in [false, true] do
    if ← matchesRaw (mkApp2 (Lean.mkConst ``sampleChoice) (toExpr neg) (mkNatLit raw)) then return true
  return false

/-- Compile the method once, with the input bits and loop limit as parameters. -/
unsafe def sampleFunction (value : Expr) (types : Array Expr) : MetaM (Array Int → Nat → String) := do
  let inputs := mkApp (Lean.mkConst ``Array [0]) (Lean.mkConst ``Int)
  let f ← withLocalDeclD `xs inputs fun xs => withLocalDeclD `limit (Lean.mkConst ``Nat) fun limit => do
    let args ← types.mapIdxM fun i ty => do
      let a ← mkAppM ``Array.getD #[xs, mkNatLit i, toExpr (0 : Int)]
      sampleArgument ty a
    mkLambdaFVars #[xs, limit] (← mkAppM ``JuliaText.text #[(limitLoops (← getEnv) limit value).beta args])
  evalExpr (Array Int → Nat → String) (← mkArrow inputs (← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``String))) f

/-- Julia writes a tree in preorder, with a constructor index followed by its arguments.
Use the inductive declaration, rather than the heap layout, to read the sample. -/
private partial def readSample (ty : Expr) (tokens : List String) : MetaM (Expr × List String) := do
  let token :: rest := tokens | throwError "incomplete Julia sample for {ty}"
  if let some view ← viewOf? ty then
    let .inductInfo info ← getConstInfo view.type | throwError "{ty} is not an inductive type"
    let some ctor := token.toNat?.bind (info.ctors[·]?) | throwError "unknown {ty} constructor number {token}"
    let ctor := Lean.mkConst ctor
    forallTelescope (← inferType ctor) fun xs _ => do
      let mut args := #[]
      let mut rest := rest
      for x in xs do
        let (arg, more) ← readSample (← inferType x) rest
        args := args.push arg
        rest := more
      return (mkAppN ctor args, rest)
  else
    let some n := number? token | throwError "`{token}` is not a Julia number"
    return (← sampleArgument ty (toExpr n), rest)

/-- Check the readable recursive functions directly. The primitive executor's `_run`
uses a different argument list and knows nothing about addresses on a heap. -/
private unsafe def compareTrees (m : JuliaMethod) (types : Array Expr) (samples : Array Sample) : MetaM Unit := do
  let strings := Lean.mkConst ``String
  let calls ← samples.mapM fun s => do
    unless s.arguments.size == types.size do throwError "wrong number of arguments to `{m.name}`"
    let args ← types.mapIdxM fun i ty => do
      let (arg, rest) ← readSample ty (s.arguments[i]!.splitOn ",")
      unless rest.isEmpty do throwError "extra data in the Julia sample for {ty}"
      return arg
    mkAppM ``JuliaText.text #[mkAppN (Lean.mkConst m.name) args]
  let results ← evalExpr (Array String) (mkApp (Lean.mkConst ``Array [0]) strings) (← mkArrayLit strings calls.toList)
  for s in samples, text in results do
    unless text == s.result || ((text == "NaN" || text == "NaN32") && (nanBits? s.result text).isSome) do
      throwError "{m.name} disagrees with Julia at {m.call}({", ".intercalate s.arguments.toList}): {s.result} in Julia, {text} in Lean"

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
    let types ← forallTelescope (← inferType value) fun xs _ => xs.mapM fun x => do inferType x
    if ← types.anyM fun ty => do return (← viewOf? ty).isSome then
      return ← compareTrees m types samples
    let run ← sampleFunction value types
    for s in samples do
      unless s.arguments.size == types.size do throwError "wrong number of arguments to `{name}`"
      let args ← s.arguments.mapIdxM fun i a => do
        let ty := types[i]!
        if ty.isConstOf ``Float || ty.isConstOf ``Float32 then
          let w := if ty.isConstOf ``Float then 64 else 32
          let some n := a.toNat? | throwError "`{a}` is not a float bit pattern"
          unless n < 2^w do throwError "`{a}` does not fit in {w} bits"
          return Int.ofNat n
        let some n := number? a | throwError "`{a}` is not a number"
        return n
      let text := run args (passes s.nanoseconds)
      let actualArgs := types.mapIdxM fun i ty => do
        if ty.isConstOf ``Float then return rawArgument 64 args[i]!.toNat
        if ty.isConstOf ``Float32 then return rawArgument 32 args[i]!.toNat
        sampleArgument ty (toExpr args[i]!)
      unless ← compareText name actualArgs s.result text do
        let shown := types.mapIdx fun i ty =>
          if ty.isConstOf ``Float then floatArgument 64 args[i]!.toNat
          else if ty.isConstOf ``Float32 then floatArgument 32 args[i]!.toNat
          else s.arguments[i]!
        throwError "{name} disagrees with Julia at {m.call}({", ".intercalate shown.toList}): {said s.result} in Julia, {said text} in Lean"
where
  said (s : String) : String := if s.startsWith "throws" || s.startsWith "does" then s!"it {s}" else s!"it is {s}"

end Import
end J2L
