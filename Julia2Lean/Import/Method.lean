import Julia2Lean.Import.Files
import Julia2Lean.Import.Function
import Julia2Lean.Import.Executed
import Julia2Lean.Import.Summary

/-!
# One method of a Julia file

`import_julia` writes one Lean file per method and compiles it in a process of its own:

* `julia_method f (a : T) ... := world v "call"` defines the readable function `f` and proves
  `f.agrees`. With `returns T`, the method is about values that a view describes (`Summary.lean`), and `T` is the
  Lean type of the result, or `_` if Julia does not infer it. `v` is the Julia function in `world`, and `call` is its name in Julia. It lists the code
  that the proof runs in `file.executed`, or the bodies that it needs and `world` lacks in
  `file.missing`. Both start with `signature`.
* `julia_compare f "file"` runs `f` on inputs that Julia ran, and fails on a difference where `f` is defined.
  It waits for the file for at most an hour.
-/

namespace J2L

/-- An imported method. -/
structure JuliaMethod where
  /-- The Lean function. -/
  name : Lean.Name
  /-- The function's name in Julia. -/
  call : String
  /-- The call with its Julia argument types. -/
  signature : String
  /-- The generated module that defines it. Next to it is the folder `source` with a copy of the
  Julia file. -/
  module : Lean.Name
  /-- If arguments have objects: what the function returns. -/
  effect : Option Import.Effect := none
  /-- Where in the Julia code the result may be undefined, and why. -/
  undefined : Array String := #[]
  deriving Inhabited

open Lean in
initialize juliaMethods : SimplePersistentEnvExtension JuliaMethod (NameMap JuliaMethod) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.name x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.name x }

def JuliaMethod.undefinedSites (m : JuliaMethod) : String :=
  String.join (m.undefined.toList.map fun site => s!"\n  {site}")

def notEnded : String := "does not end"

private def exceptionText {α : Type} (text : α → Option String) : Except JuliaError α → Option String
  | .ok x => text x
  | .error .undefined => none
  | .error e => some ("throws " ++ e.typeName)

private def loopText {α : Type} (text : α → Option String) : Option α → Option String
  | some x => text x
  | none => some notEnded

instance {α : Type} [JuliaText α] : JuliaText (Except JuliaError α) where
  text r := (exceptionText (some ∘ JuliaText.text) r).getD "undefined"

instance {α : Type} [JuliaText α] : JuliaText (Option α) where
  text
    | some x => JuliaText.text x
    | none => notEnded

namespace Import

open Lean Meta Elab Command Term

syntax (name := juliaMethod) "julia_method " ident bracketedBinder* (&" returns " term:max)? " := " ident term:max str str str : command

/-- What the function `n` of a linked method returns, if an argument has mutable objects. -/
def linkedEffect? (n : Name) : MetaM (Option Effect) := do
  let some m := (Summarize.summariesExt.getState (← getEnv)).find? (·.thm == n ++ `_run) | return none
  forallTelescope (← getConstInfo n).type fun params _ => do
    let views ← params.mapM fun x => do viewOf? (← inferType x)
    unless views.any (·.any (·.hasObjects)) do return none
    match m.outcomes.returned with
    | .update _ | .change _ (some .nothing) => return some { returned := .nothing, changed := (views.findIdx? (·.isSome)).toList }
    | .change _ result =>
      let some i := views.findIdx? (·.isSome) | return none
      return some { returned := if result.isSome then .value else .argument i, changed := [i] }
    | _ => return some { returned := .value, changed := [] }

@[command_elab juliaMethod] def elabJuliaMethod : CommandElab := fun stx => do
  let `(julia_method $name $bs* $[returns $result]? := $world $f $call $file $signature) := stx | throwUnsupportedSyntax
  let n := name.getId
  if (← getEnv).contains n then
    throwError "Lean already has something called `{n}`. Rename the Julia function"
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let record (extension : String) (lines : Expr → MetaM (Array String)) : MetaM Unit := do
    let lines ← lines (Lean.mkConst (← realizeGlobalConstNoOverload world))
    unless lines.isEmpty do
      IO.FS.writeFile (folder / s!"{file.getString}.{extension}") ("\n".intercalate (signature.getString :: lines.toList))
  let (effect, undefined) ← if result.isSome then pure (none, #[]) else runTermElabM fun _ => withOptions (Elab.async.set · false) <| elabBinders bs fun params => do
    let world := Lean.mkConst (← realizeGlobalConstNoOverload world)
    let f ← instantiateMVars (← elabTermEnsuringType f (Lean.mkConst ``Val))
    addDecl (.defnDecl { name := n ++ `julia, levelParams := [], type := Lean.mkConst ``Val, value := f, hints := .abbrev, safety := .safe })
    let effect ← try defineFunction n params world (Lean.mkConst (n ++ `julia)) catch e =>
      record "missing" missingCode
      throw e
    let axioms ← collectAxioms (n ++ `agrees)
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "`{n}.agrees` depends on the axioms {axioms}"
    -- Only a finished proof says which steps matter. A failed run also has
    -- theorems for speculative calls and paths that it later discarded.
    record "executed" (executedCode · [n ++ `agrees])
    return effect
  if let some result := result then
    if result matches `(_) then elabCommand (← `(julia_function $name $bs* := $world $f))
    else elabCommand (← `(julia_function $name $bs* returns $result := $world $f))
    liftTermElabM do
      unless (← getEnv).contains (n ++ `agrees) do
        -- The command above has reported why.
        return ← record "missing" missingCode
      record "executed" (executedCode · [n ++ `agrees])
      forallTelescope (← getConstInfo n).type fun _ result => do
        let value := if result.isAppOfArity ``Except 2 && result.appFn!.appArg!.isConstOf ``JuliaError then result.appArg! else result
        unless (← synthInstance? (mkApp (Lean.mkConst ``JuliaText) value)).isSome do
          throwError "it returns {result}, which no Lean type describes"
  let effect ← if result.isSome then liftTermElabM (linkedEffect? n) else pure effect
  modifyEnv (juliaMethods.addEntry · { name := n, call := call.getString, signature := signature.getString, module := (← getMainModule), effect, undefined })

/-! ## Comparison with Julia -/

/-- Is `c` an imported method or a definition made for one? -/
partial def isImported (env : Environment) (c : Name) : Bool :=
  !c.isAnonymous && ((juliaMethods.getState env).contains c || isImported env c.getPrefix)

/-- Does `c`, a definition made by an import, use one of `names`? -/
partial def usesAny (env : Environment) (names : List Name) (c : Name) : Bool :=
  names.contains c || isImported env c && ((env.find? c).bind (·.value?)).any (·.getUsedConstants.any (usesAny env names))

/-- The most calls inside each other in a sample: compiled code needs stack space for each. -/
def deepest : Nat := 10000

/-- `f` with every loop stopped after `limit` passes, and recursion at `deepest`. -/
partial def limitLoops (env : Environment) (limit : Expr) (e : Expr) : Expr :=
  e.replace fun e => match e.getAppFnArgs with
    | (``whileLoop, #[X, R, step, x]) => some (mkAppN (Lean.mkConst ``whileLoopUpTo) #[X, R, go step, limit, go x])
    | (``whileLoop?, #[X, R, step, x]) => some (mkAppN (Lean.mkConst ``whileLoop?UpTo) #[X, R, go step, limit, go x])
    | (``recursion, #[X, R, body, _, x]) => some (mkAppN (Lean.mkConst ``recursionUpTo) #[X, R, go body, mkNatLit deepest, go x])
    | (c, args) => do
      guard (e.getAppFn.isConst && usesAny env [``whileLoop, ``whileLoop?, ``recursion] c)
      let value ← (env.find? c).bind (·.value?)
      return (go value).beta (args.map go)
where go := limitLoops env limit

/-- The passes a loop may take where Julia took `nanoseconds`: without optimization a pass
takes at least a cycle, so a call that ends in Julia ends within this limit. -/
def passes (nanoseconds : Nat) : Nat := 10000 + 10 * nanoseconds

structure Sample where
  /-- Julia's index before slow samples were left out. Standalone `julia_compare` needs only the arguments. -/
  index : Option Nat
  separate : Option Bool
  arguments : Array String
  result : String
  /-- What Julia returns without optimization, if that is something else. -/
  unoptimized : Option String
  nanoseconds : Nat
  deriving FromJson, ToJson

def number? (s : String) : Option Int := if s == "true" then some 1 else if s == "false" then some 0 else s.toInt?

def sampleArgument (ty a : Expr) : MetaM Expr := do
  if ty.isConstOf ``Bool then return ← mkAppM ``BEq.beq #[a, toExpr (1 : Int)]
  if ty.isConstOf ``Float then return mkApp (Lean.mkConst ``Float.ofBits) (mkApp (Lean.mkConst ``UInt64.ofInt) a)
  if ty.isConstOf ``Float32 then return mkApp (Lean.mkConst ``Float32.ofBits) (mkApp (Lean.mkConst ``UInt32.ofInt) a)
  return mkApp (Lean.mkConst (ty.constName! ++ `ofInt)) a

/-- How a run on known arguments ends: `T ⊕ End` for `run : Option (T ⊕ End)`. -/
partial def endOf (run : Expr) : MetaM Expr := do
  let run := run.consumeMData.headBeta
  let split (r : Expr) (left right : Expr → MetaM Expr) : MetaM Expr := do
    match (← kw r).getAppFnArgs with
    | (``Sum.inl, #[_, _, x]) => left x
    | (``Sum.inr, #[_, _, x]) => right x
    | _ => throwError "undecided end of a Julia sample"
  match run.getAppFnArgs with
  | (``ite, #[_, _, d, a, b]) =>
    let v ← kw d
    if v.isAppOf ``Decidable.isTrue then endOf a else
      if v.isAppOf ``Decidable.isFalse then endOf b else throwError "undecided Julia sample branch"
  | (``loop, #[X, T, body, x]) =>
    split (← endOf (← applyLoopBody body x))
      (split · (fun x => endOf (mkApp4 (Lean.mkConst ``loop) X T body x)) fun t => return mkApp3 (Lean.mkConst ``Sum.inl [0,0]) T endTy t)
      fun o => return mkApp3 (Lean.mkConst ``Sum.inr [0,0]) T endTy o
  | (``after, #[_, U, r, next]) =>
    split (← endOf r) (follow next) fun o => return mkApp3 (Lean.mkConst ``Sum.inr [0,0]) U endTy o
  | (``applied, #[_, _, body, x]) => endOf (body.beta #[x])
  | (``recursion, #[_, _, body, _, x]) => endOf (body.beta #[run.appFn!, x])
  | (``Option.some, #[_, result]) => return result
  | _ => throwError "no end in Julia sample"
where
  /-- What follows the end `t` of a call. -/
  follow (next t : Expr) : MetaM Expr := do
    let (``Sum.elim, #[_, _, _, k, next]) := next.consumeMData.getAppFnArgs | throwError "unexpected end of a call"
    match (← kw t).getAppFnArgs with
    | (``Sum.inl, #[_, _, x]) => endOf (k.beta #[x])
    | (``Sum.inr, #[_, _, t]) => follow next t
    | _ => throwError "undecided end of a call"

/-- Recover the actual return payload from the checked run. Lean's `Float` alone
cannot tell whether Julia preserved the sign of a NaN through an exact operation. -/
def rawReturn (run : Expr) : MetaM Expr := do
  let (``Sum.inr, #[_, _, o]) := (← endOf run).getAppFnArgs | throwError "Julia sample did not end"
  let some v := returned? o | throwError "Julia sample did not return a value"
  let (``Val.bits, #[_, _, b]) := v.getAppFnArgs | throwError "Julia sample did not return a number"
  return b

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

/-- A result where each `NaN:123` is `NaN`. -/
def withoutPayloads (s : String) : String :=
  let drop (nan s : String) : String := match s.splitOn (nan ++ ":") with
    | first :: rest => rest.foldl (init := first) fun out part => out ++ nan ++ (part.dropWhile Char.isDigit).toString
    | [] => s
  drop "NaN32" (drop "NaN" s)

private def sampleChoice (negative : Bool) (raw : Nat) : NaNChoice :=
  some fun _ => (negative, raw)

/-- Is `ty` the type of an argument `fused`? -/
def isFused (ty : Expr) : Bool := ty.isArrow && ty.bindingDomain!.isConstOf ``Nat && ty.bindingBody!.isConstOf ``Bool

/-- The arguments of `fusedBy` for the ways in which compiled code may round the `muladd`s of a run: all once, all
twice, any way for the first ten, and patterns that repeat, for loops. -/
def roundings : List (Nat × Nat) :=
  (0, 0) :: (1, 1) :: (List.range 1023).map (0, · + 1) ++
    [2, 3, 4, 5, 6].flatMap fun period => (List.range (2 ^ period - 2)).map (period, · + 1)

def roundingE (r : Nat × Nat) : Expr := mkApp2 (Lean.mkConst ``fusedBy) (mkNatLit r.1) (mkNatLit r.2)

/-- Try the target's default choice first. Arithmetic may produce either sign of the
observed NaN payload, but later operations such as `abs` still have to match exactly. -/
def compareText (name : Name) (args : MetaM (Option (Array Expr))) (julia lean : String) (rounding : Nat × Nat := (0, 0)) : MetaM Bool := do
  -- Inside a tuple or a struct, accept any NaN for a NaN.
  unless lean == "NaN" || lean == "NaN32" do return julia == lean || withoutPayloads julia == withoutPayloads lean
  let some raw := nanBits? julia lean | return false
  let some args ← args | return true
  let proof := Lean.mkConst (name ++ `_run)
  -- The proof holds whether two allocations share an address or not, and for every text.
  let never := Lean.mkConst ``neverSame
  let sizes ← mkNone (← whnf (Lean.mkConst ``MemcmpSizes)).appArg!
  let args := #[← mkNone (← inferType never), never, Lean.mkConst ``emptyText, sizes] ++ args
  let matchesRaw (choice : Expr) : MetaM Bool := do
    let run ← inferType (mkAppN (mkApp3 proof choice (toExpr true) (roundingE rounding)) args)
    let b ← rawReturn run.appArg!
    let bits ← kw (← mkAppM ``BitVec.toNat #[b])
    return bits.rawNatLit? == some raw
  let option ← whnf (← inferType proof).bindingDomain!
  if ← matchesRaw (← mkNone option.appArg!) then return true
  for neg in [false, true] do
    if ← matchesRaw (mkApp2 (Lean.mkConst ``sampleChoice) (toExpr neg) (mkNatLit raw)) then return true
  return false

/-! Samples are lists of numbers: the fields of a struct in order, and the position of a constructor before its value. -/

/-- The string whose bytes are the digits of `n` in base 256 after the first one, which is 1. -/
def textOfNumber (n : Int) : String :=
  let rec bytes (n : Nat) (after : List UInt8) : List UInt8 := if n < 256 then after else bytes (n / 256) (.ofNat (n % 256) :: after)
  (String.fromUTF8? ⟨(bytes n.toNat []).toArray⟩).getD ""

abbrev SampleReader (α : Type) := List Int → α × List Int
def readNumber {α : Type} (f : Int → α) : SampleReader α := fun l => (f (l.headD 0), l.tail)
def readConstant {α : Type} (a : α) : SampleReader α := fun l => (a, l)
def readThen {α β : Type} (r : SampleReader α) (next : α → SampleReader β) : SampleReader β := fun l => next (r l).1 (r l).2
def readCase {α : Type} (first : SampleReader α) (others : List (SampleReader α)) : SampleReader α := fun l =>
  ((first :: others).getD (l.headD 0).toNat first) l.tail

/-- A vector: its length, and then its elements. -/
def readMany {α : Type} (r : SampleReader α) : SampleReader (Array α) := fun l => go (l.headD 0).toNat l.tail #[]
where go : Nat → List Int → Array α → Array α × List Int
  | 0, l, xs => (xs, l)
  | n + 1, l, xs => go n (r l).2 (xs.push (r l).1)

/-- Two dimensions followed by the elements in column order. -/
def readMatrix {α : Type} (r : SampleReader α) : SampleReader (JuliaMatrix α) :=
  readThen (readNumber Int.toNat) fun rows => readThen (readNumber Int.toNat) fun cols => fun l =>
    let rec go : (n : Nat) → List Int → (xs : Array α) → xs.size + n = rows * cols → JuliaMatrix α × List Int
      | 0, l, xs, h => (⟨rows, cols, xs, h⟩, l)
      | n + 1, l, xs, h => go n (r l).2 (xs.push (r l).1) (by rw [Array.size_push]; omega)
    go (rows * cols) l #[] (Nat.zero_add _)

/-- A reference slot: 0 for an unset slot, 1 followed by the value otherwise. -/
def readSlot {α : Type} (r : SampleReader α) : SampleReader (Option α) :=
  readCase (readConstant none) [readThen r fun x => readConstant (some x)]

def readMemory {α : Type} (r : SampleReader α) : SampleReader (JuliaMemory α) :=
  readThen (readMany r) fun xs => readConstant ⟨xs⟩

/-- The function that reads a value of the type `t`: `SampleReader t` -/
partial def DataTy.reader (t : DataTy) : MetaM Expr := do
  let whole (parts : List DataTy) (make : List Expr → Expr) : MetaM Expr := do
    let rec go : List DataTy → List Expr → MetaM Expr
      | [], xs => mkAppM ``readConstant #[make xs.reverse]
      | t :: rest, xs => do
        let next ← withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (← go rest (x :: xs))
        mkAppM ``readThen #[← t.reader, next]
    go parts []
  match t with
  | .prim p => withLocalDeclD `n (Lean.mkConst ``Int) fun n => do mkAppM ``readNumber #[← mkLambdaFVars #[n] (← sampleArgument p.E n)]
  | .bits name p => withLocalDeclD `n (Lean.mkConst ``Int) fun n => do
      mkAppM ``readNumber #[← mkLambdaFVars #[n] (mkApp (Lean.mkConst (name ++ `mk)) (← sampleArgument p.E n))]
  | .string => mkAppM ``readNumber #[Lean.mkConst ``textOfNumber]
  | .symbol => withLocalDeclD `n (Lean.mkConst ``Int) fun n => do
      mkAppM ``readNumber #[← mkLambdaFVars #[n] (mkApp (Lean.mkConst ``JuliaSymbol.mk) (mkApp (Lean.mkConst ``textOfNumber) n))]
  | .vector e | .matrix e => do
    let some a ← DataTy.of? e.E | throwError "a sample of the type {e.E}"
    mkAppM (if t matches .matrix _ then ``readMatrix else ``readMany) #[← a.reader]
  | .memory e => do
    let some t ← DataTy.of? e.E | throwError "a sample of the type {e.E}"
    let reader ← t.reader
    let slot ← if e.memoryElem.isAppOf ``Option then mkAppM ``readSlot #[reader] else pure reader
    mkAppM ``readMemory #[slot]
  | .nothing => mkAppM ``readConstant #[Lean.mkConst ``Unit.unit]
  | .typeValue name => mkAppM ``readConstant #[Lean.mkConst (name ++ `mk)]
  | .tuple parts => whole parts fun xs => tupleE ((parts.map (·.E)).zip xs)
  | .struct name _ parts => whole parts fun xs => mkAppN (Lean.mkConst (name ++ `mk)) xs.toArray
  | .cases _ alternatives =>
    let readers ← alternatives.mapM fun (c, t) => do
      unless (← inferType c).isForall do return ← mkAppM ``readConstant #[c]
      let next ← withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (← mkAppM ``readConstant #[mkApp c x])
      mkAppM ``readThen #[← t.reader, next]
    let first :: others := readers | throwError "a type without constructors"
    mkAppM ``readCase #[first, ← mkListLit (← inferType first) others]
  | _ => throwError "a sample of the type {t.E}"

def resultTextType : Expr := mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``String)

/-- `none` only for `.error .undefined`. Otherwise the text of `outcome` in `translator/import.jl`:
what Julia returns, and after a return the contents of every argument that has objects, changed or not. -/
partial def resultText (m : JuliaMethod) (args : Array Expr) (value : Expr) : MetaM Expr := do
  let described (r : Expr) : MetaM Expr := do
    let some effect := m.effect | mkAppM ``JuliaText.text #[r]
    let types := componentTypes effect.parts.length (← inferType r)
    let parts := effect.parts.zip (projections types r)
    let returned ← match effect.returned with
      | .nothing => pure (mkStrLit "nothing")
      | .value | .argument _ => mkAppM ``JuliaText.text #[parts.head!.2]
    let mut texts := [returned]
    for a in args, i in [0:args.size] do
      let ty ← inferType a
      let hasObjects ← match ← viewOf? ty with
        | some view => pure view.hasObjects
        | none => pure ((← DataTy.of? ty).any (·.hasObjects))
      if hasObjects then
        texts := mkStrLit s!"; argument {i + 1} is then " :: texts
        texts := (← mkAppM ``JuliaText.text #[(parts.lookup (some i)).getD a]) :: texts
    mkAppM ``String.join #[← mkListLit (Lean.mkConst ``String) texts.reverse]
  let rec inside (value : Expr) : MetaM Expr := do
    let ty ← whnfR (← inferType value)
    let wrap (f : Name) (ty : Expr) : MetaM Expr := do
      let text ← withLocalDeclD `r ty fun r => do mkLambdaFVars #[r] (← inside r)
      mkAppM f #[text, value]
    match ty.getAppFnArgs with
    | (``Option, #[ty]) => wrap ``loopText ty
    | (``Except, #[_, ty]) => wrap ``exceptionText ty
    | (``ExceptT, #[_, _, _]) => inside (← mkAppM ``ExceptT.run #[value])
    | _ => mkSome (Lean.mkConst ``String) (← described value)
  inside value

/-- Compile the method once, with the choices for `muladd`, the numbers in the arguments and the loop limit as
parameters. -/
unsafe def sampleFunction (m : JuliaMethod) (value : Expr) (types : Array DataTy) (fuses : Bool) : MetaM ((Nat → Bool) → List Int → Nat → Option String) := do
  let inputs := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Int)
  let choice ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Bool)
  let f ← withLocalDeclD `fused choice fun fused => withLocalDeclD `numbers inputs fun xs => withLocalDeclD `limit (Lean.mkConst ``Nat) fun limit => do
    let rec go : List DataTy → Array Expr → MetaM Expr
      | [], args => do mkAppM ``readConstant #[← resultText m (args.extract (args.size - types.size)) ((limitLoops (← getEnv) limit value).beta args)]
      | t :: rest, args => do
        let next ← withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (← go rest (args.push x))
        mkAppM ``readThen #[← t.reader, next]
    let read ← go types.toList (if fuses then #[fused] else #[])
    mkLambdaFVars #[fused, xs, limit] (← mkAppM ``Prod.fst #[mkApp read xs])
  evalExpr ((Nat → Bool) → List Int → Nat → Option String)
    (← mkArrow choice (← mkArrow inputs (← mkArrow (Lean.mkConst ``Nat) resultTextType))) f

/-- Julia writes a tree in preorder, with a constructor index followed by its arguments.
Use the inductive declaration, rather than the heap layout, to read the sample. -/
private partial def readSample (ty : Expr) (tokens : List String) : MetaM (Expr × List String) := do
  let token :: rest := tokens | throwError "incomplete Julia sample for {ty}"
  if let some view ← viewOf? ty then
    let ctors ← view.ctors
    let some ctor := token.toNat?.bind (ctors[·]?) | throwError "unknown {ty} constructor number {token}"
    let ctor := view.ctor ctor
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

/-- Run one call against the source and project of the import. -/
def callJulia (folder : System.FilePath) (mode : String) (more : Array String) (seconds : Nat)
    (flags : Array String := #[]) : IO (Option Finished) := do
  let original ← IO.FS.readFile (folder / "path")
  let source := folder / "source" / (System.FilePath.mk original).fileName.getD "source.jl"
  let (cmd, args) ← juliaCommand (← IO.FS.readFile (folder / "project"))
  let translator ← translatorFolder
  let args := args ++ #["--startup-file=no"] ++ flags ++ #[(translator / "import.jl").toString]
  let run (more : Array String) (seconds : Nat) := runJobs #[{ name := `julia, needs := #[], start := spawn cmd (args ++ more) }] 1 seconds IO.checkCanceled
  -- Julia compiles the translator when it runs it for the first time, which takes longer than a call may.
  if let some library := translator.parent then
    unless ← (library / ".lake" / "build" / "julia").pathExists do discard <| run #["--compile"] 600
  let done ← run (#[mode, source.toString, original] ++ more) seconds
  return (done.find? `julia).getD none

/-- A previous call with undefined behaviour can damage the process that runs the samples. Repeat just
this input in a fresh Julia process for each optimization setting. -/
private def isolatedSample (folder : System.FilePath) (m : JuliaMethod) (s : Sample) : MetaM (Option Sample) := do
  let (some index, some separate) := (s.index, s.separate) | throwError "missing sample information for {m.signature}"
  let i := toString index
  let args := #[m.signature, i, i] ++ (if separate then #["separate"] else #[])
  let run (flags : Array String) : MetaM (Option (String × Nat)) := do
    let some f ← callJulia folder "--sample" args 20 flags | throwError "Julia timed out on sample {i} of {m.signature} in isolation"
    if f.exitCode != 0 then throwError "Julia crashed on sample {i} of {m.signature} in isolation (exit {f.exitCode})"
    for line in f.stdout.splitOn "\n" do
      match line.trimAscii.toString.splitOn "\t" with
      | ["error", _, reason] => throwError "Julia could not run sample {i} of {m.signature}: {reason}"
      | [j, ns, text] =>
        if j != i then continue
        if text == "skipped" then return none
        let some ns := ns.toNat? | throwError "invalid Julia timing for sample {i} of {m.signature}"
        return some (text, ns)
      | _ => continue
    throwError "Julia gave no result for sample {i} of {m.signature} in isolation"
  let optimized ← run #[]
  let unoptimized ← run #["-O0"]
  match optimized, unoptimized with
  | none, none => return none
  | some (result, nanoseconds), none | none, some (result, nanoseconds) =>
    return some { s with result, unoptimized := none, nanoseconds }
  | some (result, _), some (other, nanoseconds) =>
    if withoutPayloads result == withoutPayloads other then
      return some { s with result := other, unoptimized := none, nanoseconds }
    return some { s with result, unoptimized := some other, nanoseconds }

private structure Comparisons where
  compared : Nat := 0
  undefined : Nat := 0
  likely : Nat × Nat := (0, 0)

/-- Only a defined result can disagree. An isolated call is authoritative only for the import's own
samples, never for a file the user supplied to `julia_compare`. -/
private def compareSample (folder : System.FilePath) (m : JuliaMethod) (s : Sample) (counts : Comparisons)
    (fuses : Bool) (run : Nat → Option String)
    (compare : Sample → String → MetaM (Except MessageData Comparisons)) : MetaM Comparisons := do
  let check (s : Sample) : MetaM (Except MessageData Comparisons) := do
    let some text := run s.nanoseconds | return .ok { counts with undefined := counts.undefined + 1 }
    if s.result == "crashes" || s.unoptimized == some "crashes" then
      return .error m!"Julia crashed at {m.call}({", ".intercalate s.arguments.toList})"
    if let (false, some other) := (fuses, s.unoptimized) then
      return .error m!"Julia gives different results with and without optimization at \
        {m.call}({", ".intercalate s.arguments.toList}): {s.result} and {other}"
    compare s text
  match ← check s with
  | .ok counts => return counts
  | .error reason =>
    if m.undefined.isEmpty || m.module != (← getMainModule) then throwError reason
    let some fresh ← isolatedSample folder m s | return counts
    match ← check fresh with
    | .ok counts => return counts
    | .error reason => throwError reason

/-- Check the readable recursive functions directly. The primitive executor's `_run`
uses a different argument list and knows nothing about addresses on a heap. -/
private unsafe def compareTrees (folder : System.FilePath) (m : JuliaMethod) (types : Array Expr) (samples : Array Sample) : MetaM Comparisons := do
  let calls ← samples.mapM fun s => do
    unless s.arguments.size == types.size do throwError "wrong number of arguments to `{m.name}`"
    let args ← types.mapIdxM fun i ty => do
      let (arg, rest) ← readSample ty (s.arguments[i]!.splitOn ",")
      unless rest.isEmpty do throwError "extra data in the Julia sample for {ty}"
      return arg
    resultText m args (mkAppN (Lean.mkConst m.name) args)
  let results ← evalExpr (Array (Option String)) (mkApp (Lean.mkConst ``Array [0]) resultTextType) (← mkArrayLit resultTextType calls.toList)
  let mut counts : Comparisons := {}
  for s in samples, result in results do
    counts ← compareSample folder m s counts false (fun _ => result) fun s text => do
      unless text == s.result || withoutPayloads text == withoutPayloads s.result && !(text == "NaN" || text == "NaN32") || ((text == "NaN" || text == "NaN32") && (nanBits? s.result text).isSome) do
        return .error m!"{m.name} disagrees with Julia at {m.call}({", ".intercalate s.arguments.toList}): {s.result} in Julia, {text} in Lean"
      return .ok { counts with compared := counts.compared + 1 }
  return counts

syntax (name := juliaCompare) "julia_compare " ident str : command

@[command_elab juliaCompare] unsafe def elabJuliaCompare : CommandElab := fun stx => do
  let `(julia_compare $name $file) := stx | throwUnsupportedSyntax
  let name := name.getId
  let some m := (juliaMethods.getState (← getEnv)).find? name | throwError "`{name}` is not imported"
  let some folder := (System.FilePath.mk (← getFileName)).parent | throwError "no folder"
  let file := folder / file.getString
  -- Julia may still be running the method. `import_julia` stops this process if Julia fails.
  for _ in [0:180000] do
    if ← file.pathExists then break
    IO.sleep 20
  let samples ← ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson? (α := Array Sample))
  if samples.isEmpty then
    throwError "no call of it ends quickly in Julia, so the import has nothing to compare it with"
  let counts ← runTermElabM fun _ => do
    let some value := (← getConstInfo name).value? | throwError "`{name}` has no value"
    let types ← forallTelescope (← inferType value) fun xs _ => xs.mapM fun x => do inferType x
    let fuses := types[0]?.any isFused
    let types := if fuses then types.drop 1 else types
    if ← types.anyM fun ty => do return (← viewOf? ty).isSome then
      return ← compareTrees folder m types samples
    let parts ← types.mapM fun ty => do
      let some t ← DataTy.of? ty | throwError "`{ty}` does not stand for a Julia type"
      return t
    let plain := parts.all (· matches .prim _)
    let run ← sampleFunction m value parts fuses
    let recursive := usesAny (← getEnv) [``recursion] name
    let mut counts : Comparisons := {}
    for s in samples do
      unless s.arguments.size == types.size do throwError "wrong number of arguments to `{name}`"
      let args ← (s.arguments.toList.flatMap fun a => (a.splitOn ",").filter (!·.isEmpty)).mapM fun a => do
        let some n := number? a | throwError "`{a}` is not a number"
        return n
      -- Compiled code mostly rounds in the same way for all arguments.
      let eval (ns : Nat) := run (fusedBy counts.likely.1 counts.likely.2) args (passes ns)
      counts ← compareSample folder m s counts fuses eval fun s text => do
        -- Julia has another limit, and compiled code can leave out memory that nothing uses.
        if text == "throws Core.OutOfMemoryError" then return .ok counts
        -- Too many calls inside each other to repeat them here.
        if recursive && text == notEnded then return .ok counts
        let actualArgs : MetaM (Option (Array Expr)) := if !plain then pure none else some <$> types.mapIdxM fun i ty => do
          if ty.isConstOf ``Float then return rawArgument 64 args[i]!.toNat
          if ty.isConstOf ``Float32 then return rawArgument 32 args[i]!.toNat
          sampleArgument ty (toExpr args[i]!)
        let mut likely := counts.likely
        for julia in #[s.result] ++ s.unoptimized.toArray do
          if ← compareText name actualArgs julia text counts.likely then continue
          let other ← if !fuses then pure none else roundings.findM? fun r => do
            let some other := run (fusedBy r.1 r.2) args (passes s.nanoseconds) | return false
            compareText name actualArgs julia other r
          if let some r := other then
            likely := r
            continue
          let shown := types.mapIdx fun i ty =>
            if ty.isConstOf ``Float then floatArgument 64 args[i]!.toNat
            else if ty.isConstOf ``Float32 then floatArgument 32 args[i]!.toNat
            else s.arguments[i]!
          return .error m!"{name} disagrees with Julia at {m.call}({", ".intercalate shown.toList}): {said julia} in Julia, {said text} in Lean\
            {if fuses then ", and no other rounding of its `muladd`s gives Julia's result" else ""}"
        return .ok { counts with compared := counts.compared + 1, likely }
    return counts
  if counts.undefined == samples.size then
    throwError "`{name}` returns `undefined` on every sample, so there is nothing to compare with Julia.{m.undefinedSites}"
  if m.module == (← getMainModule) then
    IO.FS.writeFile (file.withExtension "compared") (toString counts.compared)
where
  said (s : String) : String := if s.startsWith "throws" || s.startsWith "does" then s!"it {s}" else s!"it is {s}"

end Import
end J2L
