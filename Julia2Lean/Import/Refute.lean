import Lean.Elab.Tactic.BVDecide
import Std.Tactic.BVDecide
import Julia2Lean.Import.Files
import Julia2Lean.Import.Method
import Julia2Lean.Import.View

/-!
# `refute`: find an input that breaks a law

On a goal `¬∀ a b ..., P`, `refute` finds values that make `P` false, and proves the goal. On
a goal `P` about the variables `a b ...` it only reports the values: the law is false.

It tries extreme and small values and the constants of the law, then asks the SAT solver
behind `bv_decide`. The proof only uses the kernel's evaluation of `P` at the values found.
Then real Julia runs the imported functions that the law mentions on these values.
-/

namespace J2L.Refute

open Lean Meta Elab Tactic
open Lean.Meta.Tactic.BVDecide

def width? (ty : Expr) : Option (Nat × Name × Bool) := do
  let .const n _ := ty | none
  if n == ``Bool then return (1, n, false)
  if n == ``Float then return (64, n, false)
  if n == ``Float32 then return (32, n, false)
  let p ← Import.prims.find? (·.type == n)
  return (p.width, n, p.signed)

/-- The number with the given bits. -/
def number (signed : Bool) (width bits : Nat) : Int :=
  if signed && bits ≥ 2 ^ (width - 1) then (bits : Int) - 2 ^ width else bits

/-- The value with the given bits, as a numeral. -/
def ofBits (ty : Expr) (bits : Nat) : MetaM Expr := do
  let some (w, n, signed) := width? ty | throwError "refute: unsupported type {ty}"
  if n == ``Bool then return toExpr (bits == 1)
  -- Keep the input bits in the term even when the kernel identifies two NaNs.
  if n == ``Float then return mkApp (mkConst ``Float.ofBits) (toExpr bits.toUInt64)
  if n == ``Float32 then return mkApp (mkConst ``Float32.ofBits) (toExpr bits.toUInt32)
  let k := number signed w bits
  if k < 0 then mkAppM ``Neg.neg #[← mkNumeral ty k.natAbs] else mkNumeral ty k.natAbs

/-- The numerals in `e`. -/
def constants (e : Expr) : List Nat :=
  ((e.foldlM (m := StateM (List Nat)) (init := ()) fun _ e => do
    if let some n := e.rawNatLit? then modify (n :: ·)).run []).2.eraseDups

/-- Both signs of zero, infinity, the largest finite value, the smallest subnormal and
the smallest normal, plus NaN, small numbers, constants from the law and random bits. -/
def floatSamples (w : Nat) (constants literals : List Nat) (count seed : Nat) : List Nat := Id.run do
  let sign := 2 ^ (w - 1)
  let normal := 2 ^ (if w == 64 then 52 else 23)
  let inf := sign - normal
  let one := sign / 2 - normal
  let two := one + normal
  let three := two + normal / 2
  let nan := inf + normal / 2
  let edges := [0, sign, nan, sign + nan, nan + 1, one, sign + one, inf, sign + inf,
                inf - 1, sign + inf - 1, 1, sign + 1, normal, sign + normal,
                two, sign + two, three, sign + three, one - 1, one + 1]
  let near := constants.flatMap fun c =>
    [if w == 64 then (Float.ofNat c).toBits.toNat else (Float32.ofNat c).toBits.toNat, c]
  if count ≤ edges.length then return edges.take count
  let fixed := (edges ++ literals ++ near.filter (· < 2 ^ w)).eraseDups.take
    (max (edges.length + literals.length) (count - count / 6) |>.min count)
  let mut rng := mkStdGen seed
  let mut random := []
  for _ in [fixed.length:count] do
    let (x, next) := randNat rng 0 (2 ^ w - 1)
    rng := next
    random := x :: random
  return fixed ++ random

def samples (ty : Expr) (constants literals : List Nat) (count : Nat) (seed := 0) : MetaM (List Expr) := do
  let some (w, n, _) := width? ty | throwError "refute: unsupported type {ty}"
  if w == 1 then return ← [0, 1].mapM (ofBits ty)
  if n == ``Float || n == ``Float32 then
    return ← (floatSamples w constants literals count seed).mapM (ofBits ty)
  let h := 2 ^ (w - 1)
  let near := constants.flatMap fun c => [c, c + 1, c - 1, 2 ^ w - c]
  let all := ([0, 1, 2 ^ w - 1, h - 1, h, 2, 3] ++ near ++ [h / 2, h / 2 + 1, h - 2, h + 1] ++ List.range 200).filter (· < 2 ^ w) |>.eraseDups
  (all.take count).mapM (ofBits ty)

/-- The choices for `muladd` that `refute` tries, as in `fusedBy`. -/
def roundingSamples : List (Nat × Nat) := (0, 0) :: (1, 1) :: (List.range 6).map (0, · + 1)

def rounding? (e : Expr) : Option (Nat × Nat) := do
  let (``Import.fusedBy, #[period, twice]) := e.getAppFnArgs | none
  return (← period.nat?, ← twice.nat?)

def roundingText : Nat × Nat → String
  | (0, 0) => "every `muladd` rounds once"
  | (1, 1) => "every `muladd` rounds twice"
  | (_, twice) => s!"of the `muladd`s that run, number {" and ".intercalate (((List.range 10).filter twice.testBit).map fun i =>
      toString (i + 1))} rounds twice, the others once"

/-- Grow two layers over the leaves. Cycle through the field samples rather than
taking a Cartesian product at every node, and offset siblings to vary the shape. -/
private def inputSamples (ty : Expr) (nums : List Nat) (literals : List (Name × Nat))
    (count seed : Nat) : MetaM (List Expr) := do
  let primitive := fun t k => samples t nums
    (literals.filterMap fun (n, b) => if t.isConstOf n then some b else none) k seed
  if Import.isFused ty then return roundingSamples.map Import.roundingE
  let some view ← Import.viewOf? ty | return ← primitive ty count
  let ctors := (← getConstInfoInduct view.type).ctors
  let n := max 3 (min 12 (count / (2 * ctors.length)))
  let mut trees := #[]
  let mut children := #[]
  for depth in [:3] do
    let mut batches := #[]
    for ctor in ctors do
      let fields ← forallTelescope (← getConstInfoCtor ctor).type fun xs _ => xs.mapM inferType
      if fields.contains ty != (depth > 0) then continue
      let mut columns := #[]
      let mut child := 0
      for t in fields do
        if t == ty then
          columns := columns.push (children, child)
          child := child + 1
        else
          columns := columns.push ((← primitive t n).toArray, 0)
      let batch := (Array.range (if fields.isEmpty then 1 else n)).map fun i =>
        let stride := if i % 4 < 2 then 1 else 0
        mkAppN (mkConst ctor) (columns.map fun (xs, offset) => xs[(i + stride * offset) % xs.size]!)
      batches := batches.push batch
    if batches.isEmpty then break
    children := #[]
    for i in [:n] do
      for batch in batches do
        if let some t := batch[i]? then children := children.push t
    trees := trees ++ children
  if trees.isEmpty then throwError "refute: no finite sample of {ty}"
  return trees.toList

/-- Read the kernel's bits, including its unique encoding of NaN. -/
def valueBits? (w : Nat) (n : Name) (v : Expr) : MetaM (Option Nat) := do
  let bits :=
    if n == ``Float then mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``Float.toBits) v)
    else if n == ``Float32 then mkApp (mkConst ``UInt32.toNat) (mkApp (mkConst ``Float32.toBits) v)
    else mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) (mkApp (mkConst (n ++ `toBitVec)) v)
  let .ok bits := Kernel.whnf (← getEnv) (← getLCtx) bits | return none
  return bits.rawNatLit?

/-- A decimal literal is one candidate, not its mantissa and exponent separately. -/
def floatLiterals (e : Expr) : MetaM (List (Name × Nat)) := do
  e.foldlM (init := []) fun found v => do
    let a := if v.isAppOfArity ``Neg.neg 3 then v.appArg! else v
    let (``OfScientific.ofScientific, #[ty, _, _, _, _]) := a.getAppFnArgs | return found
    let some (w, n, _) := width? ty | return found
    unless (n == ``Float || n == ``Float32) && !v.hasLooseBVars do return found
    let some bits ← valueBits? w n v | return found
    return (n, bits) :: found

/-- `call`, an imported function on numerals whose body is a loop or calls itself: its value `some v`, if the
call ends soon, with a proof of `call = some v`. -/
partial def loopValue? (call : Expr) : MetaM (Option (Expr × Expr)) := do
  let some e ← unfoldDefinition? call | return none
  let rec go (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match e.getAppFnArgs with
    | (``ite, #[_, _, inst, a, b]) =>
      let .ok d := Kernel.whnf (← getEnv) (← getLCtx) inst | return none
      if d.isAppOf ``Decidable.isTrue then go a else if d.isAppOf ``Decidable.isFalse then go b else return none
    | (``whileLoop, #[X, R, step, x]) =>
      for n in [20, 200, 2000] do
        let run := mkAppN (mkConst ``whileLoopUpTo) #[X, R, step, mkRawNatLit n, x]
        let .ok v := Kernel.whnf (← getEnv) (← getLCtx) run | return none
        let (``Option.some, #[_, r]) := v.getAppFnArgs | continue
        let r ← literal R r
        let v := mkApp2 (mkConst ``Option.some [0]) R r
        let h := mkAppN (mkConst ``whileLoop_eq) #[X, R, step, x, r, mkRawNatLit n, ← mkEqRefl v]
        return some (v, mkApp2 (mkConst ``id [0]) (← mkEq call v) h)
      return none
    | (``recursion, #[X, R, body, mono, x]) =>
      -- With two calls in the body, the work can double with the depth.
      let depths := if calls body.bindingBody! 0 > 1 then [12] else [20, 200, 2000]
      for n in depths do
        let run := mkAppN (mkConst ``recursionUpTo) #[X, R, body, mkRawNatLit n, x]
        let .ok v := Kernel.whnf (← getEnv) (← getLCtx) run | return none
        let (``Option.some, #[_, r]) := v.getAppFnArgs | continue
        let r ← literal R r
        let v := mkApp2 (mkConst ``Option.some [0]) R r
        let h := mkAppN (mkConst ``recursion_eq) #[X, R, body, mono, x, r, mkRawNatLit n, ← mkEqRefl v]
        return some (v, mkApp2 (mkConst ``id [0]) (← mkEq call v) h)
      return none
    | (c, _) =>
      unless e.getAppFn.isConst && Import.usesAny (← getEnv) [``whileLoop, ``recursion] c do return none
      let some e ← unfoldDefinition? e | return none
      go e.headBeta
  go e.headBeta
where
  /-- How often the variable `i` occurs. -/
  calls (e : Expr) (i : Nat) : Nat := match e with
    | .bvar j => if i == j then 1 else 0
    | .app f a => calls f i + calls a i
    | .lam _ d b _ | .forallE _ d b _ => calls d i + calls b (i + 1)
    | .letE _ t v b _ => calls t i + calls v i + calls b (i + 1)
    | .mdata _ e | .proj _ _ e => calls e i
    | _ => 0
  /-- A computed number as a numeral. -/
  literal (ty r : Expr) : MetaM Expr := do
    let some (w, n, _) := width? ty | return r
    if w == 1 then return r
    let some k ← valueBits? w n r | return r
    ofBits ty k

/-- The calls of imported functions in `e` whose arguments have no variables, innermost first. -/
def importedCalls (e : Expr) (replay := false) : MetaM (Array (Expr × JuliaMethod)) := do
  let methods := juliaMethods.getState (← getEnv)
  let rec go (e : Expr) (found : Array (Expr × JuliaMethod)) (applied := false) : Array (Expr × JuliaMethod) :=
    let found := match e with
      | .app f a => go a (go f found true)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d found)
      | .mdata _ b => go b found applied
      | .proj _ _ b => go b found
      | _ => found
    if applied then found else match e.getAppFn.consumeMData with
    | .const c _ => match methods.find? c with
      | some m => if found.any (·.1 == e) then found else found.push (e, m)
      | none => found
    | _ => found
  -- A function without all its arguments is not a call.
  (go e #[]).filterM fun (e, m) => do
    if e.hasLooseBVars || e.hasFVar || (← whnf (← inferType e)).isForall then
      if replay then throwError "refute: could not run `{m.call}` in Julia: it is not applied to concrete arguments"
      return false
    return true

/-- A proof of `¬q` from the equations `f.eq` of the imported functions in `q`. The kernel cannot evaluate the
functions that Lean defines by well-founded recursion. -/
def byEquations? (q : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let mut thms ← getSimpTheorems
  let mut todo := q.getUsedConstants.toList
  let mut seen : NameSet := {}
  while true do
    let f :: rest := todo | break
    todo := rest
    let some eq := env.find? (f ++ `eq) | continue
    unless eq.isTheorem && !seen.contains f do continue
    seen := seen.insert f
    thms ← thms.addConst (f ++ `eq)
    todo := eq.type.getUsedConstants.toList ++ todo
  if seen.isEmpty then return none
  let ctx ← Simp.mkContext { decide := true } (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← try simp q ctx (simprocs := #[← Simp.getSimprocs]) catch _ => return none
  unless r.expr.isFalse do return none
  return some (mkApp2 (mkConst ``of_eq_false) q (← r.getProof))

/-- Is `body` false at `vs`, by evaluation? If so, a proof. -/
def disprove? (body : Expr) (vs : Array Expr) : MetaM (Option Expr) := do
  let p := body.instantiateRev vs
  -- Loops do not compute in the kernel: put their values in first.
  let mut q := p
  let mut h ← mkEqRefl p
  for (call, _) in ← importedCalls p do
    let some (v, hv) ← loopValue? call | continue
    let motive ← withLocalDeclD `x (← inferType call) fun x => do
      mkLambdaFVars #[x] (q.replace fun e => if e == call then some x else none)
    h ← mkEqTrans h (← mkCongrArg motive hv)
    q := motive.beta #[v]
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) q) | return none
  let .ok v := Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``Decidable.decide) q inst) | return none
  if v.isConstOf ``Bool.true then return none
  let no ← if v.isConstOf ``Bool.false then
      pure (mkApp3 (mkConst ``of_decide_eq_false) q inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)))
    else match ← byEquations? q with
      | some no => pure no
      | none => return none
  return some (← mkEqMPR (← mkCongrArg (mkConst ``Not) h) no)

partial def bySamples (tys : List (List Expr)) (body : Expr) (vs : Array Expr) : MetaM (Option (Array Expr × Expr)) := do
  match tys with
  | [] => return (← disprove? body vs).map (vs, ·)
  | values :: tys =>
    for v in values do
      if let some r ← bySamples tys body (vs.push v) then return some r
    return none

/-- Inline primitive methods to expose their loops. Keep recursive functions by name:
the compiler can run them but cannot compile their unfolded recursors. -/
def unfoldImported (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let methods := juliaMethods.getState env
  let views := juliaViews.getState env
  let rec hasView : Expr → Bool
    | .forallE _ ty b _ => views.contains ty.getAppFn.constName || hasView b
    | _ => false
  return e.replace fun e => do
    let .const c _ := e | none
    guard (methods.contains c)
    let info ← env.find? c
    guard (!hasView info.type)
    info.value?

/-- Compiled evaluation filters the Cartesian product. Only `disprove?` can certify a
counterexample: in particular, compiled arithmetic may keep a different NaN payload. -/
unsafe def byFloatSamples (values : List (List Expr)) (body : Expr) : MetaM (Option (Array Expr × Expr)) := do
  let columns := values.map List.toArray
  -- Every choice for `muladd` meets every sample of the numbers.
  let isChoice (col : Array Expr) : Bool := (rounding? col[0]!).isSome
  let choices := columns.foldl (fun n col => if isChoice col then n * col.size else n) 1
  -- At high arity a Cartesian product would be enormous. Each column still
  -- visits its entire edge set, followed by independently seeded random bits.
  let product := (columns.filter (!isChoice ·)).length ≤ 3
  let predicate ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    let mut choice := mkApp2 (mkConst ``Nat.mod) i (mkNatLit choices)
    let mut index := mkApp2 (mkConst ``Nat.div) i (mkNatLit choices)
    let mut args := #[]
    for col in columns do
      let size := mkNatLit col.size
      let pos := mkApp2 (mkConst ``Nat.mod) (if isChoice col then choice else index) size
      let xs ← mkArrayLit (← inferType col[0]!) col.toList
      args := args.push (← mkAppM ``Array.getD #[xs, pos, col[0]!])
      if isChoice col then choice := mkApp2 (mkConst ``Nat.div) choice size
      else if product then index := mkApp2 (mkConst ``Nat.div) index size
    let limited := Import.limitLoops (← getEnv) (mkRawNatLit 2000) (← unfoldImported body)
    let p := limited.instantiateRev args
    let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) |
      throwError "refute: Lean cannot decide this law on samples. Use a Boolean comparison for types without DecidableEq."
    mkLambdaFVars #[i] (mkApp2 (mkConst ``Decidable.decide) p inst)
  let holds ← evalExpr (Nat → Bool) (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) predicate
  let trials := choices * (columns.filter (!isChoice ·)).foldl (fun n col => if product then n * col.size else max n col.size) 1
  let mut unproved := none
  for i in [0:trials] do
    if holds i then continue
    let mut choice := i % choices
    let mut index := i / choices
    let mut vs := #[]
    for col in columns do
      vs := vs.push col[(if isChoice col then choice else index) % col.size]!
      if isChoice col then choice := choice / col.size
      else if product then index := index / col.size
    if let some h ← disprove? body vs then return some (vs, h)
    unproved := unproved <|> some vs
  if let some vs := unproved then
    throwError "refute: this law is false when Lean runs it at {vs}, but Lean could not prove that"
  return none

def bySolver (tys : Array Expr) (body : Expr) : TermElabM (Option (Array Expr × Expr)) := do
  let decls := tys.mapIdx fun i ty => (Name.mkSimple s!"x{i}", ty)
  let unfolded ← Core.betaReduce (← unfoldImported body)
  let found ← withLocalDeclsDND decls fun xs => do
    let g ← mkFreshExprMVar (unfolded.instantiateRev xs)
    IO.FS.withTempFile fun _ lrat => do
      let ctx ← TacticContext.new lrat {}
      let params ← Grind.mkDefaultParams {}
      match ← Grind.GrindM.run (params := params) <| bvDecide' (.mvarIdTarget g.mvarId!) ctx with
      | .ok _ => return none
      | .error ce =>
        return some (← xs.mapM fun x => do
          let bits := ce.equations.findSome? fun (e, v) => if e.containsFVar x.fvarId! then some v.bv.toNat else none
          ofBits (← inferType x) (bits.getD 0))
  let some vs := found | return none
  return (← disprove? body vs).map (vs, ·)

/-! ## Asking Julia -/

/-- Preserve raw inputs and the actual result of each inner Julia call. Ordinary
Lean computations have the kernel's one encoding for NaN. -/
partial def argumentBits? (w : Nat) (n : Name) (v : Expr) : MetaM (Option Nat) := do
  -- Reduce projections and matches, but stop before `ofBits` erases the payload.
  let v ← withCanUnfoldPred (fun _ c => pure (c.name ∉ [``Float.ofBits, ``Float32.ofBits,
    ``Float.abs, ``Float32.abs, ``Float.neg, ``Float32.neg, ``Neg.neg])) (whnf v)
  if v.isAppOf ``Float.ofBits || v.isAppOf ``Float32.ofBits then
    let toNat := if w == 64 then ``UInt64.toNat else ``UInt32.toNat
    return (← Import.kw (mkApp (mkConst toNat) v.appArg!)).rawNatLit?
  if v.isAppOf ``Neg.neg || v.isAppOf ``Float.neg || v.isAppOf ``Float32.neg then
    return (← argumentBits? w n v.appArg!).map (Nat.xor · (2^(w-1)))
  if v.isAppOf ``Float.abs || v.isAppOf ``Float32.abs then
    return (← argumentBits? w n v.appArg!).map (· % 2^(w-1))
  valueBits? w n v

/-- The Julia argument and the corresponding argument to the checked run. -/
def juliaNumber (ty v : Expr) : MetaM (Option (String × Expr)) := do
  let some (w, n, signed) := width? ty | return none
  if n == ``Bool then
    let .ok v := Kernel.whnf (← getEnv) (← getLCtx) v | return none
    if v.isConstOf ``Bool.true then return some ("true", v)
    if v.isConstOf ``Bool.false then return some ("false", v)
    return none
  if n == ``Float || n == ``Float32 then
    let some bits ← argumentBits? w n v | return none
    return some (Import.floatArgument w bits, Import.rawArgument w bits)
  let some bits ← valueBits? w n v | return none
  let k := number signed w bits
  if n == ``Int64 then return some ((if k == -2 ^ 63 then "typemin(Int64)" else toString k), v)
  return some (s!"{n}({k})", v)

/-- Preorder tokens for Julia and the corresponding constructor expression for the reader. -/
private partial def treeText (v : Expr) (nested := false) : MetaM (String × String) := do
  let ty ← inferType v
  if let some (w, n, signed) := width? ty then
    if n == ``Bool then
      let some (s, _) ← juliaNumber ty v | throwError "refute: expected a Boolean, got {v}"
      return (if s == "true" then "1" else "0", s)
    if n == ``Float || n == ``Float32 then
      let some b ← argumentBits? w n v | throwError "refute: expected a float, got {v}"
      let x := if w == 64 then Float.ofBits b.toUInt64 else (Float32.ofBits b.toUInt32).toFloat
      if x.isNaN then return (toString b, "NaN")
      if x.isInf then return (toString b, if x < 0.0 then "-Inf" else "Inf")
      if x == 0.0 then return (toString b, if b == 0 then "0.0" else "-0.0")
      -- Lean prints only six fractional digits. Keep the bits if rounding changes the value.
      if let .inr decimal := JsonNumber.fromFloat? x then
        let y := decimal.toFloat
        if (if w == 64 then y else y.toFloat32.toFloat) == x then
          let text := toString decimal
          return (toString b, if text.contains '.' then text else text ++ ".0")
      return (toString b, Import.floatArgument w b)
    let some b ← valueBits? w n v | throwError "refute: expected an integer, got {v}"
    let s := toString (number signed w b)
    return (s, s)
  let v ← whnf v
  let .const name _ := v.getAppFn | throwError "refute: expected a constructor, got {v}"
  let ctor ← getConstInfoCtor name
  let fields ← v.getAppArgs.mapM (treeText · true)
  let wire := ",".intercalate (toString ctor.cidx :: fields.toList.map Prod.fst)
  let text := " ".intercalate (ctor.name.getString! :: fields.toList.map Prod.snd)
  return (wire, if nested && !fields.isEmpty then s!"({text})" else text)

/-- Reinsert a NaN that Julia actually returned, including successful loops and
methods that can throw. Outer calls receive these bits, not a fresh NaN. -/
private partial def nanResult (ty : Expr) (raw : Nat) : MetaM Expr := do
  match ty.getAppFnArgs with
  | (``Option, #[t]) => mkSome t (← nanResult t raw)
  | (``Except, #[err, t]) => return mkApp3 (mkConst ``Except.ok [0, 0]) err t (← nanResult t raw)
  | _ => ofBits ty raw

/-- How long Julia may take for the calls of a counterexample, in seconds. -/
def patience : Nat := 20

/-- What Julia says about each call of an imported function in `p`: a line of text. -/
unsafe def askJulia (p : Expr) (trees : Array (Expr × Name) := #[]) : TermElabM (Array MessageData) := do
  let mut lines := #[]
  let mut doubts : Array String := #[]
  let mut results : Std.HashMap Expr Expr := {}
  for (e, m) in ← importedCalls (← Core.betaReduce p) true do
    let actual := e.replace results.get?
    let mut arguments := #[]
    let mut names := #[]
    let mut rawArgs := #[]
    let mut rounding := none
    for a in actual.getAppArgs do
      let ty ← inferType a
      if Import.isFused ty then
        rounding := some ((rounding? a).getD (0, 0))
        continue
      if let some view ← Import.viewOf? ty then
        let (wire, text) ← treeText a
        arguments := arguments.push s!"Main.J2LImport.treeinput({repr view.type.toString},\"{wire}\")"
        let vars := trees.filter (·.1 == a)
        names := names.push (if vars.size == 1 then vars[0]!.2.toString else text)
      else
        let some (arg, bits) ← juliaNumber ty a |
          throwError "could not run `{m.call}` in Julia: an argument did not reduce to a number or Boolean"
        arguments := arguments.push arg
        names := names.push arg
        rawArgs := rawArgs.push bits
    let call := s!"{m.call}({", ".intercalate arguments.toList})"
    let treeCall := rawArgs.size != arguments.size
    let result (args : Array Expr) : MetaM Expr := do
      if treeCall then return actual
      let some value := (← getConstInfo m.name).value? | throwError "`{m.name}` has no value"
      mkAppM ``JuliaText.text #[(Import.limitLoops (← getEnv) (mkRawNatLit 1000000) value).beta args]
    let text ← if treeCall then mkAppM ``JuliaText.text #[actual] else result actual.getAppArgs
    let inLean ← evalExpr String (mkConst ``String) text
    let folder := (← findOLean m.module).parent.getD "."
    let original ← IO.FS.readFile (folder / "path")
    let source := folder / "source" / (System.FilePath.mk original).fileName.getD "source.jl"
    let (cmd, args) ← Import.juliaCommand (← IO.FS.readFile (folder / "project"))
    let translator ← Import.translatorFolder
    let args := args ++ #["--startup-file=no", (translator / "import.jl").toString, "--call", source.toString, original, call]
    let done ← Import.runJobs #[{ name := `julia, needs := #[], start := Import.spawn cmd args }] 1 patience IO.checkCanceled
    let some (some f) := done.find? `julia | throwError "Julia did not finish {call} within {patience} seconds"
    -- After the result there can be a remark about the arguments.
    let line :: remarks := f.stdout.trimAscii.toString.splitOn "\n" | unreachable!
    if f.exitCode != 0 then throwError "Julia could not run {call} (exit {f.exitCode}): {f.stderr}"
    if line.isEmpty then throwError "Julia gave no result for {call}"
    let agrees ← if !treeCall then Import.compareText m.name (pure rawArgs) line inLean (rounding.getD (0, 0))
      else if inLean == "NaN" || inLean == "NaN32" then pure (Import.nanBits? line inLean).isSome
      else pure (line == inLean)
    let display := s!"{m.call}({", ".intercalate names.toList})"
    if let (false, some r) := (agrees, rounding) then
      -- Julia may have rounded in another way than the counterexample says.
      let choice ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
      let f ← withLocalDeclD `fused choice fun fused => do
        mkLambdaFVars #[fused] (← result (← actual.getAppArgs.mapM fun a => return if Import.isFused (← inferType a) then fused else a))
      let f ← evalExpr ((Nat → Bool) → String) (← mkArrow choice (mkConst ``String)) f
      if ← Import.roundings.anyM fun r => do return ← Import.compareText m.name (pure rawArgs) line (f (Import.fusedBy r.1 r.2)) r then
        lines := lines.push m!"{said display inLean} if {roundingText r}. Julia may do that, although {said display line} here"
        continue
    unless agrees do
      throwError "{m.name} disagrees with Julia: {said call line} in Julia, and {said call inLean} in Lean"
    let mut shown := inLean
    if let some raw := Import.nanBits? line inLean then
      let w := if inLean == "NaN" then 64 else 32
      shown := Import.floatArgument w raw
      results := results.insert e (← nanResult (← inferType e) raw)
    lines := lines.push m!"{said display shown}"
    for r in remarks do unless doubts.contains r do doubts := doubts.push r
  return lines ++ doubts.map (m!"{·}")
where
  said (call result : String) : String :=
    if result == "does not end" then s!"{call} does not end within {patience} seconds"
    else if result.startsWith "throws" then s!"{call} {result}" else s!"{call} = {result}"

/-- The leading variables with a primitive type or a registered view and the choices for `muladd`, and the rest. -/
partial def peel (e : Expr) (vars : Array (Name × Expr)) : MetaM (Array (Name × Expr) × Expr) := do
  if let .forallE n ty b _ := e then
    if (width? ty).isSome || Import.isFused ty || (← Import.viewOf? ty).isSome then return ← peel b (vars.push (n, ty))
  return (vars, e)

syntax (name := refute) "refute" : tactic

@[tactic refute] unsafe def evalRefute : Tactic := fun _ => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let negated := target.not?
  -- A law about the variables of the context is the same as one for all their values.
  let all ← match negated with
    | some all => pure all
    | none => do
      let hyps ← (← getLCtx).foldlM (init := #[]) fun hs d => return if d.isImplementationDetail then hs else hs.push d.toExpr
      instantiateMVars (← mkForallFVars hyps target)
  let (vars, body) ← peel (← zetaReduce all) #[]
  if vars.isEmpty then throwError "refute: the goal is not a law about numbers, Booleans or registered views"
  let sampleOnly := vars.any fun (_, ty) => (width? ty).isNone || ty.isConstOf ``Float || ty.isConstOf ``Float32
  let count := match (vars.filter (!Import.isFused ·.2)).size with
    | 1 => if sampleOnly then 96 else 300
    | 2 => 40
    | 3 => if sampleOnly then 24 else 12
    | 4 => if sampleOnly then 96 else 6
    | _ => if sampleOnly then 96 else 3
  let unfolded ← unfoldImported body
  let numerals := constants unfolded
  let literals ← if sampleOnly then floatLiterals unfolded else pure []
  let values ← vars.toList.mapIdxM fun i (_, ty) => inputSamples ty numerals literals count i
  let found ← match ← if sampleOnly then byFloatSamples values body else bySamples values body #[] with
    | some r => pure (some r)
    | none => do
      if sampleOnly then throwError "refute: the sampled inputs give no counterexample"
      try bySolver (vars.map (·.2)) body catch _ =>
        throwError "refute: small and extreme values satisfy this law, and the SAT solver cannot decide it"
  let some (vs, h) := found | throwError "refute: small and extreme values satisfy this law, and the SAT solver finds no counterexample"
  let mut inputs := #[]
  let mut trees := #[]
  for (n, ty) in vars, v in vs do
    let name := n.eraseMacroScopes
    if let some r := rounding? v then
      inputs := inputs.push m!"{roundingText r}"
      continue
    let (_, text) ← treeText v
    if (width? ty).isNone then trees := trees.push (v, name)
    inputs := inputs.push m!"{name} = {text}"
  let calls ← askJulia (body.instantiateRev vs) trees
  let report := m!"{MessageData.joinSep inputs.toList ", "}{MessageData.joinSep (calls.toList.map fun c => m!"\n{c}") ""}"
  unless negated.isSome do throwError "this law is false: {report}"
  logInfo m!"counterexample: {report}"
  goal.assign (← withLocalDeclD `h all fun x => do mkLambdaFVars #[x] (mkApp h (mkAppN x vs)))
  replaceMainGoal []

end J2L.Refute
