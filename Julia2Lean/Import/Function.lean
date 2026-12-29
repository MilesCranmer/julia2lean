import Julia2Lean.Import.Readable

/-!
# From a run to a function and its theorem

A run (`Execute.lean`) is a tree of undecided comparisons, loops and outcomes. This file
writes the same tree as a readable Lean function `f`, and proves `f.agrees`.
-/

/-- `throw e` and `.error e` are the same. -/
@[simp] theorem JuliaError.throw_eq_error {α : Type} (e : JuliaError) : (throw e : Except JuliaError α) = .error e := rfl

namespace J2L.Import

open Lean Meta

/-- What the leaves of the tree hold. -/
structure Results where
  world : Expr
  /-- The type of the numbers returned. -/
  ty : Ty
  /-- Some path throws. -/
  throws : Bool

def Results.type (r : Results) : Expr :=
  if r.throws then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) r.ty.E else r.ty.E

def Results.inst (r : Results) : MetaM Expr := synthInstance (mkApp (mkConst ``JuliaPrim) r.ty.E)

/-- `Results.type → Outcome → Prop` -/
def Results.ends (r : Results) : MetaM Expr := do
  return mkApp3 (mkConst (if r.throws then ``Ends else ``Returns)) r.ty.E (← r.inst) r.world

def errorNames : List (Name × String) :=
  [(``JuliaError.ArgumentError, "Core.ArgumentError"), (``JuliaError.AssertionError, "Core.AssertionError"),
   (``JuliaError.BoundsError, "Core.BoundsError"), (``JuliaError.DimensionMismatch, "Base.DimensionMismatch"),
   (``JuliaError.DivideError, "Core.DivideError"), (``JuliaError.DomainError, "Core.DomainError"),
   (``JuliaError.ErrorException, "Core.ErrorException"), (``JuliaError.InexactError, "Core.InexactError"),
   (``JuliaError.KeyError, "Base.KeyError"), (``JuliaError.MethodError, "Core.MethodError"),
   (``JuliaError.OverflowError, "Core.OverflowError"), (``JuliaError.TypeError, "Core.TypeError"),
   (``JuliaError.UndefRefError, "Core.UndefRefError"), (``JuliaError.UndefVarError, "Core.UndefVarError")]

/-- An outcome as a readable result `z`, with a proof of `ends z o`. -/
def Results.leaf (r : Results) (facts : Facts) (o : Expr) : MetaM (Expr × Expr) := do
  let done (z h : Expr) : MetaM (Expr × Expr) :=
    return (z, mkApp2 (mkConst ``id [0]) (mkApp2 (← r.ends) z o) h)
  match o.getAppFnArgs with
  | (``Outcome.returned, #[v]) =>
    let (``Val.bits, #[_, _, p]) := v.getAppFnArgs | throwError "it returns something other than a number"
    let (x, h) ← lift r.ty facts p
    let represents ← match r.ty with
      | .float64 | .float32 => mkAppM ``And.intro #[← mkEqRefl v.getAppArgs[0]!, h]
      | _ => mkCongrArg v.appFn! h
    done (if r.throws then mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) r.ty.E x else x) represents
  | (``Outcome.threw, #[e]) =>
    let some name ← evalString? (mkApp2 (mkConst ``typeNameOf) r.world e) | throwError "it throws a mutable object"
    let error := match errorNames.find? (·.2 == name) with
      | some (c, _) => mkConst c
      | none => mkApp (mkConst ``JuliaError.other) (mkStrLit name)
    let z ← mkAppOptM ``MonadExcept.throw #[some (mkConst ``JuliaError), some (mkApp (mkConst ``Except [0,0]) (mkConst ``JuliaError)), none, some r.ty.E, some error]
    let named ← mkEqRefl (← mkAppM ``Option.some #[mkApp (mkConst ``JuliaError.typeName) error])
    let motive ← withLocalDeclD `x (mkConst ``Val) fun x => do
      mkLambdaFVars #[x] (mkAnd (← mkEq o (mkApp (mkConst ``Outcome.threw) x))
        (← mkEq (mkApp2 (mkConst ``typeNameOf) r.world x) (← mkAppM ``Option.some #[mkApp (mkConst ``JuliaError.typeName) error])))
    done z (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Val) motive e (← mkAppM ``And.intro #[← mkEqRefl o, named]))
  | _ => throwError "a path ends outside the model:{indentExpr o}"

/-- A loop the current position is in. `X` are the machine's variables, `Y` the readable
loop's, and `π : X → Y`. -/
structure Level where
  X : Expr
  Y : Expr
  π : Expr
  /-- The number of the machine's variables. -/
  count : Nat
  /-- The variables the readable loop needs, and their types. -/
  live : Array Nat
  tys : Array Ty

/-- A readable value for a run: `v : Z` if every path ends, else `v : Option Z`; and `h`, a
proof that it is the `Same`. -/
structure Tree where
  ends : Bool
  v : Expr
  h : Expr

/-- The machine gets arbitrary bits, including noncanonical NaNs. Only their
decoded value may occur in the readable function. -/
structure Input where
  param : Expr
  raw : Expr
  value : Expr
  decoded : Expr
  cover : Option Name

def readableInputs (inputs : Array Input) (e : Expr) : Expr :=
  inputs.foldl (init := e) fun e i =>
    if i.cover.isNone then e else e.replace fun a => if a == i.decoded then some i.param else none

def nanReason := "its result may depend on the sign or payload of a NaN, which Julia does not fix; test `isnan` first"

structure Ctx where
  results : Results
  base : Name
  found : Array LoopInfo
  inputs : Array Input
  choices : Array Expr

structure Loop where
  /-- The step as a function of all variables, and as an argument for `whileLoop`. -/
  name : Name
  step : Expr
  combinator : Name
  Y : Expr
  /-- The variables one pass earlier, if known. -/
  before : Option Expr

abbrev BuildM := ReaderT Ctx (StateRefT (Array Loop) MetaM)

/-- `Z`, the type of a result in the loops `levels`, innermost first. -/
def resultType (levels : List Level) : BuildM Expr := do
  return levels.foldr (fun l z => mkApp2 (mkConst ``Sum [0,0]) l.Y z) (← read).results.type

/-- The machine's `T`. -/
def headType (levels : List Level) : Expr :=
  levels.foldr (fun l t => mkApp2 (mkConst ``Sum [0,0]) l.X t) (mkConst ``Empty)

/-- The relation between `Z` and `T ⊕ Outcome`. -/
def relation : List Level → BuildM Expr
  | [] => do
    let r := (← read).results
    return mkApp2 (mkConst ``AtEnd) r.type (← r.ends)
  | l :: ls => do
    return mkAppN (mkConst ``InLoop) #[l.X, l.Y, ← resultType ls, headType ls, l.π, ← relation ls]

def addDef (name : Name) (type value : Expr) : MetaM Unit := do
  let decl := .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl decl
  compileDecl decl

/-- The value of a tuple, component by component. -/
partial def untuple (n : Nat) (e : Expr) : List Expr :=
  if n ≤ 1 then [e] else match e.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, b]) => a :: untuple (n - 1) b
    | _ => [e]

/-- Read components off tuples. -/
def reduceProjections (e : Expr) : CoreM Expr := do
  Core.transform (← Core.betaReduce e) (post := fun e => do
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[2]! else e)
    | (``Prod.snd, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[3]! else e)
    | _ => return .done e)

/-- Which of a loop's variables `xs` decide something: a comparison, a result, an outer
loop's variables, or another variable that does. -/
partial def liveVariables (xs : Array Expr) (body : Expr) : Array Nat := Id.run do
  let (uses, arrivals) := split body
  let mut live := (Array.range xs.size).filter fun i => uses.any (·.containsFVar xs[i]!.fvarId!)
  repeat
    let new := (Array.range xs.size).filter fun i => !live.contains i &&
      arrivals.any fun vals => live.any fun j => (vals[j]!).containsFVar xs[i]!.fvarId!
    if new.isEmpty then break
    live := live ++ new
  return live.qsort (· < ·)
where
  /-- What the body looks at, and the new values of the variables on each way to the next pass. -/
  split (e : Expr) : List Expr × List (List Expr) :=
    match e.getAppFnArgs with
    | (``ite, #[_, q, _, a, b]) =>
      let (ua, aa) := split a
      let (ub, ab) := split b
      (q :: ua ++ ub, aa ++ ab)
    | (``Option.some, #[_, r]) => match r.getAppFnArgs with
      | (``Sum.inl, #[_, _, v]) => match v.getAppFnArgs with
        | (``Sum.inl, #[_, _, x]) => ([], [untuple xs.size x])
        | _ => ([v], [])
      | _ => ([r], [])
    -- An inner loop: all it reads counts as looked at.
    | _ => ([e], [])

/-- `decide q` as a Boolean on typed numbers. -/
theorem decide_congr' {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') : decide q = decide q' := decide_eq_decide.mpr h

/-- What the loop variable `x` of the machine holds: a payload, or already a `Bool`. -/
def Ty.load (t : Ty) (x : Expr) : Expr :=
  match t with
  | .int p => p.ofBV x
  | .float64 => mkApp (mkConst ``read64) x
  | .float32 => mkApp (mkConst ``read32) x
  | .bool => x

/-- The machine's loop variable `e` as a readable value `y`, with a proof of `t.load e = y`. -/
def readVariable (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  match t with
  | .float64 | .float32 => lift t facts e
  | .int p =>
    let (y, h) ← lift t facts e
    return (y, ← castEq (p.ofBV e) y (← mkCongrArg (mkConst (p.type ++ `ofBitVec)) h))
  | .bool =>
    let (``Decidable.decide, #[q, inst]) := e.getAppFnArgs | return (e, ← mkEqRefl e)
    let (q', h) ← liftCond facts q
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    return (mkApp2 (mkConst ``Decidable.decide) q' inst', ← mkAppOptM ``decide_congr' #[some q, some q', some inst, some inst', some h])

/-- The variables the readable loop needs, from the machine's `x`. -/
def readTuple (facts : Facts) (l : Level) (x : Expr) : MetaM (Expr × Expr) := do
  let comps := (untuple l.count x).toArray
  let rec go : List (Expr × Expr × Expr) → MetaM (Expr × Expr)
    | [] => return (mkConst ``Unit.unit, ← mkEqRefl (mkConst ``Unit.unit))
    | [(_, y, h)] => return (y, h)
    | (ty, y, h) :: rest => do
      let (ys, hs) ← go rest
      let pair := mkApp2 (mkConst ``Prod.mk [0,0]) ty (prodTy (rest.map (·.1)))
      return (mkApp2 pair y ys, ← mkCongr (← mkCongrArg pair h) hs)
  go (← (l.live.zip l.tys).toList.mapM fun (i, ty) => return (ty.E, ← readVariable ty facts comps[i]!))

/-- A result in the loops `levels`: `z`, with a proof of `relation levels z t`. -/
partial def leaf (facts : Facts) (levels : List Level) (t : Expr) : BuildM (Expr × Expr) := do
  match levels with
  | [] =>
    let (``Sum.inr, #[_, _, o]) := t.getAppFnArgs | throwError "unexpected result"
    (← read).results.leaf facts o
  | l :: ls =>
    let Z ← resultType ls
    let inner (t' : Expr) : BuildM (Expr × Expr) := do
      let (z, h) ← leaf facts ls t'
      return (mkApp3 (mkConst ``Sum.inr [0,0]) l.Y Z z, h)
    match t.getAppFnArgs with
    | (``Sum.inl, #[_, O, a]) => match a.getAppFnArgs with
      | (``Sum.inl, #[_, _, x]) =>
        let (y, h) ← tuple facts l x
        return (mkApp3 (mkConst ``Sum.inl [0,0]) l.Y Z y, h)
      | (``Sum.inr, #[_, T, t']) => inner (mkApp3 (mkConst ``Sum.inl [0,0]) T O t')
      | _ => throwError "unexpected arrival"
    | (``Sum.inr, #[_, O, o]) => inner (mkApp3 (mkConst ``Sum.inr [0,0]) (headType ls) O o)
    | _ => throwError "unexpected loop body"
where
  /-- The readable variables for the machine's `x`: `y`, with a proof of `π x = y`. -/
  tuple (facts : Facts) (l : Level) (x : Expr) : MetaM (Expr × Expr) := do
    let (y, h) ← readTuple facts l x
    return (y, ← castEq (l.π.beta #[x]) y h)

theorem first_ite {X R : Type} {step : X → X ⊕ R} {q : Prop} [Decidable q] {a b : X ⊕ R} {c d : Option R}
    (h₁ : (match a with | .inl x => whileLoop step x | .inr r => some r) = c)
    (h₂ : (match b with | .inl x => whileLoop step x | .inr r => some r) = d) :
    (match (if q then a else b) with | .inl x => whileLoop step x | .inr r => some r) = if q then c else d := by
  by_cases h : q
  · rw [ite_eq_left h, ite_eq_left h, h₁]
  · rw [ite_eq_right h, ite_eq_right h, h₂]

theorem ite_flip {α : Type} {q : Prop} [Decidable ¬q] [Decidable q] (a b : α) :
    (if ¬q then a else b) = if q then b else a := by
  by_cases h : q <;> simp [h]

/-- What follows one pass of `loop body`. -/
def afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) : Option ((X ⊕ T) ⊕ Outcome) → Option (T ⊕ Outcome)
  | none => none
  | some (.inl (.inl x)) => loop body x
  | some (.inl (.inr t)) => some (.inl t)
  | some (.inr o) => some (.inr o)

theorem loop_eq_afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (x : X) :
    loop body x = afterPass body (body x) := by
  rw [loop]; cases body x with
  | none => rfl
  | some r => rcases r with (_ | _) | _ <;> rfl

theorem afterPass_ite {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ Outcome)}
    {a' b' : Option (T ⊕ Outcome)} (ha : afterPass body a = a') (hb : afterPass body b = b') :
    afterPass body (if q then a else b) = if q then a' else b' := by subst ha hb; split <;> rfl

/-- If no pass of the loop leads to another one, what its only pass does, with a proof. -/
partial def once? (X T body x₀ : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (e, h) ← go (← reduceProjections (body.consumeMData.beta #[x₀])) | return none
  let h₀ := mkApp4 (mkConst ``loop_eq_afterPass) X T body x₀
  return some (e, ← mkEqTrans h₀ (← castEq (mkApp4 (mkConst ``afterPass) X T body (body.consumeMData.beta #[x₀])) e h))
where
  go (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let after := mkApp4 (mkConst ``afterPass) X T body e
    match e.getAppFnArgs with
    | (``ite, #[_, q, inst, a, b]) =>
      let some (a', ha) ← go a | return none
      let some (b', hb) ← go b | return none
      let ty := mkApp (mkConst ``Option [0]) (sumE T outcomeTy)
      return some (mkAppN (mkConst ``ite [1]) #[ty, q, inst, a', b'], mkAppN (mkConst ``afterPass_ite) #[X, T, body, q, inst, a, b, a', b', ha, hb])
    | (``Option.some, #[_, r]) =>
      let done (r : Expr) : MetaM (Option (Expr × Expr)) := do
        let e' := mkApp2 (mkConst ``Option.some [0]) (sumE T outcomeTy) r
        return some (e', ← castEq after e' (← mkEqRefl e'))
      match r.getAppFnArgs with
      | (``Sum.inr, #[_, _, o]) => done (mkApp3 (mkConst ``Sum.inr [0,0]) T outcomeTy o)
      | (``Sum.inl, #[_, _, v]) => match v.getAppFnArgs with
        | (``Sum.inr, #[_, _, t]) => done (mkApp3 (mkConst ``Sum.inl [0,0]) T outcomeTy t)
        | _ => return none
      | _ => return none
    | _ => return none

/-- Is `v` one pass of the loop `l` from the variables `y₀`, and then the rest of the loop?
If so, `v = whileLoop step y₀`, with a proof. -/
partial def isWholeLoop? (l : Loop) (R y₀ v : Expr) : MetaM (Option (Expr × Expr)) := do
  let some s ← unfoldDefinition? (← Core.betaReduce (l.step.beta #[y₀])) | return none
  let some h ← go (← reduceProjections s) v | return none
  return some (mkApp4 (mkConst ``whileLoop) l.Y R l.step y₀, mkAppN (mkConst ``whileLoop_first) #[l.Y, R, l.step, y₀, v, h])
where
  go (s v : Expr) : MetaM (Option Expr) := do
    match s.getAppFnArgs, v.getAppFnArgs with
    | (``ite, #[_, q, inst, a, b]), (``ite, #[_, q', _, c, d]) =>
      unless ← isDefEq q q' do return none
      let some h₁ ← go a c | return none
      let some h₂ ← go b d | return none
      return some (mkAppN (mkConst ``first_ite) #[l.Y, R, l.step, q, inst, a, b, c, d, h₁, h₂])
    | (``ite, _), _ | _, (``ite, _) => return none
    | _, _ =>
      let next ← match s.getAppFnArgs with
        | (``Sum.inl, #[_, _, y]) => pure (mkApp4 (mkConst ``whileLoop) l.Y R l.step y)
        | (``Sum.inr, #[_, _, r]) => pure (mkApp2 (mkConst ``Option.some [0]) R r)
        | _ => return none
      let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) next v | return none
      return some (← mkEqRefl v)

/-- Names for a loop's variables, different from `taken`: Julia's where they have one. -/
def variableNames (info : LoopInfo) (live : Array Nat) (taken : List Name) : Array Name := Id.run do
  let mut names := #[]
  for i in live do
    let mut n := (info.names[i]!).getD (Name.mkSimple s!"x{i+1}")
    while taken.contains n || names.contains n do n := n.appendAfter "'"
    names := names.push n
  return names

def renameBinders (e : Expr) : List Name → Expr
  | [] => e
  | n :: ns => match e with
    | .lam _ d b i => .lam n d (renameBinders b ns) i
    | _ => e

theorem canonical64 (b : BitVec 64) (h : ¬(read64 b).isNaN = true) :
    b = (read64 b).toBits.toBitVec :=
  (read64_bits b (by rw [float_nan_bits]; exact h)).symm

theorem canonical32 (b : BitVec 32) (h : ¬(read32 b).isNaN = true) :
    b = (read32 b).toBits.toBitVec :=
  (read32_bits b (by rw [float_nan_bits32]; exact h)).symm

theorem not_true_of_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]

/-- On the non-NaN branch, a bit inspection can use the decoded float's bits.
Leave already decoded occurrences alone, so the rewrite cannot repeat itself. -/
def guardedBits? (h e : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← inferType h
  let (``Eq, #[_, test, v]) := (p.not?.getD p).getAppFnArgs | return none
  let (f, #[decoded]) := test.getAppFnArgs | return none
  unless f == ``Float.isNaN || f == ``Float32.isNaN do return none
  let (g, #[b]) := decoded.getAppFnArgs | return none
  unless g == ``read64 || g == ``read32 do return none
  let hn ← if p.not?.isSome && v.isConstOf ``Bool.true then pure h else
    if p.not?.isNone && v.isConstOf ``Bool.false then mkAppM ``not_true_of_false #[h] else return none
  let hb := mkApp2 (mkConst (if f == ``Float.isNaN then ``canonical64 else ``canonical32)) b hn
  let some (_, _, b') := (← inferType hb).eq? | return none
  let replace (x : Expr) := e.replace fun a =>
    if a == decoded then some a else if a == b then some x else none
  let e' := replace b'
  if e' == e then return none
  let motive ← withLocalDeclD `b (← inferType b) fun x => mkLambdaFVars #[x] (replace x)
  return some (e', ← mkCongrArg motive hb)

mutual

/-- A readable value for the machine's result `e` inside the loops `levels`. -/
partial def tree (facts : Facts) (levels : List Level) (e : Expr) : BuildM Tree := do
  if let h :: _ := facts then
    if let some (e', he) ← guardedBits? h e then return ← transport e' he
  match e.getAppFnArgs with
  | (``ite, #[_, .app (.const ``Not _) q, inst, a, b]) =>
    let h ← mkAppOptM ``ite_flip #[none, some q, some inst, none, some a, some b]
    let some (_, _, e') := (← inferType h).eq? | throwError "not an equation"
    transport e' h
  | (``ite, #[_, q, inst, a, b]) =>
    let Z ← resultType levels
    let rel ← relation levels
    let (q', hq) ← liftCond facts q
    let side (q e : Expr) : BuildM Tree := withLocalDeclD `h q fun h => do
      let t ← tree (h :: facts) levels e
      return { t with h := ← mkLambdaFVars #[h] t.h }
    let x ← side q a
    let y ← side (mkApp (mkConst ``Not) q) b
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    let ends := x.ends && y.ends
    let some_ (t : Tree) := if t.ends && !ends then mkApp2 (mkConst ``Option.some [0]) Z t.v else t.v
    let ty := if ends then Z else mkApp (mkConst ``Option [0]) Z
    let v := mkAppN (mkConst ``ite [1]) #[ty, q', inst', some_ x, some_ y]
    let h ← mkAppOptM (if ends then ``Same.ite_some else ``Same.ite)
      #[none, none, some rel, some q, some q', some inst, some inst', some a, some b, some (some_ x), some (some_ y), some hq, some x.h, some y.h]
    if ends then return { ends, v, h }
    for l in ← get do
      if let some y₀ := l.before then
        let lctx ← getLCtx
        if (mkApp l.step y₀).hasAnyFVar fun f => !lctx.contains f then continue
        if let some (w, hw) ← isWholeLoop? l Z y₀ v then
          let motive := mkAppN (mkConst ``Same) #[Z, ← machineType levels, rel, e]
          return { ends, v := w, h := ← mkEqMP (← mkCongrArg motive hw) h }
    return { ends, v, h }
  | (``Option.some, #[_, r]) =>
    let (z, h) ← leaf facts levels r
    return { ends := true, v := z, h := mkAppN (mkConst ``Same.of) #[← resultType levels, ← machineType levels, ← relation levels, z, r, h] }
  | (``loop, #[X, T, body, x₀]) =>
    let some (e', h) ← once? X T body x₀ | loopTree facts levels X T body x₀
    transport e' h
  | _ => throwError "unexpected result{indentExpr e}"
where
  machineType (levels : List Level) : BuildM Expr := return sumE (headType levels) outcomeTy
  transport (e' h : Expr) : BuildM Tree := do
    let t ← tree facts levels e'
    let Z ← resultType levels
    let v := if t.ends then mkApp2 (mkConst ``Option.some [0]) Z t.v else t.v
    let claim ← withLocalDeclD `e (← inferType e) fun x => do
      mkLambdaFVars #[x] (mkAppN (mkConst ``Same) #[Z, ← machineType levels, ← relation levels, x, v])
    return { t with h := ← mkEqMPR (← mkCongrArg claim h) t.h }

partial def loopTree (facts : Facts) (levels : List Level) (X T body x₀ : Expr) : BuildM Tree := do
  let some info := (loopTag? body).bind ((← read).found[·]?) | throwError "unknown loop"
  let body := body.consumeMData
  let n := info.types.size
  let Z ← resultType levels
  let rel ← relation levels
  let types := componentTypes n X
  let raw := (Array.range n).zip types.toArray |>.map fun (i, ty) => (Name.mkSimple s!"x{i+1}", ty)
  -- Which variables matter?
  let live ← withLocalDeclsDND raw fun xs => do
    return liveVariables xs (← reduceProjections (body.beta #[tupleE (types.zip xs.toList)]))
  let tys ← live.mapM fun i => do
    let some ty ← tyFor? (← read).results.world info.types[i]! | throwError "a loop variable is not a number:{indentExpr info.types[i]!}"
    return ty
  let leanTys := (tys.map Ty.E).toList
  let Y := prodTy leanTys
  let π ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    mkLambdaFVars #[x] (tupleE (leanTys.zip ((live.zip tys).toList.map fun (i, ty) => ty.load comps[i]!)))
  let level : Level := { X, Y, π, count := n, live, tys }
  let number := (← get).size
  let name := (← read).base ++ (if number == 0 then `step else Name.mkSimple s!"step{number+1}")
  -- Reserve the number: the body may have loops of its own.
  modify (·.push { name, step := default, combinator := .anonymous, Y, before := none })
  let (ends, value, pass) ← withLocalDeclsDND ((variableNames info live []).zip leanTys.toArray) fun ys =>
    withLocalDeclsDND raw fun xs => do
      let vars := (live.zip (tys.zip ys)).foldl (init := xs) fun vars (i, ty, y) =>
        vars.set! i (match ty with | .int p => p.toBV y | .bool => y | _ => xs[i]!)
      let t ← tree facts (level :: levels) (← reduceProjections (body.beta #[tupleE (types.zip vars.toList)]))
      -- A raw NaN payload need not round-trip through Lean's Float. Abstract only
      -- its decoded value, keeping the proof quantified over every raw payload.
      let value := (live.zip (tys.zip ys)).foldl (init := t.v) fun v (i, ty, y) =>
        match ty with
        | .float64 | .float32 =>
          let decoded := ty.load xs[i]!
          v.replace fun a => if a == decoded then some y else none
        | _ => v
      return (t.ends, ← mkLambdaFVars ys value, ← mkLambdaFVars (ys ++ xs) t.h)
  -- The step takes the values it uses from outside the loop as parameters.
  let ctx ← read
  let value := readableInputs ctx.inputs value
  if ctx.choices.any (fun x => value.containsFVar x.fvarId!) ||
      ctx.inputs.any (fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!) then
    throwError nanReason
  let lctx ← getLCtx
  let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let value := renameBinders value (variableNames info live (params.toList.map fun p => (lctx.get! p.fvarId!).userName)).toList
  let definition ← mkLambdaFVars params value
  -- Two ways into the same loop give the same step.
  let mut name := name
  let env ← getEnv
  if let some l := (← get).find? fun l => (env.find? l.name).any (·.value! == definition) then
    name := l.name
  else addDef name (← inferType definition) definition
  let actual := params.map fun p => ((ctx.inputs.find? (·.param == p)).map (·.decoded)).getD p
  let step ← withLocalDeclD `x Y fun y => mkLambdaFVars #[y] (mkAppN (mkConst name) (actual ++ (projections leanTys y).toArray))
  let stepTy := mkApp2 (mkConst ``Sum [0,0]) Y Z
  let hstep ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    let h := pass.beta (((live.zip tys).map fun (i, ty) => ty.load comps[i]!) ++ comps)
    let v := step.beta #[π.beta #[x]]
    let goal := mkAppN (mkConst ``Same) #[stepTy, sumE (mkApp2 (mkConst ``Sum [0,0]) X T) outcomeTy, ← relation (level :: levels), body.beta #[x],
      if ends then mkApp2 (mkConst ``Option.some [0]) stepTy v else v]
    mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) goal h)
  let (y₀, hy) ← readTuple facts level x₀
  let hy ← castEq (π.beta #[x₀]) y₀ hy
  let combinator := if ends then ``whileLoop else ``whileLoop?
  let before ← do
    let some init := live.mapM fun i => info.init[i]! | pure none
    if init.any fun e => e.hasAnyFVar fun f => !lctx.contains f then pure none else
    let some init := (init.zip tys).mapM fun (e, ty) => (match ty with | .bool => loadedBool? e | _ => some e) | pure none
    let ys ← (init.zip tys).mapM fun (e, ty) => return (← readVariable ty facts e).1
    pure (some (tupleE (leanTys.zip ys.toList)))
  modify (·.set! number { name, step, combinator, Y, before := if ends then before else none })
  return { ends := false, v := mkApp4 (mkConst combinator) Y Z step y₀
           h := mkAppN (mkConst (if ends then ``Same.loop else ``Same.loop?)) #[X, Y, Z, T, rel, π, body, step, hstep, x₀, y₀, hy] }
where
  componentTypes (n : Nat) (X : Expr) : List Expr :=
    if n == 0 then [] else if n == 1 then [X] else match X.getAppFnArgs with
      | (``Prod, #[a, b]) => a :: componentTypes (n - 1) b
      | _ => [X]

end

/-! ## The function -/

/-- The outcomes at the leaves of a run's result. -/
partial def outcomes (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  match e.getAppFnArgs with
  | (``ite, #[_, _, _, a, b]) => outcomes b (outcomes a found)
  | (``Option.some, #[_, r]) => match r.getAppFnArgs with
    | (``Sum.inr, #[_, _, o]) => found.push o
    | _ => found
  | (``loop, #[_, _, body, _]) => outcomes body.consumeMData.getLambdaBody found
  | _ => found

/-- The Julia name of the type `tag`. -/
def typeName (world tag : Expr) : MetaM String := do
  let (``JType.dt, #[_, _]) := tag.getAppFnArgs | return "another type"
  let v := mkApp2 (mkConst ``Val.struct_) tag (mkApp (mkConst ``List.nil [0]) (mkConst ``Val))
  return ((← evalString? (mkApp2 (mkConst ``typeNameOf) world v)).getD "another type").replace "Core." ""

def resultsOf (world out : Expr) : MetaM Results := do
  let outs := outcomes out
  let mut tags : Array Expr := #[]
  for o in outs do
    if let (``Outcome.returned, #[v]) := o.getAppFnArgs then
      let tag ← match v.getAppFnArgs with
        | (``Val.bits, #[tag, _, _]) | (``Val.struct_, #[tag, _]) => pure tag
        | _ => throwError "it returns something other than a number or a Bool"
      unless tags.contains tag do tags := tags.push tag
  let some tag := tags[0]? | throwError "it never returns a value"
  if tags.size > 1 then
    throwError "it returns different types on different paths: {", ".intercalate (← tags.mapM (typeName world)).toList}"
  let some ty ← tyFor? world tag | throwError "it returns a value of type {← typeName world tag}, and only integers of up to 64 bits, Float32, Float64 and Bool are supported"
  return { world, ty, throws := outs.any (·.isAppOf ``Outcome.threw) }

/-- Constants that only make sense inside the interpreter. -/
def isEncoding (n : Name) : Bool :=
  n.getPrefix == ``BitVec || n.getPrefix == ``Val || n.getPrefix == ``JType || n.getString! ∈ ["toBitVec", "ofBitVec", "toNat"]

/-- Turn the theorem about raw bits into one about every Julia representative
of each readable argument. Integer and Boolean arguments have a unique encoding. -/
def coverInputs (w : Expr) (inputs : Array Input) (type h : Expr) : MetaM (Expr × Expr) := do
  let mut type := type
  let mut h := h
  for i in inputs.reverse do
    h ← mkLambdaFVars #[i.raw] h
    if let some cover := i.cover then
      let motive ← withLocalDeclD `v (mkConst ``Val) fun v => do
        let p := type.replace fun a =>
          if a == i.value then some v else if a == i.decoded then some i.param else none
        mkLambdaFVars #[i.param, v] p
      h := mkApp3 (mkConst cover) w motive h
      type ← Core.betaReduce (← inferType h)
    else type ← mkForallFVars #[i.param] type
  return (type, h)

/-- Define `name` and prove its agreement for all NaN choices, then specialize
that proof to the interpreter's default `callIn`. -/
def defineFunction (name : Name) (params : Array Expr) (world f : Expr) (maxSteps : Nat) : MetaM (Array Name) := do
  let decls : Array (Name × Expr) ← params.mapM fun x => do
    let ty ← inferType x
    let raw := if ty.isConstOf ``Float then mkApp (mkConst ``BitVec) (mkNatLit 64)
      else if ty.isConstOf ``Float32 then mkApp (mkConst ``BitVec) (mkNatLit 32) else ty
    return (((← getLCtx).get! x.fvarId!).userName, raw)
  withLocalDeclsDND (#[(`choice, mkConst ``NaNChoice), (`negative, mkConst ``Bool)] ++ decls) fun xs => do
    let choices := xs.extract 0 2
    let inputs ← params.mapIdxM fun j x => do
      let ty ← inferType x
      let v := mkApp4 (mkConst ``JuliaPrim.val) ty (← synthInstance (mkApp (mkConst ``JuliaPrim) ty)) world x
      unless ty.isConstOf ``Float || ty.isConstOf ``Float32 do
        return ({ param := x, raw := x, value := v, decoded := x, cover := none } : Input)
      let wide := ty.isConstOf ``Float
      let raw := xs[j+2]!
      return { param := x, raw, value := mkApp (← kw v).appFn! raw,
               decoded := mkApp (mkConst (if wide then ``read64 else ``read32)) raw,
               cover := some (if wide then ``allFloat64 else ``allFloat32) }
    let config := mkApp3 (mkConst ``withNaNs) world xs[0]! xs[1]!
    defineRaw name params inputs choices world config f maxSteps
where
 defineRaw (name : Name) (params : Array Expr) (inputs : Array Input) (choices : Array Expr)
     (world config f : Expr) (maxSteps : Nat) : MetaM (Array Name) := do
  let args ← mkListLit (mkConst ``Val) (inputs.toList.map (·.value))
  let proof := name ++ `_run
  let raw := choices ++ inputs.map (·.raw)
  let (r, found) ← execute proof raw world config f args maxSteps
  let results ← resultsOf world r.out
  let (t, loops) ← ((tree [] [] r.out).run { results, base := name, found, inputs, choices }).run #[]
  let R := results.type
  let type := if t.ends then R else mkApp (mkConst ``Option [0]) R
  let body := readableInputs inputs t.v
  if choices.any (fun x => body.containsFVar x.fvarId!) ||
      inputs.any (fun i => i.cover.isSome && body.containsFVar i.raw.fvarId!) then
    throwError nanReason
  addDef name (← mkForallFVars params type) (← mkLambdaFVars params body)
  let defined := #[name] ++ loops.foldl (init := #[]) fun ns l => if ns.contains l.name then ns else ns.push l.name
  for n in defined do
    let value := (← getConstInfo n).value!
    if (value.find? fun e => e.isConst && isEncoding e.constName!).isSome then
      throwError "its result has no readable form yet. In the interpreter's terms, it is{indentExpr value}"
  let run := mkAppN (mkConst proof) raw
  let value := mkAppN (mkConst name) (inputs.map (·.decoded))
  let inst ← results.inst
  let some_ (ty x : Expr) := mkApp2 (mkConst ``Option.some [0]) ty x
  let result := if t.ends then some_ R value else value
  let h := mkAppN (mkConst (if results.throws then ``agrees else ``agrees_ok))
    #[results.ty.E, inst, world, f, args, r.out, config, result, run, t.h]
  let E := mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) results.ty.E
  let ok := mkApp2 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) results.ty.E
  let claim := if results.throws then result else if t.ends then some_ E (mkApp ok value) else
    mkAppN (mkConst ``Option.map [0,0]) #[R, E, ok, value]
  let statement := mkAppN (mkConst ``AgreesWith) #[results.ty.E, inst, world, config, f, args, claim]
  let (statement, h) ← coverInputs world inputs statement (mkApp2 (mkConst ``id [0]) statement h)
  let general := name ++ `agreesWithNaNs
  addDecl (.thmDecl { name := general, levelParams := [], type := ← mkForallFVars choices statement,
                      value := ← mkLambdaFVars choices h })
  let cfg := mkApp (mkConst ``Config.forWorld) world
  let ordinary := statement.replace fun e => match e.getAppFnArgs with
    | (``AgreesWith, #[ty, inst, w, _, f, args, result]) =>
      some (mkAppN (mkConst ``Agrees) #[ty, inst, w, f, args, result])
    | _ => none
  let specialized := mkApp2 (mkConst general) (mkApp (mkConst ``Config.nanChoice) cfg)
    (mkApp (mkConst ``Config.negativeDefaultNaN) cfg)
  addDecl (.thmDecl { name := name ++ `agrees, levelParams := [], type := ordinary, value := specialized })
  return defined

end J2L.Import
