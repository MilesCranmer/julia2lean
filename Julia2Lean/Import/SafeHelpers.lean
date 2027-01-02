import Lean
import Julia2Lean.Import.Calls

/-!
# Naming simplified loops and recursive functions

The guard proof works on the bodies themselves. Put the helpers back afterwards,
using the original argument names and a curried unfolding equation for recursion.
-/

namespace J2L.Import.Safe

open Lean Meta

private partial def argNames (e : Expr) : Array Name :=
  if e.isLambda then #[e.bindingName!] ++ argNames e.bindingBody! else #[]

private partial def components (ty : Expr) : Array Expr :=
  if ty.isAppOfArity ``Prod 2 then #[ty.getArg! 0] ++ components ty.appArg! else #[ty]

private partial def parts (ty x : Expr) : Array Expr :=
  if !ty.isAppOfArity ``Prod 2 then #[x] else
    let a := ty.getArg! 0
    let b := ty.appArg!
    #[mkApp3 (mkConst ``Prod.fst [0,0]) a b x] ++ parts b (mkApp3 (mkConst ``Prod.snd [0,0]) a b x)

private def tuple (xs : Array Expr) : MetaM Expr := do
  xs.pop.foldrM (fun x y => mkAppM ``Prod.mk #[x, y]) xs.back!

private def reduceTuple (e : Expr) : CoreM Expr := do
  Core.transform (← Core.betaReduce e) (post := fun a => do
    if a.isAppOfArity ``Prod.fst 3 && a.appArg!.isAppOfArity ``Prod.mk 4 then return .done (a.appArg!.getArg! 2)
    if a.isAppOfArity ``Prod.snd 3 && a.appArg!.isAppOfArity ``Prod.mk 4 then return .done a.appArg!.appArg!
    return .done a)

private theorem restrictLoop {X Y R : Type} (enter : Y → X) (s : X → X ⊕ R) (t : Y → Y ⊕ R)
    (h : ∀ y, s (enter y) = Sum.map enter id (t y)) (y : Y) :
    whileLoop s (enter y) = whileLoop t y := by
  with_unfolding_all apply recursion_restrict _ _ _ _ enter
  intro f x
  rw [h]
  cases t x <;> rfl

private theorem mapBranch {A B : Type} (f : A → B) (p : Prop) [Decidable p] (x y : A) (a b : B)
    (ha : a = f x) (hb : b = f y) : (if p then a else b) = f (if p then x else y) := by
  split <;> assumption

/-- Project every back edge and check that putting the removed field back recovers it. -/
private partial def projectStep (X Y R enter : Expr) (drop : Expr → MetaM Expr) (v : Expr) :
    OptionT MetaM (Expr × Expr) := do
  match v.getAppFnArgs with
  | (``ite, #[B, p, d, a, b]) =>
    let (x, ha) ← projectStep X Y R enter drop a
    let (y, hb) ← projectStep X Y R enter drop b
    let A := mkApp2 (mkConst ``Sum [0,0]) Y R
    let f := mkApp6 (mkConst ``Sum.map [0,0,0,0]) Y X R R enter (mkApp (mkConst ``id [1]) R)
    return (mkApp5 v.getAppFn A p d x y, mkAppN (mkConst ``mapBranch) #[A, B, f, p, d, x, y, a, b, ha, hb])
  | (``Sum.inl, #[_, _, next]) =>
    let small ← drop next
    guard (← isDefEq next (enter.beta #[small]))
    return (mkApp3 v.getAppFn Y R small, ← mkEqRefl v)
  | (``Sum.inr, #[_, _, r]) => return (mkApp3 v.getAppFn Y R r, ← mkEqRefl v)
  | _ => failure

/-- Counters that start equal and advance together need only one field in the loop state. -/
partial def mergeCounters? (X R step init : Expr) : MetaM (Option (Expr × Expr)) := do
  let tys := components X
  unless (tys.filter (·.isConstOf ``Int64)).size ≥ 2 do return none
  let start := parts X init
  for i in [:tys.size] do
    unless tys[i]!.isConstOf ``Int64 do continue
    for j in [:i] do
      unless tys[j]! == tys[i]! && (← isDefEq start[i]! start[j]!) do continue
      let types := tys.eraseIdx! i
      let Y := types.pop.foldr (fun a b => mkApp2 (mkConst ``Prod [0,0]) a b) types.back!
      let drop (x : Expr) := do reduceTuple (← tuple ((parts X x).eraseIdx! i))
      let some (enter, t, h) ← withLocalDeclD step.bindingName! Y fun y => do
          let small := parts Y y
          let big ← tuple (small.insertIdx! i small[j]!)
          let enter ← mkLambdaFVars #[y] big
          let body ← reduceTuple (step.beta #[big])
          let some (new, h) ← (projectStep X Y R enter drop body).run | return none
          return some (enter, ← mkLambdaFVars #[y] new, ← mkLambdaFVars #[y] h)
        | continue
      let y ← drop init
      let proof := mkAppN (mkConst ``restrictLoop) #[X, Y, R, enter, step, t, h, y]
      if let some (loop, eq) ← mergeCounters? Y R t y then return some (loop, ← mkEqTrans proof eq)
      return some (mkApp4 (mkConst ``whileLoop) Y R t y, proof)
  return none

private def named (base : Name) (xTy step : Expr) (rec? : Option (Expr × Expr)) : MetaM Expr := do
  let source := if step.isLambda then step.bindingName!.getPrefix else .anonymous
  let (stem, names) ← match (← getEnv).find? source with
    | some (.defnInfo d) => pure (source.replacePrefix (base ++ `guarded) base, argNames d.value)
    | _ => pure (base ++ (if rec?.isSome then `recursive else `step), #[])
  -- The name of the helper has done its work.
  let step := if let (some _, .lam _ ty b bi) := (rec?, step) then .lam `self ty b bi else step
  let tys := components xTy
  let binders := tys.mapIdx fun i ty =>
    ((names[names.size - tys.size + i]?).getD (Name.mkSimple s!"x{i+1}"), ty)
  let lctx ← getLCtx
  let fun_ := if let some (r, mono) := rec? then mkApp4 (mkConst ``recursion) xTy r step mono else step
  let params := ((collectFVars {} fun_).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  withLocalDeclsDND binders fun args => do
    let x ← tuple args
    let defn ← mkLambdaFVars (params ++ args) (← reduceTuple (fun_.beta #[x]))
    let env ← getEnv
    let mut name := stem
    let mut i := 2
    while let some d := env.find? name do
      if d.value? == some defn then break
      name := stem.appendAfter s!"_{i}"
      i := i + 1
    let f := mkAppN (mkConst name) params
    let curry ← withLocalDeclD `x xTy fun y => mkLambdaFVars #[y] (mkAppN f (parts xTy y))
    unless env.contains name do
      let decl := Declaration.defnDecl { name, levelParams := [], type := ← inferType defn, value := defn, hints := .abbrev, safety := .safe }
      addDecl decl
      compileDecl decl
      if let some (r, mono) := rec? then
        let goal ← mkEq (mkAppN f args) (← reduceTuple (step.beta #[curry, x]))
        let pf := mkApp5 (mkConst ``recursion_unfold) xTy r step mono x
        addDecl (.thmDecl {
          name := name ++ `eq, levelParams := [], type := ← mkForallFVars (params ++ args) goal,
          value := ← mkLambdaFVars (params ++ args) pf })
    return curry

/-- The replacement is definitionally equal to the inlined body. -/
partial def nameHelpers (base : Name) (simplified : Expr) : MetaM Expr := do
  transform simplified (pre := fun e => do
    if let (``recursion, #[X, r, body, mono, init]) := e.getAppFnArgs then
      let body ← nameHelpers base body
      let f ← named base X body (some (r, mono))
      return .done (← reduceTuple (f.beta #[init]))
    return .continue) (post := fun e => do
    match e.getAppFnArgs with
    | (n, #[X, r, step, init]) =>
      if n == ``whileLoop || n == ``whileLoop? then
        let f ← named base X step none
        return .done (mkApp4 e.getAppFn X r f init)
    | _ => pure ()
    return .done e)

end J2L.Import.Safe
