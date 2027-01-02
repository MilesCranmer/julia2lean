import Lean
import Julia2Lean.Import.SafeMap
import Julia2Lean.Import.Data

/-!
# Removing an exception type from a readable function

A loop step can return the state of an enclosing loop. Its result map therefore
puts `Except.ok` under one `Sum.map id` for each loop, and under `Option.map`
where the computation might not end.
-/

namespace J2L.Import.Safe

open Lean Meta

private theorem mapIf {A B : Type} (k : A → B) (p : Prop) [Decidable p] (a b : A) (x y : B)
    (ha : x = k a) (hb : y = k b) : (if p then x else y) = k (if p then a else b) := by
  split <;> assumption

private theorem mapSum {U V A B : Type} (k : A → B) (x : U ⊕ V)
    (l : U → B) (r : V → B) (l' : U → A) (r' : V → A)
    (hl : ∀ u, l u = k (l' u)) (hr : ∀ v, r v = k (r' v)) :
    Sum.elim l r x = k (Sum.elim l' r' x) := by
  cases x with
  | inl u => exact hl u
  | inr v => exact hr v

private theorem mapMaybe {U A B : Type} (k : A → B) (x : Maybe U)
    (n : B) (s : U → B) (n' : A) (s' : U → A)
    (hn : n = k n') (hs : ∀ u, s u = k (s' u)) :
    Maybe.casesOn (motive := fun _ => B) x n s = k (Maybe.casesOn (motive := fun _ => A) x n' s') := by
  cases x with
  | nothing => exact hn
  | some u => exact hs u

private theorem mapBind {A B C D : Type} (i : A → B) (k : C → D) (x : Option B) (y : Option A)
    (f : B → Option D) (g : A → Option C) (h : x = y.map i)
    (next : ∀ a, f (i a) = (g a).map k) : x.bind f = (y.bind g).map k := by
  rw [h]
  cases y with
  | none => rfl
  | some a => exact next a

private def binder (f : Expr) (fallback : Name) : Name :=
  if f.isLambda then f.bindingName! else fallback

private def okMap (ε A : Expr) := mkApp2 (mkConst ``Except.ok [0,0]) ε A

private def bindInst (m inst : Expr) := mkApp2 (mkConst ``Monad.toBind [0,0]) m inst

/-- Produce `v` and a proof of `e = k v`. -/
private partial def strip (e k : Expr) : OptionT MetaM (Expr × Expr) := do
  let e := e.consumeMData.headBeta
  if e.isApp && e.appFn! == k then return (e.appArg!, ← mkEqRefl e)
  if let .letE n t v b _ := e then
    if t.isAppOf ``Except || t.isAppOf ``ExceptT || t.isAppOf ``Option || t.isAppOf ``Sum || t.isForall then
      return ← strip (b.instantiate1 v) k
    return ← withLetDecl n t v fun x => do
      let (a, h) ← strip (b.instantiate1 x) k
      return (← mkLetFVars #[x] a, ← mkLetFVars #[x] h)
  match e.getAppFnArgs with
  | (``ite, #[B, p, d, x, y]) =>
    let (a, ha) ← strip x k
    let (b, hb) ← strip y k
    let A ← inferType a
    return (mkApp5 e.getAppFn A p d a b, mkAppN (mkConst ``mapIf) #[A, B, k, p, d, a, b, x, y, ha, hb])
  | (``Maybe.casesOn, #[U, _, x, n, s]) =>
    let (n', hn) ← strip n k
    let (s', hs) ← branch U s
    let A ← inferType n'
    let motive := Expr.lam `x (mkApp (mkConst ``Maybe) U) A .default
    return (mkApp5 e.getAppFn U motive x n' s',
      mkAppN (mkConst ``mapMaybe) #[U, A, ← inferType n, k, x, n, s, n', s', hn, hs])
  | (``Sum.elim, #[U, V, B, l, r, x]) =>
    let (l', hl) ← branch U l
    let (r', hr) ← branch V r
    let A := (← inferType l').bindingBody!
    return (mkApp6 e.getAppFn U V A l' r' x, mkAppN (mkConst ``mapSum) #[U, V, A, B, k, x, l, r, l', r', hl, hr])
  | (``Option.some, #[_, x]) =>
    let (a, h) ← strip x k.appArg!
    return (mkApp2 e.getAppFn (k.getArg! 0) a, ← mkCongrArg e.appFn! h)
  | (``Option.none, #[_]) =>
    return (mkApp e.getAppFn (k.getArg! 0), ← mkEqRefl e)
  | (``Sum.inl, #[X, _, x]) =>
    return (mkApp3 e.getAppFn X (k.getArg! 2) x, ← mkEqRefl e)
  | (``Sum.inr, #[X, _, x]) =>
    let (a, h) ← strip x k.appArg!
    return (mkApp3 e.getAppFn X (k.getArg! 2) a, ← mkCongrArg e.appFn! h)
  | (``whileLoop, #[X, B, s, x]) | (``whileLoop?, #[X, B, s, x]) =>
    let A := k.getArg! 0
    let i := k.appArg!
    let step := mkApp6 (mkConst ``Sum.map [0,0,0,0]) X X A B (mkApp (mkConst ``id [1]) X) i
    let optional := e.isAppOf ``whileLoop?
    let step ← if optional then mkAppM ``Option.map #[step] else pure step
    withLocalDeclD (binder s `x) X fun y => do
      let (v, h) ← strip (s.beta #[y]) step
      let t ← mkLambdaFVars #[y] v
      let lemma_ := if optional then ``mapLoop? else ``mapLoop
      return (mkApp4 e.getAppFn X A t x,
        mkAppN (mkConst lemma_) #[X, A, B, i, s, t, ← mkLambdaFVars #[y] h, x])
  | (``recursion, #[X, B, s, ms, x]) =>
    let A := k.getArg! 0
    let result := mkApp (mkConst ``Option [0]) A
    withLocalDeclD (binder s `f) (← mkArrow X result) fun f => do
      let old ← withLocalDeclD `y X fun y => mkLambdaFVars #[y] (mkApp k (mkApp f y))
      let body := s.beta #[old]
      withLocalDeclD (binder body `x) X fun y => do
        let (v, h) ← strip (body.beta #[y]) k
        let t ← mkLambdaFVars #[f, y] v
        let rec' := mkApp3 e.getAppFn X A t
        let goal ← mkFreshExprSyntheticOpaqueMVar (← whnfCore (← inferType rec')).bindingDomain!
        OptionT.mk (observing? (Monotonicity.solveMono (goal := goal.mvarId!)))
        let mt ← instantiateMVars goal
        return (mkApp2 rec' mt x,
          mkAppN (mkConst ``mapRec) #[X, A, B, k.appArg!, s, t, ms, mt, ← mkLambdaFVars #[f, y] h, x])
  | (``callCases, #[ε, A, _, ok, _, z]) =>
    let (a, ha) ← strip z (okMap ε A)
    let (v, h) ← strip (ok.beta #[a]) k
    if z.isAppOf ``Except.ok then return (v, h)
    return (v, ← mkEqTrans (← mkCongrArg e.appFn! ha) h)
  | (``Bind.bind, #[m, inst, A, B, x, f]) =>
    let option := mkConst ``instMonadOption [0]
    if m.isConstOf ``Option then
      guard (← isDefEq inst (bindInst m option))
      return ← bindOption A x f
    if let (``Except, #[ε]) := m.getAppFnArgs then
      guard (← isDefEq inst (bindInst m (mkApp (mkConst ``Except.instMonad [0,0]) ε)))
      let (a, ha) ← strip x (okMap ε A)
      let (v, h) ← strip (f.beta #[a]) k
      let applyF ← withLocalDeclD `z (mkApp m A) fun z => mkLambdaFVars #[z] (mkApp2 e.appFn!.appFn! z f)
      return (v, ← mkEqTrans (← mkCongrArg applyF ha) h)
    let (``ExceptT, #[ε, base]) := m.getAppFnArgs | failure
    guard (base.isConstOf ``Option)
    guard (← isDefEq inst (bindInst m (mkApp3 (mkConst ``ExceptT.instMonad [0,0]) ε base option)))
    let cont := mkApp6 (mkConst ``ExceptT.bindCont [0,0]) ε base option A B f
    bindOption (mkApp2 (mkConst ``Except [0,0]) ε A) x f (some cont)
  | (``Option.bind, #[A, _, x, f]) => bindOption A x f
  | (``ExceptT.mk, #[_, m, _, x]) | (``ExceptT.run, #[_, m, _, x]) =>
    guard (m.isConstOf ``Option)
    strip x k
  | _ => failure
where
  branch (ty f : Expr) : OptionT MetaM (Expr × Expr) := withLocalDeclD (binder f `x) ty fun x => do
    let (v, h) ← strip (f.beta #[x]) k
    return (← mkLambdaFVars #[x] v, ← mkLambdaFVars #[x] h)
  bindOption (B x f : Expr) (cont : Option Expr := none) : OptionT MetaM (Expr × Expr) := do
    let (A, i, y, h) ← if let (``Except, #[ε, A]) := B.getAppFnArgs then do
      let i := okMap ε A
      let (y, h) ← strip x (← mkAppM ``Option.map #[i])
      pure (A, i, y, h)
    else do
      let i := mkApp (mkConst ``id [1]) B
      pure (B, i, x, ← mkEqSymm (← mkCongrFun (mkApp (mkConst ``Option.map_id [0]) B) x))
    withLocalDeclD (binder f `a) A fun a => do
      -- ExceptT already passes only the successful value to its continuation.
      let arg := if cont.isNone && i.isAppOf ``Except.ok then mkApp i a else a
      let (v, pf) ← strip (f.beta #[arg]) k
      let g ← mkLambdaFVars #[a] v
      let opt := mkConst ``Option [0]
      let inst := bindInst opt (mkConst ``instMonadOption [0])
      let result := mkApp6 (mkConst ``Bind.bind [0,0]) opt inst A (k.getArg! 0) y g
      return (result, ← mkAppM ``mapBind #[i, k.appArg!, x, y, cont.getD f, g, h, ← mkLambdaFVars #[a] pf])

/-- Remove `Except` if every return is successful. The proof puts `Except.ok`
back, under `Option.map` for a function that may not terminate. -/
def dropExcept? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnf (← inferType e)
  let optional := type.isAppOfArity ``Option 1
  let result := if optional then type.appArg! else type
  let (``Except, #[ε, A]) := result.getAppFnArgs | return none
  unless result.getAppFn == mkConst ``Except [0,0] do return none
  let k := okMap ε A
  let k ← if optional then mkAppM ``Option.map #[k] else pure k
  (strip e k).run

end J2L.Import.Safe
