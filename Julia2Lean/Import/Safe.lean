import Lean
import Julia2Lean.Import.SafeCongr
import Julia2Lean.Import.SafeMatrix
import Julia2Lean.Import.SafeHelpers
import Julia2Lean.Import.SafeExcept

/-!
# Removing unreachable undefined results

Read only the Lean function. Each call supplies facts about its arguments. At a
loop or recursion, retain just the facts that hold both on entry and on every
back edge. The proof of equality uses these facts even for a run that never ends.
-/

namespace J2L.Import.Safe

open Lean Meta

private theorem branches {α : Type} (p : α → Prop) (q : Prop) [Decidable q] (a b : α)
    (ha : q → p a) (hb : ¬q → p b) : p (if q then a else b) := by
  split <;> solve | apply ha; assumption | apply hb; assumption

private theorem sumBranches {A B R : Type} (p : R → Prop) (left : A → R) (right : B → R) (x : A ⊕ B)
    (hl : ∀ a, x = .inl a → p (left a)) (hr : ∀ b, x = .inr b → p (right b)) : p (Sum.elim left right x) := by
  cases x with
  | inl a => exact hl a rfl
  | inr b => exact hr b rfl

private theorem sumCongr {A B R : Type} {left left' : A → R} {right right' : B → R} (x : A ⊕ B)
    (hl : ∀ a, x = .inl a → left a = left' a) (hr : ∀ b, x = .inr b → right b = right' b) :
    Sum.elim left right x = Sum.elim left' right' x := by
  cases x with
  | inl a => exact hl a rfl
  | inr b => exact hr b rfl

private theorem maybeBranches {A R : Type} (p : R → Prop) (empty : R) (present : A → R) (x : Maybe A)
    (hn : p empty) (hs : ∀ a, p (present a)) :
    p (Maybe.casesOn (motive := fun _ => R) x empty present) := by
  cases x with
  | nothing => exact hn
  | some a => exact hs a

private theorem bindIte {A B : Type} (q : Prop) [Decidable q] (a b : Option A) (k : A → Option B) :
    (if q then a else b) >>= k = if q then a >>= k else b >>= k := by
  split <;> rfl

private theorem someIte {A : Type} (q : Prop) [Decidable q] {a b : Option A} {c d : A} (ha : a = some c) (hb : b = some d) :
    (if q then a else b) = some (if q then c else d) := by
  split <;> assumption

private theorem sameLeft {A : Type} (q : Prop) [Decidable q] {a b : A} (h : q → a = b) : (if q then a else b) = b := by
  split
  · exact h ‹_›
  · rfl

private theorem sameRight {A : Type} (q : Prop) [Decidable q] {a b : A} (h : ¬q → b = a) : (if q then a else b) = a := by
  split
  · rfl
  · exact h ‹_›

private def undefinedLeaf (e : Expr) : Bool :=
  match e.constName? with
  | some (.str _ "undefined") => true
  | _ => false

private def errorLeaf (e : Expr) : Bool :=
  e.isConstOf ``Except.error || e.isConstOf ``MonadExcept.throw || undefinedLeaf e

private def guarded (e : Expr) : Bool := (e.find? errorLeaf).isSome

private partial def needsProof (env : Environment) (base : Name) (e : Expr) : Bool :=
  (e.find? fun a => Id.run do
    if errorLeaf a then return true
    let some n := a.constName? | return false
    if !base.isPrefixOf n || (env.getModuleIdxFor? n).isSome then return false
    let some (.defnInfo d) := env.find? n | return false
    return needsProof env base d.value).isSome

private def project (a : Expr) : MetaM TransformStep := do
  if let (``Bind.bind, #[m, _, _, _, x, k]) := a.getAppFnArgs then
    if m.isConstOf ``Option && x.isAppOfArity ``Option.some 2 then return .visit (k.beta #[x.appArg!])
    if m.isAppOf ``Except && x.isAppOfArity ``Except.ok 3 then return .visit (k.beta #[x.appArg!])
    if m.isAppOf ``ExceptT && m.appArg!.isConstOf ``Option && x.isAppOfArity ``Option.some 2 &&
        x.appArg!.isAppOfArity ``Except.ok 3 then return .visit (k.beta #[x.appArg!.appArg!])
  if let (``Sum.elim, #[_, _, _, left, right, x]) := a.getAppFnArgs then
    if x.isAppOfArity ``Sum.inl 3 then return .visit (left.beta #[x.appArg!])
    if x.isAppOfArity ``Sum.inr 3 then return .visit (right.beta #[x.appArg!])
  if let (``callCases, #[_, _, _, ok, err, x]) := a.getAppFnArgs then
    if x.isAppOfArity ``Except.ok 3 then return .visit (ok.beta #[x.appArg!])
    if x.isAppOfArity ``Except.error 3 || x.isAppOfArity ``MonadExcept.throw 5 then return .visit (err.beta #[x.appArg!])
  if let (``Maybe.casesOn, #[_, _, x, empty, present]) := a.getAppFnArgs then
    if x.isAppOfArity ``Maybe.nothing 1 then return .visit empty
    if x.isAppOfArity ``Maybe.some 2 then return .visit (present.beta #[x.appArg!])
  if a.isAppOfArity ``Prod.fst 3 && a.appArg!.isAppOfArity ``Prod.mk 4 then return .done (a.appArg!.getArg! 2)
  if a.isAppOfArity ``Prod.snd 3 && a.appArg!.isAppOfArity ``Prod.mk 4 then return .done a.appArg!.appArg!
  return .done a

/-- Unfold only the helpers belonging to this function. In particular, leave
`recursion` and `whileLoop` as applications of the fixed point combinators. -/
private def expand (base : Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  transform e (pre := fun a => do
    if let .letE _ _ v b _ := a then return .visit (b.instantiate1 v)
    if a.isMData then return .visit a.consumeMData
    if a.isApp && a.getAppFn.isLambda then return .visit a.headBeta
    -- Keep the source helper's name across inlining, even for two loops on the same state type.
    if a.isAppOfArity ``whileLoop 4 || a.isAppOfArity ``whileLoop? 4 then
      let step := a.getArg! 2
      if let some n := step.getLambdaBody.getAppFn.constName? then
        if base.isPrefixOf n && (!step.isLambda || step.bindingName! != n ++ `state) then
          let X := a.getArg! 0
          let step' ← withLocalDeclD (n ++ `state) X fun x => mkLambdaFVars #[x] (step.beta #[x])
          return .visit (mkApp4 a.getAppFn X (a.getArg! 1) step' a.appArg!)
    if let some n := a.getAppFn.constName? then
      if base.isPrefixOf n && (env.getModuleIdxFor? n).isNone then
        if let some (.defnInfo d) := env.find? n then
          if d.levelParams.isEmpty then
            let v := d.value.beta a.getAppArgs
            if let (``recursion, #[X, r, .lam _ ty b bi, mono, init]) := v.getAppFnArgs then
              return .visit (mkApp5 v.getAppFn X r (.lam (n ++ `self) ty b bi) mono init)
            return .visit v
    return .continue) (post := project)

private initialize proofMiss : InternalExceptionId ← registerInternalExceptionId `J2L.Import.Safe.proofMiss

private def miss (reason : MessageData) : MetaM α := do
  trace[julia.safe] "{reason}"
  throw (.internal proofMiss)

private def tryProof? (k : MetaM α) : MetaM (Option α) := do
  let saved ← Meta.saveState
  try return some (← k) catch e =>
    let .internal id _ := e | throw e
    unless id == proofMiss do throw e
    saved.restore
    return none

private structure Search where
  rules : Rules
  /-- When to give up, in heartbeats. A limit in seconds would make the result depend on the load of the machine. -/
  lastHeartbeat : Nat
  known : Array Expr := #[]
  /-- Whether to simplify the bodies of loops, which needs invariants. -/
  loops : Bool := true
  /-- While the invariants of a loop are only being chosen: those that a pass did not keep. -/
  lost : Option (IO.Ref (Array Expr)) := none

private def Search.assume (s : Search) (h : Expr) := { s with known := s.known.push h }

/-- The facts of `s` where the sum `x` is the variant `value`, by `h : x = value`. -/
private def Search.at (s : Search) (x value h : Expr) : MetaM Search := do
  let mut known := s.known
  for k in s.known do
    let p ← inferType k
    unless (p.find? (· == x)).isSome do continue
    let F ← withLocalDeclD `x (← inferType x) fun z => mkLambdaFVars #[z] (p.replace fun e => if e == x then some z else none)
    let q ← transform (F.beta #[value]) (post := project)
    known := known.push (mkApp2 (mkConst ``id [0]) q (← mkEqMP (← mkCongrArg F h) k))
  return { s with known }

/-- Both branches of a choice between the variants of `x`, each with a name for its content and what is known then. -/
private def eachVariant (s : Search) (A B x : Expr) (k : Search → Expr → Expr → Bool → MetaM α) : MetaM (α × α) := do
  let side (ty : Expr) (tag : Name) (left : Bool) := withLocalDeclD `value ty fun a => do
    let value := mkApp3 (mkConst tag [0,0]) A B a
    withLocalDeclD `h (← mkEq x value) fun h => do k (← s.at x value h) a h left
  return (← side A ``Sum.inl true, ← side B ``Sum.inr false)

private def conditional (e : Expr) : Option Expr :=
  e.find? fun a => a.isAppOfArity ``ite 5 && !a.hasLooseBVars &&
    ((a.getArg! 0).isConstOf ``Int64 || (a.getArg! 0).isConstOf ``Bool)

private partial def Search.prove (s : Search) (p : Expr) : MetaM (Option Expr) := do
  if (← IO.getNumHeartbeats) ≥ s.lastHeartbeat then miss "index proof limit"
  if let some (_, a, b) := p.eq? then
    if a == b then return some (← mkEqRefl a)
  for h in s.known do if (← inferType h) == p then return some h
  let mut split := conditional p
  if split.isNone then
    if let some h ← s.rules.prove? s.known p then return some h
    for h in s.known do
      if let some t := conditional (← inferType h) then
        split := some t
        break
  let some t := split | trace[julia.safe] "unproved: {p}"; return none
  let #[ty, q, d, a, b] := t.getAppArgs | return none
  let motive (prop : Expr) := withLocalDeclD `v ty fun v =>
    mkLambdaFVars #[v] (prop.replace fun z => if z == t then some v else none)
  let side (cond v : Expr) (lemma_ : Name) := withLocalDeclD `h cond fun h => do
    let eq := mkApp6 (mkConst lemma_ [1]) q d h ty a b
    let known ← s.known.mapM fun k => do
      let prop ← inferType k
      if (prop.find? (· == t)).isNone then return k
      mkEqMP (← mkCongrArg (← motive prop) eq) k
    let goal ← motive p
    let some pf ← ({ s with known := known.push h } : Search).prove (goal.beta #[v]) | return none
    let pf ← if goal.bindingBody!.hasLooseBVars then mkEqMPR (← mkCongrArg goal eq) pf else pure pf
    return some (← mkLambdaFVars #[h] pf)
  let some ha ← side q a ``ite_eq_left | return none
  let some hb ← side (mkNot q) b ``ite_eq_right | return none
  return some (mkApp5 (mkConst ``Decidable.byCases [0]) q p d ha hb)

private def conjunction (ps : Array Expr) : Expr := ps.foldr mkAnd (mkConst ``True)

private def combine (ps hs : Array Expr) : Expr :=
  (ps.zip hs).foldr (fun (p, h) (q, k) => (mkAnd p q, mkApp4 (mkConst ``And.intro) p q h k))
    (mkConst ``True, mkConst ``True.intro) |>.2

private def Search.unpack (s : Search) (ps : Array Expr) (h : Expr) : Search := Id.run do
  let mut out := s
  let mut h := h
  for i in [:ps.size] do
    let a := ps[i]!
    let b := conjunction (ps.extract (i+1) ps.size)
    out := out.assume (mkApp3 (mkConst ``And.left) a b h)
    h := mkApp3 (mkConst ``And.right) a b h
  return out

private partial def fields (ty y : Expr) : Array Expr :=
  match ty.getAppFnArgs with
  | (``Prod, #[a, b]) => fields a (mkApp3 (mkConst ``Prod.fst [0,0]) a b y) ++
      fields b (mkApp3 (mkConst ``Prod.snd [0,0]) a b y)
  | (``Array, #[a]) => #[mkApp (mkConst ``Nat.toInt64) (mkApp2 (mkConst ``Array.size [0]) a y)]
  | (``String, #[]) => #[mkApp (mkConst ``Nat.toInt64) (mkApp (mkConst ``String.utf8ByteSize) y)]
  | (``Int64, #[]) => #[y]
  | _ => #[]

private partial def conditions (e : Expr) : StateM (Array Expr) Unit := do
  if e.isAppOfArity ``ite 5 then
    modify (·.push (e.getArg! 1))
    conditions (e.getArg! 3)
    conditions (e.getArg! 4)
  else if e.isApp then
    conditions e.appFn!
    conditions e.appArg!
  else if e.isLambda then conditions e.bindingBody!

/-- Scalar positions, lengths of arrays in the state, and upper bounds captured
by the step. A sum or an element that is never compared needs no invariant. -/
private partial def candidates (x body : Expr) (init? : Option Expr) : MetaM (Array Expr) := do
  let initial? (v : Expr) : MetaM (Option Expr) := init?.mapM fun init => transform (v.replaceFVar x init) (post := project)
  let mut state := fields (← inferType x) x
  let mut external := #[]
  let mut ps := #[]
  let tests := ((conditions body).run #[]).2
  -- The outer index may only be passed to an inner loop, where the comparisons occur.
  let starts := (← subterms body (·.isAppOfArity ``whileLoop 4)).map (·.appArg!)
  let sizes := state.filterMap fun v =>
    if v.isAppOf ``Nat.toInt64 && tests.any (fun q => (q.find? (· == v.appArg!)).isSome) then some v.appArg! else none
  state := state.filter fun v => (tests ++ starts).any fun q => (q.find? (· == v)).isSome
  for q in tests do
    -- A counter can stop at a computed limit, such as half the length of an array.
    if let some (ty, a, b) := q.eq? then
      if ty.isConstOf ``Int64 then
        for (v, limit) in [(a, b), (b, a)] do
          if state.contains v && !limit.hasLooseBVars && !limit.containsFVar x.fvarId! && !external.contains limit then
            external := external.push limit
    for id in (collectFVars {} q).fvarIds do
      if id == x.fvarId! then continue
      let y := mkFVar id
      for v in fields (← inferType y) y do
        if !external.contains v && (q.find? (· == v)).isSome then external := external.push v
  let int := mkApp (mkConst ``Int64.toInt)
  -- An iteration can write one element per pass, with the cursor pointing
  -- just past the elements written and the input providing an upper bound.
  for size in sizes do
    let count := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) size
    for v in state do
      unless v.isAppOf ``Nat.toInt64 do ps := ps.push (← mkEq (int v) (mkIntAdd count (mkIntLit 1)))
    for a in external do
      if a.isAppOf ``Nat.toInt64 then ps := ps.push (mkNatLE size a.appArg!)
  for v in state do
    if v.isAppOf ``Nat.toInt64 then
      let size := v.appArg!
      if let some initial ← initial? size then ps := ps.push (← mkEq size initial)
      for w in external do ps := ps.push (← mkLE w v)
    else
      for n in [1, 0] do ps := ps.push (← mkLE (← mkNumeral (mkConst ``Int64) n) v)
      if let some initial ← initial? v then
        if initial.hasFVar && (body.find? fun e => e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 4 == v).isSome then
          ps := ps.push (← mkLE initial v)
    for w in state ++ external do
      if v != w then
        ps := ps.push (← mkLE v w)
        if state.contains w && !v.isAppOf ``Nat.toInt64 && !w.isAppOf ``Nat.toInt64 then
          ps := ps.push (← mkLT v w)
  -- One counter goes up while another goes down, as when a loop runs from both ends to the middle.
  let moves (op : Name) (v : Expr) := (body.find? fun e => e.isAppOfArity op 6 && e.getArg! 4 == v && !e.appArg!.hasFVar).isSome
  for v in state do
    for w in state do
      if moves ``HAdd.hAdd v && moves ``HSub.hSub w then
        let now := mkIntAdd (int v) (int w)
        if let some initial ← initial? now then ps := ps.push (← mkEq now initial)
  -- A moving interval may be held as (first, length) rather than (first, last).
  if tests.any fun q => (q.find? (·.isAppOf ``HShiftRight.hShiftRight)).isSome then
    for i in [:state.size] do
      for j in [i+1:state.size] do
        for n in external do
          if n.isAppOf ``Nat.toInt64 then
            ps := ps.push (mkIntLE (mkIntAdd (int state[i]!) (int state[j]!)) (mkIntAdd (int n) (mkIntLit 1)))
  -- What holds in one variant of a part of the state.
  for (A, B, part) in sums (← inferType x) x do
    for (ty, tag) in [(A, ``Sum.inl), (B, ``Sum.inr)] do
      let inject := mkApp2 (mkConst tag [0,0]) A B
      ps := ps ++ (← withLocalDeclD `x ty fun a => do
        let body ← transform (body.replace fun e => if e == part then some (mkApp inject a) else none) (post := project)
        let start? := (← initial? part).bind fun v => if v.isAppOfArity tag 3 then some v.appArg! else none
        let facts := (← candidates a body start?).filter (·.containsFVar a.fvarId!)
        facts.mapM fun p => do
          let yes ← mkLambdaFVars #[a] p
          let no (ty : Expr) := mkLambda `x .default ty (mkConst ``True)
          let (left, right) := if tag == ``Sum.inl then (yes, no B) else (no A, yes)
          return mkApp6 (mkConst ``Sum.elim [0,0,1]) A B (mkSort 0) left right part)
  return ps
where
  sums (ty y : Expr) : Array (Expr × Expr × Expr) := match ty.getAppFnArgs with
    | (``Prod, #[a, b]) => part a (mkApp3 (mkConst ``Prod.fst [0,0]) a b y) ++ part b (mkApp3 (mkConst ``Prod.snd [0,0]) a b y)
    | _ => #[]
  part (ty y : Expr) : Array (Expr × Expr × Expr) := match ty.getAppFnArgs with
    | (``Sum, #[a, b]) => #[(a, b, y)]
    | _ => sums ty y

private structure Edge where
  tests : Array Expr
  next : Expr

/-- The conditions reaching each call or continuation, with the content of a variant as a loose variable. -/
private partial def edges (self : Option Expr) (e : Expr) (tests : Array Expr := #[]) : Array Edge := Id.run do
  if let (``ite, #[_, q, _, a, b]) := e.getAppFnArgs then
    if q.hasLooseBVars then return edges self a tests ++ edges self b tests
    return edges self a (tests.push q) ++ edges self b (tests.push (mkNot q))
  if let some f := self then
    if !e.containsFVar f.fvarId! then return #[]
    if e.isApp && e.appFn! == f then return #[⟨tests, e.appArg!⟩]
    if e.isLambda then return edges self e.bindingBody! tests
    if e.isApp then return edges self e.appFn! tests ++ edges self e.appArg! tests
    return #[]
  if let (``Maybe.casesOn, #[_, _, _, empty, present]) := e.getAppFnArgs then
    return edges none empty tests ++ edges none present.getLambdaBody tests
  if let (``Sum.elim, #[_, _, _, left, right, _]) := e.getAppFnArgs then
    return edges none left.getLambdaBody tests ++ edges none right.getLambdaBody tests
  if e.isAppOfArity ``Option.some 2 then return edges none e.appArg! tests
  if e.isAppOfArity ``Sum.inl 3 then return #[⟨tests, e.appArg!⟩]
  return #[]

private def atState (x next p : Expr) : MetaM Expr := do
  transform (p.replaceFVar x next) (post := project)

private def proveAt (s : Search) (ps : Array Expr) (x y : Expr) : MetaM Expr := do
  let qs ← ps.mapM (atState x y)
  let hs ← (ps.zip qs).mapM fun (p, q) => do
    if let some h ← s.prove q then return h
    let some lost := s.lost | miss m!"could not re-establish {q}"
    lost.modify (·.push p)
    mkSorry q true
  return combine qs hs

/-- A field can carry the same length at different positions in different
variants. Each candidate constrains only one variant of the state. -/
private partial def lengthFacts (X : Expr) (lengths : Array Expr) : MetaM (Array Expr) := do
  if let (``Sum, #[A, B]) := X.getAppFnArgs then
    let join := mkApp3 (mkConst ``Sum.elim [0,0,1]) A B (mkSort 0)
    let skip (ty : Expr) := mkLambda `x .default ty (mkConst ``True)
    let left ← lengthFacts A lengths
    let right ← lengthFacts B lengths
    return left.map (fun p => mkApp2 join p (skip B)) ++ right.map (fun p => mkApp2 join (skip A) p)
  withLocalDeclD `x X fun x => do
    let mut ps := #[]
    for v in fields X x do
      for n in lengths do ps := ps.push (← mkLambdaFVars #[x] (← mkEq v n))
    return ps

private def carried (x next : Expr) (source ps : Array Expr) : MetaM (Array Expr) :=
  ps.filterM fun p => do
    let q ← atState x next p
    if q.isConstOf ``True then return true
    let some (_, v, n) := q.eq? | return false
    return v == n || source.contains q

/-- Open each dispatch branch before inspecting its back edges, so that
projections of the source state are distinct from continuation arguments. -/
private partial def prune (x y body : Expr) (inject : Expr → Expr) (ps : Array Expr) : MetaM (Array Expr) := do
  if ps.isEmpty then return #[]
  if let (``Sum.elim, #[A, B, _, l, r, v]) := body.getAppFnArgs then
    if v == y then
      let side (ty f : Expr) (tag : Name) (qs : Array Expr) := withLocalDeclD `x ty fun z =>
        prune x z (f.beta #[z]) (fun w => inject (mkApp3 (mkConst tag [0,0]) A B w)) qs
      return ← side B r ``Sum.inr (← side A l ``Sum.inl ps)
  let source ← ps.mapM (atState x (inject y))
  let mut live := ps
  for c in edges none body do
    live ← carried x c.next source live
  return live

private def resume (k r : Expr) : MetaM Expr := transform (k.beta #[r]) (post := project)

mutual

private partial def invariant (s : Search) (x init body : Expr) (self : Option Expr) : MetaM (Array Expr × Expr) := do
  let mut facts := #[]
  for p in ← candidates x body (some init) do
    let p₀ ← atState x init p
    if let some h ← s.prove p₀ then facts := facts.push (p, p₀, h)
  -- `keep` knows the content of a variant, `edges` does not.
  let (calls, inside) := (edges self body).partition fun c => self.isSome || !c.next.hasLooseBVars
  repeat
    let before := facts.size
    for c in calls do
      let vars := (facts.map (·.1)) ++ c.tests
      facts ← withLocalDeclsDND (vars.map (fun p => (`h, p))) fun hs => do
        let s := { s with known := s.known ++ hs }
        facts.filterM fun (p, _, _) => do
          let q ← atState x c.next p
          if q.hasLooseBVars then return false
          if q == p then return true
          return (← s.prove q).isSome
    if facts.size == before then break
  -- A pass that ends in an inner loop needs what holds there. `keep` finds it, and says which facts it cannot prove again.
  let ty ← inferType body
  let optional := ty.isAppOfArity ``Option 1
  if self.isNone && (optional || !inside.isEmpty) then
    if let (``Sum, #[X, R]) := (if optional then ty.appArg! else ty).getAppFnArgs then
      repeat
        if facts.isEmpty then break
        let lost ← IO.mkRef #[]
        let ps := facts.map (·.1)
        discard <| tryProof? <| withLocalDeclD `inv (conjunction ps) fun h => do
          let pred := mkApp3 (mkConst (if optional then ``Keeps? else ``Keeps)) X R (← mkLambdaFVars #[x] (conjunction ps))
          discard <| keep ({ s with lost := some lost }.unpack ps h) ps x pred body
        let lost ← lost.get
        if lost.isEmpty then break
        facts := facts.filter fun (p, _, _) => !lost.contains p
  trace[julia.safe] "invariant: {conjunction (facts.map (·.1))}"
  return (facts.map (·.1), combine (facts.map (·.2.1)) (facts.map (·.2.2)))

private partial def keep (s : Search) (ps : Array Expr) (x pred e : Expr)
    (exit : Option (Search → Expr → MetaM Expr) := none) : MetaM Expr := do
  match e.getAppFnArgs with
  | (``ite, #[ty, q, d, a, b]) =>
    let side (cond v : Expr) := withLocalDeclD `h cond fun h => do
      mkLambdaFVars #[h] (← keep (s.assume h) ps x pred v exit)
    return mkApp8 (mkConst ``branches) ty pred q d a b (← side q a) (← side (mkNot q) b)
  | (``Maybe.casesOn, #[A, _, v, empty, present]) =>
    let hn ← keep s ps x pred empty exit
    let hs ← withLocalDeclD `value A fun a => do mkLambdaFVars #[a] (← keep s ps x pred (present.beta #[a]) exit)
    return mkApp8 (mkConst ``maybeBranches) A (← inferType empty) pred empty present v hn hs
  | (``Sum.elim, #[A, B, R, left, right, v]) =>
    let (hl, hr) ← eachVariant s A B v fun s a h isLeft => do
      mkLambdaFVars #[a, h] (← keep s ps x pred ((if isLeft then left else right).beta #[a]) exit)
    return mkApp9 (mkConst ``sumBranches) A B R pred left right v hl hr
  | (``Option.some, #[A, a]) =>
    let present ← withLocalDeclD `v A fun v => mkLambdaFVars #[v] (mkApp pred (mkApp2 e.getAppFn A v))
    keep s ps x present a exit
  | (``Option.none, _) => return mkConst ``True.intro
  | (``Sum.inr, #[_, _, r]) =>
    if let some post := exit then post s r else return mkConst ``True.intro
  | (``Bind.bind, #[_, _, _, A, m, k]) =>
    if let (``ite, #[_, q, d, a, b]) := m.getAppFnArgs then
      let h := mkAppN (mkConst ``bindIte) #[m.appFn!.appFn!.appFn!.appFn!.appArg!.appArg!, A, q, d, a, b, k]
      let some (_, _, e') := (← inferType h).eq? | miss "no equation"
      return ← mkEqMPR (← mkCongrArg pred h) (← keep s ps x pred (← transform e' (post := project)) exit)
    let (``whileLoop, #[X, R, step, init]) := m.getAppFnArgs | miss m!"unknown inner loop {m}"
    let after (r : Expr) := resume k r
    let post ← withLocalDeclD `r R fun r => mkLambdaFVars #[r] (mkApp pred (k.beta #[r]))
    let (inv, stepProof, start) ← inner X R step init ``Returns post after
    return mkAppN (mkConst ``bindKeeps) #[X, R, A, step, inv, k, pred, mkConst ``True.intro, stepProof, init, start]
  | (``Sum.inl, #[_, _, y]) => proveAt s ps x y
  | (n, #[X, R, step, init]) =>
    let some (holds, lemma_) := if n == ``whileLoop then some (``Returns, ``loopKeeps) else
        if n == ``whileLoop? then some (``Returns?, ``loopKeeps?) else none | miss m!"unknown continuation {e}"
    let some_ (r : Expr) := mkApp2 (mkConst ``Option.some [0]) R r
    let post ← withLocalDeclD `r R fun r => mkLambdaFVars #[r] (mkApp pred (some_ r))
    let (inv, stepProof, start) ← inner X R step init holds post (pure <| some_ ·)
    return mkAppN (mkConst lemma_) #[X, R, step, inv, pred, mkConst ``True.intro, stepProof, init, start]
  | _ => miss m!"unknown continuation {e}"
where
  /-- An inner loop: its invariant, that a pass keeps it or ends with `post`, and that it holds at the start. -/
  inner (X R step init : Expr) (holds : Name) (post : Expr) (after : Expr → MetaM Expr) : MetaM (Expr × Expr × Expr) :=
    withLocalDeclD `inner X fun y => do
      let body := step.beta #[y]
      let (qs, start) ← invariant s y init body none
      let inv ← mkLambdaFVars #[y] (conjunction qs)
      let stepProof ← withLocalDeclD `inv (conjunction qs) fun h => do
        mkLambdaFVars #[y, h] (← keep (s.unpack qs h) qs y (mkApp4 (mkConst holds) X R inv post) body
          (some fun t r => do keep t ps x pred (← after r) exit))
      return (inv, stepProof, start)

end

private def loopInvariant (s : Search) (X x init step body : Expr) : MetaM (Array Expr × Expr) := do
  unless X.isAppOfArity ``Sum 2 && body.isAppOfArity ``Sum.elim 6 && body.appArg! == x do
    return ← invariant s x init body none
  let sizes ← subterms (mkApp step init) fun a => a.isAppOfArity ``Array.size 2 && !a.hasLooseBVars
  let facts ← lengthFacts X (sizes.map (mkApp (mkConst ``Nat.toInt64)))
  let mut ps ← carried x init #[] (facts.map (mkApp · x))
  repeat
    let before := ps.size
    ps ← prune x x body id ps
    if ps.size == before then break
  trace[julia.safe] "invariant: {conjunction ps}"
  return (ps, ← proveAt s ps x init)

private structure RecCall where
  f : Expr
  g : Expr
  ih : Expr
  state : Expr
  facts : Array Expr

private structure Change where
  value : Expr
  proof : Expr

private def unchanged (e : Expr) : MetaM Change := return ⟨e, ← mkEqRefl e⟩

/-- Both the equation and preservation are conditional on the current
variant's facts. Split the state once to construct both proofs. -/
private partial def loopStep (s : Search) (ps : Array Expr) (x pred : Expr)
    (change : Search → Expr → MetaM Change) (y body : Expr) (inject : Expr → Expr) :
    MetaM (Expr × Expr × Expr) := do
  let qs ← if y == x then pure ps else ps.mapM (atState x (inject y))
  let inv := conjunction qs
  if let (``Sum.elim, #[A, B, R, l, r, v]) := body.getAppFnArgs then
    if v == y then
      let side (ty f : Expr) (tag : Name) := withLocalDeclD `x ty fun z =>
        loopStep s ps x pred change z (f.beta #[z]) (fun w => inject (mkApp3 (mkConst tag [0,0]) A B w))
      let (l', leq, lk) ← side A l ``Sum.inl
      let (r', req, rk) ← side B r ``Sum.inr
      let new := mkApp6 body.getAppFn A B R l' r' y
      let cases (goal hl hr : Expr) := do
        let motive ← mkLambdaFVars #[y] (← mkArrow inv goal)
        return mkApp5 (mkConst ``Sum.rec [0,0,0]) A B motive hl hr
      return (← mkLambdaFVars #[y] new, ← cases (← mkEq body new) leq req, ← cases (mkApp pred body) lk rk)
  withLocalDeclD `inv inv fun h => do
    let s := s.unpack qs h
    let new ← change s body
    let kept ← keep s ps x pred body
    return (← mkLambdaFVars #[y] new.value, ← mkLambdaFVars #[y, h] new.proof, ← mkLambdaFVars #[y, h] kept)

private theorem span (a b : Int64) : 1 + (b - (a + 2)) = b - a - 1 := by
  rw [← Int64.sub_sub, Int64.add_comm, show (2 : Int64) = 1 + 1 from rfl, ← Int64.sub_sub, Int64.sub_add_cancel]

/-- What is left where `e` undoes an operation, such as `x + b - b`, `b - (b - x)` and `(xs.push x).pop`, with a proof. -/
private def cancellation? (e : Expr) : Option (Expr × Expr) := do
  let difference? (z : Expr) : Option (Expr × Expr) := match z.getAppFnArgs with
    | (``HSub.hSub, #[_, _, _, _, x, c]) => some (x, c)
    | _ => none
  if let (``Array.pop, #[A, z]) := e.getAppFnArgs then
    let (``Array.push, #[_, xs, x]) := z.getAppFnArgs | none
    return (xs, mkApp3 (mkConst ``Array.pop_push [0]) A xs x)
  if let (``HAdd.hAdd, #[.const ``Int64 _, _, _, _, y, z]) := e.getAppFnArgs then
    if let some (x, c) := difference? z then if y == c then return (x, mkApp2 (mkConst ``add_sub_cancel_middle) y x)
    let (x, c) ← difference? y
    if z == c then return (x, mkApp2 (mkConst ``Int64.sub_add_cancel) x z) else none
  let (``HSub.hSub, #[.const ``Int64 _, _, _, _, z, b]) := e.getAppFnArgs | none
  if let some (c, x) := difference? b then if z == c then return (x, mkApp2 (mkConst ``sub_sub_self) z x)
  let (``HAdd.hAdd, #[_, _, _, _, x, y]) := z.getAppFnArgs | none
  if y == b then return (x, mkApp2 (mkConst ``Int64.add_sub_cancel) x b)
  if x == b then return (y, mkApp2 (mkConst ``add_sub_cancel_left) b y)
  none

/-- `#[] = xs`, where `b` is `a` with the vector `xs` in the place of `#[]` and the facts of `s` say that it has no elements:
a proof of `a = b`. -/
private def sameWhenEmpty? (s : Search) (a b : Expr) : MetaM (Option Expr) := do
  let rec difference (a b : Expr) : Option (Expr × Expr) :=
    if a == b then none else match a, b with
    | .app f x, .app g y =>
      if a.isAppOfArity ``List.toArray 2 then some (a, b) else difference f g <|> difference x y
    | _, _ => some (a, b)
  let some (nothing, xs) := difference a b | return none
  let (``List.toArray, #[A, l]) := nothing.getAppFnArgs | return none
  unless l.isAppOf ``List.nil && !xs.hasLooseBVars do return none
  let F ← withLocalDeclD `xs (mkApp (mkConst ``Array [0]) A) fun x =>
    mkLambdaFVars #[x] (b.replace fun e => if e == xs then some x else none)
  unless F.beta #[nothing] == a do return none
  let some h ← s.prove (mkNatEq (mkApp2 (mkConst ``Array.size [0]) A xs) (mkNatLit 0)) | return none
  mkCongrArg F (← mkEqSymm (← mkAppM ``Array.eq_empty_of_size_eq_zero #[h]))

/-- `a` and `b` are the same where `q` decides between them: one of them, and a proof. -/
private def oneBranch? (s : Search) (q d a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← inferType a
  let under (cond x y : Expr) := withLocalDeclD `h cond fun h => do
    let some pf ← if x == y then some <$> mkEqRefl x else sameWhenEmpty? (s.assume h) x y | return none
    return some (← mkLambdaFVars #[h] pf)
  if let some h ← under q a b then return some (b, mkApp6 (mkConst ``sameLeft) ty q d a b h)
  if let some h ← under (mkNot q) b a then return some (a, mkApp6 (mkConst ``sameRight) ty q d a b h)
  return none

/-- The result of a loop that only counts up to a number, and a proof. -/
private def counted? (s : Search) (loop : Expr) : MetaM (Option (Expr × Expr)) := do
  let #[X, R, .lam _ _ body _, init] := loop.getAppArgs | return none
  unless X.isConstOf ``Int64 do return none
  let (``ite, #[_, q, _, last, next]) := body.getAppFnArgs | return none
  let some (_, .bvar 0, n) := q.eq? | return none
  let (``Sum.inr, #[_, _, r]) := last.getAppFnArgs | return none
  if n.hasLooseBVars || r.hasLooseBVars then return none
  let (``Sum.inl, #[_, _, y]) := next.getAppFnArgs | return none
  let one ← mkNumeral (mkConst ``Int64) 1
  unless y == (← withLocalDeclD `x X fun x => do return (← mkAdd x one).abstract #[x]) do return none
  let some h ← s.prove (← mkLE init n) | return none
  return some (mkApp2 (mkConst ``Option.some [0]) R r, mkApp5 (mkConst ``countUp) R n r init h)

/-- What `e` returns, if it always returns something, and a proof. -/
private partial def returned? (e : Expr) : Option (Expr × Expr) := do
  match e.getAppFnArgs with
  | (``Option.some, #[A, a]) => return (a, mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) A) e)
  | (``ite, #[ty, q, d, a, b]) =>
    let (c, hc) ← returned? a
    let (f, hf) ← returned? b
    let A := ty.appArg!
    return (mkApp5 e.getAppFn A q d c f, mkAppN (mkConst ``someIte) #[A, q, d, a, b, c, f, hc, hf])
  | _ => none

private def condition (s : Search) (q d : Expr) : MetaM (Expr × Expr × Expr) := do
  let mut test := q
  let mut dec := d
  let mut proof ← mkEqRefl q
  if let some val := conditional q then
    let #[ty, p, inst, a, b] := val.getAppArgs | return (q, d, proof)
    let motive ← withLocalDeclD `v ty fun v => mkLambdaFVars #[v] (q.replace fun z => if z == val then some v else none)
    if let some h ← s.prove p then
      test := motive.beta #[a]
      proof ← mkCongrArg motive (mkApp6 (mkConst ``ite_eq_left [1]) p inst h ty a b)
      dec ← synthInstance (mkApp (mkConst ``Decidable) test)
    else
      let implies (x y : Expr) := withLocalDeclD `h x fun hx => do
        let some h ← (s.assume hx).prove y | return none
        return some (← mkLambdaFVars #[hx] h)
      if let some hp ← implies q p then
        if let some hq ← implies p q then
          test := p
          dec := inst
          proof := mkApp3 (mkConst ``propext) q p (mkApp4 (mkConst ``Iff.intro) q p hp hq)
  if let (``And, #[a, b]) := test.getAppFnArgs then
    for (known, other, lemma_) in [(a, b, ``and_iff_right), (b, a, ``and_iff_left)] do
      if let some h ← s.known.findM? fun h => return (← inferType h) == known then
        let same := mkApp3 (mkConst ``propext) test other (mkApp3 (mkConst lemma_) known other h)
        proof ← mkEqTrans proof same
        test := other
        dec ← synthInstance (mkApp (mkConst ``Decidable) test)
        break
  if (test.find? (·.isAppOf ``HSub.hSub)).isSome then
    let thms ← [``span, ``Int64.add_sub_cancel, ``Int64.sub_add_cancel, ``sub_sub_self, ``add_sub_cancel_left, ``add_sub_cancel_middle].foldlM (·.addConst ·) ({} : SimpTheorems)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simp test ctx
    if let some h := r.proof? then
      test := r.expr
      proof ← mkEqTrans proof h
      dec ← synthInstance (mkApp (mkConst ``Decidable) test)
  return (test, dec, proof)

private def failure (e : Expr) : Bool :=
  guarded e && !(e.find? (·.isAppOfArity ``ite 5)).isSome

/-- A candidate only. Every exit of the inner loop has to justify this change. -/
private def withoutChecks (e : Expr) : MetaM Expr :=
  transform e (pre := fun a => do
    if let (``ite, #[_, _, _, yes, no]) := a.getAppFnArgs then
      if failure no then return .visit yes
      if failure yes then return .visit no
    return .continue)

private partial def rewrite (s : Search) (e : Expr) (call : Option RecCall := none) : MetaM Change := do
  let needed (a : Expr) := guarded a || (a.find? (fun z => (cancellation? z).isSome || z.isAppOfArity ``ite 5)).isSome ||
    (call.any fun c => a.containsFVar c.f.fvarId!)
  unless needed e do return ← unchanged e
  if let some (value, proof) := cancellation? e then
    let c ← rewrite s value call
    return ⟨c.value, ← mkEqTrans proof c.proof⟩
  -- `value`, equal to `e` by `proof`, where the loop before the rest may have a known result.
  let resumed (value proof : Expr) : MetaM Change := do
    unless (value.getArg! 4).isAppOf ``Option.some do return ⟨value, proof⟩
    let c ← rewrite s (← transform value (post := project)) call
    return ⟨c.value, ← mkEqTrans proof c.proof⟩
  if !s.loops && (e.isAppOf ``whileLoop || e.isAppOf ``whileLoop? || e.isAppOf ``recursion) then return ← unchanged e
  if let some c := call then
    if e.isApp && e.appFn! == c.f then
      let h ← proveAt s c.facts c.state e.appArg!
      return ⟨mkApp c.g e.appArg!, mkApp2 c.ih e.appArg! h⟩
  match e.getAppFnArgs with
  | (``ite, #[ty, q, d, a, b]) =>
    for (bad, good, p, lemma_) in [(b, a, q, ``ite_eq_left), (a, b, mkNot q, ``ite_eq_right)] do
      let proved ← if failure bad then s.prove p else s.rules.prove? s.known p
      if let some h := proved then
        let t ← rewrite (s.assume h) good call
        let chosen := mkApp6 (mkConst lemma_ [1]) q d h ty a b
        return ⟨t.value, ← mkEqTrans chosen t.proof⟩
    let side (cond v : Expr) := withLocalDeclD `h cond fun h => do
      let c ← rewrite (s.assume h) v call
      return (c.value, ← mkLambdaFVars #[h] c.proof)
    let (r, d', same) ← condition s q d
    let (a', ha) ← side r a
    let (b', hb) ← side (mkNot r) b
    let h := mkAppN (mkConst ``ite_congr [1]) #[ty, q, r, a, b, a', b', d, d', same, ha, hb]
    if let some (v, one) ← oneBranch? s r d' a' b' then return ⟨v, ← mkEqTrans h one⟩
    return ⟨mkApp5 e.getAppFn ty r d' a' b', h⟩
  | (``Sum.elim, #[A, B, R, left, right, x]) =>
    let ((l, hl), (r, hr)) ← eachVariant s A B x fun s a h isLeft => do
      let f := if isLeft then left else right
      let c ← rewrite s (f.beta #[a]) call
      let value ← mkLambdaFVars #[a] c.value
      return (if f.isLambda then .lam f.bindingName! value.bindingDomain! value.bindingBody! .default else value, ← mkLambdaFVars #[a, h] c.proof)
    return ⟨mkApp6 e.getAppFn A B R l r x, mkAppN (mkConst ``sumCongr) #[A, B, R, left, l, right, r, x, hl, hr]⟩
  | (``Bind.bind, #[m, inst, R, A, loop, k]) =>
    if let (``ite, #[_, q, d, a, b]) := loop.getAppFnArgs then
      if s.loops && m.isConstOf ``Option && (loop.find? (·.isAppOf ``whileLoop)).isSome then
        let h := mkAppN (mkConst ``bindIte) #[R, A, q, d, a, b, k]
        let some (_, _, e') := (← inferType h).eq? | miss "no equation"
        let c ← rewrite s (← transform e' (post := project)) call
        return ⟨c.value, ← mkEqTrans h c.proof⟩
    if s.loops && m.isConstOf ``Option && loop.isAppOfArity ``whileLoop 4 && guarded k then
      let l ← withoutChecks k
      if l != k then
        let X := loop.getArg! 0
        let step := loop.getArg! 2
        let init := loop.appArg!
        let result ← rewrite s loop call
        let proof? ← tryProof? <| withLocalDeclD `state X fun x => do
          let body := step.beta #[x]
          let (ps, start) ← invariant s x init body none
          let inv ← mkLambdaFVars #[x] (conjunction ps)
          let post ← withLocalDeclD `r R fun r => do mkLambdaFVars #[r] (← mkEq (k.beta #[r]) (l.beta #[r]))
          let pred := mkApp4 (mkConst ``Returns) X R inv post
          let exit (t : Search) (r : Expr) := do
            let c ← rewrite t (← resume k r) call
            unless c.value == (← resume l r) do miss "the continuation still needs its guard"
            return c.proof
          withLocalDeclD `inv (conjunction ps) fun h => do
            let pf ← mkLambdaFVars #[x, h] (← keep (s.unpack ps h) ps x pred body (some exit))
            return mkAppN (mkConst ``bindEq) #[X, R, A, step, inv, k, l, pf, init, start, result.value, result.proof]
        if let some proof := proof? then return ← resumed (mkApp6 e.getAppFn m inst R A result.value l) proof
    if s.loops && m.isConstOf ``Option && loop.isAppOfArity ``whileLoop 4 then
      let result ← rewrite s loop call
      if result.value.isAppOf ``Option.some then
        return ← resumed (mkApp6 e.getAppFn m inst R A result.value k) (← mkCongrFun (← mkCongrArg (mkAppN e.getAppFn #[m, inst, R, A]) result.proof) k)
  | (n, #[X, R, step, init]) =>
    if n == ``whileLoop || n == ``whileLoop? then
      return ← withLocalDeclD (if step.isLambda then step.bindingName! else `state) X fun x => do
        let body := step.beta #[x]
        let (ps, start) ← loopInvariant s X x init step body
        let inv ← mkLambdaFVars #[x] (conjunction ps)
        let optional := n == ``whileLoop?
        let pred := mkApp3 (mkConst (if optional then ``Keeps? else ``Keeps)) X R inv
        let (step', eq, kept) ← loopStep s ps x pred (fun t b => rewrite t b call) x body id
        let proof := mkAppN (mkConst (if optional then ``loopEq? else ``loopEq)) #[X, R, step, step', inv, eq, kept, init, start]
        let first ← rewrite s init call
        let loop := mkApp3 e.getAppFn X R step'
        let proof ← mkEqTrans proof (← mkCongrArg loop first.proof)
        let (loop, init) := (mkApp loop first.value, first.value)
        if optional then
          let some (t, h) := returned? step'.getLambdaBody | return ⟨loop, proof⟩
          let (t, h) := (step'.updateLambdaE! X t, .lam step'.bindingName! X h .default)
          return ⟨mkApp4 (mkConst ``whileLoop) X R t init, ← mkEqTrans proof (mkApp6 (mkConst ``loopTotal) X R step' t h init)⟩
        if let some (v, h) ← counted? s loop then return ⟨v, ← mkEqTrans proof h⟩
        if let some (loop, h) ← mergeCounters? X R step' init then return ⟨loop, ← mkEqTrans proof h⟩
        return ⟨loop, proof⟩
  | (``recursion, #[X, R, step, mono, init]) =>
    let F ← mkArrow X (mkApp (mkConst ``Option [0]) R)
    let self := if step.isLambda then step.bindingName! else `self
    return ← withLocalDeclD `f F fun f => withLocalDeclD self F fun g => withLocalDeclD `state X fun x => do
      let body := step.beta #[f, x]
      let (ps, start) ← invariant s x init body (some f)
      let inv ← mkLambdaFVars #[x] (conjunction ps)
      let ihTy ← mkForallFVars #[x] (← mkArrow (conjunction ps) (← mkEq (mkApp f x) (mkApp g x)))
      withLocalDeclD `ih ihTy fun ih => withLocalDeclD `inv (conjunction ps) fun h => do
        let new ← rewrite (s.unpack ps h) body (some ⟨f, g, ih, x, ps⟩)
        let step' ← mkLambdaFVars #[g, x] new.value
        let eq ← mkLambdaFVars #[f, g, ih, x, h] new.proof
        let monoTy := (← whnfCore (← inferType (mkApp3 e.getAppFn X R step'))).bindingDomain!
        let m ← mkFreshExprSyntheticOpaqueMVar monoTy
        Monotonicity.solveMono (goal := m.mvarId!)
        let mono' ← instantiateMVars m
        let proof := mkAppN (mkConst ``recEq) #[X, R, step, step', mono, mono', inv, eq, init, start]
        return ⟨mkApp5 e.getAppFn X R step' mono' init, proof⟩
  | _ => pure ()
  if e.isLambda then
    return ← withLocalDeclD e.bindingName! e.bindingDomain! fun x => do
      let b ← rewrite s (e.bindingBody!.instantiate1 x) call
      return ⟨← mkLambdaFVars #[x] b.value, ← mkFunExt (← mkLambdaFVars #[x] b.proof)⟩
  if e.isApp then
    let f := e.appFn!
    let a := e.appArg!
    -- Changing a dependent argument would change the result type, for example
    -- the instance type in `@decide p`. Only the function can change by equality.
    let changeArg := needed a && (← whnf (← inferType f)).isArrow
    if !changeArg && call.any (fun c => a.containsFVar c.f.fvarId!) then
      miss "recursive call in a dependent argument"
    if !needed f then
      unless changeArg do return ← unchanged e
      let a' ← rewrite s a call
      return ⟨mkApp f a'.value, ← mkCongrArg f a'.proof⟩
    let f' ← rewrite s f call
    if !changeArg then return ⟨mkApp f'.value a, ← mkCongrFun f'.proof a⟩
    let a' ← rewrite s a call
    return ⟨mkApp f'.value a'.value, ← mkCongr f'.proof a'.proof⟩
  unchanged e

private partial def remaining (e : Expr) (path : Array String := #[]) : MetaM (Array String) := do
  unless (e.find? undefinedLeaf).isSome do return #[]
  if undefinedLeaf e then return #[if path.isEmpty then "undefined" else String.intercalate ", " path.toList]
  if let (``recursion, #[_, _, body, _, init]) := e.getAppFnArgs then
    return (← remaining body path) ++ (← remaining init path)
  if let (``ite, #[_, q, _, a, b]) := e.getAppFnArgs then
    let test := (← ppExpr q).pretty
    return (← remaining a (path.push test)) ++ (← remaining b (path.push s!"¬({test})"))
  if e.isLambda then return ← lambdaTelescope e fun _ body => remaining body path
  if e.isApp then return (← remaining e.appFn! path) ++ (← remaining e.appArg! path)
  return #[]

/-- A function, a proof of pointwise equality, and any paths still leading to
`undefined`. The size hypotheses follow all arguments, in argument order. When
all exits succeed, the equality puts `Except.ok` back on the right. Without `loops`, only what is outside loops and
helpers changes, and only if the function gets shorter. -/
def simplifyUnder (base : Name) (value : Expr) (sizeBounds := true) (loops := true) : MetaM (Expr × Expr × Array String) := do
  let lastHeartbeat := (← IO.getNumHeartbeats) + 1000000000
  lambdaTelescope value fun args body => do
    let mut bounds := #[]
    if sizeBounds then
      for x in args do
        let ty ← inferType x
        let size ← match ty.getAppFnArgs with
          | (``Array, #[a]) => pure (mkApp2 (mkConst ``Array.size [0]) a x)
          | (``String, #[]) => pure (mkApp (mkConst ``String.utf8ByteSize) x)
          | (``JuliaMatrix, #[a]) =>
            bounds := bounds.push (`fits, mkApp2 (mkConst ``JuliaMatrix.Fits) a x)
            continue
          | _ => continue
        bounds := bounds.push (`small, ← mkLT size (mkNatLit (2^63 - 1)))
    withLocalDeclsDND bounds fun hs => do
      let refl := do mkLambdaFVars (args ++ hs) (← mkEqRefl body)
      -- A function that has lost all its exceptions may still have the type of one that throws.
      unless needsProof (← getEnv) base body || (body.find? fun e => (cancellation? e).isSome || e.isAppOf ``Except.ok).isSome do
        return (value, ← refl, #[])
      let original ← expand base body
      let old := do return (value, ← refl, ← remaining original)
      let rules ← (← Rules.get).withSizes hs
      unless loops do
        let some c ← tryProof? (rewrite { rules, lastHeartbeat, loops } (← zetaReduce body)) | return ← old
        if c.value.sizeWithoutSharing ≥ body.sizeWithoutSharing then return ← old
        return (← mkLambdaFVars args c.value, ← mkLambdaFVars (args ++ hs) c.proof, ← remaining original)
      let (body, matrixProof, known) ← matrixChecks original hs
      let some c ← tryProof? (rewrite { rules, lastHeartbeat, known } body) | return ← old
      let c := { c with proof := ← mkEqTrans matrixProof c.proof }
      let paths ← remaining c.value
      let c ← if let some (result, h) ← dropExcept? c.value then
          pure { value := result, proof := ← mkEqTrans c.proof h : Change }
        else pure c
      if c.value == original then return ← old
      let new ← mkLambdaFVars args (← nameHelpers base c.value)
      let proof ← mkLambdaFVars (args ++ hs) c.proof
      return (new, proof, paths)

end J2L.Import.Safe
