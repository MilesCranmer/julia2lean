import Julia2Lean.Import.Call
import Julia2Lean.Import.Readable
import Lean.Elab.PreDefinition.Main
import Lean.Elab.Tactic

/-!
# Views: Lean values for Julia values

A view of a Julia type is a Lean inductive type `T` and a predicate `At : Heap → Val → T → Prop`,
which says that a Julia value, with the objects on the heap that it refers to, stands for a
value of `T`. The Julia value can be a reference to a mutable object, an immutable struct or `nothing`.
`julia_view At` registers it, after proving what the importer needs to know:

* `At.mono`: more objects on the heap do not matter;
* `At.object`, if every value is a mutable object of the same Julia type: there is such an object.

For methods that change the value in place, it also defines `At.Owns heap v t s`: `v` stands for `t`,
its objects are at the addresses `s`, and no two parts of it are the same object.
-/

namespace J2L

/-- A registered view. -/
structure View where
  /-- The Lean type. -/
  type : Lean.Name
  /-- The predicate. -/
  at_ : Lean.Name
  /-- Is every value an object of one Julia type? Then there is a theorem `At.object`. -/
  isObject : Bool := false
  deriving Inhabited, BEq

def View.object (v : View) : Lean.Name := v.at_ ++ `object
def View.mono (v : View) : Lean.Name := v.at_ ++ `mono
/-- `at_ heap v t`, where `s` lists the addresses of all its objects, each once. -/
def View.owns (v : View) : Lean.Name := v.at_ ++ `Owns
/-- `Owns` says more than the predicate. -/
def View.forget (v : View) : Lean.Name := v.at_ ++ `Owns ++ `forget
/-- `Owns` depends only on the objects at `s`. -/
def View.frame (v : View) : Lean.Name := v.at_ ++ `Owns ++ `frame
/-- `match t with ...`, as a function of `t` and of one function per constructor. -/
def View.cases (v : View) : Lean.Name := v.at_ ++ `cases

/-- The facts shared by the short view names, specialized to one translated world. -/
structure View.Layout (T : Type) where
  world : World
  predicate : Heap → Val → T → Prop
  heapSize : T → Nat
  mono : ∀ h h', Heap.Extends h h' → ∀ v t, predicate h v t → predicate h' v t
  exists_tidy : ∀ t, ∃ h v, predicate h v t ∧ Heap.Tidy world h ∧ Array.size h = heapSize t

open Lean in
initialize juliaViews : SimplePersistentEnvExtension View (NameMap View) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.type x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.type x }

namespace Import

open Lean Meta Elab

def viewOf? (type : Expr) : MetaM (Option View) := do
  let .const n _ := type.getAppFn | return none
  return (juliaViews.getState (← getEnv)).find? n

/-- An object known to be on the heap: `proof : heap[addr]? = some obj`. -/
structure Read where
  heap : Expr
  addr : Expr
  obj : Expr
  proof : Expr

/-- `proof : view.at_ heap val tree`. -/
structure Viewed where
  heap : Expr
  val : Expr
  tree : Expr
  proof : Expr
  view : View
  /-- The addresses `s` of its objects, and a proof of `view.owns heap val tree s`. -/
  own : Option (Expr × Expr) := none
  deriving Inhabited

/-- What a predicate says, taken apart. -/
structure Found where
  reads : Array Read := #[]
  views : Array Viewed := #[]
  /-- Proofs of equations between values. -/
  values : Array Expr := #[]
  /-- Proofs of anything else it says. -/
  others : Array Expr := #[]

def heapTy : Expr := mkConst ``Heap
def valTy : Expr := mkConst ``Val
def objectTy : Expr := mkConst ``HeapObject

/-- `heap[addr]?` -/
def readE (heap addr : Expr) : MetaM Expr := mkAppM ``GetElem?.getElem? #[heap, addr]
def isRead (heap addr obj : Expr) : MetaM Expr := do mkEq (← readE heap addr) (← mkAppM ``Option.some #[obj])

/-- Take `proof : prop` apart, and prove `goal` from the parts with `k`. Variables that
`prop` says exist are unknown in `k`, and `goal` is read after `k` has run. -/
partial def takeApart {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n]
    (views : List View) (prop proof : Expr) (goal : n Expr) (found : Found) (k : Found → n Expr) : n Expr := do
  if let some v := views.find? fun v => prop.isAppOfArity v.at_ 3 then
    let args := prop.getAppArgs
    unless ← isCtor args[2]! do
      return ← k { found with views := found.views.push { heap := args[0]!, val := args[1]!, tree := args[2]!, proof, view := v } }
  if let some v := views.find? fun v => prop.isAppOfArity v.owns 4 then
    let args := prop.getAppArgs
    unless ← isCtor args[2]! do
      let forget := mkAppN (mkConst v.forget) (args.push proof)
      let own := some (args[3]!, proof)
      return ← k { found with views := found.views.push { heap := args[0]!, val := args[1]!, tree := args[2]!, proof := forget, view := v, own } }
  let p ← (whnf prop : MetaM Expr)
  match p.getAppFnArgs with
  | (``Exists, #[α, body]) =>
    let name := match body with | .lam n .. => n | _ => `x
    withLocalDeclD name α fun x => withLocalDeclD `h (body.beta #[x]) fun h => do
      let r ← takeApart views (body.beta #[x]) h goal found k
      let r ← (mkLambdaFVars #[x, h] r : MetaM Expr)
      return mkAppN (mkConst ``Exists.elim [← (getLevel α : MetaM Level)]) #[α, body, ← goal, proof, r]
  | (``And, #[a, b]) =>
    takeApart views a (mkApp3 (mkConst ``And.left) a b proof) goal found fun found =>
      takeApart views b (mkApp3 (mkConst ``And.right) a b proof) goal found k
  | (``Eq, #[α, lhs, rhs]) =>
    if α.isConstOf ``Val then return ← k { found with values := found.values.push (mkApp2 (mkConst ``id [0]) p proof) }
    match lhs.getAppFnArgs, rhs.getAppFnArgs with
    | (``GetElem?.getElem?, #[_, _, _, _, _, heap, addr]), (``Option.some, #[_, obj]) =>
      k { found with reads := found.reads.push { heap, addr, obj, proof } }
    | _, _ => k { found with others := found.others.push proof }
  | (``True, _) => k found
  | _ => k { found with others := found.others.push proof }
where
  isCtor (e : Expr) : MetaM Bool := return (← isCtorApp? (← whnf e)).isSome

/-- Match a pattern with holes `Expr.mvar` against `e`. Payloads in `e` may still be bits:
a hole for a number takes the number they stand for. -/
partial def fit (pattern e : Expr) : MetaM Bool := do
  let pattern ← instantiateMVars pattern
  if !pattern.hasExprMVar then
    if pattern == e then return true
    return (Kernel.isDefEq (← getEnv) (← getLCtx) pattern e) matches .ok true
  if pattern.isMVar then return ← isDefEq pattern e
  -- `Int64.toBitVec ?x` and `if ?b = true then 1#8 else 0#8`
  match pattern.getAppFnArgs with
  | (f, #[x]) =>
    if let some p := prims.find? fun p => f == p.type ++ `toBitVec then
      if x.isMVar then
        let (y, _) ← liftInt p [] e
        return ← isDefEq x y
  | (``ite, #[_, q, _, _, _]) =>
    if let (``Eq, #[.const ``Bool _, x, _]) := q.getAppFnArgs then
      if x.isMVar then
        let (y, _) ← liftBool [] e
        return ← isDefEq x y
  | _ => pure ()
  let args := pattern.getAppArgs
  let args' := e.getAppArgs
  if pattern.getAppFn == e.getAppFn && args.size == args'.size then
    for a in args, b in args' do
      unless ← fit a b do return false
    return true
  isDefEq pattern e

/-- Prove `prop`, which may have holes, from what is known; this fills the holes. `normal type e`
is a normal form of `e`. -/
partial def assemble (views : List View) (known : Found) (normal : Expr → Expr → MetaM Expr) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if let some v := views.find? fun v => prop.isAppOfArity v.at_ 3 then
    let #[_, val, tree] := prop.getAppArgs | return none
    for k in known.views do
      if k.view == v && (← same k.val val) then
        if ← isDefEq tree k.tree then return some k.proof
    if tree.isMVar then
      -- A value that no view covers yet: try every constructor.
      let .const T us := (← whnf (← inferType tree)).getAppFn | return none
      let .inductInfo info ← getConstInfo T | return none
      for c in info.ctors do
        let state ← saveState
        let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst c us))
        let candidate := mkAppN (mkConst c us) xs
        if let some h ← assemble views known normal (mkApp prop.appFn! candidate) then
          if ← isDefEq tree (← instantiateMVars candidate) then return some h
        state.restore
      return none
  if let some v := views.find? fun v => prop.isAppOfArity v.owns 4 then
    let #[_, val, tree, s] := prop.getAppArgs | return none
    for k in known.views do
      if let some (s', h) := k.own then
        if k.view == v && (← same k.val val) then
          if (← isDefEq tree k.tree) && (← isDefEq s s') then return some h
    if tree.isMVar then
      let .const T us := (← whnf (← inferType tree)).getAppFn | return none
      let .inductInfo info ← getConstInfo T | return none
      for c in info.ctors do
        let state ← saveState
        let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst c us))
        let candidate := mkAppN (mkConst c us) xs
        if let some h ← assemble views known normal (mkAppN prop.getAppFn (prop.getAppArgs.set! 2 candidate)) then
          if ← isDefEq tree (← instantiateMVars candidate) then return some h
        state.restore
      return none
  let p ← whnf prop
  match p.getAppFnArgs with
  | (``Exists, #[α, body]) =>
    let x ← mkFreshExprMVar α
    let some h ← assemble views known normal (body.beta #[x]) | return none
    return some (mkApp4 (mkConst ``Exists.intro [← getLevel α]) α body (← instantiateMVars x) h)
  | (``And, #[a, b]) =>
    let some ha ← assemble views known normal a | return none
    let some hb ← assemble views known normal b | return none
    return some (mkApp4 (mkConst ``And.intro) (← instantiateMVars a) (← instantiateMVars b) ha hb)
  | (``Eq, #[α, lhs, rhs]) =>
    if α.isConstOf ``Val then
      for h in known.values do
        if ← isDefEq (← inferType h) p then return some h
      unless ← fit (← normal α rhs) lhs do return none
      return some (mkApp2 (mkConst ``id [0]) (← instantiateMVars p) (← mkEqRefl lhs))
    -- A float field supplies the constructor argument through `read64 bits = x`
    -- (or `read32`), independently of which NaN encoding was stored.
    if rhs.isMVar && !lhs.hasExprMVar && (← isDefEq rhs lhs) then return some (← mkEqRefl lhs)
    match lhs.getAppFnArgs, rhs.getAppFnArgs with
    | (``GetElem?.getElem?, #[_, _, _, _, _, _, addr]), (``Option.some, #[_, obj]) =>
      for r in known.reads do
        if ← same r.addr addr then
          unless ← fit (← normal objectTy obj) r.obj do return none
          return some r.proof
      return none
    | _, _ => decided p
  | (``True, _) => return some (mkConst ``True.intro)
  | _ => decided p
where
  same (a b : Expr) : MetaM Bool := do
    let b ← instantiateMVars b
    if b.hasExprMVar then return false
    return a == b || (Kernel.isDefEq (← getEnv) (← getLCtx) a b) matches .ok true
  decided (p : Expr) : MetaM (Option Expr) := do
    let p ← instantiateMVars p
    if p.hasExprMVar then return none
    for h in known.others do
      if ← isDefEq (← inferType h) p then return some h
    try some <$> mkDecideProof p catch _ => return none

/-! ## Which addresses belong to which object -/

/-- Prove `goal`, about lists of addresses, from `facts`. -/
def setFact? (facts : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let facts ← facts.filterMapM fun h => do
    let p ← instantiateMVars (← inferType h)
    return if p.isAppOf ``List.Nodup || p.isAppOfArity ``Eq 3 && p.getAppArgs[0]!.isAppOf ``List then some (h, p) else none
  -- A closed statement, so that nothing else in the context gets in the way.
  let claim ← facts.foldrM (init := goal) fun (_, p) q => mkArrow p q
  let xs := (collectFVars {} claim).fvarIds.map mkFVar
  let closed ← mkForallFVars xs claim
  try
    let g ← mkFreshExprSyntheticOpaqueMVar closed
    let (left, _) ← Lean.Elab.runTactic g.mvarId! (← `(tactic| grind))
    unless left.isEmpty do return none
    return some (mkAppN (← instantiateMVars g) (xs ++ facts.map (·.1)))
  catch _ => return none

def setFact (facts : Array Expr) (goal : Expr) : MetaM Expr := do
  let some h ← setFact? facts goal | throwError "cannot prove{indentExpr goal}"
  return h

/-! ## Registering a view -/

/-- Closed data in normal form. -/
def closedNf (e : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType e)
  (((nf ty e).run' none).run { world := mkConst ``World, base := .anonymous, globals := 0, maxSteps := 0, unknownParts := true }).run' {}

/-- `h ⊑ h'` -/
def extendsE (h h' : Expr) : Expr := mkApp2 (mkConst ``Heap.Extends) h h'

/-- Prove `At.mono`, and `At.object` if it holds. Returns whether it does. -/
def proveView (v : View) : MetaM Bool := do
  let T := mkConst v.type
  let .inductInfo info ← getConstInfo v.type | throwError "`{v.type}` is not an inductive type"
  let at_ (heap a t : Expr) := mkApp3 (mkConst v.at_) heap a t
  let addThm (name : Name) (type value : Expr) : MetaM Unit := do
    addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })
  -- One proof per constructor `c xs`, by `k`.
  let cases (k : Expr → Array Expr → MetaM Expr) : MetaM (Array Expr) :=
    info.ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (mkConst c)) fun xs _ => do mkLambdaFVars xs (← k (mkAppN (mkConst c) xs) xs)
  -- `At.mono`, by induction.
  withLocalDeclD `heap heapTy fun heap => withLocalDeclD `heap' heapTy fun heap' =>
    withLocalDeclD `e (extendsE heap heap') fun e => do
      let goalAt (t : Expr) : MetaM Expr := withLocalDeclD `v valTy fun a => do
        mkForallFVars #[a] (← mkArrow (at_ heap a t) (at_ heap' a t))
      let motive ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← goalAt t)
      let minor ← cases fun c xs => do
        let subtrees ← xs.filterM fun x => return (← inferType x).isConstOf v.type
        let decls ← subtrees.mapM fun x => return (`ih, ← goalAt x)
        withLocalDeclsDND decls fun ihs => withLocalDeclD `v valTy fun a => withLocalDeclD `h (at_ heap a c) fun h => do
          let r ← takeApart [v] (at_ heap a c) h (pure (at_ heap' a c)) {} fun f => do
            let known : Found := { f with
              reads := f.reads.map fun r => { r with heap := heap', proof := mkApp3 e r.addr r.obj r.proof }
              views := f.views.filterMap fun s => do
                let i ← subtrees.findIdx? (· == s.tree)
                return { s with heap := heap', proof := mkApp2 ihs[i]! s.val s.proof } }
            let some p ← assemble [v] known (fun _ => pure) (at_ heap' a c) | throwError "cannot prove `{v.mono}` for{indentExpr c}"
            return p
          mkLambdaFVars (ihs ++ #[a, h]) r
      withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `h (at_ heap a t) fun h => do
        let rec_ := mkAppN (mkConst (v.type ++ `rec) [0]) (#[motive] ++ minor ++ #[t, a, h])
        addThm v.mono (← mkForallFVars #[heap, heap', e, a, t, h] (at_ heap' a t)) (← mkLambdaFVars #[heap, heap', e, a, t, h] rec_)
  withLocalDeclD `heap heapTy fun heap => withLocalDeclD `v valTy fun val => do
    -- The object that `val` refers to, if it is one: its address, type and fields, and proofs.
    let object? (f : Found) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
      for h in f.values do
        let some (_, lhs, rhs) := (← inferType h).eq? | continue
        let (``Val.obj, #[a]) := (← whnfR rhs).getAppFnArgs | continue
        unless lhs == val do continue
        for r in f.reads do
          if r.addr == a then
            let (``HeapObject.mk, #[ty, fields, _, _]) := (← whnf r.obj).getAppFnArgs | return none
            return some (a, ← closedNf ty, fields, h, r.proof)
      return none
    let types ← IO.mkRef (#[] : Array (Option Expr))
    discard <| cases fun c _ => withLocalDeclD `h (at_ heap val c) fun h =>
      takeApart [v] (at_ heap val c) h (pure (mkConst ``True)) {} fun f => do
        let o ← object? f
        types.modify (·.push (o.map (·.2.1)))
        return mkConst ``True.intro
    let some (some ty) := (← types.get)[0]? | return false
    unless (← types.get).all (· == some ty) do return false
    let fieldsTy := mkApp (mkConst ``Array [0]) (mkApp (mkConst ``Option [0]) valTy)
    let goal ← withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `fields fieldsTy fun fields => do
      let object := mkApp4 (mkConst ``HeapObject.mk) ty fields
        (mkApp (mkConst ``Option.none [0]) (mkConst ``MemoryData))
        (mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``String)))
      let body := mkAnd (← mkEq val (mkApp (mkConst ``Val.obj) a)) (← isRead heap a object)
      mkAppM ``Exists #[← mkLambdaFVars #[a] (← mkAppM ``Exists #[← mkLambdaFVars #[fields] body])]
    let motive ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← mkArrow (at_ heap val t) goal)
    let minor ← cases fun c _ => withLocalDeclD `h (at_ heap val c) fun h => do
      mkLambdaFVars #[h] <| ← takeApart [v] (at_ heap val c) h (pure goal) {} fun f => do
        let some (a, _, fields, isObj, read) ← object? f | throwError "no object"
        let inner := (goal.appArg!.beta #[a]).appArg!
        let both := inner.beta #[fields]
        let (``And, #[p, q]) := both.getAppFnArgs | throwError "no object"
        let h := mkApp4 (mkConst ``And.intro) p q (mkApp2 (mkConst ``id [0]) p isObj) (mkApp2 (mkConst ``id [0]) q read)
        mkAppOptM ``Exists.intro #[none, goal.appArg!, a, ← mkAppOptM ``Exists.intro #[none, inner, fields, h]]
    withLocalDeclD `t T fun t => withLocalDeclD `h (at_ heap val t) fun h => do
      let casesOn := mkAppN (mkConst (v.type ++ `casesOn) [0]) (#[motive, t] ++ minor)
      addThm v.object (← mkForallFVars #[heap, val, t, h] goal) (← mkLambdaFVars #[heap, val, t, h] (mkApp casesOn h))
    return true

/-- Define `At.Owns`, and prove `At.Owns.forget` and `At.Owns.frame`. -/
partial def defineOwns (v : View) : TermElabM Unit := do
  let T := mkConst v.type
  let .inductInfo info ← getConstInfo v.type | throwError "`{v.type}` is not an inductive type"
  let nat := mkConst ``Nat
  let addrs := mkApp (mkConst ``List [0]) nat
  let nil := mkApp (mkConst ``List.nil [0]) nat
  let ownsTy ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t =>
    withLocalDeclD `s addrs fun s => mkForallFVars #[heap, a, t, s] (mkSort 0)
  let owns := mkConst v.owns
  let value ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `s addrs fun s => do
    let alternatives ← info.ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (mkConst c)) fun xs _ => do
        -- All variables first, then what they satisfy.
        let rec go (todo : List Expr) (vars claims own sets : Array Expr) : TermElabM Expr := do
          match todo with
          | [] =>
            let all ← if sets.isEmpty then pure nil else sets.pop.foldrM (init := sets.back!) fun x acc => mkAppM ``HAppend.hAppend #[x, acc]
            let all := own.foldr (init := all) fun x acc => mkApp3 (mkConst ``List.cons [0]) nat x acc
            let claims := claims ++ #[← mkEq s all, ← mkAppM ``List.Nodup #[s]]
            let body := claims.pop.foldr mkAnd claims.back!
            vars.foldrM (init := body) fun x body => do mkAppM ``Exists #[← mkLambdaFVars #[x] body]
          | p :: todo => do
            if p.isAppOfArity v.at_ 3 then
              return ← withLocalDeclD `s addrs fun s' =>
                go todo (vars.push s') (claims.push (mkAppN owns (p.getAppArgs.push s'))) own (sets.push s')
            let p ← if p.isAppOf ``Exists || p.isAppOf ``And || p.isAppOf ``Eq then pure p else whnf p
            match p.getAppFnArgs with
            | (``Exists, #[α, .lam n _ body _]) => withLocalDeclD n α fun x => go (body.instantiate1 x :: todo) (vars.push x) claims own sets
            | (``And, #[p, q]) => go (p :: q :: todo) vars claims own sets
            | (``Eq, #[_, lhs, _]) =>
              let own := if lhs.isAppOfArity ``GetElem?.getElem? 7 then own.push lhs.appArg! else own
              go todo vars (claims.push p) own sets
            | _ => go todo vars (claims.push p) own sets
        let body ← go [← whnf (mkApp3 (mkConst v.at_) heap a (mkAppN (mkConst c) xs))] #[] #[] #[] #[]
        mkLambdaFVars xs body
    let casesOn := mkAppN (mkConst (v.type ++ `casesOn) [1]) (#[← mkLambdaFVars #[t] (mkSort 0), t] ++ alternatives)
    mkLambdaFVars #[heap, a, t, s] casesOn
  addPreDefinitions (← getLCtx, ← getLocalInstances) #[
    { ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := v.owns, binders := .missing, type := ownsTy, value, termination := .none }]
  -- Both theorems by induction on the tree, for all addresses.
  let prove (name : Name) (binders : Array Expr) (claim : Expr → Expr → Expr → MetaM Expr)
      (minor : Expr → Expr → Expr → Array Expr → Found → Array Expr → Array Expr → MetaM Expr) (heap : Expr) : MetaM Unit := do
    let goalAt (t : Expr) : MetaM Expr := withLocalDeclD `v valTy fun a => withLocalDeclD `s addrs fun s => do
      mkForallFVars #[a, s] (← claim a t s)
    let motive ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← goalAt t)
    let minors ← info.ctors.toArray.mapM fun c => do forallTelescope (← inferType (mkConst c)) fun xs _ => do
      let subtrees ← xs.filterM fun x => return (← inferType x).isConstOf v.type
      let decls ← subtrees.mapM fun x => return (`ih, ← goalAt x)
      withLocalDeclsDND decls fun ihs => withLocalDeclD `v valTy fun a => withLocalDeclD `s addrs fun s => do
        let t := mkAppN (mkConst c) xs
        forallTelescope (← claim a t s) fun hs goal => do
          let h := hs.back!
          let r ← takeApart [v] (mkAppN owns #[heap, a, t, s]) h (pure goal) {} fun f => minor a t s hs f subtrees ihs
          mkLambdaFVars (xs ++ ihs ++ #[a, s] ++ hs) r
    withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `s addrs fun s => do
      let rec_ := mkAppN (mkConst (v.type ++ `rec) [0]) (#[motive] ++ minors ++ #[t, a, s])
      let type ← mkForallFVars (binders ++ #[a, t, s]) (← claim a t s)
      let value ← mkLambdaFVars (binders ++ #[a, t, s]) rec_
      addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })
  withLocalDeclD `heap heapTy fun heap => do
    prove v.forget #[heap] (fun a t s => mkArrow (mkAppN owns #[heap, a, t, s]) (mkApp3 (mkConst v.at_) heap a t))
      (fun a t _ _ f subtrees ihs => do
        let views := f.views.filterMap fun w => do
          let i ← subtrees.findIdx? (· == w.tree)
          let (s', h) ← w.own
          return { w with proof := mkApp3 ihs[i]! w.val s' h, own := none }
        let some p ← assemble [v] { f with views } (fun _ => pure) (mkApp3 (mkConst v.at_) heap a t) | throwError "cannot prove `{v.forget}`"
        return p) heap
    withLocalDeclD `heap' heapTy fun heap' => do
      let agree (s : Expr) : MetaM Expr := withLocalDeclD `x nat fun x => do
        mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x]) (← mkEq (← readE heap' x) (← readE heap x)))
      prove v.frame #[heap, heap'] (fun a t s => do mkArrow (← agree s) (← mkArrow (mkAppN owns #[heap, a, t, s]) (mkAppN owns #[heap', a, t, s])))
        (fun a t s hs f subtrees ihs => do
          let agrees := hs[0]!
          let member (goal : Expr) : MetaM Expr := setFact f.others goal
          let reads ← f.reads.mapM fun r => do
            let h := mkApp2 agrees r.addr (← member (← mkAppM ``Membership.mem #[s, r.addr]))
            return { r with heap := heap', proof := ← mkEqTrans h r.proof }
          let views ← f.views.mapM fun w => do
            let some i := subtrees.findIdx? (· == w.tree) | throwError "not a part of the tree"
            let some (s', h) := w.own | throwError "not owned"
            let sub ← withLocalDeclD `x nat fun x => do
              mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s', x]) (← mkAppM ``Membership.mem #[s, x]))
            let sub ← member sub
            let part ← withLocalDeclD `x nat fun x => do
              withLocalDeclD `hx (← mkAppM ``Membership.mem #[s', x]) fun hx => mkLambdaFVars #[x, hx] (mkApp2 agrees x (mkApp2 sub x hx))
            return { w with heap := heap', own := some (s', mkAppN ihs[i]! #[w.val, s', part, h]) }
          let some p ← assemble [v] { f with reads, views } (fun _ => pure) (mkAppN owns #[heap', a, t, s]) | throwError "cannot prove `{v.frame}`"
          return p) heap

/-- Define `At.cases`. -/
def defineCases (v : View) : TermElabM Unit := Term.withDeclName v.cases do
  let .inductInfo info ← getConstInfo v.type | throwError "`{v.type}` is not an inductive type"
  withLocalDecl `R .implicit (mkSort 1) fun R => withLocalDeclD `t (mkConst v.type) fun t => do
    let decls ← info.ctors.toArray.mapIdxM fun i c => do
      return (Name.mkSimple s!"case{i+1}", ← forallTelescope (← inferType (mkConst c)) fun xs _ => mkForallFVars xs R)
    withLocalDeclsDND decls fun fs => do
      let alternatives ← (info.ctors.toArray.zip decls).mapM fun (c, f, type) => do
        let xs ← forallTelescope type fun xs _ => xs.mapM fun x => return mkIdent (← x.fvarId!.getUserName)
        `(Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident $xs* => $(mkIdent f):ident $xs*)
      let value ← Term.elabTermEnsuringType (← `(match $(mkIdent `t):ident with $alternatives:matchAlt*)) R
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← mkLambdaFVars (#[R, t] ++ fs) (← instantiateMVars value)
      addDecl (.defnDecl { name := v.cases, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe })

/-- Prove what the importer needs to know about `v`, and add it. -/
def registerView (v : View) : TermElabM Unit := do
  let isObject ← proveView v
  defineCases v
  modifyEnv (juliaViews.addEntry · { v with isObject })

syntax (name := juliaView) "julia_view " ident : command

@[command_elab juliaView] def elabJuliaView : Command.CommandElab := fun stx => do
  let `(julia_view $name) := stx | throwUnsupportedSyntax
  let v ← Command.liftTermElabM do
    let at_ ← realizeGlobalConstNoOverload name
    let type ← inferType (mkConst at_)
    forallTelescope type fun xs p => do
      unless p.isProp && xs.size == 3 do throwError "expected a predicate `Heap → Val → T → Prop`"
      let .const T [] ← whnfR (← inferType xs[2]!) | throwError "the view's type must be an inductive type without parameters"
      return { type := T, at_ : View }
  Command.liftTermElabM (registerView v)
  Command.liftTermElabM (defineOwns v)

end Import
end J2L
