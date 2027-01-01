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
  /-- The Lean type, such as `Tree` or `Maybe Int64`. -/
  type : Lean.Expr
  /-- The predicate. -/
  at_ : Lean.Name
  /-- Is every value an object of one Julia type? Then there is a theorem `At.object`. -/
  isObject : Bool := false
  /-- What the translator calls the view. -/
  key : String := ""
  /-- Does a value have mutable objects, as far as the view says? -/
  hasObjects : Bool := false
  deriving Inhabited, BEq

def View.object (v : View) : Lean.Name := v.at_ ++ `object
def View.mono (v : View) : Lean.Name := v.at_ ++ `mono
/-- `at_ heap v t`, where `s` lists the addresses of all its objects, each once. -/
def View.owns (v : View) : Lean.Name := v.at_ ++ `Owns
/-- `Owns` says more than the predicate. -/
def View.forget (v : View) : Lean.Name := v.at_ ++ `Owns ++ `forget
/-- `Owns` depends only on the objects at `s`. -/
def View.frame (v : View) : Lean.Name := v.at_ ++ `Owns ++ `frame
/-- The addresses of the parts are on the heap. -/
def View.bound (v : View) : Lean.Name := v.owns ++ `bound
/-- No two parts are the same object. -/
def View.nodup (v : View) : Lean.Name := v.owns ++ `nodup
/-- `match t with ...`, as a function of `t` and of one function per constructor. -/
def View.cases (v : View) : Lean.Name := v.at_ ++ `cases

/-- The inductive type that `type` is, without its parameters. -/
def View.typeName (v : View) : Lean.Name := v.type.getAppFn.constName!
/-- The constructor `c` of the type, with its parameters. -/
def View.ctor (v : View) (c : Lean.Name) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst c v.type.getAppFn.constLevels!) v.type.getAppArgs
/-- `casesOn` or `rec` of the type, with its parameters, for a motive in `Sort u`. -/
def View.eliminator (v : View) (name : Lean.Name) (u : Lean.Level) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst (v.typeName ++ name) (u :: v.type.getAppFn.constLevels!)) v.type.getAppArgs
def View.ctors (v : View) : Lean.CoreM (List Lean.Name) := return (← Lean.getConstInfoInduct v.typeName).ctors

/-- Every value of the view `source` is also one of `target`: `function : source.type → target.type`, and
`theorem_ : ∀ heap v x, source.at_ heap v x → target.at_ heap v (function x)`. -/
structure Embedding where
  source : Lean.Name
  target : Lean.Name
  function : Lean.Name
  theorem_ : Lean.Name
  deriving Inhabited, BEq

/-- The Julia type of a value that is not a reference or a string. -/
def Val.tag : Val → JType
  | .bits t _ _ | .struct_ t _ => t
  | _ => .bottom

/-- The facts shared by the short view names, specialized to one translated world. -/
structure View.Layout (T : Type) where
  world : World
  predicate : Heap → Val → T → Prop
  heapSize : T → Nat
  mono : ∀ h h', Heap.Extends h h' → ∀ v t, predicate h v t → predicate h' v t
  exists_tidy : ∀ t, ∃ h v, predicate h v t ∧ Heap.Tidy world h ∧ Array.size h = heapSize t

open Lean in
initialize juliaViews : SimplePersistentEnvExtension View (Std.HashMap Expr View) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.type x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.type x }

open Lean in
initialize juliaEmbeddings : SimplePersistentEnvExtension Embedding (Array Embedding) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·) }

namespace Import

open Lean Meta Elab

def viewOf? (type : Expr) : MetaM (Option View) := do
  let views := juliaViews.getState (← getEnv)
  if views.isEmpty then return none
  return views[(← instantiateMVars type).consumeMData]?

/-- All views. One whose values also belong to another view, such as that of a struct in a union, comes before it. -/
def allViews : CoreM (List View) := do
  let env ← getEnv
  let embeddings := juliaEmbeddings.getState env
  let (narrow, wide) := ((juliaViews.getState env).toList.map (·.2)).partition fun v => embeddings.any (·.source == v.at_)
  return narrow ++ wide

/-- How a value of the view `source` is one of `target`, if there is a way. -/
def embedding? (source target : View) : CoreM (Option Embedding) :=
  return (juliaEmbeddings.getState (← getEnv)).find? fun e => e.source == source.at_ && e.target == target.at_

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

/-- `v` as a value of the view `narrow` of a struct, if its constructor is the one for that struct. Both predicates then
say the same. Only for a struct with several parts of the type of `v`: recursion along a single part is simpler with that
part as an argument of its own. -/
def Viewed.narrowed? (v : Viewed) (narrow : View) : MetaM (Option Viewed) := do
  let some e ← embedding? narrow v.view | return none
  let [c] ← narrow.ctors | return none
  let (xs, _, _) ← forallMetaTelescope (← inferType (narrow.ctor c))
  unless (← xs.filterM fun x => return (← inferType x) == v.view.type).size > 1 do return none
  let tree := mkAppN (narrow.ctor c) xs
  let some whole ← delta? (mkApp (mkConst e.function) tree) | return none
  unless ← isDefEq (← whnfR whole.headBeta) (← whnf v.tree) do return none
  let tree ← instantiateMVars tree
  if tree.hasExprMVar then return none
  let as (relation : Lean.Name) (args : Array Expr) (h : Expr) := mkApp2 (mkConst ``id [0]) (mkAppN (mkConst relation) args) h
  return some { v with view := narrow, tree, proof := as narrow.at_ #[v.heap, v.val, tree] v.proof
                       own := v.own.map fun (s, h) => (s, as narrow.owns #[v.heap, v.val, tree, s] h) }

/-- What a predicate says, taken apart. -/
structure Found where
  reads : Array Read := #[]
  views : Array Viewed := #[]
  /-- Proofs of equations between values. -/
  values : Array Expr := #[]
  /-- Proofs of anything else it says. -/
  others : Array Expr := #[]
  /-- Prove what does not follow from one of these alone. -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  /-- The values that are being taken apart, each as its predicate without the tree. -/
  around : Array Expr := #[]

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
a hole for a number takes the number they stand for. The Julia type of a value for a hole is
compared when the hole is filled (`assemble`). -/
partial def fit (pattern e : Expr) : MetaM Bool := do
  let pattern ← instantiateMVars pattern
  if !pattern.hasExprMVar then
    if pattern == e then return true
    return (Kernel.isDefEq (← getEnv) (← getLCtx) pattern e) matches .ok true
  if pattern.isMVar then return ← isDefEq pattern e
  -- Evaluation stops where the type of a tuple waits for a hole, and leaves this behind it.
  let pattern ← if pattern.isAppOf ``JuliaPrim.val then whnf pattern else pure pattern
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
  if (← whnfR (← inferType pattern)).isConstOf ``JType && (← isCtorApp? pattern).isNone then return true
  isDefEq pattern e

/-- What is known while a value is taken apart: `whole` is its predicate without the tree. Not if the value is inside
itself, since no tree stands for a cycle. -/
def Found.inside? (known : Found) (whole : Expr) : Option Found :=
  if whole.hasExprMVar then some known else if known.around.contains whole then none
  else some { known with around := known.around.push whole }

/-- Prove `prop`, which may have holes, from what is known; this fills the holes. `normal type e`
is a normal form of `e`. -/
partial def assemble (views : List View) (known : Found) (normal : Expr → Expr → MetaM Expr) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if let some v := views.find? fun v => prop.isAppOfArity v.at_ 3 then
    let #[_, val, tree] := prop.getAppArgs | return none
    for k in known.views do
      if k.view == v && (← same k.val val) then
        if ← isDefEq tree k.tree then return some k.proof
    for k in known.views do
      if let some e ← embedding? k.view v then
        if ← same k.val val then
          if ← isDefEq tree (mkApp (mkConst e.function) k.tree) then
            return some (mkAppN (mkConst e.theorem_) #[k.heap, k.val, k.tree, k.proof])
    if tree.isMVar then
      -- A value that no view covers yet: try every constructor.
      let some known := known.inside? prop.appFn! | return none
      for c in ← v.ctors do
        let state ← saveState
        let (xs, _, _) ← forallMetaTelescope (← inferType (v.ctor c))
        let candidate := mkAppN (v.ctor c) xs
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
    for k in known.views do
      let some (s', h) := k.own | continue
      let some e ← embedding? k.view v | continue
      unless ← same k.val val do continue
      let wide := mkApp (mkConst e.function) k.tree
      -- Both predicates say the same about a struct.
      if (← isDefEq tree wide) && (← isDefEq s s') then
        return some (mkApp2 (mkConst ``id [0]) (mkAppN (mkConst v.owns) #[k.heap, k.val, wide, s']) h)
    if tree.isMVar then
      let some known := known.inside? (mkApp2 prop.getAppFn prop.getAppArgs[0]! val) | return none
      for c in ← v.ctors do
        let state ← saveState
        let (xs, _, _) ← forallMetaTelescope (← inferType (v.ctor c))
        let candidate := mkAppN (v.ctor c) xs
        if let some h ← assemble views known normal (mkAppN prop.getAppFn (prop.getAppArgs.set! 2 candidate)) then
          if ← isDefEq tree (← instantiateMVars candidate) then return some h
        state.restore
      return none
  let p ← if prop.isAppOf ``List.Nodup then pure prop else whnf prop
  match p.getAppFnArgs with
  | (``Exists, #[α, body]) =>
    let x ← mkFreshExprMVar α
    let some h ← assemble views known normal (body.beta #[x]) | return none
    return some (mkApp4 (mkConst ``Exists.intro [← getLevel α]) α body (← instantiateMVars x) h)
  | (``And, #[a, b]) =>
    let some ha ← assemble views known normal a | return none
    let early := (← instantiateMVars a).hasExprMVar
    let some hb ← assemble views known normal b | return none
    if early then unless ← settled (← instantiateMVars a) (← instantiateMVars ha) do return none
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
    -- The addresses of the parts.
    if lhs.isMVar && !rhs.hasExprMVar && (← isDefEq lhs rhs) then return some (← mkEqRefl rhs)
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
  /-- Does `h` prove `p`, whose holes were filled later? -/
  settled (p h : Expr) : MetaM Bool := do
    let (``Eq, #[α, lhs, rhs]) := p.getAppFnArgs | return true
    if α.isConstOf ``Val then
      return h.isFVar || p.hasExprMVar || (Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs) matches .ok true
    unless lhs.isAppOf ``GetElem?.getElem? do return true
    return p.hasExprMVar || (Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) p) matches .ok true
  same (a b : Expr) : MetaM Bool := do
    let b ← instantiateMVars b
    if b.hasExprMVar then return false
    return a == b || (Kernel.isDefEq (← getEnv) (← getLCtx) a b) matches .ok true
  decided (p : Expr) : MetaM (Option Expr) := do
    let p ← instantiateMVars p
    if p.hasExprMVar then return none
    for h in known.others do
      if ← isDefEq (← inferType h) p then return some h
    -- With a variable in `p`, this need not compute.
    try if (← whnf (← mkDecide p)).isConstOf ``true then return some (← mkDecideProof p) catch _ => pure ()
    known.prove p

/-! ## Which addresses belong to which object -/

/-- What the list of addresses `s` is made of, by the equations in `facts`: addresses and lists that no equation takes apart. -/
partial def pieces (facts : Array Expr) (s : Expr) : Array Expr :=
  match s.getAppFnArgs with
  | (``List.cons, #[_, a, s]) => #[a] ++ pieces facts s
  | (``List.nil, _) => #[]
  | (``HAppend.hAppend, #[_, _, _, _, s, t]) => pieces facts s ++ pieces facts t
  | _ => match facts.find? fun p => p.isAppOfArity ``Eq 3 && p.appFn!.appArg! == s with
    | some p => pieces facts p.appArg!
    | none => #[s]

/-- Does `goal` say that two lists, or an address and a list, have nothing in common, although both contain the same piece?
Then there is no proof, and looking for one would take seconds. -/
def overlaps (facts : Array Expr) (goal : Expr) : Bool :=
  let list? (p : Expr) : Option (Expr × Expr) := match p.getAppFnArgs with
    | (``Membership.mem, #[_, _, _, s, x]) => some (s, x)
    | _ => none
  let common (s t : Array Expr) : Bool := s.any t.contains
  match goal with
  | .forallE _ _ (.forallE _ p q _) _ => match list? p, q.not?.bind list? with
    | some (s, .bvar 0), some (t, .bvar 1) => common (pieces facts s) (pieces facts (t.lowerLooseBVars 1 1))
    | _, _ => false
  | _ => match goal.not?.bind list? with
    | some (s, x) => (pieces facts s).contains x
    | none => false

/-- Prove `goal`, about addresses, lists of them and sizes of heaps, from `facts`. -/
def addressFact? (facts : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let facts ← facts.mapM fun h => return (h, ← instantiateMVars (← inferType h))
  if overlaps (facts.map (·.2)) (← instantiateMVars goal) then return none
  -- The same fact twice makes the search longer.
  let facts := facts.foldl (init := #[]) fun known (h, p) => if known.any (·.2 == p) then known else known.push (h, p)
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

/-- Prove `goal`, about lists of addresses, from those of `facts` that are about lists. -/
def setFact? (facts : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let facts ← facts.filterM fun h => do
    let p ← instantiateMVars (← inferType h)
    return p.isAppOf ``List.Nodup || p.isAppOfArity ``Eq 3 && p.getAppArgs[0]!.isAppOf ``List
  addressFact? facts goal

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

/-- Prove `At.mono`, and `At.object` if it holds. Returns whether it does. A part of the value can have another view. -/
def proveView (v : View) : MetaM Bool := do
  let T := v.type
  let ctors ← v.ctors
  let views := v :: (← allViews)
  let at_ (heap a t : Expr) := mkApp3 (mkConst v.at_) heap a t
  let addThm (name : Name) (type value : Expr) : MetaM Unit := do
    addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })
  -- One proof per constructor `c xs`, by `k`.
  let cases (k : Expr → Array Expr → MetaM Expr) : MetaM (Array Expr) :=
    ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (v.ctor c)) fun xs _ => do mkLambdaFVars xs (← k (mkAppN (v.ctor c) xs) xs)
  -- `At.mono`, by induction.
  withLocalDeclD `heap heapTy fun heap => withLocalDeclD `heap' heapTy fun heap' =>
    withLocalDeclD `e (extendsE heap heap') fun e => do
      let goalAt (t : Expr) : MetaM Expr := withLocalDeclD `v valTy fun a => do
        mkForallFVars #[a] (← mkArrow (at_ heap a t) (at_ heap' a t))
      let motive ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← goalAt t)
      let minor ← cases fun c xs => do
        let subtrees ← xs.filterM fun x => return (← inferType x) == v.type
        let decls ← subtrees.mapM fun x => return (`ih, ← goalAt x)
        withLocalDeclsDND decls fun ihs => withLocalDeclD `v valTy fun a => withLocalDeclD `h (at_ heap a c) fun h => do
          let r ← takeApart views (at_ heap a c) h (pure (at_ heap' a c)) {} fun f => do
            let known : Found := { f with
              reads := f.reads.map fun r => { r with heap := heap', proof := mkApp3 e r.addr r.obj r.proof }
              views := f.views.filterMap fun s => do
                if s.view != v then
                  return { s with heap := heap', proof := mkAppN (mkConst s.view.mono) #[heap, heap', e, s.val, s.tree, s.proof] }
                let i ← subtrees.findIdx? (· == s.tree)
                return { s with heap := heap', proof := mkApp2 ihs[i]! s.val s.proof } }
            let some p ← assemble views known (fun _ => pure) (at_ heap' a c) | throwError "cannot prove `{v.mono}` for{indentExpr c}"
            return p
          mkLambdaFVars (ihs ++ #[a, h]) r
      withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `h (at_ heap a t) fun h => do
        let rec_ := mkAppN (v.eliminator `rec 0) (#[motive] ++ minor ++ #[t, a, h])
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
      takeApart views (at_ heap val c) h (pure (mkConst ``True)) {} fun f => do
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
      mkLambdaFVars #[h] <| ← takeApart views (at_ heap val c) h (pure goal) {} fun f => do
        let some (a, _, fields, isObj, read) ← object? f | throwError "no object"
        let inner := (goal.appArg!.beta #[a]).appArg!
        let both := inner.beta #[fields]
        let (``And, #[p, q]) := both.getAppFnArgs | throwError "no object"
        let h := mkApp4 (mkConst ``And.intro) p q (mkApp2 (mkConst ``id [0]) p isObj) (mkApp2 (mkConst ``id [0]) q read)
        mkAppOptM ``Exists.intro #[none, goal.appArg!, a, ← mkAppOptM ``Exists.intro #[none, inner, fields, h]]
    withLocalDeclD `t T fun t => withLocalDeclD `h (at_ heap val t) fun h => do
      let casesOn := mkAppN (v.eliminator `casesOn 0) (#[motive, t] ++ minor)
      addThm v.object (← mkForallFVars #[heap, val, t, h] goal) (← mkLambdaFVars #[heap, val, t, h] (mkApp casesOn h))
    return true

/-- Define `At.Owns`, and prove `At.Owns.forget`, `At.Owns.frame`, `At.Owns.bound` and `At.Owns.nodup`. -/
partial def defineOwns (v : View) : TermElabM Unit := do
  let T := v.type
  let ctors ← v.ctors
  let views := v :: (← allViews).filter (·.at_ != v.at_)
  let nat := mkConst ``Nat
  let addrs := mkApp (mkConst ``List [0]) nat
  let nil := mkApp (mkConst ``List.nil [0]) nat
  let ownsTy ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t =>
    withLocalDeclD `s addrs fun s => mkForallFVars #[heap, a, t, s] (mkSort 0)
  let owns := mkConst v.owns
  let value ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `s addrs fun s => do
    let alternatives ← ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (v.ctor c)) fun xs _ => do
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
            if let some w := views.find? fun w => p.isAppOfArity w.at_ 3 then
              return ← withLocalDeclD `s addrs fun s' =>
                go todo (vars.push s') (claims.push (mkAppN (mkConst w.owns) (p.getAppArgs.push s'))) own (sets.push s')
            let p ← if p.isAppOf ``Exists || p.isAppOf ``And || p.isAppOf ``Eq then pure p else whnf p
            match p.getAppFnArgs with
            | (``Exists, #[α, .lam n _ body _]) => withLocalDeclD n α fun x => go (body.instantiate1 x :: todo) (vars.push x) claims own sets
            | (``And, #[p, q]) => go (p :: q :: todo) vars claims own sets
            | (``Eq, #[_, lhs, _]) =>
              let own := if lhs.isAppOfArity ``GetElem?.getElem? 7 then own.push lhs.appArg! else own
              go todo vars (claims.push p) own sets
            | _ => go todo vars (claims.push p) own sets
        let body ← go [← whnf (mkApp3 (mkConst v.at_) heap a (mkAppN (v.ctor c) xs))] #[] #[] #[] #[]
        mkLambdaFVars xs body
    let casesOn := mkAppN (v.eliminator `casesOn 1) (#[← mkLambdaFVars #[t] (mkSort 0), t] ++ alternatives)
    mkLambdaFVars #[heap, a, t, s] casesOn
  addPreDefinitions (← getLCtx, ← getLocalInstances) #[
    { ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := v.owns, binders := .missing, type := ownsTy, value, termination := .none }]
  -- Both theorems by induction on the tree, for all addresses.
  let prove (name : Lean.Name) (premises : Nat) (binders : Array Expr) (claim : Expr → Expr → Expr → MetaM Expr)
      (minor : Expr → Expr → Expr → Array Expr → Found → Array Expr → Array Expr → MetaM Expr) (heap : Expr) : MetaM Unit := do
    let goalAt (t : Expr) : MetaM Expr := withLocalDeclD `v valTy fun a => withLocalDeclD `s addrs fun s => do
      mkForallFVars #[a, s] (← claim a t s)
    let motive ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← goalAt t)
    let minors ← ctors.toArray.mapM fun c => do forallTelescope (← inferType (v.ctor c)) fun xs _ => do
      let subtrees ← xs.filterM fun x => return (← inferType x) == v.type
      let decls ← subtrees.mapM fun x => return (`ih, ← goalAt x)
      withLocalDeclsDND decls fun ihs => withLocalDeclD `v valTy fun a => withLocalDeclD `s addrs fun s => do
        let t := mkAppN (v.ctor c) xs
        forallBoundedTelescope (← claim a t s) premises fun hs goal => do
          let h := hs.back!
          let r ← takeApart views (mkAppN owns #[heap, a, t, s]) h (pure goal) {} fun f => minor a t s hs f subtrees ihs
          mkLambdaFVars (xs ++ ihs ++ #[a, s] ++ hs) r
    withLocalDeclD `v valTy fun a => withLocalDeclD `t T fun t => withLocalDeclD `s addrs fun s => do
      let rec_ := mkAppN (v.eliminator `rec 0) (#[motive] ++ minors ++ #[t, a, s])
      let type ← mkForallFVars (binders ++ #[a, t, s]) (← claim a t s)
      let value ← mkLambdaFVars (binders ++ #[a, t, s]) rec_
      addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })
  withLocalDeclD `heap heapTy fun heap => do
    prove v.forget 1 #[heap] (fun a t s => mkArrow (mkAppN owns #[heap, a, t, s]) (mkApp3 (mkConst v.at_) heap a t))
      (fun a t _ _ f subtrees ihs => do
        let parts := f.views.filterMap fun w => do
          -- `takeApart` has used `Owns.forget` of another view already.
          if w.view != v then return { w with own := none }
          let i ← subtrees.findIdx? (· == w.tree)
          let (s', h) ← w.own
          return { w with proof := mkApp3 ihs[i]! w.val s' h, own := none }
        let some p ← assemble views { f with views := parts } (fun _ => pure) (mkApp3 (mkConst v.at_) heap a t) | throwError "cannot prove `{v.forget}`"
        return p) heap
    let parts (s : Expr) (claim : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `x nat fun x => do
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x]) (← claim x))
    let onHeap (heap x : Expr) : MetaM Expr := do mkAppM ``LT.lt #[x, ← mkAppM ``Array.size #[heap]]
    prove v.bound 1 #[heap] (fun a t s => do mkArrow (mkAppN owns #[heap, a, t, s]) (← parts s (onHeap heap)))
      (fun _ _ s _ f subtrees ihs => do
        let mut facts := f.others
        for r in f.reads do facts := facts.push (← mkAppM ``lt_size #[r.proof])
        for w in f.views do
          let some (s', h) := w.own | throwError "not owned"
          facts := facts.push <| ← if w.view != v then pure (mkAppN (mkConst w.view.bound) #[heap, w.val, w.tree, s', h]) else do
            let some i := subtrees.findIdx? (· == w.tree) | throwError "not a part of the tree"
            pure (mkApp3 ihs[i]! w.val s' h)
        let some p ← addressFact? facts (← parts s (onHeap heap)) | throwError "cannot prove `{v.bound}`"
        return p) heap
    prove v.nodup 1 #[heap] (fun a t s => do mkArrow (mkAppN owns #[heap, a, t, s]) (← mkAppM ``List.Nodup #[s]))
      (fun _ _ s _ f _ _ => do setFact f.others (← mkAppM ``List.Nodup #[s])) heap
    withLocalDeclD `heap' heapTy fun heap' => do
      let agree (s : Expr) : MetaM Expr := withLocalDeclD `x nat fun x => do
        mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x]) (← mkEq (← readE heap' x) (← readE heap x)))
      prove v.frame 2 #[heap, heap'] (fun a t s => do mkArrow (← agree s) (← mkArrow (mkAppN owns #[heap, a, t, s]) (mkAppN owns #[heap', a, t, s])))
        (fun a t s hs f subtrees ihs => do
          let agrees := hs[0]!
          let member (goal : Expr) : MetaM Expr := setFact f.others goal
          let reads ← f.reads.mapM fun r => do
            let h := mkApp2 agrees r.addr (← member (← mkAppM ``Membership.mem #[s, r.addr]))
            return { r with heap := heap', proof := ← mkEqTrans h r.proof }
          let parts ← f.views.mapM fun w => do
            let some (s', h) := w.own | throwError "not owned"
            let sub ← withLocalDeclD `x nat fun x => do
              mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s', x]) (← mkAppM ``Membership.mem #[s, x]))
            let sub ← member sub
            let part ← withLocalDeclD `x nat fun x => do
              withLocalDeclD `hx (← mkAppM ``Membership.mem #[s', x]) fun hx => mkLambdaFVars #[x, hx] (mkApp2 agrees x (mkApp2 sub x hx))
            let framed ← if w.view != v then pure (mkAppN (mkConst w.view.frame) #[heap, heap', w.val, w.tree, s', part, h]) else do
              let some i := subtrees.findIdx? (· == w.tree) | throwError "not a part of the tree"
              pure (mkAppN ihs[i]! #[w.val, s', part, h])
            return { w with heap := heap', own := some (s', framed) }
          let some p ← assemble views { f with reads, views := parts } (fun _ => pure) (mkAppN owns #[heap', a, t, s]) | throwError "cannot prove `{v.frame}`"
          return p) heap

/-- Define `At.cases`. -/
def defineCases (v : View) : TermElabM Unit := Term.withDeclName v.cases do
  let ctors := (← v.ctors).toArray
  withLocalDecl `R .implicit (mkSort 1) fun R => withLocalDeclD `t v.type fun t => do
    let decls ← ctors.mapIdxM fun i c => do
      return (Name.mkSimple s!"case{i+1}", ← forallTelescope (← inferType (v.ctor c)) fun xs _ => mkForallFVars xs R)
    withLocalDeclsDND decls fun fs => do
      let alternatives ← (ctors.zip decls).mapM fun (c, f, type) => do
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
      let type ← whnfR (← inferType xs[2]!)
      unless type.getAppFn.isConst && !type.hasFVar do throwError "the view's type must be a closed inductive type"
      return { type, at_ : View }
  Command.liftTermElabM (registerView v)
  Command.liftTermElabM (defineOwns v)

end Import
end J2L
