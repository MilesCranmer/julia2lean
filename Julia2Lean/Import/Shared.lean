import Julia2Lean.Import.Execute
import Julia2Lean.Import.PlaceWorld

/-!
# What the methods of a file share

Every call starts with the same objects of the session in memory. The module `Shared`, which each method of the file
imports, evaluates them once.
-/

namespace J2L.Import

open Lean Meta Elab Command

theorem bind_ok {α β : Type} (x : Result α) (f : α → Result β) (a : α) (r : Result β) (h : x = .ok a) (h' : f a = r) :
    x >>= f = r := by rw [h]; exact h'

theorem foldlM_one {α β : Type} (f : β → α → Result β) (s t : β) (x : α) (h : f s x = .ok t) : [x].foldlM f s = .ok t := by
  rw [List.foldlM_cons, h]; rfl

theorem foldlM_append {α β : Type} (f : β → α → Result β) (s t : β) (xs ys : List α) (r : Result β)
    (h : xs.foldlM f s = .ok t) (h' : ys.foldlM f t = r) : (xs.append ys).foldlM f s = r := by
  induction xs generalizing s with
  | nil => cases h; exact h'
  | cons x xs ih =>
    simp only [List.append, List.foldlM_cons] at h ⊢
    cases e : f s x with
    | ok u => rw [e] at h; exact ih u h
    | thrown | ub | gap => rw [e] at h; cases h

theorem foldlM_of {α β : Type} (f : β → α → Result β) (s s' : β) (xs ys : List α) (r : Result β)
    (hs : s = s') (hx : xs = ys) (h : ys.foldlM f s' = r) : xs.foldlM f s = r := by rw [hs, hx]; exact h

/-- The most stores that one theorem is about. The kernel needs about a megabyte of memory for each. -/
def storesAtOnce : Nat := 64

/-- The value `a` of `e : Result α`, and a proof of `e = .ok a`. It takes the folds of `e` one step after the other, so that the
heap before a step is not computed again for every object after it. The kernel checks a few steps at a time, because
the memory for a check grows with the number of steps. -/
partial def inSteps (e : Expr) : M (Expr × Expr) := do
  let α := (← whnfR (← inferType e)).appArg!
  let e ← whnfCore e
  match e.getAppFnArgs with
  | (``Bind.bind, #[_, _, α, β, x, f]) =>
    let (a, h) ← inSteps x
    let (b, h') ← inSteps (.app f a)
    return (b, mkAppN (mkConst ``bind_ok) #[α, β, x, f, a, ok β b, h, h'])
  | (``List.foldlM, #[_, _, β, α, f, start, xs]) =>
    let first ← constant β start
    let listTy := mkApp (mkConst ``List [0]) α
    let some (_, elements) := (← constant listTy xs).listLit? | throwError "not a list:{indentExpr xs}"
    let fold (s xs : Expr) : Expr := mkAppN e.getAppFn (e.getAppArgs[:5].toArray ++ #[s, xs])
    -- The steps so far: some elements, the states before and after them, and a proof.
    let mut done : Array (Expr × Expr × Expr × Expr) := #[]
    let mut (before, state, waiting) := (first, first, #[])
    for x in elements, i in [1:elements.length + 1] do
      let next ← whnfCore (mkApp2 f state x)
      let large := next.isAppOf ``Bind.bind || next.isAppOf ``List.foldlM
      if large then
        let (after, h) ← inSteps next
        done := done.push (← mkListLit α [x], state, after, mkAppN (mkConst ``foldlM_one) #[α, β, f, state, after, x, h])
        (before, state) := (after, after)
      else
        state ← value β next
        waiting := waiting.push x
      -- What waits has to be proved before a large step, which starts from its state.
      let nextLarge ← match elements[i]? with
        | some y => do let n ← whnfCore (mkApp2 f state y); pure (n.isAppOf ``Bind.bind || n.isAppOf ``List.foldlM)
        | none => pure true
      if !waiting.isEmpty && (nextLarge || waiting.size == storesAtOnce) then
        let xs ← mkListLit α waiting.toList
        done := done.push (xs, before, state, ← byEvaluation (mkApp (mkConst ``Result) β) (fold before xs) (ok β state))
        (before, waiting) := (state, #[])
    let r := ok β state
    let (all, h) := done.foldr (init := (mkApp (mkConst ``List.nil [0]) α, rflE (mkApp (mkConst ``Result) β) r))
      fun (xs, s, t, h) (ys, h') =>
        (mkApp3 (mkConst ``List.append [0]) α xs ys, mkAppN (mkConst ``foldlM_append) #[α, β, f, s, t, xs, ys, r, h, h'])
    return (state, mkAppN (mkConst ``foldlM_of)
      #[α, β, f, start, first, xs, all, r, ← byEvaluation β start first, ← byEvaluation listTy xs all, h])
  | _ =>
    let a ← value α e
    return (a, ← byEvaluation (mkApp (mkConst ``Result) α) e (ok α a))
where
  ok (α a : Expr) : Expr := mkApp2 (mkConst ``Result.ok) α a
  byEvaluation (ty a b : Expr) : M Expr := lemma_ (eqE ty a b) (rflE ty b)
  constant (ty e : Expr) : M Expr := do
    let (r, stuck) ← (nf ty e).run none
    if stuck.isSome then throwError "it depends on a variable:{indentExpr r}"
    return r
  value (α e : Expr) : M Expr := do
    let r ← constant (mkApp (mkConst ``Result) α) e
    let (``Result.ok, #[_, a]) := r.getAppFnArgs | throwError "it has no value:{indentExpr r}"
    return a

/-! The translator splits the method and global tries at named subtrees, and the list
of layouts into functions that prepend a chunk to a tail. Check each part in its own
declaration so the kernel can release the intermediate terms. Keep the declarations
only if the kernel accepts the whole proof. -/

private abbrev WorldProof := StateT Environment (OptionT MetaM)

private def worldPart (name : Name) (type value : Expr) : WorldProof Expr := do
  let decl := Declaration.thmDecl { name, levelParams := [], type, value }
  let depth := (maxRecDepth.get (← getOptions)).toUSize
  match (← get).addDeclCore 0 depth decl none with
  | .ok env => set env; return mkConst name
  | .error (.declTypeMismatch ..) | .error (.appTypeMismatch ..)
  | .error .deepRecursion | .error .excessiveMemory | .error .deterministicTimeout => failure
  | .error e => ofExceptKernelException (.error e)

private def exportedField (e : Expr) : MetaM Expr := do
  let some proj ← unfoldDefinition? e | return e
  let some val ← reduceProj? proj | return e
  if val.isConst then return (← unfoldDefinition? val).getD val
  return val

private def isTrueE (e : Expr) := eqE (mkConst ``Bool) e (toExpr true)
private def trueProof := rflE (mkConst ``Bool) (toExpr true)

private partial def checkTrie (name : Name) (every tree : Expr) : WorldProof Expr := do
  let (``IdMap.node, #[ty, x, l, r]) := tree.getAppFnArgs
    | return ← worldPart name (isTrueE (mkApp every tree)) trueProof
  let hl ← checkTrie (.num name 0) every l
  let hr ← checkTrie (.num name 1) every r
  return mkAppN (mkConst ``IdMap.every_node) #[ty, every.appArg!, x, l, r, trueProof, hl, hr]

private partial def checkLayouts (name : Name) (all xs : Expr) : WorldProof Expr := do
  let check := fun ys => isTrueE (mkApp2 all.appFn!.appFn! ys all.appArg!)
  if xs.isAppOf ``List.nil then return trueProof
  let .app (.const fn us) tail := xs | return ← worldPart name (check xs) trueProof
  -- A successful chunk reduces to the check of its tail, even for an unknown tail.
  let ty ← inferType all.appFn!.appArg!
  let type := mkForall `ys .default ty (mkForall `h .default (check (mkBVar 0))
    (check (mkApp (mkConst fn us) (mkBVar 1))))
  let proof := mkLambda `ys .default ty (mkLambda `h .default (check (mkBVar 0)) (mkBVar 0))
  let chunk ← worldPart name type proof
  return mkApp2 chunk tail (← checkLayouts (.num name 0) all tail)

private def checkWorld (world : Expr) : WorldProof Expr := do
  let name := world.constName!.getPrefix ++ `worldClosed
  let combine := mkApp (mkConst ``World.closed_of_parts) world
  let spec ← inferType combine
  let check := fun (t : Expr) => t.bindingDomain!.eq?.get!.2.1
  let methods := check spec
  let globals := check spec.bindingBody!
  let layouts := check spec.bindingBody!.bindingBody!
  let hm ← checkTrie (name ++ `methods) methods.appFn! (← exportedField methods.appArg!)
  let hg ← checkTrie (name ++ `globals) globals.appFn! (← exportedField globals.appArg!)
  let hl ← checkLayouts (name ++ `layouts) layouts (← exportedField layouts.appFn!.appArg!)
  worldPart name (mkApp (mkConst ``World.Closed) world) (mkApp4 combine hm hg hl trueProof)

/-- `startHeap` describes the session objects. If all the literals are valid, `worldClosed`
also lets every method use the placement theorem for the same world. -/
elab "julia_shared " world:ident : command => liftTermElabM do
  let world := mkConst (← realizeGlobalConstNoOverload world)
  let e := mkApp (mkConst ``initialHeap) world
  let some body ← unfoldDefinition? e | throwError "`initialHeap` has no body"
  let name := world.constName!.getPrefix ++ `startHeap
  let run := (inSteps body).run { world, config := mkApp (mkConst ``Config.forWorld) world, base := name, globals := 0 }
  let ((heap, h), _) ← checkedInBackground name (run.run {})
  addDecl (.thmDecl { name, levelParams := [], type := ← mkEq e (mkApp2 (mkConst ``Result.ok) (mkConst ``Heap) heap), value := h })
  if let some (_, env) ← ((checkWorld world).run (← getEnv)).run then setEnv env

end J2L.Import
