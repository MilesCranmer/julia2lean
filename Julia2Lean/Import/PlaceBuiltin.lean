import Julia2Lean.Import.PlaceIdentical
import Julia2Lean.Import.PlaceFields
import Julia2Lean.Import.PlaceDispatch
import Julia2Lean.Import.PlacePointer
import Julia2Lean.Import.PlaceIntrinsics

/-! The address check in `builtin` can bypass normal dispatch. Treat its two
continuations separately so the dispatch proof only needs one case per arity. -/

namespace J2L

variable {w : World} {heap : Heap} {cfg : Config} {p : Placement}

private def route (op : Builtin) (args : List Val) (next other : Result BuiltinAction) :=
  match op, args with
  | .«===», [_, _] | .typeof, [_] | .isa, [_, .type_ _] | .typeassert, [_, .type_ _]
  | .tuple, _ | .svec, _ | .memorynew, _ => next
  | .getfield, _ :: rest | .getproperty, _ :: rest | ._svec_ref, _ :: rest =>
    if containAddresses rest then .gap addressChoiceGap else next
  | _, _ => if containAddresses args then other else next

set_option maxHeartbeats 1000000 in
private theorem route_move (op : Builtin) (args : List Val) {next next' other other' : Result BuiltinAction}
    (h : next' = next.move p.addr (BuiltinAction.place p)) (k : other' = other.move p.addr (BuiltinAction.place p)) :
    route op (args.map (Val.move p.addr)) next' other' = (route op args next other).move p.addr (BuiltinAction.place p) := by
  subst next' other'
  have general : (if containAddresses (args.map (Val.move p.addr)) then other.move p.addr (BuiltinAction.place p)
      else next.move p.addr (BuiltinAction.place p)) =
      (if containAddresses args then other else next).move p.addr (BuiltinAction.place p) := by
    rw [containAddresses_move]; split <;> rfl
  cases op <;> first | rfl | exact general | skip
  all_goals cases args <;> first | rfl | exact general | skip
  all_goals
    first
    | rename_i a xs
      have h : (if containAddresses (xs.map (Val.move p.addr)) then Result.gap addressChoiceGap
          else next.move p.addr (BuiltinAction.place p)) =
          (if containAddresses xs then Result.gap addressChoiceGap else next).move p.addr (BuiltinAction.place p) := by
        rw [containAddresses_move]; split <;> rfl
      exact h
    | rename_i a xs
      cases xs <;> first | rfl | exact general | skip
  all_goals rename_i b xs; cases xs <;> first | rfl | exact general | cases b <;> first | rfl | exact general

private theorem finish_move {r s : Result Val} (e : s = r.move p.addr (Val.move p.addr)) :
    s.bind (fun v => pure (BuiltinAction.value v (p.heap heap))) =
      (r.bind (fun v => pure (BuiltinAction.value v heap))).move p.addr (BuiltinAction.place p) := by
  subst s; cases r <;> rfl

private theorem update_move {r s : Result (Val × Heap)}
    (e : s = r.move p.addr (fun (v,h) => (v.move p.addr, p.heap h))) :
    (do let (v,h) ← s; pure (BuiltinAction.value v h)) =
      (do let (v,h) ← r; pure (BuiltinAction.value v h) : Result BuiltinAction).move p.addr (BuiltinAction.place p) := by
  subst s
  cases r <;> rfl

private theorem cglobal_addr (hp : p.Good w) (hw : w.Closed) {k i : Nat}
    (h : w.cGlobals.lookup k = some i) : p.addr i = i := by
  obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp h
  exact hw.cGlobal hp (s := k) (by rw [e]; simp)

private theorem fence_move (f : Nat → Nat) (w : World) (cfg : Config) (o : Val) :
    atomicFence w cfg (o.move f) = (atomicFence w cfg o).move f (Val.move f) := by
  simp only [atomicFence, atomicOrder_move, Result.move_bind, Result.move_pure, Val.move_nothingVal]

private theorem atomicPointerCheck_move (f : Nat → Nat) (op : String) (v : Val) :
    atomicPointerCheck w op (v.move f) = (atomicPointerCheck w op v).move f id := by
  unfold atomicPointerCheck
  rw [ptrArg_move]
  refine Result.bind_move fun ⟨ety, _, _⟩ => ?_
  dsimp only
  split
  · conv => lhs; rw [pointerStride_move f]
    refine Result.bind_move fun ⟨size, _, _⟩ => ?_
    dsimp only [id_eq]
    split
    · exact (Result.move_errorResult ..).symm
    · rfl
  · rfl

private theorem Placement.Good.atomicPointerSet (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (hw : w.Closed)
    (v x order : Val) :
    J2L.atomicPointerSet w (p.heap heap) cfg (v.move p.addr) (x.move p.addr) (order.move p.addr) =
      (J2L.atomicPointerSet w heap cfg v x order).move p.addr (fun (y, h) => (y.move p.addr, p.heap h)) := by
  unfold J2L.atomicPointerSet
  dsimp only
  rw [ptrArg_move]
  apply Result.bind_move
  intro _
  rw [atomicOrder_move]
  apply Result.bind_move
  intro _
  rw [atomicPointerCheck_move]
  apply Result.bind_move
  intro _
  exact hp.pointerSet hn hc hw v x (intVal w 1) (intVal w 1) "atomic_pointerset" true

private theorem atomicPointerSet_size {v x order y : Val} {heap' : Heap}
    (he : atomicPointerSet w heap cfg v x order = .ok (y, heap')) : heap.size ≤ heap'.size := by
  unfold atomicPointerSet at he
  dsimp only at he
  obtain ⟨_, _, h⟩ := bind_ok_of_eq he
  obtain ⟨_, _, h⟩ := bind_ok_of_eq h
  obtain ⟨_, _, h⟩ := bind_ok_of_eq h
  exact pointerSet_size h

set_option maxHeartbeats 5000000 in
theorem Placement.Good.builtin (hp : p.Good w) (hn : p.n ≤ heap.size)
    (hc : cfg.Plain) (hw : w.Closed) (op : Builtin) (args : List Val) (fuse : Option Bool)
    (bindings : List (Nat × Nat)) :
    J2L.builtin w (p.heap heap) cfg op (args.map (Val.move p.addr)) fuse (moveBindings p.addr bindings) =
      (J2L.builtin w heap cfg op args fuse bindings).move p.addr (BuiltinAction.place p) := by
  unfold J2L.builtin
  rw [hc.localOnly, Bool.and_true]
  split
  · rfl
  apply route_move (p := p) op args
  · rename_i supported
    have hi := finish_move (heap := heap) (hp.intrinsic hn hc op args fuse)
    cases op <;> first | exact hi | rfl | contradiction | skip
    case tuple => exact finish_move (hp.tupleVal hn args)
    case svec => exact finish_move (r := .ok (.svec args)) (by simp [Val.move])
    case memoryrefnew => exact finish_move (hp.memoryRefNew hn cfg args)
    case _compute_sparams => exact finish_move (hp.computeSparams hn args)
    all_goals cases args <;> first | exact hi | rfl | skip
    all_goals rename_i a xs
    case throw_methoderror.cons => exact hp.methodError hn a xs _
    case «<:».cons =>
      have ha := finish_move (heap := heap) (typeArgError_move p.addr (Val.move p.addr) w "<:" a "")
      cases a <;> cases xs <;> first | exact hi | skip
      all_goals rename_i b ys
      all_goals cases ys <;> first | exact hi | exact ha | skip
      case cons => cases b <;> exact hi
      have hb := finish_move (heap := heap) (typeArgError_move p.addr (Val.move p.addr) w "<:" b "")
      cases b <;> first | exact hb | skip
      apply finish_move
      simp only [Result.move_bind, Result.move_isSubtype, Result.move_pure, Val.move_boolVal]
    case' _svec_len.cons | _svec_ref.cons | apply_type.cons | cglobal.cons | fieldtype.cons | getglobal.cons =>
      cases a <;> first | exact hi | rfl | skip
    case apply_type.cons => exact finish_move (applyType_move p.addr w _ xs hc.addressChoice)
    all_goals cases xs <;> first | exact hi | rfl | skip
    case _svec_len.cons.nil =>
      rename_i vs
      exact finish_move (r := .ok (intVal w vs.length)) (s := .ok (intVal w (Val.moveList p.addr vs).length))
        (by simp)
    case atomic_fence.cons.nil => exact finish_move (fence_move p.addr w cfg a)
    case memoryrefoffset.cons.nil => exact finish_move (hp.memoryRefOffset hn a)
    case typeof.cons.nil =>
      apply finish_move
      simp only [hp.typeOf hn, Result.move_bind, Result.move_pure, Val.move]
    case nfields.cons.nil =>
      apply finish_move
      simp only [hp.typeOf hn, Result.move_bind, Result.move_fieldTypes, Result.move_pure, Val.move_intVal]
    case sizeof.cons.nil =>
      apply finish_move
      simp only [hp.sizeOf hn, Result.move_bind, Result.move_pure, Val.move_intVal]
    all_goals rename_i b ys
    case isa.cons.cons =>
      have hb := finish_move (heap := heap) (typeArgError_move p.addr (Val.move p.addr) w "isa" b "")
      cases b <;> cases ys <;> first | exact hi | exact hb | skip
      apply finish_move
      simp only [hp.isa hn, Result.move_bind, Result.move_pure, Val.move_boolVal]
    case typeassert.cons.cons =>
      have hb := finish_move (heap := heap) (typeArgError_move p.addr (Val.move p.addr) w "typeassert" b "")
      cases b <;> cases ys <;> first | exact hi | exact hb | skip
      apply finish_move
      simp only [hp.isa hn, Result.move_bind, apply_ite (Result.move p.addr (Val.move p.addr)),
        Result.move_pure, typeError_move p.addr (Val.move p.addr)]
    case' cglobal.cons.cons | getglobal.cons.cons => cases b <;> first | exact hi | skip
    all_goals cases ys <;> first | exact hi | rfl | skip
    case «===».cons.cons.nil =>
      apply finish_move
      simp only [hp.identical hn hc, Result.move_bind, Result.move_pure, Val.move_boolVal]
    case add_ptr.cons.cons.nil => exact finish_move (pointerOffset_move p.addr w hc "add_ptr" false a b)
    case sub_ptr.cons.cons.nil => exact finish_move (pointerOffset_move p.addr w hc "sub_ptr" true a b)
    case get_binding_type.cons.cons.nil => exact finish_move (hp.getBindingType hw a b)
    case getglobal.cons.cons.nil => exact finish_move (hp.getGlobalByName hn hw bindings _ _)
    case getfield.cons.cons.nil | getproperty.cons.cons.nil =>
      exact finish_move (hp.getField hn hc hw bindings a b .unspecified)
    case isdefined.cons.cons.nil =>
      apply finish_move
      simp only [hp.isDefined hn hc, Result.move_bind, Result.move_pure, Val.move_boolVal]
    case isdefinedglobal.cons.cons.nil =>
      apply finish_move
      rw [Result.move_bind, ← hp.isDefinedGlobal hn bindings cfg a b none none]
      rfl
    case memorynew.cons.cons.nil => exact update_move (hp.memoryNew hn cfg a b)
    case fieldtype.cons.cons.nil =>
      rename_i t
      apply finish_move
      rw [Result.move_bind, Result.move_fieldTypes]
      congr 1
      funext fs
      rw [Result.move_bind, ← fieldIndex_move p.addr w "fieldtype" (.type_ t) t fs.length b]
      congr 1
      funext i
      split <;> rfl
    case cglobal.cons.cons.nil =>
      dsimp only [List.map, Val.move]
      split
      · rename_i i h
        rw [Result.move_bind, Result.move_isConcrete]
        congr 1
        funext c
        split
        · exact (Result.move_errorResult ..).symm
        · simp only [Result.move_pure, BuiltinAction.place, Pointer.object, Pointer.val, Val.move,
            Allocation.move, cglobal_addr hp hw h]
      · rfl
    case _svec_ref.cons.cons.nil =>
      apply finish_move
      have e := typeError_move p.addr (Val.move p.addr) w "_svec_ref" (.dt w.wk.int64 []) b ""
      cases b <;> first | exact e | skip
      rename_i vs t n x
      have hb := boundsError_move p.addr (Val.move p.addr) w (.svec vs) (.bits t n x)
      simp only [Val.move, Val.moveList_eq_map] at hb e ⊢
      split
      · rename_i i y h
        split
        · exact e
        split
        · exact hb
        rw [List.getElem?_map]
        cases vs[y.toNat-1]? <;> first | exact hb | rfl
      · exact e
    all_goals rename_i c zs; cases zs <;> first | exact hi | rfl | skip
    case getglobal.cons.cons.cons.nil =>
      apply finish_move
      simp only [atomicOrder_move, Result.move_bind, apply_ite (Result.move p.addr (Val.move p.addr)),
        Result.move_atomicError, hp.getGlobalByName hn hw]
    case getfield.cons.cons.cons.nil | getproperty.cons.cons.cons.nil =>
      dsimp only [List.map]
      rw [asBool_move]
      split
      · apply finish_move
        rw [hp.getField hn hc hw, withBoundscheck_move]
      · apply finish_move
        simp only [atomicOrder_move, Result.move_bind, hp.getField hn hc hw]
    case ifelse.cons.cons.cons.nil =>
      apply finish_move
      rw [asBool_move]
      split
      · split <;> rfl
      · exact typeError_move ..
    case atomic_pointerset.cons.cons.cons.nil => exact update_move (hp.atomicPointerSet hn hc hw a b c)
    case isdefined.cons.cons.cons.nil =>
      apply finish_move
      simp only [atomicOrder_move, hp.isDefined hn hc, Result.move_bind, Result.move_pure, Val.move_boolVal]
    case isdefinedglobal.cons.cons.cons.nil =>
      apply finish_move
      rw [Result.move_bind, ← hp.isDefinedGlobal hn bindings cfg a b (some c) none]
      rfl
    case memoryref_isassigned.cons.cons.cons.nil => exact finish_move (hp.memoryRefIsAssigned hn hc a b c)
    case memoryrefget.cons.cons.cons.nil => exact finish_move (hp.memoryRefGet hn hc a b c)
    case pointerref.cons.cons.cons.nil => exact finish_move (hp.pointerRef hn hc hw a b c false)
    case setfield!.cons.cons.cons.nil | setproperty!.cons.cons.cons.nil =>
      exact hp.writeField hn cfg a b c .nonAtomic
    all_goals rename_i d us; cases us <;> first | exact hi | rfl | skip
    case isdefinedglobal.cons.cons.cons.cons.nil =>
      apply finish_move
      rw [Result.move_bind, ← hp.isDefinedGlobal hn bindings cfg a b (some c) (some d)]
      rfl
    case memoryrefset!.cons.cons.cons.cons.nil => exact update_move (hp.memoryRefSet hn cfg a b c d)
    case pointerset.cons.cons.cons.cons.nil => exact update_move (hp.pointerSet hn hc hw a b c d "pointerset" false)
    case setfield!.cons.cons.cons.cons.nil | setproperty!.cons.cons.cons.cons.nil =>
      dsimp only [List.map]
      simp only [atomicOrder_move, Result.move_bind, hp.writeField hn cfg]
    case getfield.cons.cons.cons.cons.nil | getproperty.cons.cons.cons.cons.nil =>
      apply finish_move
      have e := typeError_move p.addr (Val.move p.addr) w "getfield" (.dt w.wk.symbol []) c ""
      cases c <;> first | exact e | skip
      rename_i i
      dsimp only [Val.move]
      rw [asBool_move]
      split
      · rw [Result.move_bind, ← atomicOrder_move p.addr w cfg "getfield" true false (.sym i)]
        congr 1
        funext order
        rw [hp.getField hn hc hw, withBoundscheck_move]
      · exact typeError_move ..
  · exact finish_move (hp.intrinsic hn hc op args fuse)

private def Grows (h : Heap) (r : Result BuiltinAction) : Prop :=
  ∀ a, r = .ok a → h.size ≤ a.heap.size

private theorem Grows.finish (r : Result Val) :
    Grows heap (r.bind fun v => pure (BuiltinAction.value v heap)) := by
  cases r <;> intro a e <;> cases e
  exact Nat.le_refl _

private theorem Grows.update {r : Result (Val × Heap)}
    (h : ∀ {v heap'}, r = .ok (v, heap') → heap.size ≤ heap'.size) :
    Grows heap (do let (v, heap') ← r; pure (.value v heap')) := by
  cases e : r <;> intro a ha <;> cases ha
  exact h e

private theorem Grows.bind {α : Type} {r : Result α} {k : α → Result BuiltinAction}
    (h : ∀ x, Grows heap (k x)) : Grows heap (r >>= k) := by
  cases r with
  | ok x => exact h x
  | _ => intro a e; cases e

private theorem Grows.route (op : Builtin) (args : List Val) {next other : Result BuiltinAction}
    (h : Grows heap next) (k : Grows heap other) : Grows heap (J2L.route op args next other) := by
  unfold J2L.route
  split <;> first | exact h | split <;> first | exact h | exact k | intro a e; cases e

set_option maxHeartbeats 5000000 in
theorem builtin_size (hc : cfg.Plain) {op : Builtin} {args : List Val} {fuse : Option Bool}
    {bindings : List (Nat × Nat)} {a : BuiltinAction} (e : builtin w heap cfg op args fuse bindings = .ok a) :
    heap.size ≤ a.heap.size := by
  revert a
  change Grows heap (builtin w heap cfg op args fuse bindings)
  unfold builtin
  rw [hc.localOnly, Bool.and_true]
  split
  · intro a e; cases e
  apply Grows.route op args
  · rename_i supported
    have hi := Grows.finish (heap := heap) (intrinsic w heap cfg op args fuse)
    cases op <;> first | contradiction | exact hi | exact Grows.finish _ | (intro a e; cases e; done) | skip
    all_goals cases args <;> first | exact hi | exact Grows.finish _ | skip
    all_goals rename_i a xs
    case throw_methoderror.cons => exact fun z e => (methodError_ne_ok w heap a xs z e).elim
    case' «<:».cons | _svec_len.cons | _svec_ref.cons | apply_type.cons | cglobal.cons | fieldtype.cons | getglobal.cons =>
      cases a <;> first | exact hi | exact Grows.finish _ | skip
    all_goals cases xs <;> first | exact hi | exact Grows.finish _ | skip
    case throw.cons.nil => intro z e; cases e
    all_goals rename_i b ys
    case' isa.cons.cons | typeassert.cons.cons | cglobal.cons.cons | getglobal.cons.cons | «<:».cons.type_.cons =>
      cases b <;> first | exact hi | exact Grows.finish _ | skip
    all_goals cases ys <;> first | exact hi | exact Grows.finish _ | skip
    all_goals try rename_i c zs; guard_hyp zs : List Val; cases zs <;> first | exact hi | exact Grows.finish _ | skip
    all_goals try rename_i d us; guard_hyp us : List Val; cases us <;> first | exact hi | exact Grows.finish _ | skip
    all_goals first
      | exact Grows.update (fun he => memoryNew_size he)
      | exact Grows.update (fun he => memoryRefSet_size he)
      | exact Grows.update (fun he => pointerSet_size he)
      | exact Grows.update (fun he => atomicPointerSet_size he)
      | exact fun _ he => writeField_size he
      | exact Grows.bind (fun _ _ he => writeField_size he)
      | dsimp only; split <;> exact Grows.finish _
      | dsimp only
        split
        · apply Grows.bind
          intro concrete
          split
          · intro z e
            unfold errorResult raise Result.bind at e
            split at e <;> cases e
          · intro z e; cases e; exact Nat.le_refl _
        · intro z e; cases e
  · exact Grows.finish _

end J2L
