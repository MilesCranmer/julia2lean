import Julia2Lean.Import.PlaceDefs
import Julia2Lean.Import.PlaceHeap

/-!
# Relocating values during type checks and dispatch

`Result.move` moves thrown exceptions even when the successful answer is a type
or a number. `Result.bind_move` composes such equations through a `do` block.
-/

namespace J2L

namespace Result

variable {α β γ δ : Type}

@[simp] theorem move_ok (f : Nat → Nat) (g : α → β) (a : α) :
    (ok a).move f g = ok (g a) := rfl

@[simp] theorem move_pure (f : Nat → Nat) (g : α → β) (a : α) :
    (pure a : Result α).move f g = pure (g a) := rfl

@[simp] theorem move_thrown (f : Nat → Nat) (g : α → β) (e : Val) :
    (thrown e).move f g = thrown (e.move f) := rfl

@[simp] theorem move_gap (f : Nat → Nat) (g : α → β) (s : String) :
    (gap s).move f g = gap s := rfl

@[simp] theorem move_ub (f : Nat → Nat) (g : α → β) (s : String) :
    (ub s).move f g = ub s := rfl

@[simp] theorem move_bind (f : Nat → Nat) (g : β → γ) (r : Result α) (k : α → Result β) :
    (r >>= k).move f g = (r.move f id >>= fun a => (k a).move f g) := by
  cases r <;> rfl

theorem bind_move {f : Nat → Nat} {g : α → β} {h : γ → δ} {r : Result α}
    {k : α → Result γ} {k' : β → Result δ} (hk : ∀ a, k' (g a) = (k a).move f h) :
    (r.move f g >>= k') = (r >>= k).move f h := by
  cases r with
  | ok a => exact hk a
  | _ => rfl

theorem mapM_move {f : Nat → Nat} {g : α → β} {h : γ → δ}
    {k : α → Result γ} {k' : β → Result δ} (hk : ∀ a, k' (g a) = (k a).move f h)
    (xs : List α) : (xs.map g).mapM k' = (xs.mapM k).move f (List.map h) := by
  letI : LawfulMonad Result := LawfulMonad.mk' Result (by intros; cases ‹Result _› <;> rfl)
    (by intros; rfl) (by intros; cases ‹Result _› <;> rfl)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, hk]
    apply bind_move
    intro x
    rw [ih]
    apply bind_move
    intro ys
    rfl

end Result

variable (f : Nat → Nat)

@[simp] theorem Val.move_boolVal (w : World) (b : Bool) : (boolVal w b).move f = boolVal w b := rfl
@[simp] theorem Val.move_intVal (w : World) (i : Int) : (intVal w i).move f = intVal w i := rfl
@[simp] theorem Val.move_uintVal (w : World) (n : Nat) : (uintVal w n).move f = uintVal w n := rfl
@[simp] theorem Val.move_int32Val (w : World) (i : Int) : (int32Val w i).move f = int32Val w i := rfl
@[simp] theorem Val.move_nothingVal (w : World) : (nothingVal w).move f = nothingVal w := rfl
@[simp] theorem Val.move_stringVal (s : String) : (stringVal s).move f = stringVal s := rfl

mutual
  @[simp] theorem containsAddress_move (v : Val) : containsAddress (v.move f) = containsAddress v := by
    cases v with
    | pointer t a i =>
      cases t with
      | dt n ps => cases ps <;> rfl
      | _ => rfl
    | _ => simp only [Val.move, Val.moveList_eq_map, containsAddress, containAddresses_move]
  termination_by structural v

  @[simp] theorem containAddresses_move (vs : List Val) :
      containAddresses (vs.map (Val.move f)) = containAddresses vs := by
    cases vs <;> simp only [List.map, containAddresses, containsAddress_move, containAddresses_move]
  termination_by structural vs
end

@[simp] theorem asBool_move (w : World) (v : Val) : asBool w (v.move f) = asBool w v := by
  cases v <;> rfl

@[simp] theorem asNat_move (v : Val) : asNat (v.move f) = asNat v := by
  cases v <;> rfl

@[simp] theorem Result.move_symbolId (w : World) (name : String) :
    (symbolId w name).move f id = symbolId w name := by
  unfold symbolId
  split <;> rfl

@[simp] theorem exceptionVal_move (w : World) (name : Nat) (fields : List Val) :
    exceptionVal w name (fields.map (Val.move f)) = (exceptionVal w name fields).move f (Val.move f) := by
  simp only [exceptionVal, containAddresses_move, List.length_map]
  split
  · rfl
  split
  · rfl
  split <;> simp [Val.move]

variable {α β : Type} (g : α → β)

theorem raise_move (w : World) (name : Nat) (fields : List Val) :
    raise w name (fields.map (Val.move f)) = (raise w name fields).move f g := by
  unfold raise
  rw [exceptionVal_move]
  cases exceptionVal w name fields <;> rfl

@[simp] theorem Result.move_errorResult (w : World) (s : String) :
    (errorResult w s).move f g = errorResult w s := by
  exact (raise_move f g w w.wk.errorException [stringVal s]).symm

theorem typeError_move (w : World) (operation : String) (expected : JType) (got : Val) (context : String) :
    typeError w operation expected (got.move f) context = (typeError w operation expected got context).move f g := by
  unfold typeError
  rw [Result.move_bind, Result.move_symbolId]
  exact congrArg (fun k => symbolId w operation >>= k) (funext fun sym =>
    raise_move f g w w.wk.typeError [.sym sym, stringVal context, .type_ expected, got])

theorem typeArgError_move (w : World) (operation : String) (got : Val) (context : String) :
    typeArgError w operation (got.move f) context = (typeArgError w operation got context).move f g :=
  typeError_move f g w operation w.wk.typeUniverse got context

@[simp] theorem Result.move_atomicError (w : World) (cfg : Config) (s : String) :
    (atomicError w cfg s).move f g = atomicError w cfg s := by
  unfold atomicError
  split
  · exact (raise_move f g w _ [stringVal s]).symm
  · rfl

@[simp] theorem atomicOrder_move (w : World) (cfg : Config) (operation : String)
    (loading storing : Bool) (value : Val) :
    atomicOrder w cfg operation loading storing (value.move f) =
      (atomicOrder w cfg operation loading storing value).move f id := by
  cases value <;> first | exact typeError_move f id w operation (.dt w.wk.symbol []) _ "" | skip
  simp only [Val.move, atomicOrder]
  split
  · simp
  rw [apply_ite (Result.move f id)]
  simp

@[simp] theorem Result.move_typeOf (w : World) (heap : Heap) (v : Val) :
    (typeOf w heap v).move f id = typeOf w heap v := by
  cases v with
  | obj i => simp only [typeOf]; split <;> rfl
  | type_ t => cases t <;> rfl
  | builtin b => simp only [typeOf]; split <;> rfl
  | _ => rfl

@[simp] theorem Result.move_dispatchType (w : World) (heap : Heap) (v : Val) :
    (dispatchType w heap v).move f id = dispatchType w heap v := by
  cases v <;> simp [dispatchType]

@[simp] theorem Result.move_dispatchTypes (w : World) (heap : Heap) (vs : List Val) :
    (vs.mapM (dispatchType w heap)).move f id = vs.mapM (dispatchType w heap) := by
  have h : List.map (@id JType) = id := by funext xs; simp
  simpa only [h, List.map_id] using
    (Result.mapM_move (g := id) (k' := dispatchType w heap)
      (fun v => (Result.move_dispatchType f w heap v).symm) vs).symm

mutual
  @[simp] theorem Result.move_isConcrete (w : World) (t : JType) :
      (isConcrete w t).move f id = isConcrete w t := by
    cases t with
    | dt n ps =>
      rw [isConcrete]
      split
      · exact Result.move_concreteParams w ps
      · split <;> rfl
    | _ => rfl
  termination_by structural t

  @[simp] theorem Result.move_concreteParams (w : World) (ps : List TParam) :
      (concreteParams w ps).move f id = concreteParams w ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases p with
      | val => rfl
      | ty t =>
        rw [concreteParams, Result.move_bind, Result.move_isConcrete w t]
        congr 1
        funext b
        split
        · exact Result.move_concreteParams w ps
        · rfl
  termination_by structural ps
end

namespace Placement.Good

variable {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp hn

theorem typeOf (v : Val) :
    J2L.typeOf w (p.heap heap) (v.move p.addr) = (J2L.typeOf w heap v).move p.addr id := by
  cases v with
  | obj i =>
    simp only [Val.move, J2L.typeOf, hp.getElem? hn]
    cases heap[i]? <;> rfl
  | type_ t => cases t <;> rfl
  | builtin b =>
    simp only [Val.move, J2L.typeOf]
    split <;> rfl
  | _ => rfl

theorem typesOf (vs : List Val) :
    J2L.typesOf w (p.heap heap) (vs.map (Val.move p.addr)) = (J2L.typesOf w heap vs).move p.addr id := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, J2L.typesOf, J2L.typesOf, hp.typeOf hn]
    apply Result.bind_move
    intro t
    rw [ih]
    apply Result.bind_move
    intro ts
    rfl

theorem tupleVal (vs : List Val) :
    J2L.tupleVal w (p.heap heap) (vs.map (Val.move p.addr)) =
      (J2L.tupleVal w heap vs).move p.addr (Val.move p.addr) := by
  unfold J2L.tupleVal
  rw [hp.typesOf hn]
  apply Result.bind_move
  intro ts
  simp [Val.move]

theorem dispatchType (v : Val) :
    J2L.dispatchType w (p.heap heap) (v.move p.addr) = (J2L.dispatchType w heap v).move p.addr id := by
  cases v with
  | obj i => exact hp.typeOf hn (.obj i)
  | builtin b => exact hp.typeOf hn (.builtin b)
  | _ => rfl

theorem dispatchTypes (vs : List Val) :
    (vs.map (Val.move p.addr)).mapM (J2L.dispatchType w (p.heap heap)) =
      (vs.mapM (J2L.dispatchType w heap)).move p.addr id := by
  have h : List.map (@id JType) = id := by funext xs; simp
  simpa only [h] using Result.mapM_move (hp.dispatchType hn) vs

theorem isa (v : Val) (t : JType) :
    J2L.isa w (p.heap heap) (v.move p.addr) t = (J2L.isa w heap v t).move p.addr id := by
  unfold J2L.isa
  rw [hp.dispatchType hn]
  apply Result.bind_move
  intro a
  simp only [id_eq]
  split <;> rfl

end Placement.Good

mutual
  @[simp] theorem containsObject_move (v : Val) : containsObject (v.move f) = containsObject v := by
    cases v with
    | pointer t a i => cases a <;> rfl
    | _ => simp only [Val.move, Val.moveList_eq_map, containsObject, containObjects_move]
  termination_by structural v

  @[simp] theorem containObjects_move (vs : List Val) :
      containObjects (vs.map (Val.move f)) = containObjects vs := by
    cases vs <;> simp only [List.map, containObjects, containsObject_move, containObjects_move]
  termination_by structural vs
end

mutual
  theorem Val.move_eq_of_no_object (v : Val) (h : containsObject v = false) : v.move f = v := by
    cases v with
    | pointer t a i => cases a <;> first | rfl | contradiction
    | obj _ => contradiction
    | struct_ t vs | svec vs =>
      simp only [Val.move, Val.moveList_eq_map, Val.map_move_eq_of_no_object vs h]
    | _ => rfl
  termination_by structural v

  theorem Val.map_move_eq_of_no_object (vs : List Val) (h : containObjects vs = false) :
      vs.map (Val.move f) = vs := by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [containObjects, Bool.or_eq_false_iff] at h
      rw [List.map_cons, Val.move_eq_of_no_object v h.1, Val.map_move_eq_of_no_object vs h.2]
  termination_by structural vs
end

@[simp] theorem Result.move_checkedParameter (r : Result Val) :
    (checkedParameter r).move f (Val.move f) = checkedParameter r := by
  cases r <;> simp only [checkedParameter] <;> try rfl
  all_goals split
  all_goals first | rfl | simp [Val.move_eq_of_no_object f _ (Bool.eq_false_iff.mpr ‹_›)]

@[simp] theorem Result.move_staticParameter (w : World) (env : MatchEnv) (v : TVar) :
    (staticParameter w env v).move f (Val.move f) = staticParameter w env v := by
  unfold staticParameter
  apply Result.move_checkedParameter

@[simp] theorem Result.move_matchSignatureTypes (w : World) (sig : JType) (actual : List JType) :
    (matchSignatureTypes w sig actual).move f (Option.map (List.map (Val.move f))) =
      matchSignatureTypes w sig actual := by
  unfold matchSignatureTypes
  split
  dsimp only
  split
  · rfl
  · unfold relationGap
    split <;> rfl
  · rename_i env _ _
    have hm (vs : List TVar) : (vs.mapM (staticParameter w env)).move f (List.map (Val.move f)) =
        vs.mapM (staticParameter w env) := by
      simpa only [List.map_id] using
        (Result.mapM_move (g := id) (k' := staticParameter w env)
          (fun v => (Result.move_staticParameter f w env v).symm) vs).symm
    symm
    conv => lhs; arg 1; rw [← hm]
    apply Result.bind_move
    intro vs
    rfl

@[simp] theorem Result.move_matchSignature (w : World) (heap : Heap) (sig : JType) (vs : List Val) :
    (matchSignature w heap sig vs).move f (Option.map (List.map (Val.move f))) =
      matchSignature w heap sig vs := by
  simp [matchSignature]

theorem Placement.Good.matchSignature {p : Placement} {w : World} {heap : Heap}
    (hp : p.Good w) (hn : p.n ≤ heap.size) (sig : JType) (vs : List Val) :
    J2L.matchSignature w (p.heap heap) sig (vs.map (Val.move p.addr)) =
      (J2L.matchSignature w heap sig vs).move p.addr (Option.map (List.map (Val.move p.addr))) := by
  unfold J2L.matchSignature
  rw [hp.dispatchTypes hn]
  apply Result.bind_move
  intro ts
  exact (Result.move_matchSignatureTypes p.addr w sig ts).symm

@[simp] theorem validValueParameter_move (fuel : Nat) (w : World) (v : Val) :
    validValueParameter fuel w (v.move f) = validValueParameter fuel w v := by
  unfold validValueParameter
  rw [containsObject_move]
  split
  · rfl
  · rw [Val.move_eq_of_no_object f v (Bool.eq_false_iff.mpr ‹_›)]

mutual
  private theorem parameterNeedsAddress_move (v : Val) :
      parameterNeedsAddress (v.move f) = parameterNeedsAddress v := by
    cases v <;> simp only [Val.move, Val.moveList_eq_map, parameterNeedsAddress, parametersNeedAddress_move]
  termination_by structural v

  private theorem parametersNeedAddress_move (vs : List Val) :
      parametersNeedAddress (vs.map (Val.move f)) = parametersNeedAddress vs := by
    cases vs <;> simp only [List.map, parametersNeedAddress, parameterNeedsAddress_move, parametersNeedAddress_move]
  termination_by structural vs
end

theorem applyType_move (w : World) (head : JType) (args : List Val) {cfg : Config} (ha : cfg.addressChoice = none) :
    applyType w head (args.map (Val.move f)) cfg = (applyType w head args cfg).move f (Val.move f) := by
  simp only [applyType, parametersNeedAddress_move, ha]
  split
  · rfl
  unfold applyTypeValues
  rw [containObjects_move]
  split
  · rfl
  · rw [Val.map_move_eq_of_no_object f args (Bool.eq_false_iff.mpr ‹_›)]
    exact (Result.move_checkedParameter f _).symm

end J2L
