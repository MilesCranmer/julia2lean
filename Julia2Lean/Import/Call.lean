import Julia2Lean.Import.Result

/-!
# What one call does, whoever made it

`J2L.step` looks only at the innermost frame, so what a call does can be proved once, with
everything around the call left unknown. `CallReturns` says that a call ends with a value, and
`CallReturns.closed` specializes it to a call that starts the machine.
-/

namespace J2L

/-- What is around a call: the frames that wait for it, and the parts of the machine's state
that the call leaves alone. -/
structure Around where
  rest : List Frame
  exceptions : List Val
  scope : Val
  muladds : Nat
  nextTVar : Nat
  bindings : List (Nat × Nat)

/-- The machine when `f` is about to be called with `args`. -/
def Around.calling (k : Around) (w : World) (heap : Heap) (f : Val) (args : List Val) (cfg : Config := Config.forWorld w) : State :=
  { world := w, config := cfg, heap, frames := k.rest, exceptions := k.exceptions, scope := k.scope,
    control := .call f args, muladds := k.muladds, nextTVar := k.nextTVar, bindings := k.bindings }

/-- The machine when a call has just returned `v`. -/
def Around.returning (k : Around) (w : World) (heap : Heap) (v : Val) (cfg : Config := Config.forWorld w) : State :=
  { world := w, config := cfg, heap, frames := k.rest, exceptions := k.exceptions, scope := k.scope,
    control := .returning v, muladds := k.muladds, nextTVar := k.nextTVar, bindings := k.bindings }

/-- Called on the heap `heap`, `f args` returns `v` to whoever called it, and leaves `heap'`. -/
def CallReturns (w : World) (f : Val) (args : List Val) (heap : Heap) (v : Val) (heap' : Heap)
    (cfg : Config := Config.forWorld w) : Prop :=
  ∀ k : Around, ∃ n, run n (k.calling w heap f args cfg) = k.returning w heap' v cfg

/-- Nothing is around a call that starts the machine. -/
def Around.none (w : World) : Around :=
  { rest := [], exceptions := [], scope := nothingVal w, muladds := 0, nextTVar := w.nextTVar, bindings := w.literalBindings }

/-- The machine after at most `fuel` steps of the call `f args`, started on the heap `heap`. -/
def runOn (w : World) (heap : Heap) (fuel : Nat) (f : Val) (args : List Val) : State :=
  run fuel ((Around.none w).calling w heap f args)

/-- On the session's own heap, `runOn` is `callIn`. -/
theorem runOn_session {w : World} {heap : Heap} (h : initialHeap w = .ok heap) (fuel : Nat) (f : Val) (args : List Val) :
    (runOn w heap fuel f args).outcome = callIn w fuel f args := by
  simp only [callIn, callInWith, runCall, startState, h, runOn]; rfl

/-- A closed call also observes the numeric value of any pointer-derived integer. -/
theorem CallReturns.closed {w : World} {f : Val} {args : List Val} {heap heap' : Heap} {v : Val} (h : CallReturns w f args heap v heap') :
    ∃ enough, ∀ fuel, enough ≤ fuel →
      (runOn w heap fuel f args).outcome = observedReturn v ∧ (runOn w heap fuel f args).heap = heap' := by
  obtain ⟨n, hn⟩ := h (.none w)
  refine ⟨n + 1, fun fuel hf => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.le.dest hf
  have h₁ : run (n + 1) ((Around.none w).calling w heap f args) =
      { (Around.none w).returning w heap' v with control := .finished (observedReturn v) } := by
    rw [run_add, hn]; rfl
  unfold runOn
  rw [run_add, h₁, run_finished m _ (observedReturn v) rfl]
  exact ⟨rfl, rfl⟩

theorem CallReturns.closed_grown {w : World} {f : Val} {args : List Val} {heap : Heap} {v : Val} {P : Heap → Prop}
    (h : ∃ heap', CallReturns w f args heap v heap' ∧ P heap') :
    ∃ heap', (∃ enough, ∀ fuel, enough ≤ fuel →
      (runOn w heap fuel f args).outcome = observedReturn v ∧ (runOn w heap fuel f args).heap = heap') ∧ P heap' := by
  obtain ⟨heap', h₁, h₂⟩ := h
  exact ⟨heap', h₁.closed, h₂⟩

theorem CallReturns.closed_represented {w : World} {f : Val} {args : List Val} {heap : Heap} {P : Heap → Val → Prop}
    (h : ∃ heap' v, CallReturns w f args heap v heap' ∧ P heap' v) :
    ∃ heap' v, (∃ enough, ∀ fuel, enough ≤ fuel →
      (runOn w heap fuel f args).outcome = observedReturn v ∧ (runOn w heap fuel f args).heap = heap') ∧ P heap' v := by
  obtain ⟨heap', v, h₁, h₂⟩ := h
  exact ⟨heap', v, h₁.closed, h₂⟩

/-- Every object of `h` is also in `h'`, unchanged and at the same address. -/
def Heap.Extends (h h' : Heap) : Prop := ∀ (a : Nat) (o : HeapObject), h[a]? = some o → h'[a]? = some o

@[inherit_doc] scoped infix:50 " ⊑ " => Heap.Extends

namespace Heap.Extends

theorem refl (h : Heap) : h ⊑ h := fun _ _ => id
theorem trans {a b c : Heap} (h : a ⊑ b) (h' : b ⊑ c) : a ⊑ c := fun x o hx => h' x o (h x o hx)

theorem size {h h' : Heap} (e : h ⊑ h') : h.size ≤ h'.size := by
  rcases Nat.lt_or_ge h'.size h.size with hl | hl
  · have := e h'.size _ (Array.getElem?_eq_getElem hl)
    simp at this
  · exact hl

theorem push (h : Heap) (o : HeapObject) : h ⊑ h.push o := by
  intro a x hx
  have : a < h.size := (Array.getElem?_eq_some_iff.mp hx).1
  rw [Array.getElem?_push_lt this, ← hx, Array.getElem?_eq_getElem this]

theorem set {h : Heap} {h₀ : Heap} {b : Nat} (o : HeapObject) (e : h₀ ⊑ h) (hb : h₀.size ≤ b) : h₀ ⊑ h.set! b o := by
  intro a x hx
  have : a < h₀.size := (Array.getElem?_eq_some_iff.mp hx).1
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (by omega)]
  exact e a x hx

end Heap.Extends

/-! ## Julia's shared empty memories

A `GenericMemory` type has one shared instance of length 0. The runtime allocates it when it
is first needed and looks for it on the heap from then on, so what an allocation of length 0
does depends on the whole heap. -/

/-- A memory of length 0 of type `t` at address `a`. -/
def Import.emptyObject (w : World) (t : JType) (storage : ElementStorage) (zeroinit : Bool) (a : Nat) : HeapObject :=
  { ty := t, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress a))]
    memory := some { storage, zeroinit, length := 0, isInstance := true } }

/-- The shared empty memory of type `t`, as the runtime allocates it at address `a`. -/
def emptyMemory (w : World) (t : JType) (a : Nat) : Option HeapObject :=
  match memoryStorage w t with
  | .ok (storage, zeroinit) => some {
      ty := t, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress a))]
      memory := some { storage, zeroinit, length := 0, isInstance := true } }
  | _ => none

/-- Every shared empty memory on the heap is as the runtime allocates it. This excludes, for example,
an "empty" memory of length 3. `session_heap` proves it for a session's own heap, and allocations
keep it (`Heap.Grown.tidy`). -/
def Heap.Tidy (w : World) (heap : Heap) : Prop :=
  ∀ (a : Nat) (o : HeapObject) (m : MemoryData), heap[a]? = some o → o.memory = some m → m.isInstance = true →
    emptyMemory w o.ty a = some o

/-- The object is not a shared empty memory. -/
def HeapObject.ordinary (o : HeapObject) : Bool := match o.memory with | some m => !m.isInstance | none => true

/-- `h'` is `h` with more objects. -/
structure Heap.Grown (w : World) (h h' : Heap) : Prop where
  /-- Every object of `h` is also in `h'`, unchanged and at the same address. -/
  kept : h ⊑ h'
  tidy : h.Tidy w → h'.Tidy w

namespace Heap.Grown
variable {w : World} {a b c : Heap}

theorem refl (w : World) (h : Heap) : h.Grown w h := ⟨.refl h, id⟩
theorem trans (h : a.Grown w b) (h' : b.Grown w c) : a.Grown w c := ⟨h.kept.trans h'.kept, h'.tidy ∘ h.tidy⟩

theorem push (h : Heap) {o : HeapObject} (ho : o.ordinary = true) : h.Grown w (h.push o) := by
  refine ⟨.push _ _, fun ht a x m hx hm hi => ?_⟩
  rcases Nat.lt_or_ge a h.size with ha | ha
  · rw [Array.getElem?_push_lt ha] at hx
    exact ht a x m (by rw [Array.getElem?_eq_getElem ha]; exact hx) hm hi
  · have hlt := (Array.getElem?_eq_some_iff.mp hx).1
    rw [Array.size_push] at hlt
    have : a = h.size := by omega
    subst this
    rw [Array.getElem?_push_size] at hx
    cases hx
    simp [HeapObject.ordinary, hm, hi] at ho

end Heap.Grown

/-- The session's own heap is fine if it holds no shared empty memory: by evaluation. -/
def sessionFits (w : World) (n : Nat) : Bool :=
  match initialHeap w with
  | .ok heap => heap.toList.all (·.ordinary) && heap.size.ble n
  | _ => false

theorem session_heap {w : World} {n : Nat} (h : sessionFits w n = true) :
    ∃ heap, initialHeap w = .ok heap ∧ heap.Tidy w ∧ heap.size ≤ n := by
  unfold sessionFits at h
  split at h
  · rename_i heap hi
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨heap, hi, fun a o m ho hm hs => ?_, Nat.le_of_ble_eq_true h.2⟩
    have := h.1 o (Array.mem_toList_iff.mpr (Array.mem_of_getElem? ho))
    simp [HeapObject.ordinary, hm, hs] at this
  · cases h

/-- `h'` is `h` with changes only to the objects at the addresses `s`. -/
structure Heap.Changed (w : World) (h h' : Heap) (s : List Nat) : Prop where
  /-- Every other object is the same. -/
  kept : ∀ a, a ∉ s → h'[a]? = h[a]?
  size : h'.size = h.size
  tidy : h.Tidy w → h'.Tidy w

namespace Heap.Changed
variable {w : World} {a b c : Heap} {s : List Nat}

theorem refl (w : World) (h : Heap) (s : List Nat) : h.Changed w h s := ⟨fun _ _ => rfl, rfl, id⟩

/-- A write to one of the objects. -/
theorem write {x : Nat} (h : a.Changed w b s) (hx : x ∈ s) (others : ∀ y, y ≠ x → c[y]? = b[y]?)
    (tidy : b.Tidy w → c.Tidy w) (size : c.size = b.size) : a.Changed w c s :=
  ⟨fun y hy => (others y fun e => hy (e ▸ hx)).trans (h.kept y hy), size.trans h.size, tidy ∘ h.tidy⟩

/-- A call that changes some of the objects. -/
theorem call {s' : List Nat} (h : a.Changed w b s) (sub : ∀ y, y ∈ s' → y ∈ s) (h' : b.Changed w c s') : a.Changed w c s :=
  ⟨fun y hy => (h'.kept y fun e => hy (sub y e)).trans (h.kept y hy), h'.size.trans h.size, h'.tidy ∘ h.tidy⟩

end Heap.Changed

/-- `h'` is `h` with more objects, and with changes only to the objects at the addresses `s`. -/
structure Heap.Touched (w : World) (h h' : Heap) (s : List Nat) : Prop where
  /-- Every other object is the same. -/
  kept : ∀ a, a < h.size → a ∉ s → h'[a]? = h[a]?
  size : h.size ≤ h'.size
  tidy : h.Tidy w → h'.Tidy w

namespace Heap.Touched
variable {w : World} {a b c : Heap} {s t : List Nat}

theorem refl (w : World) (h : Heap) (s : List Nat) : h.Touched w h s := ⟨fun _ _ _ => rfl, Nat.le_refl _, id⟩

theorem of_changed (h : a.Changed w b s) : a.Touched w b s := ⟨fun x _ hx => h.kept x hx, Nat.le_of_eq h.size.symm, h.tidy⟩

theorem grow (h : a.Touched w b s) (e : b.Grown w c) : a.Touched w c s := by
  refine ⟨fun x hx hs => ?_, Nat.le_trans h.size e.kept.size, e.tidy ∘ h.tidy⟩
  have hb : b[x]? = some (b[x]'(Nat.lt_of_lt_of_le hx h.size)) := Array.getElem?_eq_getElem _
  rw [← h.kept x hx hs, hb]
  exact e.kept x _ hb

/-- A write to one of the objects or to a new one. -/
theorem write {x : Nat} (h : a.Touched w b s) (hx : x ∈ s ∨ a.size ≤ x) (others : ∀ y, y ≠ x → c[y]? = b[y]?)
    (tidy : b.Tidy w → c.Tidy w) (size : c.size = b.size) : a.Touched w c s := by
  refine ⟨fun y hy hs => ?_, size ▸ h.size, tidy ∘ h.tidy⟩
  have : y ≠ x := by
    rintro rfl
    rcases hx with hx | hx
    · exact hs hx
    · omega
  rw [others y this, h.kept y hy hs]

/-- A call that changes some of the objects or new ones. -/
theorem call (h : a.Touched w b s) (hs : ∀ x, x ∈ t → x ∈ s ∨ a.size ≤ x) (e : b.Touched w c t) : a.Touched w c s := by
  refine ⟨fun x hx hx' => ?_, Nat.le_trans h.size e.size, e.tidy ∘ h.tidy⟩
  rw [e.kept x (Nat.lt_of_lt_of_le hx h.size) (fun ht => (hs x ht).elim hx' (by omega)), h.kept x hx hx']

/-- After changes to objects that are newer than `h₀`, it is as if they had been made so. -/
theorem grown {h₀ : Heap} (e : h₀.Grown w b) (hs : ∀ x, x ∈ t → h₀.size ≤ x) (h : b.Touched w c t) : h₀.Grown w c := by
  refine ⟨fun x o hx => ?_, h.tidy ∘ e.tidy⟩
  have hlt := (Array.getElem?_eq_some_iff.mp hx).1
  have hb := e.kept x o hx
  rw [h.kept x (Array.getElem?_eq_some_iff.mp hb).1 (fun ht => by have := hs x ht; omega)]
  exact hb

theorem read {x : Nat} {o : HeapObject} (h : a.Touched w b s) (hx : x ∉ s) (hr : a[x]? = some o) : b[x]? = some o :=
  (h.kept x (Array.getElem?_eq_some_iff.mp hr).1 hx).trans hr

/-- The objects at `t` are not among the changed ones. -/
theorem apart (h : a.Touched w b s) (hd : ∀ x, x ∈ t → x ∉ s) (ht : ∀ x, x ∈ t → x < a.size) : ∀ x, x ∈ t → b[x]? = a[x]? :=
  fun x hx => h.kept x (ht x hx) (hd x hx)

end Heap.Touched

namespace Import

/-! Types without type variables are equal when Julia says so. -/

mutual
def plainType : JType → Bool
  | .dt _ ps => plainParams ps
  | _ => false
def plainParams : List TParam → Bool
  | [] => true
  | p :: ps => plainParam p && plainParams ps
def plainParam : TParam → Bool
  | .ty t => plainType t
  | .val v => plainVal v
def plainVal : Val → Bool
  | .sym _ => true
  | .module_ _ => true
  | .bits t _ _ => plainType t
  | .struct_ t vs => plainType t && plainVals vs
  | _ => false
def plainVals : List Val → Bool
  | [] => true
  | v :: vs => plainVal v && plainVals vs
end

private theorem both_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

mutual
theorem typeEgal_eq : ∀ (b a : JType) (names : Bool), plainType b = true → typeEgal [] a b names = true → a = b
  | .dt _ ps, a, names, hp, h => by
    cases a with
    | dt m qs =>
      obtain ⟨h₁, h₂⟩ := both_true h
      rw [eq_of_beq h₁, paramsEgal_eq ps qs names hp h₂]
    | unionAll v t => cases v; cases h
    | _ => cases h
  | .union _, _, _, hp, _ | .unionAll _ _, _, _, hp, _ | .var _, _, _, hp, _ | .bottom, _, _, hp, _
  | .vararg _ _, _, _, hp, _ => by cases hp
theorem paramsEgal_eq : ∀ (qs ps : List TParam) (names : Bool), plainParams qs = true → paramsEgal [] ps qs names = true → ps = qs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | q :: qs, p :: ps, names, hp, h => by
    obtain ⟨hp₁, hp₂⟩ := both_true hp
    obtain ⟨h₁, h₂⟩ := both_true h
    rw [paramEgal_eq q p names hp₁ h₁, paramsEgal_eq qs ps names hp₂ h₂]
theorem paramEgal_eq : ∀ (q p : TParam) (names : Bool), plainParam q = true → paramEgal [] p q names = true → p = q
  | .ty t, .ty s, names, hp, h => congrArg TParam.ty (typeEgal_eq t s names hp h)
  | .val v, .val u, _, hp, h => congrArg TParam.val (egal_eq v u hp h)
  | .ty _, .val _, _, _, h => by cases h
  | .val _, .ty _, _, _, h => by cases h
theorem egal_eq : ∀ (b a : Val), plainVal b = true → egal a b = true → a = b
  | .sym _, a, _, h => by
    cases a with
    | sym j => exact congrArg Val.sym (eq_of_beq h)
    | tvar v => cases v; cases h
    | _ => cases h
  | .module_ _, a, _, h => by
    cases a with
    | module_ j => exact congrArg Val.module_ (eq_of_beq h)
    | tvar v => cases v; cases h
    | _ => cases h
  | .bits t n x, a, hp, h => by
    cases a with
    | bits s m y =>
      obtain ⟨h, h₃⟩ := both_true h
      obtain ⟨h₁, h₂⟩ := both_true h
      cases eq_of_beq h₁
      rw [typeEgal_eq t s true hp h₂, BitVec.eq_of_toNat_eq (eq_of_beq h₃)]
    | tvar v => cases v; cases h
    | _ => cases h
  | .struct_ t vs, a, hp, h => by
    cases a with
    | struct_ s us =>
      obtain ⟨hp₁, hp₂⟩ := both_true hp
      obtain ⟨h₁, h₂⟩ := both_true h
      rw [typeEgal_eq t s true hp₁ h₁, valsEgal_eq vs us hp₂ h₂]
    | tvar v => cases v; cases h
    | _ => cases h
  | .obj _, _, hp, _ | .type_ _, _, hp, _ | .tvar _, _, hp, _ | .str _, _, hp, _ | .svec _, _, hp, _
  | .builtin _, _, hp, _ | .typeName _, _, hp, _ => by cases hp
theorem valsEgal_eq : ∀ (vs us : List Val), plainVals vs = true → valsEgal us vs = true → us = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, u :: us, hp, h => by
    obtain ⟨hp₁, hp₂⟩ := both_true hp
    obtain ⟨h₁, h₂⟩ := both_true h
    rw [egal_eq v u hp₁ h₁, valsEgal_eq vs us hp₂ h₂]
end

/-- Below 2^21 objects, a new object fits in the model's address space. -/
theorem address_fits {a : Nat} (h : a + 1 < 2 ^ 21) : ¬ memoryAddress a ≥ layoutBase := by
  have h₁ : (a + 1) * 2 ^ 41 < 2 ^ 21 * 2 ^ 41 := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos 41)
  rw [← Nat.pow_add] at h₁
  exact Nat.not_le.mpr h₁

theorem builtin_memorynew (w : World) (heap : Heap) (cfg : Config) (bindings : List (Nat × Nat)) (t n : Val) :
    builtin w heap cfg .memorynew [t, n] none bindings = (memoryNew w heap cfg t n).bind fun (v, h) => .ok (.value v h) := rfl

theorem memoryNew_zero {w : World} {heap : Heap} {cfg : Config} {n : Nat} {ps : List TParam} {info : DataTypeInfo}
    {storage : ElementStorage} {zeroinit : Bool} (hk : (n == w.wk.genericMemory) = true)
    (hi : typeInfo w (.dt n ps) = .ok info) (hh : info.hasInstance = true)
    (hs : memoryStorage w (.dt n ps) = .ok (storage, zeroinit)) (room : heap.size + 1 < 2 ^ 21) :
    memoryNew w heap cfg (.type_ (.dt n ps)) (.bits (.dt w.wk.int64 []) 64 0#64) =
      match heap.toList.findIdx? (fun o => (o.memory.map (·.isInstance)).getD false && typeEgal [] o.ty (.dt n ps)) with
      | some a => .ok (.obj a, heap)
      | none => .ok (.obj heap.size, heap.push {
          ty := .dt n ps, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress heap.size))]
          memory := some { storage, zeroinit, length := 0, isInstance := true } }) := by
  have int : (w.wk.int64 == w.wk.int64) = true := beq_self_eq_true _
  unfold memoryNew
  simp only [hk, int, hi, hh, hs, bind, Result.bind, pure, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [show ((0#64).toInt == 0) = true from rfl]
  simp only [ite_true, ite_eq_right (address_fits room)]
  rfl

theorem memoryNew_empty {w : World} {heap : Heap} {cfg : Config} {n : Nat} {ps : List TParam} {info : DataTypeInfo}
    {storage : ElementStorage} {zeroinit : Bool} (hk : (n == w.wk.genericMemory) = true)
    (hi : typeInfo w (.dt n ps) = .ok info) (hh : info.hasInstance = true)
    (hs : memoryStorage w (.dt n ps) = .ok (storage, zeroinit)) (hp : plainType (.dt n ps) = true)
    (tidy : heap.Tidy w) (room : heap.size + 1 < 2 ^ 21) :
    ∃ heap' a, (∀ bindings, builtin w heap cfg .memorynew [.type_ (.dt n ps), .bits (.dt w.wk.int64 []) 64 0#64] none bindings =
        .ok (.value (.obj a) heap')) ∧
      heap.Grown w heap' ∧ heap'.size ≤ heap.size + 1 ∧
      heap'[a]? = some { ty := .dt n ps, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress a))]
                         memory := some { storage, zeroinit, length := 0, isInstance := true } } := by
  have empty (a : Nat) : emptyMemory w (.dt n ps) a = some
      { ty := .dt n ps, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress a))]
        memory := some { storage, zeroinit, length := 0, isInstance := true } } := by unfold emptyMemory; rw [hs]
  simp only [builtin_memorynew, memoryNew_zero hk hi hh hs room]
  cases hf : heap.toList.findIdx? (fun o => (o.memory.map (·.isInstance)).getD false && typeEgal [] o.ty (.dt n ps)) with
  | some a =>
    refine ⟨heap, a, fun _ => rfl, .refl w heap, Nat.le_succ _, ?_⟩
    obtain ⟨ha, hq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    obtain ⟨hm, ht⟩ := both_true hq
    have hget : heap[a]? = some heap.toList[a] := by
      rw [← Array.getElem?_toList, List.getElem?_eq_getElem ha]
    have ht := typeEgal_eq _ _ _ hp ht
    generalize heap.toList[a] = o at hget hm ht
    cases hmem : o.memory with
    | none => rw [hmem] at hm; cases hm
    | some m =>
      rw [hmem] at hm
      have := tidy a o m hget hmem hm
      rw [ht, empty] at this
      rw [hget, ← this]
  | none =>
    refine ⟨_, heap.size, fun _ => rfl, ⟨.push _ _, fun ht a x m hx hm hi' => ?_⟩, by rw [Array.size_push]; exact Nat.le_refl _, Array.getElem?_push_size⟩
    rcases Nat.lt_or_ge a heap.size with ha | ha
    · rw [Array.getElem?_push_lt ha] at hx
      exact ht a x m (by rw [Array.getElem?_eq_getElem ha]; exact hx) hm hi'
    · have hlt := (Array.getElem?_eq_some_iff.mp hx).1
      rw [Array.size_push] at hlt
      cases Nat.le_antisymm (Nat.le_of_lt_succ hlt) ha
      rw [Array.getElem?_push_size] at hx
      cases hx
      exact empty _

/-- A state as a function of what is around the call, component by component. -/
abbrev Open := List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → State

/-- The machine when a call ended with the value or the exception `r`. -/
def ended (w : World) (cfg : Config) (r : Except Val Val) (heap : Heap) : Open := fun rest exceptions scope muladds nextTVar bindings =>
  match r with
  | .ok v => ⟨w, cfg, heap, rest, exceptions, scope, .returning v, muladds, nextTVar, bindings⟩
  | .error e => ⟨w, cfg, heap, rest, e :: exceptions, scope, .unwinding e, muladds, nextTVar, bindings⟩

/-- From `S` the machine gets back to what is around the call, with a result and a heap that satisfy `Q`. -/
def Ends (w : World) (cfg : Config) (S : Open) (Q : Except Val Val → Heap → Prop) : Prop :=
  ∃ r heap, Q r heap ∧ ∀ rest exceptions scope muladds nextTVar bindings,
    ∃ n, run n (S rest exceptions scope muladds nextTVar bindings) = ended w cfg r heap rest exceptions scope muladds nextTVar bindings

namespace Ends
variable {w : World} {cfg : Config} {S S' : Open} {Q : Except Val Val → Heap → Prop}

theorem done {r : Except Val Val} {heap : Heap} (h : Q r heap) : Ends w cfg (ended w cfg r heap) Q :=
  ⟨r, heap, h, fun _ _ _ _ _ _ => ⟨0, rfl⟩⟩

theorem step (h : ∀ a b c d e f, run 1 (S a b c d e f) = S' a b c d e f) (h' : Ends w cfg S' Q) : Ends w cfg S Q := by
  obtain ⟨r, heap, hq, hr⟩ := h'
  refine ⟨r, heap, hq, fun a b c d e f => ?_⟩
  obtain ⟨n, hn⟩ := hr a b c d e f
  exact ⟨1 + n, by rw [run_add, h, hn]⟩

theorem at_ (h : ∀ a b c d e f, S a b c d e f = S' a b c d e f) (h' : Ends w cfg S' Q) : Ends w cfg S Q := by
  rwa [show S = S' from funext fun a => funext fun b => funext fun c => funext fun d => funext fun e => funext fun f => h a b c d e f]

theorem split {α : Type} {P : α → Except Val Val → Heap → Prop} {q q' : Prop} [Decidable q'] {x y : α} (hq : q ↔ q')
    (h₁ : q → Ends w cfg S (P x)) (h₂ : ¬q → Ends w cfg S (P y)) : Ends w cfg S (P (if q' then x else y)) := by
  by_cases h : q
  · rw [ite_eq_left (hq.mp h)]; exact h₁ h
  · rw [ite_eq_right ((not_congr hq).mp h)]; exact h₂ h

/-- Use what is known about a call: `callee`, with other frames around it. -/
theorem call {heap : Heap} {f : Val} {args : List Val} {P : Except Val Val → Heap → Prop}
    {F : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Frame}
    {E : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Val}
    (callee : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) P)
    (next : ∀ r heap', P r heap' → Ends w cfg (fun a b c d e g => ended w cfg r heap' (F a b c d e g) (E a b c d e g) c d e g) Q) :
    Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, F a b c d e g, E a b c d e g, c, .call f args, d, e, g⟩) Q := by
  obtain ⟨r, heap', hp, hr⟩ := callee
  obtain ⟨r', heap'', hq, hr'⟩ := next r heap' hp
  refine ⟨r', heap'', hq, fun a b c d e g => ?_⟩
  obtain ⟨n, hn⟩ := hr (F a b c d e g) (E a b c d e g) c d e g
  obtain ⟨m, hm⟩ := hr' a b c d e g
  exact ⟨n + m, by rw [run_add, hn, hm]⟩

theorem mono {Q' : Except Val Val → Heap → Prop} (h : Ends w cfg S Q) (hq : ∀ r heap, Q r heap → Q' r heap) : Ends w cfg S Q' := by
  obtain ⟨r, heap, h₁, h₂⟩ := h
  exact ⟨r, heap, hq _ _ h₁, h₂⟩

/-- What `S'` has in addition to `S`, SSA values of earlier passes of a loop, does not matter. -/
theorem extra (h : Ends w cfg S Q) (more : ∀ a b c d e f, StateAbove a (S a b c d e f) (S' a b c d e f)) : Ends w cfg S' Q := by
  obtain ⟨r, heap, hq, hr⟩ := h
  refine ⟨r, heap, hq, fun a b c d e f => ?_⟩
  obtain ⟨n, hn⟩ := hr a b c d e f
  have back : run n (S' a b c d e f) = run n (S a b c d e f) := by
    refine run_back ?_ ?_ <;> rw [hn]
    · cases r <;> exact more a b c d e f
    · intro o ho; cases r <;> cases ho
  exact ⟨n, back.trans hn⟩

/-- Two ways to the same end. -/
theorem both {q : Prop} (h₁ : q → Ends w cfg S Q) (h₂ : ¬q → Ends w cfg S Q) : Ends w cfg S Q := (Classical.em q).elim h₁ h₂

end Ends

/-! ## Splatting

A pointer into an array's memory is a multiple of `2 ^ 41` plus an offset. The kernel cannot evaluate
that for an unknown address, so what reading an empty array does is proved here. -/

private theorem offset_zero (x size : Nat) (h : x < 2 ^ 64) : ((BitVec.ofNat 64 (x + size * 0)).toNat - x) / size = 0 := by
  rw [Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.sub_self, Nat.zero_div]

private theorem address_lt {a : Nat} (h : a + 1 < 2 ^ 21) : memoryAddress a < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_of_not_le (address_fits h)) (Nat.pow_le_pow_right (Nat.zero_lt_two) (by decide : 62 ≤ 64))

theorem refIndex_start (md : MemoryData) {a : Nat} (hs : md.storage.byIndex = false) (ho : md.owner = none) (room : a + 1 < 2 ^ 21) :
    refIndex md a (BitVec.ofNat 64 (refPointer md a 0)).toNat = 0 := by
  unfold refIndex refPointer MemoryData.layout
  rw [ho]
  match h : md.storage, hs with
  | .inline (n+1) _, _ => exact offset_zero _ _ (address_lt room)
  | .boxed, _ => exact offset_zero _ _ (address_lt room)

theorem splat_empty {w : World} {heap : Heap} {cfg : Config} {p n r g a kind : Nat} {ps rs qs : List TParam} {elem pt it tt : JType}
    {fields : Array (Option Val)} {md : MemoryData}
    (harray : heap[p]? = some ⟨.dt n ps, #[some (.struct_ (.dt r rs) [.bits pt 64 (BitVec.ofNat 64 (refPointer md a 0)), .obj a]),
      some (.struct_ tt [.bits it 64 0#64])], none, []⟩)
    (hmemory : heap[a]? = some ⟨.dt g qs, fields, some md, []⟩)
    (hn : (n == w.wk.genericMemory) = false) (hn' : (n == w.wk.array) = true) (hr : (r != w.wk.genericMemoryRef) = false)
    (hparts : memoryParts w (.dt g qs) = .ok (kind, elem)) (hkind : (w.symbols[kind]? != some "not_atomic") = false)
    (hs : md.storage.byIndex = false) (ho : md.owner = none) (hl : md.length = 0) (room : a + 1 < 2 ^ 21) :
    splatDirect w heap cfg (.obj p) = .ok (some []) := by
  have hobj : memoryObject heap a = some (⟨.dt g qs, fields, some md, []⟩, md) := by
    unfold memoryObject; rw [hmemory]; simp only [Option.bind_some, ho]
  have hread : memoryElements w heap cfg a 0 0 = .ok [] := by
    unfold memoryElements; rw [hobj]
    simp only [bind, Result.bind, hparts, hkind, hl, ite_false, Nat.add_zero, Nat.lt_irrefl, gt_iff_lt]
    rfl
  have htarget : refTarget w heap "_apply_iterate" (.struct_ (.dt r rs) [.bits pt 64 (BitVec.ofNat 64 (refPointer md a 0)), .obj a]) =
      .ok (.dt r rs, a, md, 0) := by
    unfold refTarget
    simp only [hr, Bool.false_eq_true, ite_false, hobj]
    rw [refIndex_start md hs ho room]
  unfold splatDirect
  simp only [harray, hn, hn', Bool.false_eq_true, ite_false, ite_true]
  have hf₀ : HeapObject.field ⟨.dt n ps, #[some (.struct_ (.dt r rs) [.bits pt 64 (BitVec.ofNat 64 (refPointer md a 0)), .obj a]),
      some (.struct_ tt [.bits it 64 0#64])], none, []⟩ 0 = .ok (some (.struct_ (.dt r rs) [.bits pt 64 (BitVec.ofNat 64 (refPointer md a 0)), .obj a])) := rfl
  have hf₁ : HeapObject.field ⟨.dt n ps, #[some (.struct_ (.dt r rs) [.bits pt 64 (BitVec.ofNat 64 (refPointer md a 0)), .obj a]),
      some (.struct_ tt [.bits it 64 0#64])], none, []⟩ 1 = .ok (some (.struct_ tt [.bits it 64 0#64])) := rfl
  have hlen : ([Val.bits it 64 0#64].foldl (fun acc d => acc * (asNat d).getD 0) 1) = 0 := by
    show 1 * (0#64).toNat = 0
    rfl
  simp only [hf₀, hf₁, bind, Result.bind, htarget, hlen, hread]
  rfl

theorem splitApply_cons {w : World} {heap : Heap} {cfg : Config} {a : Val} {as xs ys : List Val}
    (h : splatDirect w heap cfg a = .ok (some xs)) (h' : splitApply w heap cfg as = .ok (ys, none)) :
    splitApply w heap cfg (a :: as) = .ok (xs ++ ys, none) := by
  unfold splitApply; simp only [h, h', bind, Result.bind]; rfl

/-- `f(args...)` when each argument is a tuple or an array. -/
theorem step_apply {w cfg heap frames exceptions scope iterate f args xs muladds nextTVar bindings}
    (h : splitApply w heap cfg args = .ok (xs, none)) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin ._apply_iterate) (iterate :: f :: args), muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .call f xs, muladds, nextTVar, bindings⟩ := by
  simp only [run, step, h]

/-! ## Results

A result type `α` comes with a relation `E : Heap → Val → α → Prop`: on that heap, that value
stands for `x : α`. -/

def IsPrim (w : World) {α : Type} [JuliaPrim α] (_ : Heap) (v : Val) (x : α) : Prop := JuliaPrim.represents w x v
def IsVal (_ : Heap) (v : Val) (x : Val) : Prop := v = x
def IsNothing (w : World) (_ : Heap) (v : Val) (_ : Unit) : Prop := v = nothingVal w

/-- The call returns `nothing`, and its argument `a` now stands for `x`. -/
def IsUpdate (w : World) {α : Type} (Owns : Heap → Val → α → List Nat → Prop) (a : Val) (s : List Nat) (heap : Heap) (v : Val) (x : α) : Prop :=
  v = nothingVal w ∧ Owns heap a x s

/-- The argument `a`, whose objects were at the addresses `s`, now stands for `x`. Its objects are some of these and of
those that are newer than the first `n` ones. -/
def Stands {α : Type} (Owns : Heap → Val → α → List Nat → Prop) (a : Val) (s : List Nat) (n : Nat) (heap : Heap) (x : α) : Prop :=
  ∃ s', (∀ y, y ∈ s' → y ∈ s ∨ n ≤ y) ∧ Owns heap a x s'

/-- The call returns `r`, and its argument `a` now stands for `x`. -/
def IsChanged {α : Type} (Owns : Heap → Val → α → List Nat → Prop) (r a : Val) (s : List Nat) (n : Nat) (heap : Heap) (v : Val) (x : α) : Prop :=
  v = r ∧ Stands Owns a s n heap x

/-- The call returns something that stands for `x.1`, and its argument `a` now stands for `x.2`. -/
def IsChange {α β : Type} (E : Heap → Val → α → Prop) (Owns : Heap → Val → β → List Nat → Prop) (a : Val) (s : List Nat) (n : Nat)
    (heap : Heap) (v : Val) (x : α × β) : Prop :=
  E heap v x.1 ∧ Stands Owns a s n heap x.2

/-- The call returns something that stands for `x`; `H heap'` holds for the heap it leaves. -/
def Gives {α : Type} (H : Heap → Prop) (E : Heap → Val → α → Prop) (x : α) (r : Except Val Val) (heap' : Heap) : Prop :=
  H heap' ∧ ∃ v, r = .ok v ∧ E heap' v x

/-- The same for a call that can throw. -/
def GivesOrThrows {α : Type} (w : World) (H : Heap → Prop) (E : Heap → Val → α → Prop) (x : Except JuliaError α)
    (r : Except Val Val) (heap' : Heap) : Prop :=
  H heap' ∧ match x with
    | .ok x => ∃ v, r = .ok v ∧ E heap' v x
    | .error e => ∃ x, r = .error x ∧ typeNameOf w x = some e.typeName

namespace Gives
variable {α : Type} {w : World} {H : Heap → Prop} {E : Heap → Val → α → Prop} {x : α} {heap : Heap} {P : Except Val Val → Prop}

theorem ok {v : Val} (hh : H heap) (h : E heap v x) : Gives H E x (.ok v) heap := ⟨hh, v, rfl, h⟩
theorem ok' {v : Val} (hh : H heap) (h : E heap v x) : GivesOrThrows w H E (.ok x) (.ok v) heap := ⟨hh, v, rfl, h⟩
theorem error {e : JuliaError} {v : Val} (hh : H heap) (h : typeNameOf w v = some e.typeName) :
    GivesOrThrows w H E (.error e) (.error v) heap := ⟨hh, v, rfl, h⟩

theorem next {C : Except Val Val → Heap → Prop} (h : ∀ heap', H heap' → ∀ v, E heap' v x → C (.ok v) heap') :
    ∀ r heap', Gives H E x r heap' → C r heap' := by
  rintro _ heap' ⟨hh, v, rfl, hv⟩; exact h heap' hh v hv
theorem next_ok {C : Except Val Val → Heap → Prop} {z : Except JuliaError α} (hz : z = .ok x)
    (h : ∀ heap', H heap' → ∀ v, E heap' v x → C (.ok v) heap') : ∀ r heap', GivesOrThrows w H E z r heap' → C r heap' := by
  subst hz; rintro _ heap' ⟨hh, v, rfl, hv⟩; exact h heap' hh v hv
theorem next_error {C : Except Val Val → Heap → Prop} {z : Except JuliaError α} {e : JuliaError} (hz : z = .error e)
    (h : ∀ heap', H heap' → ∀ v, typeNameOf w v = some e.typeName → C (.error v) heap') :
    ∀ r heap', GivesOrThrows w H E z r heap' → C r heap' := by
  subst hz; rintro _ heap' ⟨hh, v, rfl, hv⟩; exact h heap' hh v hv

end Gives

section
variable (w : World) (cfg : Config) (Q : Except Val Val → Heap → Prop) (α : Type) (H : Heap → Prop) (E : Heap → Val → α → Prop) (heap : Heap)
  (f : Val) (args : List Val) (F : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Frame)
  (X : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Val)

/-- Go on after a call that returned. -/
theorem call_ok (x : α)
    (callee : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (Gives H E x))
    (next : ∀ heap', H heap' → ∀ v, E heap' v x →
      Ends w cfg (fun a b c d e g => ⟨w, cfg, heap', F a b c d e g, X a b c d e g, c, .returning v, d, e, g⟩) Q) :
    Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, F a b c d e g, X a b c d e g, c, .call f args, d, e, g⟩) Q :=
  callee.call (Gives.next next)

theorem call_ok' (z : Except JuliaError α) (x : α) (hz : z = .ok x)
    (callee : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (GivesOrThrows w H E z))
    (next : ∀ heap', H heap' → ∀ v, E heap' v x →
      Ends w cfg (fun a b c d e g => ⟨w, cfg, heap', F a b c d e g, X a b c d e g, c, .returning v, d, e, g⟩) Q) :
    Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, F a b c d e g, X a b c d e g, c, .call f args, d, e, g⟩) Q :=
  callee.call (Gives.next_ok hz next)

/-- Go on after a loop that returned from its method: `callee` says what its state `S` gives. -/
theorem loop_ok {w : World} {cfg : Config} {S : Open} {Q : Except Val Val → Heap → Prop} {α : Type} {H : Heap → Prop}
    {E : Heap → Val → α → Prop} (x : α) (callee : Ends w cfg S (Gives H E x))
    (next : ∀ heap', H heap' → ∀ v, E heap' v x →
      Ends w cfg (fun a b c d e g => ⟨w, cfg, heap', a, b, c, .returning v, d, e, g⟩) Q) :
    Ends w cfg S Q := by
  obtain ⟨r, heap', ⟨hh, v, rfl, hv⟩, hr⟩ := callee
  obtain ⟨r', heap'', hq, hr'⟩ := next heap' hh v hv
  refine ⟨r', heap'', hq, fun a b c d e g => ?_⟩
  obtain ⟨n, hn⟩ := hr a b c d e g
  obtain ⟨m, hm⟩ := hr' a b c d e g
  exact ⟨n + m, by rw [run_add, hn]; exact hm⟩

/-- Go on after a call that threw. -/
theorem call_error (z : Except JuliaError α) (e : JuliaError) (hz : z = .error e)
    (callee : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (GivesOrThrows w H E z))
    (next : ∀ heap', H heap' → ∀ v, typeNameOf w v = some e.typeName →
      Ends w cfg (fun a b c d e g => ⟨w, cfg, heap', F a b c d e g, v :: X a b c d e g, c, .unwinding v, d, e, g⟩) Q) :
    Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, F a b c d e g, X a b c d e g, c, .call f args, d, e, g⟩) Q :=
  callee.call (Gives.next_error hz next)

end

/-- For a heap that did not change and a value that is known, `next` needs no new variables. -/
theorem same_heap {heap : Heap} {C : Heap → Prop} (h : C heap) : ∀ heap', heap' = heap → C heap' := by rintro _ rfl; exact h
theorem same_val {v : Val} {C : Val → Prop} (h : C v) : ∀ v', v' = v → C v' := by rintro _ rfl; exact h

theorem same_float64 {w : World} {x : Float} {C : Val → Prop}
    (h : ∀ b : BitVec 64, read64 b = x → C (.bits (.dt w.wk.float64 []) 64 b)) :
    ∀ v, JuliaPrim.represents w x v → C v :=
  fun v hv => allFloat64 w (fun y v => y = x → C v) h x v hv rfl

theorem same_float32 {w : World} {x : Float32} {C : Val → Prop}
    (h : ∀ b : BitVec 32, read32 b = x → C (.bits (.dt w.wk.float32 []) 32 b)) :
    ∀ v, JuliaPrim.represents w x v → C v :=
  fun v hv => allFloat32 w (fun y v => y = x → C v) h x v hv rfl

theorem same_update {w : World} {α : Type} {Owns : Heap → Val → α → List Nat → Prop} {a : Val} {s : List Nat} {heap : Heap} {x : α}
    {C : Val → Prop} (h : Owns heap a x s → C (nothingVal w)) : ∀ v, IsUpdate w Owns a s heap v x → C v := by
  rintro _ ⟨rfl, ho⟩; exact h ho

theorem same_changed {α : Type} {Owns : Heap → Val → α → List Nat → Prop} {r a : Val} {s : List Nat} {n : Nat} {heap : Heap} {x : α}
    {C : Val → Prop} (h : ∀ s', (∀ y, y ∈ s' → y ∈ s ∨ n ≤ y) → Owns heap a x s' → C r) : ∀ v, IsChanged Owns r a s n heap v x → C v := by
  rintro _ ⟨rfl, s', hs, ho⟩; exact h s' hs ho

theorem same_change {α β : Type} {E : Heap → Val → α → Prop} {Owns : Heap → Val → β → List Nat → Prop} {a : Val} {s : List Nat} {n : Nat}
    {heap : Heap} {x : α × β} {C : Val → Prop}
    (h : ∀ s', (∀ y, y ∈ s' → y ∈ s ∨ n ≤ y) → Owns heap a x.2 s' → ∀ v, E heap v x.1 → C v) : ∀ v, IsChange E Owns a s n heap v x → C v := by
  rintro v ⟨hv, s', hs, ho⟩; exact h s' hs ho v hv

/-! ## Changes to the heap -/

theorem lt_size {heap : Heap} {a : Nat} {o : HeapObject} (h : heap[a]? = some o) : a < heap.size :=
  (Array.getElem?_eq_some_iff.mp h).1

/-- More objects leave those at `s` as they are. -/
theorem grown_apart {h h' : Heap} {s : List Nat} (e : h ⊑ h') (hs : ∀ x, x ∈ s → x < h.size) : ∀ x, x ∈ s → h'[x]? = h[x]? := by
  intro x hx
  have hb : h[x]? = some (h[x]'(hs x hx)) := Array.getElem?_eq_getElem _
  rw [hb]; exact e x _ hb

/-- After an allocation, forget how the heap was built. -/
theorem allocated {w : World} {heap : Heap} {o : HeapObject} {C : Heap → Nat → Prop} (ho : o.ordinary = true)
    (h : ∀ heap' b, heap'[b]? = some o → heap.Grown w heap' → heap.size = b → heap'.size = heap.size + 1 → C heap' b) :
    C (heap.push o) heap.size :=
  h _ _ (by simp) (.push _ ho) rfl (by simp)

/-- After a write, forget how the heap was built. -/
theorem written {w : World} {heap : Heap} {b : Nat} {o o' : HeapObject} {C : Heap → Prop} (hb : heap[b]? = some o) (ho : o'.ordinary = true)
    (h : ∀ heap', heap'[b]? = some o' → (∀ a, a ≠ b → heap'[a]? = heap[a]?) → (heap.Tidy w → heap'.Tidy w) →
      heap'.size = heap.size → C heap') : C (heap.set! b o') := by
  have same : (heap.set! b o')[b]? = some o' := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (lt_size hb)]
  have others : ∀ a, a ≠ b → (heap.set! b o')[a]? = heap[a]? := fun a ha => by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm ha)]
  refine h _ same others ?_ (by simp)
  intro ht a x m hx hm hi
  by_cases hab : a = b
  · subst hab; rw [same] at hx; cases hx
    simp [HeapObject.ordinary, hm, hi] at ho
  · exact ht a x m (by rw [← others a hab]; exact hx) hm hi

theorem grown_written {w : World} {h₀ heap heap' : Heap} {b : Nat} (e : h₀.Grown w heap) (hb : h₀.size ≤ b)
    (h : ∀ a, a ≠ b → heap'[a]? = heap[a]?) (ht : heap.Tidy w → heap'.Tidy w) : h₀.Grown w heap' := by
  refine ⟨fun a o ha => ?_, ht ∘ e.tidy⟩
  have := lt_size ha
  rw [h a (by omega)]; exact e.kept a o ha

/-- An allocation of length 0: on any tidy heap, the shared empty memory is there or is made. -/
theorem Ends.emptyMemory {w : World} {cfg : Config} {Q : Except Val Val → Heap → Prop} {heap : Heap} {n : Nat} {ps : List TParam} {info : DataTypeInfo}
    {storage : ElementStorage} {zeroinit : Bool}
    {F : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Frame}
    {X : List Frame → List Val → Val → Nat → Nat → List (Nat × Nat) → List Val}
    (hk : (n == w.wk.genericMemory) = true) (hi : typeInfo w (.dt n ps) = .ok info) (hh : info.hasInstance = true)
    (hs : memoryStorage w (.dt n ps) = .ok (storage, zeroinit)) (hp : plainType (.dt n ps) = true)
    (tidy : heap.Tidy w) (room : heap.size + 1 < 2 ^ 21)
    (next : ∀ heap' a, heap.Grown w heap' → heap'.size ≤ heap.size + 1 →
      heap'[a]? = some { ty := .dt n ps, fields := #[some (intVal w 0), some (ptrVal w (memoryAddress a))]
                         memory := some { storage, zeroinit, length := 0, isInstance := true } } →
      Ends w cfg (fun a' b c d e g => ⟨w, cfg, heap', F a' b c d e g, X a' b c d e g, c, .returning (.obj a), d, e, g⟩) Q) :
    Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, F a b c d e g, X a b c d e g, c,
      .call (.builtin .memorynew) [.type_ (.dt n ps), .bits (.dt w.wk.int64 []) 64 0#64], d, e, g⟩) Q := by
  obtain ⟨heap', a, h, grown, size, get⟩ := memoryNew_empty (cfg := cfg) hk hi hh hs hp tidy room
  exact .step (fun _ _ _ _ _ _ => step_value rfl (h _)) (next heap' a grown size get)

theorem kept_written {heap heap' : Heap} {a b : Nat} {o : HeapObject} (h : ∀ a, a ≠ b → heap'[a]? = heap[a]?)
    (ha : heap[a]? = some o) (hab : a ≠ b) : heap'[a]? = some o := by rw [h a hab]; exact ha

/-- A write elsewhere leaves the objects at `s` alone. -/
theorem apart_write {heap heap' : Heap} {b : Nat} {s : List Nat} (h : ∀ a, a ≠ b → heap'[a]? = heap[a]?) (hb : b ∉ s) :
    ∀ x, x ∈ s → heap'[x]? = heap[x]? := fun x hx => h x fun e => hb (e ▸ hx)

/-- A call that changes other objects leaves the objects at `s` alone. -/
theorem apart_call {w : World} {heap heap' : Heap} {s s' : List Nat} (h : heap.Changed w heap' s') (hd : ∀ x, x ∈ s → x ∉ s') :
    ∀ x, x ∈ s → heap'[x]? = heap[x]? := fun x hx => h.kept x (hd x hx)

theorem kept_call {w : World} {heap heap' : Heap} {s : List Nat} {a : Nat} {o : HeapObject} (h : heap.Changed w heap' s) (ha : a ∉ s)
    (hr : heap[a]? = some o) : heap'[a]? = some o := (h.kept a ha).trans hr

/-! ## Theorems for the user -/

/-- Integer and Boolean results have just one encoding. -/
theorem returns_of {w : World} {f : Val} {args : List Val} {heap : Heap} {out : Val}
    (h : ∃ heap' v, CallReturns w f args heap v heap' ∧ heap' = heap ∧ v = out) :
    CallReturns w f args heap out heap := by
  obtain ⟨_, _, hr, rfl, rfl⟩ := h
  exact hr

theorem returns_grown_of {w : World} {f : Val} {args : List Val} {heap : Heap} {out : Val} {H : Heap → Prop}
    (h : ∃ heap' v, CallReturns w f args heap v heap' ∧ H heap' ∧ v = out) :
    ∃ heap', CallReturns w f args heap out heap' ∧ H heap' := by
  obtain ⟨heap', _, hr, hh, rfl⟩ := h
  exact ⟨heap', hr, hh⟩

theorem returns_represented_of {w : World} {cfg : Config} {f : Val} {args : List Val} {heap : Heap} {α : Type} [JuliaPrim α] {x : α} {H : Heap → Prop}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (Gives H (IsPrim w) x)) :
    ∃ heap' v, CallReturns w f args heap v heap' cfg ∧ H heap' ∧ JuliaPrim.represents w x v := by
  obtain ⟨_, heap', ⟨hh, v, rfl, hv⟩, hr⟩ := h
  exact ⟨heap', v, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings, hh, hv⟩

theorem returns_nothing_of {w : World} {cfg : Config} {f : Val} {args : List Val} {heap : Heap} {x : Unit}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (Gives (· = heap) (IsNothing w) x)) :
    CallReturns w f args heap (nothingVal w) heap cfg := by
  obtain ⟨_, _, ⟨rfl, _, rfl, rfl⟩, hr⟩ := h
  exact fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings

theorem returns_update_of {w : World} {cfg : Config} {f : Val} {args : List Val} {heap : Heap} {α : Type} {Owns : Heap → Val → α → List Nat → Prop}
    {a : Val} {s : List Nat} {x : α} {H : Heap → Prop}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (Gives H (IsUpdate w Owns a s) x)) :
    ∃ heap', CallReturns w f args heap (nothingVal w) heap' cfg ∧ H heap' ∧ Owns heap' a x s := by
  obtain ⟨_, heap', ⟨hh, _, rfl, rfl, ho⟩, hr⟩ := h
  exact ⟨heap', fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings, hh, ho⟩

theorem returns_object_of {w : World} {cfg : Config} {f : Val} {args : List Val} {heap : Heap} {α : Type} {At : Heap → Val → α → Prop} {x : α} {H : Heap → Prop}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (Gives H At x)) :
    ∃ heap' v, CallReturns w f args heap v heap' cfg ∧ H heap' ∧ At heap' v x := by
  obtain ⟨_, heap', ⟨hh, v, rfl, hv⟩, hr⟩ := h
  exact ⟨heap', v, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings, hh, hv⟩

end Import
end J2L
