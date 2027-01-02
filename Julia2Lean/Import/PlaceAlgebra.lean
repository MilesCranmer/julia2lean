import Julia2Lean.Import.PlaceDefs

/-!
# Moving addresses twice

Moving by any two address maps in turn agrees with moving by their composition.
Neither map needs to be injective for these equations or for preserving extra SSA values.
-/

namespace J2L

namespace IdMap

variable {α β γ : Type}

@[simp] theorem map_id (t : IdMap α) : t.map id = t := by
  induction t <;> simp [map, *]

@[simp] theorem map_prod_eta (t : IdMap (α × β)) : t.map (fun x => (x.1, x.2)) = t := map_id t

@[simp] theorem map_map (f : α → β) (g : β → γ) (t : IdMap α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t <;> simp [map, *]

@[simp] theorem map_get? (f : α → β) (t : IdMap α) (k : Nat) :
    (t.map f).get? k = (t.get? k).map f := by
  induction t generalizing k with
  | empty => rfl
  | node _ _ _ ih₀ ih₁ => simp only [map, get?]; split <;> simp [ih₀, ih₁]

@[simp] theorem getElem?_map (f : α → β) (t : IdMap α) (k : Nat) :
    (t.map f)[k]? = (t[k]?).map f := map_get? f t k

private theorem map_setBits (f : α → β) (n : Nat) (t : IdMap α) (k : Nat) (v : Option α) :
    (setBits n t k v).map f = setBits n (t.map f) k (v.map f) := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases t <;> simp only [setBits, map] <;> split <;> simp [map, ih]

@[simp] theorem map_set (f : α → β) (t : IdMap α) (k : Nat) (v : Option α) :
    (t.set k v).map f = (t.map f).set k (v.map f) := map_setBits f _ t k v

@[simp] theorem map_insert (f : α → β) (t : IdMap α) (k : Nat) (v : α) :
    (t.insert k v).map f = (t.map f).insert k (f v) := map_set f t k (some v)

@[simp] theorem map_ofList (f : α → β) (xs : List α) :
    (ofList xs).map f = ofList (xs.map f) := by
  unfold ofList
  rw [List.foldl_map]
  exact congrArg Prod.fst (List.foldl_hom (fun p : IdMap α × Nat => (p.1.map f, p.2))
    (l := xs) (init := (.empty, 0))
    (g₁ := fun (m, i) x => (m.insert i x, i + 1))
    (g₂ := fun (m, i) x => (m.insert i (f x), i + 1))
    (by intros; simp)).symm

end IdMap

@[simp] theorem Allocation.move_id (a : Allocation) : a.move id = a := by cases a <;> rfl

@[simp] theorem Allocation.move_move (f g : Nat → Nat) (a : Allocation) :
    (a.move f).move g = a.move (g ∘ f) := by cases a <;> rfl

@[simp] theorem Val.move_id (v : Val) : v.move id = v := by
  induction v using Val.move.induct (motive_2 := fun xs => Val.moveList id xs = xs) <;>
    simp_all [Val.move, Val.moveList, -Val.moveList_eq_map]

@[simp] theorem Val.move_move (f g : Nat → Nat) (v : Val) :
    (v.move f).move g = v.move (g ∘ f) := by
  induction v using Val.move.induct
      (motive_2 := fun xs => Val.moveList g (Val.moveList f xs) = Val.moveList (g ∘ f) xs) <;>
    simp_all [Val.move, Val.moveList, -Val.moveList_eq_map]

@[simp] theorem Val.move_id_fun : Val.move id = id := funext Val.move_id

@[simp] theorem Val.moveList_id (xs : List Val) : Val.moveList id xs = xs := by
  simp

@[simp] theorem Val.moveList_moveList (f g : Nat → Nat) (xs : List Val) :
    Val.moveList g (Val.moveList f xs) = Val.moveList (g ∘ f) xs := by
  simp [Function.comp_def]

@[simp] theorem Cells.move_id (c : Cells) : c.move id = c := by simp [move]

@[simp] theorem Cells.move_move (f g : Nat → Nat) (c : Cells) :
    (c.move f).move g = c.move (g ∘ f) := by simp [move, Function.comp_def]

@[simp] theorem MemoryData.move_id (m : MemoryData) : m.move id = m := by simp [move]

@[simp] theorem MemoryData.move_move (f g : Nat → Nat) (m : MemoryData) :
    (m.move f).move g = m.move (g ∘ f) := by simp [move]

@[simp] theorem HeapObject.move_id (o : HeapObject) : o.move id = o := by
  simp [move, show MemoryData.move id = id from funext MemoryData.move_id]

@[simp] theorem HeapObject.move_id_fun : HeapObject.move id = id := funext HeapObject.move_id

@[simp] theorem HeapObject.move_move (f g : Nat → Nat) (o : HeapObject) :
    (o.move f).move g = o.move (g ∘ f) := by simp [move, Function.comp_def]

@[simp] theorem Arg.move_id (a : Arg) : a.move id = a := by cases a <;> simp [move]

@[simp] theorem Arg.move_id_fun : Arg.move id = id := funext Arg.move_id

@[simp] theorem Arg.move_move (f g : Nat → Nat) (a : Arg) :
    (a.move f).move g = a.move (g ∘ f) := by cases a <;> simp [move]

@[simp] theorem Rhs.move_id (r : Rhs) : r.move id = r := by
  cases r <;> simp [move]

@[simp] theorem Rhs.move_move (f g : Nat → Nat) (r : Rhs) :
    (r.move f).move g = r.move (g ∘ f) := by cases r <;> simp [move, Function.comp_def]

@[simp] theorem Stmt.move_id (s : Stmt) : s.move id = s := by
  cases s <;> simp [move]

@[simp] theorem Stmt.move_move (f g : Nat → Nat) (s : Stmt) :
    (s.move f).move g = s.move (g ∘ f) := by cases s <;> simp [move, Function.comp_def]

@[simp] theorem CodeInfo.move_id (b : CodeInfo) : b.move id = b := by
  simp [move, show Stmt.move id = id from funext Stmt.move_id]

@[simp] theorem CodeInfo.move_move (f g : Nat → Nat) (b : CodeInfo) :
    (b.move f).move g = b.move (g ∘ f) := by simp [move, Function.comp_def]

@[simp] theorem FrameCode.move_id (c : FrameCode) : c.move id = c := by
  cases c <;> simp [move]

@[simp] theorem FrameCode.move_move (f g : Nat → Nat) (c : FrameCode) :
    (c.move f).move g = c.move (g ∘ f) := by cases c <;> simp [move, Function.comp_def]

@[simp] theorem Handler.move_id (h : Handler) : h.move id = h := by simp [move]

@[simp] theorem Handler.move_move (f g : Nat → Nat) (h : Handler) :
    (h.move f).move g = h.move (g ∘ f) := by simp [move]

@[simp] theorem Frame.move_id (fr : Frame) : fr.move id = fr := by
  simp [move, show Handler.move id = id from funext Handler.move_id]

@[simp] theorem Frame.move_id_fun : Frame.move id = id := funext Frame.move_id

@[simp] theorem Frame.move_move (f g : Nat → Nat) (fr : Frame) :
    (fr.move f).move g = fr.move (g ∘ f) := by simp [move, Function.comp_def]

@[simp] theorem Frame.move_store (f : Nat → Nat) (fr : Frame) (v : Val) :
    (fr.store v).move f = (fr.move f).store (v.move f) := by
  cases h : fr.resultSlot <;> simp [move, store, h]

@[simp] theorem Outcome.move_id (o : Outcome) : o.move id = o := by cases o <;> simp [move]

@[simp] theorem Outcome.move_move (f g : Nat → Nat) (o : Outcome) :
    (o.move f).move g = o.move (g ∘ f) := by cases o <;> simp [move]

@[simp] theorem Control.move_id (c : Control) : c.move id = c := by
  cases c <;> simp [move]

@[simp] theorem Control.move_move (f g : Nat → Nat) (c : Control) :
    (c.move f).move g = c.move (g ∘ f) := by cases c <;> simp [move, Function.comp_def]

@[simp] theorem moveBindings_id (bs : List (Nat × Nat)) : moveBindings id bs = bs := by
  simp [moveBindings]

@[simp] theorem moveBindings_moveBindings (f g : Nat → Nat) (bs : List (Nat × Nat)) :
    moveBindings g (moveBindings f bs) = moveBindings (g ∘ f) bs := by
  simp [moveBindings, Function.comp_def]

@[simp] theorem Result.move_id {α : Type} (r : Result α) : r.move id id = r := by
  cases r <;> simp [move]

@[simp] theorem Result.move_move {α β γ : Type} (f g : Nat → Nat) (h : α → β) (k : β → γ) (r : Result α) :
    (r.move f h).move g k = r.move (g ∘ f) (k ∘ h) := by cases r <;> simp [move]

namespace Import

theorem SsaLe.map {a b : IdMap Val} (h : SsaLe a b) (f : Val → Val) : SsaLe (a.map f) (b.map f) := by
  induction h with
  | empty => exact .empty _
  | skip _ _ _ ih₀ ih₁ => exact .skip _ ih₀ ih₁
  | keep _ _ _ ih₀ ih₁ => exact .keep _ ih₀ ih₁

private theorem slot_of_move {f : Nat → Nat} {a : Arg} {i : Nat} (h : a.move f = .slot i) : a = .slot i := by
  cases a <;> simp_all [Arg.move]

private theorem operands_move {f : Nat → Nat} {st : Stmt} {i : Nat} (h : .slot i ∈ Stmt.operands (st.move f)) :
    .slot i ∈ Stmt.operands st := by
  have in_map {as : List Arg} (h : .slot i ∈ as.map (Arg.move f)) : .slot i ∈ as := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    exact slot_of_move he ▸ ha
  have in_rhs {r : Rhs} (h : .slot i ∈ Rhs.operands (r.move f)) : .slot i ∈ Rhs.operands r := by
    cases r <;> first | exact h | exact in_map h
  cases st with
  | eval r | assign j r => exact in_rhs h
  | enter c a => cases a <;> first | exact h | exact in_map (as := [_]) h
  | _ => first | exact h | exact in_map h

theorem Dead.move {b : CodeInfo} {k p : Nat} (h : Dead b k p) (f : Nat → Nat) : Dead (b.move f) k p := by
  obtain ⟨D, hp, hD⟩ := h
  refine ⟨D, hp, fun q hq st hs => ?_⟩
  simp only [CodeInfo.move, IdMap.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨st, hs, rfl⟩ := hs
  obtain ⟨he, hr, hn⟩ := hD q hq st hs
  refine ⟨fun c a hc => ?_, fun i hi => hr i (operands_move hi), ?_⟩
  · cases st <;> simp [Stmt.move] at hc
    exact he _ _ rfl
  · cases st <;> exact hn

theorem FramesLe.move {rest fs gs : List Frame} {stage : Stage} (h : FramesLe rest stage fs gs) (f : Nat → Nat) :
    FramesLe (rest.map (Frame.move f)) stage (fs.map (Frame.move f)) (gs.map (Frame.move f)) := by
  induction h with
  | rest => exact .rest
  | @cons stage _ _ _ _ _ h hn _ ih =>
    refine .cons (h.map (Val.move f)) (fun k => ?_) ih
    rcases hn k with hk | ⟨hh, hd⟩
    · exact .inl (by simp [Frame.move, hk])
    · refine .inr ⟨by simp [Frame.move, hh], ?_⟩
      cases stage with
      | running => exact Dead.move hd f
      | waiting => exact hd.imp id (Dead.move · f)
      | over => trivial

theorem stageOf_move (c : Control) (f : Nat → Nat) : stageOf (c.move f) = stageOf c := by cases c <;> rfl

theorem StateLe.place {s t : State} (h : StateLe s t) (p : Placement) :
    StateLe (s.place p []) (t.place p []) := by
  obtain ⟨gs, hgs, rfl⟩ := h
  refine ⟨_, ?_, rfl⟩
  simpa [State.place, stageOf_move] using hgs.move p.addr

end Import
end J2L
