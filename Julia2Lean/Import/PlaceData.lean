import Julia2Lean.Import.PlaceDefs
import Julia2Lean.Import.PlaceHeap
import Julia2Lean.Import.Data

/-! Moving the objects of a Julia value preserves the Lean value it represents. -/

namespace J2L

class Movable (w : World) (α : Type) [JuliaType w α] : Prop where
  represents {p : Placement} {h : Heap} {x : α} {v : Val} (hp : p.Good w) (hn : p.n ≤ h.size)
    (hv : JuliaType.represents w h x v) : JuliaType.represents w (p.heap h) x (v.move p.addr)

namespace Movable

variable {w : World} {α β : Type}

/-- Values with no objects in their representation. -/
theorem fixed {t : JType} {r : α → Val → Prop}
    (same : ∀ (f : Nat → Nat) (x : α) (v : Val), r x v → v.move f = v) :
    @Movable w α { type := t, represents := fun _ => r } := by
  refine @Movable.mk w α (_) ?_
  intro p _ x v _ _ hv
  rw [same p.addr x v hv]
  exact hv

theorem literal {t : JType} {val : α → Val}
    (same : ∀ (f : Nat → Nat) (x : α), (val x).move f = val x) :
    @Movable w α { type := t, represents := fun _ x v => v = val x } :=
  fixed (by rintro f x _ rfl; exact same f x)

instance : Movable w Int8 := literal (by intros; rfl)
instance : Movable w Int16 := literal (by intros; rfl)
instance : Movable w Int32 := literal (by intros; rfl)
instance : Movable w Int64 := literal (by intros; rfl)
instance : Movable w UInt8 := literal (by intros; rfl)
instance : Movable w UInt16 := literal (by intros; rfl)
instance : Movable w UInt32 := literal (by intros; rfl)
instance : Movable w UInt64 := literal (by intros; rfl)
instance : Movable w Bool := literal (by intros; rfl)
instance : Movable w Unit := literal (by intros; rfl)
instance : Movable w String where
  represents := by rintro _ _ _ _ _ _ rfl; rfl

instance : Movable w JuliaSymbol := fixed (by rintro f x _ ⟨i, rfl, _⟩; rfl)
instance : Movable w Float := fixed (by
  intro f x v hv
  change represents64 w x v at hv
  unfold represents64 at hv
  split at hv <;> first | rfl | contradiction)
instance : Movable w Float32 := fixed (by
  intro f x v hv
  change represents32 w x v at hv
  unfold represents32 at hv
  split at hv <;> first | rfl | contradiction)

instance [JuliaType w α] [Movable w α] : Movable w (Maybe α) where
  represents {p h x v} hp hn hv := by
    cases x with
    | nothing => rw [show v = nothingVal w from hv]; rfl
    | some x => exact Movable.represents (x := x) hp hn hv

instance [JuliaType w α] [Movable w α] [JuliaType w β] [Movable w β] : Movable w (α ⊕ β) where
  represents {_ _ x _} hp hn hv := by
    cases x with
    | inl x | inr x => exact Movable.represents (x := x) hp hn hv

/-- Fields of a struct or tuple, in their order. -/
inductive FieldList (w : World) : (Heap → List (Val → Prop)) → Prop where
  | nil : FieldList w (fun _ => [])
  | cons {α : Type} [JuliaType w α] [Movable w α] (x : α) {rs} (tail : FieldList w rs) :
      FieldList w (fun h => JuliaType.represents w h x :: rs h)

variable {rs : Heap → List (Val → Prop)} {p : Placement}

theorem FieldList.represents (fs : FieldList w rs) (hp : p.Good w) {h : Heap} (hn : p.n ≤ h.size)
    {vs : List Val} (hv : Fields (rs h) vs) : Fields (rs (p.heap h)) (vs.map (Val.move p.addr)) := by
  induction fs generalizing vs with
  | nil => cases vs <;> exact hv
  | cons x _ ih =>
    cases vs with
    | nil => cases hv
    | cons v vs => exact ⟨Movable.represents hp hn hv.1, ih hv.2⟩

theorem structOf {t : JType} {reps : Heap → α → List (Val → Prop)} {places : α → List Placing}
    (fs : ∀ x, FieldList w (fun h => reps h x)) :
    @Movable w α { type := t, represents := fun h x => StructOf t (reps h x),
                   placed := fun x => PlacedStruct t (places x) } := by
  refine @Movable.mk w α (_) ?_
  intro p h x v hp hn hv
  obtain ⟨vs, rfl, hv⟩ := hv
  exact ⟨_, by rw [Val.move, Val.moveList_eq_map], (fs x).represents hp hn hv⟩

private theorem move_object (f : Nat → Nat) (t : JType) (vs : List Val) :
    HeapObject.move f { ty := t, fields := (vs.map some).toArray } =
      { ty := t, fields := ((vs.map (Val.move f)).map some).toArray } := by
  simp [HeapObject.move, List.map_toArray, List.map_map, Function.comp_def]

theorem objectOf {t : JType} {reps : Heap → α → List (Val → Prop)} {places : α → List Placing}
    (fs : ∀ x, FieldList w (fun h => reps h x)) :
    @Movable w α { type := t, represents := fun h x => ObjectOf h t (reps h x),
                   placed := fun x => PlacedObject t (places x) } := by
  refine @Movable.mk w α (_) ?_
  intro p h x v hp hn hv
  obtain ⟨a, vs, rfl, ha, hv⟩ := hv
  refine ⟨p.addr a, _, rfl, ?_, (fs x).represents hp hn hv⟩
  rw [hp.getElem? hn, ha, Option.map_some, move_object]

class Elements (w : World) (α : Type) [JuliaElements w α] : Prop where
  fields (x : α) : FieldList w (fun h => JuliaElements.represent w h x)

instance (priority := low) [JuliaType w α] [Movable w α] : Elements w α where
  fields x := .cons x .nil

instance [JuliaType w α] [Movable w α] [JuliaElements w β] [Elements w β] : Elements w (α × β) where
  fields x := .cons x.1 (Elements.fields x.2)

instance [JuliaType w α] [Movable w α] [JuliaElements w β] [Elements w β] : Movable w (α × β) :=
  structOf Elements.fields

end Movable

end J2L
