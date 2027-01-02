import Julia2Lean.Import.PlaceAlgebra
import Julia2Lean.Import.VectorCells

/-! # Cells without references to objects

A theorem about a call holds wherever the caller keeps its objects. The elements of a vector of strings are values, but
the other cells of its memory can have references too. They stay the same if none of them refers to an object. -/

namespace J2L.Import

/-- No reference in the cells is to an object: moving the objects in memory changes nothing. -/
def Cells.Fixed (c : Cells) : Prop := ∀ f : Nat → Nat, c.move f = c

/-- No element refers to an object. -/
def Coding.Fixed {E : Type} (C : Coding E) : Prop :=
  ∀ (f : Nat → Nat) x, (C.refs x).map (fun b => (b.1, b.2.move f)) = C.refs x

theorem Cells.Fixed.at {c : Cells} (h : Cells.Fixed c) (f : Nat → Nat) : c.move f = c := h f

theorem Cells.Fixed.move {c : Cells} (h : Cells.Fixed c) (f : Nat → Nat) : Cells.Fixed (c.move f) := (h f).symm ▸ h

theorem Cells.Fixed.of_parts {c : Cells} (refs : ∀ f, c.refs.map (Val.move f) = c.refs)
    (addresses : ∀ f : Nat → Nat, c.addresses.map (fun (a, i) => (a.move f, i)) = c.addresses) : Cells.Fixed c := fun f => by
  show { c with refs := c.refs.map (Val.move f), addresses := c.addresses.map fun (a, i) => (a.move f, i) } = c
  rw [refs, addresses]

theorem Cells.Fixed.refs {c : Cells} (h : Cells.Fixed c) (f : Nat → Nat) : c.refs.map (Val.move f) = c.refs := congrArg Cells.refs (h f)

theorem Cells.Fixed.addresses {c : Cells} (h : Cells.Fixed c) (f : Nat → Nat) :
    c.addresses.map (fun (a, i) => (a.move f, i)) = c.addresses := congrArg Cells.addresses (h f)

theorem fixed_clearPadding {c : Cells} (h : Cells.Fixed c) (base size : Nat) (l : Layout) : Cells.Fixed (c.clearPadding base size l) :=
  .of_parts h.refs h.addresses

theorem move_fill (f : Nat → Nat) (E : Type) (C : Coding E) (c : Cells) (off : Nat) (xs : Array E)
    (hr : (fun x => (C.refs x).map fun b => (b.1, b.2.move f)) = C.refs) :
    (C.fill c off xs).move f = C.fill (c.move f) off xs := by
  have write (m : IdMap Val) (base : Nat) (bs : List (Nat × Val)) :
      (writeBytes m base bs).map (Val.move f) =
        writeBytes (m.map (Val.move f)) base (bs.map fun b => (b.1, b.2.move f)) := by
    induction bs generalizing m with
    | nil => rfl
    | cons b bs ih =>
      change (writeBytes (m.insert (base + b.1) b.2) base bs).map (Val.move f) =
        writeBytes ((m.map (Val.move f)).insert (base + b.1) (b.2.move f)) base (bs.map _)
      rw [ih, IdMap.map_insert]
  unfold Coding.fill
  induction xs.toList generalizing c off with
  | nil => rfl
  | cons x xs ih =>
    rw [Coding.fillFrom, Coding.fillFrom, ih]
    have hx : (C.refs x).map (fun b => (b.1, b.2.move f)) = C.refs x := congrFun hr x
    simp only [Coding.put, Coding.write, Cells.move, write, hx]

theorem fixed_fill {E : Type} {C : Coding E} (hC : C.Fixed) {c : Cells} (h : Cells.Fixed c) (off : Nat) (xs : Array E) :
    Cells.Fixed (C.fill c off xs) := fun f => by
  rw [move_fill f E C c off xs (funext (hC f)), h f]

/-! ## Elements -/

theorem bitsCoding_fixed (n k : Nat) : (bitsCoding n k).Fixed := fun _ _ => rfl

theorem boolCoding_fixed : boolCoding.Fixed := fun _ _ => rfl

theorem noFields_fixed : noFields.Fixed := fun _ _ => rfl

theorem refCoding_fixed {E : Type} {val : E → Val} (h : ∀ (f : Nat → Nat) x, (val x).move f = val x) : (refCoding val).Fixed := fun f x => by
  show [(0, (val x).move f)] = [(0, val x)]
  rw [h]

theorem Coding.Fixed.comap {E E' : Type} {C : Coding E} (h : C.Fixed) (g : E' → E) : (C.comap g).Fixed := fun f x => h f (g x)

private theorem fixed_shift {bs : List (Nat × Val)} {f : Nat → Nat} (off : Nat) (h : bs.map (fun b => (b.1, b.2.move f)) = bs) :
    (shift off bs).map (fun b => (b.1, b.2.move f)) = shift off bs := by
  have e : (shift off bs).map (fun b => (b.1, b.2.move f)) = shift off (bs.map fun b => (b.1, b.2.move f)) := by
    simp only [shift, List.map_map]; rfl
  rw [e, h]

theorem Coding.Fixed.lastField {E : Type} {C : Coding E} (h : C.Fixed) (off : Nat) : (lastField off C).Fixed :=
  fun f x => fixed_shift off (h f x)

theorem Coding.Fixed.nextField {E₁ E₂ : Type} {C : Coding E₁} {F : Coding E₂} (h : C.Fixed) (h' : F.Fixed) (off : Nat) :
    (nextField off C F).Fixed := fun f x => by
  show (shift off (C.refs x.1) ++ F.refs x.2).map _ = shift off (C.refs x.1) ++ F.refs x.2
  rw [List.map_append, fixed_shift off (h f x.1), h' f x.2]

theorem Coding.Fixed.structCoding {E : Type} {F : Coding E} (h : F.Fixed) (size : Nat) : (structCoding size F).Fixed := h

end J2L.Import
