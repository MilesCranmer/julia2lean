import Julia2Lean.Import.PlaceTypes

/-!
# Relocating pointers

A placement changes the allocation a pointer names. Its byte offset, the size
of the allocation and whether the memory is read-only all stay the same.
-/

namespace J2L

def Pointer.move (f : Nat → Nat) : Pointer → Pointer
  | .raw n => .raw n
  | .addr place offset => .addr (place.move f) offset

def Location.move (f : Nat → Nat) (a : Location) : Location := (a.1.move f, a.2)

theorem Pointer.move_addr (f : Nat → Nat) (a : Allocation) (x : Offset) :
    (Pointer.addr a x).move f = .addr (a.move f) x := rfl

theorem Location.move_pair (f : Nat → Nat) (a : Allocation) (x : Int) :
    Location.move f (a, x) = (a.move f, x) := rfl

@[simp] theorem Pointer.val_move (f : Nat → Nat) (ptr : Pointer) (ty : JType) :
    (ptr.move f).val ty = (ptr.val ty).move f := by
  cases ptr <;> rfl

@[simp] theorem ptrVal_move (f : Nat → Nat) (w : World) (ptr : Pointer) :
    ptrVal w (ptr.move f) = (ptrVal w ptr).move f :=
  ptr.val_move f _

@[simp] theorem Pointer.location_move (f : Nat → Nat) (ptr : Pointer) :
    (ptr.move f).location = ptr.location.map (Location.move f) := by
  cases ptr <;> rfl

namespace Config.Plain

variable {cfg : Config} (hc : cfg.Plain) (f : Nat → Nat)

include hc

theorem addressNumber (ptr : Pointer) :
    cfg.addressNumber (ptr.move f) = (cfg.addressNumber ptr).move f id := by
  cases ptr with
  | raw => rfl
  | addr a i => cases a <;> simp [Config.addressNumber, hc.addressChoice, Pointer.move, Allocation.move]

theorem numberPointer (n : Nat) :
    cfg.numberPointer n = (cfg.numberPointer n).move f (Pointer.move f) := by
  simp [Config.numberPointer, hc.addressChoice, Pointer.move]

theorem movePointer (ptr : Pointer) (delta : Int) :
    cfg.movePointer (ptr.move f) delta = (cfg.movePointer ptr delta).move f (Pointer.move f) := by
  unfold Config.movePointer
  split
  · rfl
  cases ptr with
  | raw => exact hc.numberPointer f _
  | addr => rfl

end Config.Plain

namespace Placement.Good

variable {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp

theorem allocation_beq (a b : Allocation) :
    (a.move p.addr == b.move p.addr) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> simp [Allocation.move, hp.injective.eq_iff]

include hn

theorem inAllocation (a : Location) :
    J2L.inAllocation w (p.heap heap) (a.move p.addr) = J2L.inAllocation w heap a := by
  obtain ⟨a, x⟩ := a
  cases a with
  | object i =>
    simp only [J2L.inAllocation, Location.move, Allocation.move, hp.getElem? hn]
    cases heap[i]? with
    | none => rfl
    | some o =>
      obtain ⟨ty, fields, memory, unexported⟩ := o
      cases memory <;> rfl
  | _ => rfl

theorem offsetDifference (a b : Location) :
    J2L.offsetDifference w (p.heap heap) (a.move p.addr) (b.move p.addr) =
      (J2L.offsetDifference w heap a b).move p.addr id := by
  unfold J2L.offsetDifference
  rw [hp.inAllocation hn, hp.inAllocation hn]
  simp only [bne, Location.move, hp.allocation_beq]
  split
  · rfl
  obtain ⟨a, x⟩ := a
  cases a <;> simp [Allocation.move, apply_ite (Result.move p.addr id)]

theorem emptyMemoryType (i : Nat) :
    J2L.emptyMemoryType w (p.heap heap) (p.addr i) = J2L.emptyMemoryType w heap i := by
  unfold J2L.emptyMemoryType
  rw [hp.getElem? hn]
  cases heap[i]? with
  | none => rfl
  | some o =>
    obtain ⟨ty, fields, memory, unexported⟩ := o
    cases memory <;> rfl

theorem sameEmptyMemory (a b : Nat) :
    J2L.sameEmptyMemory w (p.heap heap) (p.addr a) (p.addr b) = J2L.sameEmptyMemory w heap a b := by
  simp only [J2L.sameEmptyMemory, hp.emptyMemoryType hn]

theorem emptyAlias_addr (a : Allocation) (x : Offset) (b : Allocation) (y : Offset) :
    J2L.emptyAlias w (p.heap heap) (.addr (a.move p.addr) x) (.addr (b.move p.addr) y) =
      J2L.emptyAlias w heap (.addr a x) (.addr b y) := by
  cases a <;> cases b <;> try rfl
  apply Bool.eq_iff_iff.mpr
  simp [J2L.emptyAlias, Allocation.move, hp.sameEmptyMemory hn, hp.injective.eq_iff]

theorem emptyAlias (ptr q : Pointer) :
    J2L.emptyAlias w (p.heap heap) (ptr.move p.addr) (q.move p.addr) = J2L.emptyAlias w heap ptr q := by
  cases ptr with
  | raw => rfl
  | addr a x =>
    cases q with
    | raw => cases a <;> rfl
    | addr b y => exact hp.emptyAlias_addr hn a x b y

private theorem addressEqual_of_none {cfg : Config} (hc : cfg.addressChoice = none)
    (he : cfg.addressEquality = none) (ptr q : Pointer) :
    J2L.addressEqual w (p.heap heap) cfg (ptr.move p.addr) (q.move p.addr) =
      (J2L.addressEqual w heap cfg ptr q).move p.addr id := by
  simp only [J2L.addressEqual, hp.emptyAlias hn, hc, he, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, Pointer.location_move]
  split
  · rfl
  cases ptr <;> cases q <;>
    simp only [Pointer.location, Option.map, hp.inAllocation hn, hp.offsetDifference hn]
  · rfl
  · simp [Pointer.move, apply_ite (Result.move p.addr id)]
  · simp [Pointer.move, apply_ite (Result.move p.addr id)]
  · simp only [Location.move, hp.allocation_beq]
    split
    · apply Result.bind_move
      intro x
      rfl
    · rfl

theorem addressEqual {cfg : Config} (hc : cfg.Plain) (ptr q : Pointer) :
    J2L.addressEqual w (p.heap heap) cfg (ptr.move p.addr) (q.move p.addr) =
      (J2L.addressEqual w heap cfg ptr q).move p.addr id :=
  hp.addressEqual_of_none hn hc.addressChoice hc.addressEquality ptr q

theorem equalToNumber (ptr : Pointer) (n : Nat) :
    J2L.equalToNumber w (p.heap heap) (ptr.move p.addr) n =
      (J2L.equalToNumber w heap ptr n).move p.addr id := by
  unfold J2L.equalToNumber
  split
  · exact hp.addressEqual_of_none hn (cfg := {}) rfl rfl ptr (.raw 0)
  · rfl

end Placement.Good
end J2L
