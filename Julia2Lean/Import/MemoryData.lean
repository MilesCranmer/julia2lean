import Julia2Lean.Import.PlaceVector
import Julia2Lean.Import.MemoryRefs

/-!
# Memory as an argument or result

The data of a `Memory` starts at slot zero and fills the allocation. Unlike an `Array`, there is no second
object with a view into that allocation. The element type determines what an unassigned slot means.
-/

namespace J2L

open Import

instance {α : Type} [JuliaText α] : JuliaText (JuliaMemory α) where
  text x := JuliaText.text x.data

instance (priority := high) {α : Type} [JuliaText α] : JuliaText (JuliaMemory (Option α)) where
  text x := s!"[{", ".intercalate (x.data.toList.map fun slot => slot.elim "#undef" JuliaText.text)}]"

class MemoryElement (w : World) (α : Type) where
  parameters : List TParam
  contents : Heap → Array α → ElementStorage → Cells → Prop
  move {p : Placement} {h : Heap} {xs : Array α} {st : ElementStorage} {c : Cells} :
    p.Good w → p.n ≤ h.size → contents h xs st c → contents (p.heap h) xs st (c.move p.addr)

variable {w : World} {α : Type}

/-- A standalone `Memory` has no owner other than itself. -/
def memoryAt (w : World) (α : Type) [MemoryElement w α] (a : Nat) (st : ElementStorage) (z : Bool) (n : Nat) (c : Cells) : HeapObject where
  ty := .dt w.wk.genericMemory (MemoryElement.parameters w α)
  fields := #[some (intVal w (count n)), some (ptrVal w (.object a))]
  memory := some { storage := st, zeroinit := z, length := count n, cells := c }

def withMemory (w : World) (α : Type) [MemoryElement w α] (st : ElementStorage) (z : Bool) (n : Nat) (c : Cells) (before : Heap) : Heap :=
  before.push (memoryAt w α before.size st z n c)

instance [MemoryElement w α] : JuliaType w (JuliaMemory α) where
  type := .dt w.wk.genericMemory (MemoryElement.parameters w α)
  represents heap x v := ∃ a st z c, v = .obj a ∧ heap[a]? = some (memoryAt w α a st z x.data.size c) ∧
    memoryStorage w (.dt w.wk.genericMemory (MemoryElement.parameters w α)) = .ok (st, z) ∧ MemoryElement.contents w heap x.data st c
  placed x before v after := ∃ st z c,
    memoryStorage w (.dt w.wk.genericMemory (MemoryElement.parameters w α)) = .ok (st, z) ∧
    st.elsize * x.data.size ≤ 2 ^ 41 ∧ (st.elsize = 0 → x.data.size ≤ 2 ^ 63 - 2) ∧ MemoryElement.contents w before x.data st c ∧
    Cells.Fixed c ∧ v = .obj before.size ∧ after = withMemory w α st z x.data.size c before

private theorem memoryAt_move [MemoryElement w α] (f : Nat → Nat) (a : Nat) (st : ElementStorage) (z : Bool) (n : Nat) (c : Cells) :
    (memoryAt w α a st z n c).move f = memoryAt w α (f a) st z n (c.move f) := by
  simp only [memoryAt, HeapObject.move, MemoryData.move, Option.map_some, Option.map_none,
    map_pair, Val.move_intVal, ← ptrVal_move, Pointer.object, Pointer.move, Allocation.move]

instance [MemoryElement w α] : Movable w (JuliaMemory α) where
  represents := by
    intro p h x v hp hn hv
    obtain ⟨a, st, z, c, rfl, ha, hs, hc⟩ := hv
    refine ⟨p.addr a, st, z, c.move p.addr, rfl, ?_, hs, MemoryElement.move hp hn hc⟩
    rw [hp.getElem? hn, ha, Option.map_some, memoryAt_move]

instance (priority := low) [JuliaType w α] [JuliaVector w α] [Movable w α] : MemoryElement w α where
  parameters := JuliaVector.parameters w α
  contents heap xs st c := ∃ size l, Stored st size l ∧ 0 < size ∧ Cells.Fit size l c ∧
    ∀ i (h : i < xs.size), ∃ y, decode w (cellsRegion {} 0 c) (size * (0 + i)) l = .ok (some y) ∧ JuliaType.represents w heap xs[i] y
  move := by
    intro p h xs st c hp hn hc
    obtain ⟨size, l, hs, hpos, hfit, he⟩ := hc
    refine ⟨size, l, hs, hpos, hfit.move p.addr, ?_⟩
    intro i hi
    obtain ⟨y, hy, hr⟩ := he i hi
    refine ⟨y.move p.addr, ?_, Movable.represents hp hn hr⟩
    have moved : cellsRegion {} 0 (c.move p.addr) = (cellsRegion {} 0 c).move p.addr :=
      cellsRegion_move p.addr (cfg := {}) rfl 0 c
    rw [moved, decode_move p.addr w _ rfl, hy]; rfl

def emptyMemoryCells : Cells := {}

instance [JuliaVector w String] : MemoryElement w (Option String) where
  parameters := JuliaVector.parameters w String
  contents _ xs st c := st = .boxed ∧ c = refCells stringRef (xs.map stringSlot)
  move := by
    rintro p _ xs _ _ _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, refCells_move p.addr stringRef _ (fun _ => rfl)⟩

instance [JuliaVector w JuliaSymbol] : MemoryElement w (Option JuliaSymbol) where
  parameters := JuliaVector.parameters w JuliaSymbol
  contents _ xs st c := st = .boxed ∧ ∃ raw : Array (Option (SomeSymbol w)),
    xs = symbolData raw ∧ c = refCells symbolRef (raw.map symbolSlot)
  move := by
    rintro p _ xs _ _ _ _ ⟨rfl, raw, rfl, rfl⟩
    exact ⟨rfl, raw, rfl, refCells_move p.addr symbolRef _ (fun _ => rfl)⟩

/-- A zero-size slot has no bytes or pointers to initialize. -/
instance [JuliaVector w Unit] : MemoryElement w Unit where
  parameters := JuliaVector.parameters w Unit
  contents _ _ st c := st.elsize = 0 ∧ c = {}
  move := by rintro _ _ _ _ _ _ _ ⟨h, rfl⟩; exact ⟨h, rfl⟩

namespace Import

variable {E : Type} [JuliaType w α] [JuliaVector w α] [movable : Movable w α] {C : Coding E} {l : Layout} {val : E → Val}
  {st : ElementStorage} {z : Bool} {before : Heap} {P : JuliaMemory α → Val → Heap → Prop}

theorem allPlacedMemory (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x)
    (h : ∀ (xs : Array E) (c : Cells), C.size * (xs.map load).size ≤ 2 ^ 41 → Cells.Fit C.size l c → Cells.Fixed c →
      P ⟨xs.map load⟩ (.obj before.size) (withMemory w α st z (xs.map load).size (C.fill c 0 xs) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro ⟨x⟩ v after ⟨st', z', c, hs', hb, _, ⟨size, l', stored', _, hc, hx⟩, fixed, rfl, rfl⟩
  change memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st', z') at hs'
  rw [hs] at hs'
  cases hs'
  obtain ⟨rfl, rfl⟩ := stored.unique stored'
  obtain ⟨xs, hmap, hfill⟩ := Coding.elements S load hl hc hx
  change xs.map load = x at hmap
  subst x
  rw [stored.elsize] at hb
  have := h xs c hb hc fixed
  rwa [← hfill] at this

theorem allPlacedMemory_stored (S : C.Stores w l val) (load : E → α) (store : α → E) (hstore : ∀ e, store (load e) = e)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x)
    (h : ∀ (x : JuliaMemory α) (c : Cells), C.size * x.data.size ≤ 2 ^ 41 → Cells.Fit C.size l c → Cells.Fixed c →
      P x (.obj before.size) (withMemory w α st z x.data.size (C.fill c 0 (x.data.map store)) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  refine allPlacedMemory (P := P) S load hs stored hl ?_
  intro xs c hb hc fixed
  have := h ⟨xs.map load⟩ c hb hc fixed
  simpa only [Array.size_map, Array.map_map, show store ∘ load = id from funext hstore, Array.map_id] using this

theorem allPlacedMemory_same {C : Coding α} {val : α → Val} (S : C.Stores w l val)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ id e = x)
    (h : ∀ (x : JuliaMemory α) (c : Cells), C.size * x.data.size ≤ 2 ^ 41 → Cells.Fit C.size l c → Cells.Fixed c →
      P x (.obj before.size) (withMemory w α st z x.data.size (C.fill c 0 x.data) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after :=
  allPlacedMemory_stored S id id (fun _ => rfl) hs stored hl fun x => by rw [Array.map_id]; exact h x

theorem isMemory {heap : Heap} {x : Array α} {xs : Array E} {a n : Nat} {c : Cells}
    (S : C.Stores w l val) (load : E → α) (hx : xs.map load = x)
    (ha : heap[a]? = some (memoryAt w α a st z n (C.fill c 0 xs))) (hn : n = xs.size)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (plain : Cells.Fit C.size l c) (hr : ∀ e, JuliaType.represents w heap (load e) (val e)) :
    JuliaType.represents w heap (JuliaMemory.mk x) (.obj a) := by
  subst x n
  have hc := Coding.fit_fill S plain 0 xs
  refine ⟨a, st, z, _, rfl, ?_, hs, C.size, l, stored, S.positive, hc, ?_⟩
  · simpa only [Array.size_map] using ha
  · intro i hi
    have hi' : i < xs.size := by simpa using hi
    exact ⟨val xs[i], S.decode_element hc rfl rfl rfl (Coding.fill_there S c 0 xs hi'), by simpa using hr xs[i]⟩

theorem allPlacedStringMemory [JuliaVector w String] {P : JuliaMemory (Option String) → Val → Heap → Prop}
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w String)) = .ok (.boxed, z))
    (h : ∀ x : JuliaMemory (Option String), 8 * x.data.size ≤ 2 ^ 41 →
      P x (.obj before.size) (withMemory w (Option String) .boxed z x.data.size (refCells stringRef (x.data.map stringSlot)) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro x v after ⟨st', z', c, hs', hb, _, ⟨rfl, rfl⟩, _, rfl, rfl⟩
  change memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w String)) = .ok (.boxed, z') at hs'
  rw [hs] at hs'
  cases hs'
  exact h x hb

theorem isStringMemory [JuliaVector w String] {heap : Heap} {x : JuliaMemory (Option String)} {a : Nat}
    (ha : heap[a]? = some (memoryAt w (Option String) a .boxed z x.data.size (refCells stringRef (x.data.map stringSlot))))
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w String)) = .ok (.boxed, z)) :
    JuliaType.represents w heap x (.obj a) := ⟨a, .boxed, z, _, rfl, ha, hs, rfl, rfl⟩

theorem allPlacedSymbolMemory [JuliaVector w JuliaSymbol] {P : JuliaMemory (Option JuliaSymbol) → Val → Heap → Prop}
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w JuliaSymbol)) = .ok (.boxed, z))
    (h : ∀ raw : Array (Option (SomeSymbol w)), 8 * (symbolData raw).size ≤ 2 ^ 41 →
      P ⟨symbolData raw⟩ (.obj before.size)
        (withMemory w (Option JuliaSymbol) .boxed z (symbolData raw).size (refCells symbolRef (raw.map symbolSlot)) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro ⟨x⟩ v after ⟨st', z', c, hs', hb, _, ⟨rfl, raw, hx, rfl⟩, _, rfl, rfl⟩
  change memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w JuliaSymbol)) = .ok (.boxed, z') at hs'
  rw [hs] at hs'
  cases hs'
  change x = symbolData raw at hx
  subst x
  exact h raw hb

theorem isSymbolMemory [JuliaVector w JuliaSymbol] {heap : Heap} {raw : Array (Option (SomeSymbol w))} {a : Nat}
    (ha : heap[a]? = some (memoryAt w (Option JuliaSymbol) a .boxed z (symbolData raw).size (refCells symbolRef (raw.map symbolSlot))))
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w JuliaSymbol)) = .ok (.boxed, z)) :
    JuliaType.represents w heap (JuliaMemory.mk (symbolData raw)) (.obj a) :=
  ⟨a, .boxed, z, _, rfl, ha, hs, rfl, raw, rfl, rfl⟩

theorem allPlacedUnitMemory [JuliaVector w Unit] {P : JuliaMemory Unit → Val → Heap → Prop}
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w Unit)) = .ok (st, z))
    (h : ∀ x : JuliaMemory Unit, x.data.size ≤ 2 ^ 63 - 2 → P x (.obj before.size) (withMemory w Unit st z x.data.size {} before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro x v after ⟨st', z', c, hs', _, hb, ⟨he, rfl⟩, _, rfl, rfl⟩
  change memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w Unit)) = .ok (st', z') at hs'
  rw [hs] at hs'
  cases hs'
  exact h x (hb he)

theorem isUnitMemory [JuliaVector w Unit] {heap : Heap} {x : JuliaMemory Unit} {a : Nat}
    (ha : heap[a]? = some (memoryAt w Unit a st z x.data.size {}))
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w Unit)) = .ok (st, z)) (he : st.elsize = 0) :
    JuliaType.represents w heap x (.obj a) := ⟨a, st, z, {}, rfl, ha, hs, he, rfl⟩

end Import
end J2L
