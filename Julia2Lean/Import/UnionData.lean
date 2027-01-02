import Julia2Lean.Import.UnionAccess
import Julia2Lean.Import.MemoryData

/-! A vector of inline unions points to a slot by its index. The hidden machine elements
can retain different bit patterns for the same floating-point value. -/

namespace J2L
open Import

/-- The checked layout and conversions of an inline union in a Julia session. -/
class PackedElement (w : World) (α : Type) [JuliaType w α] [JuliaVector w α] where
  E : Type
  C : Packing E
  ts : List JType
  ls : List Layout
  z : Bool
  val : E → Val
  load : E → α
  hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (.union C.width ts ls, z)
  S : C.Stores w ts ls val
  hr : ∀ heap e, JuliaType.represents w heap (load e) (val e)
  hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x

namespace PackedElement

variable {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] [d : PackedElement w α]

def header (w : World) (α : Type) [JuliaVector w α] (m first : Nat) (n : BitVec 64) : HeapObject where
  ty := JuliaVector.vector w α
  fields := #[some (.struct_ (.dt w.wk.genericMemoryRef (JuliaVector.parameters w α)) [ptrVal w (.raw first), .obj m]),
    some (.struct_ (.dt w.wk.tuple [.ty (.dt w.wk.int64 [])]) [.bits (.dt w.wk.int64 []) 64 n])]

def withVector {E : Type} (w : World) (α : Type) [JuliaVector w α] (C : Packing E) (st : ElementStorage) (z : Bool)
    (before : Heap) (n : BitVec 64) (xs : Array E) (c : Cells) (first length : Nat) : Heap :=
  (before.push (header w α (before.size + 1) first n)).push
    { ty := .dt w.wk.genericMemory (JuliaVector.parameters w α)
      fields := #[some (intVal w (count length)), some (ptrVal w (.object (before.size + 1)))]
      memory := some { storage := st, zeroinit := z, length := count length, cells := C.fill (count length) c first xs } }

instance (priority := high) packedArray : JuliaType w (Array α) where
  type := JuliaVector.vector w α
  represents heap x v := ∃ a m first o md, v = .obj a ∧ heap[a]? = some (header w α m first (sizeBits x)) ∧
    memoryObject heap m = some (o, md) ∧ o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α) ∧
    md.storage = .union d.C.width d.ts d.ls ∧ first + x.size ≤ md.length ∧ (d.C.width + 1) * md.length ≤ 2 ^ 41 ∧
    ∀ i (h : i < x.size), ∃ y, readElement w {} (JuliaVector.element w α) m md (first + i) = .ok y ∧ JuliaType.represents w heap x[i] y
  placed x before v after := ∃ (xs : Array d.E) (c : Cells) (first length : Nat),
    x = xs.map d.load ∧ first + x.size ≤ length ∧ (d.C.width + 1) * length ≤ 2 ^ 41 ∧
    Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c ∧ v = .obj before.size ∧
    after = withVector w α d.C (.union d.C.width d.ts d.ls) d.z before (sizeBits x) xs c first length

private theorem fixed {size n : Nat} {ts : List JType} {ls : List Layout} {c : Cells}
    (f : Nat → Nat) (h : Cells.Fit size (.union n ts ls) c) : c.move f = c := by
  obtain ⟨b, r, a⟩ := c
  obtain ⟨rfl, rfl⟩ : r = .empty ∧ a = .empty := h.2.1 rfl
  rfl

omit [JuliaType w α] d in
private theorem move_header (f : Nat → Nat) (m first : Nat) (n : BitVec 64) :
    (header w α m first n).move f = header w α (f m) first n := by
  simp only [header, HeapObject.move, map_pair, Option.map_some, Option.map_none]; rfl

instance (priority := high) [Movable w α] : Movable w (Array α) where
  represents := by
    intro p h x v hp hn hv
    obtain ⟨a, m, first, o, md, rfl, ha, hm, ht, hs, hfit, hsize, he⟩ := hv
    refine ⟨p.addr a, p.addr m, first, o.move p.addr, md.move p.addr, rfl, ?_, ?_, ht, hs, hfit, hsize, ?_⟩
    · rw [hp.getElem? hn, ha, Option.map_some, move_header]
    · rw [hp.memoryObject hn, hm]; rfl
    · intro i hi
      obtain ⟨y, hy, hr⟩ := he i hi
      refine ⟨y.move p.addr, ?_, Movable.represents hp hn hr⟩
      rw [readElement_move p.addr w rfl rfl, hy]; rfl

instance (priority := high) : MemoryElement w α where
  parameters := JuliaVector.parameters w α
  contents _ x st cells := ∃ (xs : Array d.E) (c : Cells), x = xs.map d.load ∧
    st = .union d.C.width d.ts d.ls ∧ (d.C.width + 1) * x.size ≤ 2 ^ 41 ∧
    Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c ∧ cells = d.C.fill (count x.size) c 0 xs
  move := by
    intro p h x st cells _ _ hv
    obtain ⟨xs, c, hx, hs, hb, hc, rfl⟩ := hv
    exact ⟨xs, c, hx, hs, hb, hc, fixed _ (Packing.fit_fill hc _ _ _ _)⟩

variable {before : Heap}

theorem placed_small {x : Array α} {after : Heap} {v : Val}
    (h : JuliaType.placed w x before v after) : x.size < 2 ^ 63 - 1 := by
  obtain ⟨_, _, first, length, _, hi, hb, _⟩ := h
  have : length ≤ 2 ^ 41 := Nat.le_trans (Nat.le_mul_of_pos_left length (Nat.succ_pos d.C.width)) hb
  omega

theorem allVectors {P : Array α → Val → Heap → Prop}
    (h : ∀ (xs : Array d.E) (c : Cells) (first length : Nat), first + (xs.map d.load).size ≤ length →
      (d.C.width + 1) * length ≤ 2 ^ 41 → Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c →
      P (xs.map d.load) (.obj before.size) (withVector w α d.C (.union d.C.width d.ts d.ls) d.z before
        (sizeBits (xs.map d.load)) xs c first length)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro x v after ⟨xs, c, first, length, rfl, hi, hb, hc, rfl, rfl⟩
  exact h xs c first length hi hb hc

theorem allMemories {P : JuliaMemory α → Val → Heap → Prop}
    (h : ∀ (xs : Array d.E) (c : Cells), (d.C.width + 1) * (xs.map d.load).size ≤ 2 ^ 41 →
      Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c →
      P ⟨xs.map d.load⟩ (.obj before.size) (withMemory w α (.union d.C.width d.ts d.ls) d.z
        (xs.map d.load).size (d.C.fill (count (xs.map d.load).size) c 0 xs) before)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro ⟨x⟩ v after ⟨st, z, cells, hs, _, _, ⟨xs, c, hx, rfl, hb, hc, rfl⟩, _, rfl, rfl⟩
  change memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = _ at hs
  rw [d.hs] at hs
  cases hs
  change x = xs.map d.load at hx
  subst x
  exact h xs c hb hc

theorem isVector {heap : Heap} {x : Array α} {xs : Array d.E} {a m first : Nat} {o : HeapObject} {md : MemoryData}
    {c : Cells} {n : BitVec 64} (hx : xs.map d.load = x)
    (ha : heap[a]? = some (header w α m first n)) (hn : n = sizeBits xs)
    (hm : memoryObject heap m = some (o, md)) (ht : o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α))
    (hs : md.storage = .union d.C.width d.ts d.ls) (hc : md.cells = d.C.fill md.length c first xs)
    (plain : Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c)
    (hin : first + xs.size ≤ md.length) (hwin : (d.C.width + 1) * md.length ≤ 2 ^ 41) :
    JuliaType.represents w heap x (.obj a) := by
  subst hx
  refine ⟨a, m, first, o, md, rfl, ?_, hm, ht, hs, by simpa using hin, hwin, ?_⟩
  · rw [ha, hn]; simp [sizeBits]
  · intro i hi
    have hi' : i < xs.size := by simpa using hi
    exact ⟨d.val xs[i], Packing.read d.S _ _ _ hs plain hc hi' (by omega), by simpa using d.hr heap xs[i]⟩

theorem isMemory {heap : Heap} {x : Array α} {xs : Array d.E} {a n : Nat} {c : Cells}
    (hx : xs.map d.load = x) (hn : n = xs.size)
    (ha : heap[a]? = some (memoryAt w α a (.union d.C.width d.ts d.ls) d.z n (d.C.fill (count n) c 0 xs)))
    (plain : Cells.Fit (d.C.width + 1) (.union d.C.width d.ts d.ls) c) (hb : (d.C.width + 1) * n ≤ 2 ^ 41) :
    JuliaType.represents w heap (JuliaMemory.mk x) (.obj a) := by
  subst x n
  refine ⟨a, _, _, d.C.fill (count (xs.map d.load).size) c 0 xs, rfl, ?_, d.hs, xs, c, rfl, rfl, ?_, plain, rfl⟩
  · simpa using ha
  · simpa using hb

end PackedElement
end J2L
