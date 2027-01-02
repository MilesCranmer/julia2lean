import Julia2Lean.Import.PlaceData
import Julia2Lean.Import.PlaceMemory
import Julia2Lean.Import.VectorData

/-! A vector can move independently of its backing memory. Its first element
keeps the same index and every initialized element represents the same value. -/

namespace J2L

open Import

variable {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] [Movable w α]

theorem Import.Cells.Fit.move (f : Nat → Nat) {size : Nat} {l : Layout} {c : Cells} (hc : Cells.Fit size l c) :
    Cells.Fit size l (c.move f) := by
  refine ⟨fun k => by simp [Cells.move, IdMap.getElem?_map, hc.1], ?_, ?_⟩
  · intro h
    simp [Cells.move, (hc.2.1 h).1, (hc.2.1 h).2, IdMap.map]
  · intro k v hv
    simp only [Cells.move, IdMap.getElem?_map] at hv
    cases he : c.refs[k]? with
    | none => rw [he] at hv; contradiction
    | some x => exact hc.2.2 _ x he

theorem map_pair {α β : Type} (f : α → β) (a b : α) :
    #[a, b].map f = #[f a, f b] := by
  change [a, b].toArray.map f = [f a, f b].toArray
  rw [List.map_toArray]; rfl

theorem move_arrayObject (f : Nat → Nat) (w : World) (α : Type) [JuliaVector w α]
    (m : Nat) (off : Offset) (shape : ArrayShape) :
    (arrayObject w α m off shape).move f = arrayObject w α (f m) off shape := by
  simp only [arrayObject, HeapObject.move, map_pair, Option.map_some, Option.map_none]
  cases shape <;> rfl

theorem IsArray.move {p : Placement} {h : Heap} {x : Array α} {v : Val} {shape : ArrayShape}
    (hp : p.Good w) (hn : p.n ≤ h.size) (hv : IsArray w h x v shape) :
    IsArray w (p.heap h) x (v.move p.addr) shape := by
    obtain ⟨a, m, size, first, o, md, rfl, ha, hm, ht, hl, hfit, hsize, he⟩ := hv
    refine ⟨p.addr a, p.addr m, size, first, o.move p.addr, md.move p.addr, rfl, ?_, ?_, ht, ?_, hfit, hsize, ?_⟩
    · rw [hp.getElem? hn, ha, Option.map_some, move_arrayObject]
    · rw [hp.memoryObject hn, hm]; rfl
    · rw [MemoryData.layout_move, hl]; rfl
    · intro i hi
      obtain ⟨y, hy, hr⟩ := he i hi
      refine ⟨y.move p.addr, ?_, Movable.represents hp hn hr⟩
      rw [readElement_move p.addr w rfl rfl, hy]; rfl

instance : Movable w (Array α) where
  represents hp hn h := IsArray.move hp hn h

instance : Movable w (JuliaMatrix α) where
  represents hp hn h := IsArray.move hp hn h

end J2L
