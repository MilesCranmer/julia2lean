import Julia2Lean.Import.PlacePointer

/-!
# Moving strings and their backing memory

A string literal gets fresh storage when no address layout is chosen. A memory
owned by a string can reuse its owner, in which case both heaps update that
string in place.
-/

namespace J2L

variable {p : Placement} {w : World} {heap heap' : Heap} {cfg : Config}

@[simp] theorem pushString_size (w : World) (heap : Heap) (len : Nat) (c : Cells) (ro : Bool) :
    (pushString w heap len c ro).2.size = heap.size + 1 := by
  simp [pushString]

private theorem pure_bind {α β : Type} (a : α) (k : α → Result β) : (pure a >>= k) = k a := rfl

private theorem ok_bind {α β : Type} (a : α) (k : α → Result β) : (Result.ok a >>= k) = k a := rfl

theorem allocString_size {len : Nat} {v : Val}
    (he : allocString w heap cfg len = .ok (v, heap')) : heap.size ≤ heap'.size := by
  unfold allocString outOfMemory at he
  split at he
  · cases he; exact Nat.le_refl _
  split at he
  · split at he
    · contradiction
    split at he
    · rename_i k _
      unfold raise at he
      cases h : exceptionVal w k [] <;> rw [h] at he <;> contradiction
    · contradiction
  cases he
  simp

theorem stringObject_size {s : Val} {a : Nat}
    (he : stringObject w heap cfg s = .ok (a, heap')) : heap.size ≤ heap'.size := by
  cases s with
  | obj i =>
    simp only [stringObject] at he
    split at he
    · split at he <;> first | contradiction | cases he; exact Nat.le_refl _
    · contradiction
  | str bs =>
    simp only [stringObject] at he
    split at he <;> cases he <;> simp
  | _ => contradiction

private theorem literalCells_move (f : Nat → Nat) (xs : List (UInt8 × Nat)) (c : Cells)
    (hc : c.move f = c) :
    let cells := xs.foldl (fun d (b, k) => { d with bytes := d.bytes.insert k b }) c
    cells.move f = cells := by
  induction xs generalizing c with
  | nil => exact hc
  | cons x xs ih =>
    apply ih
    exact congrArg (fun d : Cells => { d with bytes := c.bytes.insert x.2 x.1 }) hc

namespace Placement.Good

variable (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp hn

theorem pushString (len : Nat) (c : Cells) (ro : Bool) :
    J2L.pushString w (p.heap heap) len (c.move p.addr) ro =
      Prod.map p.addr p.heap (J2L.pushString w heap len c ro) := by
  simp only [J2L.pushString, Prod.map, addr_size hn, hp.push hn, writeLE_move, HeapObject.move,
    Array.map_empty, Option.map_some, MemoryData.move, Option.map_none]

theorem allocString (cfg : Config) (len : Nat) :
    J2L.allocString w (p.heap heap) cfg len =
      (J2L.allocString w heap cfg len).move p.addr (fun (v, h) => (v.move p.addr, p.heap h)) := by
  unfold J2L.allocString outOfMemory
  split
  · rfl
  split
  · split
    · rfl
    split
    · rename_i k _
      exact raise_move p.addr _ w k []
    · rfl
  rw [show ({} : Cells) = Cells.move p.addr {} from rfl, hp.pushString hn]
  rfl

theorem stringObject (hc : cfg.Plain) (s : Val) :
    J2L.stringObject w (p.heap heap) cfg (s.move p.addr) =
      (J2L.stringObject w heap cfg s).move p.addr (fun (a, h) => (p.addr a, p.heap h)) := by
  cases s with
  | obj i =>
    simp only [Val.move, J2L.stringObject, hp.getElem? hn]
    cases heap[i]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, show (o.move p.addr).ty = o.ty from rfl]
      split <;> rfl
  | str bs =>
    simp only [Val.move, J2L.stringObject, hc.addressChoice, Option.isNone_none, Bool.true_or,
      ↓reduceIte, Result.move_ok]
    apply congrArg Result.ok
    have h := hp.pushString hn bs.length
      (bs.zipIdx.foldl (fun c (b, k) => { c with bytes := c.bytes.insert k b }) {}) true
    rw [literalCells_move p.addr bs.zipIdx {} rfl] at h
    exact h
  | _ => rfl

theorem copyString (hc : cfg.Plain) (hw : w.Closed) (src : Pointer) (len : Nat) :
    J2L.copyString w (p.heap heap) cfg (src.move p.addr) len =
      (J2L.copyString w heap cfg src len).move p.addr (fun (v, h) => (v.move p.addr, p.heap h)) := by
  unfold J2L.copyString
  rw [hp.allocString hn]
  cases ha : J2L.allocString w heap cfg len with
  | ok x =>
    obtain ⟨s, h⟩ := x
    cases s with
    | obj a =>
      have hm := hp.moveBytes (Nat.le_trans hn (allocString_size ha)) hc hw (.object a) src len
      simp only [Result.move_ok, ok_bind, Val.move]
      rw [show Pointer.object (p.addr a) = (Pointer.object a).move p.addr from rfl, hm]
      exact Result.bind_move fun _ => rfl
    | _ => rfl
  | _ => rfl

theorem memoryToString (hc : cfg.Plain) (hw : w.Closed) (m : Val) (len : Nat) :
    J2L.memoryToString w (p.heap heap) cfg (m.move p.addr) len =
      (J2L.memoryToString w heap cfg m len).move p.addr (fun (v, h) => (v.move p.addr, p.heap h)) := by
  cases m with
  | obj a =>
    simp only [J2L.memoryToString, Val.move, hp.memoryObject hn]
    cases J2L.memoryObject heap a with
    | none => rfl
    | some pair =>
      obtain ⟨_, md⟩ := pair
      simp only [Option.map_some, pure_bind, show (md.move p.addr).length = md.length from rfl,
        memoryRegion_move p.addr hc.uninitializedByte, Region.known_move,
        show (md.move p.addr).owner = md.owner.map p.addr from rfl, MemoryData.base_move]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      have copy := hp.copyString hn hc hw (.object (md.base a)) len
      cases md.owner with
      | none => exact copy
      | some o =>
        simp only [Option.map_some]
        split
        case isFalse => exact copy
        rw [hp.memoryObject hn]
        cases J2L.memoryObject heap o with
        | none => rfl
        | some pair =>
          obtain ⟨_, sd⟩ := pair
          let data := { sd with cells := writeLE sd.cells len 1 0 }
          have hs := hp.setMemory hn o data
          simp only [Option.map_some, show (sd.move p.addr).cells = sd.cells.move p.addr from rfl,
            writeLE_move]
          rw [show { sd.move p.addr with cells := (writeLE sd.cells len 1 0).move p.addr } =
            data.move p.addr from rfl, hs]
          cases he : J2L.setMemory heap o data with
          | ok h =>
            apply congrArg Result.ok
            apply Prod.ext
            · rfl
            dsimp only
            apply hp.modify (Nat.le_trans hn (setMemory_size he)) o
            intro x
            simp only [HeapObject.move]
            cases x.memory <;> rfl
          | _ => rfl
  | _ => rfl

end Placement.Good

theorem copyString_size {src : Pointer} {len : Nat} {v : Val}
    (he : copyString w heap cfg src len = .ok (v, heap')) : heap.size ≤ heap'.size := by
  unfold copyString at he
  cases ha : allocString w heap cfg len <;> rw [ha] at he <;> try contradiction
  rename_i pair
  obtain ⟨s, h⟩ := pair
  have hg := allocString_size ha
  cases s with
  | obj a =>
    simp only [ok_bind] at he
    cases hm : moveBytes w h cfg (.object a) src len <;> rw [hm] at he <;> try contradiction
    cases he
    exact Nat.le_trans hg (moveBytes_size hm)
  | _ => cases he; exact hg

theorem memoryToString_size {m v : Val} {len : Nat}
    (he : memoryToString w heap cfg m len = .ok (v, heap')) : heap.size ≤ heap'.size := by
  cases m <;> try contradiction
  rename_i a
  simp only [memoryToString, pure_bind] at he
  split at he
  case h_2 => contradiction
  rename_i _ md _
  split at he
  · contradiction
  split at he
  · cases he; exact Nat.le_refl _
  split at he
  · contradiction
  have copy := @copyString_size w heap heap' cfg (.object (md.base a)) len v
  split at he
  case h_2 => exact copy he
  rename_i o _
  split at he
  case isFalse => exact copy he
  split at he
  case h_2 => contradiction
  rename_i sd _
  cases hs : setMemory heap o { sd with cells := writeLE sd.cells len 1 0 } <;>
    rw [hs] at he <;> try contradiction
  cases he
  simpa using setMemory_size hs

end J2L
