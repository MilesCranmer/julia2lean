import Julia2Lean.Import.VectorMemory
import Julia2Lean.Import.PlaceAlgebra
import Julia2Lean.Import.VectorData

/-!
# Boxed memory with unassigned slots

A false flag leaves the reference NULL. The payload of such a slot is never read.
-/

namespace J2L.Import

variable {E : Type}

private def refSlots (val : E → Val) : Nat → List (Bool × E) → IdMap Val
  | _, [] => .empty
  | off, x :: xs =>
    let rest := refSlots val (off + 1) xs
    if x.1 then rest.insert (8 * off) (val x.2) else rest

def refCells (val : E → Val) (xs : Array (Bool × E)) : Cells :=
  { refs := refSlots val 0 xs.toList }

private theorem refSlots_before (val : E → Val) (xs : List (Bool × E)) {off i : Nat} (hi : i < off) :
    (refSlots val off xs)[8 * i]? = none := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    rw [refSlots]
    split
    · rw [IdMap.get?_insert_ne _ (by omega)]
      exact ih (by omega)
    · exact ih (by omega)

private theorem refSlots_get (val : E → Val) (xs : List (Bool × E)) (off i : Nat) (hi : i < xs.length) :
    (refSlots val off xs)[8 * (off + i)]? = if xs[i].1 then some (val xs[i].2) else none := by
  induction xs generalizing off i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [refSlots, Nat.add_zero, List.getElem_cons_zero]
      split
      · exact IdMap.get?_insert_self _ _ _
      · exact refSlots_before val xs (Nat.lt_succ_self _)
    | succ i =>
      have h := ih (off + 1) i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.add_right_comm, Nat.add_assoc] at h
      simp only [refSlots, List.getElem_cons_succ]
      split
      · rw [IdMap.get?_insert_ne _ (by omega)]
        exact h
      · exact h

theorem refCells_get [Inhabited E] (val : E → Val) (xs : Array (Bool × E)) {i : Nat} (hi : i < xs.size) :
    (refCells val xs).refs[8 * i]? = if (elem xs i).1 then some (val (elem xs i).2) else none := by
  have h := refSlots_get val xs.toList 0 i (by simpa using hi)
  rw [Array.getElem_toList, Nat.zero_add] at h
  simpa [refCells, elem, hi] using h

private theorem refSlots_set (val : E → Val) (y : E) (xs : List (Bool × E)) (off i : Nat) (hi : i < xs.length) :
    (refSlots val off xs).insert (8 * (off + i)) (val y) = refSlots val off (xs.set i (true, y)) := by
  induction xs generalizing off i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [refSlots, Nat.add_zero, List.set_cons_zero, ite_true]
      split
      · exact IdMap.insert_insert _ _ _ _
      · rfl
    | succ i =>
      have h := ih (off + 1) i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.add_right_comm, Nat.add_assoc] at h
      simp only [refSlots, List.set_cons_succ]
      split
      · rw [IdMap.insert_comm _ (by omega), h]
      · exact h

theorem refCells_set (val : E → Val) (xs : Array (Bool × E)) (y : E) {i : Nat} (hi : i < xs.size) :
    (refCells val xs).setRef (8 * i) (some (val y)) = refCells val (xs.setIfInBounds i (true, y)) := by
  have h := refSlots_set val y xs.toList 0 i (by simpa using hi)
  rw [Nat.zero_add] at h
  have none_ : (IdMap.empty : IdMap (Allocation × Offset))[8 * i]? = none := rfl
  simp only [Cells.setRef, refCells, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    Array.toList_setIfInBounds, ← h]
  rfl

theorem refCells_move (f : Nat → Nat) (val : E → Val) (xs : Array (Bool × E)) (h : ∀ e, (val e).move f = val e) :
    (refCells val xs).move f = refCells val xs := by
  have move (ys : List (Bool × E)) (off : Nat) : (refSlots val off ys).map (Val.move f) = refSlots val off ys := by
    induction ys generalizing off with
    | nil => rfl
    | cons y ys ih =>
      simp only [refSlots]
      split <;> simp only [IdMap.map_insert, ih, h]
  simp only [refCells, Cells.move, move, IdMap.map]

variable {w : World} {heap : Heap} {cfg : Config} {a : Nat} {o : HeapObject} {md : MemoryData}
  {val : E → Val} {xs : Array (Bool × E)} {i n s : Nat} {ps : List TParam} {t elemTy : JType}
  {p : Offset} {bc : Val} {checked : Bool}

theorem readElement_some [Inhabited E] (storage : md.storage = .boxed) (cells : md.cells = refCells val xs)
    (hi : i < xs.size) (ha : (elem xs i).1 = true) :
    readElement w cfg elemTy a md i = .ok (val (elem xs i).2) := by
  simp only [readElement, storage, Region.reference, memoryRegion, cells, refCells_get val xs hi, ha, ite_true]
  rfl

theorem readElement_none [Inhabited E] (storage : md.storage = .boxed) (cells : md.cells = refCells val xs)
    (hi : i < xs.size) (ha : (elem xs i).1 = false) :
    readElement w cfg elemTy a md i = raise w w.wk.undefRefError [] := by
  simp only [readElement, storage, Region.reference, memoryRegion, cells, refCells_get val xs hi, ha,
    Bool.false_eq_true, ite_false]
  rfl

/-- A reference into boxed memory, with the same access checks as for a vector. -/
structure RefAccess (w : World) (heap : Heap) (a : Nat) (o : HeapObject) (md : MemoryData) (val : E → Val)
    (xs : Array (Bool × E)) (n s : Nat) (ps : List TParam) (elemTy : JType) (p : Offset) (bc : Val)
    (checked : Bool) (i : Nat) : Prop where
  sized : Sized heap a 8 o md
  storage : md.storage = .boxed
  cells : md.cells = refCells val xs
  owner : md.owner = none
  writable : md.readOnly = false
  isRef : (n != w.wk.genericMemoryRef) = false
  parts : memoryParts w (.dt n ps) = .ok (s, elemTy)
  notAtomic : (w.symbols[s]? == some "not_atomic") = true
  boundscheck : asBool w bc = some checked
  pointer : p = ⟨8, i⟩
  inLength : i < md.length

/-- Store `y` in a slot, whether or not it was set before. -/
theorem refSet_slot (h : RefAccess w heap a o md val xs n s ps elemTy p bc checked i) (hi : i < xs.size) (y : E)
    (plain : containsAddress (val y) = false) (hy : isa w heap (val y) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (val y) (.sym s) bc =
      .ok (val y, heap.modify a fun o => { o with memory := some { md with cells := refCells val (xs.setIfInBounds i (true, y)) } }) := by
  have hn : (md.length == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt h.inLength))
  simp only [memoryRefSet, memoryAccess, refTarget, boolArg, bind, Result.bind, pure, h.isRef,
    Bool.false_eq_true, ite_false, h.sized.object, h.pointer, refIndex, h.sized.layout, h.boundscheck,
    h.parts, h.notAtomic, ite_true, bne_self_eq_false, beq_self_eq_true, hn, writeElement, plain, hy, Bool.not_true, Bool.and_false,
    h.storage, h.cells, refCells_set val xs y hi, setMemory, h.writable, h.owner]
  rfl

private theorem RefAccess.get (h : RefAccess w heap a o md val xs n s ps elemTy p bc checked i) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      readElement w cfg elemTy a md i := by
  have hn : (md.length == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt h.inLength))
  simp only [memoryRefGet, memoryAccess, refTarget, boolArg, bind, Result.bind, pure, h.isRef,
    Bool.false_eq_true, ite_false, h.sized.object, h.pointer, refIndex, h.sized.layout, h.boundscheck,
    h.parts, h.notAtomic, ite_true, bne_self_eq_false, beq_self_eq_true, hn]

theorem refGet_some [Inhabited E] (h : RefAccess w heap a o md val xs n s ps elemTy p bc checked i)
    (hi : i < xs.size) (ha : (elem xs i).1 = true) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      .ok (val (elem xs i).2) :=
  h.get.trans (readElement_some h.storage h.cells hi ha)

theorem refGet_none [Inhabited E] (h : RefAccess w heap a o md val xs n s ps elemTy p bc checked i)
    (hi : i < xs.size) (ha : (elem xs i).1 = false) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      raise w w.wk.undefRefError [] :=
  h.get.trans (readElement_none h.storage h.cells hi ha)

def stringSlot (x : Option String) : Bool × SomeString :=
  (x.isSome, ⟨_, x.getD "", rfl⟩)

def stringRef (s : SomeString) : Val := .str s.bytes

variable {data : Array (Option String)}

private theorem stringSlot_elem (hi : i < data.size) :
    elem (data.map stringSlot) i = stringSlot (elem data i) := by
  simp [elem, hi]

theorem stringGet_some (h : RefAccess w heap a o md stringRef (data.map stringSlot) n s ps elemTy p bc checked i)
    (hi : i < data.size) (ha : (elem data i).isSome = true) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      .ok (stringRef (stringSlot (elem data i)).2) := by
  rw [refGet_some h (by simpa using hi) (by rw [stringSlot_elem hi]; exact ha), stringSlot_elem hi]

theorem stringGet_none (h : RefAccess w heap a o md stringRef (data.map stringSlot) n s ps elemTy p bc checked i)
    (hi : i < data.size) (ha : ¬(elem data i).isSome = true) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      raise w w.wk.undefRefError [] :=
  refGet_none h (by simpa using hi) (by rw [stringSlot_elem hi]; exact Bool.eq_false_iff.mpr ha)

theorem stringSet (h : RefAccess w heap a o md stringRef (data.map stringSlot) n s ps elemTy p bc checked i)
    (hi : i < data.size) (y : SomeString) (hy : isa w heap (.str y.bytes) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.str y.bytes) (.sym s) bc =
      .ok (.str y.bytes, heap.modify a fun o => { o with
        memory := some { md with cells := refCells stringRef ((data.setIfInBounds i (some y.text)).map stringSlot) } }) := by
  have hs : (data.setIfInBounds i (some y.text)).map stringSlot = (data.map stringSlot).setIfInBounds i (true, ⟨_, y.text, rfl⟩) := by
    simp [stringSlot]
  have hv : stringRef ⟨_, y.text, rfl⟩ = .str y.bytes := congrArg Val.str y.same.symm
  have set := refSet_slot (cfg := cfg) (t := t) h (by simpa using hi) ⟨_, y.text, rfl⟩ rfl (hv ▸ hy)
  rwa [hv, ← hs] at set

/-- A symbol number is meaningful only in the world that supplied it. -/
def symbolData (xs : Array (Option (SomeSymbol w))) : Array (Option JuliaSymbol) :=
  xs.map fun x => x.map fun s => ⟨s.name⟩

def symbolSlot (x : Option (SomeSymbol w)) : Bool × Option (SomeSymbol w) := (x.isSome, x)

def symbolRef (x : Option (SomeSymbol w)) : Val := .sym ((x.map SomeSymbol.id).getD 0)

section
variable {raw : Array (Option (SomeSymbol w))}

private theorem symbolSlot_elem (hi : i < (symbolData raw).size) :
    elem (raw.map symbolSlot) i = symbolSlot (elem raw i) := by
  have hi' : i < raw.size := by simpa [symbolData] using hi
  simp [elem, hi']

theorem symbolData_elem (hi : i < (symbolData raw).size) :
    elem (symbolData raw) i = (elem raw i).map (fun s => JuliaSymbol.mk s.name) := by
  have hi' : i < raw.size := by simpa [symbolData] using hi
  simp [elem, symbolData, hi']

/-- Even an unused payload must be a symbol of this world. The readable name of an unset slot is empty. -/
def symbolAt (raw : Array (Option (SomeSymbol w))) (i : Nat) (d : SomeSymbol w) : SomeSymbol w where
  id := ((elem raw i).getD d).id
  name := ((elem (symbolData raw) i).getD ⟨d.name⟩).name
  known := by
    by_cases hi : i < (symbolData raw).size
    · rw [symbolData_elem hi]
      cases elem raw i with
      | none => exact d.known
      | some s => exact s.known
    · have hn : ¬i < raw.size := by simpa [symbolData] using hi
      simp [elem, symbolData, hn]
      exact d.known

def symbolName (data : Array (Option JuliaSymbol)) (i : Nat) : String :=
  ((elem data i).getD ⟨""⟩).name

theorem symbolGet_some [Inhabited (SomeSymbol w)]
    (h : RefAccess w heap a o md symbolRef (raw.map symbolSlot) n s ps elemTy p bc checked i)
    (hi : i < (symbolData raw).size) (ha : (elem (symbolData raw) i).isSome = true) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      .ok (.sym ((elem raw i).getD default).id) := by
  rw [symbolData_elem hi, Option.isSome_map] at ha
  rw [refGet_some h (by simpa [symbolData] using hi) (by rw [symbolSlot_elem hi]; exact ha), symbolSlot_elem hi]
  cases hx : elem raw i <;> simp_all [symbolSlot, symbolRef]

theorem symbolGet_none
    (h : RefAccess w heap a o md symbolRef (raw.map symbolSlot) n s ps elemTy p bc checked i)
    (hi : i < (symbolData raw).size) (ha : ¬(elem (symbolData raw) i).isSome = true) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.pointer t (.object a) p, .obj a]) (.sym s) bc =
      raise w w.wk.undefRefError [] := by
  rw [symbolData_elem hi, Option.isSome_map] at ha
  exact refGet_none h (by simpa [symbolData] using hi) (by rw [symbolSlot_elem hi]; exact Bool.eq_false_iff.mpr ha)

end

end J2L.Import
