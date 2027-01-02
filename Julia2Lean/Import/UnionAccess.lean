import Julia2Lean.Import.UnionCells
import Julia2Lean.Import.UnionMemory

namespace J2L.Import.Indexed

variable {w : World} {heap : Heap} {cfg : Config} {a : Nat} {o : HeapObject} {md : MemoryData}

section
variable {E : Type} [Inhabited E] {C : Packing E} {ts : List JType} {ls : List Layout} {val : E → Val} {c : Cells} {off : Nat} {xs : Array E}
  {n s : Nat} {ps : List TParam} {t elemTy : JType} {p : BitVec 64} {bc : Val} {checked : Bool} {i K : Nat}

/-- What a load and a store have in common: the reference is to element `K`, which is element `i` of `xs`. -/
structure Access (w : World) (heap : Heap) (a : Nat) (o : HeapObject) (md : MemoryData) (C : Packing E) (ts : List JType) (ls : List Layout) (val : E → Val)
    (c : Cells) (off : Nat) (xs : Array E) (n s : Nat) (ps : List TParam) (elemTy : JType) (p : BitVec 64) (bc : Val)
    (checked : Bool) (i K : Nat) : Prop where
  sized : Memory heap a C.width o md
  stores : C.Stores w ts ls val
  plain : Cells.Fit (C.width + 1) (.union C.width ts ls) c
  storage : md.storage = .union C.width ts ls
  cells : md.cells = C.fill md.length c off xs
  owner : md.owner = none
  writable : md.readOnly = false
  isRef : (n != w.wk.genericMemoryRef) = false
  parts : memoryParts w (.dt n ps) = .ok (s, elemTy)
  notAtomic : (w.symbols[s]? == some "not_atomic") = true
  boundscheck : asBool w bc = some checked
  pointer : p = BitVec.ofNat 64 K
  isElement : K = off + i
  inLength : K < md.length

omit [Inhabited E] in
private theorem Access.access (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K)
    (op : String) (loading writing : Bool) :
    memoryAccess w heap cfg op loading writing (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.sym s) bc =
      .ok (elemTy, a, md, K, checked, false) := by
  have hp := h.pointer
  subst hp
  simp only [memoryAccess, refTarget, boolArg, bind, Result.bind, pure, h.isRef, Bool.false_eq_true, ite_false,
    h.sized.object, h.sized.refIndex_eq (Nat.le_of_lt h.inLength), h.boundscheck, h.parts, h.notAtomic, ite_true,
    bne_self_eq_false]

omit [Inhabited E] in
private theorem Access.nonempty (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K) :
    (md.length == 0) = false := by
  have := h.inLength
  simp only [beq_eq_false_iff_ne]
  omega

omit [Inhabited E] in
private theorem Access.set (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with
        memory := some { md with zeroinit := false, cells := C.put md.length (C.fill md.length c off xs) K x } }) := by
  have he := Packing.write h.stores heap "memoryrefset!" elemTy a h.storage
    (h.cells ▸ Packing.fit_fill h.plain C md.length off xs) h.owner h.writable h.inLength x hx
  simp only [memoryRefSet, h.access, bind, Result.bind, pure, h.nonempty, Bool.false_eq_true, ite_false, he, h.cells]

theorem refGet (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K) (hi : i < xs.size) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.sym s) bc = .ok (val (elem xs i)) := by
  have e : elem xs i = xs[i] := by simp [elem, hi]
  have hr : readElement w cfg elemTy a md K = .ok (val xs[i]) := by
    rw [h.isElement]
    exact Packing.read h.stores cfg elemTy a h.storage h.plain h.cells hi (h.isElement ▸ h.inLength)
  simp only [memoryRefGet, h.access, bind, Result.bind, h.nonempty, Bool.false_eq_true, ite_false, e, hr]

omit [Inhabited E] in
/-- Store `x` in the place of an element. -/
theorem refSet (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K) (hi : i < xs.size) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with
        memory := some { md with
          zeroinit := false
          cells := C.fill md.length c off (xs.setIfInBounds i x) } }) := by
  rw [h.set x hx, h.isElement, Packing.put_fill_set h.stores _ off xs hi, Array.setIfInBounds, dite_eq_left hi]

omit [Inhabited E] in
/-- Store `x` right after the elements. -/
theorem refSet_push (h : Access w heap a o md C ts ls val c off xs n s ps elemTy p bc checked i K) (hi : i = xs.size) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with
        memory := some { md with
          zeroinit := false
          cells := C.fill md.length c off (xs.push x) } }) := by
  rw [h.set x hx, h.isElement, hi, Packing.put_fill_push]

end

end J2L.Import.Indexed
