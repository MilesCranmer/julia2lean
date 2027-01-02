import Julia2Lean.Import.VectorMemory

/-! References to union elements hold an element index, even when the payload has nonzero size.
The allocation includes one selector byte per slot after all the payloads. -/

namespace J2L.Import.Indexed

variable {w : World} {heap : Heap} {cfg : Config} {a size : Nat} {o : HeapObject} {md : MemoryData}

structure Memory (heap : Heap) (a size : Nat) (o : HeapObject) (md : MemoryData) : Prop where
  object : memoryObject heap a = some (o, md)
  layout : md.layout a = none
  fits : (size + 1) * md.length ≤ 2 ^ 41

private theorem Memory.length_le (h : Memory heap a size o md) : md.length ≤ 2 ^ 41 :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h.fits

theorem Memory.refIndex_eq (h : Memory heap a size o md) {t : JType} {j : Nat} (hj : j ≤ md.length) :
    refIndex md a (.bits t 64 (BitVec.ofNat 64 j)) = .ok j := by
  have := h.length_le
  simp [refIndex, h.layout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]

private theorem Memory.refPointer_eq (h : Memory heap a size o md) (i : Nat) :
    refPointer md a i = .raw i := by simp [refPointer, h.layout]

section
variable {n k : Nat} {ps : List TParam} {t : JType} {p : BitVec 64} {i : BitVec 64} {bc : Val} {checked : Bool} {j K : Nat}

/-- `memoryref(ref, i)`, where `ref` is at element `j`: a reference to element `K`. -/
theorem refNew_ref (h : Memory heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some checked) (hp : p = BitVec.ofNat 64 j) (hj : j ≤ md.length)
    (hK : (K : Int) = j + i.toInt - 1) (hlt : K < md.length) :
    memoryRefNew w heap cfg [.struct_ (.dt n ps) [.bits t 64 p, .obj a], .bits (.dt k []) 64 i, bc] =
      .ok (.struct_ (.dt n ps) [ptrVal w (.raw K), .obj a]) := by
  have hl := h.length_le
  have e : (j + ((i.toInt - 1) % 2 ^ 64).toNat) % 2 ^ 64 = K := by omega
  subst hp
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, hn, ite_true, Bool.false_eq_true, ite_false,
    h.object, h.refIndex_eq hj, e, Nat.not_le_of_lt hlt, h.refPointer_eq]

theorem refNew_ref_out (h : Memory heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some true) (hp : p = BitVec.ofNat 64 j) (hj : j ≤ md.length)
    (hK : ¬(1 ≤ j + i.toInt ∧ j + i.toInt ≤ md.length)) :
    memoryRefNew w heap cfg [.struct_ (.dt n ps) [.bits t 64 p, .obj a], .bits (.dt k []) 64 i, bc] =
      boundsError w (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.bits (.dt k []) 64 i) := by
  have hl := h.length_le
  have hi := i.toInt_lt
  have hi' := i.le_toInt
  have e : md.length ≤ (j + ((i.toInt - 1) % 2 ^ 64).toNat) % 2 ^ 64 := by omega
  subst hp
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, hn, ite_true, Bool.false_eq_true, ite_false,
    h.object, h.refIndex_eq hj, e]

/-- `memoryref(mem, i)`. -/
theorem refNew_memory (h : Memory heap a size o md) (ho : o.ty = .dt n ps) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some checked) (hK : (K : Int) = i.toInt - 1) (hlt : K < md.length) :
    memoryRefNew w heap cfg [.obj a, .bits (.dt k []) 64 i, bc] =
      .ok (.struct_ (.dt w.wk.genericMemoryRef ps) [ptrVal w (.raw K), .obj a]) := by
  have hl := h.length_le
  have e : ((i.toInt - 1) % 2 ^ 64).toNat = K := by omega
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, ite_true, ite_false,
    h.object, ho, e, Nat.not_le_of_lt hlt, h.refPointer_eq]

theorem refNew_memory_out (h : Memory heap a size o md) (_ho : o.ty = .dt n ps) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some true) (hK : ¬(1 ≤ i.toInt ∧ i.toInt ≤ md.length)) :
    memoryRefNew w heap cfg [.obj a, .bits (.dt k []) 64 i, bc] = boundsError w (.obj a) (.bits (.dt k []) 64 i) := by
  have hl := h.length_le
  have hi := i.toInt_lt
  have hi' := i.le_toInt
  have e : md.length ≤ ((i.toInt - 1) % 2 ^ 64).toNat := by omega
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, ite_true, h.object, e]

theorem refOffset (h : Memory heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false)
    (hp : p = BitVec.ofNat 64 j) (hj : j ≤ md.length) :
    memoryRefOffset w heap (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) = .ok (intVal w (j + 1)) := by
  subst hp
  simp only [memoryRefOffset, refTarget, bind, Result.bind, pure, hn, Bool.false_eq_true, ite_false, h.object,
    h.refIndex_eq hj]

end

end J2L.Import.Indexed
