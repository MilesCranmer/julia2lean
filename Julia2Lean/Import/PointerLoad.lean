import Julia2Lean.Import.VectorSteps
import Julia2Lean.Import.StringCompare
import Julia2Lean.Import.Data

/-! # Loading an element through a pointer into memory -/

namespace J2L.Import

private theorem move_object (cfg : Config) (a : Nat) (p : Offset) (d : Int) :
    ∃ q, cfg.movePointer (.addr (.object a) p) d = .ok (.addr (.object a) q) ∧
      q.bytes = ((Int.ofNat p.bytes + d) % 2 ^ 64).toNat := by
  unfold Config.movePointer
  split
  · rename_i h
    have hd := eq_of_beq h
    refine ⟨p, rfl, ?_⟩
    have hlt : p.bytes < 2 ^ 64 := Nat.mod_lt _ (by decide)
    rw [hd, Int.ofNat_eq_natCast]
    omega
  · refine ⟨⟨1, ((Int.ofNat p.bytes + d) % 2 ^ 64).toNat⟩, rfl, ?_⟩
    simp only [Offset.bytes, Nat.one_mul]
    omega

variable {w : World} {heap : Heap} {cfg : Config} {bindings : List (Nat × Nat)}
    {E : Type} [inst : Inhabited E] {C : Coding E} {l : Layout} {val : E → Val}
    {a : Nat} {o : HeapObject} {md : MemoryData} {c : Cells} {off : Nat} {xs : Array E} {i : Nat}
    {t it ety : JType} {p : Offset} {idx : BitVec 64} {align : Val} {alignment : BitVec 64} {size stride : Nat}

/-- Byte displacements use the same wrapping arithmetic as Julia's unsigned integers. -/
theorem builtin_pointerAdd {x y : BitVec 64} (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.uint64 []) :
    builtin w heap cfg .add_ptr [.pointer t (.object a) ⟨1, x.toNat⟩, .bits it 64 y] none bindings =
      .ok (.value (.pointer t (.object a) ⟨1, (x + y).toNat⟩) heap) := by
  subst t it
  change (pointerOffset w cfg "add_ptr" false (.pointer (.dt w.wk.ptr [.ty ety]) (.object a) ⟨1, x.toNat⟩)
    (.bits (.dt w.wk.uint64 []) 64 y)).bind (fun v => .ok (BuiltinAction.value v heap)) = _
  simp only [pointerOffset, ptrArg, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false, bind, Result.bind,
    pure, Config.movePointer, Offset.bytes, Nat.one_mul, Nat.mod_eq_of_lt x.isLt, Int.ofNat_eq_natCast, BitVec.toNat_add]
  have := x.isLt
  by_cases h : y.toNat = 0 <;> simp [h, Pointer.val] <;> omega

theorem builtin_pointerAdd_zero {y : BitVec 64} (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.uint64 []) :
    builtin w heap cfg .add_ptr [.pointer t (.object a) ⟨1, 0⟩, .bits it 64 y] none bindings =
      .ok (.value (.pointer t (.object a) ⟨1, y.toNat⟩) heap) := by
  have add := builtin_pointerAdd (w := w) (heap := heap) (cfg := cfg) (bindings := bindings) (a := a) (x := 0) (y := y) ht hit
  rw [show (0 : BitVec 64) + y = y from BitVec.zero_add y] at add
  exact add

theorem builtin_pointerAdd_nat {j : Nat} {y : BitVec 64} (hj : j < 2 ^ 64) (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.uint64 []) :
    builtin w heap cfg .add_ptr [.pointer t (.object a) ⟨1, j⟩, .bits it 64 y] none bindings =
      .ok (.value (.pointer t (.object a) ⟨1, (BitVec.ofNat 64 j + y).toNat⟩) heap) := by
  have add := builtin_pointerAdd (w := w) (heap := heap) (cfg := cfg) (bindings := bindings) (a := a) (x := BitVec.ofNat 64 j) (y := y) ht hit
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at add

theorem builtin_pointerSub {x y : BitVec 64} (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.uint64 []) :
    builtin w heap cfg .sub_ptr [.pointer t (.object a) ⟨1, x.toNat⟩, .bits it 64 y] none bindings =
      .ok (.value (.pointer t (.object a) ⟨1, (x - y).toNat⟩) heap) := by
  subst t it
  change (pointerOffset w cfg "sub_ptr" true (.pointer (.dt w.wk.ptr [.ty ety]) (.object a) ⟨1, x.toNat⟩)
    (.bits (.dt w.wk.uint64 []) 64 y)).bind (fun v => .ok (BuiltinAction.value v heap)) = _
  simp only [pointerOffset, ptrArg, beq_self_eq_true, ite_true, bind, Result.bind, pure, Config.movePointer,
    Offset.bytes, Nat.one_mul, Nat.mod_eq_of_lt x.isLt, Int.ofNat_eq_natCast, BitVec.toNat_sub]
  have := x.isLt
  by_cases h : y.toNat = 0 <;> simp [h, Pointer.val] <;> omega

theorem byteIndex (x : BitVec 64) (h : 1 ≤ x.toInt) :
    (x - 1).toNat % 2 ^ 64 = 0 + index x := by
  rw [Nat.mod_eq_of_lt (x - 1).isLt, BitVec.toNat_sub]
  unfold index
  rw [BitVec.toInt_eq_toNat_cond] at *
  have := x.isLt
  have one : (1 : BitVec 64).toNat = 1 := rfl
  split at h <;> omega

theorem builtin_pointerLoad
    (S : C.Stores w l val) (hfit : Cells.Fit C.size l c) (hc : md.cells = C.fill c off xs)
    (ho : memoryObject heap a = some (o, md)) (r : Reachable w a) (hi : i < xs.size)
    (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.int64 []) (ha : align = .bits it 64 alignment)
    (hany : typeEgal [] ety (.dt w.wk.any []) = false)
    (hs : pointerStride w "pointerref" ety = .ok (size, stride, l))
    (hoff : ((Int.ofNat p.bytes + (idx.toInt - 1) * Int.ofNat stride) % 2 ^ 64).toNat = C.size * (off + i))
    (hb : C.size * (off + i) + size ≤ md.extent) :
    builtin w heap cfg .pointerref [.pointer t (.object a) p, .bits it 64 idx, align] none bindings =
      .ok (.value (val (elem xs i)) heap) := by
  subst t it align
  obtain ⟨q, hm, hq⟩ := move_object cfg a p ((idx.toInt - 1) * Int.ofNat stride)
  have hp : place w heap (.addr (.object a) q) size = .ok (.memory a md (C.size * (off + i))) := by
    have hbound : ∀ nul, C.size * (off + i) + size ≤ md.extent + nul := fun _ => Nat.le_trans hb (Nat.le_add_right _ _)
    simp [place, hq.trans hoff, ho, r.noFlag, hbound, pure]
  have hd : decode w (memoryRegion cfg a md) (C.size * (off + i)) l = .ok (some (val (elem xs i))) := by
    apply S.decode_element (c := md.cells) (hc ▸ Coding.fit_fill S hfit off xs) rfl rfl rfl
    rw [hc, show elem xs i = xs[i] by simp [elem, hi]]
    exact Coding.fill_there S c off xs hi
  change (pointerRef w heap cfg (.pointer (.dt w.wk.ptr [.ty ety]) (.object a) p)
    (.bits (.dt w.wk.int64 []) 64 idx) (.bits (.dt w.wk.int64 []) 64 alignment)).bind
    (fun v => .ok (BuiltinAction.value v heap)) = _
  simp only [pointerRef, ptrArg, int64Arg, beq_self_eq_true, ite_true, bind, Result.bind, pure, hany,
    Bool.false_eq_true, ite_false, hs, hm, hp, Place.region, hd]

theorem builtin_pointerLoad_index
    (S : C.Stores w l val) (hfit : Cells.Fit C.size l c) (hc : md.cells = C.fill c off xs)
    (ho : memoryObject heap a = some (o, md)) (r : Reachable w a) (hi : i < xs.size)
    (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.int64 []) (ha : align = .bits it 64 alignment)
    (hany : typeEgal [] ety (.dt w.wk.any []) = false)
    (hs : pointerStride w "pointerref" ety = .ok (size, stride, l))
    {K : Nat} (hk : K = off + i) (hoff : Int.ofNat p.index + (idx.toInt - 1) = Int.ofNat K)
    (hstride : stride = C.size) (hp : p.stride = C.size) (hlt : C.size * K < 2 ^ 64)
    (hin : K < md.length) (hel : md.storage.elsize = C.size) (hsize : size = C.size) :
    builtin w heap cfg .pointerref [.pointer t (.object a) p, .bits it 64 idx, align] none bindings =
      .ok (.value (val (elem xs i)) heap) := by
  refine builtin_pointerLoad S hfit hc ho r hi ht hit ha hany hs ?_ ?_
  · have he : (↑(C.size * p.index) : Int) + (idx.toInt - 1) * ↑C.size = ↑(C.size * K) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm (idx.toInt - 1), ← Int.mul_add]
      exact congrArg (fun n : Int => ↑C.size * n) hoff
    rw [Offset.bytes, hp, hstride, ← hk, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    omega
  · rw [← hk, hsize, ← Nat.mul_succ, MemoryData.extent, hel, Nat.mul_comm md.length]
    exact Nat.le_trans (Nat.mul_le_mul_left C.size hin) (Nat.le_add_right _ _)

/-- A load at the pointer itself. Julia wraps byte offsets to the pointer width. -/
theorem builtin_pointerLoad_here
    (S : C.Stores w l val) (hfit : Cells.Fit C.size l c) (hc : md.cells = C.fill c off xs)
    (ho : memoryObject heap a = some (o, md)) (r : Reachable w a) (hi : i < xs.size)
    (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.int64 []) (ha : align = .bits it 64 alignment)
    (hany : typeEgal [] ety (.dt w.wk.any []) = false)
    (hs : pointerStride w "pointerref" ety = .ok (size, stride, l))
    (hidx : idx = 1) (hp : p.stride = 1) (hsize : size = 1) (hbyte : C.size = 1)
    (hel : md.storage.elsize = 1) (hk : p.index % 2^64 = off + i) (hin : off + i < md.length) :
    builtin w heap cfg .pointerref [.pointer t (.object a) p, .bits it 64 idx, align] none bindings =
      .ok (.value (val (elem xs i)) heap) := by
  refine builtin_pointerLoad S hfit hc ho r hi ht hit ha hany hs ?_ ?_
  · rw [hidx, show (1 : BitVec 64).toInt = 1 by decide, Int.sub_self, Int.zero_mul, Int.add_zero,
      hbyte, Nat.one_mul, Offset.bytes, hp, Nat.one_mul]
    have bound : Int.ofNat (p.index % 2 ^ 64) < 2 ^ 64 := Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))
    have pos : 0 ≤ Int.ofNat (p.index % 2 ^ 64) := Int.natCast_nonneg _
    rw [Int.emod_eq_of_lt pos bound]
    exact hk
  · rw [hsize, hbyte, Nat.one_mul, MemoryData.extent, hel, Nat.mul_one]
    omega

/-! ## Numbers of several bytes

Julia reads the bytes of a string or a byte vector also as wider numbers, for example to hash them. -/

/-- The `k` bytes from element `i` on as one number of `n` bits, with the first byte lowest. -/
def loadWord (xs : Array (BitVec 8)) (i k n : Nat) : BitVec n :=
  BitVec.ofNat n ((xs.map UInt8.ofBitVec).littleEndian i k)

theorem readWord {xs : Array (BitVec 8)} {x : Array UInt8} (i k n : Nat) (hx : xs.map UInt8.ofBitVec = x) :
    loadWord xs i k n = BitVec.ofNat n (x.littleEndian i k) := by
  rw [loadWord, hx]

theorem readWord_byte (x : Array UInt8) (i : Int64) :
    BitVec.ofNat 8 (x.littleEndian (i.toInt.toNat - 1) 1) = (x.getAt i).toBitVec := by
  change BitVec.ofNat 8 ((x.getAt i).toNat + 0) = _
  rw [Nat.add_zero]
  exact (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)

private theorem readLE_bytes (r : Region) (xs : Array (BitVec 8)) : ∀ (k base i : Nat), i + k ≤ xs.size →
    (∀ j < k, r.byte (base + j) = (elem xs (i + j)).toNat) → readLE r base k = (xs.map UInt8.ofBitVec).littleEndian i k
  | 0, _, _, _, _ => rfl
  | k + 1, base, i, hi, h => by
    have h0 : r.byte base = (elem xs i).toNat := h 0 (Nat.zero_lt_succ k)
    have rest := readLE_bytes r xs k (base + 1) (i + 1) (by omega) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show base + 1 + j = base + (j + 1) by omega, show i + 1 + j = i + (j + 1) by omega]
    have he : (elem xs i).toNat = ((xs.map UInt8.ofBitVec).getD i 0).toNat := by
      have hlt : i < xs.size := by omega
      simp [elem, hlt]
    rw [readLE, h0, rest, he]; rfl

theorem ofNat_toNat_self (n : Nat) (x : BitVec n) : BitVec.ofNat n x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The one-based position among single bytes of element `idx` of `stride` bytes, at `d` bytes behind the first byte. -/
def wordStart (d idx stride : BitVec 64) : BitVec 64 := d + (idx - 1#64) * stride + 1#64

/-- Where a load of `k` bytes reads, as the one-based position `b` among `size` bytes that start at byte `off`.
The pointer is `d` bytes behind the first of them. -/
theorem wordPosition {p : Offset} {idx y d b : BitVec 64} {stride k off size : Nat}
    (hp : p.stride = 1) (hy : BitVec.ofNat 64 p.index = y) (hd : d + BitVec.ofNat 64 off = y)
    (hb : b = wordStart d idx (BitVec.ofNat 64 stride))
    (inside : 1 ≤ b.toInt ∧ b.toInt + (k : Int) ≤ (size : Int) + 1) (hs : off + b.toNat ≤ 2 ^ 64) :
    ((Int.ofNat p.bytes + (idx.toInt - 1) * Int.ofNat stride) % 2 ^ 64).toNat = off + index b ∧ index b + k ≤ size := by
  have he : ((Int.ofNat p.bytes + (idx.toInt - 1) * Int.ofNat stride) % 2 ^ 64).toNat = (b - 1 + BitVec.ofNat 64 off).toNat := by
    rw [hb, wordStart, show (1 : BitVec 64) = 1#64 from rfl, BitVec.add_sub_cancel, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 off), ← BitVec.add_assoc, hd, ← hy,
      show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, ← BitVec.toNat_ofInt]
    congr 1
    rw [Offset.bytes, hp, Nat.one_mul, BitVec.ofInt_add, BitVec.ofInt_mul, Int.sub_eq_add_neg, BitVec.ofInt_add,
      BitVec.ofInt_toInt, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
    congr 1
    exact BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨h, h'⟩ := inside
  have := b.isLt
  have one : (1 : BitVec 64).toNat = 1 := rfl
  rw [he, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, one]
  unfold index
  rw [BitVec.toInt_eq_toNat_cond] at *
  split at h <;> constructor <;> omega

theorem distance_start (o : BitVec 64) : BitVec.ofNat 64 0 + o = o := BitVec.zero_add o
theorem distance_all (y : BitVec 64) : y + BitVec.ofNat 64 0 = y := BitVec.add_zero y
theorem distance_sum (d o : BitVec 64) : d + o = o + d := BitVec.add_comm d o
theorem distance_any (y o : BitVec 64) : y - o + o = y := BitVec.sub_add_cancel y o

theorem position_small (b : BitVec 64) : 0 + b.toNat ≤ 2 ^ 64 := by have := b.isLt; omega

/-- Loading a number of `k` bytes that lie inside the elements of a memory of bytes. -/
theorem builtin_wordLoad {tag : JType} {xs : Array (BitVec 8)} {k n : Nat}
    (ho : memoryObject heap a = some (o, md)) (hm : md.storage = .inline 1 (.bits tag 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hfit : Cells.Fit 1 (.bits tag 8) c) (r : Reachable w a)
    (ht : t = .dt w.wk.ptr [.ty ety]) (hit : it = .dt w.wk.int64 []) (ha : align = .bits it 64 alignment)
    (hany : typeEgal [] ety (.dt w.wk.any []) = false) (hp : isPointerType w ety = false)
    (hs : pointerStride w "pointerref" ety = .ok (k, stride, .bits ety n)) (hn : (n + 7) / 8 = k)
    (hoff : ((Int.ofNat p.bytes + (idx.toInt - 1) * Int.ofNat stride) % 2 ^ 64).toNat = off + i)
    (hi : i + k ≤ xs.size) (hl : off + i + k ≤ md.length) :
    builtin w heap cfg .pointerref [.pointer t (.object a) p, .bits it 64 idx, align] none bindings =
      .ok (.value (.bits ety n (loadWord xs i k n)) heap) := by
  subst t it align
  obtain ⟨q, hmove, hq⟩ := move_object cfg a p ((idx.toInt - 1) * Int.ofNat stride)
  obtain ⟨b, hload, hbytes⟩ := load_fill (cfg := cfg) (a := a) w hc hfit hi
  rw [readLE_bytes b xs k _ i hi hbytes] at hload
  have hplace : place w heap (.addr (.object a) q) k = .ok (.memory a md (off + i)) := by
    have hbound : ∀ nul, off + i + k ≤ md.extent + nul := by
      intro nul
      simp only [MemoryData.extent, hm, ElementStorage.elsize, Nat.mul_one, Nat.add_zero]
      omega
    simp [place, hq.trans hoff, ho, r.noFlag, hbound, pure]
  change (pointerRef w heap cfg (.pointer (.dt w.wk.ptr [.ty ety]) (.object a) p)
    (.bits (.dt w.wk.int64 []) 64 idx) (.bits (.dt w.wk.int64 []) 64 alignment)).bind
    (fun v => .ok (BuiltinAction.value v heap)) = _
  simp only [pointerRef, ptrArg, int64Arg, beq_self_eq_true, ite_true, bind, Result.bind, pure, hany,
    Bool.false_eq_true, ite_false, hs, hmove, hplace, Place.region, decode, hp, hn, hload]
  rfl

end J2L.Import
