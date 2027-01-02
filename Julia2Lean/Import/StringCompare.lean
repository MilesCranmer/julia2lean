import Julia2Lean.Import.VectorCopy

/-! # Comparing and searching byte ranges in memory -/

namespace J2L.Import

variable {w : World} {heap : Heap} {cfg : Config}

section
variable (sizes : MemcmpSizes) (n : Nat) (d : BitVec 32)

private theorem memcmp_sign :
    ((memcmpResult sizes n d).toInt < 0 ↔ d.toInt < 0) ∧
    (0 < (memcmpResult sizes n d).toInt ↔ 0 < d.toInt) := by
  cases sizes with
  | none => exact ⟨Iff.rfl, Iff.rfl⟩
  | some size =>
    have neg : (BitVec.ofNat 32 (4294967295 - (size n true).val)).toInt < 0 := by
      have : (size n true).val < 2147483648 := (size n true).isLt
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      split <;> omega
    have pos : 0 < (BitVec.ofNat 32 ((size n false).val + 1)).toInt := by
      have : (size n false).val < 2147483647 := (size n false).isLt
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      split <;> omega
    simp only [memcmpResult]
    split
    · omega
    · split
      · omega
      · rw [show (0 : BitVec 32).toInt = 0 by rfl]; omega

@[simp] theorem memcmp_lt : (memcmpResult sizes n d).toInt < 0 ↔ d.toInt < 0 :=
  (memcmp_sign sizes n d).1
@[simp] theorem lt_memcmp : 0 < (memcmpResult sizes n d).toInt ↔ 0 < d.toInt :=
  (memcmp_sign sizes n d).2
@[simp] theorem memcmp_le : (memcmpResult sizes n d).toInt ≤ 0 ↔ d.toInt ≤ 0 := by
  have := lt_memcmp sizes n d
  omega
@[simp] theorem le_memcmp : 0 ≤ (memcmpResult sizes n d).toInt ↔ 0 ≤ d.toInt := by
  have := memcmp_lt sizes n d
  omega
@[simp] theorem memcmp_eq : memcmpResult sizes n d = 0 ↔ d = 0 := by
  have := memcmp_sign sizes n d
  have zero : (0 : BitVec 32).toInt = 0 := rfl
  constructor
  · intro h
    rw [h, zero] at this
    apply BitVec.eq_of_toInt_eq
    omega
  · intro h
    rw [h, zero] at this
    apply BitVec.eq_of_toInt_eq
    rw [h]
    omega
@[simp] theorem memcmp_zero : memcmpResult sizes n 0 = 0 := (memcmp_eq sizes n 0).mpr rfl
@[simp] theorem eq_memcmp : 0 = memcmpResult sizes n d ↔ 0 = d := by
  rw [eq_comm, memcmp_eq, eq_comm]
@[simp] theorem memcmp_nat_eq : (memcmpResult sizes n d).toNat = 0 ↔ d.toNat = 0 := by
  change (memcmpResult sizes n d).toNat = (0 : BitVec 32).toNat ↔ d.toNat = (0 : BitVec 32).toNat
  rw [BitVec.toNat_inj, BitVec.toNat_inj, memcmp_eq]

@[simp] theorem memcmp_wide_eq : (memcmpResult sizes n d).signExtend 64 = 0 ↔ d.signExtend 64 = 0 := by
  have h (b : BitVec 32) : b.signExtend 64 = 0 ↔ b = 0 := by
    constructor
    · intro e
      apply BitVec.eq_of_toInt_eq
      rw [← BitVec.toInt_signExtend_of_le (show 32 ≤ 64 by decide), e]
      rfl
    · rintro rfl; rfl
  rw [h, h, memcmp_eq]

end

/-- A helper can pass the number on to a caller that only tests its sign. -/
def withMagnitude (sizes : MemcmpSizes) (n : Nat) (d : Int32) : Int32 :=
  Int32.ofBitVec (memcmpResult sizes n d.toBitVec)

/-! A test of a value that two branches share, as a test in each branch. -/

theorem choice_lt {α : Type} [LT α] (p : Prop) [Decidable p] (x y k : α) :
    (if p then x else y) < k ↔ if p then x < k else y < k := by split <;> rfl

theorem lt_choice {α : Type} [LT α] (p : Prop) [Decidable p] (x y k : α) :
    k < (if p then x else y) ↔ if p then k < x else k < y := by split <;> rfl

theorem choice_le {α : Type} [LE α] (p : Prop) [Decidable p] (x y k : α) :
    (if p then x else y) ≤ k ↔ if p then x ≤ k else y ≤ k := by split <;> rfl

theorem le_choice {α : Type} [LE α] (p : Prop) [Decidable p] (x y k : α) :
    k ≤ (if p then x else y) ↔ if p then k ≤ x else k ≤ y := by split <;> rfl

theorem choice_eq {α : Type} (p : Prop) [Decidable p] (x y k : α) :
    (if p then x else y) = k ↔ if p then x = k else y = k := by split <;> rfl

section
variable (sizes : MemcmpSizes) (n : Nat) (x : Int32)

theorem magnitude_lt : withMagnitude sizes n x < 0 ↔ x < 0 := by
  simp only [Int32.lt_iff_toInt_lt, Int32.toInt_zero, withMagnitude, Int32.toInt_ofBitVec,
    memcmp_lt, Int32.toInt_toBitVec]
theorem lt_magnitude : 0 < withMagnitude sizes n x ↔ 0 < x := by
  simp only [Int32.lt_iff_toInt_lt, Int32.toInt_zero, withMagnitude, Int32.toInt_ofBitVec,
    lt_memcmp, Int32.toInt_toBitVec]
theorem magnitude_le : withMagnitude sizes n x ≤ 0 ↔ x ≤ 0 := by
  simp only [← Int32.not_lt, lt_magnitude]
theorem le_magnitude : 0 ≤ withMagnitude sizes n x ↔ 0 ≤ x := by
  simp only [← Int32.not_lt, magnitude_lt]
theorem magnitude_eq : withMagnitude sizes n x = 0 ↔ x = 0 := by
  rw [← Int32.toBitVec_inj, ← Int32.toBitVec_inj (a := x)]
  exact memcmp_eq sizes n x.toBitVec

theorem wideMagnitude_lt : (withMagnitude sizes n x).toInt64 < 0 ↔ x.toInt64 < 0 := by
  simpa only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, Int32.toInt_toInt64, Int32.lt_iff_toInt_lt,
    Int32.toInt_zero] using magnitude_lt sizes n x
theorem lt_wideMagnitude : 0 < (withMagnitude sizes n x).toInt64 ↔ 0 < x.toInt64 := by
  simpa only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, Int32.toInt_toInt64, Int32.lt_iff_toInt_lt,
    Int32.toInt_zero] using lt_magnitude sizes n x
theorem wideMagnitude_le : (withMagnitude sizes n x).toInt64 ≤ 0 ↔ x.toInt64 ≤ 0 := by
  simp only [← Int64.not_lt, lt_wideMagnitude]
theorem le_wideMagnitude : 0 ≤ (withMagnitude sizes n x).toInt64 ↔ 0 ≤ x.toInt64 := by
  simp only [← Int64.not_lt, wideMagnitude_lt]
theorem wideMagnitude_eq : (withMagnitude sizes n x).toInt64 = 0 ↔ x.toInt64 = 0 := by
  simpa only [← Int64.toInt_inj, Int64.toInt_zero, Int32.toInt_toInt64, ← Int32.toInt_inj,
    Int32.toInt_zero] using magnitude_eq sizes n x

end

private theorem known_of_bytes (r : Region) (base k : Nat)
    (h : ∀ j < k, (r.bytes[base + j]?).isSome = true) : r.known base k = true := by
  cases hf : r.filled with
  | true => simp [Region.known, hf]
  | false =>
    induction k generalizing base with
    | zero => simp only [Region.known, hf]; rfl
    | succ k ih =>
      have hs : r.known base (k + 1) = ((r.bytes[base]?).isSome && r.known (base + 1) k) := by
        simp only [Region.known, hf, Bool.false_or]; rfl
      have h0 := h 0 (Nat.zero_lt_succ k)
      rw [Nat.add_zero] at h0
      rw [hs, h0, Bool.true_and]
      exact ih (base + 1) fun j hj => by rw [Nat.add_right_comm, Nat.add_assoc]; exact h (j + 1) (by omega)

section
variable {a off i k : Nat} {o : HeapObject} {md : MemoryData} {t : JType} {c : Cells} {xs : Array (BitVec 8)}

private theorem byte_fill (w : World) (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hi : i + k ≤ xs.size) (j : Nat) (hj : j < k) :
    md.cells.bytes[off + i + j]? = some (UInt8.ofBitVec (elem xs (i + j))) := by
  have S := bitsCoding_stores (w := w) (t := .dt w.wk.uint8 []) (n := 8) (k := 1) (by decide) rfl rfl rfl
  have hij : i + j < xs.size := by omega
  have h := (Coding.fill_there S c off xs hij).1 _ List.mem_cons_self
  change ((bitsCoding 8 1).fill c off xs).bytes[1 * (off + (i + j)) + 0]? = some (UInt8.ofNat (xs[i + j].toNat % 256)) at h
  rw [Nat.one_mul, Nat.add_zero, ← Nat.add_assoc, ← hc, Nat.mod_eq_of_lt xs[i + j].isLt] at h
  rw [h, show elem xs (i + j) = xs[i + j] by simp [elem, hij]]
  exact congrArg some (UInt8.ofNat_toNat (x := UInt8.ofBitVec xs[i + j]))

private theorem plain_fill (w : World) (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hf : Cells.Fit 1 (.bits t 8) c) :
    (memoryRegion cfg a md).plain (off + i) k = true := by
  have S := bitsCoding_stores (w := w) (t := .dt w.wk.uint8 []) (n := 8) (k := 1) (by decide) rfl rfl rfl
  have fit : Cells.Fit 1 (.bits t 8) md.cells := hc ▸ Coding.fit_fill S hf off xs
  simp only [Region.plain, memoryRegion, (fit.2.1 rfl).1, (fit.2.1 rfl).2]
  split
  · rfl
  · exact List.all_eq_true.mpr fun _ _ => rfl

/-- The `k` bytes from element `i` of `xs` on, loaded as one number. -/
theorem load_fill (w : World) (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hf : Cells.Fit 1 (.bits t 8) c) (hi : i + k ≤ xs.size) :
    ∃ r : Region, (memoryRegion cfg a md).load (off + i) k = .ok (readLE r (off + i) k) ∧
      ∀ j < k, r.byte (off + i + j) = (elem xs (i + j)).toNat := by
  refine ⟨cellsRegion {} 0 { bytes := md.cells.bytes }, ?_, fun j hj => ?_⟩
  · have known := known_of_bytes { memoryRegion cfg a md with filled := false } (off + i) k fun j hj => by
      simp only [memoryRegion, byte_fill w hc hi j hj, Option.isSome_some]
    simp only [Region.known, Bool.false_or] at known
    simp only [Region.load, plain_fill w hc hf]
    exact ite_eq_left known
  · simp only [cellsRegion, byte_fill w hc hi j hj]
    rfl

/-- The range at `p` consists of `k` written bytes starting at element `i` of `xs`. -/
theorem bytesAt_fill {p : Offset}
    (hx : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits t 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hf : Cells.Fit 1 (.bits t 8) c)
    (hr : Reachable w a) (hp : p.bytes = off + i) (hi : i + k ≤ xs.size) (hl : off + i + k ≤ md.length) :
    bytesAt w heap cfg (.addr (.object a) p) k = .ok (memoryRegion cfg a md, off + i) ∧
      ∀ j < k, (memoryRegion cfg a md).byte (off + i + j) = (elem xs (i + j)).toNat := by
  have known := known_of_bytes (memoryRegion cfg a md) (off + i) k fun j hj => by
    simp only [memoryRegion, byte_fill w hc hi j hj, Option.isSome_some]
  have bound : ∀ nul, off + i + k ≤ md.extent + nul := by
    intro nul
    simp only [MemoryData.extent, hs, ElementStorage.elsize, Nat.mul_one, Nat.add_zero]
    omega
  have placed : place w heap (.addr (.object a) p) k = .ok (.memory a md (off + i)) := by
    simp [place, hx, hp, hr.noFlag, bound, pure]
  refine ⟨by simp [bytesAt, placed, Place.region, plain_fill w hc hf, known, bind, Result.bind, pure], fun j hj => ?_⟩
  simp only [memoryRegion, byte_fill w hc hi j hj]
  rfl

end

private theorem find_eq {l : List Nat} {p q : Nat → Bool} (h : ∀ i ∈ l, p i = q i) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.find?_cons, List.find?_cons, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

private def byteDiff (x y : Nat → Nat) (k : Nat) : Int :=
  let diff := ((List.range k).find? fun j => x j != y j).map fun j => Int.ofNat (x j) - Int.ofNat (y j)
  diff.getD 0

/-- Difference of the first unequal bytes, or zero if the ranges agree. -/
def compareBytes (xs : Array (BitVec 8)) (i : Nat) (ys : Array (BitVec 8)) (j k : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (byteDiff (fun d => (elem xs (i + d)).toNat) (fun d => (elem ys (j + d)).toNat) k)

private theorem byteDiff_eq {x y x' y' : Nat → Nat} {k : Nat} (hx : ∀ i < k, x i = x' i) (hy : ∀ i < k, y i = y' i) :
    byteDiff x y k = byteDiff x' y' k := by
  have he : ((List.range k).find? fun i => x i != y i) = ((List.range k).find? fun i => x' i != y' i) := by
    apply find_eq
    intro i hi
    rw [hx i (List.mem_range.mp hi), hy i (List.mem_range.mp hi)]
  unfold byteDiff
  rw [he]
  cases h : (List.range k).find? fun i => x' i != y' i with
  | none => rfl
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.map_some, hx i hi, hy i hi]

private theorem heapCFunction_memcmp (ret : JType) (x y n : Val) :
    heapCFunction w heap cfg "memcmp" ret [x, y, n] = (do
      let k ← nativeArg w n
      let (rx, ox) ← if k == 0 then pure (cellsRegion cfg 0 {}, 0) else bytesAt w heap cfg (← pointerArg w cfg x) k
      let (ry, oy) ← if k == 0 then pure (cellsRegion cfg 0 {}, 0) else bytesAt w heap cfg (← pointerArg w cfg y) k
      pure (int32Val w (byteDiff (fun d => rx.byte (ox + d)) (fun d => ry.byte (oy + d)) k), heap)) := rfl

theorem foreign_memcmp {bindings : List (Nat × Nat)} {ret tx ty tn : JType} {a b : Nat} {p q : Offset} {n : BitVec 64}
    {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {off off' : Nat} {xs ys : Array (BitVec 8)} {i j k : Nat} {t t' : JType}
    (hx : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits t 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hf : Cells.Fit 1 (.bits t 8) c)
    (hr : Reachable w a) (hp : p.bytes = off + i) (hi : i + k ≤ xs.size) (hl : off + i + k ≤ md.length)
    (hx' : memoryObject heap b = some (o', md')) (hs' : md'.storage = .inline 1 (.bits t' 8))
    (hc' : md'.cells = (bitsCoding 8 1).fill c' off' ys) (hf' : Cells.Fit 1 (.bits t' 8) c')
    (hr' : Reachable w b) (hp' : q.bytes = off' + j) (hi' : j + k ≤ ys.size) (hl' : off' + j + k ≤ md'.length)
    (hn : n.toNat = k) (htx : isPointerType w tx = true) (hty : isPointerType w ty = true) (htn : isPointerType w tn = false) :
    cFunctionWithIdSet w heap bindings cfg "memcmp" ret [.pointer tx (.object a) p, .pointer ty (.object b) q, .bits tn 64 n] =
      .ok (.bits (.dt w.wk.int32 []) 32 (compareBytes xs i ys j k), heap, bindings) := by
  obtain ⟨ex, bx⟩ := bytesAt_fill (cfg := cfg) hx hs hc hf hr hp hi hl
  obtain ⟨ey, by'⟩ := bytesAt_fill (cfg := cfg) hx' hs' hc' hf' hr' hp' hi' hl'
  have he := byteDiff_eq bx by'
  have ha : containAddresses [.pointer tx (.object a) p, .pointer ty (.object b) q, .bits tn 64 n] = false := by
    unfold isPointerType at htx hty
    split at htx <;> try contradiction
    split at hty <;> try contradiction
    rfl
  simp [cFunctionWithIdSet, LocalOp.unsupported, ha, cFunction, heapCFunction_memcmp,
    nativeArg, htn, hn, pointerArg, htx, hty, bind, Result.bind, pure, ex, ey]
  by_cases h : k = 0
  · rw [h]; rfl
  · simp [h, he, int32Val, compareBytes]

/-- Offset of the first occurrence of the low byte of `byte`, relative to `i`. -/
def searchBytes (xs : Array (BitVec 8)) (i k : Nat) {m : Nat} (byte : BitVec m) : Option Nat :=
  (List.range k).find? fun d => (elem xs (i + d)).toNat == byte.toNat % 256

private theorem heapCFunction_memchr (ret : JType) (x c n : Val) :
    heapCFunction w heap cfg "memchr" ret [x, c, n] = (do
      let (p, b, k) := (← pointerArg w cfg x, (← nativeArg w c) % 256, ← nativeArg w n)
      if k == 0 then return (← pointerResult w cfg ret (.raw 0), heap)
      let (r, off) ← bytesAt w heap cfg p k
      let q ← match (List.range k).find? fun d => r.byte (off + d) == b with
        | some d => cfg.movePointer p (Int.ofNat d)
        | none => pure (.raw 0)
      pure (← pointerResult w cfg ret q, heap)) := rfl

section
variable {ret tx tc tn : JType} {a : Nat} {p : Offset} {n : BitVec 64} {o : HeapObject} {md : MemoryData}
    {c : Cells} {off : Nat} {xs : Array (BitVec 8)} {i k : Nat} {t : JType} {m : Nat} {byte : BitVec m}
    (hx : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits t 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hf : Cells.Fit 1 (.bits t 8) c) (hr : Reachable w a)
    (hp : p = ⟨1, off + i⟩) (hi : i + k ≤ xs.size) (hl : off + i + k ≤ md.length) (hb : off + i + k ≤ 2 ^ 64)
    (hn : n.toNat = k) (htx : isPointerType w tx = true) (htc : isPointerType w tc = false)
    (htn : isPointerType w tn = false) (hret : isPointerType w ret = true)
include hx hs hc hf hr hp hi hl hb hn htx htc htn hret

private theorem memchr :
    heapCFunction w heap cfg "memchr" ret [.pointer tx (.object a) p, .bits tc m byte, .bits tn 64 n] =
      .ok (match searchBytes xs i k byte with
        | some d => .pointer ret (.object a) ⟨1, off + i + d⟩
        | none => .bits ret 64 0, heap) := by
  rw [heapCFunction_memchr]
  by_cases hk : k = 0
  · simp [nativeArg, pointerArg, htx, htc, htn, hn, hk, pointerResult, hret, bind, Result.bind, pure, Pointer.val, searchBytes]
  have hp' : p.bytes = off + i := by simp [hp, Offset.bytes, Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega)]
  obtain ⟨ex, bx⟩ := bytesAt_fill (cfg := cfg) hx hs hc hf hr hp' hi hl
  have he : ((List.range k).find? fun d => (memoryRegion cfg a md).byte (off + i + d) == byte.toNat % 256) =
      searchBytes xs i k byte := find_eq fun d hd => by rw [bx d (List.mem_range.mp hd)]
  simp [pointerArg, nativeArg, htx, htc, htn, hn, hk, ex, he, bind, Result.bind, pure, pointerResult, hret]
  cases h : searchBytes xs i k byte with
  | none => rfl
  | some d =>
    have hd := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hm : cfg.movePointer (.addr (.object a) p) d = .ok (.addr (.object a) ⟨1, off + i + d⟩) := by
      by_cases hz : d = 0
      · rw [hz, hp]; rfl
      · simp [Config.movePointer, hz, hp']
        omega
    simp only [hm, Pointer.val]

theorem memchr_some {found : Nat} (h : searchBytes xs i k byte = some found) :
    heapCFunction w heap cfg "memchr" ret [.pointer tx (.object a) p, .bits tc m byte, .bits tn 64 n] =
      .ok (.pointer ret (.object a) ⟨1, off + i + found⟩, heap) := by
  rw [memchr hx hs hc hf hr hp hi hl hb hn htx htc htn hret, h]

theorem memchr_none (h : searchBytes xs i k byte = none) :
    heapCFunction w heap cfg "memchr" ret [.pointer tx (.object a) p, .bits tc m byte, .bits tn 64 n] =
      .ok (.bits ret 64 0, heap) := by
  rw [memchr hx hs hc hf hr hp hi hl hb hn htx htc htn hret, h]

end

theorem foreign_memchr {bindings : List (Nat × Nat)} {ret : JType} {args : List Val} {v : Val}
    (h : heapCFunction w heap cfg "memchr" ret args = .ok (v, heap)) (h₀ : containAddresses args = false) :
    cFunctionWithIdSet w heap bindings cfg "memchr" ret args = .ok (v, heap, bindings) := by
  have hc : cFunction w heap bindings cfg "memchr" ret args = .ok (v, heap, bindings) := by
    simp [cFunction, h, bind, Result.bind, pure]
  simp [cFunctionWithIdSet, h₀, hc, LocalOp.unsupported]

theorem search_some {x : Option Nat} (h : x.isSome = true) : x = some (x.getD 0) := by
  cases x <;> simp_all

theorem search_none {x : Option Nat} (h : ¬ x.isSome = true) : x = none := by
  cases x <;> simp_all

/-- A search hit stays in the same byte range when the pointer is cast to an integer. -/
structure SearchHit (p start : Offset) (d len : Nat) : Prop where
  inside : p.bytes ≤ len
  base : start.bytes ≤ len
  diff : Int.ofNat p.bytes - Int.ofNat start.bytes = Int.ofNat d

theorem searchHit {xs : Array (BitVec 8)} {off i k m d len : Nat} {byte : BitVec m} {start : Offset}
    (h : searchBytes xs i k byte = some d) (hp : start = ⟨1, off + i⟩)
    (hl : off + i + k ≤ len) (hb : off + i + k ≤ 2 ^ 64) :
    SearchHit ⟨1, off + i + d⟩ start d len := by
  have hd := List.mem_range.mp (List.mem_of_find?_eq_some h)
  subst start
  constructor <;> simp only [Offset.bytes, Nat.one_mul, Int.ofNat_eq_natCast,
    Nat.mod_eq_of_lt (show off + i + d < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off + i < 2 ^ 64 by omega)] <;> omega

section
variable {a : Nat} {o : HeapObject} {md : MemoryData} {tag t : JType} {p start : Offset} {d : Nat}
    {bindings : List (Nat × Nat)}
    (ho : heap[a]? = some o) (hm : o.memory = some md) (hs : md.storage = .inline 1 (.bits tag 8))
    (hit : SearchHit p start d md.length) (hcfg : cfg.addressChoice = none)

include ho hm hs in
private theorem byte_inAllocation {q : Offset} (h : q.bytes ≤ md.length) :
    inAllocation w heap (.object a, Int.ofNat q.bytes) = true := by
  cases o
  simp only at hm
  simp [inAllocation, ho, hm, MemoryData.extent, hs, ElementStorage.elsize, h]

include ho hm hs hit hcfg

theorem identical_searchNull (ht : typeEgal [] t t true = true) :
    identical w heap cfg (.pointer t (.object a) p) (.bits t 64 0) = .ok false := by
  have hp := byte_inAllocation (w := w) ho hm hs hit.inside
  unfold identical
  simp only [ht, ite_true, addressEqual, emptyAlias, hcfg, Pointer.location, hp] <;> rfl

theorem builtin_searchDifference
    (ha : containAddresses [.pointer t (.object a) p, .pointer t (.object a) start] = true)
    (hobj : (Allocation.object a != .object a) = false) (hint : isPointerType w t = false) :
    builtin w heap cfg .sub_int [.pointer t (.object a) p, .pointer t (.object a) start] none bindings =
      .ok (.value (.bits t 64 (BitVec.ofNat 64 d)) heap) := by
  have hp := byte_inAllocation (w := w) ho hm hs hit.inside
  have hstart := byte_inAllocation (w := w) ho hm hs hit.base
  have hd : offsetDifference w heap (.object a, Int.ofNat p.bytes) (.object a, Int.ofNat start.bytes) =
      .ok (Int.ofNat d) := by
    simp only [offsetDifference, hobj, hp, hstart, hit.diff] <;> rfl
  have hbits : BitVec.ofInt 64 (Int.ofNat d) = BitVec.ofNat 64 d := by
    apply BitVec.toNat_inj.mp
    simp [BitVec.toNat_ofNat] <;> omega
  have hi : intrinsic w heap cfg .sub_int [.pointer t (.object a) p, .pointer t (.object a) start] none =
      .ok (.bits t 64 (BitVec.ofNat 64 d)) := by
    change addressBinary w heap cfg .sub_int (.pointer t (.object a) p) (.pointer t (.object a) start) = _
    simp only [Int.ofNat_eq_natCast] at hd hbits
    simp [addressBinary, emptyAlias, hcfg, hd, hint, hbits, bind, Result.bind, pure] <;> rfl
  simp only [builtin, show (LocalOp.builtin .sub_int).unsupported = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, ha, hi, Result.bind, pure] <;> rfl

end

/-- A byte position or count supplied by a native unsigned integer. -/
def byteCount (n : UInt64) : Nat := n.toNat

/-- First matching byte, counted from the start of the requested range. -/
def searchByteRange (xs : Array UInt8) (i k : Nat) (byte : UInt8) : Option Nat :=
  searchBytes (xs.map UInt8.toBitVec) i k byte.toBitVec

theorem readSearchBytes {xs : Array (BitVec 8)} {x : Array UInt8} {m i j k n : Nat}
    {byte : BitVec m} {b : UInt8} (hx : xs.map UInt8.ofBitVec = x) (hi : i = j) (hk : k = n)
    (hb : byte.setWidth 8 = b.toBitVec) :
    searchBytes xs i k byte = searchByteRange x j n b := by
  subst x j n
  unfold searchByteRange searchBytes
  rw [map_stored (fun _ => rfl) xs]
  have h := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_setWidth] at h
  apply find_eq
  intro d _
  rw [Nat.mod_eq_of_lt b.toBitVec.isLt, h]

/-- Signed difference at the first unequal byte, or zero for equal ranges. -/
def compareByteRanges (xs : Array UInt8) (i : Nat) (ys : Array UInt8) (j k : Nat) : Int32 :=
  Int32.ofBitVec (compareBytes (xs.map UInt8.toBitVec) i (ys.map UInt8.toBitVec) j k)

theorem readCompareBytes {xs ys : Array (BitVec 8)} {x y : Array UInt8} (i j k : Nat)
    (hx : xs.map UInt8.ofBitVec = x) (hy : ys.map UInt8.ofBitVec = y) :
    compareBytes xs i ys j k = (compareByteRanges x i y j k).toBitVec := by
  subst x y
  unfold compareByteRanges
  rw [map_stored (fun _ => rfl) xs, map_stored (fun _ => rfl) ys]
  rfl

end J2L.Import
