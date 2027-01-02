import Std.Tactic.BVDecide
import Julia2Lean.Import.Payloads

/-!
# Counting and swapping bits

What Julia's `count_ones`, `leading_zeros`, `trailing_zeros` and `bswap` compute, as `x.countOnes`,
`x.leadingZeros`, `x.trailingZeros` and `x.byteSwap`. `bv_decide` can reason about them.
-/

namespace J2L.Import

theorem popCount_eq (n : Nat) : ∀ (w : Nat) (b : BitVec w) (k : Nat), popCount n (b.toNat / 2 ^ k) = ((List.range n).map fun i => (b.getLsbD (k + i)).toNat).sum := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w b k
    rw [popCount, Nat.div_div_eq_div_mul, ← Nat.pow_succ, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
    congr 1
    · rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : b.toNat / 2 ^ k % 2 = 1 <;> simp [h]; omega
    · congr 1; apply List.map_congr_left; intro i _; simp [Nat.add_comm, Nat.add_left_comm]

theorem cpopNatRec_sum {w : Nat} (b : BitVec w) (n : Nat) : b.cpopNatRec n 0 = ((List.range n).map fun i => (b.getLsbD i).toNat).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, List.range_succ]; simp

theorem ctpop_int {n : Nat} (b : BitVec n) : BitVec.ofInt n (Int.ofNat (popCount n b.toNat)) = b.cpop := by
  have := popCount_eq n n b 0
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at this
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, this, BitVec.cpop, cpopNatRec_sum]

theorem ctlz_int {n : Nat} (b : BitVec n) (hn : 0 < n) :
    BitVec.ofInt n (if b.toNat == 0 then (n : Int) else n - (b.toNat.log2 + 1)) = b.clz := by
  by_cases h : b = 0#n
  · subst h
    have : (0#n).clz = BitVec.ofNat n n := by have := (BitVec.clz_eq_iff_eq_zero (x := 0#n)).mpr rfl; simpa using this
    simp [this, BitVec.ofInt_natCast]
  · have h0 : b.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    have hlt := BitVec.clz_lt_iff_ne_zero.mpr h
    have hlt : b.clz.toNat < n := by
      have hp := Nat.lt_pow_self (a := 2) (n := n) (by omega)
      have := BitVec.lt_def.mp hlt
      simpa [Nat.mod_eq_of_lt hp] using this
    have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero hn h
    have hi := BitVec.toNat_lt_two_pow_sub_clz (x := b)
    have l1 := (Nat.le_log2 h0).mpr lo
    have l2 := (Nat.log2_lt h0).mpr hi
    apply BitVec.eq_of_toNat_eq
    have hp := Nat.lt_pow_self (a := 2) (n := n) (by omega)
    have : (b.toNat == 0) = false := by simpa using h0
    have : (n : Int) - (b.toNat.log2 + 1) = ((n - (b.toNat.log2 + 1) : Nat) : Int) := by omega
    simp only [*, Bool.false_eq_true, ite_false]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem countLowZeros_eq (n : Nat) : ∀ a t : Nat, t < n → a.testBit t = true → (∀ i, i < t → a.testBit i = false) → countLowZeros n a = t := by
  induction n with
  | zero => intro a t h; omega
  | succ n ih =>
    intro a t ht hb hl
    rw [countLowZeros]
    cases t with
    | zero => simp [Nat.testBit_zero] at hb; simp [hb]
    | succ t =>
      have h0 := hl 0 (by omega)
      simp [Nat.testBit_zero] at h0
      have := ih (a / 2) t (by omega) (by rw [← Nat.testBit_succ]; exact hb) (fun i hi => by rw [← Nat.testBit_succ]; exact hl (i+1) (by omega))
      simp [h0, this]; omega

theorem countLowZeros_zero (n : Nat) : countLowZeros n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countLowZeros, ih]; omega

theorem cttz_int {n : Nat} (b : BitVec n) : BitVec.ofInt n (Int.ofNat (countLowZeros n b.toNat)) = b.ctz := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  by_cases h : b = 0#n
  · subst h
    have : (0#n).ctz = BitVec.ofNat n n := by
      rw [BitVec.ctz_eq_reverse_clz]
      have := (BitVec.clz_eq_iff_eq_zero (x := (0#n).reverse)).mpr (by simp)
      simpa using this
    simp [this, countLowZeros_zero]
  · have hp := Nat.lt_pow_self (a := 2) (n := n) (by omega)
    have hlt : b.ctz.toNat < n := by
      have := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr h)
      simpa [Nat.mod_eq_of_lt hp] using this
    rw [countLowZeros_eq n b.toNat b.ctz.toNat hlt (BitVec.getLsbD_true_ctz_of_ne_zero h) (fun i hi => BitVec.getLsbD_false_of_lt_ctz hi)]
    simp

theorem clz_toNat_le {n : Nat} (x : BitVec n) : x.clz.toNat ≤ n := by
  have := BitVec.le_def.mp (BitVec.clz_le (x := x))
  have h := Nat.lt_pow_self (a := 2) (n := n) (by omega)
  simpa [Nat.mod_eq_of_lt h] using this
theorem ctz_toNat_le {n : Nat} (x : BitVec n) : x.ctz.toNat ≤ n := by
  rw [BitVec.ctz_eq_reverse_clz]; exact clz_toNat_le _
theorem cpop_toNat_le {n : Nat} (x : BitVec n) : x.cpop.toNat ≤ n := BitVec.toNat_cpop_le x

/-! The bytes of a number in reverse order. -/

def swap16 (x : BitVec 16) : BitVec 16 := x.extractLsb' 0 8 ++ x.extractLsb' 8 8
def swap32 (x : BitVec 32) : BitVec 32 := x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
def swap64 (x : BitVec 64) : BitVec 64 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++
  x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 56 8

private theorem toNat_append_byte {n : Nat} (a : BitVec n) (b : BitVec 8) : (a ++ b).toNat = a.toNat * 256 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private def byteAt (a i : Nat) : Nat := a / 256 ^ i % 256

private theorem byteAt_lt (a i : Nat) : byteAt a i < 256 := Nat.mod_lt _ (by decide)

private theorem toNat_byte {n : Nat} (x : BitVec n) (i : Nat) : (x.extractLsb' (8 * i) 8).toNat = byteAt x.toNat i := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl

private theorem reverseBytes_succ (n a i : Nat) :
    reverseBytes (n + 1) (a / 256 ^ i) = byteAt a i * 256 ^ n + reverseBytes n (a / 256 ^ (i + 1)) := by
  rw [reverseBytes, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; rfl

private theorem reverseBytes_eq (n a : Nat) : reverseBytes n a = reverseBytes n (a / 256 ^ 0) := by simp

private theorem reverseBytes_zero (a : Nat) : reverseBytes 0 a = 0 := rfl

theorem bswap8 (x : BitVec 8) : BitVec.ofInt 8 (Int.ofNat (reverseBytes 1 x.toNat)) = x := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_ofNat, reverseBytes]
  omega

theorem bswap16 (x : BitVec 16) : BitVec.ofInt 16 (Int.ofNat (reverseBytes 2 x.toNat)) = swap16 x := by
  have h := byteAt_lt x.toNat
  have := h 0; have := h 1
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, reverseBytes_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [swap16, toNat_append_byte, BitVec.toNat_ofNat, reverseBytes_succ, reverseBytes_zero, Nat.reduceAdd, toNat_byte x 0, toNat_byte x 1]
  omega

theorem bswap32 (x : BitVec 32) : BitVec.ofInt 32 (Int.ofNat (reverseBytes 4 x.toNat)) = swap32 x := by
  have h := byteAt_lt x.toNat
  have := h 0; have := h 1; have := h 2; have := h 3
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, reverseBytes_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [swap32, toNat_append_byte, BitVec.toNat_ofNat, reverseBytes_succ, reverseBytes_zero, Nat.reduceAdd,
    toNat_byte x 0, toNat_byte x 1, toNat_byte x 2, toNat_byte x 3]
  omega

theorem bswap64 (x : BitVec 64) : BitVec.ofInt 64 (Int.ofNat (reverseBytes 8 x.toNat)) = swap64 x := by
  have h := byteAt_lt x.toNat
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, reverseBytes_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [swap64, toNat_append_byte, BitVec.toNat_ofNat, reverseBytes_succ, reverseBytes_zero, Nat.reduceAdd, toNat_byte x 0, toNat_byte x 1,
    toNat_byte x 2, toNat_byte x 3, toNat_byte x 4, toNat_byte x 5, toNat_byte x 6, toNat_byte x 7]
  omega

/-! Products of two 64-bit numbers with all their 128 bits. -/

def mulHigh (x y : BitVec 64) : BitVec 64 := ((x.setWidth 128 * y.setWidth 128) >>> 64).setWidth 64

theorem mulHigh_eq {a b : BitVec 128} {x y : BitVec 64} (ha : a = x.setWidth 128) (hb : b = y.setWidth 128) :
    ((a * b) >>> 64).setWidth 64 = mulHigh x y := by rw [ha, hb]; rfl
theorem mulLow_eq {a b : BitVec 128} {x y : BitVec 64} (ha : a = x.setWidth 128) (hb : b = y.setWidth 128) :
    (a * b).setWidth 64 = x * y := by
  rw [ha, hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  have := Nat.mul_le_mul (Nat.le_of_lt x.isLt) (Nat.le_of_lt y.isLt)
  rw [Nat.mod_eq_of_lt (a := x.toNat) (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt (a := y.toNat) (Nat.lt_trans y.isLt (by decide)),
    Nat.mod_mod_of_dvd _ (by decide)]

theorem narrow_wider {n : Nat} (x : BitVec n) (h : n ≤ 64) : x.setWidth 128 = (x.setWidth 64).setWidth 128 := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega
theorem narrow_xor {a b : BitVec 128} {x y : BitVec 64} (ha : a = x.setWidth 128) (hb : b = y.setWidth 128) :
    a ^^^ b = (x ^^^ y).setWidth 128 := by rw [ha, hb, BitVec.setWidth_xor]
theorem narrow_or {a b : BitVec 128} {x y : BitVec 64} (ha : a = x.setWidth 128) (hb : b = y.setWidth 128) :
    a ||| b = (x ||| y).setWidth 128 := by rw [ha, hb, BitVec.setWidth_or]
theorem narrow_and {a b : BitVec 128} {x y : BitVec 64} (ha : a = x.setWidth 128) (hb : b = y.setWidth 128) :
    a &&& b = (x &&& y).setWidth 128 := by rw [ha, hb, BitVec.setWidth_and]

end J2L.Import

open J2L.Import in
/-- Define the bit functions of one integer type. -/
local macro "bit_functions " T:ident : command => do
  let n (s : String) := Lean.mkIdent (T.getId ++ .mkSimple s)
  let bits := n "toBitVec"
  `(/-- How many bits are 1. -/
    def $(n "countOnes") (x : $T) : $T := $(n "ofBitVec") ($bits x).cpop
    /-- How many bits are 0 above the highest 1. -/
    def $(n "leadingZeros") (x : $T) : $T := $(n "ofBitVec") ($bits x).clz
    /-- How many bits are 0 below the lowest 1. -/
    def $(n "trailingZeros") (x : $T) : $T := $(n "ofBitVec") ($bits x).ctz
    @[int_toBitVec] theorem $(n "toBitVec_countOnes") (x : $T) : $bits ($(n "countOnes") x) = ($bits x).cpop := rfl
    @[int_toBitVec] theorem $(n "toBitVec_leadingZeros") (x : $T) : $bits ($(n "leadingZeros") x) = ($bits x).clz := rfl
    @[int_toBitVec] theorem $(n "toBitVec_trailingZeros") (x : $T) : $bits ($(n "trailingZeros") x) = ($bits x).ctz := rfl)

local macro "byte_swap " T:ident swap:ident : command => do
  let n (s : String) := Lean.mkIdent (T.getId ++ .mkSimple s)
  let bits := n "toBitVec"
  `(/-- The bytes in reverse order. -/
    def $(n "byteSwap") (x : $T) : $T := $(n "ofBitVec") ($swap ($bits x))
    @[int_toBitVec] theorem $(n "toBitVec_byteSwap") (x : $T) : $bits ($(n "byteSwap") x) = $swap ($bits x) := rfl)

bit_functions Int8
bit_functions UInt8
bit_functions Int16
bit_functions UInt16
bit_functions Int32
bit_functions UInt32
bit_functions Int64
bit_functions UInt64

open J2L.Import
byte_swap Int16 swap16
byte_swap UInt16 swap16
byte_swap Int32 swap32
byte_swap UInt32 swap32
byte_swap Int64 swap64
byte_swap UInt64 swap64

/-- The upper 64 of the 128 bits of `x * y`. -/
def UInt64.mulHigh (x y : UInt64) : UInt64 := .ofBitVec (J2L.Import.mulHigh x.toBitVec y.toBitVec)
@[int_toBitVec] theorem UInt64.toBitVec_mulHigh (x y : UInt64) :
    (x.mulHigh y).toBitVec = J2L.Import.mulHigh x.toBitVec y.toBitVec := rfl

attribute [bv_normalize] swap16 swap32 swap64 J2L.Import.mulHigh
