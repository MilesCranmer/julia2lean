import Julia2Lean.Runtime.Machine

/-! # Readable forms of the numbers the machine computes -/

namespace J2L.Import


theorem ofInt_add_toInt {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt + b.toInt) = a + b := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
theorem ofInt_sub_toInt {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt - b.toInt) = a - b := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sub]
theorem ofInt_mul_toInt {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt * b.toInt) = a * b := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
theorem ofInt_add_int {n : Nat} (a : BitVec n) (k : Int) : BitVec.ofInt n (a.toInt + k) = a + BitVec.ofInt n k := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
theorem ofInt_int_add {n : Nat} (a : BitVec n) (k : Int) : BitVec.ofInt n (k + a.toInt) = BitVec.ofInt n k + a := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
theorem ofInt_sub_int {n : Nat} (a : BitVec n) (k : Int) : BitVec.ofInt n (a.toInt - k) = a - BitVec.ofInt n k := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem ofInt_mul_int {n : Nat} (a : BitVec n) (k : Int) : BitVec.ofInt n (a.toInt * k) = a * BitVec.ofInt n k := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
theorem ofInt_int_mul {n : Nat} (a : BitVec n) (k : Int) : BitVec.ofInt n (k * a.toInt) = BitVec.ofInt n k * a := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
theorem ofInt_tdiv_int {n : Nat} (a : BitVec n) (k : Int) (h : (BitVec.ofInt n k).toInt = k) :
    BitVec.ofInt n (a.toInt.tdiv k) = a.sdiv (BitVec.ofInt n k) := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv, h]
theorem toNat_beq {n : Nat} (a b : BitVec n) : ((a.toNat == b.toNat) = true) = (a = b) := by
  simp [BitVec.toNat_inj]
theorem ofInt_tdiv_toInt {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt.tdiv b.toInt) = a.sdiv b := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
theorem ofInt_tmod_toInt {n : Nat} (a b : BitVec n) : BitVec.ofInt n (a.toInt.tmod b.toInt) = a.srem b := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]
theorem ofInt_tmod_int {n : Nat} (a : BitVec n) (k : Int) (h : (BitVec.ofInt n k).toInt = k) :
    BitVec.ofInt n (a.toInt.tmod k) = a.srem (BitVec.ofInt n k) := by
  rw [← ofInt_tmod_toInt, h]
theorem boolBits_eq_zero' (p : Prop) [Decidable p] : ((if p then 0#8 else 1#8).toNat = 0) = p := by
  by_cases h : p <;> simp [h]
theorem not_bits' (p : Prop) [Decidable p] :
    ((BitVec.ofInt 8 (-(if p then 0#8 else 1#8).toInt - 1)).toNat % 2 = 1) = p := by
  by_cases h : p <;> simp [h]
theorem boolBits_eq_zero (p : Prop) [Decidable p] : ((if p then 1#8 else 0#8).toNat = 0) = ¬p := by
  by_cases h : p <;> simp [h]
/-! What each integer intrinsic computes, as an operation on bit vectors. The left sides are
the interpreter's own expressions (`integerBinary`, `integerUnary`, `convertIntrinsic`). -/

theorem and_int {n : Nat} (a b : BitVec n) : BitVec.ofInt n (Int.ofNat (Nat.land a.toNat b.toNat)) = a &&& b := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ b.isLt)
theorem or_int {n : Nat} (a b : BitVec n) : BitVec.ofInt n (Int.ofNat (Nat.lor a.toNat b.toNat)) = a ||| b := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_or]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)
theorem xor_int {n : Nat} (a b : BitVec n) : BitVec.ofInt n (Int.ofNat (Nat.xor a.toNat b.toNat)) = a ^^^ b := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_xor]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)
theorem shl_int {n m : Nat} (a : BitVec n) (b : BitVec m) :
    BitVec.ofInt n (Int.ofNat (a.toNat * 2 ^ b.toNat)) = a <<< b.toNat := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem lshr_int {n m : Nat} (a : BitVec n) (b : BitVec m) :
    BitVec.ofInt n (Int.ofNat (a.toNat / 2 ^ b.toNat)) = a >>> b.toNat := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.isLt)
theorem ashr_int {n m : Nat} (a : BitVec n) (b : BitVec m) :
    BitVec.ofInt n (a.toInt / Int.ofNat (2 ^ b.toNat)) = a.sshiftRight b.toNat := by
  rw [BitVec.sshiftRight, Int.shiftRight_eq_div_pow, Int.ofNat_eq_natCast]
theorem udiv_int {n : Nat} (a b : BitVec n) : BitVec.ofInt n (Int.ofNat (a.toNat / b.toNat)) = a / b := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.isLt)
theorem urem_int {n : Nat} (a b : BitVec n) : BitVec.ofInt n (Int.ofNat (a.toNat % b.toNat)) = a % b := by
  rw [Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) a.isLt)
theorem neg_int {n : Nat} (a : BitVec n) : BitVec.ofInt n (-a.toInt) = -a := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
theorem not_int {n : Nat} (a : BitVec n) : BitVec.ofInt n (-a.toInt - 1) = ~~~a := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_neg,
    ← BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  exact BitVec.add_sub_cancel _ _
theorem flipsign_int {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n (if b.toInt < 0 then -a.toInt else a.toInt) = if b.toInt < 0 then -a else a := by
  split
  · exact neg_int a
  · exact BitVec.ofInt_toInt
theorem ofInt_ite {n : Nat} (q : Prop) [Decidable q] (i j : Int) :
    BitVec.ofInt n (if q then i else j) = if q then BitVec.ofInt n i else BitVec.ofInt n j := by split <;> rfl
theorem sext_int {n : Nat} (m : Nat) (a : BitVec n) : BitVec.ofInt m a.toInt = a.signExtend m := rfl
theorem zext_int {n : Nat} (m : Nat) (a : BitVec n) : BitVec.ofInt m (a.toNat : Int) = a.setWidth m := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
theorem trunc_int_signed {n : Nat} (m : Nat) (h : m ≤ n) (a : BitVec n) : BitVec.ofInt m (a.toNat : Int) = a.signExtend m := by
  rw [zext_int, BitVec.signExtend_eq_setWidth_of_le _ h]
theorem bitcast {n : Nat} (a : BitVec n) : BitVec.ofInt n (a.toNat : Int) = a := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem zext_bool (m : Nat) (q : Prop) [Decidable q] :
    BitVec.ofInt m ((if q then 1#8 else 0#8).toNat : Int) = if q then BitVec.ofNat m 1 else BitVec.ofNat m 0 := by
  split <;> simp

/-- A shift by less than the width, as Lean's `Int64` and `UInt64` define it. -/
theorem smod_width {n : Nat} (k : BitVec n) (h : k.toNat < n) (hn : 2 * n < 2 ^ n) : k.smod (BitVec.ofNat n n) = k := by
  have hw : (BitVec.ofNat n n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_smod, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega), hw]
  exact Int.fmod_eq_of_lt (by omega) (by omega)
theorem umod_width {n : Nat} (k : BitVec n) (h : k.toNat < n) (hn : 2 * n < 2 ^ n) : k % BitVec.ofNat n n = k := by
  have hw : (BitVec.ofNat n n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, hw, Nat.mod_eq_of_lt h]
theorem signExtend_small {n m : Nat} (k : BitVec m) (h : k.toNat < n) (hn : 2 * n < 2 ^ n) (hm : 2 * n < 2 ^ m) :
    (k.signExtend n).toNat = k.toNat := by
  have : (k.signExtend n) = BitVec.ofNat n k.toNat := by
    rw [BitVec.signExtend, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.ofInt_natCast]
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem setWidth_small {n m : Nat} (k : BitVec m) (h : k.toNat < n) (hn : 2 * n < 2 ^ n) : (k.setWidth n).toNat = k.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

/-! A `Bool` is stored as a byte. -/

theorem bool_byte {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') :
    (if q then 1#8 else 0#8) = if decide q' = true then 1#8 else 0#8 := by
  by_cases hq : q
  · simp [hq, h.mp hq]
  · simp [hq, (not_congr h).mp hq]

/-- `x` written to memory as `k` little-endian bytes and read back. -/
def leSum : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => (UInt8.ofNat (x % 256)).toNat + 256 * leSum k (x / 256)

theorem leSum_eq (k : Nat) : ∀ x, leSum k x = x % 256 ^ k := by
  induction k with
  | zero => intro x; simp [leSum, Nat.mod_one]
  | succ k ih =>
    intro x
    have h : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    rw [leSum, ih, h, Nat.pow_succ', Nat.mod_mul]

theorem load_stored {n k : Nat} (h : 2 ^ n ≤ 256 ^ k) (x : BitVec n) : BitVec.ofNat n (leSum k x.toNat) = x := by
  rw [leSum_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h)]; simp

/-- One known byte of a number in memory, and the bytes after it. -/
theorem readLE_byte {r : Region} {base k b n : Nat} (h : r.byte base = b) (h' : readLE r (base + 1) k = n) :
    readLE r base (k + 1) = b + 256 * n := by subst h h'; rfl

/-! `!`, `&`, `|` and `xor` on `Bool`s, which the machine computes on bytes. -/
theorem not_bits (p : Prop) [Decidable p] :
    ((BitVec.ofInt 8 (-(if p then 1#8 else 0#8).toInt - 1)).toNat % 2 = 1) = ¬p := by
  by_cases h : p <;> simp [h]
theorem and_bits (p q : Prop) [Decidable p] [Decidable q] :
    ((BitVec.ofInt 8 (Int.ofNat (Nat.land (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 = 1) = (p ∧ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem or_bits (p q : Prop) [Decidable p] [Decidable q] :
    ((BitVec.ofInt 8 (Int.ofNat (Nat.lor (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 = 1) = (p ∨ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem xor_bits (p q : Prop) [Decidable p] [Decidable q] :
    ((BitVec.ofInt 8 (Int.ofNat (Nat.xor (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 = 1) = ¬(p ↔ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem boolBits_eq_boolBits (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1#8 else 0#8) = (if q then 1#8 else 0#8)) = (p ↔ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']

theorem not_bool (p : Prop) [Decidable p] :
    (if ((BitVec.ofInt 8 (-(if p then 1#8 else 0#8).toInt - 1)).toNat % 2 == 1) = true then 1#8 else 0#8) =
      if ¬p then 1#8 else 0#8 := by by_cases h : p <;> simp [h]
theorem and_bool (p q : Prop) [Decidable p] [Decidable q] :
    (if ((BitVec.ofInt 8 (Int.ofNat (Nat.land (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 == 1) = true
      then 1#8 else 0#8) = if p ∧ q then 1#8 else 0#8 := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem or_bool (p q : Prop) [Decidable p] [Decidable q] :
    (if ((BitVec.ofInt 8 (Int.ofNat (Nat.lor (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 == 1) = true
      then 1#8 else 0#8) = if p ∨ q then 1#8 else 0#8 := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem xor_bool (p q : Prop) [Decidable p] [Decidable q] :
    (if ((BitVec.ofInt 8 (Int.ofNat (Nat.xor (if p then 1#8 else 0#8).toNat (if q then 1#8 else 0#8).toNat))).toNat % 2 == 1) = true
      then 1#8 else 0#8) = if ¬(p ↔ q) then 1#8 else 0#8 := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h'] <;> decide
theorem or_imp' (p q : Prop) [Decidable p] : (decide p = false → q) = (p ∨ q) := by
  by_cases h : p <;> simp [h]

theorem boolBits_toNat_eq (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1#8 else 0#8).toNat = (if q then 1#8 else 0#8).toNat) = (p ↔ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']

theorem byte_congr {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') :
    (if q then 1#8 else 0#8) = if q' then 1#8 else 0#8 := by
  by_cases hq : q
  · simp [hq, h.mp hq]
  · simp [hq, (not_congr h).mp hq]

/-! Comparing a number after it was widened is comparing the number. -/
theorem toInt_signExtend {n m : Nat} (h : n ≤ m) (a : BitVec n) : (a.signExtend m).toInt = a.toInt :=
  BitVec.toInt_signExtend_of_le h
theorem toNat_setWidth {n m : Nat} (h : n ≤ m) (a : BitVec n) : (a.setWidth m).toNat = a.toNat :=
  BitVec.toNat_setWidth_of_le h
theorem toInt_setWidth {n m : Nat} (h : n < m) (a : BitVec n) : (a.setWidth m).toInt = a.toNat := by
  have := a.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_sub_one_of_lt h)
  have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_setWidth (by omega)]; omega), toNat_setWidth (by omega)]

end J2L.Import
