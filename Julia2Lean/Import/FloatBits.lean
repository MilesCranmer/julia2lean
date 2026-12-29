import Julia2Lean.Runtime.Machine

namespace J2L.Import

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem pack_components (f : Format) (b : BitVec f.numBits) :
    packComponents f (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  have sign : ∀ s : BitVec 1, (Sign.ofBitVec s).toBitVec = s := by decide
  unfold packComponents unpackSign unpackExponent unpackMantissa
  rw [sign, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl,
    BitVec.extractLsb'_append_extractLsb']

private theorem pack_unpack (f : Format) (b : BitVec f.numBits) (valid : f.Valid b) :
    pack f (unpack f b) = b := by
  have parts := pack_components f b
  have two : 4 ≤ 2 ^ f.exponentBits := Nat.pow_le_pow_right (by decide : 0 < 2) f.he
  simp only [unpack]
  split
  · rename_i he
    split
    · rename_i hm
      rw [he, hm] at parts
      exact parts
    · rename_i hm
      exact (valid.eq_packedNaN he hm).symm
  · rename_i he
    split
    · rename_i hz
      rw [hz] at parts
      split
      · rename_i hm
        rw [hm] at parts
        exact parts
      · rename_i hm
        have small := (Nat.log2_lt (by simpa [Ne, ← BitVec.toNat_inj] using hm :
          (unpackMantissa b).toNat ≠ 0)).mpr (unpackMantissa b).isLt
        simp only [pack, hz, BitVec.toNat_zero, Format.mantissaBits]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact parts
    · have exp_lt : (unpackExponent b).toNat + 1 < 2 ^ f.exponentBits := by
        simp only [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, BitVec.toNat_allOnes] at he
        have := (unpackExponent b).isLt
        omega
      have mant : (1#1 ++ unpackMantissa b).toNat =
          2 ^ f.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (unpackMantissa b).isLt]
        exact congrArg (· + (unpackMantissa b).toNat) (Nat.one_shiftLeft _)
      have full : (1#1 ++ unpackMantissa b).toNat.log2 + 1 = f.mantissaBits := by
        rw [mant, Format.mantissaBits, Nat.add_comm 1]
        have := (unpackMantissa b).isLt
        have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
        congr 1
        rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
        omega
      simp only [pack]
      rw [ite_eq_right (by omega), ite_eq_left full, Int.add_assoc, Int.sub_add_cancel,
        Int.toNat_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      simpa [BitVec.setWidth_append] using parts

private theorem isNaN_iff (x : UnpackedFloat) : x.isNaN = true ↔ x = .notANumber := by
  cases x <;> simp [UnpackedFloat.isNaN]

private theorem nan_fields (f : Format) (b : BitVec f.numBits) :
    (unpack f b).isNaN = true ↔ unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_ := by
  rw [isNaN_iff]
  simp only [unpack]
  split <;> split <;> simp_all
  split <;> simp

theorem unpack_repack (f : Format) (b : BitVec f.numBits)
    (hn : unpack f (packedNaN f) = .notANumber) :
    unpack f (pack f (unpack f b)) = unpack f b := by
  by_cases h : (unpack f b).isNaN = true
  · rw [(isNaN_iff _).mp h]
    exact hn
  · rw [pack_unpack f b ⟨fun he hm => (h ((nan_fields _ _).mpr ⟨he, hm⟩)).elim⟩]

theorem repack_not_nan (f : Format) (b : BitVec f.numBits)
    (hn : unpack f (packedNaN f) = .notANumber)
    (h : (unpack f (pack f (unpack f b))).isNaN ≠ true) :
    pack f (unpack f b) = b := by
  rw [unpack_repack _ _ hn] at h
  exact pack_unpack f b ⟨fun he hm => (h ((nan_fields _ _).mpr ⟨he, hm⟩)).elim⟩

private theorem nan_bits (f : Format) (b : Nat) (hn : unpack f (packedNaN f) = .notANumber) :
    (b / 2^f.mantissaBitsWithoutImplicit % 2^f.exponentBits == 2^f.exponentBits - 1 &&
      b % 2^f.mantissaBitsWithoutImplicit != 0) =
      (unpack f (pack f (unpack f (BitVec.ofNat f.numBits b)))).isNaN := by
  apply Bool.eq_iff_iff.mpr
  rw [unpack_repack _ _ hn, nan_fields]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Ne, unpackExponent, unpackMantissa,
    BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, BitVec.toNat_allOnes, Nat.zero_mod,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have width : 2 ^ f.numBits = 2 ^ f.mantissaBitsWithoutImplicit * 2 ^ (1 + f.exponentBits) := by
    rw [← Nat.pow_add, Nat.add_comm, Format.numBits]
  rw [width, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

private theorem quiet_nan_bits (n b : Nat) (h : isNaNBits n b = true) :
    isNaNBits n (quietNaN n b) = true := by
  have hp : 0 < fractionBits n := by
    unfold fractionBits
    split <;> first | decide | split <;> decide
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show fractionBits n - 1 < fractionBits n by omega)
  change isNaNBits n (b ||| 2 ^ (fractionBits n - 1)) = true
  simp only [isNaNBits, Bool.and_eq_true, bne_iff_ne] at h ⊢
  constructor
  · rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lt, Nat.or_zero]
    exact h.1
  · rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt lt]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Nat.right_le_or)

theorem float_roundtrip (x : Float) : Float.ofBits x.toBits = x := by
  rcases x with ⟨⟨⟨b⟩, h⟩⟩
  simp only [Float.ofBits, Float.toBits, Float.Model.ofBits, Float.Model.pack,
    Float.ofModel.injEq, Float.Model.mk.injEq, UInt64.ofBitVec.injEq]
  exact pack_unpack Format.binary64 b h

theorem float_roundtrip32 (x : Float32) : Float32.ofBits x.toBits = x := by
  rcases x with ⟨⟨⟨b⟩, h⟩⟩
  simp only [Float32.ofBits, Float32.toBits, Float32.Model.ofBits, Float32.Model.pack,
    Float32.ofModel.injEq, Float32.Model.mk.injEq, UInt32.ofBitVec.injEq]
  exact pack_unpack Format.binary32 b h

theorem float_nan_bits (b : Nat) : isNaNBits 64 b = (Float.ofBits (UInt64.ofNat b)).isNaN :=
  nan_bits Format.binary64 b rfl

theorem float_nan_bits32 (b : Nat) : isNaNBits 32 b = (Float32.ofBits (UInt32.ofNat b)).isNaN :=
  nan_bits Format.binary32 b rfl

theorem float_nan_eq (x : Float) : x.isNaN = true ↔ x = Float.nan := by
  constructor
  · intro h
    have hu := (isNaN_iff x.toModel.unpack).mp h
    exact (float_roundtrip x).symm.trans (congrArg (Float.ofModel ∘ Float.Model.pack) hu)
  · rintro rfl; rfl

theorem float_nan_eq32 (x : Float32) : x.isNaN = true ↔ x = Float32.nan := by
  constructor
  · intro h
    have hu := (isNaN_iff x.toModel.unpack).mp h
    exact (float_roundtrip32 x).symm.trans (congrArg (Float32.ofModel ∘ Float32.Model.pack) hu)
  · rintro rfl; rfl

theorem float_nan_of_bits (b : Nat) (h : isNaNBits 64 b = true) :
    Float.ofBits (UInt64.ofNat b) = Float.nan :=
  (float_nan_eq _).mp ((float_nan_bits b).symm.trans h)

theorem float_nan_of_bits32 (b : Nat) (h : isNaNBits 32 b = true) :
    Float32.ofBits (UInt32.ofNat b) = Float32.nan :=
  (float_nan_eq32 _).mp ((float_nan_bits32 b).symm.trans h)

theorem float_quiet (b : Nat) (h : isNaNBits 64 b = true) :
    Float.ofBits (UInt64.ofNat (quietNaN 64 b)) = Float.nan :=
  float_nan_of_bits _ (quiet_nan_bits _ _ h)

theorem float_quiet32 (b : Nat) (h : isNaNBits 32 b = true) :
    Float32.ofBits (UInt32.ofNat (quietNaN 32 b)) = Float32.nan :=
  float_nan_of_bits32 _ (quiet_nan_bits _ _ h)

end J2L.Import
