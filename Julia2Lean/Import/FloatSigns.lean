import Julia2Lean.Import.FloatConvert
import Julia2Lean.Import.Payloads

namespace J2L.Import

open Float.Model (Format)
open Float.Model.UnpackedFloat

private theorem unpack_signs (f : Format) (a : BitVec f.numBits)
    (hn : unpack f (packedNaN f) = .notANumber) :
    let s := f.mantissaBitsWithoutImplicit + f.exponentBits
    let x := unpack f (pack f (unpack f a))
    unpack f (BitVec.ofNat _ (a.toNat % 2^s)) = x.abs ∧
      unpack f (BitVec.ofNat _ (Nat.xor a.toNat (2^s))) = x.neg := by
  let s := f.mantissaBitsWithoutImplicit + f.exponentBits
  let cleared := BitVec.ofNat f.numBits (a.toNat % 2^s)
  let flipped := BitVec.ofNat f.numBits (Nat.xor a.toNat (2^s))
  have hs : s < f.numBits := by unfold s Format.numBits; omega
  have fields (start len : Nat) (h : start + len ≤ s) :
      cleared.extractLsb' start len = a.extractLsb' start len ∧
      flipped.extractLsb' start len = a.extractLsb' start len := by
    constructor <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;>
      simp [cleared, flipped, BitVec.getElem_extractLsb', BitVec.getLsbD,
        Nat.testBit_mod_two_pow, Nat.xor_eq, Nat.testBit_xor,
        show start + i < f.numBits by omega, show start + i < s by omega,
        show s ≠ start + i by omega]
  have he : unpackExponent cleared = unpackExponent a ∧ unpackExponent flipped = unpackExponent a :=
    fields _ _ (Nat.le_refl _)
  have hm : unpackMantissa cleared = unpackMantissa a ∧ unpackMantissa flipped = unpackMantissa a :=
    fields 0 _ (by unfold s; omega)
  have hc : unpackSign cleared = 0#1 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [unpackSign, cleared, s, BitVec.getLsbD, Nat.testBit_mod_two_pow]
  have hf : unpackSign flipped = ~~~(unpackSign a) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [unpackSign, flipped, s, Nat.xor_eq, Nat.testBit_xor,
      show f.mantissaBitsWithoutImplicit + f.exponentBits < f.numBits from hs, BitVec.getLsbD]
  have flip : ∀ b : BitVec 1, Sign.ofBitVec (~~~b) = -Sign.ofBitVec b := by decide
  change unpack f cleared = _ ∧ unpack f flipped = _
  rw [unpack_repack f a hn]
  simp only [unpack, he.1, he.2, hm.1, hm.2, hc, hf, flip]
  split <;> split <;> try exact ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩

theorem read64_abs (a : BitVec 64) :
    read64 (BitVec.ofNat 64 (a.toNat % 9223372036854775808)) = (read64 a).abs := by
  simp only [read64, Float.ofBits, Float.Model.ofBits, UInt64.ofNat, BitVec.ofNat_toNat]
  exact congrArg (Float.ofModel ∘ Float.Model.pack) (unpack_signs Format.binary64 a rfl).1

theorem read64_neg (a : BitVec 64) :
    read64 (BitVec.ofNat 64 (Nat.xor a.toNat 9223372036854775808)) = -(read64 a) := by
  simp only [read64, Float.ofBits, Float.Model.ofBits, UInt64.ofNat, BitVec.ofNat_toNat]
  exact congrArg (Float.ofModel ∘ Float.Model.pack) (unpack_signs Format.binary64 a rfl).2

theorem read32_abs (a : BitVec 32) :
    read32 (BitVec.ofNat 32 (a.toNat % 2147483648)) = (read32 a).abs := by
  simp only [read32, Float32.ofBits, Float32.Model.ofBits, UInt32.ofNat, BitVec.ofNat_toNat]
  exact congrArg (Float32.ofModel ∘ Float32.Model.pack) (unpack_signs Format.binary32 a rfl).1

theorem read32_neg (a : BitVec 32) :
    read32 (BitVec.ofNat 32 (Nat.xor a.toNat 2147483648)) = -(read32 a) := by
  simp only [read32, Float32.ofBits, Float32.Model.ofBits, UInt32.ofNat, BitVec.ofNat_toNat]
  exact congrArg (Float32.ofModel ∘ Float32.Model.pack) (unpack_signs Format.binary32 a rfl).2

theorem read64_xor_sign (a : BitVec 64) :
    read64 (a ^^^ 9223372036854775808#64) = -(read64 a) := by
  rw [← xor_int, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  exact read64_neg a

theorem read32_xor_sign (a : BitVec 32) :
    read32 (a ^^^ 2147483648#32) = -(read32 a) := by
  rw [← xor_int, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  exact read32_neg a

def copySignBits (n : Nat) (a b : BitVec n) : BitVec n :=
  let sign := 2^(n-1)
  BitVec.ofNat n (a.toNat % sign + (b.toNat / sign) * sign)

end J2L.Import

namespace J2L
open Import

def copySign64 (x y : Float) : Float := read64 (copySignBits 64 x.toBits.toBitVec y.toBits.toBitVec)
def copySign32 (x y : Float32) : Float32 := read32 (copySignBits 32 x.toBits.toBitVec y.toBits.toBitVec)

end J2L

namespace J2L.Import

private theorem copy_nan64 (a b : BitVec 64) (h : isNaNBits 64 a.toNat = true) :
    isNaNBits 64 (a.toNat % 2^63 + (b.toNat / 2^63) * 2^63) = true := by
  simp [isNaNBits, exponentBits, fractionBits] at h ⊢
  omega

private theorem copy_nan32 (a b : BitVec 32) (h : isNaNBits 32 a.toNat = true) :
    isNaNBits 32 (a.toNat % 2^31 + (b.toNat / 2^31) * 2^31) = true := by
  simp [isNaNBits, exponentBits, fractionBits] at h ⊢
  omega

theorem read64_copy (a : BitVec 64) (y : Float) :
    read64 (copySignBits 64 a y.toBits.toBitVec) = copySign64 (read64 a) y := by
  unfold copySign64
  by_cases h : isNaNBits 64 a.toNat = true
  · rw [show read64 a = Float.nan from float_nan_of_bits _ h]
    unfold copySignBits
    rw [read64_ofNat, read64_ofNat]
    exact (float_nan_of_bits _ (copy_nan64 a _ h)).trans
      (float_nan_of_bits _ (copy_nan64 Float.nan.toBits.toBitVec _ (by decide))).symm
  · rw [read64_bits a h]

theorem read32_copy (a : BitVec 32) (y : Float32) :
    read32 (copySignBits 32 a y.toBits.toBitVec) = copySign32 (read32 a) y := by
  unfold copySign32
  by_cases h : isNaNBits 32 a.toNat = true
  · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ h]
    unfold copySignBits
    rw [read32_ofNat, read32_ofNat]
    exact (float_nan_of_bits32 _ (copy_nan32 a _ h)).trans
      (float_nan_of_bits32 _ (copy_nan32 Float32.nan.toBits.toBitVec _ (by decide))).symm
  · rw [read32_bits a h]

end J2L.Import
