import Julia2Lean.Import.FloatOps

namespace J2L

/-- The rounding intrinsics have executable bit-level models. Lean's own `Float.floor`
and `Float.ceil` are opaque to the kernel. -/
inductive Rounding where
  | floor | ceil | trunc | nearest

def Rounding.op : Rounding → Builtin
  | .floor => .floor_llvm
  | .ceil => .ceil_llvm
  | .trunc => .trunc_llvm
  | .nearest => .rint_llvm

def Import.roundPayload (cfg : Config) (mode : Rounding) (n : Nat) (a : BitVec n) : BitVec n :=
  BitVec.ofNat n (chosenNaN cfg mode.op n
    (if isNaNBits n a.toNat then quietNaN n a.toNat else roundFloatBits mode.op n a.toNat))

def round64 (mode : Rounding) (x : Float) : Float :=
  Import.read64 (Import.roundPayload {} mode 64 x.toBits.toBitVec)
def round32 (mode : Rounding) (x : Float32) : Float32 :=
  Import.read32 (Import.roundPayload {} mode 32 x.toBits.toBitVec)

namespace Import

theorem read64_bits (a : BitVec 64) (h : isNaNBits 64 a.toNat ≠ true) :
    (read64 a).toBits.toBitVec = a := by
  rw [float_nan_bits] at h
  simp only [read64, Float.toBits, Float.isNaN, Float.ofBits, Float.Model.ofBits, UInt64.ofNat,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at h ⊢
  exact repack_not_nan .binary64 a rfl h

theorem read32_bits (a : BitVec 32) (h : isNaNBits 32 a.toNat ≠ true) :
    (read32 a).toBits.toBitVec = a := by
  rw [float_nan_bits32] at h
  simp only [read32, Float32.toBits, Float32.isNaN, Float32.ofBits, Float32.Model.ofBits, UInt32.ofNat,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at h ⊢
  exact repack_not_nan .binary32 a rfl h

theorem read64_round (cfg : Config) (mode : Rounding) (a : BitVec 64) :
    read64 (roundPayload cfg mode 64 a) = round64 mode (read64 a) := by
  unfold round64 roundPayload
  rw [read64_chosen, read64_chosen]
  by_cases h : isNaNBits 64 a.toNat = true
  · rw [show read64 a = Float.nan from float_nan_of_bits _ h,
      ite_eq_left h, read64_ofNat, float_quiet _ h,
      ite_eq_left (by decide), read64_ofNat, float_quiet _ (by decide)]
  · rw [read64_bits a h]

theorem read32_round (cfg : Config) (mode : Rounding) (a : BitVec 32) :
    read32 (roundPayload cfg mode 32 a) = round32 mode (read32 a) := by
  unfold round32 roundPayload
  rw [read32_chosen, read32_chosen]
  by_cases h : isNaNBits 32 a.toNat = true
  · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ h,
      ite_eq_left h, read32_ofNat, float_quiet32 _ h,
      ite_eq_left (by decide), read32_ofNat, float_quiet32 _ (by decide)]
  · rw [read32_bits a h]

/-- Julia's `unsafe_trunc` can choose arbitrary bits out of range. The importing
machine supplies `frozen` and checks it against the target's configured choice. -/
def truncated (signed : Bool) (n m : Nat) (a : BitVec m) (frozen : Option Int → Nat) : Int :=
  if a.toNat / 2^(fractionBits m) % 2^(exponentBits m) == 2^(exponentBits m)-1 then frozen none
  else
    let (i,_,_) := floatTruncParts m a.toNat
    let valid := if signed then signedMin n <= i && i <= signedMax n else 0 <= i && i < Int.ofNat (2^n)
    if valid then i else frozen (some i)

theorem fp_truncate (heap : Heap) (t : JType) (signed : Bool) (n m : Nat) (a : BitVec m)
    (frozen : Option Int → Nat) :
    (if a.toNat / 2^(fractionBits m) % 2^(exponentBits m) == 2^(exponentBits m)-1 then
      Result.ok (Val.bits t n (BitVec.ofInt n (frozen none)))
    else
      let (i,_,_) := floatTruncParts m a.toNat
      let valid := if signed then signedMin n <= i && i <= signedMax n else 0 <= i && i < Int.ofNat (2^n)
      if valid then Result.ok (Val.bits t n (BitVec.ofInt n i))
      else Result.ok (Val.bits t n (BitVec.ofInt n (frozen (some i))))).bind
      (fun v => pure (BuiltinAction.value v heap)) =
      .ok (.value (.bits t n (BitVec.ofInt n (truncated signed n m a frozen))) heap) := by
  unfold truncated
  split
  · rfl
  · cases floatTruncParts m a.toNat with
    | mk i rest => cases rest; dsimp only; split <;> split <;> rfl

end Import

/-- Out-of-range results of Julia's unchecked conversions depend on the target. -/
inductive FloatIntTarget where
  | x86_64 | aarch64

private def FloatIntTarget.frozen (target : FloatIntTarget) (signed : Bool) (n m b : Nat)
    (i : Option Int) : Nat :=
  match target with
  | .x86_64 => 2^(n-1)
  | .aarch64 =>
    let width := if n ≤ 32 then 32 else 64
    let signed := signed || n != width
    let lo := if signed then signedMin width else 0
    let hi := if signed then signedMax width else Int.ofNat (2^width)-1
    let j := match i with
      | some i => max lo (min hi i)
      | none =>
        if b % 2^(fractionBits m) != 0 then 0
        else if b / 2^(m-1) == 0 then hi else lo
    (BitVec.ofInt n j).toNat

/-- The integer before the destination type wraps it. `Int(x)` checks the range
and throws before it could use an out-of-range result. -/
def truncate64 (target : FloatIntTarget) (signed : Bool) (width : Nat) (x : Float) : Int :=
  Import.truncated signed width 64 x.toBits.toBitVec (target.frozen signed width 64 x.toBits.toNat)
def truncate32 (target : FloatIntTarget) (signed : Bool) (width : Nat) (x : Float32) : Int :=
  Import.truncated signed width 32 x.toBits.toBitVec (target.frozen signed width 32 x.toBits.toNat)

namespace Import

/-- For NaNs, x86 returns integer-indefinite and AArch64 returns zero,
independently of the payload and sign. -/
private theorem truncated_nan (target : FloatIntTarget) (signed : Bool) (n : Nat) {m : Nat}
    (a b : BitVec m) (ha : isNaNBits m a.toNat = true) (hb : isNaNBits m b.toNat = true) :
    truncated signed n m a (target.frozen signed n m a.toNat) =
      truncated signed n m b (target.frozen signed n m b.toNat) := by
  simp only [isNaNBits, Bool.and_eq_true] at ha hb
  rw [truncated, ite_eq_left ha.1, truncated, ite_eq_left hb.1]
  cases target
  · rfl
  · simp only [FloatIntTarget.frozen, ha.2, hb.2, ↓reduceIte]

theorem truncated_read64 (target : FloatIntTarget) (signed : Bool) (n : Nat) (b : BitVec 64) :
    truncated signed n 64 b (target.frozen signed n 64 b.toNat) =
      truncate64 target signed n (read64 b) := by
  by_cases h : isNaNBits 64 b.toNat = true
  · rw [show read64 b = Float.nan from float_nan_of_bits _ h]
    exact truncated_nan target signed n b Float.nan.toBits.toBitVec h (by decide)
  · exact congrArg (fun a => truncated signed n 64 a (target.frozen signed n 64 a.toNat))
      (read64_bits b h).symm

theorem truncated_read32 (target : FloatIntTarget) (signed : Bool) (n : Nat) (b : BitVec 32) :
    truncated signed n 32 b (target.frozen signed n 32 b.toNat) =
      truncate32 target signed n (read32 b) := by
  by_cases h : isNaNBits 32 b.toNat = true
  · rw [show read32 b = Float32.nan from float_nan_of_bits32 _ h]
    exact truncated_nan target signed n b Float32.nan.toBits.toBitVec h (by decide)
  · exact congrArg (fun a => truncated signed n 32 a (target.frozen signed n 32 a.toNat))
      (read32_bits b h).symm

/-- Unsigned `ofInt` constructors store the remainder via `ofNat`. -/
theorem unsigned_ofInt_bits (n : Nat) (i : Int) :
    BitVec.ofInt n i = BitVec.ofNat n (BitVec.ofInt n i).toNat := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Import

end J2L
