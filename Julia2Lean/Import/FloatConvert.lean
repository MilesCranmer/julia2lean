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

/-- Two payloads are equal if and only if they decode to the same float, once one of them is known not to be a NaN. -/
theorem eq_known64 {a b : BitVec 64} {x y : Float} (hb : isNaNBits 64 b.toNat = false) (hx : read64 a = x) (hy : read64 b = y) :
    a = b ↔ x = y := by
  subst hx hy
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  have hb' : isNaNBits 64 b.toNat ≠ true := by rw [hb]; decide
  have ha : isNaNBits 64 a.toNat ≠ true := by
    rw [float_nan_bits] at hb' ⊢
    have same : (Float.ofBits (UInt64.ofNat a.toNat)) = Float.ofBits (UInt64.ofNat b.toNat) := by
      simpa only [read64, UInt64.ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
    rw [same]; exact hb'
  exact (read64_bits a ha).symm.trans ((congrArg (fun x => x.toBits.toBitVec) h).trans (read64_bits b hb'))

/-- Two payloads are equal if and only if they decode to the same float, once one of them is known not to be a NaN. -/
theorem eq_known32 {a b : BitVec 32} {x y : Float32} (hb : isNaNBits 32 b.toNat = false) (hx : read32 a = x) (hy : read32 b = y) :
    a = b ↔ x = y := by
  subst hx hy
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  have hb' : isNaNBits 32 b.toNat ≠ true := by rw [hb]; decide
  have ha : isNaNBits 32 a.toNat ≠ true := by
    rw [float_nan_bits32] at hb' ⊢
    have same : (Float32.ofBits (UInt32.ofNat a.toNat)) = Float32.ofBits (UInt32.ofNat b.toNat) := by
      simpa only [read32, UInt32.ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
    rw [same]; exact hb'
  exact (read32_bits a ha).symm.trans ((congrArg (fun x => x.toBits.toBitVec) h).trans (read32_bits b hb'))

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

private theorem low_bit : ∀ b : BitVec 8, (b.toNat % 2 == 1) = decide (b &&& 1#8 = 1#8) := by decide

/-- A conversion to `Bool` keeps the lowest bit (`integerValue`). -/
theorem fp_truncate_bool (w : World) (heap : Heap) (signed : Bool) (m : Nat) (a : BitVec m) (frozen : Option Int → Nat) :
    (if a.toNat / 2^(fractionBits m) % 2^(exponentBits m) == 2^(exponentBits m)-1 then
      Result.ok (boolVal w ((BitVec.ofInt 8 (frozen none)).toNat % 2 == 1))
    else
      let (i,_,_) := floatTruncParts m a.toNat
      let valid := if signed then signedMin 8 <= i && i <= signedMax 8 else 0 <= i && i < Int.ofNat (2^8)
      if valid then Result.ok (boolVal w ((BitVec.ofInt 8 i).toNat % 2 == 1))
      else Result.ok (boolVal w ((BitVec.ofInt 8 (frozen (some i))).toNat % 2 == 1))).bind
      (fun v => pure (BuiltinAction.value v heap)) =
      .ok (.value (boolVal w (decide (BitVec.ofInt 8 (truncated signed 8 m a frozen) &&& 1#8 = 1#8))) heap) := by
  simp only [low_bit]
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

/-- Lean's `Float32.toFloat` and `Float.toFloat32` are opaque to the kernel. -/
def fpext (x : Float32) : Float :=
  Import.read64 (BitVec.ofNat 64 (convertFloatBits 32 64 x.toBits.toNat))

def fptrunc (x : Float) : Float32 :=
  Import.read32 (BitVec.ofNat 32 (convertFloatBits 64 32 x.toBits.toNat))

/-- Fused multiply-add (`a * b + c` with one rounding), matching `fmaBits`. -/
class Fma (α : Type) where
  eval : α → α → α → α

def fma {α : Type} [Fma α] (x y z : α) : α := Fma.eval x y z

def fma64 (x y z : Float) : Float :=
  if x.isNaN || y.isNaN || z.isNaN then .nan
  else Import.read64 (BitVec.ofNat 64 (fmaBits {} 64 x.toBits.toNat y.toBits.toNat z.toBits.toNat))

def fma32 (x y z : Float32) : Float32 :=
  if x.isNaN || y.isNaN || z.isNaN then .nan
  else Import.read32 (BitVec.ofNat 32 (fmaBits {} 32 x.toBits.toNat y.toBits.toNat z.toBits.toNat))

instance : Fma Float := ⟨fma64⟩
instance : Fma Float32 := ⟨fma32⟩

namespace Import

private theorem quiet_nan_parts (n s p : Nat) (wn : n - 1 = exponentBits n + fractionBits n)
    (hp : p < 2^(fractionBits n)) :
    isNaNBits n (quietNaN n (s * 2^(n-1) + (2^(exponentBits n) - 1) * 2^(fractionBits n) + p)) = true := by
  have hfb : 0 < fractionBits n := by
    unfold fractionBits
    split <;> first | decide | split <;> decide
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show fractionBits n - 1 < fractionBits n by omega)
  have hsign : s * 2^(n-1) = (s * 2^(exponentBits n)) * 2^(fractionBits n) := by
    rw [wn, Nat.pow_add, Nat.mul_assoc]
  rw [hsign, show quietNaN n = fun b => b ||| 2^(fractionBits n - 1) from rfl]
  simp only [isNaNBits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have hsum : s * 2^(exponentBits n) * 2^(fractionBits n) + (2^(exponentBits n) - 1) * 2^(fractionBits n) + p =
      p + (s * 2^(exponentBits n) + (2^(exponentBits n) - 1)) * 2^(fractionBits n) := by
    rw [Nat.add_mul, Nat.add_comm p]
  rw [hsum]
  constructor
  · rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lt, Nat.or_zero,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, Nat.zero_add,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos (exponentBits n)) (by decide : 0 < 1))]
  · rw [Nat.or_mod_two_pow, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt lt]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Nat.right_le_or)

private theorem convert32_64_nan (b : Nat) (h : isNaNBits 32 b = true) :
    isNaNBits 64 (convertFloatBits 32 64 b) = true := by
  unfold convertFloatBits
  rw [ite_eq_left h]
  have hp : b % 2^(fractionBits 32) * 2^(fractionBits 64 - fractionBits 32) < 2^(fractionBits 64) := by
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt b (Nat.two_pow_pos (fractionBits 32)))
      (Nat.two_pow_pos (fractionBits 64 - fractionBits 32))
    rwa [← Nat.pow_add, show fractionBits 32 + (fractionBits 64 - fractionBits 32) = fractionBits 64 by decide] at hlt
  exact quiet_nan_parts 64 (b / 2^(32 - 1)) _ rfl hp

private theorem convert64_32_nan (b : Nat) (h : isNaNBits 64 b = true) :
    isNaNBits 32 (convertFloatBits 64 32 b) = true := by
  unfold convertFloatBits
  rw [ite_eq_left h]
  have hp : b % 2^(fractionBits 64) / 2^(fractionBits 64 - fractionBits 32) < 2^(fractionBits 32) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show fractionBits 64 - fractionBits 32 + fractionBits 32 = fractionBits 64 by decide]
    exact Nat.mod_lt b (Nat.two_pow_pos (fractionBits 64))
  exact quiet_nan_parts 32 (b / 2^(64 - 1)) _ rfl hp

theorem read64_fpext (cfg : Config) (a : BitVec 32) :
    read64 (BitVec.ofNat 64 (chosenNaN cfg .fpext 64 (convertFloatBits 32 64 a.toNat))) = fpext (read32 a) := by
  rw [read64_chosen]
  unfold fpext
  by_cases h : isNaNBits 32 a.toNat = true
  · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ h, read64_ofNat, read64_ofNat,
      float_nan_of_bits _ (convert32_64_nan _ h),
      float_nan_of_bits _ (convert32_64_nan _ (by decide))]
  · rw [show (read32 a).toBits.toNat = a.toNat from congrArg BitVec.toNat (read32_bits a h)]

theorem read32_fptrunc (cfg : Config) (a : BitVec 64) :
    read32 (BitVec.ofNat 32 (chosenNaN cfg .fptrunc 32 (convertFloatBits 64 32 a.toNat))) = fptrunc (read64 a) := by
  rw [read32_chosen]
  unfold fptrunc
  by_cases h : isNaNBits 64 a.toNat = true
  · rw [show read64 a = Float.nan from float_nan_of_bits _ h, read32_ofNat, read32_ofNat,
      float_nan_of_bits32 _ (convert64_32_nan _ h),
      float_nan_of_bits32 _ (convert64_32_nan _ (by decide))]
  · rw [show (read64 a).toBits.toNat = a.toNat from congrArg BitVec.toNat (read64_bits a h)]

def fmaPayload (cfg : Config) (n : Nat) (a b c : BitVec n) : BitVec n :=
  BitVec.ofNat n (chosenNaN cfg .fma_float n
    (if cfg.targetArch == .aarch64 && infTimesZero n a.toNat b.toNat &&
        isNaNBits n c.toNat && c.toNat / 2^(fractionBits n - 1) % 2 == 1 then
      defaultNaN cfg n
    else match propagatedNaN cfg n [c.toNat, a.toNat, b.toNat] with
      | some q => quietNaN n q
      | none => fmaBits cfg n a.toNat b.toNat c.toNat))

theorem fp_fma (heap : Heap) (t : JType) (cfg : Config) (n : Nat) (a b c : BitVec n) :
    (if cfg.targetArch == .aarch64 && infTimesZero n a.toNat b.toNat &&
        isNaNBits n c.toNat && c.toNat / 2^(fractionBits n - 1) % 2 == 1 then
       Result.ok (floatBitsVal t n (chosenNaN cfg .fma_float n (defaultNaN cfg n)))
     else Result.ok (floatBitsVal t n (chosenNaN cfg .fma_float n
       (match propagatedNaN cfg n [c.toNat, a.toNat, b.toNat] with
        | some q => quietNaN n q
        | none => fmaBits cfg n a.toNat b.toNat c.toNat)))).bind
      (fun v => pure (BuiltinAction.value v heap)) =
      .ok (.value (.bits t n (fmaPayload cfg n a b c)) heap) := by
  unfold fmaPayload
  split <;> rfl

private theorem has_nan3 (cfg : Config) (n a b c : Nat)
    (h : isNaNBits n a = true ∨ isNaNBits n b = true ∨ isNaNBits n c = true) :
    (propagatedNaN cfg n [c, a, b]).isSome = true := by
  have first : ([c, a, b].find? (isNaNBits n)).isSome = true := by
    rcases h with ha | hb | hc
    · cases hc' : isNaNBits n c <;> simp [hc', ha]
    · cases hc' : isNaNBits n c <;> cases ha' : isNaNBits n a <;> simp [hc', ha', hb]
    · simp [hc]
  unfold propagatedNaN
  dsimp only
  split
  · cases [c, a, b].find? (fun b => isNaNBits n b && b / 2^(fractionBits n - 1) % 2 == 0) with
    | none => exact first
    | some => rfl
  · exact first

private theorem read64_defaultNaN (cfg : Config) :
    read64 (BitVec.ofNat 64 (defaultNaN cfg 64)) = Float.nan := by
  unfold defaultNaN; split <;> rfl

private theorem read32_defaultNaN (cfg : Config) :
    read32 (BitVec.ofNat 32 (defaultNaN cfg 32)) = Float32.nan := by
  unfold defaultNaN; split <;> rfl

private theorem read64_fmaBits_cfg (cfg : Config) (a b c : Nat) :
    read64 (BitVec.ofNat 64 (fmaBits cfg 64 a b c)) =
      read64 (BitVec.ofNat 64 (fmaBits {} 64 a b c)) := by
  unfold fmaBits
  dsimp only
  split
  · exact (read64_defaultNaN cfg).trans (read64_defaultNaN {}).symm
  · split
    · split
      · exact (read64_defaultNaN cfg).trans (read64_defaultNaN {}).symm
      · rfl
    · rfl

private theorem read32_fmaBits_cfg (cfg : Config) (a b c : Nat) :
    read32 (BitVec.ofNat 32 (fmaBits cfg 32 a b c)) =
      read32 (BitVec.ofNat 32 (fmaBits {} 32 a b c)) := by
  unfold fmaBits
  dsimp only
  split
  · exact (read32_defaultNaN cfg).trans (read32_defaultNaN {}).symm
  · split
    · split
      · exact (read32_defaultNaN cfg).trans (read32_defaultNaN {}).symm
      · rfl
    · rfl

theorem read64_fma (cfg : Config) (a b c : BitVec 64) :
    read64 (fmaPayload cfg 64 a b c) = fma (read64 a) (read64 b) (read64 c) := by
  change read64 (fmaPayload cfg 64 a b c) = fma64 (read64 a) (read64 b) (read64 c)
  unfold fmaPayload fma64
  rw [read64_chosen]
  have he : ((read64 a).isNaN || (read64 b).isNaN || (read64 c).isNaN) =
      (isNaNBits 64 a.toNat || isNaNBits 64 b.toNat || isNaNBits 64 c.toNat) := by
    rw [float_nan_bits, float_nan_bits, float_nan_bits]; rfl
  rw [he]
  by_cases h : isNaNBits 64 a.toNat = true ∨ isNaNBits 64 b.toNat = true ∨ isNaNBits 64 c.toNat = true
  · have hor : (isNaNBits 64 a.toNat || isNaNBits 64 b.toNat || isNaNBits 64 c.toNat) = true := by
      rcases h with ha | hb | hc <;> simp [*]
    rw [ite_eq_left hor]
    split
    · exact read64_defaultNaN cfg
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (has_nan3 cfg 64 a.toNat b.toNat c.toNat h)
      rw [hq, read64_ofNat]
      exact float_quiet q (propagated_some hq).2
  · have ha : isNaNBits 64 a.toNat ≠ true := fun ha => h (.inl ha)
    have hb : isNaNBits 64 b.toNat ≠ true := fun hb => h (.inr (.inl hb))
    have hc : isNaNBits 64 c.toNat ≠ true := fun hc => h (.inr (.inr hc))
    have ha' : isNaNBits 64 a.toNat = false := Bool.eq_false_iff.mpr ha
    have hb' : isNaNBits 64 b.toNat = false := Bool.eq_false_iff.mpr hb
    have hc' : isNaNBits 64 c.toNat = false := Bool.eq_false_iff.mpr hc
    have hnone : propagatedNaN cfg 64 [c.toNat, a.toNat, b.toNat] = none := by
      cases hq : propagatedNaN cfg 64 [c.toNat, a.toNat, b.toNat] with
      | none => rfl
      | some q =>
        obtain ⟨hm, hn⟩ := propagated_some hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact (hc hn).elim
        · exact (ha hn).elim
        · exact (hb hn).elim
    simp only [ha', hb', hc', Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnone]
    rw [show (read64 a).toBits.toNat = a.toNat from congrArg BitVec.toNat (read64_bits a ha),
      show (read64 b).toBits.toNat = b.toNat from congrArg BitVec.toNat (read64_bits b hb),
      show (read64 c).toBits.toNat = c.toNat from congrArg BitVec.toNat (read64_bits c hc)]
    exact read64_fmaBits_cfg cfg a.toNat b.toNat c.toNat

theorem read32_fma (cfg : Config) (a b c : BitVec 32) :
    read32 (fmaPayload cfg 32 a b c) = fma (read32 a) (read32 b) (read32 c) := by
  change read32 (fmaPayload cfg 32 a b c) = fma32 (read32 a) (read32 b) (read32 c)
  unfold fmaPayload fma32
  rw [read32_chosen]
  have he : ((read32 a).isNaN || (read32 b).isNaN || (read32 c).isNaN) =
      (isNaNBits 32 a.toNat || isNaNBits 32 b.toNat || isNaNBits 32 c.toNat) := by
    rw [float_nan_bits32, float_nan_bits32, float_nan_bits32]; rfl
  rw [he]
  by_cases h : isNaNBits 32 a.toNat = true ∨ isNaNBits 32 b.toNat = true ∨ isNaNBits 32 c.toNat = true
  · have hor : (isNaNBits 32 a.toNat || isNaNBits 32 b.toNat || isNaNBits 32 c.toNat) = true := by
      rcases h with ha | hb | hc <;> simp [*]
    rw [ite_eq_left hor]
    split
    · exact read32_defaultNaN cfg
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (has_nan3 cfg 32 a.toNat b.toNat c.toNat h)
      rw [hq, read32_ofNat]
      exact float_quiet32 q (propagated_some hq).2
  · have ha : isNaNBits 32 a.toNat ≠ true := fun ha => h (.inl ha)
    have hb : isNaNBits 32 b.toNat ≠ true := fun hb => h (.inr (.inl hb))
    have hc : isNaNBits 32 c.toNat ≠ true := fun hc => h (.inr (.inr hc))
    have ha' : isNaNBits 32 a.toNat = false := Bool.eq_false_iff.mpr ha
    have hb' : isNaNBits 32 b.toNat = false := Bool.eq_false_iff.mpr hb
    have hc' : isNaNBits 32 c.toNat = false := Bool.eq_false_iff.mpr hc
    have hnone : propagatedNaN cfg 32 [c.toNat, a.toNat, b.toNat] = none := by
      cases hq : propagatedNaN cfg 32 [c.toNat, a.toNat, b.toNat] with
      | none => rfl
      | some q =>
        obtain ⟨hm, hn⟩ := propagated_some hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact (hc hn).elim
        · exact (ha hn).elim
        · exact (hb hn).elim
    simp only [ha', hb', hc', Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnone]
    rw [show (read32 a).toBits.toNat = a.toNat from congrArg BitVec.toNat (read32_bits a ha),
      show (read32 b).toBits.toNat = b.toNat from congrArg BitVec.toNat (read32_bits b hb),
      show (read32 c).toBits.toNat = c.toNat from congrArg BitVec.toNat (read32_bits c hc)]
    exact read32_fmaBits_cfg cfg a.toNat b.toNat c.toNat

end Import

end J2L
