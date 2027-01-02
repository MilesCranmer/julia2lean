import Julia2Lean.Import.FloatConvert
import Julia2Lean.Import.Step

namespace J2L

/-- Julia's `muladd(x, y, z)` rounds `x * y + z` once, as `fma` does, or twice. The compiler
chooses each time, so a law about a function that calls `muladd` must hold for both. -/
def muladd {α : Type} [Fma α] [Mul α] [Add α] (fused : Bool) (x y z : α) : α :=
  if fused then fma x y z else x * y + z

namespace Import

/-- The NaN that a product rounded on its own passes to the sum. -/
def productNaN (cfg : Config) (n a b : Nat) : Option Nat :=
  (propagatedNaN cfg n [a, b]).map (quietNaN n) <|>
    if infTimesZero n a b then some (defaultNaN cfg n) else none

/-- What `fmaPayload` returns before the choice of a NaN. -/
def onceBits (cfg : Config) (n a b c : Nat) : Nat :=
  if cfg.targetArch == .aarch64 && infTimesZero n a b && isNaNBits n c && c / 2^(fractionBits n - 1) % 2 == 1 then
    defaultNaN cfg n
  else match propagatedNaN cfg n [c, a, b] with
    | some q => quietNaN n q
    | none => fmaBits cfg n a b c

def muladd64 (cfg : Config) (fused : Bool) (a b c : BitVec 64) : BitVec 64 :=
  if fused then BitVec.ofNat 64 (chosenNaN cfg 64 (onceBits cfg 64 a.toNat b.toNat c.toNat))
  else fpBits cfg 64 ((productNaN cfg 64 a.toNat b.toNat).toList ++ [c.toNat])
    (read64 a * read64 b + read64 c).toBits.toNat

def muladd32 (cfg : Config) (fused : Bool) (a b c : BitVec 32) : BitVec 32 :=
  if fused then BitVec.ofNat 32 (chosenNaN cfg 32 (onceBits cfg 32 a.toNat b.toNat c.toNat))
  else fpBits cfg 32 ((productNaN cfg 32 a.toNat b.toNat).toList ++ [c.toNat])
    (read32 a * read32 b + read32 c).toBits.toNat

private theorem operands {n : Nat} {t : JType} (f : Val → Result Nat) (a b c : BitVec n)
    (h : ∀ x : BitVec n, f (.bits t n x) = .ok x.toNat) :
    List.mapM f [.bits t n a, .bits t n b, .bits t n c] = .ok [a.toNat, b.toNat, c.toNat] := by
  simp only [List.mapM, List.mapM.loop, h]; rfl

/-- `muladd` in the interpreter, for either choice. -/
theorem intrinsic_muladd64 {w : World} {t : JType} (cfg : Config) (fused : Bool) (a b c : BitVec 64)
    (hf : floatFormat w t 64 = true) :
    floatIntrinsic w cfg .muladd_float [.bits t 64 a, .bits t 64 b, .bits t 64 c] fused =
      .ok (.bits t 64 (muladd64 cfg fused a b c)) := by
  simp only [floatIntrinsic, List.head?]
  simp only [pure, bind, Result.bind, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [operands _ a b c (by intro x; simp)]
  unfold muladd64
  cases fused
  · unfold fpBits productNaN read64
    cases h : propagatedNaN cfg 64 (((propagatedNaN cfg 64 [a.toNat, b.toNat]).map (quietNaN 64) <|>
        if infTimesZero 64 a.toNat b.toNat then some (defaultNaN cfg 64) else none).toList ++ [c.toNat]) <;>
      simp_all [floatBitsVal]
  · unfold onceBits
    simp_all [floatBitsVal]
    split <;> rfl

theorem intrinsic_muladd32 {w : World} {t : JType} (cfg : Config) (fused : Bool) (a b c : BitVec 32)
    (hf : floatFormat w t 32 = true) :
    floatIntrinsic w cfg .muladd_float [.bits t 32 a, .bits t 32 b, .bits t 32 c] fused =
      .ok (.bits t 32 (muladd32 cfg fused a b c)) := by
  simp only [floatIntrinsic, List.head?]
  simp only [pure, bind, Result.bind, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [operands _ a b c (by intro x; simp)]
  unfold muladd32
  cases fused
  · unfold fpBits productNaN read32
    cases h : propagatedNaN cfg 32 (((propagatedNaN cfg 32 [a.toNat, b.toNat]).map (quietNaN 32) <|>
        if infTimesZero 32 a.toNat b.toNat then some (defaultNaN cfg 32) else none).toList ++ [c.toNat]) <;>
      simp_all [floatBitsVal]
  · unfold onceBits
    simp_all [floatBitsVal]
    split <;> rfl

open Float.Model in
private theorem nan_operand (s : Format) (x : UnpackedFloat) :
    UnpackedFloat.add s x .notANumber = .notANumber ∧ UnpackedFloat.mul s x .notANumber = .notANumber := by
  cases x <;> exact ⟨rfl, rfl⟩

private theorem add64_nan (x : Float) : x + Float.nan = Float.nan :=
  congrArg (Float.ofModel ∘ Float.Model.pack) (nan_operand .binary64 x.toModel.unpack).1
private theorem mul64_nan (x : Float) : x * Float.nan = Float.nan :=
  congrArg (Float.ofModel ∘ Float.Model.pack) (nan_operand .binary64 x.toModel.unpack).2
private theorem add32_nan (x : Float32) : x + Float32.nan = Float32.nan :=
  congrArg (Float32.ofModel ∘ Float32.Model.pack) (nan_operand .binary32 x.toModel.unpack).1
private theorem mul32_nan (x : Float32) : x * Float32.nan = Float32.nan :=
  congrArg (Float32.ofModel ∘ Float32.Model.pack) (nan_operand .binary32 x.toModel.unpack).2

private theorem signs64 (x m : BitVec 64) (hm : m.toNat < 9223372036854775808) (hx : x.toNat % 9223372036854775808 = m.toNat) :
    x = m ∨ x = m + 0x8000000000000000#64 := by
  have lt : x.toNat < 18446744073709551616 := x.isLt
  by_cases hs : x.toNat < 9223372036854775808
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))
  · refine .inr (BitVec.eq_of_toNat_eq ?_)
    have sum : (m + 0x8000000000000000#64).toNat = (m.toNat + 9223372036854775808) % 18446744073709551616 := BitVec.toNat_add ..
    omega

private theorem mul64_inf_zero (a b : BitVec 64) (h : infTimesZero 64 a.toNat b.toNat = true) :
    read64 a * read64 b = Float.nan := by
  have h : (a.toNat % 9223372036854775808 = 9218868437227405312 ∧ b.toNat % 9223372036854775808 = 0) ∨
      (a.toNat % 9223372036854775808 = 0 ∧ b.toNat % 9223372036854775808 = 9218868437227405312) := by
    simpa [infTimesZero, exponentBits, fractionBits] using h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases signs64 a 0x7ff0000000000000#64 (by decide) (by simpa using ha) with rfl | rfl <;>
      rcases signs64 b 0#64 (by decide) (by simpa using hb) with rfl | rfl <;> decide +kernel
  · rcases signs64 a 0#64 (by decide) (by simpa using ha) with rfl | rfl <;>
      rcases signs64 b 0x7ff0000000000000#64 (by decide) (by simpa using hb) with rfl | rfl <;> decide +kernel

theorem read64_muladd (cfg : Config) (fused : Bool) (a b c : BitVec 64) :
    read64 (muladd64 cfg fused a b c) = muladd fused (read64 a) (read64 b) (read64 c) := by
  cases fused
  · apply read64_fp
    intro q hm hn
    rcases List.mem_append.mp hm with hp | hc
    · have product : read64 a * read64 b = Float.nan := by
        rw [Option.mem_toList] at hp
        unfold productNaN at hp
        cases h : propagatedNaN cfg 64 [a.toNat, b.toNat] with
        | some r =>
          obtain ⟨hr, hnan⟩ := propagated_some h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [show read64 a = Float.nan from float_nan_of_bits _ hnan]; rfl
          · rw [show read64 b = Float.nan from float_nan_of_bits _ hnan]; exact mul64_nan _
        | none =>
          rw [h] at hp
          by_cases hz : infTimesZero 64 a.toNat b.toNat = true
          · exact mul64_inf_zero a b hz
          · simp [hz] at hp
      rw [product]; rfl
    · rw [List.mem_singleton] at hc; subst q
      rw [show read64 c = Float.nan from float_nan_of_bits _ hn]; exact add64_nan _
  · exact (read64_chosen cfg _).trans
      ((read64_chosen cfg _).symm.trans (read64_fma cfg a b c))

private theorem signs32 (x m : BitVec 32) (hm : m.toNat < 2147483648) (hx : x.toNat % 2147483648 = m.toNat) :
    x = m ∨ x = m + 0x80000000#32 := by
  have lt : x.toNat < 4294967296 := x.isLt
  by_cases hs : x.toNat < 2147483648
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))
  · refine .inr (BitVec.eq_of_toNat_eq ?_)
    have sum : (m + 0x80000000#32).toNat = (m.toNat + 2147483648) % 4294967296 := BitVec.toNat_add ..
    omega

private theorem mul32_inf_zero (a b : BitVec 32) (h : infTimesZero 32 a.toNat b.toNat = true) :
    read32 a * read32 b = Float32.nan := by
  have h : (a.toNat % 2147483648 = 2139095040 ∧ b.toNat % 2147483648 = 0) ∨
      (a.toNat % 2147483648 = 0 ∧ b.toNat % 2147483648 = 2139095040) := by
    simpa [infTimesZero, exponentBits, fractionBits] using h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases signs32 a 0x7f800000#32 (by decide) (by simpa using ha) with rfl | rfl <;>
      rcases signs32 b 0#32 (by decide) (by simpa using hb) with rfl | rfl <;> decide +kernel
  · rcases signs32 a 0#32 (by decide) (by simpa using ha) with rfl | rfl <;>
      rcases signs32 b 0x7f800000#32 (by decide) (by simpa using hb) with rfl | rfl <;> decide +kernel

theorem read32_muladd (cfg : Config) (fused : Bool) (a b c : BitVec 32) :
    read32 (muladd32 cfg fused a b c) = muladd fused (read32 a) (read32 b) (read32 c) := by
  cases fused
  · apply read32_fp
    intro q hm hn
    rcases List.mem_append.mp hm with hp | hc
    · have product : read32 a * read32 b = Float32.nan := by
        rw [Option.mem_toList] at hp
        unfold productNaN at hp
        cases h : propagatedNaN cfg 32 [a.toNat, b.toNat] with
        | some r =>
          obtain ⟨hr, hnan⟩ := propagated_some h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ hnan]; rfl
          · rw [show read32 b = Float32.nan from float_nan_of_bits32 _ hnan]; exact mul32_nan _
        | none =>
          rw [h] at hp
          by_cases hz : infTimesZero 32 a.toNat b.toNat = true
          · exact mul32_inf_zero a b hz
          · simp [hz] at hp
      rw [product]; rfl
    · rw [List.mem_singleton] at hc; subst q
      rw [show read32 c = Float32.nan from float_nan_of_bits32 _ hn]; exact add32_nan _
  · exact (read32_chosen cfg _).trans
      ((read32_chosen cfg _).symm.trans (read32_fma cfg a b c))

/-- One `muladd` of a run whose choices are `fused`. -/
theorem step_muladd64 {w : World} {cfg : Config} {fused : Nat → Bool} (heap : Heap) (frames : List Frame)
    (exceptions : List Val) (scope : Val) (n m nextTVar : Nat) (bindings : List (Nat × Nat)) (t : JType) (a b c : BitVec 64)
    (hc : cfg.fusedMuladd = some fun n _ => fused n) (hf : floatFormat w t 64 = true) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope,
        .call (.builtin .muladd_float) [.bits t 64 a, .bits t 64 b, .bits t 64 c], ⟨n, m⟩, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .returning (.bits t 64 (muladd64 (cfg.numbered m) (fused n) a b c)), ⟨n + 1, m + 1⟩, nextTVar, bindings⟩ := by
  have h : builtin w heap (cfg.numbered m) .muladd_float [.bits t 64 a, .bits t 64 b, .bits t 64 c] (some (fused n)) bindings =
      .ok (.value (.bits t 64 (muladd64 (cfg.numbered m) (fused n) a b c)) heap) := by
    have h : builtin w heap (cfg.numbered m) .muladd_float [.bits t 64 a, .bits t 64 b, .bits t 64 c] (some (fused n)) bindings =
        (floatIntrinsic w (cfg.numbered m) .muladd_float [.bits t 64 a, .bits t 64 b, .bits t 64 c] (fused n)).bind fun v => .ok (.value v heap) := rfl
    rw [h, intrinsic_muladd64 (cfg.numbered m) (fused n) a b c hf]; rfl
  simp only [run, step, beq_self_eq_true, ↓reduceIte, hc, Option.map, Config.forCall, Builtin.choosesNaN, h]
  rfl

/-- One `muladd` of a run whose choices are `fused`. -/
theorem step_muladd32 {w : World} {cfg : Config} {fused : Nat → Bool} (heap : Heap) (frames : List Frame)
    (exceptions : List Val) (scope : Val) (n m nextTVar : Nat) (bindings : List (Nat × Nat)) (t : JType) (a b c : BitVec 32)
    (hc : cfg.fusedMuladd = some fun n _ => fused n) (hf : floatFormat w t 32 = true) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope,
        .call (.builtin .muladd_float) [.bits t 32 a, .bits t 32 b, .bits t 32 c], ⟨n, m⟩, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .returning (.bits t 32 (muladd32 (cfg.numbered m) (fused n) a b c)), ⟨n + 1, m + 1⟩, nextTVar, bindings⟩ := by
  have h : builtin w heap (cfg.numbered m) .muladd_float [.bits t 32 a, .bits t 32 b, .bits t 32 c] (some (fused n)) bindings =
      .ok (.value (.bits t 32 (muladd32 (cfg.numbered m) (fused n) a b c)) heap) := by
    have h : builtin w heap (cfg.numbered m) .muladd_float [.bits t 32 a, .bits t 32 b, .bits t 32 c] (some (fused n)) bindings =
        (floatIntrinsic w (cfg.numbered m) .muladd_float [.bits t 32 a, .bits t 32 b, .bits t 32 c] (fused n)).bind fun v => .ok (.value v heap) := rfl
    rw [h, intrinsic_muladd32 (cfg.numbered m) (fused n) a b c hf]; rfl
  simp only [run, step, beq_self_eq_true, ↓reduceIte, hc, Option.map, Config.forCall, Builtin.choosesNaN, h]
  rfl

end Import

end J2L
