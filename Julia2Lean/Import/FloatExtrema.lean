import Julia2Lean.Import.FloatOps

namespace J2L.Import

private theorem has_nan (cfg : Config) (n a b : Nat)
    (h : isNaNBits n a = true ∨ isNaNBits n b = true) :
    (propagatedNaN cfg n [a,b]).isSome = true := by
  have first : ([a,b].find? (isNaNBits n)).isSome = true := by
    rcases h with ha | hb
    · simp [ha]
    · cases ha : isNaNBits n a <;> simp [ha, hb]
  unfold propagatedNaN
  dsimp only
  split
  · cases [a,b].find? (fun b => isNaNBits n b && b / 2^(fractionBits n - 1) % 2 == 0) with
    | none => exact first
    | some => rfl
  · exact first

/-- Julia chooses between the operands by the sign of their difference, including
when they are opposite signed zeros. Lean's `min` and `max` use `≤` instead. -/
def select64 (largest : Bool) (x y : Float) : Float :=
  if (x-y).toBits.toNat / 2^63 != 0 then (if largest then y else x) else (if largest then x else y)
def select32 (largest : Bool) (x y : Float32) : Float32 :=
  if (x-y).toBits.toNat / 2^31 != 0 then (if largest then y else x) else (if largest then x else y)

def extreme64 (cfg : Config) (largest : Bool) (a b : BitVec 64) : BitVec 64 :=
  fpBits cfg (if largest then .max_float else .min_float) 64 [a.toNat, b.toNat]
    (select64 largest (read64 a) (read64 b)).toBits.toNat
def extreme32 (cfg : Config) (largest : Bool) (a b : BitVec 32) : BitVec 32 :=
  fpBits cfg (if largest then .max_float else .min_float) 32 [a.toNat, b.toNat]
    (select32 largest (read32 a) (read32 b)).toBits.toNat

end J2L.Import

namespace J2L
open Import

def min64 (x y : Float) : Float := if x.isNaN || y.isNaN then .nan else select64 false x y
def max64 (x y : Float) : Float := if x.isNaN || y.isNaN then .nan else select64 true x y
def min32 (x y : Float32) : Float32 := if x.isNaN || y.isNaN then .nan else select32 false x y
def max32 (x y : Float32) : Float32 := if x.isNaN || y.isNaN then .nan else select32 true x y

namespace Import

theorem read64_extreme (cfg : Config) (largest : Bool) (a b : BitVec 64) :
    read64 (extreme64 cfg largest a b) = (if largest then max64 else min64) (read64 a) (read64 b) := by
  have he : (if largest then max64 else min64) (read64 a) (read64 b) =
      if isNaNBits 64 a.toNat || isNaNBits 64 b.toNat then Float.nan else select64 largest (read64 a) (read64 b) := by
    rw [float_nan_bits, float_nan_bits]; cases largest <;> rfl
  rw [he]; split
  · rename_i h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (has_nan cfg _ _ _ (Bool.or_eq_true _ _ |>.mp h))
    unfold extreme64 fpBits
    rw [read64_chosen, read64_ofNat, hq]
    exact float_quiet _ (propagated_some hq).2
  · rename_i h
    apply read64_fp
    intro q hm hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [hn] at h

theorem read32_extreme (cfg : Config) (largest : Bool) (a b : BitVec 32) :
    read32 (extreme32 cfg largest a b) = (if largest then max32 else min32) (read32 a) (read32 b) := by
  have he : (if largest then max32 else min32) (read32 a) (read32 b) =
      if isNaNBits 32 a.toNat || isNaNBits 32 b.toNat then Float32.nan else select32 largest (read32 a) (read32 b) := by
    rw [float_nan_bits32, float_nan_bits32]; cases largest <;> rfl
  rw [he]; split
  · rename_i h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (has_nan cfg _ _ _ (Bool.or_eq_true _ _ |>.mp h))
    unfold extreme32 fpBits
    rw [read32_chosen, read32_ofNat, hq]
    exact float_quiet32 _ (propagated_some hq).2
  · rename_i h
    apply read32_fp
    intro q hm hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [hn] at h

end Import
end J2L
