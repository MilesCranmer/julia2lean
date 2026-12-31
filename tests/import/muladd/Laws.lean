import Functions

/-! # Laws about functions that call `muladd`

`fused k` says whether call number `k`, counted from 0, rounds once. A law holds for every choice. -/

open J2L

#print once
#print quadratic
#print horner.step

theorem quadratic_zero (fused : Nat → Bool) : quadratic fused 0.0 = 1.0 := by
  unfold quadratic J2L.muladd
  cases fused 0 <;> cases fused 1 <;> decide +kernel

/-- A run without passes calls no `muladd`. -/
theorem horner_none (fused : Nat → Bool) (x : Float) (n : Int64) (h : n < 1) : horner fused x n = some 0.0 := by
  simp [horner, Int64.not_le.mpr h]

theorem once_twice (fused : Nat → Bool) (x y z : Float) (h : fused 0 = false) : once fused x y z = x * y + z := by
  simp [once, J2L.muladd, h]

theorem once_fma (fused : Nat → Bool) (x y z : Float) (h : fused 0 = true) : once fused x y z = fma x y z := by
  simp [once, J2L.muladd, h]

theorem integers_eq (a b c : Int64) : integers a b c = a * b + c := rfl
theorem unused_eq (x : Float) : unused x = x + 1.0 := rfl

/-! Each of these laws holds for one of the two choices only. -/

theorem not_twice : ¬ ∀ (fused : Nat → Bool) (x y z : Float), once fused x y z = x * y + z := by refute
theorem not_once : ¬ ∀ (fused : Nat → Bool) (x y z : Float), once fused x y z = fma x y z := by refute
theorem not_once32 : ¬ ∀ (fused : Nat → Bool) (x y z : Float32), once32 fused x y z = fma x y z := by refute
