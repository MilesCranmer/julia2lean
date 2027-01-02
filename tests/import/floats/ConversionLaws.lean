import Conversions

/-! Laws about conversions from floats to integers and Booleans. -/

example : truncated 2.0 = .ok 2 := by decide
example : truncated (-3.0) = .ok (-3) := by decide
example : rounded 3.0 = .ok 3 := by decide
example : exact_i32 (-7.0) = -7 := by decide
example : bit_u 1.5 = true := by decide
example : bit_u 0.5 = false := by decide
example : bit_s (-1.5) = true := by decide

theorem truncated_nan : truncated .nan = .error .InexactError := by decide
theorem exact_nan : exact_i32 .nan = 0 := by decide

theorem exact_outside (x : Float32) (h : ¬ x < 2147483648.0) : exact_i32 x = 0 := by
  simp [exact_i32, h]

theorem bit_outside (x : Float) (h : ¬ x < 2.0) : bit_u x = false := by simp [bit_u, h]

theorem quarter_eq (x : Float) : quarter x = x * 0.25 + 2.0 := rfl

theorem at_half_eq (x : Float) : at_half x = (x == 0.5) := rfl

theorem wide_limit_eq (x : Float) (h : ¬ x < 2147483648.0) : wide_limit x = 0 := by
  unfold wide_limit; split <;> simp_all
