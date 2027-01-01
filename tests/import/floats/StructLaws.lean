import Structs

/-! Laws about comparisons of structs with floats. `=` tells `0.0` from `-0.0`, as `===` does. -/

example : at_origin ⟨0.0, 0.0⟩ = true := by decide
example : at_origin ⟨-0.0, 0.0⟩ = false := by decide
example : at_minus_zero ⟨-0.0, 0.0⟩ = true := by decide

theorem at_origin_iff (p : Spot) : at_origin p = true ↔ p = ⟨0.0, 0.0⟩ := by
  cases p; simp [at_origin]

theorem not_origin_eq (p : Spot) : not_origin p = !at_origin p := by
  simp only [not_origin, at_origin]; repeat' split <;> simp_all

theorem never_home (p : Spot) : at_origin (moved_home p) = false := by
  have : (1.0 : Float) ≠ 0.0 := by decide
  by_cases hx : p.x = 0.0 <;> by_cases hy : p.y = 0.0 <;> simp [moved_home, at_origin, hx, hy, this]

theorem no_nan_at_origin (y : Float) : at_origin ⟨.nan, y⟩ = false := by
  have : Float.nan ≠ 0.0 := by decide
  simp [at_origin, this]

/-- Unlike `at_origin`, a method of its own takes `-0.0` for zero. -/
example : at_centre ⟨-0.0, 0.0⟩ = true := by decide

example : ¬∀ p : Spot, at_origin p = true := by refute
