import NaNs
import Proofs

/-! # Laws that hold whichever NaN an operation returns -/

theorem isnan_commutes_always (x y : Float) : isnan_commutes x y = true := by
  simp [isnan_commutes, float_add_comm x y]
