import Functions

theorem byte_zero (s : String) : byte_at s 0 = .error .BoundsError := by simp [byte_at]
theorem byte_empty : byte_at "" 1 = .error .BoundsError := by decide
theorem byte_multibyte : byte_at "é" 2 = .ok 169 := by decide
theorem byte_nul : byte_at "a\x00b" 2 = .ok 0 := by decide

example : ¬∀ (s : String), byte_at s 1 ≠ .error .BoundsError := by refute
