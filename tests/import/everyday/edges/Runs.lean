import Julia2Lean
import_julia "runs.jl"

example (x : Float) : simd_first x = .error .undefined ↔ x < 0.0 := by
  unfold simd_first; split <;> simp_all
example (x : Float) : simd_second x = .error .undefined ↔ ¬0.0 ≤ x := by
  unfold simd_second; split <;> simp_all
example (x : Float) : hidden_simd x = .error .undefined ↔ (x == 987654321.0) = true := by
  unfold hidden_simd; split <;> simp_all
example : simd_first 2 = .ok 2 ∧ simd_first (-1) = .error .undefined := by decide +kernel
example : simd_second 2 = .ok 2 ∧ simd_second (-1) = .error .undefined := by decide +kernel
example : hidden_simd 2 = .ok 2 ∧ hidden_simd 987654321.0 = .error .undefined := by decide +kernel

example (x : Int64) : threads_first x = .error .undefined ↔ x < 0 := by
  unfold threads_first; split <;> simp_all
example (x : Int64) : threads_second x = .error .undefined ↔ ¬0 ≤ x := by
  unfold threads_second; split <;> simp_all
example : threads_first 2 = .ok 2 ∧ threads_first (-1) = .error .undefined := by decide
example : threads_second 2 = .ok 2 ∧ threads_second (-1) = .error .undefined := by decide
