import Julia2Lean
import_julia "messages.jl"

example : ∀ x y : Int64, 0 ≤ x → 0 ≤ y → norm1 ⟨x, y⟩ = x + y := by
  intro x y hx hy
  have h (a : Int64) (ha : 0 ≤ a) : ¬a < 0 := by bv_decide
  simp [norm1, h x hx, h y hy]
example : norm1 ⟨-3, 4⟩ = 7 := by decide
example : ∀ x : Int64, double.Int64 x = 2 * x := fun _ => rfl
example : double.Float64 1.5 = 3.0 := by decide +kernel
#print axioms norm1.agrees
#print axioms double.Int64.agrees

example (x : Int64) : ambiguous x = .error .undefined ↔ x = 0 := by
  unfold ambiguous; split <;> simp_all
example : ambiguous 2 = .ok 1 ∧ ambiguous 0 = .error .undefined := by decide
