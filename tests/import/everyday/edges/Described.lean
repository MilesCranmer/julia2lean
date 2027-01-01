import Julia2Lean
import_julia "described.jl"

example : ∀ x : Int64, beside_described x = x + 1 := fun _ => rfl
