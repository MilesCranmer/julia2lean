import Julia2Lean
set_option julia.timeLimit 30
import_julia "tables.jl"

example : ∀ x : Int64, beside_tables x = x + 1 := fun _ => rfl
