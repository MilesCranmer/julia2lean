import Julia2Lean
set_option julia.timeLimit 20
import_julia "large.jl"

example (x : Float) : unchanged x = x := rfl
#print axioms unchanged.agrees
