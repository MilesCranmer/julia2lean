import Julia2Lean
import_julia "simd.jl"
import_julia "choices.jl"

#check norm2_plain.agrees
#check integer_simd.agrees
example : checked 1.5 = .ok 1 := by decide
example : checked Float.inf = .error .InexactError := by decide
example : guarded (-2.5) = -2 := by decide
example : guarded Float.nan = 0 := by decide
example : guarded_eager 255.5 = 255 := by decide
example : guarded_eager 256.0 = 0 := by decide
example : mixed_order 9223372036854775808.0 9223372036854775807 = false := by decide
