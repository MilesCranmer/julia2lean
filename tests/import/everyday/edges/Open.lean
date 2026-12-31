import Julia2Lean
import_julia "open.jl"

example (x : Int64) : filled x = x + 1 := rfl
example (x : Int64) : copied x = x := rfl
example (x : Int8) : one_byte x = x := rfl
