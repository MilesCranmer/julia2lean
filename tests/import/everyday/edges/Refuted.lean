import Values

example (x : Int64) : parity x = "odd" := by refute
example (x : Int64) : direction x = ⟨"up"⟩ := by refute
example (a b : Int64) : (sum_and_difference a b).2 ≠ 7 := by refute
example (x : Int64) : (labelled x).1 = "small" := by refute
