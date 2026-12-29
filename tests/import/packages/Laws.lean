import Functions

theorem increment_eq (x : Int64) : increment x = x + 1 := by rfl
#print axioms increment.agrees
example : ¬∀ x : Int64, increment x = x := by refute
