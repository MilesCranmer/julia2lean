import Functions

example : nested_string_equal false = .error .undefined := by decide
example : nested_string_equal true = .ok true := by decide
example : string_length_c false = .error .undefined := by decide
example : string_length_c true = .ok 1 := by decide

#print axioms nested_string_equal.agrees
#print axioms string_length_c.agrees
