import Review

example (t : Tree) : identity_self t = true := rfl

example (x y : Float) : same_constant_value (.constant x) (.constant y) = decide (x = y) := rfl
example : same_constant_value (.constant Float.nan) (.constant Float.nan) = true := by decide
example : same_constant_value (.constant (-0.0)) (.constant 0.0) = false := by decide
#print axioms same_constant_value.agreesWithNaNs
