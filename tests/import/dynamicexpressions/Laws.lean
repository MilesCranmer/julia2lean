import Functions

theorem feature_roundtrip (i : UInt16) : leaf_feature i = i := by rfl

/-- Propositional equality includes NaN and distinguishes the two signed zeros. -/
theorem value_roundtrip (x : Float) : leaf_value x = x := by rfl

/-- After `set_node!`, changing the original feature leaves the copy alone. -/
theorem copied_feature_unchanged (i j : UInt16) : copied_feature i j = i := by rfl

/-- `set_node!` copies the value of a constant or the feature index of a variable. -/
theorem copied_payload_eq (isConst : Bool) (x : UInt16) : copied_payload isConst x = x := by
  cases isConst <;> rfl
