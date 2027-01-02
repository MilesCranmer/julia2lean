import Julia2Lean
import_julia "open.jl"

example (x : Int64) : filled x = x + 1 := rfl
example (x : Int64) : copied x = x := rfl
example (x : Int8) : one_byte x = x := rfl

example (x : Int64) : rarely_written x = .error .undefined ↔ x = 987654321 := by
  unfold rarely_written; split <;> simp_all
example : rarely_written 0 = .ok true ∧ rarely_written 987654321 = .error .undefined := by decide

example (i : Int64) : skipped_tuple i = .error .undefined ↔ ¬(1 ≤ i ∧ i ≤ 3) := by
  unfold skipped_tuple
  split
  · simp; bv_decide
  · split
    · simp; bv_decide
    · split <;> simp <;> bv_decide
example : skipped_tuple 2 = .ok 20 ∧ skipped_tuple 4 = .error .undefined := by decide

example (i : Int64) : skipped_array i = .error .undefined ↔ i = 987654321 := by
  unfold skipped_array; split <;> simp_all
example (i : Int64) : caught_index i = .error .undefined ↔ i = 987654321 := by
  unfold caught_index; split <;> simp_all
example (i : Int64) : skipped_argument i = .error .undefined ↔ i = 987654321 := by
  unfold skipped_argument; split <;> simp_all
example (x : Int64) : tests_later x = .error .undefined ↔ x = 987654321 := by
  unfold tests_later; split <;> simp_all
example (x : Int64) : unchecked_field x = .error .undefined ↔ x = 987654321 := by
  unfold unchecked_field; split <;> simp_all

example : skipped_array 2 = .ok 2 ∧ skipped_array 987654321 = .error .undefined := by decide
example : caught_index 2 = .ok 2 ∧ caught_index 987654321 = .error .undefined := by decide
example : skipped_argument 2 = .ok 2 ∧ skipped_argument 987654321 = .error .undefined := by decide
example : tests_later 2 = .ok 2 ∧ tests_later 987654321 = .error .undefined := by decide
example : unchecked_field 2 = .ok 2 ∧ unchecked_field 987654321 = .error .undefined := by decide

/-! Enough memory is a condition of the theorem, so the function does not show when Julia runs out of it. -/
example : asks_for 3 = .ok 3 ∧ asks_for (2 ^ 40) = .ok (2 ^ 40) ∧ asks_for (-1) = .error .ArgumentError := by decide
