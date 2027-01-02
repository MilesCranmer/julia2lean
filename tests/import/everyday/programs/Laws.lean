import Functions
/-! Laws about functions in the style of everyday scripts. -/

theorem tally_empty : tally #[] = some ⟨0, 0⟩ := rfl

theorem spread_empty : spread #[] = some .nothing := rfl

theorem reversed_range (v : Array Bool) (a b : Int64) (h : ¬a ≤ b) : midflags v a b = .ok #[] := by
  simp [midflags, h]

theorem factorial_negative (n : Int64) (h : n < 0) : fact n = some (throw .DomainError) := by
  simp [fact, h]

theorem filled_negative (n x : Int64) (h : n < 0) : filled n x = some (throw .ArgumentError) := by
  simp [filled, h]

theorem histogram_negative (v : Array Int64) (n : Int64) (h : n < 0) : histogram v n = some (throw .ArgumentError) := by
  simp [histogram, h]

theorem pick_nothing (v : Array Int64) : pick v #[] = some (.ok #[]) := rfl

theorem no_items (k : Int64) : track #[] k = some (0, 0) := rfl

theorem tally_three : tally #[4, 5, 6] = some ⟨3, 15⟩ := by
  unfold tally
  exact whileLoop_eq 4 rfl

theorem first_negative : firstneg #[3, -1, -2] = some (.some 2) := by
  unfold firstneg
  exact whileLoop_eq 4 rfl

theorem filled_three (x : Int64) : filled 3 x = some (.ok #[x, x, x]) := by
  unfold filled
  exact whileLoop_eq 4 rfl

theorem evens_false : ¬∀ v, evens v = some (.ok v) := by refute

theorem range_false : ¬∀ v a b, midflags v a b = .ok v := by refute

theorem pick_false : ¬∀ v i, pick v i = some (.ok v) := by refute

theorem histogram_false : ¬∀ v n, histogram v n = some (.ok v) := by refute

theorem parity_false : ¬∀ n, parity n = some (.ok 0) := by refute
