import Functions

open J2L

theorem row_length_first (rows : Array (Array Int64)) (h : 1 ≤ rows.size.toInt64) :
    row_length rows 1 = .ok (rows.getAt 1).size.toInt64 := by
  simp [row_length, h]

theorem names_outside (v : Array Account) : names v 0 = .error .BoundsError := by
  simp [names, throw, throwThe, MonadExceptOf.throw]

theorem funds_empty : funds #[] = some 0 := by rfl

theorem total_rows_empty : total_rows #[] = some 0 := by rfl

/-- The owner of an account does not depend on its balance. -/
theorem names_balance (a : Account) (b : Int64) : names #[a] 1 = names #[{ a with balance := b }] 1 := by rfl

theorem row_length_false : ¬∀ rows, row_length rows 1 = row_length rows 2 := by refute

theorem total_rows_false : ¬∀ rows, total_rows rows = some 0 := by refute

theorem funds_false : ¬∀ v, funds v = some 0 := by refute

theorem class_size_false : ¬∀ v, class_size v 1 ≠ .ok 1 := by refute
