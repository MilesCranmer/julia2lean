import Functions

theorem best_law (x : Int64) : best #[x] = some (.some x) := by
  unfold best
  first | rfl | exact whileLoop_eq 2 rfl

theorem best_false : ¬∀ v, best v = some .nothing := by refute

theorem firstpositive_law : firstpositive #[-1, 0, 3, 4] = some (.some 3) := by
  unfold firstpositive
  exact whileLoop_eq 5 rfl

theorem firstpositive_false : ¬∀ v, firstpositive v = some .nothing := by refute

theorem mixed_law : mixed 3 = some true := by
  unfold mixed
  exact whileLoop_eq 4 rfl

theorem mixed_false : ¬∀ n, mixed n = some false := by refute

theorem twoslots_law : twoslots 4 = some 1 := by
  unfold twoslots
  exact whileLoop_eq 5 rfl

theorem twoslots_false : ¬∀ n, twoslots n = some 0 := by refute

theorem nested_law : nested 4 = some (.some 4) := by cbv

theorem nested_false : ¬∀ n, nested n ≠ some .nothing := by refute

theorem toggle_law : toggle 4 = some true := by cbv

theorem toggle_false : ¬∀ n, toggle n = some true := by refute

theorem repeated_law : repeated! #[2, 3] = some (34, #[13, 14]) := by cbv

theorem repeated_false : ¬∀ v, repeated! v = some (0, v) := by refute

theorem report_last_law : report_last 3 = some 0 := by
  unfold report_last
  exact whileLoop_eq 4 rfl

theorem report_last_false : ¬∀ n, report_last n = some n := by refute
