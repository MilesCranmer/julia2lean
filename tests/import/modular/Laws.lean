import SumLaw

theorem total_false : ¬∀ v, total v = some 0 := by refute

theorem largest_law : largest #[-8, -5, -2, -7] = some (.ok (-2)) := by
  unfold largest
  exact whileLoop_eq 4 rfl

theorem largest_false : ¬∀ v, largest v ≠ some (.error .ArgumentError) := by refute

-- After `k` passes, the elements before the next one are filtered.
theorem positive_law (v : Array Int64) (small : v.size < 2 ^ 63 - 1) : positive v = some (v.filter (0 < ·)) := by
  have h : v.size < 2 ^ 63 := by omega
  have next (k : Nat) (hk : k ≤ v.size) : (k + 1).toInt64 ≤ v.size.toInt64 ↔ k < v.size := by
    rw [Nat.toInt64_le (by omega) h]; omega
  have one (k : Nat) (hk : k < v.size) : (v.extract 0 (k + 1)).filter (0 < ·) =
      if 0 < v[k] then ((v.extract 0 k).filter (0 < ·)).push v[k] else (v.extract 0 k).filter (0 < ·) := by
    have : v.extract 0 (k + 1) = (v.extract 0 k).push v[k] := by simp
    rw [this, Array.filter_push]; simp
  simp only [positive, (v.size_conditions h).1]
  split
  · rename_i e; simp [Array.eq_empty_of_size_eq_zero e]
  have := whileLoop_passes (step := fun x => positive.step v x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun k x => k < v.size ∧ x.1 = (v.extract 0 k).filter (0 < ·) ∧ x.2.1 = v.getAt (k + 1).toInt64 ∧ x.2.2.1 = (k + 2).toInt64)
    (· = v.filter (0 < ·)) v.size
    (by
      rintro k ⟨xs, a, i, j⟩ y ⟨hk, rfl, rfl, rfl⟩ he
      simp only [positive.step, next (k + 1) (by omega), v.getAt_toInt64 hk h] at he
      have more : k + 1 < v.size := by grind
      simp only [more, ite_true] at he
      refine ⟨hk, more, ?_⟩
      rw [one k hk]
      split at he <;> cases he <;> rename_i p <;> exact ⟨by simp [p], rfl, Nat.toInt64_add_one _⟩)
    (by
      rintro k ⟨xs, a, i, j⟩ r ⟨hk, rfl, rfl, rfl⟩ he
      simp only [positive.step, next (k + 1) (by omega), v.getAt_toInt64 hk h] at he
      have all := one k hk
      rw [show k + 1 = v.size by grind, Array.extract_size] at all
      grind)
    (x := (#[], v.getAt 1, 2, 1)) 0 ⟨by omega, by simp, rfl, rfl⟩
  simpa using this

theorem positive_false : ¬∀ v, positive v = some v := by refute

theorem sorted_law : sorted #[3, 1, 2] = some (.ok #[1, 2, 3]) := by cbv

theorem sorted_false : ¬∀ v, sorted v = some (.ok v) := by refute

-- Repeat each sample to exercise every insertion-sort length.
/-- error: refute: the sampled inputs give no counterexample -/
#guard_msgs in
example (v : Array Int64) : (List.range 41).all (fun n =>
    let a := Array.ofFn fun i : Fin n => v.getD (i.val % v.size) 0
    match sorted a with
    | some (.ok _) => true
    | _ => false) = true := by refute

theorem sorted_in_order : sorted (.ofFn fun i : Fin 41 => i.val.toInt64) = some (.error .undefined) := by cbv

theorem sorted_from_41 : sorted (.ofFn fun i : Fin 41 => (41 - i.val).toInt64 % 7) = some (.error .undefined) := by cbv

theorem evens_law : evens 4 = some #[2, 4, 6, 8] := by cbv

theorem evens_false : ¬∀ n, evens n = some #[] := by refute

theorem add_all_law (a : Array Int64) (x y : Int64) :
    add_all! a #[x, y] = some ((a.push x).push y) := by
  unfold add_all!
  exact whileLoop_eq 2 rfl

theorem add_all_false : ¬∀ a b, add_all! a b = some a := by refute

theorem twice_law (v : Array Int64) (x : Int64) : twice! v x = (v.push x).push x := rfl

theorem twice_false : ¬∀ v x, twice! v x = v.push x := by refute

theorem pairsums_law : pairsums 4 = some 30 := by
  unfold pairsums
  exact whileLoop_eq 4 rfl

theorem pairsums_false : ¬∀ n, pairsums n = some 0 := by refute
