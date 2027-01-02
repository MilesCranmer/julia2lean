import Functions

theorem maybe_empty : maybe_first #[] = .nothing := by decide

theorem maybe_present (x : Int64) : maybe_first #[.some x] = .some x := by rfl

theorem maybe_absent : maybe_first #[.nothing] = .nothing := by decide

theorem word_present (s : String) : word_first #[.some s] = .some s := by rfl

theorem memory_present (x : Int64) : mem_first ⟨#[.some x]⟩ = .some x := by rfl

theorem replace_valid (v : Array (Missing ⊕ Float)) (i : Int64) (x : Float)
    (h : 1 ≤ i ∧ i ≤ v.size.toInt64) : replace_reading! v i x = .ok (v.setAt i (.inr x)) := by
  simp only [replace_reading!, ite_eq_left h]

theorem replace_low (v : Array (Missing ⊕ Float)) (x : Float) : replace_reading! v 0 x = .error .BoundsError := by
  simp [replace_reading!]

theorem reading_present (x : Float) : reading #[.inr x] 1 = .ok (.inr x) := by rfl

theorem reading_missing : reading #[.inl {}] 1 = .ok (.inl {}) := by rfl

theorem count_missing : nmissing #[.inl {}] = some (.ok 1) := by cbv

theorem mark_present (x : Float) : absences #[.inr x] = some (.ok #[false]) := by cbv

theorem sample_present (x : Float) : sample_reading ⟨.inr x⟩ = .inr x := by rfl

theorem label_present (s : String) : label_at #[⟨.some s⟩] 1 = .ok (.some s) := by rfl
theorem maybe_false : ¬∀ v, maybe_first v = .nothing := by refute

theorem word_false : ¬∀ v, word_first v = .nothing := by refute
