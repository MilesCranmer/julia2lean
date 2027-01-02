import Functions

open J2L

/-- At most one word changes: the number of words stays the same, and the words do if `old` is not among them. -/
theorem replace_first_keeps (words : Array String) (old new : String) (small : words.size < 2 ^ 62) :
    ∃ r, replace_first! words old new = some r ∧ r.2.size = words.size ∧ (r.1 = false → r.2 = words) := by
  have size := words.size_conditions (by omega)
  simp only [replace_first!, size]
  split
  · exact ⟨_, rfl, rfl, fun _ => rfl⟩
  refine whileLoop_passes (fun k i => i = (k + 1).toInt64 ∧ k < words.size) _ words.size ?_ ?_ 0 ⟨rfl, by omega⟩
  · rintro k _ i ⟨rfl, hk⟩ next
    have last : (k + 1).toInt64 = words.size.toInt64 ↔ k + 1 = words.size := Nat.toInt64_inj (by omega) (by omega)
    grind [replace_first!.step, Nat.toInt64_add_one]
  · rintro k _ i ⟨rfl, hk⟩ done
    grind [replace_first!.step, Array.size_setAt]

theorem long_ones : words_over #["a", "tree", "of"] 1 = some #["tree", "of"] := by
  unfold words_over
  exact whileLoop_eq 3 rfl

theorem names_in_stock : in_stock #[⟨"pen", 2⟩, ⟨"ink", 0⟩] = some #["pen"] := by
  unfold in_stock
  exact whileLoop_eq 2 rfl

theorem never_replaces : ¬∀ words old new, replace_first! words old new = some (false, words) := by refute
