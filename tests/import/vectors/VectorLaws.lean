import Functions

/-! # Laws about vectors of any length

`Int64` has no number for a size of `2 ^ 63` or more, so the laws ask for a smaller vector. -/

/-! ## A sum -/

/-- The sum of one more number. -/
theorem sum_next (v : Array Int64) (k : Nat) (h : k < v.size) : (v.toList.take (k+1)).sum = (v.toList.take k).sum + v[k] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.sum_append]; simp

theorem total_eq (v : Array Int64) (small : v.size < 2 ^ 62) : total v = some v.toList.sum := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨h0, h1, -⟩ := v.size_conditions h
  have first (hv : 0 < v.size) : v.getAt 1 = (v.toList.take 1).sum := by
    rw [sum_next v 0 hv, ← v.getAt_toInt64 hv h]; exact (Int64.zero_add _).symm
  simp only [total, h0, h1]
  split
  · simp_all
  split
  · refine whileLoop_through (fun k => (v.getAt (k + 2).toInt64, (k + 3).toInt64, (v.toList.take (k + 1)).sum)) (v.size - 2) ?_ ?_ ?_
    · rw [first (by omega)]; rfl
    · intro k hk
      simp only [total.step, ite_eq_left ((Nat.toInt64_le (by omega) h).mpr (by omega : k + 3 ≤ v.size)), sum_next v (k + 1) (by omega), v.getAt_toInt64 (k := k + 1) (by omega) h, Nat.toInt64_add_one]
    · simp only [total.step, ite_eq_right (Nat.not_toInt64_le (a := v.size - 2 + 3) (by omega) h (by omega))]
      rw [v.getAt_toInt64 (k := v.size - 2 + 1) (by omega) h, ← sum_next, List.take_of_length_le (by simp; omega)]
  · rw [first (by omega), List.take_of_length_le (by simp; omega)]

theorem total_false : ¬∀ v, total v = some 0 := by refute

/-! ## A maximum -/

/-- `m` is the largest of the first `k` numbers. -/
def IsMax (v : Array Int64) (k : Nat) (m : Int64) : Prop :=
  (∃ j, ∃ h : j < v.size, j < k ∧ v[j] = m) ∧ ∀ j (h : j < v.size), j < k → v[j] ≤ m

theorem isMax_next {v : Array Int64} {k : Nat} {m : Int64} (h : IsMax v k m) (hk : k < v.size) :
    IsMax v (k + 1) (if m < v[k] then v[k] else m) := by
  obtain ⟨⟨j, hj, hjk, rfl⟩, le⟩ := h
  split <;> rename_i hlt
  · refine ⟨⟨k, hk, by omega, rfl⟩, fun i hi hik => ?_⟩
    by_cases e : i = k
    · subst e; exact Int64.le_refl _
    · exact Int64.le_of_lt (Int64.lt_of_le_of_lt (le i hi (by omega)) hlt)
  · refine ⟨⟨j, hj, by omega, rfl⟩, fun i hi hik => ?_⟩
    by_cases e : i = k
    · subst e; exact Int64.not_lt.mp hlt
    · exact le i hi (by omega)

theorem largest_isMax (v : Array Int64) (small : v.size < 2 ^ 62) (ne : v.size ≠ 0) :
    ∃ r, largest v = some r ∧ ∃ m, r = .ok m ∧ IsMax v v.size m := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨h0, -, -, -, h2, -, h2'⟩ := v.size_conditions h
  have one : IsMax v 1 (v.getAt 1) := by
    rw [show v.getAt 1 = v[0] from v.getAt_toInt64 (by omega) h]
    exact ⟨⟨0, by omega, by omega, rfl⟩, fun j _ hj => by obtain rfl : j = 0 := by omega
                                                          exact Int64.le_refl _⟩
  simp only [largest, h0, ne, ite_false, h2, h2']
  split
  · rename_i two
    have e : v.getAt 2 = v[1] := v.getAt_toInt64 (k := 1) (by omega) h
    have next := isMax_next one two
    rw [← e] at next
    split <;> rename_i hlt <;> simp only [hlt, ite_true, ite_false] at next <;> split
    · rename_i hs; exact ⟨_, rfl, _, rfl, hs ▸ next⟩
    · refine whileLoop_passes (fun k x => x.2 = (k + 1).toInt64 ∧ k < v.size ∧ IsMax v k x.1) _ v.size ?_ ?_ 2 ⟨rfl, by omega, next⟩
      · rintro k ⟨m, _⟩ y ⟨rfl, hk, max⟩ he
        have := isMax_next max hk
        simp only [largest.step, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
        split at he <;> split at he <;> cases he <;> simp_all only [ite_true, ite_false, Nat.toInt64_add_one, true_and, and_true] <;> omega
      · rintro k ⟨m, _⟩ r ⟨rfl, hk, max⟩ he
        have := isMax_next max hk
        simp only [largest.step, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
        split at he <;> split at he <;> cases he <;> exact ⟨_, rfl, by simp_all⟩
    · rename_i hs; exact ⟨_, rfl, _, rfl, hs ▸ next⟩
    · refine whileLoop_passes (fun k x => x.1 = (k + 1).toInt64 ∧ k < v.size ∧ IsMax v k x.2) _ v.size ?_ ?_ 2 ⟨rfl, by omega, next⟩
      · rintro k ⟨_, m⟩ y ⟨rfl, hk, max⟩ he
        have := isMax_next max hk
        simp only [largest.step2, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
        split at he <;> split at he <;> cases he <;> simp_all only [ite_true, ite_false, Nat.toInt64_add_one, true_and, and_true] <;> omega
      · rintro k ⟨_, m⟩ r ⟨rfl, hk, max⟩ he
        have := isMax_next max hk
        simp only [largest.step2, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
        split at he <;> split at he <;> cases he <;> exact ⟨_, rfl, by simp_all⟩
  · exact ⟨_, rfl, _, rfl, by rw [show v.size = 1 by omega]; exact one⟩

theorem largest_empty : largest #[] = some (.error .BoundsError) := rfl

theorem largest_false : ¬∀ v, largest v ≠ some (.error .BoundsError) := by refute

/-! ## A search -/

theorem position_finds (v : Array Int64) (x : Int64) (small : v.size < 2 ^ 62) :
    ∃ i, position v x = some i ∧ (i = 0 ∧ x ∉ v ∨ 1 ≤ i ∧ i ≤ v.size.toInt64 ∧ v.getAt i = x) := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨-, -, -, h1, -⟩ := v.size_conditions h
  simp only [position, h1]
  split
  · rename_i e; exact ⟨0, rfl, .inl ⟨rfl, by simp [Array.eq_empty_of_size_eq_zero e]⟩⟩
  refine whileLoop_passes (fun k i => i = (k + 1).toInt64 ∧ k < v.size ∧ ∀ j (_ : j < v.size), j < k → v[j] ≠ x) _ v.size ?_ ?_ 0 ⟨rfl, by omega, by omega⟩
  · rintro k _ i ⟨rfl, hk, before⟩ he
    simp only [position.step, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
    split at he
    · cases he
    split at he <;> cases he
    rename_i other more
    refine ⟨hk, Nat.toInt64_add_one _, by omega, fun j hj hjk => ?_⟩
    by_cases e : j = k
    · subst e; exact other
    · exact before j hj (by omega)
  · rintro k _ i ⟨rfl, hk, before⟩ he
    simp only [position.step, v.getAt_toInt64 hk h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) h] at he
    split at he
    · rename_i found
      cases he
      exact .inr ⟨(Nat.toInt64_le (a := 1) (by omega) (by omega)).mpr (by omega), (Nat.toInt64_le (by omega) h).mpr (by omega), by rw [v.getAt_toInt64 hk h]; exact found⟩
    · split at he <;> cases he
      rename_i other last
      refine .inl ⟨rfl, fun hx => ?_⟩
      obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp hx
      by_cases hjk : j = k
      · subst hjk; exact other e
      · exact before j hj (by omega) e

theorem position_false : ¬∀ v x, position v x ≠ some 2 := by refute

/-! ## A new vector -/

theorem doubled_eq (v : Array Int64) (small : v.size < 2 ^ 62) : doubled v = some (v.map (2 * ·)) :=
  comprehension_eq (2 * ·) (by omega) fun _ _ => rfl

theorem copied_eq (v : Array Int64) (small : v.size < 2 ^ 62) : copied v = v := by
  simp only [copied, (v.size_conditions (by omega)).1]
  split
  · rename_i e; exact (Array.eq_empty_of_size_eq_zero e).symm
  · rfl

theorem doubled_false : ¬∀ v, doubled v = some v := by refute

/-! ## A reversal in place -/

/-- `w` is `v` where the first `k` numbers and the last `k` have changed places. -/
def Mirrored (v w : Array Int64) (k : Nat) : Prop :=
  w.size = v.size ∧ ∀ j (h : j < v.size) (h' : j < w.size), w[j] = if j < k ∨ v.size - k ≤ j then v[v.size - 1 - j] else v[j]

theorem mirrored_next {v w : Array Int64} {k : Nat} (m : Mirrored v w k) (h : v.size < 2 ^ 63) (hk : k < v.size / 2) :
    Mirrored v ((w.setAt (k + 1).toInt64 (w.getAt (v.size.toInt64 + 1 - (k + 1).toInt64))).setAt (v.size.toInt64 + 1 - (k + 1).toInt64)
      (w.getAt (k + 1).toInt64)) (k + 1) := by
  obtain ⟨hs, hw⟩ := m
  have e : v.size.toInt64 + 1 - (k + 1).toInt64 = (v.size - 1 - k + 1).toInt64 := by
    rw [Nat.toInt64_add_one, ← Nat.toInt64_sub (by omega)]; congr 1; omega
  rw [e, w.getAt_toInt64 (k := k) (by omega) (by omega), w.getAt_toInt64 (k := v.size - 1 - k) (by omega) (by omega),
    Array.setAt_toInt64 _ _ (by omega), Array.setAt_toInt64 _ _ (by omega)]
  refine ⟨by simp [hs], fun j hj hj' => ?_⟩
  rw [Array.getElem_setIfInBounds (by simpa [hs] using hj), Array.getElem_setIfInBounds (by omega)]
  have h1 := hw k (by omega) (by omega)
  have h2 := hw (v.size - 1 - k) (by omega) (by omega)
  have h3 := hw j hj (by omega)
  rw [ite_eq_right (by omega)] at h1 h2
  split
  · subst_vars; rw [h1, ite_eq_left (by omega)]; congr 1; omega
  split
  · subst_vars; rw [h2, ite_eq_left (by omega)]
  · rw [h3]; congr 1; apply propext; omega

theorem mirrored_end {v w : Array Int64} (m : Mirrored v w (v.size / 2)) : w = v.reverse := by
  obtain ⟨hs, hw⟩ := m
  refine Array.ext (by simp [hs]) fun j h1 h2 => ?_
  rw [hw j (by omega) h1, Array.getElem_reverse]
  split
  · rfl
  · congr 1; omega

theorem mirror_eq (v : Array Int64) (small : v.size < 2 ^ 62) : mirror! v = some v.reverse := by
  have h : v.size < 2 ^ 63 := by omega
  have h2 : 1 ≤ v.size.toInt64 / 2 ↔ 1 ≤ v.size / 2 := by rw [Nat.toInt64_half h]; exact Nat.toInt64_le (a := 1) (by decide) (by omega)
  have start : Mirrored v v 0 := ⟨rfl, fun j _ _ => by rw [ite_eq_right (by omega)]⟩
  simp only [mirror!, h2]
  split
  · obtain ⟨r, hr, e⟩ := whileLoop_passes (step := fun x => mirror!.step v x.fst x.snd) (fun k x => x.2 = (k + 1).toInt64 ∧ k < v.size / 2 ∧ Mirrored v x.1 k) (· = v.reverse) v.size
      (by
        rintro k ⟨w, _⟩ y ⟨rfl, hk, m⟩ he
        have := mirrored_next m h hk
        simp only [mirror!.step, Nat.toInt64_half h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) (by omega : v.size / 2 < 2 ^ 63)] at he
        split at he <;> cases he
        exact ⟨by omega, Nat.toInt64_add_one _, by omega, this⟩)
      (by
        rintro k ⟨w, _⟩ r ⟨rfl, hk, m⟩ he
        have := mirrored_next m h hk
        simp only [mirror!.step, Nat.toInt64_half h, Nat.toInt64_inj (by omega : k + 1 < 2 ^ 63) (by omega : v.size / 2 < 2 ^ 63)] at he
        split at he <;> cases he
        rename_i e
        exact mirrored_end (e ▸ this)) 0 (x := (v, 1)) ⟨rfl, by omega, start⟩
    rw [hr, e]
  · rw [← mirrored_end (v := v) (w := v) (by rw [show v.size / 2 = 0 by omega]; exact start)]

theorem mirror_false : ¬∀ v, mirror! v = some v := by refute

/-! ## A vector of structs -/

theorem firstx_mk (p : Point) : firstx #[p] = .ok p.x := rfl
theorem firstx_false : ¬∀ ps, firstx ps = .ok 0 := by refute
theorem origin_false : ¬∀ ps, origin ps = some 0 := by refute

/-! ## An index that can be out of range -/

theorem put_keeps_size {v w : Array Int64} {i x : Int64} (h : put! v i x = .ok w) : w.size = v.size := by
  unfold put! at h; split at h <;> cases h; simp
theorem put_stores {v w : Array Int64} {i x : Int64} (hv : v.size < 2 ^ 63) (h : put! v i x = .ok w) : w.getAt i = x := by
  unfold put! at h; split at h <;> cases h; exact Array.getAt_setAt hv ‹_›
theorem second_throws (v : Array Int64) (small : v.size < 2 ^ 62) : second v = .error .BoundsError ↔ v.size < 2 := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨-, h1, -⟩ := v.size_conditions h
  simp only [second, h1]
  split
  · simp; omega
  · simp [throw, throwThe, MonadExceptOf.throw]; omega

theorem put_false : ¬∀ v i x, put! v i x = .ok (v.setAt i x) := by refute
theorem dot_false : ¬∀ a b, dot a b ≠ some (.error .BoundsError) := by refute

/-! ## Vectors of `Bool` -/

theorem negated_eq (v : Array Bool) (small : v.size < 2 ^ 62) : negated v = some (v.map (!·)) := by
  have := comprehension_eq (fun b => decide (b = false)) (by omega) (step := fun x => negated.step v x.fst x.snd) fun _ _ => rfl
  exact this.trans (by congr 2; funext b; cases b <;> rfl)

theorem anytrue_eq (v : Array Bool) (small : v.size < 2 ^ 62) : anytrue v = some (decide (true ∈ v)) := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨h0, h1, -⟩ := v.size_conditions h
  have at_ (k : Nat) (hk : k < v.size) : v.getAt (k + 1).toInt64 = v[k] := v.getAt_toInt64 hk h
  have first (hv : 0 < v.size) : v.getAt 1 = v[0] := at_ 0 hv
  simp only [anytrue, h0, h1]
  split
  · rename_i e; simp [Array.eq_empty_of_size_eq_zero e]
  rw [first (by omega)]
  split
  · rename_i e; simp [← e]
  rename_i no
  split
  · obtain ⟨r, hr, e⟩ := whileLoop_passes (step := fun x => anytrue.step v x.fst x.snd)
      (fun k x => x.2 = (k + 2).toInt64 ∧ ∃ h : k < v.size, x.1 = v[k] ∧ ∀ j (h : j < v.size), j < k → v[j] = false) (· = decide (true ∈ v)) v.size
      (by
        rintro k ⟨b, _⟩ y ⟨rfl, hk, rfl, before⟩ he
        simp only [anytrue.step, Nat.toInt64_le (by omega : k + 2 < 2 ^ 63) h] at he
        split at he
        · cases he
        split at he <;> cases he
        rename_i here more
        refine ⟨hk, Nat.toInt64_add_one _, by omega, at_ (k + 1) (by omega), fun j hj hjk => ?_⟩
        by_cases e : j = k
        · subst e; simpa using here
        · exact before j hj (by omega))
      (by
        rintro k ⟨b, _⟩ r ⟨rfl, hk, rfl, before⟩ he
        simp only [anytrue.step, Nat.toInt64_le (by omega : k + 2 < 2 ^ 63) h] at he
        split at he
        · rename_i here; cases he; simp [← here]
        split at he <;> cases he
        rename_i here last
        refine (decide_eq_false fun hx => ?_).symm
        obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp hx
        by_cases hjk : j = k
        · subst hjk; exact here e
        · exact absurd (e.symm.trans (before j hj (by omega))) (by decide)) 1 (x := (v.getAt 2, 3))
      ⟨rfl, by omega, at_ 1 (by omega), fun j _ hj => by obtain rfl : j = 0 := by omega
                                                         simpa using no⟩
    rw [hr, e]
  · congr 1; symm; refine decide_eq_false fun hx => ?_
    obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp hx
    obtain rfl : j = 0 := by omega
    exact no e

theorem switch_twice (v w : Array Bool) (i : Int64) (hv : v.size < 2 ^ 63) (h : switch! v i = .ok w) : switch! w i = .ok v := by
  unfold switch! at h; split at h <;> cases h
  rename_i hi
  have same : (v.setAt i (decide (v.getAt i = false))).getAt i = decide (v.getAt i = false) := Array.getAt_setAt hv hi
  simp only [switch!, Array.size_setAt, hi, and_self, ite_true, same]
  obtain ⟨k, hk, rfl⟩ := Array.exists_position hv hi
  simp only [Array.setAt_toInt64 _ _ (by omega : k < 2 ^ 63 - 1), v.getAt_toInt64 hk hv]
  congr 1
  ext j hj
  · simp
  · by_cases hjk : k = j <;> simp_all

theorem negated_false : ¬∀ v, negated v = some v := by refute
theorem anytrue_false : ¬∀ v, anytrue v = some false := by refute

/-! ## Longer and shorter vectors -/

theorem add_at_the_end (v : Array Int64) (x : Int64) : (add! v x).toList = v.toList ++ [x] := by simp [add!]

theorem add_one_element (v : Array Int64) (x : Int64) : (add! v x).size = v.size + 1 := by simp [add!]

theorem add_then_remove (v : Array Int64) (x : Int64) : (add! v x).pop = v := by simp [add!]

theorem taken_empty : taken! #[] = .error .ArgumentError := rfl

/-! ## Vectors of a known length -/

theorem pair_elements (x y : Int64) : pair x y = #[x, y] := rfl
theorem named_elements (s : String) : named s = #[s, "b"] := rfl
theorem single_element (x : Int64) : single x = #[x] := rfl

theorem pair_order_false : ¬∀ x y : Int64, pair x y = #[y, x] := by refute
