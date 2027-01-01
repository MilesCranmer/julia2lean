import Julia2Lean.Import.Data
import Julia2Lean.Import.WhileLoop

/-!
# Lemmas for laws about vectors

An imported function on a vector counts positions with `Int64`, from 1. These lemmas turn that into Lean's positions, which
are natural numbers from 0.
-/

/-! ## Sizes and positions as `Int64`

A natural number below `2 ^ 63` does not wrap. -/

theorem Nat.toInt_toInt64 {n : Nat} (h : n < 2 ^ 63) : n.toInt64.toInt = n := Int64.toInt_ofNat_of_lt h

theorem Nat.toInt64_le {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : a.toInt64 ≤ b.toInt64 ↔ a ≤ b := by
  rw [Int64.le_iff_toInt_le, toInt_toInt64 ha, toInt_toInt64 hb]; omega

theorem Nat.toInt64_lt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : a.toInt64 < b.toInt64 ↔ a < b := by
  rw [Int64.lt_iff_toInt_lt, toInt_toInt64 ha, toInt_toInt64 hb]; omega

theorem Nat.toInt64_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : a.toInt64 = b.toInt64 ↔ a = b := by
  rw [← Int64.toInt_inj, toInt_toInt64 ha, toInt_toInt64 hb]; omega

theorem Nat.toInt64_add (a b : Nat) : (a + b).toInt64 = a.toInt64 + b.toInt64 := Int64.ofNat_add a b

theorem Nat.toInt64_add_one (n : Nat) : n.toInt64 + 1 = (n + 1).toInt64 := (toInt64_add n 1).symm

theorem Nat.not_toInt64_le {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : b < a) : ¬a.toInt64 ≤ b.toInt64 := by
  rw [toInt64_le ha hb]; omega

theorem Nat.one_lt_toUInt64 {n : Nat} (h : n < 2 ^ 63) : 1 < n.toInt64.toUInt64 ↔ 1 < n := by
  rw [UInt64.lt_iff_toNat_lt]
  have : n.toInt64.toUInt64.toNat = n := by
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat]; omega
  rw [this]; rfl

theorem Nat.toInt64_sub {a b : Nat} (h : b ≤ a) : (a - b).toInt64 = a.toInt64 - b.toInt64 := by
  rw [← Int64.add_left_inj (c := b.toInt64), ← Nat.toInt64_add, Nat.sub_add_cancel h, Int64.sub_add_cancel]

theorem Nat.toInt64_half {n : Nat} (h : n < 2 ^ 63) : n.toInt64 / 2 = (n / 2).toInt64 := by
  rw [← Int64.toInt_inj, Int64.toInt_div, toInt_toInt64 h, toInt_toInt64 (by omega)]
  show ((n : Int).tdiv 2).bmod (2 ^ 64) = _
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.bmod_def]; omega

/-! ## Elements -/

/-- Julia's `v[k + 1]` is Lean's `v[k]`. -/
theorem Array.getAt_toInt64 {α : Type} [Inhabited α] (v : Array α) {k : Nat} (h : k < v.size) (hv : v.size < 2 ^ 63) :
    v.getAt (k + 1).toInt64 = v[k] := by
  unfold Array.getAt
  rw [Nat.toInt_toInt64 (by omega)]
  simp [Array.getD, h]

theorem Array.setAt_toInt64 {α : Type} (v : Array α) {k : Nat} (x : α) (h : k < 2 ^ 63 - 1) :
    v.setAt (k + 1).toInt64 x = v.setIfInBounds k x := by
  unfold Array.setAt
  rw [Nat.toInt_toInt64 (by omega)]; simp

@[simp] theorem Array.size_setAt {α : Type} (v : Array α) (i : Int64) (x : α) : (v.setAt i x).size = v.size := by simp [Array.setAt]

/-- A position that Julia accepts, as the position of an element in Lean. -/
theorem Array.exists_position {α : Type} {v : Array α} {i : Int64} (hv : v.size < 2 ^ 63) (h : 1 ≤ i ∧ i ≤ v.size.toInt64) :
    ∃ k, k < v.size ∧ i = (k + 1).toInt64 := by
  obtain ⟨h1, h2⟩ := h
  rw [Int64.le_iff_toInt_le] at h1 h2
  rw [Nat.toInt_toInt64 hv] at h2
  have : (1 : Int64).toInt = 1 := rfl
  refine ⟨i.toInt.toNat - 1, by omega, ?_⟩
  rw [← Int64.toInt_inj, Nat.toInt_toInt64 (by omega)]; omega

/-- The conditions on `length(v)` at the start of imported loops, as conditions on `v.size`. -/
theorem Array.size_conditions {α : Type} (v : Array α) (h : v.size < 2 ^ 63) :
    (v.size.toInt64 = 0 ↔ v.size = 0) ∧ (1 < v.size.toInt64.toUInt64 ↔ 1 < v.size) ∧ (1 ≤ v.size.toInt64 ↔ 1 ≤ v.size) ∧ (v.size.toInt64 < 1 ↔ v.size = 0) ∧
      (2 ≤ v.size.toInt64 ↔ 2 ≤ v.size) ∧ (1 = v.size.toInt64 ↔ v.size = 1) ∧ (2 = v.size.toInt64 ↔ v.size = 2) := by
  refine ⟨Nat.toInt64_inj (b := 0) h (by decide), Nat.one_lt_toUInt64 h, Nat.toInt64_le (a := 1) (by decide) h, ?_, Nat.toInt64_le (a := 2) (by decide) h, ?_, ?_⟩
  · exact (Nat.toInt64_lt (b := 1) h (by decide)).trans (by omega)
  · exact (Nat.toInt64_inj (a := 1) (by decide) h).trans eq_comm
  · exact (Nat.toInt64_inj (a := 2) (by decide) h).trans eq_comm

/-- What `v[i] = x` stores. -/
theorem Array.getAt_setAt {α : Type} [Inhabited α] {v : Array α} {i : Int64} {x : α} (hv : v.size < 2 ^ 63) (h : 1 ≤ i ∧ i ≤ v.size.toInt64) :
    (v.setAt i x).getAt i = x := by
  obtain ⟨k, hk, rfl⟩ := Array.exists_position hv h
  rw [Array.getAt_toInt64 _ (by simpa using hk) (by simpa using hv)]
  simp only [Array.setAt_toInt64 v x (k := k) (by omega)]; simp

/-! ## Loops -/

/-- What the loop of a comprehension `[f(x) for x in v]` makes. `pass` is `fun _ _ => rfl`, with the `f` of the loop. -/
theorem comprehension_eq {α β : Type} [Inhabited α] {v : Array α} (f : α → β) {step : Array β × Int64 → Array β × Int64 ⊕ Array β}
    (small : v.size < 2 ^ 63 - 1) (pass : ∀ ys i, step (ys, i) = if i ≤ v.size.toInt64 then .inl (ys.push (f (v.getAt i)), i + 1) else .inr ys) :
    (if v.size.toInt64 = 0 then some #[] else
      if 1 < v.size.toInt64.toUInt64 then whileLoop step ((#[].push (f (v.getAt 1))).push (f (v.getAt 2)), 3)
      else some (#[].push (f (v.getAt 1)))) = some (v.map f) := by
  have h : v.size < 2 ^ 63 := by omega
  obtain ⟨h0, h1, -⟩ := v.size_conditions h
  have next (k : Nat) (hk : k < v.size) : ((v.extract 0 k).map f).push (f (v.getAt (k + 1).toInt64)) = (v.extract 0 (k + 1)).map f := by
    rw [v.getAt_toInt64 hk h, ← Array.map_push]; congr 1; simp
  have empty : (#[] : Array β) = (v.extract 0 0).map f := by simp
  simp only [h0, h1]
  split
  · rename_i e; simp [Array.eq_empty_of_size_eq_zero e]
  split
  · refine whileLoop_through (fun k => ((v.extract 0 (k + 2)).map f, (k + 3).toInt64)) (v.size - 2) ?_ ?_ ?_
    · have one := next 0 (by omega)
      have two := next 1 (by omega)
      rw [← empty] at one; rw [← one] at two
      exact congrArg (·, 3) two
    · intro k hk
      rw [pass, ite_eq_left ((Nat.toInt64_le (by omega) h).mpr (by omega)), next (k + 2) (by omega), Nat.toInt64_add_one]
    · rw [pass, ite_eq_right (Nat.not_toInt64_le (a := v.size - 2 + 3) (by omega) h (by omega)), Array.extract_eq_self_of_le (by omega)]
  · rw [empty]; refine congrArg some ((next 0 (by omega)).trans ?_)
    rw [Array.extract_eq_self_of_le (by omega)]
