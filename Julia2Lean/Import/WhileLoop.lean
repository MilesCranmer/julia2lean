/-!
# Loops in imported functions

`whileLoop step x` is a Julia loop written as a function. `none` means the loop runs
forever.
-/

/-- Repeat `step` until it gives a result (`.inr`). `none` means the loop runs forever. -/
def whileLoop {X R : Type} (step : X → X ⊕ R) (x : X) : Option R :=
  match step x with
  | .inl x' => whileLoop step x'
  | .inr r => some r
partial_fixpoint

/-- `whileLoop` for a step that may itself run forever, because it contains a loop. -/
def whileLoop? {X R : Type} (step : X → Option (X ⊕ R)) (x : X) : Option R :=
  match step x with
  | none => none
  | some (.inl x') => whileLoop? step x'
  | some (.inr r) => some r
partial_fixpoint

/-- `whileLoop` with at most `n` passes; `none` when they are not enough. -/
def whileLoopUpTo {X R : Type} (step : X → X ⊕ R) : Nat → X → Option R
  | 0, _ => none
  | n+1, x => match step x with
    | .inl x' => whileLoopUpTo step n x'
    | .inr r => some r

/-- `whileLoop?` with at most `n` passes; `none` when they are not enough. -/
def whileLoop?UpTo {X R : Type} (step : X → Option (X ⊕ R)) : Nat → X → Option R
  | 0, _ => none
  | n+1, x => match step x with
    | none => none
    | some (.inl x') => whileLoop?UpTo step n x'
    | some (.inr r) => some r

/-- To compute a loop's result: run it for `n` passes. -/
theorem whileLoop_eq {X R : Type} {step : X → X ⊕ R} {x : X} {r : R} (n : Nat)
    (h : whileLoopUpTo step n x = some r) : whileLoop step x = some r := by
  induction n generalizing x with
  | zero => cases h
  | succ n ih =>
    rw [whileLoop]
    simp only [whileLoopUpTo] at h
    split at h
    · exact ih h
    · exact h

/-- To prove that a loop ends with a result satisfying `post`: an invariant that each pass
keeps, and a natural number that each pass makes smaller. -/
theorem whileLoop_total {X R : Type} (step : X → X ⊕ R) (inv : X → Prop) (size : X → Nat) (post : R → Prop)
    (h : ∀ x, inv x → match step x with
      | .inl x' => inv x' ∧ size x' < size x
      | .inr r => post r) (x : X) (hx : inv x) : ∃ r, whileLoop step x = some r ∧ post r := by
  induction hn : size x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    have := h x hx
    rw [whileLoop]
    split <;> rename_i he <;> rw [he] at this
    · exact ih _ (hn ▸ this.2) _ this.1 rfl
    · exact ⟨_, rfl, this⟩

/-- To prove that a loop ends with a result satisfying `post`, for a loop that counts: `inv k x` says what holds for the
variables `x` after `k` passes, and there are at most `n`. -/
theorem whileLoop_passes {X R : Type} {step : X → X ⊕ R} (inv : Nat → X → Prop) (post : R → Prop) (n : Nat)
    (pass : ∀ k x y, inv k x → step x = .inl y → k < n ∧ inv (k + 1) y)
    (last : ∀ k x r, inv k x → step x = .inr r → post r) {x : X} (k : Nat) (start : inv k x) :
    ∃ r, whileLoop step x = some r ∧ post r := by
  induction hm : n - k using Nat.strongRecOn generalizing k x with
  | _ m ih =>
    rw [whileLoop]
    split <;> rename_i he
    · obtain ⟨hk, hy⟩ := pass k x _ start he
      exact ih _ (by omega) (k + 1) hy rfl
    · exact ⟨_, rfl, last k x _ start he⟩

/-- The result of a loop whose variables are known after each pass: `state k` after `k` passes, of `n`. -/
theorem whileLoop_through {X R : Type} {step : X → X ⊕ R} (state : Nat → X) (n : Nat) {x : X} {r : R}
    (start : x = state 0) (pass : ∀ k, k < n → step (state k) = .inl (state (k + 1))) (last : step (state n) = .inr r) :
    whileLoop step x = some r := by
  have : ∀ m k, k + m = n → whileLoop step (state k) = some r := by
    intro m
    induction m with
    | zero => intro k h; obtain rfl : k = n := by omega
              rw [whileLoop, last]
    | succ m ih => intro k h; rw [whileLoop, pass k (by omega)]; exact ih (k + 1) (by omega)
  exact start ▸ this n 0 (by omega)

/-- To prove that a loop runs forever: an invariant under which no pass ends it. -/
theorem whileLoop_forever {X R : Type} (step : X → X ⊕ R) (inv : X → Prop)
    (h : ∀ x, inv x → ∃ x', step x = .inl x' ∧ inv x') (x : X) (hx : inv x) : whileLoop step x = none := by
  have : ∀ x r, whileLoop step x = some r → ¬inv x := by
    apply whileLoop.partial_correctness
    intro rec ih x r hr hx
    obtain ⟨x', hs, hx'⟩ := h x hx
    rw [hs] at hr
    exact ih x' r hr hx'
  cases hw : whileLoop step x with
  | none => rfl
  | some r => exact absurd hx (this x r hw)
