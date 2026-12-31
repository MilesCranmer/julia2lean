import Julia2Lean.Import.WhileLoop

/-!
# Recursion in imported functions

`recursion body` is a recursive Julia method written as a function: `body f` is what the method
does if `f` is what its calls of itself do. `none` means that the call never ends.
-/

open Lean.Order

namespace J2L.Import

/-! For options, `a ⊑ b` says that `b` is `a` if `a` has a value. -/

theorem flat_some {R : Type} {a b : Option R} (h : a ⊑ b) {r : R} (ha : a = some r) : b = some r := by
  cases h with
  | bot => cases ha
  | refl => exact ha

theorem flat_le {R : Type} {a b : Option R} (h : ∀ r, a = some r → b = some r) : a ⊑ b := by
  cases a with
  | none => exact FlatOrder.rel.bot
  | some r => rw [h r rfl]; exact FlatOrder.rel.refl

end J2L.Import

open J2L.Import (flat_some flat_le)

/-- The function `f` with `f x = body f x`. `f x = none` means that the calls go on forever.
`mono` says that `body` only uses `f` by calling it. -/
def recursion {X R : Type} (body : (X → Option R) → X → Option R) (mono : monotone body) (x : X) : Option R :=
  body (recursion body mono) x
partial_fixpoint monotonicity by exact mono

theorem recursion_unfold {X R : Type} (body : (X → Option R) → X → Option R) (mono : monotone body) (x : X) :
    recursion body mono x = body (recursion body mono) x := by rw [recursion]

/-- `recursion` with at most `n` calls inside each other; `none` when they are not enough. -/
def recursionUpTo {X R : Type} (body : (X → Option R) → X → Option R) : Nat → X → Option R
  | 0, _ => none
  | n+1, x => body (recursionUpTo body n) x

/-- To compute the result of a call: allow `n` calls inside each other. -/
theorem recursion_eq {X R : Type} {body : (X → Option R) → X → Option R} {mono : monotone body} {x : X} {r : R} (n : Nat)
    (h : recursionUpTo body n x = some r) : recursion body mono x = some r := by
  induction n generalizing x r with
  | zero => cases h
  | succ n ih =>
    rw [recursion_unfold]
    exact flat_some (mono _ _ (fun y => flat_le fun r hr => ih hr) x) h

/-- To prove that a recursive function `f` returns a result satisfying `post`: a condition on the arguments, and
a natural number that every call inside makes smaller. Start with `rw [f.eq]` in the proof of `h`. -/
theorem recursion_total {X R : Type} (f : X → Option R) (inv : X → Prop) (size : X → Nat) (post : X → R → Prop)
    (h : ∀ x, inv x → (∀ y, inv y → size y < size x → ∃ r, f y = some r ∧ post y r) → ∃ r, f x = some r ∧ post x r)
    (x : X) (hx : inv x) : ∃ r, f x = some r ∧ post x r := by
  induction hn : size x using Nat.strongRecOn generalizing x with
  | _ n ih => exact h x hx fun y hy hlt => ih _ (hn ▸ hlt) y hy rfl

/-- To prove that calls go on forever: a condition on the arguments under which every call makes another one that
satisfies it, and waits for its result. -/
theorem recursion_forever {X R : Type} (body : (X → Option R) → X → Option R) (mono : monotone body) (inv : X → Prop)
    (h : ∀ f x, inv x → (∀ y, inv y → f y = none) → body f x = none) (x : X) (hx : inv x) : recursion body mono x = none := by
  have : ∀ x r, recursion body mono x = some r → ¬inv x := by
    apply recursion.partial_correctness
    intro f ih x r hr hx
    rw [h f x hx fun y hy => by cases hf : f y with
      | none => rfl
      | some r => exact absurd hy (ih y r hf)] at hr
    cases hr
  cases hw : recursion body mono x with
  | none => rfl
  | some r => exact absurd hx (this x r hw)

/-- Go on after a call: with `ok` if it returned, and with `error` if it threw. -/
def callCases {ε α β : Type} (ok : α → β) (error : ε → β) : Except ε α → β
  | .ok v => ok v
  | .error e => error e

namespace J2L.Import

/-- Two recursive functions correspond if their bodies do, for all functions that correspond. `rel` must hold for
two calls that both never end. -/
theorem recursion_related {X Y A B : Type} (body : (X → Option A) → X → Option A) (mono : monotone body)
    (body' : (Y → Option B) → Y → Option B) (mono' : monotone body') (π : X → Y) (rel : Option A → Option B → Prop)
    (never : rel none none) (some_none : ∀ a, ¬rel (some a) none) (none_some : ∀ b, ¬rel none (some b))
    (h : ∀ f f', (∀ x, rel (f x) (f' (π x))) → ∀ x, rel (body f x) (body' f' (π x))) (x : X) :
    rel (recursion body mono x) (recursion body' mono' (π x)) := by
  let both (p : (X → Option A) ×' (Y → Option B)) : (X → Option A) ×' (Y → Option B) := ⟨body p.1, body' p.2⟩
  have hboth : monotone both := fun p q hpq => ⟨mono _ _ hpq.1, mono' _ _ hpq.2⟩
  let P := fix both hboth
  have hP : P = both P := fix_eq hboth
  have related : ∀ x, rel (P.1 x) (P.2 (π x)) := by
    apply fix_induct (motive := fun p => ∀ x, rel (p.1 x) (p.2 (π x))) hboth
    · intro c hc all x
      by_cases some_ : ∃ p, c p ∧ p.1 x ≠ none
      · obtain ⟨p, hp, hne⟩ := some_
        have le : p ⊑ CCPO.csup hc := le_csup hc hp
        have hr := all p hp x
        cases ha : p.1 x with
        | none => exact absurd ha hne
        | some a =>
          cases hb : p.2 (π x) with
          | none => rw [ha, hb] at hr; exact absurd hr (some_none a)
          | some b =>
            have h₁ := flat_some (le.1 x) ha
            have h₂ := flat_some (le.2 (π x)) hb
            rw [ha, hb] at hr
            rw [h₁, h₂]; exact hr
      · have none₁ : ∀ p, c p → p.1 x = none := fun p hp => Classical.byContradiction fun hne => some_ ⟨p, hp, hne⟩
        have none₂ : ∀ p, c p → p.2 (π x) = none := fun p hp => by
          have hr := all p hp x
          rw [none₁ p hp] at hr
          cases hb : p.2 (π x) with
          | none => rfl
          | some b => rw [hb] at hr; exact absurd hr (none_some b)
        let s := CCPO.csup hc
        let bound : (X → Option A) ×' (Y → Option B) :=
          ⟨fun z => open Classical in if z = x then none else s.1 z, fun z => open Classical in if z = π x then none else s.2 z⟩
        have le : s ⊑ bound := by
          apply csup_le hc
          intro p hp
          have le : p ⊑ s := le_csup hc hp
          constructor
          · intro z; dsimp only [bound]; split
            · rename_i e; rw [e, none₁ p hp]; exact FlatOrder.rel.bot
            · exact le.1 z
          · intro z; dsimp only [bound]; split
            · rename_i e; rw [e, none₂ p hp]; exact FlatOrder.rel.bot
            · exact le.2 z
        have h₁ : s.1 x = none := by
          have : s.1 x ⊑ bound.1 x := le.1 x
          rw [show bound.1 x = none from ite_eq_left rfl] at this
          cases hs : s.1 x with
          | none => rfl
          | some a => have := flat_some this hs; cases this
        have h₂ : s.2 (π x) = none := by
          have : s.2 (π x) ⊑ bound.2 (π x) := le.2 (π x)
          rw [show bound.2 (π x) = none from ite_eq_left rfl] at this
          cases hs : s.2 (π x) with
          | none => rfl
          | some a => have := flat_some this hs; cases this
        show rel (s.1 x) (s.2 (π x))
        rw [h₁, h₂]; exact never
    · exact fun p ih x => h p.1 p.2 ih x
  have first : ∀ x, recursion body mono x = P.1 x := by
    have le : ∀ x r, recursion body mono x = some r → P.1 x = some r := by
      apply recursion.partial_correctness
      intro f ih x r hr
      rw [hP]
      exact flat_some (mono _ _ (fun y => flat_le fun r hr => ih y r hr) x) hr
    have ge : P.1 ⊑ recursion body mono := by
      apply fix_induct (motive := fun p => p.1 ⊑ recursion body mono) hboth
      · exact fun c hc all x => by
          have : CCPO.csup hc ⊑ (⟨recursion body mono, (CCPO.csup hc).2⟩ : (X → Option A) ×' (Y → Option B)) :=
            csup_le hc fun p hp => ⟨all p hp, (le_csup hc hp).2⟩
          exact this.1 x
      · intro p ih x
        rw [recursion_unfold]
        exact mono _ _ ih x
    intro x
    cases hr : recursion body mono x with
    | some r => exact (le x r hr).symm
    | none =>
      cases hp : P.1 x with
      | none => rfl
      | some r => rw [flat_some (ge x) hp] at hr; cases hr
  have second : ∀ y, recursion body' mono' y = P.2 y := by
    have le : ∀ x r, recursion body' mono' x = some r → P.2 x = some r := by
      apply recursion.partial_correctness
      intro f ih x r hr
      rw [hP]
      exact flat_some (mono' _ _ (fun y => flat_le fun r hr => ih y r hr) x) hr
    have ge : P.2 ⊑ recursion body' mono' := by
      apply fix_induct (motive := fun p => p.2 ⊑ recursion body' mono') hboth
      · exact fun c hc all x => by
          have : CCPO.csup hc ⊑ (⟨(CCPO.csup hc).1, recursion body' mono'⟩ : (X → Option A) ×' (Y → Option B)) :=
            csup_le hc fun p hp => ⟨(le_csup hc hp).1, all p hp⟩
          exact this.2 x
      · intro p ih x
        rw [recursion_unfold]
        exact mono' _ _ ih x
    intro x
    cases hr : recursion body' mono' x with
    | some r => exact (le x r hr).symm
    | none =>
      cases hp : P.2 x with
      | none => rfl
      | some r => rw [flat_some (ge x) hp] at hr; cases hr
  rw [first, second]
  exact related x

/-! ## Which bodies only use the function by calling it -/

section
variable {γ : Type} [PartialOrder γ]

/-- `monotone (recursion body)` in a function that `body` calls. -/
@[partial_fixpoint_monotone] theorem monotone_recursion {X R : Type} (body : γ → (X → Option R) → X → Option R)
    (mono : ∀ c, monotone (body c)) (h : ∀ f x, monotone fun c => body c f x) (x : X) :
    monotone fun c => recursion (body c) (mono c) x := by
  intro c d hcd
  have : ∀ x r, recursion (body c) (mono c) x = some r → recursion (body d) (mono d) x = some r := by
    apply recursion.partial_correctness
    intro f ih x r hr
    rw [recursion_unfold]
    exact flat_some (mono d _ _ (fun y => flat_le fun r hr => ih y r hr) x) (flat_some (h f x c d hcd) hr)
  exact flat_le (this x)

@[partial_fixpoint_monotone] theorem monotone_whileLoop? {X R : Type} (step : γ → X → Option (X ⊕ R))
    (h : ∀ x, monotone fun c => step c x) (x : X) : monotone fun c => whileLoop? (step c) x := by
  intro c d hcd
  have : ∀ x r, whileLoop? (step c) x = some r → whileLoop? (step d) x = some r := by
    apply whileLoop?.partial_correctness
    intro f ih x r hr
    rw [whileLoop?]
    cases hs : step c x with
    | none => rw [hs] at hr; cases hr
    | some s =>
      rw [show step d x = some s from flat_some (h x c d hcd) hs]
      rw [hs] at hr
      cases s with
      | inl x' => exact ih x' r hr
      | inr r' => exact hr
  exact flat_le (this x)

@[partial_fixpoint_monotone] theorem monotone_callCases {ε α β : Type} [PartialOrder β] (ok : γ → α → β) (error : γ → ε → β)
    (z : Except ε α) (h : ∀ v, monotone fun c => ok c v) (h' : ∀ e, monotone fun c => error c e) :
    monotone fun c => callCases (ok c) (error c) z := by
  cases z with
  | ok v => exact h v
  | error e => exact h' e

end

end J2L.Import
