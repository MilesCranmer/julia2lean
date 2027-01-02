import Julia2Lean.Import.Recursion

/-!
# Simplifying loops and recursion under an invariant

It suffices to preserve each terminating computation in both directions. This also
proves equality when neither computation returns.
-/

namespace J2L.Import.Safe

open Lean.Order

variable {X R : Type}

def Keeps (inv : X → Prop) : X ⊕ R → Prop
  | .inl y => inv y
  | .inr _ => True

def Keeps? (inv : X → Prop) : Option (X ⊕ R) → Prop
  | some (.inl y) => inv y
  | _ => True

/-- An inner loop can continue its enclosing loop with a new state. -/
def Returns (inv : X → Prop) (post : R → Prop) : X ⊕ R → Prop
  | .inl y => inv y
  | .inr r => post r

private theorem loopReturns (s : X → X ⊕ R) (inv : X → Prop) (post : R → Prop)
    (keep : ∀ x, inv x → Returns inv post (s x)) (x : X) (start : inv x)
    (r : R) (hr : whileLoop s x = some r) : post r := by
  have h : ∀ x r, whileLoop s x = some r → inv x → post r := by
    apply whileLoop.partial_correctness
    intro f ih y r eq hy
    have step := keep y hy
    cases hs : s y with
    | inl y' =>
      rw [hs] at step eq
      exact ih _ _ eq step
    | inr z =>
      rw [hs] at step eq
      cases eq
      exact step
  exact h x r hr start

/-- `Returns` for a step that contains a loop. -/
def Returns? (inv : X → Prop) (post : R → Prop) : Option (X ⊕ R) → Prop
  | some (.inl y) => inv y
  | some (.inr r) => post r
  | none => True

private theorem loopReturns? (s : X → Option (X ⊕ R)) (inv : X → Prop) (post : R → Prop)
    (keep : ∀ x, inv x → Returns? inv post (s x)) (x : X) (start : inv x)
    (r : R) (hr : whileLoop? s x = some r) : post r := by
  have h : ∀ x r, whileLoop? s x = some r → inv x → post r := by
    apply whileLoop?.partial_correctness
    intro f ih y r eq hy
    have step := keep y hy
    cases hs : s y with
    | none => rw [hs] at eq; cases eq
    | some next =>
      rw [hs] at step eq
      cases next with
      | inl y' => exact ih _ _ eq step
      | inr z => cases eq; exact step
  exact h x r hr start

/-- What holds for the continuation of every result of an inner loop, and if there is none, holds after the loop. -/
theorem bindKeeps {A : Type} (s : X → X ⊕ R) (inv : X → Prop) (k : R → Option A) (P : Option A → Prop) (never : P none)
    (keep : ∀ x, inv x → Returns inv (fun r => P (k r)) (s x)) (x : X) (start : inv x) : P ((whileLoop s x).bind k) := by
  cases hx : whileLoop s x with
  | none => exact never
  | some r => exact loopReturns s inv _ keep x start r hx

/-- A loop that only counts up to `n` is over with the same result wherever it starts. -/
theorem countUp (n : Int64) (r : R) (x : Int64) (h : x ≤ n) :
    whileLoop (fun x => if x = n then .inr r else .inl (x + 1)) x = some r := by
  have all : ∀ (m : Nat) (x : Int64), n.toInt - x.toInt = m →
      whileLoop (fun x => if x = n then .inr r else .inl (x + 1)) x = some r := by
    intro m
    induction m with
    | zero =>
      intro x hm
      have : x = n := Int64.toInt_inj.mp (by omega)
      rw [whileLoop]; simp [this]
    | succ m ih =>
      intro x hm
      have ne : x ≠ n := by rintro rfl; omega
      have := n.toInt_lt; have := x.le_toInt
      rw [whileLoop]; simp only [ne, ite_false]
      apply ih
      rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le (by omega) (by omega)]
      omega
  have := Int64.le_iff_toInt_le.mp h
  exact all (n.toInt - x.toInt).toNat x (by omega)

/-- A step that always ends needs no `Option`. -/
theorem loopTotal (s : X → Option (X ⊕ R)) (t : X → X ⊕ R) (h : ∀ x, s x = some (t x)) (x : X) :
    whileLoop? s x = whileLoop t x := by
  apply Option.ext
  intro r
  constructor <;> intro hr
  · have : ∀ x r, whileLoop? s x = some r → whileLoop t x = some r := by
      apply whileLoop?.partial_correctness
      intro f ih x r hr
      rw [h] at hr
      rw [whileLoop]
      cases ht : t x <;> rw [ht] at hr
      · exact ih _ _ hr
      · exact hr
    exact this x r hr
  · have : ∀ x r, whileLoop t x = some r → whileLoop? s x = some r := by
      apply whileLoop.partial_correctness
      intro f ih x r hr
      rw [whileLoop?, h]
      cases ht : t x <;> rw [ht] at hr
      · exact ih _ _ hr
      · exact hr
    exact this x r hr

/-- An inner loop in tail position returns the next state or result of its enclosing loop. -/
theorem loopKeeps (s : X → X ⊕ R) (inv : X → Prop) (P : Option R → Prop) (never : P none)
    (keep : ∀ x, inv x → Returns inv (fun r => P (some r)) (s x)) (x : X) (start : inv x) : P (whileLoop s x) := by
  cases hx : whileLoop s x with
  | none => exact never
  | some r => exact loopReturns s inv _ keep x start r hx

theorem loopKeeps? (s : X → Option (X ⊕ R)) (inv : X → Prop) (P : Option R → Prop) (never : P none)
    (keep : ∀ x, inv x → Returns? inv (fun r => P (some r)) (s x)) (x : X) (start : inv x) : P (whileLoop? s x) := by
  cases hx : whileLoop? s x with
  | none => exact never
  | some r => exact loopReturns? s inv _ keep x start r hx

theorem bindEq {A : Type} (s : X → X ⊕ R) (inv : X → Prop) (k l : R → Option A)
    (keep : ∀ x, inv x → Returns inv (fun r => k r = l r) (s x))
    (x : X) (start : inv x) (m : Option R) (eq : whileLoop s x = m) :
    (whileLoop s x).bind k = m.bind l := by
  subst m
  exact Option.bind_congr (loopReturns s inv _ keep x start)

private theorem loopSome (s t : X → X ⊕ R) (inv : X → Prop) (eq : ∀ x, inv x → s x = t x)
    (keep : ∀ x, inv x → Keeps inv (s x)) :
    ∀ x r, whileLoop s x = some r → inv x → whileLoop t x = some r := by
  apply whileLoop.partial_correctness
  intro f ih x r hr hx
  have hk := keep x hx
  rw [whileLoop, ← eq x hx]
  cases hs : s x <;> rw [hs] at hr hk
  · exact ih _ r hr hk
  · exact hr

theorem loopEq (s t : X → X ⊕ R) (inv : X → Prop) (eq : ∀ x, inv x → s x = t x)
    (keep : ∀ x, inv x → Keeps inv (s x)) (x : X) (start : inv x) : whileLoop s x = whileLoop t x := by
  apply Option.ext
  intro r
  exact ⟨fun h => loopSome s t inv eq keep x r h start,
    fun h => loopSome t s inv (fun y hy => (eq y hy).symm) (fun y hy => eq y hy ▸ keep y hy) x r h start⟩

private theorem loopSome? (s t : X → Option (X ⊕ R)) (inv : X → Prop) (eq : ∀ x, inv x → s x = t x)
    (keep : ∀ x, inv x → Keeps? inv (s x)) :
    ∀ x r, whileLoop? s x = some r → inv x → whileLoop? t x = some r := by
  apply whileLoop?.partial_correctness
  intro f ih x r hr hx
  have hk := keep x hx
  rw [whileLoop?, ← eq x hx]
  cases hs : s x with
  | none => rw [hs] at hr; cases hr
  | some step =>
    rw [hs] at hr hk
    cases step with
    | inl y => exact ih y r hr hk
    | inr _ => exact hr

theorem loopEq? (s t : X → Option (X ⊕ R)) (inv : X → Prop) (eq : ∀ x, inv x → s x = t x)
    (keep : ∀ x, inv x → Keeps? inv (s x)) (x : X) (start : inv x) : whileLoop? s x = whileLoop? t x := by
  apply Option.ext
  intro r
  exact ⟨fun h => loopSome? s t inv eq keep x r h start,
    fun h => loopSome? t s inv (fun y hy => (eq y hy).symm) (fun y hy => eq y hy ▸ keep y hy) x r h start⟩

private theorem recSome (s t : (X → Option R) → X → Option R) (ms : monotone s) (mt : monotone t)
    (inv : X → Prop) (eq : ∀ f g : X → Option R, (∀ y, inv y → f y = g y) → ∀ x, inv x → s f x = t g x) :
    ∀ x r, recursion s ms x = some r → inv x → recursion t mt x = some r := by
  classical
  apply recursion.partial_correctness
  intro f ih x r hr hx
  -- Outside the invariant the induction hypothesis says nothing about f.
  let g := fun y => if inv y then f y else none
  have le : g ⊑ recursion t mt := by
    intro y
    dsimp only [g]
    split
    · rename_i hy; exact flat_le fun r h => ih y r h hy
    · exact FlatOrder.rel.bot
  have he := eq f g (fun y hy => (ite_eq_left hy).symm) x hx
  rw [recursion_unfold]
  exact flat_some (mt _ _ le x) (he.symm.trans hr)

theorem recEq (s t : (X → Option R) → X → Option R) (ms : monotone s) (mt : monotone t)
    (inv : X → Prop) (eq : ∀ f g : X → Option R, (∀ y, inv y → f y = g y) → ∀ x, inv x → s f x = t g x)
    (x : X) (start : inv x) : recursion s ms x = recursion t mt x := by
  apply Option.ext
  intro r
  refine ⟨fun h => recSome s t ms mt inv eq x r h start, fun h => recSome t s mt ms inv ?_ x r h start⟩
  exact fun f g ih y hy => (eq g f (fun z hz => (ih z hz).symm) y hy).symm

end J2L.Import.Safe
