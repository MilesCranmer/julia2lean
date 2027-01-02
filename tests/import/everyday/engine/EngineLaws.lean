import Engine

/-! Laws about imported methods that call themselves or read short arrays. -/

/-! ## Factorial -/

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n + 1) * factorial n

theorem factorial_le {m n : Nat} (h : m ≤ n) : factorial m ≤ factorial n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem toInt_sub_of_le {n k : Int64} (hk : 0 ≤ k.toInt) (h : k.toInt ≤ n.toInt) : (n - k).toInt = n.toInt - k.toInt := by
  have := n.toInt_lt
  rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega

theorem fact_correct : ∀ n : Int64, 0 ≤ n → n ≤ 20 → ∃ r, fact n = some r ∧ r.toInt = factorial n.toInt.toNat := by
  intro n h₀ h₁
  apply recursion_total fact (fun n => 0 ≤ n ∧ n ≤ 20) (fun n => n.toInt.toNat) (fun n r => r.toInt = factorial n.toInt.toNat) _ n ⟨h₀, h₁⟩
  intro n ⟨h₀, h₁⟩ call
  have one : (1 : Int64).toInt = 1 := rfl
  have twenty : (20 : Int64).toInt = 20 := rfl
  rw [Int64.le_iff_toInt_le] at h₀ h₁
  have zero : (0 : Int64).toInt = 0 := rfl
  rw [fact.eq]
  split
  · rename_i h
    rw [Int64.le_iff_toInt_le] at h
    have : n.toInt.toNat = 0 ∨ n.toInt.toNat = 1 := by omega
    exact ⟨1, rfl, by rcases this with h | h <;> rw [h] <;> rfl⟩
  · rename_i h
    rw [Int64.le_iff_toInt_le] at h
    have less := toInt_sub_of_le (n := n) (k := 1) (by decide) (by omega)
    rw [one] at less
    obtain ⟨r, hr, post⟩ := call (n - 1) (by constructor <;> rw [Int64.le_iff_toInt_le] <;> omega) (by omega)
    refine ⟨n * r, by rw [hr]; rfl, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, n.toInt.toNat = k + 1 := ⟨n.toInt.toNat - 1, by omega⟩
    rw [show (n - 1).toInt.toNat = k by omega] at post
    have small : factorial (k + 1) ≤ factorial 20 := factorial_le (by omega)
    have limit : factorial 20 = 2432902008176640000 := by decide
    have product : n.toInt * r.toInt = (factorial (k + 1) : Nat) := by
      rw [post, factorial, Int.natCast_mul, show ((k + 1 : Nat) : Int) = n.toInt by omega]
    rw [hk, Int64.toInt_mul, product, Int.bmod_eq_of_le] <;> omega

/-! ## Fibonacci -/

/-- The value and the next one. -/
def fibonacci : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => ((fibonacci n).2, (fibonacci n).1 + (fibonacci n).2)

theorem fibonacci_grows (n : Nat) : (fibonacci n).1 ≤ (fibonacci n).2 := by
  induction n with
  | zero => decide
  | succ n _ => exact Nat.le_add_left _ _

theorem fibonacci_le {m n : Nat} (h : m ≤ n) : (fibonacci m).1 ≤ (fibonacci n).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fibonacci_grows _)

theorem fib_correct : ∀ n : Int64, 0 ≤ n → n ≤ 92 → ∃ r, fib n = some r ∧ r.toInt = (fibonacci n.toInt.toNat).1 := by
  intro n h₀ h₁
  apply recursion_total fib (fun n => 0 ≤ n ∧ n ≤ 92) (fun n => n.toInt.toNat) (fun n r => r.toInt = (fibonacci n.toInt.toNat).1) _ n ⟨h₀, h₁⟩
  intro n ⟨h₀, h₁⟩ call
  have one : (1 : Int64).toInt = 1 := rfl
  have two : (2 : Int64).toInt = 2 := rfl
  have ninetyTwo : (92 : Int64).toInt = 92 := rfl
  rw [Int64.le_iff_toInt_le] at h₀ h₁
  have zero : (0 : Int64).toInt = 0 := rfl
  rw [fib.eq]
  split
  · rename_i h
    rw [Int64.lt_iff_toInt_lt] at h
    refine ⟨n, rfl, ?_⟩
    have : n.toInt.toNat = 0 ∨ n.toInt.toNat = 1 := by omega
    rcases this with h | h <;> rw [h] <;> simp [fibonacci] <;> omega
  · rename_i h
    rw [Int64.lt_iff_toInt_lt] at h
    have less₁ := toInt_sub_of_le (n := n) (k := 1) (by decide) (by omega)
    have less₂ := toInt_sub_of_le (n := n) (k := 2) (by decide) (by omega)
    rw [one] at less₁
    rw [two] at less₂
    obtain ⟨a, ha, posta⟩ := call (n - 1) (by constructor <;> rw [Int64.le_iff_toInt_le] <;> omega) (by omega)
    obtain ⟨b, hb, postb⟩ := call (n - 2) (by constructor <;> rw [Int64.le_iff_toInt_le] <;> omega) (by omega)
    refine ⟨a + b, by rw [ha, hb]; rfl, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, n.toInt.toNat = k + 2 := ⟨n.toInt.toNat - 2, by omega⟩
    rw [show (n - 1).toInt.toNat = k + 1 by omega] at posta
    rw [show (n - 2).toInt.toNat = k by omega] at postb
    have sum : (fibonacci (k + 2)).1 = (fibonacci (k + 1)).1 + (fibonacci k).1 := by simp only [fibonacci]; omega
    have small : (fibonacci (k + 2)).1 ≤ (fibonacci 92).1 := fibonacci_le (by omega)
    have limit : (fibonacci 92).1 = 7540113804746346429 := by decide +kernel
    rw [hk, Int64.toInt_add, Int.bmod_eq_of_le] <;> omega

/-! ## Calls that never end, exceptions and values -/

theorem waits_forever (n : Int64) (h : ¬0 < n) : waits n = none := by
  apply recursion_forever _ waits.mono (fun n => ¬0 < n) _ n h
  intro f x hx next
  simp only [hx, ite_false]
  exact next x hx

example (n : Int64) (h : n < 0) : strict n = some (.error .DomainError) := by rw [strict.eq, ite_eq_left h]; rfl
example : fact 5 = some 120 := recursion_eq 5 rfl
example : fib 10 = some 55 := recursion_eq 10 rfl
example : power 3 4 = some 81 := recursion_eq 5 rfl
example : grows 3 = some 9 := recursion_eq 4 rfl

/-! ## Short arrays -/

theorem pick_values (i r : Int64) (h : pick i = .ok r) : r = 10 ∨ r = 20 ∨ r = 30 := by
  unfold pick at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h

example (x : Int64) : greeting x = x + 5 := rfl
theorem among_iff (x : Int64) : among x = some true ↔ x = 1 ∨ x = 2 ∨ x = 3 := by unfold among; grind

example : median 1 3 2 = 2 := by decide
example (a b c : Int64) : median a b c = a ∨ median a b c = b ∨ median a b c = c := by
  unfold median; grind
example (a : Int64) : appended a = a + 3 := rfl
example (a b : Int64) : running a b = a + b + 1 := rfl
example : lookup 1 = 10 ∧ lookup 2 = 20 ∧ lookup 7 = 0 := by decide
