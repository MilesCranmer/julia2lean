import Functions
import Spec

/-! # Laws about a linked list, a search tree and expressions -/

private theorem add_small {a b : Int64} {m n : Nat} (ha : a.toInt = m) (hb : b.toInt = n)
    (h : m + n < 2 ^ 63) : (a + b).toInt = (m + n : Nat) := by
  rw [Int64.toInt_add, ha, hb, Int.bmod_def]; omega

/-! ## Lists -/

theorem len_eq (l : LinkedList) (h : l.toList.length < 2 ^ 63) : (len l).toInt = l.toList.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [LinkedList.toList, List.length_cons] at h ⊢
    rw [len.eq, Nat.add_comm]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) (by omega)

theorem total_eq (l : LinkedList) : total l = l.toList.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total.eq, LinkedList.toList, List.sum_cons, ← ih]

theorem has_iff (l : LinkedList) (x : Int64) : has l x = true ↔ x ∈ l.toList := by
  induction l with
  | nil => simp [has.eq, LinkedList.toList]
  | cons y l ih =>
    rw [has.eq, LinkedList.toList, List.mem_cons, ← ih]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]

/-! ## Search trees -/

theorem entries_eq (t : BST) (h : t.toList.length < 2 ^ 63) : (entries t).toInt = t.toList.length := by
  induction t with
  | empty => rfl
  | node k l r ihl ihr =>
    simp only [BST.toList, List.length_append, List.length_cons] at h ⊢
    have := add_small (add_small (a := 1) (m := 1) rfl (ihl (by omega)) (by omega)) (ihr (by omega)) (by omega)
    show (1 + entries l + entries r).toInt = _
    rw [this]
    omega

theorem lookup_sound (t : BST) (k : Int64) : lookup t k = true → k ∈ t.toList := by
  induction t with
  | empty => intro h; cases h
  | node x l r ihl ihr =>
    rw [lookup.eq, BST.toList]
    simp only [List.mem_append, List.mem_cons]
    grind

theorem lookup_complete (t : BST) (k : Int64) : t.Ordered → k ∈ t.toList → lookup t k = true := by
  induction t with
  | empty => intro _ h; cases h
  | node x l r ihl ihr =>
    rw [lookup.eq, BST.toList]
    simp only [BST.Ordered, List.mem_append, List.mem_cons]
    rintro ⟨hl, hr, ol, or⟩ h
    rcases h with h | h | h
    · have := hl k h
      have : ¬k = x := fun e => Int64.lt_irrefl (e ▸ this)
      simp_all
    · simp [h]
    · have := hr k h
      have : ¬k = x := fun e => Int64.lt_irrefl (e ▸ this)
      have : ¬k < x := Int64.not_lt.mpr (Int64.le_of_lt ‹x < k›)
      simp_all

theorem lookup_needs_order : ¬∀ (t : BST) (k : Int64), t.mem k = true → lookup t k = true := by refute

/-! ## Expressions -/

theorem mul_comm_value (a b : Ex) (x : Int64) : value (.mul a b) x = value (.mul b a) x := by
  rw [value.eq, value.eq]
  exact Int64.mul_comm _ _

theorem add_is_not_mul : ¬∀ (a b : Ex) (x : Int64), value (.add a b) x = value (.mul a b) x := by refute

/-! ## A method for one kind of expression

`Add` and `Mul` have no view. Their Lean types are structures, and their fields have the view `Ex`. -/

theorem evaluate_part (e : Ex) (x : Int64) : evaluate.Add_Int64.evaluate e x = value e x := by
  induction e with
  | num | var => rfl
  | add a b iha ihb => rw [evaluate.Add_Int64.evaluate.eq, value.eq]; simp only [iha, ihb]
  | mul a b iha ihb => rw [evaluate.Add_Int64.evaluate.eq, value.eq]; simp only [iha, ihb]

theorem evaluate_add (a b : Ex) (x : Int64) : evaluate.Add_Int64 { l := a, r := b } x = value (.add a b) x := by
  rw [evaluate.Add_Int64.eq, value.eq, evaluate_part, evaluate_part]
