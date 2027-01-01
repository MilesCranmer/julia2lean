import Functions

/-! # Laws about a list, a search tree and expressions whose Lean types come from the Julia types -/

abbrev List? := «Union{Nothing, ListNode}»
abbrev Tree? := «Union{Nothing, Tree}»

private theorem add_small {a b : Int64} {m n : Nat} (ha : a.toInt = m) (hb : b.toInt = n)
    (h : m + n < 2 ^ 63) : (a + b).toInt = (m + n : Nat) := by
  rw [Int64.toInt_add, ha, hb, Int.bmod_def]; omega

/-! ## Lists -/

namespace «Union{Nothing, ListNode}»

def toList : List? → List Int64
  | .nothing => []
  | .ListNode value next => value :: next.toList

end «Union{Nothing, ListNode}»

theorem len_eq (l : List?) (h : l.toList.length < 2 ^ 63) : (len l).toInt = l.toList.length := by
  induction l with
  | nothing => rfl
  | ListNode value next ih =>
    simp only [«Union{Nothing, ListNode}».toList, List.length_cons] at h ⊢
    rw [len.eq, Nat.add_comm]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) (by omega)

theorem len_prepend (l : List?) (x : Int64) (h : l.toList.length + 1 < 2 ^ 63) :
    (len (prepend l x)).toInt = (len l).toInt + 1 := by
  have h' : (prepend l x : List?).toList.length = l.toList.length + 1 := rfl
  rw [len_eq _ (by omega), len_eq l (by omega), h']
  rfl

theorem total_loop (l : List?) (s : Int64) : total.loop l s = s + l.toList.sum := by
  induction l generalizing s with
  | nothing => exact (Int64.add_zero s).symm
  | ListNode value next ih =>
    show total.loop next (s + value) = s + (value :: next.toList).sum
    rw [ih, List.sum_cons, Int64.add_assoc]

theorem total_eq (l : List?) : total l = l.toList.sum := by
  cases l with
  | nothing => rfl
  | ListNode value next => exact total_loop next value

theorem has_prepend (l : List?) (x : Int64) : has (prepend l x) x = true := by
  show has (.ListNode x l) x = true
  rw [has.eq]
  simp

theorem firstvalue_prepend (l : List?) (x : Int64) : firstvalue (prepend l x) = x := rfl

/-! ## Search trees -/

namespace «Union{Nothing, Tree}»

def height : Tree? → Nat
  | .nothing => 0
  | .Tree _ left right => 1 + max left.height right.height

end «Union{Nothing, Tree}»

theorem lookup_insert (t : Tree?) (k : Int64) : lookup (Julia.insert t k) k = true := by
  induction t with
  | nothing =>
    show lookup (.Tree k .nothing .nothing) k = true
    rw [lookup.eq]
    simp
  | Tree key left right ihl ihr =>
    rw [Julia.insert.eq]
    by_cases h : k < key
    · have hne : ¬k = key := fun e => Int64.lt_irrefl (e ▸ h)
      simp only [h, ite_true]
      show lookup (.Tree key (Julia.insert left k) right) k = true
      rw [lookup.eq]
      simp [h, hne, ihl]
    · simp only [h, ite_false]
      show lookup (.Tree key left (Julia.insert right k)) k = true
      rw [lookup.eq]
      by_cases e : k = key <;> simp [h, e, ihr]

theorem depth_eq (t : Tree?) (h : t.height < 2 ^ 63) : (depth t).toInt = t.height := by
  induction t with
  | nothing => rfl
  | Tree key left right ihl ihr =>
    simp only [«Union{Nothing, Tree}».height] at h ⊢
    have el := ihl (by omega)
    have er := ihr (by omega)
    rw [depth.eq]
    refine add_small (a := 1) (m := 1) rfl ?_ (by omega)
    split <;> rename_i hlt <;> rw [Int64.lt_iff_toInt_lt] at hlt <;> omega

theorem depth_nonneg (t : Tree?) (h : t.height < 2 ^ 63) : 0 ≤ depth t := by
  rw [Int64.le_iff_toInt_le, depth_eq t h]
  exact Int.natCast_nonneg _

/-! ## Expressions -/

theorem mul_comm_run (a b : Ex) (x : Int64) : run (.Mul a b) x = run (.Mul b a) x := by
  rw [run.eq, run.eq]
  exact Int64.mul_comm _ _

theorem add_is_not_mul : ¬∀ (a b : Ex) (x : Int64), run (.Add a b) x = run (.Mul a b) x := by refute
