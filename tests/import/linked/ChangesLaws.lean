import Changes

theorem drop_next (l : ListNode) : (drop! l).next = .nothing ∧ (drop! l).value = l.value := ⟨rfl, rfl⟩

theorem bump_value (l : ListNode) : bump! l = (l.value + 1, { l with value := l.value + 1 }) := rfl

/-- What is pushed is what is taken off next, and nothing else changes. -/
theorem pop_push (s : Stack) (x : Int64) : popfront! (pushfront! s x) = .ok (x, s) := by
  rw [pushfront!.eq, popfront!.eq]
  simp

theorem pop_empty (n : Int64) : popfront! ⟨.nothing, n⟩ = .error .ArgumentError := rfl

def values : «Union{Nothing, ListNode}» → List Int64
  | .nothing => []
  | .ListNode x next => x :: values next

theorem values_addlast_rest (v : Int64) (next : «Union{Nothing, ListNode}») (x : Int64) :
    values (addlast!.addlast! v next x) = v :: values next ++ [x] := by
  induction next generalizing v with
  | nothing => rfl
  | ListNode v' next' ih => rw [addlast!.addlast!.eq]; simp [values, ih]

theorem values_addlast (l : ListNode) (x : Int64) : values (addlast! l x) = values l ++ [x] := by
  obtain ⟨v, next⟩ := l
  cases next with
  | nothing => rfl
  | ListNode v' next' => rw [addlast!.eq]; simp [values, values_addlast_rest]

theorem values_reversed_loop (l r : «Union{Nothing, ListNode}») : values (reversed.loop l r) = (values l).reverse ++ values r := by
  induction l generalizing r with
  | nothing => rfl
  | ListNode x next ih => rw [reversed.loop.eq]; simp [ih, values]

theorem values_reversed (l : «Union{Nothing, ListNode}») : values (reversed l) = (values l).reverse := by
  cases l with
  | nothing => rfl
  | ListNode x next => rw [reversed.eq]; simp [values_reversed_loop, values]

theorem larger_loop (l r : «Union{Nothing, ListNode}») (k : Int64) (h : ∀ x ∈ values r, k < x) : ∀ x ∈ values (larger.loop l k r), k < x := by
  induction l generalizing r with
  | nothing => exact h
  | ListNode v next ih =>
    rw [larger.loop.eq]
    dsimp only
    split
    · exact ih _ (by simp_all [values])
    · exact ih _ h

theorem larger_all (l : «Union{Nothing, ListNode}») (k : Int64) : ∀ x ∈ values (larger l k), k < x := by
  cases l with
  | nothing => intro x hx; cases hx
  | ListNode v next =>
    rw [larger.eq]
    dsimp only
    split
    · exact larger_loop _ _ _ (by simp_all [values])
    · exact larger_loop _ .nothing _ (fun _ hx => by cases hx)

theorem bound_all (l : «Union{Nothing, ListNode}») (k : Int64) : ∀ x ∈ values (bound! l k), x ≤ k := by
  have loop (l : «Union{Nothing, ListNode}») : ∀ x ∈ values (bound!.loop l k), x ≤ k := by
    induction l with
    | nothing => intro x hx; cases hx
    | ListNode v next ih => rw [bound!.loop.eq]; dsimp only; split <;> simp_all [values]
  cases l with
  | nothing => intro x hx; cases hx
  | ListNode v next => have := loop next; rw [bound!.eq]; dsimp only; split <;> simp_all [values]

example : ¬ ∀ l, reversed l = l := by refute

/-- Searches as in a search tree. -/
def has : «Union{Nothing, Node}» → Int64 → Bool
  | .nothing, _ => false
  | .Node key left right, k => if k < key then has left k else if key < k then has right k else true

/-- After `add!(t, k)`, the search finds `k`. -/
theorem has_add (t : Node) (k : Int64) : has (add! t k) k = true := by
  have step : has (.Node (add! t k).key (add! t k).left (add! t k).right) k = true := by
    fun_induction add! t k <;> simp_all [has] <;>
      exact fun h => (Int64.lt_irrefl (Int64.lt_of_lt_of_le h ‹_›)).elim
  exact step

-- `add!` keeps what the tree had before, so a tree with other keys than `k` still has them.
example : has (add! ⟨2, .Node 1 .nothing .nothing, .nothing⟩ 3) 1 = true := by
  simp [add!.eq, has]

-- Julia gives the same counterexample: the value, and what the stack holds after it.
/--
info: counterexample: s = Stack (ListNode 0 nothing) 1
popfront!(s) = 0; s is then Stack(nothing, 0)
-/
#guard_msgs in
example : ¬ ∀ s, popfront! s = .error .ArgumentError := by refute
