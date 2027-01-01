import More

/-! # Several files, methods that change a list or throw, and lists of structs -/

/-! ## A list that is changed -/

theorem raise_zero (l : «Union{Nothing, ListNode}») : raise! l 0 = l := by
  induction l with
  | «nothing» => rfl
  | ListNode value next ih => rw [raise!.eq]; simp [ih]

-- The nodes of the tree are different objects. Where two places share one, Julia raises it twice.
theorem raise_all_zero (t : «Union{Nothing, Node}») : raise_all! t 0 = t := by
  induction t with
  | «nothing» => rfl
  | Node key left right ihl ihr => rw [raise_all!.eq]; simp [ihl, ihr]

/-- No tree that `raise_all!.agrees` speaks of has one node as both children. Julia would raise that node twice. -/
theorem no_shared_child (heap : J2L.Heap) (a b : Nat) (ty : J2L.JType) (k x y : Int64) (key : Option J2L.Val) (parts : List Nat)
    (shared : heap[a]? = some { ty, fields := #[key, some (.obj b), some (.obj b)] }) :
    ¬ «Union{Nothing, Node}».At.Owns heap (.obj a) (.Node k (.Node x .nothing .nothing) (.Node y .nothing .nothing)) parts := by
  rintro ⟨a', vl, vr, s, s', ha, hr, ⟨b', _, _, _, _, hb, -, -, -, rfl, -⟩, ⟨c', _, _, _, _, hc, -, -, -, rfl, -⟩, rfl, hn⟩
  cases ha
  subst hb hc
  rw [shared] at hr
  simp only [Option.some.injEq, J2L.HeapObject.mk.injEq, Array.mk.injEq, List.cons.injEq, J2L.Val.obj.injEq] at hr
  obtain ⟨-, ⟨-, rfl, rfl, -⟩, -⟩ := hr
  simp at hn
-- `raise_all!.agrees` has this assumption.
example : ∀ t d heap v parts, «Union{Nothing, Node}».At.Owns heap v t parts → ∃ heap',
    «Union{Nothing, Node}».At.Owns heap' v (raise_all! t d) parts :=
  fun t d heap v parts h => let ⟨heap', _, _, h'⟩ := raise_all!.agrees t d heap v parts h; ⟨heap', h'⟩

-- `len` and `total` are from functions.jl.
theorem len_raise (l : «Union{Nothing, ListNode}») (d : Int64) : len (raise! l d) = len l := by
  induction l with
  | «nothing» => rfl
  | ListNode value next ih =>
    rw [raise!.eq]
    show len (.ListNode (value + d) (raise! next d)) = len (.ListNode value next)
    rw [len.eq, len.eq (.ListNode value next)]
    simp only [ih]

theorem firstvalue_setfirst (l : ListNode) (x : Int64) : firstvalue (setfirst! l x) = x := rfl

/-! ## Methods that can throw -/

theorem nth_one (value : Int64) (next : «Union{Nothing, ListNode}») : nth (.ListNode value next) 1 = .ok value := by
  rw [nth.eq]; rfl

theorem setat_one (value x : Int64) (next : «Union{Nothing, ListNode}») :
    setat (.ListNode value next) 1 x = .ok { value := x, next } := by
  rw [setat.eq]; rfl

example (n : Int64) : ∃ e, nth .nothing n = .error e := ⟨_, by rw [nth.eq]⟩

/-! ## Lists of structs -/

theorem beyond_first (at_ : Place) (color : Color) (tag : Maybe Int64) (next : «Union{Nothing, Stop}») (p : Place)
    (h : p.x < at_.x) : beyond (.Stop at_ color tag next) p = true := by
  rw [beyond.eq]; simp [h]

theorem tags_nothing (at_ : Place) (color : Color) (next : «Union{Nothing, Stop}») :
    tags (.Stop at_ color .nothing next) = tags next := by
  rw [tags.eq]

theorem doubled_cons (x : Int64) (l : «Union{Nothing, Cons{Int64}}») : doubled (.Cons x l) = .Cons (2 * x) (doubled l) := by
  rw [doubled.eq]

/-! ## Results with several types, and pairs -/

theorem has_from_iff (l : «Union{Nothing, ListNode}») (k : Int64) :
    key_or_nothing l k = .nothing ↔ has_from l k = false := by
  cases l with
  | «nothing» => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | ListNode value next =>
    rw [has_from.eq]
    have : ∀ l, has_from.key_or_nothing l k = key_or_nothing l k := by
      intro l
      induction l with
      | «nothing» => rfl
      | ListNode value next ih => rw [has_from.key_or_nothing.eq, key_or_nothing.eq]; simp only [ih]
    simp only [this]
    split <;> simp_all

theorem search_eq (l : «Union{Nothing, ListNode}») (k : Int64) : search l k = key_or_nothing l k := by
  have loop : ∀ l, search.loop l k = key_or_nothing l k := by
    intro l
    induction l with
    | «nothing» => rfl
    | ListNode value next ih => rw [search.loop.eq, key_or_nothing.eq]; simp only [ih]
  cases l with
  | «nothing» => rfl
  | ListNode value next => rw [search.eq, key_or_nothing.eq]; simp only [loop]

theorem find_found (x : Int64) (l : «Union{Nothing, ListNode}») : find (.ListNode x l) x = .ListNode x l := by
  rw [find.eq]; simp

theorem split_first_cons (x : Int64) (l : «Union{Nothing, ListNode}») : split_first (.ListNode x l) = (x, l) := rfl
theorem take_first_cons (x : Int64) (l : «Union{Nothing, ListNode}») : take_first (.ListNode x l) = .some (x, l) := rfl

/-! ## Tuples of values that can have several types -/

theorem mirror_mirror (q : «Union{Nothing, Quad}») : mirror (mirror q) = q := by
  induction q with
  | «nothing» => rfl
  | Quad value kids1 kids2 ih1 ih2 => rw [mirror.eq (.Quad ..)]; simp only []; rw [mirror.eq]; simp only [ih1, ih2]

theorem entries_mirror (q : «Union{Nothing, Quad}») : entries (mirror q) = entries q := by
  induction q with
  | «nothing» => rfl
  | Quad value kids1 kids2 ih1 ih2 =>
    rw [mirror.eq]
    show entries (.Quad value (mirror kids2) (mirror kids1)) = _
    rw [entries.eq, entries.eq (.Quad value kids1 kids2)]
    simp only [ih1, ih2, Int64.add_assoc, Int64.add_comm (entries kids2)]

theorem area_duo (a b : Shape) : area (duo a b) = area a + area b := by
  rw [area.eq]; rfl

/-! ## Other types with the same names -/

theorem first_or_zero_nothing : first_or_zero .nothing = 0.0 := rfl

theorem leaves_fork (t : Julia.Tree) : leaves (fork t) = leaves t + leaves t := by
  rw [leaves.eq]; rfl

/-! ## Objects with fields that are not set -/

-- `Branch(987654321, Branch(1), Branch(2))`
example : has_right (.Branch 987654321 (.Branch_without_left_right 1) (.Branch_without_left_right 2)) = true := rfl
-- `b = Branch(1); b.right = Branch(2)`
example : has_right (.Branch_without_left 1 (.Branch_without_left_right 2)) = true := rfl
theorem some_have_right : ¬ ∀ b, has_right b = false := by refute
theorem last_value_differs : ¬ ∀ c, last_value c = 0 := by refute

theorem not_one_leaf : ¬ ∀ t, leaves t = 1 := by refute
theorem raise_changes : ¬ ∀ l d, raise! l d = l := by refute
