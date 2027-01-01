import Laws

/-!
What `Laws.lean` must prove about the functions that `import_julia "functions.jl"` defines. Nobody declares a Lean
type here. These statements are the definition of done: change `Laws.lean`, never this file.
-/

-- The Lean types have the names and the fields of the Julia types
example (value : Int64) (next : «Union{Nothing, ListNode}») : ListNode := { value, next }
example (key : Int64) (left right : «Union{Nothing, Tree}») : «Union{Nothing, Tree}» := .Tree key left right
example (l r : Ex) : Ex := .Add l r

-- A node is also a list
example (l : «Union{Nothing, ListNode}») (x : Int64) : (prepend l x : «Union{Nothing, ListNode}») = .ListNode x l := rfl

example : ∀ (l : «Union{Nothing, ListNode}») (x : Int64), l.toList.length + 1 < 2 ^ 63 →
    (len (prepend l x)).toInt = (len l).toInt + 1 := len_prepend
example : ∀ l : «Union{Nothing, ListNode}», total l = l.toList.sum := total_eq
example : ∀ (l : «Union{Nothing, ListNode}») (x : Int64), has (prepend l x) x = true := has_prepend
example : ∀ (l : «Union{Nothing, ListNode}») (x : Int64), firstvalue (prepend l x) = x := firstvalue_prepend
example : ∀ (t : «Union{Nothing, Tree}») (k : Int64), lookup (Julia.insert t k) k = true := lookup_insert
example : ∀ t : «Union{Nothing, Tree}», t.height < 2 ^ 63 → 0 ≤ depth t := depth_nonneg
example : ∀ (a b : Ex) (x : Int64), run (.Mul a b) x = run (.Mul b a) x := mul_comm_run
example : ¬∀ (a b : Ex) (x : Int64), run (.Add a b) x = run (.Mul a b) x := add_is_not_mul

-- The readable functions show their recursion
example (x : Int64) (l : «Union{Nothing, ListNode}») : len (.ListNode x l) = 1 + len l := rfl
example (a b : Ex) (x : Int64) : run (.Add a b) x = run a x + run b x := rfl
