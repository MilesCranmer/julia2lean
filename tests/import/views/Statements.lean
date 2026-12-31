import Laws

/-!
What `Laws.lean` must prove about the functions that `import_julia "structures.jl"` defines.
These statements are the definition of done: change `Laws.lean`, never this file.
-/

-- A linked list
example : ∀ l : LinkedList, l.toList.length < 2 ^ 63 → (len l).toInt = l.toList.length := len_eq
example : ∀ l : LinkedList, total l = l.toList.sum := total_eq
example : ∀ (l : LinkedList) (x : Int64), has l x = true ↔ x ∈ l.toList := has_iff

-- A binary search tree
example : ∀ t : BST, t.toList.length < 2 ^ 63 → (entries t).toInt = t.toList.length := entries_eq
example : ∀ (t : BST) (k : Int64), lookup t k = true → k ∈ t.toList := lookup_sound
example : ∀ (t : BST) (k : Int64), t.Ordered → k ∈ t.toList → lookup t k = true := lookup_complete
-- Without the order, `lookup` can miss a key
example : ¬∀ (t : BST) (k : Int64), t.mem k = true → lookup t k = true := lookup_needs_order

-- Expressions
example (a b : Ex) (x : Int64) : value (.add a b) x = value a x + value b x := rfl
example (n x : Int64) : value (.num n) x = n := rfl
example : ∀ (a b : Ex) (x : Int64), value (.mul a b) x = value (.mul b a) x := mul_comm_value
example : ¬∀ (a b : Ex) (x : Int64), value (.add a b) x = value (.mul a b) x := add_is_not_mul
