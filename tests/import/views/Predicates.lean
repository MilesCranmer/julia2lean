import Laws

/-! What the predicates of the views say about Julia values. -/

open J2L

/-- Both children of a node can be one object. -/
example : ∃ (w : World) (node : JType), ∀ (h : Heap) (v : Val) (t : BST) (k : Int64), BST.At h v t →
    BST.At (h.push { ty := node, fields := #[some (JuliaPrim.val w k), some v, some v] }) (.obj h.size) (.node k t t) :=
  ⟨_, _, fun h v t _ ht =>
    have kept := BST.At.mono _ _ (Heap.Extends.push h _) v t ht
    ⟨h.size, v, v, rfl, Array.getElem?_push_size, kept, kept⟩⟩

/-- An object is not `nothing`, and an immutable struct is not an object. -/
example (h : Heap) (a : Nat) : ¬LinkedList.At h (.obj a) .nil := by
  intro hl; cases hl
example (h : Heap) (a : Nat) (e : Ex) : ¬Ex.At h (.obj a) e := by
  intro he
  cases e with
  | num | var => cases he
  | add | mul => obtain ⟨_, _, he, _⟩ := he; cases he

/-- No line of a view overlaps another: a Julia value stands for one Lean value. -/
theorem LinkedList.At.unique (h : Heap) (v : Val) (s t : LinkedList) (hs : LinkedList.At h v s) (ht : LinkedList.At h v t) : s = t := by
  induction s generalizing v t with
  | nil =>
    cases t with
    | nil => rfl
    | cons => cases hs; obtain ⟨_, _, e, _⟩ := ht; cases e
  | cons x s ih =>
    obtain ⟨a, u, rfl, ha, hs⟩ := hs
    cases t with
    | nil => cases ht
    | cons y t =>
      obtain ⟨b, w, e, hb, ht⟩ := ht
      cases e
      rw [ha] at hb
      injection hb with hb
      injection hb with _ hb
      simp only [Array.mk.injEq, List.cons.injEq, Option.some.injEq, and_true] at hb
      obtain ⟨hx, rfl⟩ := hb
      injection hx with _ _ hx
      cases Int64.toBitVec_inj.mp hx
      rw [ih u t hs ht]
#print axioms LinkedList.At.unique
