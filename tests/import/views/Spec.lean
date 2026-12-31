import Views

/-! What the functions of `structures.jl` should compute, in plain Lean. -/

namespace LinkedList

def toList : LinkedList → List Int64
  | .nil => []
  | .cons x l => x :: l.toList

end LinkedList

namespace BST

def toList : BST → List Int64
  | .empty => []
  | .node k l r => l.toList ++ k :: r.toList

/-- Smaller keys are on the left and larger ones on the right, everywhere. -/
def Ordered : BST → Prop
  | .empty => True
  | .node k l r => (∀ x ∈ l.toList, x < k) ∧ (∀ x ∈ r.toList, k < x) ∧ l.Ordered ∧ r.Ordered

def mem (k : Int64) : BST → Bool
  | .empty => false
  | .node x l r => k == x || l.mem k || r.mem k

end BST
