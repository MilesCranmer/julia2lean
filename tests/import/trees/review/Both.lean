import Functions
import Review

#check Functions.Tree.At
#check Review.Tree.At
#check Functions.Tree.exists_tidy
#check Review.Tree.exists_tidy
#check nodes.agrees
#check review_count.agrees

example (o : UInt8) (t : Tree) :
    review_count (.unary o t) = 1 + review_count t ∧ nodes (.unary o t) = 1 + nodes t :=
  ⟨rfl, rfl⟩
