import Review

example : review_nodes_div (.binary 1 (.variable 2) (.constant 3.0)) (-2) = .ok (-1) := rfl
example (t : Tree) : review_nodes_div t 0 = .error .DivideError := rfl

#check @review_constant.eq
#check @review_constant.any.eq
example (op : UInt8) (t : Tree) : review_constant (.unary op t) = review_constant t := by
  rw [review_constant.eq, review_constant.any.eq, review_constant.eq t]

open Lean in
run_cmd do
  for name in [``review_nodes_div.agrees, ``review_nodes_div.agreesWithNaNs, ``review_nodes_div.runs,
               ``review_constant.agrees, ``review_constant.any.eq] do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "{name} depends on {axioms}"
