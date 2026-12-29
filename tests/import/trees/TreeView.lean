import Julia2Lean

/-- How DynamicExpressions stores an expression. -/
julia_view Tree for "Node{Float64,2}" where
  | constant (val : Float)           => degree = 0, constant = true, val = val
  | variable (feature : UInt16)      => degree = 0, constant = false, feature = feature
  | unary (op : UInt8) (l : Tree)    => degree = 1, op = op, children = (Nullable(false, l), _)
  | binary (op : UInt8) (l r : Tree) => degree = 2, op = op, children = (Nullable(false, l), Nullable(false, r))
