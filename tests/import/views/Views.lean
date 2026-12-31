import Julia2Lean

julia_view LinkedList for "Union{Nothing,ListNode}" where
  | nil                                  => nothing
  | cons (value : Int64) (next : LinkedList) => ListNode(value, next)

julia_view BST for "Union{Nothing,TreeNode}" where
  | empty                                => nothing
  | node (key : Int64) (left right : BST) => TreeNode(key, left, right)

julia_view Ex for "Ex" where
  | num (value : Int64) => Num(value)
  | var                 => Var()
  | add (l r : Ex)      => Add(l, r)
  | mul (l r : Ex)      => Mul(l, r)
