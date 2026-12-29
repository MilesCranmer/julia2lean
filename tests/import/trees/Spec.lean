import TreeView

/-! What the functions of `trees.jl` should compute, in plain Lean. -/

namespace Tree

def count : Tree → Nat
  | .constant _ | .variable _ => 1
  | .unary _ l => 1 + l.count
  | .binary _ l r => 1 + l.count + r.count

def height : Tree → Nat
  | .constant _ | .variable _ => 1
  | .unary _ l => 1 + l.height
  | .binary _ l r => 1 + max l.height r.height

def constantCount : Tree → Nat
  | .constant _ => 1
  | .variable _ => 0
  | .unary _ l => l.constantCount
  | .binary _ l r => l.constantCount + r.constantCount

end Tree
