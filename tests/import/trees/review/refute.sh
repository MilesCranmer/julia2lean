#!/usr/bin/env bash
set -euo pipefail
work=$1
cat > "$work/RefuteViews.lean" <<'EOF'
import Laws

-- Julia's `==` takes both zeros for the same number, and two nodes that hold them are different values.
example : ¬ ∀ s t : Tree, same s t = true → s = t := by refute

inductive Kind where
  | leaf | inner
def kind : Tree → Kind
  | .constant _ | .variable _ => .leaf
  | .unary .. | .binary .. => .inner
/-- error: refute: Lean cannot decide this law on samples. Use a Boolean comparison for types without DecidableEq. -/
#guard_msgs in
example (t : Tree) : kind t = .leaf := by refute

example : ¬ ∀ (t : Tree) (x : Float), (x == x) = true ∨
    same (.binary 1 (.constant (-0.0)) (.constant 0.5))
      (.binary 1 (.constant Float.inf) (.binary 2 (.constant x) t)) = true := by refute
EOF
log=$work/refute.log
if ! lake env lean "$work/RefuteViews.lean" > "$log" 2>&1 ||
   ! grep -Fq 'x = NaN' "$log" ||
   ! grep -Fq 'same(binary 1 (constant -0.0) (constant 0.5), binary 1 (constant Inf) (binary 2 (constant NaN)' "$log" ||
   ! grep -Fq '= false' "$log" || grep -Fq 'Float.ofBits' "$log"; then
    cat "$log"
    exit 1
fi
echo 'ok    refute explains view equality and prints tree floats'
