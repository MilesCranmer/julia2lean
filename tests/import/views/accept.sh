#!/usr/bin/env bash
# Usage: tests/import/views/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
mkdir "$work/repo"
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work/repo"
cd "$work/repo/tests/import/views"
log=$work/build.log
fail() { tail -60 "$log"; echo "FAIL  $1"; exit 1; }
build() { lake build "$@" > "$log" 2>&1; }

bash sharing.sh "$work/sharing" > "$log" 2>&1 || fail 'samples must include shared and separate nodes'
echo 'ok    sampled lists, search trees and pairs of arguments share nodes'

build Views Spec || fail 'the views and the specification'
SECONDS=0
build || fail 'the laws and Statements.lean'
echo "ok    first import and laws (${SECONDS} s)"
calls=$(sed -nE 's/.*imported .*compared with Julia on ([0-9]+) calls.*/\1/p' "$log")
[ "${calls:-0}" -ge 500 ] || fail 'too few comparisons with Julia'
echo "ok    compared with Julia on $calls calls"
for t in Num Var Add Mul; do
  grep -Eq "(imported |, )evaluate.${t}_Int64(,|;)" "$log" || fail "evaluate(::$t, ::Int64) is imported for the struct itself"
done
echo 'ok    methods on one subtype take a structure whose fields have the view'
SECONDS=0
build || fail 'unchanged build'
if grep -Eq '(^| )Built ' "$log" || (( SECONDS >= 15 )); then fail 'unchanged build repeated work'; fi
echo "ok    unchanged build (${SECONDS} s)"

functions='len total has entries lookup value'
laws='LinkedList.exists LinkedList.exists_sized BST.exists BST.exists_sized Ex.exists Ex.exists_sized len_eq total_eq has_iff entries_eq lookup_sound lookup_complete lookup_needs_order mul_comm_value add_is_not_mul'
{
  echo 'import Statements'
  echo 'open Lean Elab Command'
  echo 'run_cmd do unless (← getConstInfo ``J2L.CallReturns).value?.any (·.getUsedConstants.contains ``J2L.run) do throwError "CallReturns does not use the interpreter"'
  for f in $functions; do
    echo "run_cmd do let used := (← getConstInfo \`$f.agrees).type.getUsedConstants; unless used.contains \`$f && used.contains \`\`J2L.CallReturns do throwError \"$f.agrees does not relate $f to the interpreter\""
    laws="$laws $f.agrees $f.agreesWithNaNs"
  done
  laws="$laws evaluate.Num_Int64.agrees evaluate.Var_Int64.agrees"
  for law in $laws; do echo "#print axioms $law"; done
  for f in $functions; do echo "#check @$f.agrees"; echo "#check @$f.eq"; done
  echo 'example : ∀ n x : Int64, evaluate.Num_Int64 ⟨n⟩ x = n := fun _ _ => rfl'
  echo 'example : ∀ (v : Var) (x : Int64), evaluate.Var_Int64 v x = x := fun _ _ => rfl'
} > "$work/Checks.lean"
lake env lean "$work/Checks.lean" > "$log" 2>&1 || fail 'the agreement statements'
for law in $laws; do
  grep -F "'$law' " "$log" | grep -Eq "^'[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" || fail "axioms of $law"
done
sed -n '/agrees/,$p' "$log" | grep -v axioms
echo 'ok    standard axioms and agreement with the interpreter'
lake env lean Predicates.lean > "$log" 2>&1 || fail 'what the views say about values and objects'
echo 'ok    the predicates hold for shared nodes and fail for other values'

printf '%s\n' 'import Laws' 'example (a b : Ex) (x : Int64) : value (.add a b) x = value (.mul a b) x := by refute' > "$work/False.lean"
if lake env lean "$work/False.lean" > "$log" 2>&1 || ! grep -Eq '(a|b) = num -?[0-9]+' "$log" ||
   ! grep -Eq 'value\(add \(num -?[0-9]+\) \(num -?[0-9]+\), -?[0-9]+\) = -?[0-9]+' "$log" ||
   ! grep -Eq 'value\(mul \(num -?[0-9]+\) \(num -?[0-9]+\), -?[0-9]+\) = -?[0-9]+' "$log"; then fail 'refute'; fi
grep -A4 'false' "$log"
echo 'ok    refute prints a small expression and the values Julia returns'

# Objects made by Julia's own constructors
mkdir ../Built
cp Views.lean Functions.lean lakefile.toml ../Built/
sed -i.bak '/^defaultTargets/s/"Statements"/"Laws"/' ../Built/lakefile.toml
{ cat structures.jl; cat <<'EOF2'
built_list() = total(ListNode(3, ListNode(-1, nothing)))
built_empty() = len(nothing)
function built_shared()
    leaf = TreeNode(1, nothing, nothing)
    entries(TreeNode(2, leaf, leaf))
end
built_order() = lookup(TreeNode(2, TreeNode(1, nothing, nothing), TreeNode(3, nothing, nothing)), 3)
built_expression() = value(Mul(Add(Num(2), Var()), Var()), 5)
EOF2
} > ../Built/structures.jl
cat > ../Built/Laws.lean <<'EOF2'
import Functions
example : built_list = total (.cons 3 (.cons (-1) .nil)) ∧ built_list = 2 := by decide
example : built_empty = len .nil ∧ built_empty = 0 := by decide
example : built_shared = entries (.node 2 (.node 1 .empty .empty) (.node 1 .empty .empty)) ∧ built_shared = 3 := by decide
example : built_order = lookup (.node 2 (.node 1 .empty .empty) (.node 3 .empty .empty)) 3 ∧ built_order = true := by decide
example : built_expression = value (.mul (.add (.num 2) .var) .var) 5 ∧ built_expression = 35 := by decide
EOF2
(cd ../Built; build) || fail 'objects made by Julia constructors'
echo 'ok    objects made by the real constructors satisfy the views'

bash refusals.sh "$work"
bash variety.sh "$work"
bash objects.sh "$work"
echo ACCEPTED
