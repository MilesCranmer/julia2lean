#!/usr/bin/env bash
# Usage: tests/import/linked/accept.sh
# Types that contain themselves, without a julia_view. Install the dependencies of examples/packages first.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
export JULIA_PKG_OFFLINE=true
mkdir "$work/repo"
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work/repo"
cd "$work/repo/tests/import/linked"
cp ../trees/trees.jl nodes/
log=$work/build.log
fail() { tail -60 "$log"; echo "FAIL  $1"; exit 1; }
build() { lake build > "$log" 2>&1; }

! grep -rq '^julia_view' --include='*.lean' . || { echo 'FAIL  no file here declares a view'; exit 1; }

# axioms LAW...: the Lean file on standard input knows the laws, and they use the standard axioms only.
axioms() {
  { cat; for law in "$@"; do echo "#print axioms $law"; done; } > "$work/Checks.lean"
  lake env lean "$work/Checks.lean" > "$log" 2>&1 || fail 'the agreement statements'
  for law in "$@"; do
    grep -F "'$law' " "$log" | grep -Eq "^'[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" || fail "axioms of $law"
  done
}
# Each of these says what runs of the interpreter give.
calls='``J2L.CallReturns, ``J2L.CallReturnsOrThrows, ``J2L.CallGivesOrThrows'
interpreter() {
  echo 'open Lean Elab Command'
  echo "run_cmd do for c in [$calls] do unless (← getConstInfo c).value?.any (·.getUsedConstants.contains \`\`J2L.run) do throwError \"{c} does not use the interpreter\""
  for f in "$@"; do
    echo "run_cmd do let used := (← getConstInfo \`$f.agrees).type.getUsedConstants; unless used.contains \`$f && [$calls].any used.contains do throwError \"$f.agrees does not relate $f to the interpreter\""
  done
}

SECONDS=0
build || fail 'the laws and Statements.lean'
echo "ok    import and laws of the list, the tree and the expressions (${SECONDS} s)"
! grep -q 'not imported' "$log" || fail 'every function must be imported'
functions='len total has prepend firstvalue lookup Julia.insert depth run'
{ echo 'import Statements'; interpreter $functions; } |
  axioms len_prepend total_eq has_prepend firstvalue_prepend lookup_insert depth_nonneg mul_comm_run add_is_not_mul \
    $(for f in $functions; do echo "$f.agrees"; done)
echo 'ok    standard axioms and agreement with the interpreter'

SECONDS=0
lake build MoreLaws > "$log" 2>&1 || fail 'the laws about several files'
echo "ok    a type that two files define, two types with one name, and methods that change a list or throw (${SECONDS} s)"
! grep 'not imported' "$log" | grep -v '`Julia.insert`' | grep -Ev '(label|three|parts|from_vector|to_vector)\(' || fail 'every other function of more.jl and other.jl must be imported'
with='it works on a `ListNode`, which contains itself, and returns a'
for said in "label(::Union{Nothing, ListNode}) not imported: $with "'`String`. Together they are not supported' \
    "three(::ListNode) not imported: $with "'`Tuple{Int64, Int64, Union{Nothing, ListNode}}`.*Return a pair or a struct' \
    "to_vector(::ListNode) not imported: $with "'`Vector{Int64}`. Together they are not supported' \
    'from_vector(::Vector{Int64}) not imported: it works on a `Vector{Int64}` and on a `ListNode`, which contains itself. Together' \
    'parts(::Many) not imported: `Many` holds values of its own type in a `Vector{Many}`, which is not supported'; do
  grep -q "$said" "$log" || fail "a refusal that names the type: $said"
done
grep -Fq 'the type `Tree` is `Julia.Tree` in Lean' "$log" || fail 'a notice about the second type with the name Tree'
grep -Fq 'the Lean type `Union{Nothing, Late}`: It leaves out every `Late` where `left` is not set, or where `right` is not set.' "$log" ||
  fail 'a warning about objects that the type leaves out'
! grep -q 'the Lean type `\(Branch\|Chain\)`' "$log" || fail 'nothing is left out of Branch and Chain'
! grep -q 'no constructor of `*Chain' "$log" || fail 'Chain(1) makes an object without a next one'
grep -Fq 'l is then ListNode(' "$log" || fail 'refute prints the list that Julia changed'
functions='raise! setfirst! raise_all! beyond tags doubled key_or_nothing has_from find split_first take_first search entries mirror area duo first_or_zero fork leaves has_right last_value size_late'
{ echo 'import MoreLaws'; interpreter $functions; } |
  axioms raise_all_zero no_shared_child has_from_iff search_eq find_found split_first_cons take_first_cons mirror_mirror entries_mirror area_duo len_raise raise_zero nth_one setat_one leaves_fork nth.agrees setat.agrees $(for f in $functions; do echo "$f.agrees"; done)
echo 'ok    standard axioms and agreement with the interpreter'

SECONDS=0
lake build ChangesLaws > "$log" 2>&1 || fail 'the laws about methods that link objects in and out'
for said in 'loop!(::ListNode) not imported: it stores something in its argument that its Lean type does not describe, or the same object twice' \
    'twin!(::Node) not imported: it stores something in its argument that its Lean type does not describe, or the same object twice' \
    'link!(::ListNode, ::ListNode) not imported: it changes one of several arguments that contain themselves' \
    'has no theorem of its own. Write it as a recursive function (in `empty_sum!(s::Stack)`'; do
  grep -Fq "$said" "$log" || fail "a refusal: $said"
done
functions='drop! bump! addlast! reversed larger bound! pushfront! popfront! add!'
{ echo 'import ChangesLaws'; interpreter $functions; } |
  axioms pop_push pop_empty values_addlast values_reversed larger_all bound_all has_add $(for f in $functions; do echo "$f.agrees"; done)
echo "ok    methods that link objects in and out of a list, a stack and a tree, loops that make or change a list, and no theorem about a cycle or a shared node (${SECONDS} s)"

SECONDS=0
lake build OddLaws > "$log" 2>&1 || fail 'names that Lean cannot write, and the shapes from the review'
! grep 'not imported' "$log" | grep -v 'mut_two_args!(' || fail 'every other function of odd.jl must be imported'
grep -Fq 'mut_two_args!(::LNode, ::LNode) not imported: it changes one of several arguments that contain themselves' "$log" || fail 'why mut_two_args! is refused'
functions='first_two pair_int_maybe mut_ret_self! mut_ret_part! mut_two_fields! t1_len t1_new ls_guill odd_sum odd_new unset_count'
{ echo 'import OddLaws'; interpreter $functions; } | axioms $(for f in $functions; do echo "$f.agrees"; done)
echo "ok    names that Lean cannot write, pairs with nothing, a changed argument as the result, and tuples with one element (${SECONDS} s)"

cd nodes
SECONDS=0
build || fail 'depth_le_nodes for the automatic type'
echo "ok    import and laws of DynamicExpressions trees (${SECONDS} s)"
! grep -q 'not imported' "$log" || fail 'every function of trees.jl must be imported'
grep -q 'describes only objects where `degree`' "$log" || fail 'a warning about nodes that the type leaves out'
lake env lean Outside.lean > "$work/outside.log" 2>&1 || { cat "$work/outside.log"; echo 'FAIL  nodes that the type leaves out'; exit 1; }
echo 'ok    a warning about nodes with another degree, and no law speaks about them'
functions='nodes depth constants hasconst hasops same'
{ echo 'import Laws'; interpreter $functions; } | axioms depth_le_nodes $(for f in $functions; do echo "$f.agrees"; done)
echo 'ok    standard axioms and agreement with the interpreter'
echo ACCEPTED
