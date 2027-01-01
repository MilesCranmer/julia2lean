#!/usr/bin/env bash
# Usage: tests/import/mutable/accept.sh
# Mutable structs as arguments: what is imported, what is refused, laws, and a comparison with a changed sample.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/mutable"
fail() { echo "FAIL: $*"; exit 1; }
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: ' "$work/build.log"
grep -Eq 'place\(.*not imported: .*where Julia places an object' "$work/build.log" || fail 'place is not refused'

methods='bump! reset! value take! maybe! run! fresh larger withdraw! transfer! step! win! swap! share! count! increase! tick! table! count_calls! same'
laws='bump_adds take_empties table_of_nothing maybe_agrees_with_itself transfer_keeps_sum withdraw_never_negative swap_twice win_keeps_level
  value_changes_nothing counter_placed accounts_placed'
{
  echo 'import Laws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
  echo 'example : bump! = fun c => { n := c.n + 1 } := rfl'
  echo 'example : fresh = fun c => c := rfl'
  echo 'example : larger = fun a b => if b.n < a.n then a else b := rfl'
  echo 'example : same = fun _ _ => false := rfl'
  echo 'example : tick! = fun r => { x := r.x + 1 } := rfl'
  echo 'example : put_in!.«Box{Int64}_Int64» = fun _ y => { x := y } := rfl'
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
for f in $methods; do
  grep -Eq "^@?$f\\.agrees : .*J2L\\.AgreesIn" <(tr '\n' ' ' < "$work/checked.log" | sed "s/ $f\\.agrees :/\\n$f.agrees :/g") || fail "$f.agrees"
done
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" || fail "axioms of $n"
done

# If Julia changed the argument of `value`, the comparison would say so.
method=$(grep -l 'julia_compare «value» ' .lake/build/lib/lean/Julia_functions_*/Method*.lean)
cp "${method%.lean}.json" same.json
sed 's/"4; argument 1 is then Counter(4)"/"4; argument 1 is then Counter(5)"/' same.json > changed.json
printf 'import Functions\njulia_compare value "same.json"\n' > Same.lean
printf 'import Functions\njulia_compare value "changed.json"\n' > Changed.lean
lake env lean "$PWD/Same.lean" || fail 'the samples of value'
if lake env lean "$PWD/Changed.lean" > "$work/changed.log" 2>&1; then fail 'a changed argument is not noticed'; fi
grep -F 'value disagrees with Julia at value(4): it is 4; argument 1 is then Counter(5) in Julia, it is 4; argument 1 is then Counter(4) in Lean' "$work/changed.log" ||
  { cat "$work/changed.log"; fail 'the message about a changed argument'; }
echo "all checks passed in ${SECONDS} s"
