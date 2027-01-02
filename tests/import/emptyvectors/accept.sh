#!/usr/bin/env bash
# Usage: tests/import/emptyvectors/accept.sh
# The empty vectors that share one memory: the theorems speak about them, and a method that can tell them apart is refused.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/emptyvectors"
fail() { echo "FAIL: $*"; exit 1; }
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: ' "$work/build.log"
for f in empty_mem_len empty_mem_same two_empty_same; do
  grep -Eq "$f\\(.*not imported: its result depends on (where Julia keeps a vector in memory|how much memory Julia keeps for a vector)" "$work/build.log" || fail "$f is not refused for depending on the backing memory"
done

methods='total dot first_or fresh_if_empty set_first! put_at! count_items made'
grep -Fq "imported ${methods// /, }; compared with Julia on " "$work/build.log" || fail 'every other function is imported'
laws='empty_placed total_of_empty made_empty two_share two_placed'
{
  echo 'import Laws'
  for f in $methods; do printf '#print %s\n#print axioms %s.agrees\n' "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
  echo 'example : first_or = fun v x => if v.size = 0 then x else v.getAt 1 := rfl'
  echo 'example : set_first! = fun a b => if a.size = 0 then (b.size.toInt64, a) else (b.size.toInt64, a.setAt 1 5) := rfl'
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" || fail "axioms of $n"
done
echo "all checks passed in ${SECONDS} s"
