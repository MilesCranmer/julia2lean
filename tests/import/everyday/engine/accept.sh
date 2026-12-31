#!/usr/bin/env bash
# Usage: tests/import/everyday/engine/accept.sh
# Recursion on numbers, short arrays and loops with a known counter: what is imported, what is refused, and laws.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/everyday/engine"
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported ' "$work/build.log"
grep -E 'not imported: ' "$work/build.log"

refused() { grep -Eq "$1\\(.*not imported: .*$2" "$work/build.log" || { echo "FAIL: $1 is not refused because of '$2'"; exit 1; }; }
refused inlined_global 'mutable global'
refused named_global 'mutable global'
refused grows '.'

methods='fact fib power is_even is_odd female male strict caught waits halves fibpair fibfast catalan pick pick_tuple store among greeting byte first_square squares median appended running lookup collatz'
laws='fact_correct fib_correct waits_forever pick_values among_iff'
{
  echo 'import EngineLaws'
  for f in $methods; do
    echo "#print $f"
    echo "#check @$f.agrees"
    echo "#print axioms $f.agrees"
  done
  for f in fact fib power is_even is_odd female male strict waits halves catalan; do
    echo "#check @$f.eq"
    echo "#print axioms $f.eq"
  done
  for law in $laws; do echo "#print axioms $law"; done
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
if grep -E 'sorryAx|ofReduceBool|_native' "$work/checked.log"; then exit 1; fi
for f in $methods; do
  grep -Eq "^@?$f\\.agrees : .*J2L\\.Agrees" <(tr '\n' ' ' < "$work/checked.log" | sed "s/ $f\\.agrees :/\\n$f.agrees :/g")
done
for n in ${methods// /.agrees }.agrees $laws; do
  grep -F "'$n' " "$work/checked.log" | grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$"
done
echo "all checks passed in ${SECONDS} s"
