#!/usr/bin/env bash
# Usage: tests/import/everyday/texts/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/everyday/texts"
lake build > "$work/build.log" 2>&1 || { tail -100 "$work/build.log"; exit 1; }
grep -F 'imported ' "$work/build.log"
grep -E 'signofsum\(.*not imported: .*sign or payload of a NaN' "$work/build.log"
grep -F 'OutOfMemoryError' "$work/build.log"
grep -F 'counterexample: v = String[' "$work/build.log"

methods='headword lasttag label hits wordbytes paired wordcount bytecount tally firstsample unit scaled larger pairmean measured average peak normalise! weighted wordvalue letterweight tagvalue running! finite_sign zero_sign negative_diff absolute_sign oom_catch_sym'
laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' Laws.lean)
{
  echo 'import Laws'
  for f in $methods; do echo "#print $f"; echo "#print axioms $f.agrees"; done
  for law in $laws; do echo "#print axioms $law"; done
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" | grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" ||
    { echo "FAIL: axioms of $n"; exit 1; }
done
