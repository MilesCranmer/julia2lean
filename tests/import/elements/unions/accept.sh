#!/usr/bin/env bash
# Usage: tests/import/elements/unions/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/elements/unions"
fail() { echo "FAIL: $*"; exit 1; }
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
grep -E 'imported |not imported: |counterexample: ' "$work/build.log"
methods='maybe_first word_first reading replace_reading! nmissing absences mem_first sample_reading label_at'
grep -Fq "imported ${methods// /, }; compared with Julia on " "$work/build.log" || fail 'some methods did not import'
laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' Laws.lean)
false_laws=$(grep -c '_false : ¬∀' Laws.lean)
[ "$false_laws" -ge 2 ] && [ "$(grep -c 'counterexample: ' "$work/build.log")" = "$false_laws" ] || fail 'counterexamples'
{
  echo 'import Laws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" || fail "axioms of $n"
done
