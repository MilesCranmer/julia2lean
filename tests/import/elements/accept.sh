#!/usr/bin/env bash
# Usage: tests/import/elements/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/elements"
fail() { echo "FAIL: $*"; exit 1; }
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
grep -E 'imported |not imported: |counterexample: ' "$work/build.log"
methods='first_pair add_tuple! add_string! label_all first_slot first_row put_row! add_row! sum_rows row_values first_key put_entry! add_entry! sum_keys entry_values first_signal put_signal! add_signal! count_go copy_signals first_char add_char! label_signal add_label!'
grep -Fq "imported ${methods// /, }; compared with Julia on " "$work/build.log" || fail 'every function is imported'
[ "$(grep -c 'counterexample: ' "$work/build.log")" = "$(grep -c '_false : ¬∀' ElementLaws.lean)" ] || fail 'every false law is refuted'
laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' ElementLaws.lean)
{
  echo 'import ElementLaws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || fail "axioms of $n"
done
