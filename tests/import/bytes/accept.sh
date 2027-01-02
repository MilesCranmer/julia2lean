#!/usr/bin/env bash
# Usage: tests/import/bytes/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/bytes"
lake build > build.log 2>&1 || { tail -120 build.log; exit 1; }
if grep -F 'not imported:' build.log; then exit 1; fi
grep -F 'compared with Julia on ' build.log
for f in word_at tag_of last_half second_word signed_byte hash_text same_hash has_key get_key at_key in_set string_of units; do
  grep -F "'$f.agrees' " build.log | grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || { echo "FAIL: axioms of $f.agrees"; exit 1; }
done
# The safety step removes every check of a byte position that cannot fail.
for f in word_at tag_of last_half signed_byte hash_text same_hash; do
  if grep -F "\`$f\` can return \`undefined\`" build.log; then exit 1; fi
done
[ "$(grep -c 'counterexample:' build.log)" = 6 ] || { grep 'counterexample:' build.log; echo 'FAIL: six refuted laws'; exit 1; }
