#!/usr/bin/env bash
# Usage: tests/import/memcmp/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/memcmp"
log=$work/build.log
fail() { cat "$log"; echo "FAIL  $1"; exit 1; }
lake build > "$log" 2>&1 || fail 'the laws hold'
for f in memcmp_str_rare memcmp_literal_rare memcmp_branch memcmp_twice; do
  grep -F "$f(" "$log" | grep -F 'not imported: its result depends on the number that C' | grep -F 'Compare it with 0' >/dev/null || fail "$f is refused with a reason"
done
grep -Fq 'imported string_lt, string_cmp, string_isless, string_eq, string_prefix; compared with Julia on ' "$log" || fail 'sign comparisons are imported'
grep -Fq 'counterexample:' "$log" || fail 'refute finds a counterexample'
if grep 'depends on axioms' "$log" | sed -E 's/propext|Classical\.choice|Quot\.sound//g' | grep -Eq '\[[^]]*[A-Za-z]'; then fail 'only the standard axioms'; fi
echo ACCEPTED
