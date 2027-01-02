#!/usr/bin/env bash
# Usage: tests/import/shapes/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/shapes"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
grep -E 'imported |counterexample:' build.log

proofs=(twice_loop!.agrees repeated!.agrees repeated_law repeated_false)
for f in best firstpositive mixed twoslots nested toggle report_last; do
  proofs+=("$f.agrees" "${f}_law" "${f}_false")
done
{ echo 'import Laws'; printf '#print axioms %s\n' "${proofs[@]}"; } > Check.lean
lake env lean Check.lean > check.log 2>&1 || { cat check.log; exit 1; }
cat check.log
for n in "${proofs[@]}"; do
  grep -F "'$n' " check.log |
    grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$' ||
    { echo "FAIL: axioms of $n"; exit 1; }
done
