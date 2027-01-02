#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/unknownstrings"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
grep -F 'imported ' build.log
for f in nested_string_equal string_length_c; do
  grep -F "\`$f\` can return \`undefined\`" build.log
  grep -F "'$f.agrees' " build.log | grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || { echo "FAIL: axioms of $f.agrees"; exit 1; }
done
