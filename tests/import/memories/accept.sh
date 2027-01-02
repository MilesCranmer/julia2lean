#!/usr/bin/env bash
# Usage: tests/import/memories/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/memories"
lake build > build.log 2>&1 || { tail -120 build.log; exit 1; }
grep -F 'dict_put!(' build.log | grep -F 'not imported:'
if grep -F 'not imported:' build.log | grep -vF 'dict_put!('; then exit 1; fi
grep -F 'compared with Julia on ' build.log
methods='dict_length dict_has dict_empty dict_get dict_at dict_total word_count word_at word_pairs set_length memory_length memory_id nested_length nested_id first_word first_symbol write_first! nothings marks'
for f in $methods; do
  grep -F "'$f.agrees' " build.log | grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' ||
    { echo "unexpected axioms or missing agreement theorem for $f"; exit 1; }
done
example=$(sed -n 's/^.*counterexample: x = \(Numbers(.*\)$/\1/p' build.log)
test -n "$example"
echo "x = $example"
$JULIA --project=. --startup-file=no -e "include(\"functions.jl\"); x = $example; @assert memory_length(x) != 0"
