#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/strings"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
grep -F 'imported ' build.log
grep -F 'counterexample: s = ""' build.log
grep -F 'byte_at("", 1)' build.log
reads='byte_at head_char begins_ab char_count count_chars has_x'
# The import does not prove that every index here stays inside the string.
partial='begins ends_ab count_a'
writes='greet concat_text string_text slice_text'
{
  echo 'import Functions'
  for f in $reads $writes $partial; do
    echo "#print $f"
    echo "#print axioms $f.agrees"
  done
} > Check.lean
lake env lean Check.lean > checked.log 2>&1 || { cat checked.log; exit 1; }
cat checked.log
for f in $reads $writes $partial; do
  grep -F "'$f.agrees' " checked.log | grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || { echo "FAIL: axioms of $f.agrees"; exit 1; }
done
for f in $reads; do
  if grep -F "\`$f\` can return \`undefined\`" build.log; then exit 1; fi
done
if sed '/^def greet /,$d' checked.log | grep -F 'JuliaError.undefined'; then exit 1; fi
$JULIA --startup-file=no samples.jl > Samples.lean
lake env lean "$PWD/Samples.lean"
