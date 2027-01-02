#!/usr/bin/env bash
# Usage: tests/import/objects/accept.sh
# Vectors of vectors, of mutable structs, and of structs that have a vector: what is imported, laws and false laws.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/objects"
fail() { echo "FAIL: $*"; exit 1; }
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: |counterexample: ' "$work/build.log"

methods='row_length names funds total_rows class_size cell richest'
grep -Fq "imported ${methods// /, }; compared with Julia on " "$work/build.log" || fail 'every function is imported'
if grep -Fq 'can return `undefined`' "$work/build.log"; then fail 'every input has a result'; fi
grep -Eq 'same\(.* not imported: .*its result depends on whether two elements are the same object' "$work/build.log" ||
  fail 'a comparison of two elements with `===` is refused, with the reason'

laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' Laws.lean)
false_laws=$(grep -c '_false : ¬∀' Laws.lean)
[ "$(grep -c 'counterexample: ' "$work/build.log")" = "$false_laws" ] || fail 'every false law has a counterexample'

{
  echo 'import Laws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
  echo 'example : Array (Array Int64) → Int64 → Except JuliaError Int64 := row_length'
  echo 'example : Array Account → Int64 → Except JuliaError String := names'
  echo 'example : Array Account → Option Int64 := funds'
  echo 'example : Array (Array Int64) → Option Int64 := total_rows'
  echo 'example : Array Student → Int64 → Except JuliaError Int64 := class_size'
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
grep -Fq '(rows.getAt i).size' "$work/checked.log" || fail 'a row is read as an element'
for f in $methods; do
  grep -Eq "^@?$f\\.agrees : .*J2L\\.Agrees" <(tr '\n' ' ' < "$work/checked.log" | sed "s/ $f\\.agrees :/\\n$f.agrees :/g") || fail "$f.agrees"
done
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" || fail "axioms of $n"
done
echo "all checks passed in ${SECONDS} s"
