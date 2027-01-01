#!/usr/bin/env bash
# Usage: tests/import/vectors/accept.sh
# Vectors of any length as arguments and results: what is imported, laws, false laws, and a comparison with a changed sample.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/vectors"
fail() { echo "FAIL: $*"; exit 1; }
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: ' "$work/build.log"

methods='total largest position dot squares doubled mirror! reversed origin firstx second put! removed! negated switch! anytrue copied add! taken! absolute drained! pair named single'
grep -Fq "imported ${methods// /, }; compared with Julia on " "$work/build.log" || fail 'every function is imported'
laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' VectorLaws.lean)

false_laws=$(grep -c '_false : ¬∀' VectorLaws.lean)
[ "$(grep -c 'counterexample: ' "$work/build.log")" = "$false_laws" ] || fail 'every false law has a counterexample'
for line in 'counterexample: v = [1, 0]' 'total(v) = 1' 'counterexample: v = Int64[]' 'largest(v) throws Core.BoundsError' \
    'position(v, 0) = 2' 'doubled(v) = [2, 0]' 'mirror!(v) = [0, 1]; v is then [0, 1]' 'put!(v, 0, 0) throws Core.BoundsError' \
    'counterexample: a = [0.0], b = Float64[]' 'negated(v) = [true]' 'counterexample: v = [true, false]' \
    'pair(0, 1) = [0, 1]'; do
  grep -Fq -- "$line" "$work/build.log" || { grep -A2 counterexample "$work/build.log"; fail "refute shows: $line"; }
done
echo "$false_laws false laws are refuted, with vectors as Julia writes them"

{
  echo 'import VectorLaws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
  echo 'example : Array Int64 → Int64 → Int64 → Except JuliaError (Array Int64) := put!'
  echo 'example : Array Int64 → Except JuliaError (Int64 × Array Int64) := removed!'
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
# `squares`, `pair` and a few others take no vector, so their theorems are about calls without objects.
for f in $methods; do
  grep -Eq "^@?$f\\.agrees : .*J2L\\.Agrees" <(tr '\n' ' ' < "$work/checked.log" | sed "s/ $f\\.agrees :/\\n$f.agrees :/g") || fail "$f.agrees"
done
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " "$work/checked.log" |
    grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" || fail "axioms of $n"
done

# A vector is its length and then its elements.
compare() {
  printf '[{"arguments":["3,5,6,7"],"result":"%s","nanoseconds":1}]\n' "$1" > samples.json
  printf 'import Functions\njulia_compare mirror! "samples.json"\n' > Compare.lean
  lake env lean "$PWD/Compare.lean" > "$work/compare.log" 2>&1
}
compare '[7, 6, 5]; argument 1 is then [7, 6, 5]' || { cat "$work/compare.log"; fail 'a right sample agrees'; }
for wrong in '[7, 6, 4]; argument 1 is then [7, 6, 4]' '[7, 6, 5]; argument 1 is then [5, 6, 7]' '[7, 6]; argument 1 is then [7, 6]'; do
  if compare "$wrong"; then fail "a wrong result is not noticed: $wrong"; fi
  grep -Fq 'mirror! disagrees with Julia' "$work/compare.log" || { cat "$work/compare.log"; fail 'the message about a wrong result'; }
done
echo "all checks passed in ${SECONDS} s"
