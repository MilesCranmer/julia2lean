#!/usr/bin/env bash
# Usage: tests/import/elements/matrix/accept.sh
set -euo pipefail
cd "$(dirname "$0")"
export JULIA=${JULIA:-julia +1.13.3}
methods='trace2 dimensions linear entry accumulated'
log=$(lake build 2>&1) || { echo "$log"; exit 1; }
echo "$log"
grep -Fq "imported ${methods// /, }; compared with Julia on " <<< "$log"
grep -Fq 'counterexample: m = ' <<< "$log"
grep -Fq 'trace2(m) = ' <<< "$log"
if grep -Fq 'can return `undefined`' <<< "$log"; then exit 1; fi
laws=$(sed -nE 's/^theorem ([a-zA-Z_]+).*/\1/p' Laws.lean)
checked=$({
  echo 'import Laws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
} | lake env lean --stdin 2>&1) || { echo "$checked"; exit 1; }
echo "$checked"
grep -Fq 'm.getAt 1 1 + m.getAt 2 2' <<< "$checked"
grep -Fq 'm.getAt i j' <<< "$checked"
grep -Fq 'm.data.getAt k' <<< "$checked"
if grep -Fq 'JuliaError.undefined' <<< "$checked"; then exit 1; fi
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'$n' " <<< "$checked" |
    grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$'
done
