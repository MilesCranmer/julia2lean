#!/usr/bin/env bash
# Usage: tests/import/modular/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work"
fail() { echo "FAIL: $*"; exit 1; }

core='total largest positive sorted evens add_all! twice! pairsums'
everyday='smallest product range_of count_big any_negative all_positive has first_even where_largest in_order backwards turn! duplicate join! joined squares sums kept running peaks distinct order! sum_abs histogram weighted dot_zip drain! put_in! take_out! to_vector'
base='sum maximum filter sort push! minimum prod extrema count any all in findfirst iseven argmax issorted reverse reverse! copy append! vcat map cumsum accumulate max unique sort! abs zeros enumerate zip pop! isempty insert! deleteat!'
names="$core $everyday $base"
# Julia method names occur as strings, symbols or function identities. Lean calls such as xs.map are unrelated.
find Julia2Lean translator -type f \( -name '*.lean' -o -name '*.jl' \) -exec awk -v names="(${names// /|})" '
  BEGIN {
    literal = "\"((Base|Main)\\.)?#?" names "(\"|\\()"
    qualified = "(^|[^[:alnum:]_])(Base|Main)\\." names "([^[:alnum:]_!]|$)"
    symbol = "(^|[^[:alnum:]_]):\\(?" names "([^[:alnum:]_!]|$)"
    identity = "([!=]==?[[:space:]]*|typeof\\()" names "([^[:alnum:]_!(]|$)"
    leanName = "(==|!=|=>|\\|)[[:space:]]*`" names "([^[:alnum:]_!`]|$)"
  }
  /^[[:space:]]*(--|# )/ { next }
  /typeError w "Vararg"/ { sub(/ "count"$/, "") }
  FILENAME ~ /ViewSyntax\.lean$/ { sub(/\| "any" =>/, "") }
  FILENAME ~ /views\.jl$/ { sub(/kind="any"/, "") }
  FILENAME ~ /translate\.jl$/ { sub(/:any => Any,/, "") }
  $0 ~ literal || $0 ~ qualified || (FILENAME ~ /\.jl$/ ? $0 ~ symbol || $0 ~ identity : $0 ~ leanName) {
    print FILENAME ":" FNR ":" $0; found = 1
  }
  END { exit found }
' {} + || fail 'check for special treatment of Julia methods by name'

cd tests/import/modular
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: |can return `undefined`' "$work/build.log"
grep -A1 'counterexample: ' "$work/build.log" | tee "$work/refuted"
[ "$(grep -c 'counterexample: ' "$work/build.log")" = 12 ] || fail 'twelve false laws must be refuted'
# `step_place`: a step of the interpreter is the same wherever the objects lie in memory.
laws='J2L.Import.step_place total_eq_sum sorted_in_order sorted_from_41'
for f in $core; do
  grep -Eq "^[[:space:]]*$f\\(" "$work/refuted" || fail "missing counterexample for $f"
  if [ "$f" != total ]; then laws+=" ${f%!}_law"; fi
  laws+=" ${f%!}_false"
done
for f in order! peaks running histogram; do
  grep -Eq "^[[:space:]]*$f\\(" "$work/refuted" || fail "missing counterexample for $f"
  laws+=" ${f%!}_law ${f%!}_false"
done

# Keep the names Lean assigned, including a possible Julia namespace for a name Lean already uses.
methods=$(sed -nE 's/.* imported (.*); compared with Julia on .*/\1/p' "$work/build.log" | tr -d ',' | tr ' ' '\n' | sort -u)
{
  echo 'import Laws'
  echo 'import EverydayLaws'
  for f in $methods; do printf '#print %s\n#check @%s.agrees\n#print axioms %s.agrees\n' "$f" "$f" "$f"; done
  for law in $laws; do echo "#print axioms $law"; done
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
sed -E 's/[«»]//g' "$work/checked.log" > "$work/plain.log"
for n in $(printf '%s.agrees ' $methods) $laws; do
  grep -F "'${n//[«»]/}' " "$work/plain.log" |
    grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || fail "axioms of $n"
done

# Check both the import warnings and the printed definitions and agreement hypotheses.
sed -nE 's/.*`([^`]+)` can return `undefined`.*/\1/p' "$work/build.log" | sed -E 's/[«»]//g' > "$work/undefined"
awk -F"'" '
  /\.undefined/ { undef = 1 }
  /J2L\.Agrees/ { agrees = 1 }
  $2 ~ /\.agrees$/ && /axioms/ {
    sub(/\.agrees$/, "", $2)
    if (undef) print $2
    if ((" " core " ") ~ (" " $2 " ") && !agrees) exit 1
    undef = agrees = 0
  }
' core="$core" "$work/plain.log" >> "$work/undefined" || fail 'missing J2L.Agrees in a core theorem'
printf '%s\n' $methods | sed -E 's/[«»]//g' > "$work/imported"
for f in $core; do
  grep -Fxq "$f" "$work/imported" || fail "$f not imported"
  if [ "$f" = sorted ]; then
    grep -Fq '`sorted` can return `undefined`' "$work/build.log" || fail 'missing warning about long vectors'
  elif grep -Fxq "$f" "$work/undefined"; then fail "$f can return undefined"; fi
done
imported=0; defined=0
for f in $everyday; do
  name=$(grep -Ex "(Julia\.)?$f" "$work/imported") || continue
  ((imported+=1))
  if ! grep -Fxq "$name" "$work/undefined"; then ((defined+=1)); fi
done
echo "everyday: $imported of 30 imported, $defined without undefined"
[ "$imported" -ge 26 ] && [ "$defined" -ge 22 ] || fail 'everyday coverage'
echo "all checks passed in ${SECONDS} s"
