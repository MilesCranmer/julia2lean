#!/usr/bin/env bash
# Usage: tests/import/types/accept.sh
# Methods whose arguments and results have types of a program or of Base are imported without a Lean type from the
# user. For each kind of type, one law is proved and `refute` breaks a false one.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/types"
log=$work/build.log
fail() { cat "$log"; echo "FAIL  $1"; exit 1; }
shows() { grep -Fq -- "$1" "$log" || fail "$2"; }

SECONDS=0
lake build > "$log" 2>&1 || fail 'the laws hold and the false ones are refuted'
echo "first build: $SECONDS s"
points='getx shift make double flag raise nested nest'
kinds='area grow border width.«Box{Int64}» width.«Box{Float64}» conjugate negate span turned named chosen swap isletter_ nothing_at turn orzero half measure.Circle measure.Square total twice.Int64 twice.Float64 clampto clampto_with count bump! reset! take! Line_call origin last_of.Int64 last_of.Int64_Int64 last_of.Int64_Int64_Int64 inner'
shows "imported ${points// /, }; compared with Julia on " 'every function of points.jl is imported'
shows "imported ${kinds// /, }; compared with Julia on " 'every function of kinds.jl is imported'
odd='plain steady count_of clash.A_B clash.«A, B» clash.Int64_Int64 add_one.Int64 add_one.Float64 add_one_with.Int64_Int64 add_one_with.Float64_Float64 unnamed unnamed_with both_made dotted quotes dollar opening noted «m>>1» «m\n2» lists Inner.sized Inner.sized! Inner.sized_with Inner.sized_with! first_.Bool first_.Int64 second.Bool second.Int64 third.Bool third.Int64'
shows "imported $(sed 's/ /, /g; s/«A,, B»/«A, B»/' <<< "$odd"); compared with Julia on " 'every function of odd.jl with a Lean type is imported'
odd=${odd/ clash.«A, B»/}
for f in number unlisted; do grep -q "$f(.*not imported: the \`instances\` of" "$log" || fail "$f is refused with a reason"; done
if grep 'not imported' "$log" | grep -v 'Odd.lean.*\(number\|unlisted\|instances\)('; then fail 'nothing else is refused'; fi
echo 'ok    imported without a type from the user'

false_laws=$(cat PointLaws.lean KindLaws.lean OddLaws.lean | grep -c '_false : ¬∀')
[ "$(grep -c 'counterexample: ' "$log")" = "$false_laws" ] || fail 'every false law has a counterexample'
for line in 'counterexample: p = Point{2, Float64}(Val{2}(), ' 'counterexample: p = Point{:a, Int64}(Val{:a}(), ' \
    'counterexample: p = Point{true, Bool}(Val{true}(), ' \
    'counterexample: p = Point{(1, 2), Point{2, Float64}}(Val{(1, 2)}(), Point{2, Float64}(Val{2}(), ' \
    'counterexample: r = Rect(' 'counterexample: f = Frame(Rect(' 'counterexample: b = Box{Int64}(' 'counterexample: z = Complex{Int64}(' \
    'counterexample: q = Rational{Int64}(' 'counterexample: r = UnitRange{Int64}(' 'counterexample: p = Pair{Int64, Float64}(' \
    'counterexample: p = (x = ' 'counterexample: t = (' "counterexample: c = 'a'" "isletter_('a') = true" 'counterexample: c = red' \
    'turn(green) = blue' 'counterexample: x = 0'  'orzero(0) = 0' 'half(0) = 0' 'counterexample: a = ' 'total(a) = -' 'twice(1.0) = 2.0' \
    'bump!(c) = Counter(-9223372036854775808); c is then Counter(-9223372036854775808)' '; c is then Counter(0)' 'origin(Rect, 1) = Rect(1, 0)' 't = (0, (false, 0))' 'counterexample: r = Reading(1, false)' 'counterexample: a = Julia.List(1), b = List(0)'; do
  shows "$line" "refute shows: $line"
done
shows 'Rational{Int64}(0, 0) throws Core.ArgumentError, so Julia code may never have this value' 'refute names a value that a constructor refuses'
echo "ok    $false_laws false laws are refuted, with values as Julia writes them"

theorems=$(sed -nE 's/^theorem ([a-z_!]+).*/\1/p' PointLaws.lean KindLaws.lean OddLaws.lean)
{
  printf '%s\n' 'import PointLaws' 'import KindLaws' 'import OddLaws' 'open Lean Elab Command'
  for f in $points $kinds $odd; do
    echo "#print $f"
    echo "run_cmd do let used := (← getConstInfo \`$f.agrees).type.getUsedConstants; unless used.contains \`$f && (used.contains \`\`J2L.Agrees || used.contains \`\`J2L.AgreesIn) do throwError \"the theorem is not about the interpreter\""
  done
} > Print.lean
log=$work/print.log
lake env lean Print.lean > "$log" 2>&1 || fail 'the theorems are about the interpreter'
if grep -Eq 'J2L|BitVec|toNat|JType|Val\.|Heap|World' "$log"; then fail 'the printed functions show no type of the interpreter'; fi
shows 'fun p => { t := { }, x := 2 * p.x }' 'double reads like Julia'
echo 'ok    readable functions'

{ printf '%s\n' 'import PointLaws' 'import KindLaws' 'import OddLaws'
  for f in $points $kinds $odd; do echo "#print axioms $f.agrees"; done
  for law in $theorems; do echo "#print axioms $law"; done; } > Axioms.lean
log=$work/axioms.log
lake env lean Axioms.lean > "$log" 2>&1 || fail 'every theorem exists'
if tr '\n' ' ' < "$log" | sed -E "s/' (depends on axioms|does not depend)/\n&/g" | grep 'depends on axioms' | sed -E 's/\].*//; s/propext|Classical\.choice|Quot\.sound//g' |
  grep -Eq '\[[^]]*[A-Za-z]'; then fail 'only the standard axioms'; fi
echo 'ok    standard axioms'

cat > Reported.lean <<'EOF'
import Points
import Kinds
example (p : «Point{:a, Int64}») (h : p.x < 5) : (double p).x < 10 := by refute
example (c : Color) : turn (turn (turn c)) = c := by refute
example (p : «Point{:a, Int64}») : double p = ⟨p.t, p.x + p.x⟩ := by refute
EOF
log=$work/reported.log
if lake env lean Reported.lean > "$log" 2>&1; then fail 'refute never proves a law'; fi
shows 'this law is false: p = Point{:a, Int64}(Val{:a}(), -' 'refute reports a value for a law about variables'
[ "$(grep -c 'small and extreme values satisfy this law' "$log")" = 2 ] || fail 'refute finds nothing against a true law'
echo 'ok    refute only reports false laws'

# FUNCTION, the numbers of its argument, and what Julia is said to return.
compare() {
  printf '[{"arguments":["%s"],"result":"%s","nanoseconds":1}]\n' "$2" "$3" > samples.json
  printf 'import Points\nimport Kinds\njulia_compare %s "samples.json"\n' "$1" > Compare.lean
  log=$work/compare.log; lake env lean "$PWD/Compare.lean" > "$log" 2>&1
}
compare double 3 'Point{:a, Int64}(Val{:a}(), 6)' || fail 'the result of a struct agrees'
if compare double 3 'Point{:a, Int64}(Val{:a}(), 7)'; then fail 'a wrong field is found'; fi
compare total 1,3 10 || fail 'a value of an abstract type agrees'
if compare total 0,3 10; then fail 'a wrong subtype is found'; fi
echo 'ok    a wrong result is found'
echo ACCEPTED
