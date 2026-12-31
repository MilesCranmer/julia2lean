#!/usr/bin/env bash
# Usage: tests/import/muladd/accept.sh
# Functions that call `muladd` keep Julia's choice of rounding as an argument, and laws hold for every choice.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/muladd"
log=$work/build.log
fail() { cat "$log"; echo "FAIL  $1"; exit 1; }
shows() { grep -Fq -- "$1" "$log" || fail "$2"; }

lake build > "$log" 2>&1 || fail 'the laws hold'
methods='once once32 quadratic branch clash horner recurse unused integers'
shows "imported ${methods// /, }; compared with Julia on " 'every function is imported'
shows 'fun fused x y z => muladd (fused 0) x y z' 'the choice is an argument'
shows 'fun fused x => muladd (fused 1) x (muladd (fused 0) x 3.0 2.0) 1.0' 'each call has a choice of its own'
shows 'muladd (fused muladds) s x 1.0, muladds + 1)' 'each pass of a loop has a choice of its own'
echo 'ok    imported with a choice for each call'

[ "$(grep -c 'counterexample: every `muladd` rounds' "$log")" = 3 ] || fail 'refute finds both ways to break a law'
shows 'Julia may do that, although' 'refute says when Julia rounded in the other way'
echo 'ok    refuted for either rounding'

{ echo 'import Laws'
  for f in $methods; do echo "#print axioms $f.agrees"; echo "#print axioms $f.agreesWithNaNs"; done
  for f in once once32 quadratic branch clash horner recurse; do
    echo "run_cmd do let c ← Lean.getConstInfo \`$f.agrees; unless c.type.getUsedConstants.contains \`\`J2L.Config.fusing do throwError \"$f.agrees does not cover every choice\""
  done
  for f in unused integers; do
    echo "run_cmd do let c ← Lean.getConstInfo \`$f.agrees; unless c.type.getUsedConstants.contains \`\`J2L.Agrees do throwError \"$f.agrees has a choice\""
  done
  for law in quadratic_zero horner_none once_twice once_fma not_twice not_once not_once32; do echo "#print axioms $law"; done
} > Check.lean
log=$work/check.log
lake env lean Check.lean > "$log" 2>&1 || fail 'the theorems are about the interpreter with every choice'
if grep 'depends on axioms' "$log" | sed -E 's/propext|Classical\.choice|Quot\.sound//g' | grep -Eq "\[[^]]*[A-Za-z]"; then fail 'only the standard axioms'; fi
echo 'ok    standard axioms'

# 0.1 * 10 - 1 is 0 with two roundings and 2^-54 with one. Nothing else is right.
compare() { printf '[{"arguments":["%s","%s","%s"],"result":"%s","nanoseconds":1}]\n' \
    4591870180066957722 4621819117588971520 13830554455654793216 "$1" > samples.json
  printf 'import Functions\njulia_compare once "samples.json"\n' > Compare.lean; log=$work/compare.log; lake env lean "$PWD/Compare.lean" > "$log" 2>&1; }
compare 'reinterpret(Float64, UInt64(0))' || fail 'two roundings agree with Julia'
compare 'reinterpret(Float64, UInt64(4363988038922010624))' || fail 'one rounding agrees with Julia'
if compare 'reinterpret(Float64, UInt64(4363988038922010625))'; then fail 'a wrong result is found'; fi
shows 'no other rounding of its `muladd`s gives' 'the message names the choices'
echo 'ok    compared with Julia for every choice'
echo ACCEPTED
