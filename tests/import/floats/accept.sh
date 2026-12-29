#!/usr/bin/env bash
# Usage: tests/import/floats/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
export JULIA_CPU_THREADS=${JULIA_CPU_THREADS:-6}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/floats"
SECONDS=0
lake build FloatLaws Large Choices > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "first build: ${SECONDS} s"
lake env lean Inputs.lean
grep -E 'imported |not imported|counterexample:|^([a-z_]+\(|fun )' "$work/build.log"
grep -Eq 'imported square, .*; compared with Julia on [1-9][0-9]* calls' "$work/build.log"
grep -Fxq 'fun x => x * x + 1.0' "$work/build.log"
[ "$(grep -c 'counterexample:' "$work/build.log")" = 5 ]
for f in plus minus_self square cancel square32; do
  grep -q "^$f(.*) = " "$work/build.log"
done
if grep -Eq 'computed in Lean|could not run|uses .sorry.|\(kernel\)|application type mismatch' "$work/build.log"; then exit 1; fi
for f in large_log large_exp large_sin large_power; do
  grep -Eq "$f\(.*not imported: .*(muladd|more than 20 seconds|does not model|mutable global|cannot be translated)|(imported |, )$f(,|;)" "$work/build.log"
done
grep -Eq 'maybe_fused\(.*not imported: .*muladd.*round twice' "$work/build.log"
for f in norm2 mixed_simd array_sum; do
  grep -Eq "$f\\(.*not imported: .*@simd.*order.*loop" "$work/build.log"
done
for f in unchecked unchecked_unsigned unchecked_constant unchecked_alias unchecked_helper \
         unchecked_noinline unchecked_splat unchecked_opaque unchecked_union unchecked_invoke partial_guard wrong_bound; do
  grep -Eq "$f\\(.*not imported: .*unsafe_trunc.*range.*trunc\\(" "$work/build.log"
done
for f in bit_sign copy_sign raw_bits computed_sign; do
  grep -Eq "$f\\(.*not imported: .*sign or payload of a NaN.*isnan" "$work/build.log"
done
methods='square square32 relu safe_sqrt clip average from_int round_down harmonic plus minus_self cancel magnitude smallest largest not_number finite_number unit_sign to_int negated to_single single_root guarded_sign guarded_copy guarded_bits guarded_difference'
laws='relu_nonnegative relu_nan plus_commutes plus_not_associative self_subtraction square_bound cancellation square32_bound'
{
  echo 'import FloatLaws'
  echo 'open Lean Elab Command'
  echo 'partial def reachesCall (env : Environment) (n : Name) (depth : Nat) : Bool := n == ``J2L.callIn || (depth > 0 && (((env.find? n).bind (·.value?)).map fun v => v.getUsedConstants.any (reachesCall env · (depth - 1))).getD false)'
  for f in $methods; do
    echo "run_cmd do let env ← getEnv; match env.find? \`$f.agrees with | none => throwError \"missing $f.agrees\" | some c => let used := c.type.getUsedConstants; unless used.contains \`$f && used.any (reachesCall env · 2) do throwError \"$f.agrees does not relate $f to J2L.callIn\""
    echo "#print $f"
    echo "#print axioms $f.agrees"
    echo "#print axioms $f.agreesWithNaNs"
    echo "run_cmd do let c ← getConstInfo \`$f.agreesWithNaNs; unless c.type.getUsedConstants.contains \`\`J2L.AgreesWith && c.type.getUsedConstants.contains \`\`J2L.Import.withNaNs do throwError \"missing choice theorem for $f\""
    case "$f" in
      from_int|to_single|harmonic) ;;
      *) echo "run_cmd do let c ← getConstInfo \`$f.agrees; unless c.type.getUsedConstants.contains \`\`J2L.JuliaPrim.represents do throwError \"missing Julia inputs for $f\"" ;;
    esac
  done
  for law in $laws; do echo "#print axioms $law"; done
} > "$work/Check.lean"
lake env lean "$work/Check.lean" > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
if grep -E 'BitVec|toNat|JType|J2L.Import\.|sorryAx|native_decide' "$work/checked.log"; then exit 1; fi
for n in ${methods// /.agrees }.agrees ${methods// /.agreesWithNaNs }.agreesWithNaNs $laws; do
  grep -F "'$n' " "$work/checked.log" | grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$"
done
# The sign of a computed NaN is open. Negation and an unchanged zero are exact.
printf '%s\n' '[{"arguments":["9221120237041090560"],"result":"NaN:18444492273895866368","nanoseconds":1}]' > "$work/open.json"
printf '%s\n' '[{"arguments":["2143289344"],"result":"NaN32:2143289344","nanoseconds":1}]' > "$work/neg.json"
printf '%s\n' '[{"arguments":["9223372036854775808"],"result":"reinterpret(Float64, UInt64(0))","nanoseconds":1}]' > "$work/zero.json"
printf 'import FloatLaws\njulia_compare square "open.json"\n' > "$work/Open.lean"
lake env lean "$work/Open.lean"
for pair in 'negated neg' 'relu zero'; do
  read -r f file <<< "$pair"
  printf 'import FloatLaws\njulia_compare %s "%s.json"\n' "$f" "$file" > "$work/Wrong.lean"
  if lake env lean "$work/Wrong.lean" > "$work/wrong.log" 2>&1; then echo "accepted wrong bits for $f"; exit 1; fi
  grep -q 'disagrees with Julia' "$work/wrong.log" || { cat "$work/wrong.log"; exit 1; }
done
echo ACCEPTED
