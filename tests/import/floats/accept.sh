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
grep -Fxq 'fun x => 0.1 * x + 0.9' "$work/build.log"
grep -Fxq 'fun x => if x < 25e-8 then 1e300 else -0.75' "$work/build.log"
if grep -q 'ofBits [0-9]' "$work/build.log"; then exit 1; fi
[ "$(grep -c 'counterexample:' "$work/build.log")" = 5 ]
for f in plus minus_self square cancel square32; do
  grep -q "^$f(.*) = " "$work/build.log"
done
if grep -Eq 'computed in Lean|could not run|uses .sorry.|\(kernel\)|application type mismatch' "$work/build.log"; then exit 1; fi
for f in large_log large_exp large_sin large_power; do
  grep -Eq "$f\(.*not imported: .*(more than 20 seconds|more than 4 GB|representation of an argument|too many values|does not model|cannot be translated|loop)|(imported |, )$f(,|;)" "$work/build.log"
done
for f in norm2 mixed_simd struct_simd array_sum; do
  grep -Eq "$f\\(.*not imported: .*@simd.*order.*loop" "$work/build.log"
done
for f in unchecked unchecked_unsigned unchecked_constant unchecked_alias unchecked_helper \
         unchecked_noinline unchecked_splat unchecked_opaque unchecked_union unchecked_invoke partial_guard wrong_bound; do
  grep -Eq "$f\\(.*not imported: .*unsafe_trunc.*range.*trunc\\(" "$work/build.log"
done
for f in bit_sign copy_sign raw_bits computed_sign; do
  grep -Eq "$f\\(.*not imported: .*sign or payload of a NaN.*isnan" "$work/build.log"
done
lake build StructLaws > "$work/structs.log" 2>&1 || { tail -120 "$work/structs.log"; exit 1; }
grep -E 'imported |not imported|counterexample:' "$work/structs.log"
grep -Eq "same_spot\\(.*not imported: .*two floats bit by bit.*Define .Base.:\\(==\\)\\(a::Spot, b::Spot\\) = a.x == b.x && a.y == b.y" "$work/structs.log"
grep -Eq "same_bits\\(.*not imported: .*two floats bit by bit.*in the place of .===" "$work/structs.log"
grep -Eq "at_nan\\(.*not imported: .*NaN" "$work/structs.log"
[ "$(grep -c 'not imported: ' "$work/structs.log")" = 3 ]
[ "$(grep -c 'counterexample:' "$work/structs.log")" = 1 ]
{
  echo 'import StructLaws'
  for f in at_origin not_origin at_minus_zero equal_spot sum_zero moved_home is_one is_standard same_place at_centre sorted ends clamped signed equal before; do
    echo "#print $f"
    echo "#print axioms $f.agrees"
  done
  for law in at_origin_iff not_origin_eq never_home no_nan_at_origin; do echo "#print axioms $law"; done
} > "$work/CheckStructs.lean"
lake env lean "$work/CheckStructs.lean" > "$work/checkedstructs.log" 2>&1 || { cat "$work/checkedstructs.log"; exit 1; }
cat "$work/checkedstructs.log"
if grep -E 'BitVec|toNat|sorryAx|native_decide' "$work/checkedstructs.log"; then exit 1; fi
if grep 'depends on axioms' "$work/checkedstructs.log" | grep -Ev "\\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$"; then exit 1; fi
[ "$(grep -Ec "depends on axioms|does not depend on any axioms" "$work/checkedstructs.log")" = 20 ]
# Each run of an operation chooses its NaN, so two runs on the same numbers can give different bits.
lake build NaNLaws > "$work/nans.log" 2>&1 || { tail -120 "$work/nans.log"; exit 1; }
grep -E 'imported |not imported' "$work/nans.log"
for f in same_add same_mul same_add_bits same_mul_bits; do
  grep -Eq "$f\\(.*not imported: .*NaN" "$work/nans.log"
done
[ "$(grep -c 'not imported: ' "$work/nans.log")" = 4 ]
{
  echo 'import NaNLaws'
  for f in isnan_commutes total_equal total_equal.step; do echo "#print $f"; done
  for theorem in isnan_commutes.agrees total_equal.agrees isnan_commutes_always; do echo "#print axioms $theorem"; done
} > "$work/CheckNaNs.lean"
lake env lean "$work/CheckNaNs.lean" > "$work/checkednans.log" 2>&1 || { cat "$work/checkednans.log"; exit 1; }
cat "$work/checkednans.log"
if grep -E 'BitVec|nans|sorryAx|native_decide' "$work/checkednans.log"; then exit 1; fi
[ "$(grep -Ec "depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$|does not depend on any axioms" "$work/checkednans.log")" = 3 ]
lake build ConversionLaws > "$work/conversions.log" 2>&1 || { tail -120 "$work/conversions.log"; exit 1; }
grep -E 'imported |not imported' "$work/conversions.log"
for f in open_i32 limit_i32 under_i32 limit_u32 under_u32 limit_i64 number_i32 open_bool limit_bool signed_bool byte_bool; do
  grep -Eq "$f\\(.*not imported: .*unsafe_trunc.*outside the integer range" "$work/conversions.log"
done
[ "$(grep -c 'not imported: ' "$work/conversions.log")" = 11 ]
{
  echo 'import ConversionLaws'
  for f in truncated rounded floored raised channel between exact_i32 exact_u32 exact_i64 wide_limit converted_limit quarter at_half never_a_number bit_u bit_s bit_f; do
    echo "#print $f"
    echo "#print axioms $f.agrees"
  done
  for law in truncated_nan exact_nan exact_outside bit_outside quarter_eq at_half_eq wide_limit_eq; do echo "#print axioms $law"; done
} > "$work/CheckConversions.lean"
lake env lean "$work/CheckConversions.lean" > "$work/checkedconversions.log" 2>&1 || { cat "$work/checkedconversions.log"; exit 1; }
cat "$work/checkedconversions.log"
if grep -E 'BitVec|sorryAx|native_decide' "$work/checkedconversions.log"; then exit 1; fi
if grep 'depends on axioms' "$work/checkedconversions.log" | grep -Ev "\\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$"; then exit 1; fi
[ "$(grep -Ec "depends on axioms|does not depend on any axioms" "$work/checkedconversions.log")" = 24 ]
methods='square square32 relu safe_sqrt clip average from_int round_down harmonic plus minus_self cancel magnitude smallest largest not_number finite_number unit_sign to_int negated to_single single_root guarded_sign guarded_copy guarded_bits guarded_difference'
laws='relu_nonnegative relu_nan plus_commutes plus_not_associative self_subtraction square_bound cancellation square32_bound'
{
  echo 'import FloatLaws'
  echo 'open Lean Elab Command'
  echo 'partial def reachesCall (env : Environment) (n : Name) (depth : Nat) : Bool := n == ``J2L.callInWith || (depth > 0 && (((env.find? n).bind (·.value?)).map fun v => v.getUsedConstants.any (reachesCall env · (depth - 1))).getD false)'
  for f in $methods; do
    echo "run_cmd do let env ← getEnv; match env.find? \`$f.agrees with | none => throwError \"missing $f.agrees\" | some c => let used := c.type.getUsedConstants; unless used.contains \`$f && used.any (reachesCall env · 3) do throwError \"$f.agrees does not relate $f to J2L.callInWith\""
    echo "#print $f"
    echo "#print axioms $f.agrees"
    echo "#print axioms $f.agreesWithNaNs"
    echo "run_cmd do let c ← getConstInfo \`$f.agreesWithNaNs; unless c.type.getUsedConstants.contains \`\`J2L.AgreesWith && c.type.getUsedConstants.contains \`\`J2L.Import.withChoices do throwError \"missing choice theorem for $f\""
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
