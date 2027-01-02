#!/usr/bin/env bash
# Usage: tests/import/everyday/edges.sh
# Which code makes `import_julia` refuse a method, what a method may return, and what the messages say.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/everyday/edges"
log=$work/build.log
SECONDS=0
lake build > "$log" 2>&1 || { tail -100 "$log"; exit 1; }
echo "first build: $SECONDS s"

fail() { grep -E 'imported' "$log"; echo "FAIL  $1"; exit 1; }
imported() { for f in "$@"; do grep -Eq "(imported |, )$f(,|;)" "$log" || fail "$f is imported"; done; }
refused() { grep -Eq "^warning: .*[: ]$1\(.*not imported: .*$2" "$log" || fail "$1 is refused with: $2"; }

partial() {
  imported "$1"
  grep -F -A1 "\`$1\` can return \`undefined\`" "$log" | grep -Eq "$2" || fail "$1 warns about: $2"
}

for f in simd_first simd_second hidden_simd; do partial $f '@simd in simd_sum'; done
refused hidden_trunc 'unsafe_trunc in convert_by_bits'
for f in threads_first threads_second; do partial $f 'nthreads'; done
for f in trunc_first trunc_second; do refused $f "unsafe_trunc in $f"; done
refused hands_over 'hands unsafe_trunc to another function'
refused hides 'unsafe_trunc in calls'
refused prints_pair 'text that is not a number, a character, a string or a symbol.*leave that value out'
imported prints_number
imported simd_int only_message never_message uses_old
if find .lake/build/lib/lean -name 'Method[0-9]*.olean' | xargs grep -l 'trunc_first\|trunc_second\|hidden_trunc' 2>/dev/null | grep -q .; then
  fail 'a refused method leaves no compiled module'; fi
echo 'ok    only code that runs counts'

for f in never_written unset_field unset_part undef_string; do
  refused $f 'reads memory before anything is written there'; done
partial rarely_written 'reads memory before anything is written there'
for f in skipped_array skipped_tuple caught_index skipped_argument; do partial $f 'out of range inside `@inbounds`'; done
for f in either_answer counted_checks loops_in_check stores_answer; do refused $f 'depends on whether Julia checks bounds'; done
partial unchecked_field 'getfield past the last field'
refused holds_trunc "inference does not know.*unsafe_trunc"
refused later_defined 'tests whether a global variable has a value'
partial tests_later 'tests whether a global variable has a value'
refused sets_global 'sets a global variable'
imported set_field filled copied checked_index checks_argument always_defined one_byte nested_nan asks_for
echo 'ok    what Julia leaves open is refused'

imported parity direction sum_and_difference labelled half_and_sign forget checked_pair \
  ones_in leading trailing swapped power_of_two percent from_zeros code_unit squares \
  picks_type picks_between picks_together picks_same runs_newer union_below invokes names_type same_object redefined ring
imported right_nested or_nothing
for f in right_type or_type; do refused $f 'has no Lean type'; done
standard_axioms() { for f in "$@"; do
  grep -F "'$f.agrees' " "$log" | grep -Eq '(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$' || fail "axioms of $f.agrees"
done; }
standard_axioms parity labelled half_and_sign swapped right_nested or_nothing
if lake env lean Refuted.lean > "$work/refuted.log" 2>&1; then fail 'false laws are refuted'; fi
for line in 'parity\(-?[0-9]+\) = "even"' 'direction\(-?[0-9]+\) = Symbol\("down"\)' \
    'sum_and_difference\(.*\) = \(-?[0-9]+, 7\)' 'labelled\([0-9]+\) = \("big \\x24 \\xc3\\xa9", [0-9]+, nothing\)'; do
  grep -Eq "$line" "$work/refuted.log" || { cat "$work/refuted.log"; fail "Julia confirms $line"; }
done
echo 'ok    bit functions, tuples, nothing, strings and symbols'

imported closure hundred norm1 double.Int64 double.Float64
standard_axioms norm1 double.Int64
refused width 'missing view for `Span`.*width_of\(lo::Int64, hi::Int64\) = width\(Span\(lo, hi\)\)'
refused total 'arrays with 3 dimensions are not supported yet'
refused bytes 'not a concrete type.*Write a method for one type'
refused big_sum 'BigInt.*GMP'
refused exponential 'an index.*too many values'
refused printed 'text'
refused spoil 'changes a table'
refused mine 'mutable global'
partial ambiguous 'several fit equally well.*MethodError'
if grep -E 'not imported' "$log" | grep -Eq 'constructor|Color|#'; then fail 'methods that nobody wrote are not listed'; fi
if grep 'not imported' "$log" | grep -q 'NaN'; then fail 'no message mentions NaN here'; fi
echo 'ok    messages'

# A method that needs many or large objects of the Julia session does not stop the others.
grep -Eq '(imported |, )described(,|;)|described\(.*not imported: ' "$log" || fail 'described is imported or refused'
imported mixed beside_described beside_tables
for f in weight power; do refused $f 'reads the global.*too large to export'; done
echo 'ok    large objects of the session'

if grep -q 'cannot load the native code' "$log"; then fail 'methods run in native code'; fi
echo 'plus(x::Int) = x + 1' > native.jl
printf '%s\n' 'import Julia2Lean' 'set_option julia.checkLakefile false' 'import_julia "native.jl"' \
  'example (x : Int64) : plus x = x + 1 := rfl' > Native.lean
for f in "$work"/.lake/build/lib/libjulia2lean_Julia2Lean.{so,dylib}; do if [ -e "$f" ]; then echo broken > "$f"; fi; done
lake env lean "$PWD/Native.lean" > "$work/native.log" 2>&1 || { cat "$work/native.log"; fail 'imports work without native code'; }
grep -q 'cannot load the native code' "$work/native.log" && grep -q 'imported plus' "$work/native.log" || { cat "$work/native.log"; fail 'missing native code is reported'; }
echo 'ok    imports work without native code'
