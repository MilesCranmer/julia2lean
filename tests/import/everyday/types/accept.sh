#!/usr/bin/env bash
# Usage: tests/import/everyday/types/accept.sh
# Methods on the types of a program, as people write them: what is imported, what is refused, and laws.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/everyday/types"
SECONDS=0
lake build > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported ' "$work/build.log"
grep -E 'not imported: ' "$work/build.log"

refused() { grep -Eq "$1\\(.*not imported: .*$2" "$work/build.log" || { echo "FAIL: $1 is not refused because of '$2'"; exit 1; }; }
refused printed 'message of an error'
refused sametext 'message of an error'
for f in message_length has_message outer_message; do refused $f 'message of an error'; done
refused complain 'turns a value into text'
refused twice 'takes a function as an argument'
refused initial '.'
refused same_tag 'Only a comparison with a fixed symbol'
refused codepoint_ 'single bits of a number'
if grep -q NaN "$work/build.log"; then echo "FAIL: a refusal of a method without floats blames a NaN"; exit 1; fi
if grep -Eq 'BitVec|toBitVec|\.bits' "$work/build.log"; then echo "FAIL: a message shows a term of the interpreter"; exit 1; fi
# `drawn` throws in Julia. It may be refused, or imported with that exception.
grep -Eq 'drawn\(.*not imported' "$work/build.log" || drawn='example : drawn 3 = .error .MethodError := by decide'
said() { grep -Fq "$1" "$work/build.log" || { echo "FAIL: the import does not say '$1'"; exit 1; }; }
said 'the type `List` is `Julia.List` in Lean'
said 'the type `Card` is `Julia.Card` in Lean'
said 'the type `Card` is `Julia2.Card` in Lean'
if grep -E 'scaled\(.*not imported' "$work/build.log"; then echo "FAIL: scaled is reported, but scaled_with takes its keyword"; exit 1; fi

methods='zero Line_call unwrap.«Box{Int64}» unwrap.«Box{Float64}» largest.Int64_Int64 largest.Int64_Int64_Int64 single swap taxed rename
  is_called sign_of next_card days odd_only doubled digit scaled_with caught tilt tilt! tilt_with tilt_with! kind.«Sized{Int32(1)}» kind.«Sized{1}» kind.«Sized{-1}»
  cheaper flip_card suit_of nameless bytes_left'
laws='zero_eq line_at_zero unwrap_eq largest_ge single_eq swap_eq no_tax_on_food tax_on_books taxed_rename is_called_name next_card_ok
  no_card_after_ace days_throws odd_only_throws caught_seven doubled_eq tilt_by kinds taxed_cheaper flip_card_twice suit_of_card absent_symbol nameless_empty bytes_left_eq'
{
  echo 'import TypeLaws'
  for f in $methods; do echo "#print $f"; echo "#print axioms $f.agrees"; done
  # Only the theorem about a method with a message says that the text can be any.
  echo '#check @next_card.agrees'
  echo '#check @taxed.agrees'
  for law in $laws; do echo "#print axioms $law"; done
  echo "${drawn:-}"
} > Check.lean
lake env lean Check.lean > "$work/checked.log" 2>&1 || { cat "$work/checked.log"; exit 1; }
cat "$work/checked.log"
if grep -E 'sorryAx' "$work/checked.log"; then exit 1; fi
for f in $methods; do
  grep -F "'$f.agrees' " "$work/checked.log" | grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" ||
    { echo "FAIL: axioms of $f.agrees"; exit 1; }
done
for law in $laws; do grep -Fq "'$law' " "$work/checked.log" || { echo "FAIL: $law"; exit 1; }; done
text=$(tr '\n' ' ' < "$work/checked.log")
[[ $text =~ next_card\.agrees\ :\ ∀\ \(text\ .*\.printing\ text ]] || { echo "FAIL: next_card.agrees does not show the choice of the text"; exit 1; }
[[ ! ${text#*taxed.agrees :} =~ ^[^:]*printing ]] || { echo "FAIL: taxed.agrees has a choice of a text"; exit 1; }
echo "all checks passed in ${SECONDS} s"
