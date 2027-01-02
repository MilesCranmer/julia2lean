#!/usr/bin/env bash
# Usage: tests/import/accept.sh
# The definition of done for `import_julia`. Copies the repository to a temporary folder,
# uses tests/import as a user's own project, and checks what the user would see. Needs
# Lean and Julia 1.13.3 (set JULIA to use one other than `julia +1.13.3`). Exits 0 only
# when every check passes.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
failures=0
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; failures=$((failures + 1)); }
check() { if eval "$2"; then ok "$1"; else bad "$1"; fi; }
fresh() { # a new copy of the repository without any build output, as a user would get it
  rm -rf "$work/$1"; mkdir -p "$work/$1"
  tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
    --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work/$1"
  cd "$work/$1/tests/import"
}
functions="clampadd midpoint avg signword absdiff isneg bothneg clampdiv trydiv sumto sumrange sum4 gcd2 collatz pairsum pick double.Int8 double.Int64"

fresh main
SECONDS=0
lake build Laws Statements > "$work/build.log" 2>&1; status=$?
echo "first build: ${SECONDS} s"
check "every law in Statements.lean is proved" "[ $status = 0 ]"
[ $status = 0 ] || { tail -60 "$work/build.log"; exit 1; }
check "no proof is left out" "! grep -q -w sorry '$work/build.log' Laws.lean"

{ echo "import Laws"; for f in $functions; do echo "#print axioms $f.agrees"; done
  for t in cap avg_exact absdiff_exact sumrange_sum sumto_forever midpoint_overflows; do echo "#print axioms $t"; done; } > "$work/Axioms.lean"
lake env lean "$work/Axioms.lean" > "$work/axioms.log" 2>&1
for f in $functions; do
  check "$f.agrees uses only Lean's three standard axioms" \
    "grep -E \"^'$f.agrees' (does not depend|depends)\" '$work/axioms.log' | sed -E 's/propext|Classical.choice|Quot.sound//g' | grep -q -v -E '[A-Za-z_]+\.[a-z_]*ax|sorryAx|native' && grep -q \"^'$f.agrees'\" '$work/axioms.log'"
done

# `f.agrees` must be about the interpreter, not about the readable function alone.
{ echo "import Laws"; echo "open Lean Elab Command"
  echo "partial def reach (env : Environment) (n : Name) (depth : Nat) : Bool := n == \`\`J2L.callInWith || (depth > 0 && (((env.find? n).bind (·.value?)).map fun v => v.getUsedConstants.any (reach env · (depth - 1))).getD false)"
  for f in $functions; do echo "run_cmd do let env ← getEnv; match env.find? \`$f.agrees with | none => throwError \"missing $f.agrees\" | some c => let used := c.type.getUsedConstants; unless used.contains \`$f && used.any (reach env · 3) do throwError \"$f.agrees does not relate $f to J2L.callInWith\""; done
  echo 'theorem replayClampadd (a b : Int8) : type_of% (J2L.Agrees.callIn (clampadd.agrees a b)) := J2L.Agrees.callIn (clampadd.agrees a b)'
  echo '#print axioms replayClampadd'
} > "$work/About.lean"
check "every agrees theorem relates its function to the interpreter" "lake env lean '$work/About.lean' > '$work/about.log' 2>&1"
check "agreement covers replay with only Lean's three standard axioms" \
  "grep -Eq \"^'replayClampadd' (does not depend on any axioms|depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\])\$\" '$work/about.log'"
[ -s "$work/about.log" ] && head -5 "$work/about.log"

{ echo "import Laws"; for f in $functions; do echo "#print $f"; done; } > "$work/Print.lean"
lake env lean "$work/Print.lean" > "$work/print.log" 2>&1
cat "$work/print.log"
check "printed functions hide the interpreter's encoding" "! grep -q -E 'BitVec|toNat|JType|Val\b|ofNat|error' '$work/print.log'"

SECONDS=0; lake build Laws Statements > "$work/again.log" 2>&1
check "building again without changes takes under 15 s (${SECONDS} s)" "[ $SECONDS -lt 15 ]"
SECONDS=0; lake env lean Laws.lean > "$work/open.log" 2>&1
check "reopening the file takes under 60 s (${SECONDS} s)" "[ $SECONDS -lt 60 ]"

# A counterexample names a call; real Julia must give the value it shows.
line=$(cat "$work/build.log" "$work/open.log" | grep -m1 -o -E 'midpoint\([^)]*\) = -?[0-9]+')
call=${line% = *}; shown=${line##* = }
real=$($JULIA --startup-file=no -e "include(\"numbers.jl\"); print($call)" 2>/dev/null)
check "the counterexample '$line' is what Julia returns ($real)" "[ -n '$shown' ] && [ '$shown' = '$real' ]"

# Changing the Julia file alone must recheck the laws.
sed -i.bak 's/^avg(.*/avg(a::Int, b::Int) = (a + b) >> 1/' numbers.jl
lake build Laws > "$work/stale.log" 2>&1; status=$?
check "breaking avg in Julia breaks avg_exact in Lean" "[ $status != 0 ] && grep -q 'Laws.lean' '$work/stale.log'"
mv numbers.jl.bak numbers.jl
lake build Laws Statements > "$work/restored.log" 2>&1
check "restoring avg makes the laws pass again" "[ $? = 0 ]"

# Methods that cannot be imported are refused by name, and leave nothing behind.
{ echo "import Julia2Lean"; echo 'import_julia "refusals.jl"'; for f in good anything.Int64 anything.Float64 ornothing; do echo "#check @$f"; echo "#print axioms $f.agrees"; done
  echo 'example : ∀ x : Int64, anything.Int64 x = x := fun _ => rfl'
  echo 'example : ornothing 3 = .some 3 ∧ ornothing (-3) = .nothing := by decide'
  echo 'example : contents.«Base.RefValue{Int64}» ⟨3⟩ = 3 := by decide'
  echo '#print axioms contents.«Base.RefValue{Int64}».agrees'
  for f in printed total entries either exact; do echo "#check $f"; done; } > Refusals.lean
SECONDS=0; timeout 900 lake env lean Refusals.lean > "$work/refusals.log" 2>&1; status=$?
grep -E 'printed|total|anything|ornothing|contents|entries|either|exact|good' "$work/refusals.log" | head -30
check "refusals finish in time (${SECONDS} s)" "[ $status != 124 ]"
for f in good:Int64 anything.Int64:Int64 anything.Float64:Float ornothing:Maybe; do
  check "${f%:*} is imported" "grep -q -E '^@?${f%:*} .*${f#*:}' '$work/refusals.log'"
  check "${f%:*}.agrees uses only Lean's three standard axioms" \
    "grep -E \"^'${f%:*}.agrees' (does not depend|depends)\" '$work/refusals.log' | sed -E 's/propext|Classical.choice|Quot.sound//g' | grep -q -v -E 'Ax|sorry|native'"
done
check "contents is imported" "grep -q -F 'contents.«Base.RefValue{Int64}», contents.«Base.RefValue{Float64}»' '$work/refusals.log'"
check "contents uses only Lean's three standard axioms" \
  "grep -F \"'contents.«Base.RefValue{Int64}».agrees' depends\" '$work/refusals.log' | sed -E 's/propext|Classical.choice|Quot.sound//g' | grep -q -v -E 'Ax|sorry|native'"
check "laws about the imported ones hold" "[ \$(grep -c 'Refusals.lean:[0-9:]* error' '$work/refusals.log') = \$(grep -c 'Unknown \(identifier\|constant\)' '$work/refusals.log') ]"
for f in printed total entries either exact; do
  check "$f is refused with a reason" "grep -q -E \"$f.*(not imported|cannot be imported)\" '$work/refusals.log'"
  check "$f leaves nothing behind" "! grep -q -E '^$f .* : ' '$work/refusals.log'"
done

# If the generated Lean says something other than Julia does, the import must fail. This
# stand-in for `julia` turns every integer addition in the files it generates into a subtraction.
fresh sabotage
cat > "$work/saboteur" <<EOF
#!/usr/bin/env bash
marker=\$(mktemp); $JULIA "\$@"; status=\$?
find "$work/sabotage" -name '*.lean' -newer "\$marker" -exec sed -i 's/add_int/sub_int/g' {} +
rm -f "\$marker"; exit \$status
EOF
chmod +x "$work/saboteur"
JULIA="$work/saboteur" lake build Laws > "$work/sabotage.log" 2>&1; status=$?
check "a wrong translation is refused" "[ $status != 0 ] && grep -q -i 'disagrees with Julia' '$work/sabotage.log'"

echo; [ $failures = 0 ] && echo "ACCEPTED" || { echo "$failures check(s) failed"; exit 1; }
