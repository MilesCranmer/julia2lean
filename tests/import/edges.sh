#!/usr/bin/env bash
# Usage: tests/import/edges.sh. Runs in a fresh copy, including a private translator.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
failures=0
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; failures=$((failures + 1)); tail -12 "$2"; }
reject() {
  local name=$1 pattern=$2
  printf 'import Julia2Lean\nimport_julia "%s.jl"\n' "$name" > "$name.lean"
  if ! lake env lean "$name.lean" > "$name.log" 2>&1 && grep -Eq "$pattern" "$name.log"; then
    ok "$name is refused with a reason"
  else bad "$name should fail with $pattern" "$name.log"; fi
}

tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import"
cat > Place.jl <<'EOF'
const AT_BUILD = occursin(".lake", @__DIR__)
isbuild(x::Int64) = AT_BUILD ? x+1 : x
const N = sizeof(@__DIR__)
whereami(x::Int64) = x+N
const HERE = Base.source_path() == (@__FILE__) && basename(@__FILE__) == "Place.jl"
sourcefile(x::Int64) = HERE ? x : x+1
save(path) = open(path, "w") do io; write(io, "saved"); end
plusInt8(x::Int8, y::Int8) = x+y
somekey(x::Float64; y=3) = x+y
anykey(x::Float64; options...) = x+length(options)
EOF
size=$($JULIA --startup-file=no -e 'include("Place.jl"); print(whereami(0))')
cat > Place.lean <<EOF
import Julia2Lean
import_julia "Place.jl"
#guard isbuild 0 == 0
#guard sourcefile 0 == 0
#guard whereami 0 == $size
run_cmd IO.FS.writeFile "Place.jl" "error(\\"the original changed after import\\")"
example : ¬∀ x : Int64, whereami x = x := by refute
example : ∀ x : Float, somekey x = somekey_with x 3 := fun _ => rfl
example : ¬∀ x : Int8, (let y := plusInt8 x 1; y = x) := by refute
EOF
lake build Julia2Lean > build.log 2>&1 || { tail -20 build.log; exit 1; }
status=0; lake env lean Place.lean > Place.log 2>&1 || status=$?
if [ "$status" = 0 ] && grep -Fxq "whereami(0) = $size" Place.log && grep -Eq 'compared with Julia on [1-9]' Place.log; then
  ok 'translation, samples and refute use the original path; unused save is harmless'
else bad 'original source path and unused save' Place.log; fi
if grep -Fxq 'plusInt8(Int8(0), Int8(1)) = 1' Place.log; then ok 'refute reports a call inside let'
else bad 'Julia result inside let' Place.log; fi
if grep -Eq '(imported |, )somekey(,|;)' Place.log && grep -Eq '(imported |, )somekey_with(,|;)' Place.log; then
  ok 'a method with a keyword is imported with its default and as a function of the keyword'
else bad 'method with a keyword' Place.log; fi
if grep -Eq 'anykey.*Float64.*not imported' Place.log && ! grep -q 'is imported with' Place.log; then
  ok 'unsupported keyword method makes no promise'
else bad 'unsupported keyword method' Place.log; fi

echo 'const K=5' > values.jl
printf 'Base.include_string(@__MODULE__, read("%s/values.jl", String))\nusesK(x::Int64) = x+K\n' "$PWD" > Rule.jl
reject Rule 'Rule.jl:1.*include_string'
printf 'const N = parse(Int, get(ENV, "N", "1"))\nusesN(x::Int64) = x+N\n' > Env.jl
reject Env 'Env.jl:1.*ENV'
cat > Helper.jl <<EOF
function config()
    read("$PWD/values.jl", String)
end
getsize() = sizeof(config())
const K = getsize()
usesK(x::Int64) = x+K
EOF
reject Helper 'Helper.jl:2.*read'
printf 'const reader = Base.read\\nconst K = reader("values.jl", String)\\n' > AliasRead.jl
reject AliasRead 'AliasRead.jl:1.*read'
for call in 'evalfile("values.jl")' 'open("values.jl")' 'readdir()' 'run(`true`)' 'time()' 'rand()' 'gethostname()' 'homedir()'; do
  printf 'const K = %s\nplain(x::Int64) = x\n' "$call" > State.jl
  reject State "State.jl:1.*${call%%(*}"
done

echo 'max(a::Int64, b::Int64) = a > b ? a : b' > Clash.jl
printf 'import Julia2Lean\nimport_julia "Clash.jl"\nexample (a : Int64) : Julia.max a a = a := by simp [Julia.max]\n' > Clash.lean
if lake env lean Clash.lean > Clash.log 2>&1 && grep -q 'max(::Int64, ::Int64) is imported as `Julia.max`' Clash.log; then
  ok 'a name that Lean uses gets the namespace Julia'
else bad 'a name that Lean uses' Clash.log; fi
echo 'fine(x::Int64) = x+1' > One.jl
echo 'fine(x::Int64) = x+8' > Two.jl
printf 'import Julia2Lean\nimport_julia "One.jl"\nimport_julia "Two.jl"\n' > Both.lean
if ! lake env lean Both.lean > Both.log 2>&1 && grep -Eq 'fine.*One.jl' Both.log; then ok 'earlier Julia name is identified'
else bad 'duplicate Julia name' Both.log; fi

ln -s One.jl alias.jl
reject alias 'symbolic link|symlink'
cat > lakefile.toml <<'EOF'
name = "laws"
[[require]]
name = "julia2lean"
path = "../.."
[[input_file]]
name = "source"
path = "alias.jl"
[[lean_lib]]
name = "Laws"
needs = ["source"]
EOF
printf 'import Julia2Lean\nimport_julia "One.jl"\n#guard fine 0 == 1\n' > Laws.lean
if ! lake build Laws > Alias.log 2>&1 && grep -q 'does not know' Alias.log; then ok 'an alias cannot stand in for a tracked file'
else bad 'alias input' Alias.log; fi
mv lakefile.toml project.toml
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package laws
require julia2lean from "../.."
input_file source where
  path := "One.jl"
lean_lib Other where
  needs := #[source]
lean_lib Laws
EOF
if ! lake build Laws > Dsl.log 2>&1 && grep -q 'input_file' Dsl.log && grep -q 'needs' Dsl.log && grep -q 'set_option julia.checkLakefile false' Dsl.log; then
  ok 'a different library in lakefile.lean cannot satisfy the check'
else bad 'unverified lakefile.lean' Dsl.log; fi
sed -i.bak 's/^lean_lib Laws$/lean_lib Laws where\n  needs := #[source]/' lakefile.lean
sed -i.bak '1a set_option julia.checkLakefile false' Laws.lean
if lake build Laws > Confirm.log 2>&1; then ok 'explicit confirmation permits lakefile.lean'
else bad 'confirmed lakefile.lean' Confirm.log; fi
mv Laws.lean.bak Laws.lean
mv lakefile.lean project.lean
sed 's|alias.jl|./../import/One.jl|' project.toml > lakefile.toml
if lake build Laws > Tracked.log 2>&1; then ok 'equivalent relative paths are tracked'
else bad 'lexically equivalent paths' Tracked.log; fi

ints=(Int8 Int16 Int32 Int64 UInt8 UInt16 UInt32 UInt64)
for x in "${ints[@]}"; do
  for y in "${ints[@]}"; do
    [ "$x" = "$y" ] || echo "lt${x}${y}(a::$x, b::$y) = a < b"
  done
done > Mixed.jl
cat >> Mixed.jl <<'EOF'
mixle(x::UInt64,y::Int32) = x<=y
mixgt(x::UInt16,y::Int64) = x>y
mixge(x::Int32,y::UInt16) = x>=y
mixeq(x::UInt8,y::Int8) = x==y
EOF
printf 'import Julia2Lean\nimport_julia "Mixed.jl"\n' > Mixed.lean
status=0; lake env lean Mixed.lean > Mixed.log 2>&1 || status=$?
while IFS='(' read -r f _; do
  if ! grep -Eq "(imported |, )$f(,|;)|$f\\(.*not imported: .*(integer|width|signed|compar|conversion)" Mixed.log; then
    bad "$f should import or explain the comparison" Mixed.log; status=1; break
  fi
done < Mixed.jl
if [ "$status" = 0 ] && ! grep -Ei 'unknown constant|\(kernel\)|type mismatch' Mixed.log; then ok 'mixed integer comparisons'
else bad 'mixed integer comparisons' Mixed.log; fi

echo 'error("translator disabled")' > ../../translator/import.jl
if ! lake build Laws > Translator.log 2>&1 && grep -q 'translator disabled' Translator.log; then ok 'changing the translator rechecks Laws'
else bad 'changed translator' Translator.log; fi
[ "$failures" = 0 ] || { echo "$failures check(s) failed"; exit 1; }
