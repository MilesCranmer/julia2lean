#!/usr/bin/env bash
# Install the dependencies of examples/packages first, as in README.md.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
export JULIA_PKG_OFFLINE=true
mkdir "$work/repo"
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work/repo"
cd "$work/repo/tests/import/trees"
log=$work/build.log
fail() { tail -60 "$log"; echo "FAIL  $1"; exit 1; }
build() { lake build > "$log" 2>&1; }
reject() {
  if build || ! grep -Eiq "$2" "$log"; then fail "$1"; fi
  echo "ok    $1"
}
warns() {
  if ! build || ! grep -Eq "warning: .*$2" "$log"; then fail "$1"; fi
  echo "ok    $1"
}
project=../../../examples/packages
package=$($JULIA --project="$project" --startup-file=no -e 'using DynamicExpressions; @assert pkgversion(DynamicExpressions) == v"2.14.0"; print(pkgdir(DynamicExpressions))')
bash wildcards.sh "$work/probe" > "$log" 2>&1 || fail 'wildcard samples must vary flags, references and scalars'
lake build TreeView Spec > "$log" 2>&1 || fail 'the view and the specification'
SECONDS=0
build || fail 'the laws and Statements.lean'
echo "ok    first import and laws (${SECONDS} s)"
grep -Eq 'imported .*compared with Julia on [1-9]' "$log" || fail 'no Julia comparison'
! grep -q 'fits no case' "$log" || fail 'the view covers every tree that the package makes'
SECONDS=0
build || fail 'unchanged build'
if grep -Eq '(^| )Built (Functions|Laws|TreeView|Spec|Statements)\b' "$log" || (( SECONDS >= 15 )); then fail 'unchanged build repeated work'; fi
echo "ok    unchanged build (${SECONDS} s)"
bash review/proof-edit.sh "$log"
functions='nodes depth constants hasconst hasops same'
laws='Tree.exists Tree.exists_sized Tree.height_le_count Tree.constantCount_le_count nodes_eq depth_eq constants_eq hasconst_eq depth_le_nodes constants_le_nodes hasconst_iff hasops_iff not_same_self same_zeros same_variables'
{
  echo 'import Statements'
  echo 'open Lean Elab Command'
  echo 'run_cmd do unless (← getConstInfo ``J2L.CallReturns).value?.any (·.getUsedConstants.contains ``J2L.run) do throwError "CallReturns does not use the interpreter"'
  for f in $functions; do
    echo "run_cmd do let c ← getConstInfo \`$f.agrees; let used := c.type.getUsedConstants; unless used.contains \`$f && used.contains \`\`J2L.CallReturns do throwError \"$f.agrees does not relate $f to the interpreter\""
    laws="$laws $f.agrees $f.agreesWithNaNs"
  done
  for law in $laws; do echo "#print axioms $law"; done
  echo '#check nodes.eq'
} > "$work/Checks.lean"
lake env lean "$work/Checks.lean" > "$log" 2>&1 || fail 'the agreement statements'
for law in $laws; do
  grep -F "'$law' " "$log" | grep -Eq "^'[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" || fail "axioms of $law"
done
echo 'ok    standard axioms and agreement with the interpreter'
lake env lean Wildcards.lean > "$log" 2>&1 || fail 'an arbitrary unused child slot'
$JULIA --project="$project" --startup-file=no real_nodes.jl > "$work/Real.lean"
lake env lean "$work/Real.lean" > "$log" 2>&1 || fail 'Tree.At and Julia results for real package nodes'
echo 'ok    constructors, copy_node, set_node!, deepcopy, simplify_tree! and changed degree'
printf '%s\n' 'import Laws' 'example (t : Tree) : same t t = true := by refute' > "$work/False.lean"
if lake env lean "$work/False.lean" > "$log" 2>&1 || ! grep -Eq 't = .*constant .*NaN' "$log" || ! grep -Eq 'same\(.*\) = false' "$log" || grep -q 'computed in Lean' "$log"; then fail 'refute'; fi
$JULIA --project="$project" --startup-file=no -e 'include("trees.jl"); t = Tree(; val=NaN); @assert same(t,t) === false'
echo 'ok    Julia confirms the NaN counterexample'
mkdir ../Built
cp TreeView.lean Functions.lean ../Built/
sed '/^defaultTargets/s/"Statements"/"Laws"/' lakefile.toml > ../Built/lakefile.toml
head -5 trees.jl > ../Built/trees.jl
echo 'built_nodes() = nodes(Tree(; op=1, children=(Tree(; val=1.0),)))' >> ../Built/trees.jl
cat > ../Built/Laws.lean <<'EOF'
import Functions
#check built_nodes.agrees
example : built_nodes = 2 := by decide
EOF
(cd ../Built; build) || fail 'nodes on an expression made by Julia constructors'
echo 'ok    built_nodes = 2'
bash review/check.sh "$work"
cp TreeView.lean "$work/view"
cp trees.jl "$work/trees"
# Track the development dependency before changing its source.
cp -R "$package" "$project/LocalDE"
$JULIA --startup-file=no --project="$project" -e 'using Pkg; Pkg.develop(path="../../../examples/packages/LocalDE")'
sed -i.bak 's/^needs = \[/needs = ["localDE", /' lakefile.toml
printf '\n[[input_dir]]\nname = "localDE"\npath = "../../../examples/packages/LocalDE"\n' >> lakefile.toml
build || fail 'development dependency'
sed -i.bak '/^function count_depth(tree::AbstractNode)$/a\    return Int64(2)' "$project/LocalDE/src/NodeUtils.jl"
reject 'changing count_depth breaks depth_le_nodes' 'error: .*Laws.lean:[0-9]+:'
line=$(grep -n '^theorem depth_le_nodes ' Laws.lean | cut -d: -f1)
end=$(awk -v n="$line" 'NR>n && /^theorem / {print NR; exit}' Laws.lean)
awk -F: -v a="$line" -v b="$end" '/error: .*Laws.lean:[0-9]+:/ {for(i=1;i<=NF;i++) if($i~/Laws.lean$/ && $(i+1)>=a && $(i+1)<b) ok=1} END {exit !ok}' "$log" || fail 'depth_le_nodes itself must fail'
# Small files keep the refusal tests independent of the six long proofs.
sed -i.bak '/^defaultTargets/s/"Statements"/"Functions"/' lakefile.toml
head -3 "$work/trees" > trees.jl
echo 'leftop(t::Tree) = t.degree == 2 && t.children[1].x.degree > 0 ? t.children[1].x.op : UInt8(0)' >> trees.jl
build || fail 'the valid view for a method that distinguishes the children'
sed -e 's/degree = 1/degree = X/g;s/degree = 2/degree = 1/g;s/degree = X/degree = 2/g' "$work/view" > TreeView.lean
warns 'swapped degrees' 'Node.* fits no case of the view Tree'
sed 's/Nullable(false, l), Nullable(false, r)/Nullable(false, r), Nullable(false, l)/' "$work/view" > TreeView.lean
warns 'swapped children' 'julia_view Tree.binary: `r` is stored before `l`'
sed 's/, _)/, Nullable(false, _))/' "$work/view" > TreeView.lean
warns 'wrong flag with an unconstrained target' 'Node.* fits no case of the view Tree'
sed 's/degree = 1/degre = 1/' "$work/view" > TreeView.lean
reject 'misspelt tag field' 'degre([^e]|$)'
sed 's/feature = feature/featre = feature/' "$work/view" > TreeView.lean
reject 'misspelt field' 'no field .*featre'
sed 's/Node{Float64,2}/MissingNode{Float64,2}/' "$work/view" > TreeView.lean
reject 'misspelt Julia type' 'MissingNode'
sed 's/val : Float/val : UInt8/' "$work/view" > TreeView.lean
reject 'wrong field type' 'val.*(Float|UInt8)'
sed 's/, _)/, Nullable(true))/' "$work/view" > TreeView.lean
reject 'wrong number of Nullable arguments' 'Nullable'
sed 's/, _)/)/' "$work/view" > TreeView.lean
reject 'wrong number of child slots' 'children|slot'
sed 's/constant = false/constant = true/' "$work/view" > TreeView.lean
reject 'overlapping cases' 'overlap'
cp "$work/view" TreeView.lean
cp Functions.lean "$work/functions"
sed '/^import TreeView/d' "$work/functions" > Functions.lean
cat >> Functions.lean <<'EOF'
example (c c₁ : Bool) (v v₁ : Float) (f f₁ : UInt16) (o o₁ : UInt8) (l r : «Node{Float64, 2}») :
    leftop (.degree2 c v f o (.degree1 c₁ v₁ f₁ o₁ l) r) = o₁ ∧ leftop (.degree1 c v f o l) = 0 := ⟨rfl, rfl⟩
EOF
warns 'without a view, the Lean type comes from the Julia type' 'Node\{Float64, 2\}.*describes only objects where `degree`'
cat > trees.jl <<'EOF'
struct Bag
    inside::Dict{Int,Bag}
end
weight(b::Bag) = length(b.inside)
EOF
reject 'a type that holds itself in a dictionary' '`Bag` holds values of its own type in a `Dict\{Int64, Bag\}`, which is not supported'
cp "$work/functions" Functions.lean
head -3 "$work/trees" > trees.jl
echo 'bump(t::Tree) = t.degree + UInt8(1)' >> trees.jl
cat > "$work/saboteur" <<EOF
#!/usr/bin/env bash
marker=\$(mktemp); $JULIA "\$@"; status=\$?
find "$PWD/.lake" -name '*.lean' -newer "\$marker" -exec sed -i 's/add_int/sub_int/g' {} +
rm -f "\$marker"; exit \$status
EOF
chmod +x "$work/saboteur"
JULIA="$work/saboteur" reject 'altered translation' 'disagrees with Julia'
head -3 "$work/trees" > trees.jl
echo 'forever(t::Tree) = forever(t)' >> trees.jl
printf '%s\n' '#check forever' '#check forever.agrees' >> Functions.lean
status=0; timeout 420 lake build > "$log" 2>&1 || status=$?
if ((status == 0 || status == 124)) || ! grep -Eq 'forever.*not imported' "$log" || ! grep -Eiq 'unknown (identifier|constant).*forever' "$log" || ! grep -Eiq 'unknown (identifier|constant).*forever.agrees' "$log"; then fail 'unsupported recursion must leave nothing behind'; fi
echo 'ok    unsupported recursion leaves no definitions'
cat > TreeView.lean <<'EOF'
import Julia2Lean
julia_view Cell for "Cell" where
  | box (x : Float) => value = x, spare = _, children = (_, Nullable(true, _))
EOF
cat > trees.jl <<'EOF'
struct Nullable{T}
    null::Bool
    x::T
end
mutable struct Cell
    value::Float64
    spare::UInt8
    children::NTuple{2,Nullable{Cell}}
end
content(c::Cell) = c.value
choose(c::Cell, x::Float64, i::Int64, b::Bool) = b && c.value == x ? i : Int64(0)
unused(c::Cell, i::UInt8) = c.spare + i
flag(c::Cell) = c.children[1].null
target(c::Cell) = c.children[2].x.value
known(c::Cell) = c.children[2].null
EOF
cat > Functions.lean <<'EOF'
import Julia2Lean
import TreeView
import_julia "trees.jl"
#check Cell.exists
#check choose.agreesWithNaNs
example : content (.box 2.0) = 2.0 := rfl
example : choose (.box 2.0) 2.0 3 true = 3 := by decide
example : known (.box 2.0) = true := by decide
EOF
build || fail 'mixed view and primitive arguments'
for f in unused flag target; do
  grep -Eq "$f\\(.*not imported: .*(view leaves open|nothing is known about)" "$log" || fail "$f reads an unconstrained field"
done
echo 'ok    mixed arguments, Float results and unconstrained fields'
echo ACCEPTED
