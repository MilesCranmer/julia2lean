#!/usr/bin/env bash
# Usage: tests/import/setup/accept.sh
# Runs from a clean copy of the repository. Replaces only the GitHub URL in generated lakefile.toml.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

mkdir "$work/repo"
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work/repo"
init="$work/repo/init.sh"
log="$work/step.log"

step_start=0
begin_step() { step_start=$(date +%s); }
ok() {
  local elapsed=$(( $(date +%s) - step_start ))
  printf 'ok    %-56s (%ds)\n' "$1" "$elapsed"
}
fail() {
  echo "--- log tail ($1) ---" >&2
  tail -50 "$log" >&2 || true
  echo "FAIL  $1" >&2
  exit 1
}

use_local_repo() {
  local file=$1
  sed -i.bak "s|git = \"https://github.com/MilesCranmer/julia2lean\"|path = \"$work/repo\"|" "$file"
  rm -f "$file.bak"
  grep -Fq "path = \"$work/repo\"" "$file" || fail "could not rewrite repo path in $file"
}

check_second_build_noop() {
  local before after
  before=$(stat -c '%Y %i' .lake/build/lib/lean/Functions.olean .lake/build/lib/lean/Laws.olean 2>/dev/null ||
           stat -f '%m %i' .lake/build/lib/lean/Functions.olean .lake/build/lib/lean/Laws.olean)
  lake build > "$log" 2>&1 || fail "unchanged second build ($1)"
  after=$(stat -c '%Y %i' .lake/build/lib/lean/Functions.olean .lake/build/lib/lean/Laws.olean 2>/dev/null ||
          stat -f '%m %i' .lake/build/lib/lean/Functions.olean .lake/build/lib/lean/Laws.olean)
  [ "$before" = "$after" ] || fail "second build rewrote olean files ($1)"
  ! grep -Eq '(Built|Building) (Functions|Laws)' "$log" || fail "second build rebuilt modules ($1)"
}

check_false_law() {
  cp Laws.lean "$work/Laws.saved"
  sed -i.bak 's/^-- example/example/' Laws.lean
  rm -f Laws.lean.bak
  if lake build > "$log" 2>&1; then
    mv "$work/Laws.saved" Laws.lean
    fail "false law should fail ($1)"
  fi
  grep -Fq 'this law is false' "$log" && grep -Fq 'double(9223372036854775807) = -2' "$log" || {
    mv "$work/Laws.saved" Laws.lean
    fail "false law did not print expected counterexample ($1)"
  }
  mv "$work/Laws.saved" Laws.lean
}

make_bin() {
  local dir=$1; shift
  mkdir -p "$dir"
  for tool in sh cat grep mkdir printf rm sed tr head tail dirname basename awk env; do
    local p
    p=$(command -v "$tool" || true)
    [ -n "$p" ] && ln -sf "$p" "$dir/$tool"
  done
  for tool in "$@"; do
    local p
    p=$(command -v "$tool" || true)
    [ -n "$p" ] && ln -sf "$p" "$dir/$tool"
  done
}

# 1. Missing tools
begin_step
mkdir "$work/miss_lake"
make_bin "$work/bin_nolake" juliaup julia
(
  cd "$work/miss_lake"
  if PATH="$work/bin_nolake" sh < "$init" > "$log" 2>&1; then fail "missing lake should fail"; fi
  grep -Fq 'elan-init.sh' "$log" || fail "missing lake did not print elan install command"
  [ ! -e lean ] || fail "missing lake created lean/"
)
ok "missing lake prints install command and stops"

begin_step
mkdir "$work/miss_juliaup"
make_bin "$work/bin_nojuliaup" lake
(
  cd "$work/miss_juliaup"
  if env -u JULIA PATH="$work/bin_nojuliaup" sh < "$init" > "$log" 2>&1; then fail "missing juliaup should fail"; fi
  grep -Fq 'install.julialang.org' "$log" || fail "missing juliaup did not print juliaup install command"
  [ ! -e lean ] || fail "missing juliaup created lean/"
)
ok "missing juliaup prints install command and stops"

begin_step
mkdir "$work/miss_1133"
make_bin "$work/bin_no1133" lake juliaup
cat > "$work/bin_no1133/julia" <<'EOF'
#!/bin/sh
echo "ERROR: Invalid Juliaup channel '1.13.3'." >&2
exit 1
EOF
chmod +x "$work/bin_no1133/julia"
(
  cd "$work/miss_1133"
  if env -u JULIA PATH="$work/bin_no1133" sh < "$init" > "$log" 2>&1; then fail "missing Julia 1.13.3 should fail"; fi
  grep -Fq 'juliaup add 1.13.3' "$log" || fail "missing Julia 1.13.3 did not print juliaup add 1.13.3"
  [ ! -e lean ] || fail "missing Julia 1.13.3 created lean/"
)
ok "missing Julia 1.13.3 prints install command and stops"

begin_step
mkdir "$work/own_julia"
binary=$($JULIA --startup-file=no -e 'print(joinpath(Sys.BINDIR, "julia"))')
(
  cd "$work/own_julia"
  if JULIA=false sh < "$init" > "$log" 2>&1; then fail "a wrong JULIA should fail"; fi
  grep -Fq 'JULIA="false" does not run Julia 1.13.3' "$log" || fail "a wrong JULIA gave another message"
  [ ! -e lean ] || fail "a wrong JULIA created lean/"
  JULIA=$binary PATH="$work/bin_nojuliaup" sh < "$init" > "$log" 2>&1 || fail "JULIA without juliaup"
  [ -e lean/lakefile.toml ] || fail "JULIA without juliaup did not create lean/"
)
ok "JULIA selects another Julia 1.13.3"

# 2. Existing lean/ and failed step cleanup
begin_step
mkdir -p "$work/existing/lean"
echo keep > "$work/existing/lean/sentinel"
(
  cd "$work/existing"
  if sh < "$init" > "$log" 2>&1; then fail "existing lean/ should fail"; fi
  grep -Fqi 'lean/ already exists' "$log" || fail "existing lean/ gave wrong message"
  [ "$(cat lean/sentinel)" = "keep" ] || fail "existing lean/ was modified"
)
ok "existing lean/ stops without changing it"

begin_step
mkdir -p "$work/broken_pkg"
cat > "$work/broken_pkg/Project.toml" <<'EOF'
name = "BrokenPkg"
uuid = "11111111-1111-1111-1111-111111111111"
[deps]
MissingDep = "22222222-2222-2222-2222-222222222222"
[sources]
MissingDep = {path = "does-not-exist"}
EOF
(
  cd "$work/broken_pkg"
  if sh < "$init" > "$log" 2>&1; then fail "broken package should fail"; fi
  [ ! -e lean ] || fail "failed setup left half-made lean/"
)
ok "failed setup leaves no half-made lean/ folder"

# 3. Folder without a package (also warms $work/repo/.lake build)
begin_step
mkdir "$work/plain"
echo 'f(x) = x + 1' > "$work/plain/helper.jl"
cp "$work/plain/helper.jl" "$work/plain_helper.orig"
(
  cd "$work/plain"
  sh < "$init" > "$log" 2>&1 || fail "init.sh in plain folder"
  grep -Fq 'lean/functions.jl' "$log" &&
    grep -Fq 'lean/Functions.lean' "$log" &&
    grep -Fq 'lean/Laws.lean' "$log" &&
    grep -Fq 'cd lean && lake build' "$log" || fail "init.sh output missing required summary lines"
  [ ! -e lean/Project.toml ] && [ ! -e lean/Manifest.toml ] || fail "plain folder should not create Julia Project/Manifest"
  grep -Fxq '.lake/' lean/.gitignore || fail "missing .lake/ in .gitignore"
  cmp -s helper.jl "$work/plain_helper.orig" || fail "init.sh modified existing file"
  use_local_repo lean/lakefile.toml
  cd lean
  lake build > "$log" 2>&1 || fail "plain folder first build"
  grep -Fq 'imported double; compared with Julia on' "$log" || fail "plain folder did not import double"
  grep -Fq 'fun x => 2 * x' "$log" || fail "plain folder #print double missing"
  check_second_build_noop "plain folder"
  check_false_law "plain folder"
)
ok "plain folder builds, noop rebuild, false law counterexample"

# 4. New package made with Pkg.generate + src/ change + file outside src/ + no-cachefile check
begin_step
(
  cd "$work"
  julia +1.13.3 --startup-file=no -e 'using Pkg; Pkg.generate("FreshPkg")' > "$log" 2>&1 || fail "Pkg.generate"
  cat > FreshPkg/src/FreshPkg.jl <<'EOF'
module FreshPkg
export bump
bump(x::Int) = x + 1
end
EOF
  cp FreshPkg/Project.toml "$work/fresh_proj.orig"
  cd FreshPkg
  sh < "$init" > "$log" 2>&1 || fail "init.sh in FreshPkg"
  cmp -s Project.toml "$work/fresh_proj.orig" || fail "FreshPkg Project.toml was modified"
  [ ! -e Manifest.toml ] || fail "FreshPkg root Manifest.toml should not be created"
  grep -Fq 'using FreshPkg' lean/functions.jl || fail "lean/functions.jl missing using FreshPkg"
  grep -Fq 'path = ".."' lean/Manifest.toml || fail "lean/Manifest.toml missing path = .."
  use_local_repo lean/lakefile.toml
  cd lean
  lake build > "$log" 2>&1 || fail "FreshPkg first build"
  check_second_build_noop "FreshPkg"
  check_false_law "FreshPkg"
)
ok "Pkg.generate package builds, noop rebuild, counterexample"

begin_step
(
  cd "$work/FreshPkg/lean"
  printf '\ninc(x::Int) = bump(x)\n' >> functions.jl
  printf '\ntheorem inc_eq (x : Int64) : inc x = x + 1 := rfl\n' >> Laws.lean
  lake build > "$log" 2>&1 || fail "FreshPkg inc_eq build"
  cat > ../src/FreshPkg.jl <<'EOF'
module FreshPkg
export bump
bump(x::Int) = x + 2
end
EOF
  if lake build > "$log" 2>&1 || ! grep -Eq 'rfl.*failed|not definitionally equal' "$log"; then
    fail "changing src/ did not break inc_eq"
  fi
  cat > ../src/FreshPkg.jl <<'EOF'
module FreshPkg
export bump
bump(x::Int) = x + 1
end
EOF
  lake build > "$log" 2>&1 || fail "restoring src/ did not restore inc_eq"
)
ok "change in src/ breaks law and restore fixes it"

begin_step
(
  cd "$work/FreshPkg"
  mkdir extra
  echo 'const OFFSET = 1' > extra/secret.jl
  cat > src/FreshPkg.jl <<'EOF'
module FreshPkg
include("../extra/secret.jl")
export bump
bump(x::Int) = x + OFFSET
end
EOF
  cd lean
  if lake build > "$log" 2>&1; then fail "untracked file outside src/ should be rejected"; fi
  grep -Fq 'path = "../extra/secret.jl"' "$log" &&
    grep -Fq '[[input_file]]' "$log" &&
    grep -Fq 'needs =' "$log" || fail "missing Lake instructions for ../extra/secret.jl"
  new_needs=$(grep '^needs = ' "$log" | head -n 1)
  awk -v n="$new_needs" '/^needs = / { print n; next } { print }' lakefile.toml > lakefile.toml.new
  mv lakefile.toml.new lakefile.toml
  printf '\n' >> lakefile.toml
  sed -n '/^\[\[input_/,/^In the library/{ /^In the library/!p; }' "$log" >> lakefile.toml
  lake build > "$log" 2>&1 || fail "build failed after adding suggested input for secret.jl"
  echo 'const OFFSET = 2' > ../extra/secret.jl
  if lake build > "$log" 2>&1 || ! grep -Eq 'rfl.*failed|not definitionally equal' "$log"; then
    fail "changing tracked file outside src/ did not break inc_eq"
  fi
  echo 'const OFFSET = 1' > ../extra/secret.jl
  cat > ../src/FreshPkg.jl <<'EOF'
__precompile__(false)
module FreshPkg
include("../extra/secret.jl")
export bump
bump(x::Int) = x + OFFSET
end
EOF
  if lake build > "$log" 2>&1 || ! grep -Fqi 'cache file' "$log"; then
    fail "local package without cache file was not rejected clearly"
  fi
)
ok "file outside src/ requested, tracked edit breaks law, no-cachefile rejected"

# 5. Package with registered dep, ext/, and manifest from another Julia version (if installed)
begin_step
other_julia=""
for ch in $(juliaup status 2>/dev/null | awk 'NR>2 { if ($1 == "*") print $2; else print $1 }'); do
  if [ "$ch" != "1.13.3" ] &&
     julia "+$ch" --version </dev/null 2>/dev/null | grep -q 'julia version' &&
     ! julia "+$ch" --version </dev/null 2>/dev/null | grep -Fq '1.13.3'; then
    other_julia="julia +$ch"
    break
  fi
done
gen_julia=${other_julia:-julia +1.13.3}
(
  cd "$work"
  $gen_julia --startup-file=no -e 'using Pkg; Pkg.generate("RichPkg")' > "$log" 2>&1 || fail "Pkg.generate RichPkg"
  cat > RichPkg/src/RichPkg.jl <<'EOF'
module RichPkg
using Example
export triple
triple(x::Int) = 3x
end
EOF
  mkdir RichPkg/ext
  cat > RichPkg/ext/RichPkgDatesExt.jl <<'EOF'
module RichPkgDatesExt
using RichPkg, Dates
end
EOF
  cat >> RichPkg/Project.toml <<'EOF'

[weakdeps]
Dates = "ade2ca70-3891-5945-98fb-dc099432e06a"

[extensions]
RichPkgDatesExt = "Dates"
EOF
  $gen_julia --startup-file=no --project=RichPkg -e 'using Pkg; Pkg.add("Example")' > "$log" 2>&1 || fail "Pkg.add Example"
  cp RichPkg/Project.toml "$work/rich_proj.orig"
  cp RichPkg/Manifest.toml "$work/rich_man.orig"
  cd RichPkg
  sh < "$init" > "$log" 2>&1 || fail "init.sh in RichPkg"
  cmp -s Project.toml "$work/rich_proj.orig" || fail "RichPkg Project.toml was modified"
  cmp -s Manifest.toml "$work/rich_man.orig" || fail "RichPkg Manifest.toml was modified"
  grep -Fq 'julia_version = "1.13.3"' lean/Manifest.toml || fail "lean/Manifest.toml not made by 1.13.3"
  grep -Fq 'path = "../ext"' lean/lakefile.toml || fail "lean/lakefile.toml missing ext/"
  grep -Fq '"ext"' lean/lakefile.toml || fail "lean/lakefile.toml missing ext in needs"
  use_local_repo lean/lakefile.toml
  cd lean
  cp lakefile.toml "$work/rich_lakefile.orig"
  cat > lakefile.toml <<EOF
name = "laws"
defaultTargets = ["Laws"]

[[require]]
name = "julia2lean"
path = "$work/repo"

[[input_file]]
name = "functions.jl"

[[input_file]]
name = "Project.toml"

[[input_file]]
name = "Manifest.toml"

[[lean_lib]]
name = "Functions"
needs = ["functions.jl", "Project.toml", "Manifest.toml"]

[[lean_lib]]
name = "Laws"
EOF
  if lake build > "$log" 2>&1; then fail "omitting ../src, ../ext, ../Project.toml should fail"; fi
  grep -Fq 'path = "../Project.toml"' "$log" &&
    grep -Fq 'path = "../src"' "$log" &&
    grep -Fq 'path = "../ext"' "$log" &&
    ! grep -Fq 'path = ".."' "$log" || fail "containing package did not ask for src, ext, and Project.toml separately"
  new_needs=$(grep '^needs = ' "$log" | head -n 1)
  awk -v n="$new_needs" '/^needs = / { print n; next } { print }' lakefile.toml > lakefile.toml.new
  mv lakefile.toml.new lakefile.toml
  printf '\n' >> lakefile.toml
  sed -n '/^\[\[input_/,/^In the library/{ /^In the library/!p; }' "$log" >> lakefile.toml
  lake build > "$log" 2>&1 || fail "RichPkg failed with suggested inputs"
  mv "$work/rich_lakefile.orig" lakefile.toml
  lake build > "$log" 2>&1 || fail "RichPkg first build with init.sh lakefile"
  check_second_build_noop "RichPkg"
)
if [ -n "$other_julia" ]; then
  ok "registered dep + ext/ + manifest from $other_julia untouched"
else
  ok "registered dep + ext/ (no other Julia installed)"
fi

# 6. Folder name with a space
begin_step
(
  mkdir -p "$work/My Space Pkg"
  cd "$work/My Space Pkg"
  julia +1.13.3 --startup-file=no -e 'using Pkg; Pkg.generate("SpacePkg")' > "$log" 2>&1 || fail "Pkg.generate SpacePkg"
  mv SpacePkg/* .
  rmdir SpacePkg
  sh < "$init" > "$log" 2>&1 || fail "init.sh in folder with space"
  use_local_repo lean/lakefile.toml
  cd lean
  lake build > "$log" 2>&1 || fail "folder with space first build"
  check_second_build_noop "folder with space"
  check_false_law "folder with space"
)
ok "folder name with a space builds, noop rebuild, counterexample"

echo ACCEPTED
