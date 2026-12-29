#!/usr/bin/env bash
# Usage: tests/import/packages/accept.sh. No registry or package downloads needed.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
export JULIA_PKG_OFFLINE=true
mkdir "$work/repo"
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work/repo"
cd "$work/repo/tests/import/packages"
log=$work/build.log
build() { lake build Laws > "$log" 2>&1; }
fail() { tail -40 "$log"; echo "FAIL  $1"; exit 1; }
reject() {
  if build || ! grep -Eq "$2" "$log"; then fail "$1"; fi
  echo "ok    $1"
}
(
  cp -R Toy own
  mkdir own/lean own/ext
  cp project/src/wrapper.jl own/lean/
  sed 's|project/src/wrapper.jl|wrapper.jl|' Functions.lean > own/lean/Functions.lean
  cp Laws.lean own/lean/
  cd own/lean
  printf 'julia_version = "1.13.3"\nmanifest_format = "2.0"\n\n[deps]\n' > ../Manifest.toml
  cat > lakefile.toml <<'EOF'
name = "own_laws"
[[require]]
name = "julia2lean"
path = "../../../../.."
[[input_file]]
name = "wrapper.jl"
[[input_file]]
name = "manifest"
path = "../Manifest.toml"
[[lean_lib]]
name = "Laws"
[[lean_lib]]
name = "Functions"
needs = ["wrapper.jl", "manifest"]
EOF
  reject 'the package itself needs source inputs' 'path = "../src"'
  grep -Fq 'path = "../ext"' "$log" && grep -Fq 'path = "../Project.toml"' "$log" ||
    fail 'missing inputs for a package with extensions'
  sed -i.bak '/^needs =/d' lakefile.toml
  grep '^needs = ' "$log" >> lakefile.toml
  sed -n '/^\[\[input_/,/^In the library/{ /^In the library/!p; }' "$log" >> lakefile.toml
  for manifest in 'without a self-entry' 'with a self-entry'; do
    cp ../../Toy/src/step.jl ../src/step.jl
    build || fail "the suggested inputs prove the law $manifest"
    echo 'step(x) = x + 2' > ../src/step.jl
    reject "editing the project's src breaks the law $manifest" 'rfl.*failed|not definitionally equal'
    sed 's|../Toy|.|; s|"2.0"|"2.1"|' ../../project/Manifest.toml > ../Manifest.toml
  done
)
mkdir empty; echo '[deps]' > empty/Project.toml
export JULIA_PROJECT="$PWD/empty"
build || fail 'the declared Julia project overrides JULIA_PROJECT'
grep -Eq 'imported increment; compared with Julia on [1-9]' "$log" || fail 'the wrapper was compared with Julia'
grep -q 'increment(0) = 1' "$log" && ! grep -q 'computed in Lean' "$log" || fail 'refute did not run the package in Julia'
echo 'ok    imported the wrapper and proved its law'
echo '[deps]' > project/src/Project.toml
echo '# import with a nearer project' >> project/src/wrapper.jl
unset JULIA_PROJECT
build || fail 'a nearer Julia project must not override the manifest in needs'
echo 'ok    the lakefile selects the environment'
cp Toy/src/step.jl "$work/original"
echo 'step(x) = x - 1' > Toy/src/step.jl
reject 'an edited package source breaks the law' 'rfl.*failed|not definitionally equal'
cp "$work/original" Toy/src/step.jl
build || fail 'restoring the package restores the law'
cp -R Toy Other
echo 'step(x) = x + 2' > Other/src/step.jl
sed -i.bak 's|../Toy|../Other|' project/Manifest.toml
reject 'a new path in the manifest needs a new input' 'name = "Other"'
mv project/Manifest.toml.bak project/Manifest.toml
sed -i.bak 's/"toy"]/"toy", "Other"]/' lakefile.toml
printf '\n[[input_dir]]\nname = "Other"\n' >> lakefile.toml
build || fail 'both package directories are tracked'
sed -i.bak 's|../Toy|../Other|' project/Manifest.toml
reject 'changing only the manifest breaks the law' 'rfl.*failed|not definitionally equal'
mv project/Manifest.toml.bak project/Manifest.toml
mv lakefile.toml.bak lakefile.toml
build || fail 'restoring the manifest restores the law'
sed -i.bak '/^..input_dir../,+2d; s/, "toy"//' lakefile.toml
reject 'an untracked package needs input_dir' '\[\[input_dir\]\]'
grep -q 'Toy' "$log" && grep -q 'needs =' "$log" || fail 'missing package instructions'
sed -i.bak2 's/, "manifest"//' lakefile.toml
export JULIA_PROJECT="$PWD/project"
reject 'an untracked manifest needs input_file' 'Manifest.toml'
grep -q 'project/src/Manifest.toml' "$log" && grep -q 'needs =' "$log" || fail 'the hint must suggest the nearest project'
mv lakefile.toml.bak lakefile.toml
sed -i.bak 's/using Toy/using MissingToy/' project/src/wrapper.jl
reject 'a missing package names the selected project' 'Package MissingToy'
grep -Fq "$PWD/project/Project.toml" "$log" || fail 'missing project name'
mv project/src/wrapper.jl.bak project/src/wrapper.jl
mv lakefile.toml lakefile.saved
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package package_laws
require julia2lean from "../../.."
input_file wrapper where
  path := "project/src/wrapper.jl"
input_file projectFile where
  path := "project/Project.toml"
input_file manifest where
  path := "project/Manifest.toml"
input_dir toy where
  path := "Toy"
lean_lib Functions where
  needs := #[wrapper, projectFile, manifest, toy]
lean_lib Laws
EOF
sed -i.bak '1a set_option julia.checkLakefile false\nset_option julia.project "project"' Functions.lean
export JULIA_PROJECT="$PWD/empty"
build || fail 'lakefile.lean can select the Julia project explicitly'
echo 'ok    explicit project with lakefile.lean'
unset JULIA_PROJECT
bash "$work/repo/tests/import/packages/inputs.sh"
echo ACCEPTED
