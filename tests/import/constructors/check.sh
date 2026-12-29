#!/usr/bin/env bash
# Install the dependencies of examples/packages first, as in README.md.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/constructors"
read -ra julia <<< "${JULIA:-julia +1.13.3}"
mapfile -t calls < package/calls.txt
"${julia[@]}" --startup-file=no --project=../../../examples/packages world.jl package/trees.jl . Package "${calls[@]}"
lake build
{
  echo 'import PackageExists'
  echo '#print axioms Tree.made'
  for f in nodes depth constants hasconst hasops same; do echo "#print axioms ${f}_from_scratch"; done
} > Closed.lean
lake env lean Closed.lean | tee closed.log
[ "$(grep -Ec "^'[^']+' depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\]$" closed.log)" = 7 ]
