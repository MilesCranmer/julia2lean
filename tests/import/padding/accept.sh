#!/usr/bin/env bash
# Usage: tests/import/padding/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/padding"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
grep -F 'imported struct_padding_byte, struct_padding_mem, padding_copy, union_tail, padded_store; compared with Julia on ' build.log
if grep -F '`padded_store` can return `undefined`' build.log; then exit 1; fi
if grep 'depends on axioms' build.log | sed -E 's/propext|Classical\.choice|Quot\.sound//g' | grep -Eq '\[[^]]*[A-Za-z]'; then exit 1; fi
echo ACCEPTED
