#!/usr/bin/env bash
# Usage: tests/import/growing/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/growing"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
if grep -F 'not imported' build.log; then exit 1; fi
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' build.log; then exit 1; fi
test "$(grep -c 'counterexample: ' build.log)" = 2

# How much memory a vector has does not show: the single bits of a number occur only in Julia's formula for that.
if grep -E 'leadingZeros|>>>|<<<' build.log; then exit 1; fi
grep -F 'if b.size = 0 then a else a ++ b.extract' build.log
