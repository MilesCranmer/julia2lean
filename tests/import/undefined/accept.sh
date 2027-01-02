#!/usr/bin/env bash
# Usage: tests/import/undefined/accept.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Replays . | tar xf - -C "$work"
cd "$work/tests/import/undefined"
lake build > build.log 2>&1 || { tail -100 build.log; exit 1; }
grep -F 'can return `undefined`' build.log
grep -F 'functions.jl:1' build.log
grep -E 'peek .* ≠ .*JuliaError.undefined' build.log
grep -F 'Julia does not define the result here' build.log
grep -F '@simd in mapreduce_impl lets Julia change the order' build.log
grep -F '@simd in simd_float lets Julia change the order' build.log
if grep -F '`simd_int` can return `undefined`' build.log; then exit 1; fi

# Compare the number of checked Julia calls with the number of short vectors.
total=$(grep -l '^total(' .lake/build/lib/lean/Julia_*/Method*.executed)
sizes=$(grep -oE '"arguments": *\["[0-9]+' "${total%.executed}.json" | cut -d'"' -f4)
awk '$1 >= 16 { long++ } END { exit !long }' <<< "$sizes"
short=$(awk '$1 < 16 { n++ } END { print n+0 }' <<< "$sizes")
test "$short" -gt 0
test "$(cat "${total%.executed}.compared")" = "$short"

cat > Check.lean <<'EOF'
import Functions
julia_compare peek "samples.json"
EOF
compare() {
  printf '[%s]\n' "$1" > samples.json
  lake env lean "$PWD/Check.lean" > check.log 2>&1
}
bad='{"arguments":["1,13","0"],"result":"crashes","unoptimized":"42","nanoseconds":1}'
good='{"arguments":["1,13","1"],"result":"13; argument 1 is then [13]","nanoseconds":1}'
compare "$bad,$good" || { cat check.log; exit 1; }
if compare "$bad"; then echo 'accepted an import with no defined sample'; exit 1; fi
grep -F 'returns `undefined` on every sample' check.log
if compare "$bad,${good/13;/12;}"; then echo 'missed a wrong defined result'; exit 1; fi
grep -F 'disagrees with Julia' check.log
if compare "${bad/\"0\"/\"1\"}"; then echo 'missed a crash on a defined input'; exit 1; fi
grep -F 'Julia crashed' check.log
conflict='{"arguments":["1,13","0"],"result":"13; argument 1 is then [13]","unoptimized":"42; argument 1 is then [13]","nanoseconds":1}'
compare "$conflict,$good" || { cat check.log; exit 1; }
if compare "${conflict/\"0\"/\"1\"},$good"; then echo 'missed conflicting results on a defined input'; exit 1; fi
grep -F 'different results with and without optimization' check.log
