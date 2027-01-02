#!/usr/bin/env bash
# Usage: tests/import/objects/changes.sh
# Methods that change an object of an element: refused, because the theorem would not give its new contents.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
tar cf - -C "$root" --exclude=.git --exclude=.lake --exclude=./worktrees --exclude=./Gen --exclude=./Gen.lean \
  --exclude=./Replays --exclude=./Replays.lean . | tar xf - -C "$work"
cd "$work/tests/import/objects"
fail() { echo "FAIL: $*"; exit 1; }
SECONDS=0
lake build Changes > "$work/build.log" 2>&1 || { tail -120 "$work/build.log"; exit 1; }
echo "build: ${SECONDS} s"
grep -E 'imported |not imported: |undefined' "$work/build.log"
grep -Fq 'imported box_at, set_box!' "$work/build.log" || fail 'reading an element and changing a single object are imported'
for f in 'box_set_one_rare!' 'box_set_first!' 'box_set_by_helper!' 'box_set_and_throw!' 'box_set_and_return!' \
    'box_set_all!' 'box_set_and_catch!' 'box_set_and_length!' 'push_to_row!' 'set_in_row!' 'push_to_shelf!' 'crate_set!'; do
  grep -Eq "[: ]$f\(.* not imported: it changes an object of an element" "$work/build.log" || fail "$f is refused, with the reason"
done
for f in 'replace_box!' 'set_other!'; do
  grep -Eq "[: ]$f\(.* not imported: " "$work/build.log" || fail "$f is refused"
done
echo "all checks passed in ${SECONDS} s"
