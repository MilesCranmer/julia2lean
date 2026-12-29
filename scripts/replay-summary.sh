#!/usr/bin/env bash
# Usage: scripts/build.sh build 2>&1 | scripts/replay-summary.sh
# Prints the build's errors and result as they come, then one replay report per world,
# adding up the reports of the world's parts (`Replays/<World>/Part*.lean`, one report
# each, labelled "<world> <part>") in the format `Checks.replay` prints. Each gap and ub
# message keeps the first call that ended with it. Any ub fails the summary.
set -euo pipefail
awk '
function addto(list, key) {
  if (!((list, world, key) in member)) { member[list, world, key] = 1; keys[list, world] = keys[list, world] SUBSEP key }
}
/: [1-9][0-9]* calls reached undefined behavior/ { failed = 1 }
/: cases=[0-9]+, agree=[0-9]+/ {
  line = $0
  sub(/^.*\.lean:[0-9]+:[0-9]+: /, "", line)
  world = line; sub(/( [0-9]+)?:.*/, "", world)
  if (!(world in parts)) worlds[++nworlds] = world
  parts[world]++
  sub(/^[^:]*: /, "", line)
  n = split(line, kv, /, /)
  for (i = 1; i <= n; i++) { split(kv[i], pair, "="); total[world, pair[1]] += pair[2] }
  next
}
/^by function: / {
  line = substr($0, 14)
  n = split(line, items, /, /)
  for (i = 1; i <= n; i++) {
    count = items[i]; sub(/.* /, "", count)
    key = items[i]; sub(/ [0-9]+$/, "", key)
    addto("fn", key); fn[world, key] += count
  }
  next
}
/^(gap|ub) \([0-9]+\): / {
  kind = substr($0, 1, index($0, " ") - 1)
  count = $0; sub(/^[a-z]+ \(/, "", count); sub(/\).*/, "", count)
  msg = $0; sub(/^[a-z]+ \([0-9]+\): /, "", msg)
  first = ""
  if (match(msg, / \[first: [^]]*\]$/)) { first = substr(msg, RSTART); msg = substr(msg, 1, RSTART - 1) }
  if (kind == "ub" && count + 0 > 0) failed = 1
  addto(kind, msg); msgs[kind, world, msg] += count
  if (!((kind, world, msg) in example)) example[kind, world, msg] = first
  next
}
/^(disagree|choice|fuel): / { lines[world] = lines[world] "\n" $0; next }
/: replay elapsed [0-9]+ ms$/ {
  ms = $0; sub(/.*elapsed /, "", ms); sub(/ ms$/, "", ms)
  elapsed[world] += ms
  if (ms + 0 > longest[world] + 0) longest[world] = ms
  next
}
/error|Build completed|build failed/ { print }
function report(list, prefix,    n, ks, i) {
  n = split(keys[list, world], ks, SUBSEP)
  for (i = 2; i <= n; i++) {
    if (list == "fn") out = out (i > 2 ? ", " : "") ks[i] " " fn[world, ks[i]]
    else print prefix " (" msgs[list, world, ks[i]] "): " ks[i] example[list, world, ks[i]]
  }
}
END {
  for (k = 1; k <= nworlds; k++) {
    world = worlds[k]
    printf "%s: parts=%d, cases=%d, agree=%d, choice=%d, disagree=%d, gap=%d, ub=%d, fuel=%d\n", world, parts[world], total[world, "cases"], total[world, "agree"], total[world, "choice"], total[world, "disagree"], total[world, "gap"], total[world, "ub"], total[world, "fuel"]
    out = ""; report("fn", ""); print "by function: " out
    if (lines[world] != "") print substr(lines[world], 2)
    report("gap", "gap"); report("ub", "ub")
    if (total[world, "ub"] > 0) failed = 1
    printf "%s: replay elapsed %d ms in all parts, longest part %d ms\n", world, elapsed[world], longest[world]
  }
  if (failed) {
    print "Replay failed: undefined behavior (ub) in at least one call." > "/dev/stderr"
    exit 1
  }
}'
