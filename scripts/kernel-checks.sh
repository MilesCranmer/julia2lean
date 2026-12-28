#!/usr/bin/env bash
# Kernel-check the replays in Checks/Kernel/ (default: all of them) in one Lake build,
# so the modules check in parallel, and print each module's time and peak memory. A
# module whose Lean process goes over LIMIT_MB of resident memory (default 4000) is
# stopped, so a runaway check cannot exhaust the machine it shares with the build. Set
# J2L_PROGRESS_LOG=FILE to follow the pieces live.
set -uo pipefail
cd "$(dirname "$0")/.."
limit_kb=$(( ${LIMIT_MB:-4000} * 1024 ))
if [ $# -gt 0 ]; then
  modules=("$@")
else
  modules=()
  for f in Checks/Kernel/*.lean; do m=${f%.lean}; modules+=("${m//\//.}"); done
fi
start=$(date +%s)
scripts/build.sh build "${modules[@]}" &
job=$!
peak=(); first=(); last=()
while kill -0 "$job" 2>/dev/null; do
  now=$(date +%s)
  for i in "${!modules[@]}"; do
    m=${modules[$i]}
    for p in $(pgrep -f "lean .*${m//.//}.lean"); do
      r=$(ps -o rss= -p "$p" 2>/dev/null | tr -d ' ')
      [ -n "$r" ] || continue
      first[$i]=${first[$i]:-$now}
      last[$i]=$now
      [ "$r" -gt "${peak[$i]:-0}" ] && peak[$i]=$r
      if [ "$r" -gt "$limit_kb" ]; then
        echo "$m: stopped at $(( r / 1024 )) MB, over the ${LIMIT_MB:-4000} MB limit" >&2
        kill "$p"
      fi
    done
  done
  sleep 0.5
done
wait "$job"
status=$?
for i in "${!modules[@]}"; do
  if [ -n "${first[$i]:-}" ]; then
    echo "${modules[$i]}: $(( last[$i] - first[$i] )) s, peak $(( peak[$i] / 1024 )) MB"
  else
    echo "${modules[$i]}: not checked here (up to date, or its build failed earlier)"
  fi
done
echo "kernel checks: exit $status, $(( $(date +%s) - start )) s"
exit $status
