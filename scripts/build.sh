#!/usr/bin/env bash
# Run `lake <args>` (default: `lake build`) with at most one Lean build on this machine at a time.
# The lock directory holds one subdirectory named after the holder's pid; a lock
# whose holder has died, or that never recorded a holder, is cleared.
set -euo pipefail
cd "$(dirname "$0")/.."
lock=/tmp/julia2lean-lean.lock
until mkdir "$lock" 2>/dev/null; do
  holder=$(ls "$lock" 2>/dev/null | head -n 1)
  if [ -n "$holder" ] && ! kill -0 "$holder" 2>/dev/null; then
    echo "clearing lock of dead build process $holder" >&2
    rmdir "$lock/$holder" "$lock" 2>/dev/null || true
    continue
  fi
  if [ -z "$holder" ] && [ -n "$(find "$lock" -maxdepth 0 -mmin +1 2>/dev/null)" ]; then
    echo "clearing lock without a holder (older than 1 minute)" >&2
    rmdir "$lock" 2>/dev/null || true
    continue
  fi
  echo "waiting for julia2lean Lean build ${holder:-?} to finish ($lock)" >&2
  sleep 5
done
mkdir "$lock/$$"
trap 'rmdir "$lock/$$" "$lock"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [ $# -eq 0 ]; then set -- build; fi
lake "$@"
