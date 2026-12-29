#!/usr/bin/env bash
# Run in the temporary tree project after building Statements.
set -euo pipefail
log=$1
printf '\nexample : nodes (.variable 1) = 1 := rfl\n' >> Laws.lean
lake build Laws > "$log" 2>&1 || { tail -40 "$log"; exit 1; }
grep -Eq 'Built Laws\b' "$log" && ! grep -Eq '(Built|Building) Functions\b|Laws.lean:[0-9]+:[0-9]+: imported ' "$log" || {
  tail -40 "$log"
  echo 'FAIL  a proof edit must only rebuild Laws'
  exit 1
}
echo 'ok    a proof edit reuses the compiled Julia import'
