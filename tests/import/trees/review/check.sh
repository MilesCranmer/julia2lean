#!/usr/bin/env bash
# Run in the temporary tree project after building the six original functions.
set -euo pipefail
work=$1
bash review/refute.sh "$work"
{
  head -3 trees.jl
  cat review/Division.jl review/Identity.jl
} > review/wrappers.jl
cat >> lakefile.toml <<'EOF'

[[input_file]]
name = "wrappers"
path = "review/wrappers.jl"

[[lean_lib]]
name = "Review"
needs = ["wrappers", "project", "manifest"]
EOF
cat > Review.lean <<'EOF'
import Julia2Lean
import TreeView
import_julia "review/wrappers.jl"
EOF
log=$work/review.log
lake build Review > "$log" 2>&1 || { tail -60 "$log"; exit 1; }
grep -Eq 'same_object.*not imported: .*identity' "$log" &&
  grep -Eq 'negative_constant.*not imported: .*NaN' "$log" || { tail -60 "$log"; exit 1; }
for check in Division Identity Both; do
  lake env lean "review/$check.lean" > "$work/$check.log" 2>&1 || { cat "$work/$check.log"; exit 1; }
done
echo 'ok    shared views, throwing methods, helper equations and identity comparisons'
