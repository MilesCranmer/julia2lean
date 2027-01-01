#!/usr/bin/env bash
# Usage: sharing.sh WORK
# Run functions that can tell shared nodes from equal copies on the samples of a view.
set -euo pipefail
cd "$(dirname "$0")"
work=$1
mkdir -p "$work/src"
cat > "$work/views.toml" <<'EOF2'
[[views]]
name = "LinkedList"
julia = "List"
[[views.cases]]
name = "nil"
args = []
types = []
value = "nothing"
[[views.cases]]
name = "cons"
args = ["value", "next"]
types = ["Int64", "LinkedList"]
value = { type = "ListNode", values = ["value", "next"] }

[[views]]
name = "BST"
julia = "Union{Nothing,TreeNode}"
[[views.cases]]
name = "empty"
args = []
types = []
value = "nothing"
[[views.cases]]
name = "node"
args = ["key", "left", "right"]
types = ["Int64", "BST", "BST"]
value = { type = "TreeNode", values = ["key", "left", "right"] }
EOF2
file=$work/src/probe.jl
cat structures.jl - > "$file" <<'EOF2'
nodes!(seen, ::Nothing) = seen
nodes!(seen, l::ListNode) = nodes!(push!(seen, l), l.next)
nodes!(seen, t::TreeNode) = nodes!(nodes!(push!(seen, t), t.left), t.right)
repeats(seen) = length(seen) != length(IdSet{Any}(seen))
within(t::BST) = Int(repeats(nodes!([], t)))
between(a::List, b::List) = Int(repeats(nodes!(nodes!([], a), b)))
EOF2
for call in 'within(BST)' 'between(List,List)'; do
  ${JULIA:-julia +1.13.3} --project=@stdlib --startup-file=no ../../../translator/import.jl --sample "$file" "$file" "$call" 1 > "$work/samples"
  awk -F '\t' -v call="$call" '$3 != "ready" { sub(/; argument .*/, "", $3); if ($3 !~ /^[01]$/) { print; exit 1 }; seen[$3] = 1 }
    END { if (!seen[0] || !seen[1]) { print call ": the samples never share, or always do"; exit 1 } }' "$work/samples"
done
