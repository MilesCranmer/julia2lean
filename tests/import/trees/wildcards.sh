#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$1
mkdir -p "$work/src"
cat > "$work/views.toml" <<'EOF'
[[views]]
name = "Probe"
julia = "Probe"
[[views.cases]]
name = "box"
args = []
types = []
fields = { spare = "_", link = "_", holder = "_", children = { values = ["_", { type = "Nullable", values = [true, "_"] }] }, extra = { values = [{ type = "Nullable", values = ["_", "self"] }] } }
EOF
cat > "$work/src/probe.jl" <<'EOF'
struct Nullable{T}
    null::Bool
    x::T
end
mutable struct Probe
    spare::UInt8
    link::Probe
    holder::Nullable{Probe}
    children::NTuple{2,Nullable{Probe}}
    extra::Tuple{Nullable{Probe}}
end
function observe(p::Probe)
    a, b = p.children
    c = only(p.extra)
    b.null && c.x === p || return -1
    (p.spare != 0) + 2*(p.link !== p) + 4*a.null + 8*(a.x !== p) + 16*(b.x !== p) +
        32*c.null + 64*p.holder.null + 128*(p.holder.x !== p)
end
EOF
file=$work/src/probe.jl
${JULIA:-julia +1.13.3} --project=../../../examples/packages --startup-file=no ../../../translator/import.jl --sample "$file" "$file" 'observe(Probe)' 1 > "$work/samples"
awk -F '\t' '$3 != "ready" {
         sub(/; argument .*/, "", $3)
         if ($3 !~ /^[0-9]+$/) { print; exit 1 }
         for (bit=1; bit<=128; bit*=2) seen[bit,int($3/bit)%2]=1
     }
     END {
         for (bit=1; bit<=128; bit*=2)
             if (!seen[bit,0] || !seen[bit,1]) { print "fixed wildcard bit", bit; exit 1 }
     }' "$work/samples"
