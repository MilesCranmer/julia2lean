#!/usr/bin/env bash
# Usage: refusals.sh WORK
# Views that do not describe the Julia types must fail with a message about those types.
set -euo pipefail
work=$1
log=$work/refusal.log
mkdir ../Refused
cp Functions.lean ../Refused/
sed '/^defaultTargets/s/"Statements"/"Functions"/' lakefile.toml > ../Refused/lakefile.toml
cd ../Refused
cat > structures.jl <<'EOF2'
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
abstract type Ex end
struct Num <: Ex
    value::Int
end
struct Add <: Ex
    l::Ex
    r::Ex
end
abstract type Shape{T} end
struct Dot{T} <: Shape{T}
    at::T
end
struct Tagged{T,N} <: Shape{T}
    inner::Shape{T}
end
mutable struct Box{T}
    item::T
end
struct Holder
    box::Box{Int}
end
struct Flag
    on::Bool
    count::UInt8
end
struct Zero end
struct Succ
    n::Union{Zero,Succ}
end
struct Gap
    item::Any
    count::Int
    Gap() = new()
    Gap(item, count) = new(item, count)
end
len(l::Union{Nothing,ListNode}) = l === nothing ? 0 : 1 + len(l.next)
size(e::Ex) = e isa Num ? 1 : 1 + size(e.l) + size(e.r)
EOF2
# refuse NAME MESSAGE: Views.lean comes from standard input
refuse() {
  { echo 'import Julia2Lean'; cat; } > Views.lean
  if lake build > "$log" 2>&1 || ! grep -Eq "$2" "$log" || grep -Eq 'imported (len|size)' "$log"; then
    cat Views.lean; tail -30 "$log"; echo "FAIL  $1"; exit 1
  fi
  echo "ok    $1: $(grep -Eo "julia_view .*" "$log" | head -1)"
}
list='julia_view L for "Union{Nothing,ListNode}" where'
expression='julia_view E for "Ex" where'
refuse 'too few fields' 'L\.cons: .*ListNode has 2 fields \(value, next\).*1' <<EOF2
$list
  | nil => nothing
  | cons (next : L) => ListNode(next)
EOF2
refuse 'too many fields' 'E\.num: .*Num has 1 field \(value\).*2' <<EOF2
$expression
  | num (x y : Int64) => Num(x, y)
  | add (l r : E) => Add(l, r)
EOF2
refuse 'a wrong field type' 'L\.cons: .*`value`.*Float64.*field `value` of ListNode.*Int64' <<EOF2
$list
  | nil => nothing
  | cons (value : Float) (next : L) => ListNode(value, next)
EOF2
refuse 'exchanged fields' 'L\.cons: .*field `value` of ListNode.*Int64' <<EOF2
$list
  | nil => nothing
  | cons (value : Int64) (next : L) => ListNode(next, value)
EOF2
refuse 'a literal of a wrong type' 'E\.num: .*`true`.*field `value` of Num.*Int64' <<EOF2
$expression
  | num => Num(true)
EOF2
refuse 'a literal out of range' 'F\.on: .*300.*field `count` of Flag.*UInt8' <<'EOF2'
julia_view F for "Flag" where
  | on => on = true, count = 300
EOF2
refuse 'a misspelt type' 'L\.cons: .*`ListNod`' <<EOF2
$list
  | nil => nothing
  | cons (value : Int64) (next : L) => ListNod(value, next)
EOF2
refuse 'a misspelt field' 'F\.on: .*no field `cout`.*Flag' <<'EOF2'
julia_view F for "Flag" where
  | on => on = true, cout = 3
EOF2
refuse 'a type outside the union' 'L\.num: .*Num.*Union\{Nothing, *ListNode\}' <<EOF2
$list
  | nil => nothing
  | num (value : Int64) => Num(value)
EOF2
refuse 'a type outside the abstract type' 'E\.cell: .*ListNode.*Ex' <<EOF2
$expression
  | num (value : Int64) => Num(value)
  | cell => ListNode(_, _)
EOF2
refuse 'nothing outside the abstract type' 'E\.none: .*nothing.*Ex' <<EOF2
$expression
  | none => nothing
  | num (value : Int64) => Num(value)
EOF2
refuse 'two overlapping lines' '`cons` and `two` overlap' <<EOF2
$list
  | nil => nothing
  | cons (value : Int64) (next : L) => ListNode(value, next)
  | two (value : Int64) => ListNode(value, nothing)
EOF2
refuse 'overlapping lines of different depth' '`two` and `three` overlap' <<'EOF2'
julia_view N for "Union{Zero,Succ}" where
  | zero => Zero()
  | two (n : N) => Succ(Succ(n))
  | three (n : N) => Succ(Succ(Succ(n)))
EOF2
refuse 'data after a field that can be unset' 'G\.gap: .*field `item` of Gap.*unset.*`count`' <<'EOF2'
julia_view G for "Gap" where
  | gap (count : Int64) => count = count
EOF2
refuse 'self in an immutable struct' 'E\.loop: .*`self`.*Add.*immutable' <<EOF2
$expression
  | num (value : Int64) => Num(value)
  | loop (l : E) => Add(l, self)
EOF2
refuse 'an open type parameter' 'S\.tagged: .*`N` of Tagged.*Tagged\{Int64, N\}' <<'EOF2'
julia_view S for "Shape{Int64}" where
  | dot (x : Int64) => Dot(x)
  | tagged (s : S) => Tagged(s)
EOF2
refuse 'an open type parameter of the viewed type' 'Box.*`T`' <<'EOF2'
julia_view B for "Box" where
  | box (x : Int64) => item = x
EOF2
refuse 'a mutable object inside a line' 'H\.held: .*Box.*mutable' <<'EOF2'
julia_view H for "Holder" where
  | held (x : Int64) => Holder(Box(x))
EOF2
refuse 'field names on a union' 'L\.cons: .*ListNode\(' <<EOF2
$list
  | nil => nothing
  | cons (value : Int64) (next : L) => value = value, next = next
EOF2
