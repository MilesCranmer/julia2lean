#!/usr/bin/env bash
# Usage: objects.sh WORK
# What a view says must fit the objects that Julia's constructors make: fields that they leave unset, objects
# that no line describes, and values that no constructor makes.
set -euo pipefail
work=$1
log=$work/objects.log
mkdir ../Objects
cp Functions.lean ../Objects/
sed '/^defaultTargets/s/"Statements"/"Laws"/' lakefile.toml > ../Objects/lakefile.toml
cd ../Objects
fail() { grep -v '^✔\|Hint\|linter' "$log" | tail -60; echo "FAIL  $1"; exit 1; }
cat > structures.jl <<'EOF2'
# Immutable structs with fields that a constructor leaves unset
struct MaybeBox
    tag::Int
    payload::Any
    MaybeBox() = new(0)
    MaybeBox(v) = new(1, v)
end
has_payload(m::MaybeBox) = isdefined(m, :payload)
safe_tag(m::MaybeBox) = isdefined(m, :payload) ? m.tag : -1
read_payload_tag(m::MaybeBox) = (m.payload; m.tag)
same_box(a::MaybeBox, b::MaybeBox) = a === b
box_tag(m::MaybeBox) = m.tag
built_box() = box_tag(MaybeBox())
struct MaybeStr
    tag::Int
    s::String
    n::Int
    MaybeStr() = new(0)
    MaybeStr(x::String) = new(1, x, 2)
end
mutable struct Holder
    count::Int
    inner::MaybeStr
    pair::Tuple{MaybeStr,Int}
end
has_str(h::Holder) = isdefined(h.inner, :s)
pair_str(h::Holder) = isdefined(h.pair[1], :s)
last_number(h::Holder) = h.inner.n
holder_count(h::Holder) = h.count
struct Outer
    id::Int
    inner::MaybeStr
end
inner_str(o::Outer) = isdefined(o.inner, :s)
outer_id(o::Outer) = o.id

# Views that leave out objects
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
len(l::Union{Nothing,ListNode}) = l === nothing ? 0 : 1 + len(l.next)
struct Flag
    on::Bool
    count::UInt8
end
is_on(f::Flag) = f.on
struct PairBox
    left::Int
    right::Int
end
get_left(p::PairBox) = p.left
abstract type Expr end
struct Lit <: Expr
    v::Int
end
struct Neg <: Expr
    e::Expr
end
module Extra
    import ..Expr
    struct Double <: Expr
        e::Expr
    end
    struct Hidden{T} <: Expr
        e::T
        Hidden{T}(::Val{T}) where T = error("never")
    end
end
is_lit_or_neg(e::Expr) = e isa Lit || e isa Neg

# Values that no constructor makes
struct PosNode
    val::Int
    next::Union{Nothing,PosNode}
    PosNode(v::Int, n::Union{Nothing,PosNode}) = v > 0 ? new(v, n) : throw(ArgumentError("must be > 0"))
end
all_pos(l::Union{Nothing,PosNode}) = l === nothing ? true : l.val > 0 && all_pos(l.next)
mutable struct Even
    half::Int
    double::Int
    Even(n::Int) = new(n, 2n)
end
is_even(e::Even) = e.double == 2 * e.half

# Open places whose type has no constructor without arguments
struct WrapM
    tag::Int
    m::ListNode
end
w_tag(a::WrapM) = a.tag
abstract type Tag end
struct TagA <: Tag
    n::Int
end
struct RichNode
    id::Int
    label::String
    sym::Symbol
    meta::Any
    tag::Tag
    next::Union{Nothing,RichNode}
end
r_len(r::Union{Nothing,RichNode}) = r === nothing ? 0 : 1 + r_len(r.next)

# A function that Lean defines by well-founded recursion, and one that calls another imported function
mutable struct RBNode
    red::Bool
    key::Int
    left::Union{Nothing,RBNode}
    right::Union{Nothing,RBNode}
end
is_red(t::Union{Nothing,RBNode}) = t !== nothing && t.red
no_red_red(t::Union{Nothing,RBNode}) = t === nothing ? true :
    !(t.red && (is_red(t.left) || is_red(t.right))) && no_red_red(t.left) && no_red_red(t.right)
black_height(t::Union{Nothing,RBNode}) = t === nothing ? 1 : (t.red ? 0 : 1) + black_height(t.left)
double_height(t::Union{Nothing,RBNode}) = 2 * black_height(t)

# A cycle through `self`, and a function that changes a tree
mutable struct Ring
    is_end::Bool
    val::Int
    next::Ring
    Ring(v) = (r = new(true, v); r.next = r)
    Ring(v, next) = new(false, v, next)
end
ring_len(r::Ring) = r.is_end ? 1 : 1 + ring_len(r.next)
function ring_walk_self(r::Ring)
    n = 1
    while r.next !== r
        n += 1
        r = r.next
    end
    n
end
mutable struct MNode
    val::Int
    left::Union{Nothing,MNode}
    right::Union{Nothing,MNode}
end
function zero_all!(t::Union{Nothing,MNode})
    t === nothing && return nothing
    t.val = 0
    zero_all!(t.left)
    zero_all!(t.right)
    nothing
end
function zero_then_read(t::Union{Nothing,MNode})
    zero_all!(t)
    0
end
EOF2
cat > Views.lean <<'EOF2'
import Julia2Lean

julia_view MB for "MaybeBox" where
  | empty => tag = 0
  | full  => tag = 1
julia_view H for "Holder" where
  | holder (n : Int64) => count = n
julia_view O for "Outer" where
  | outer (id : Int64) => Outer(id, _)
julia_view OnlyNil for "Union{Nothing,ListNode}" where
  | nil => nothing
julia_view OnlyOn for "Flag" where
  | on (c : UInt8) => on = true, count = c
julia_view Swapped for "PairBox" where
  | mk (left right : Int64) => PairBox(right, left)
julia_view E for "Expr" where
  | lit (v : Int64) => Lit(v)
  | neg (e : E) => Neg(e)
julia_view PList for "Union{Nothing,PosNode}" where
  | nil => nothing
  | cons (val : Int64) (next : PList) => PosNode(val, next)
julia_view Ev for "Even" where
  | mk (half double : Int64) => Even(half, double)
julia_view W for "WrapM" where
  | mk (tag : Int64) => WrapM(tag, _)
julia_view R for "Union{Nothing,RichNode}" where
  | nil => nothing
  | cons (id : Int64) (next : R) => RichNode(id, _, _, _, _, next)
julia_view RB for "Union{Nothing,RBNode}" where
  | empty => nothing
  | node (red : Bool) (key : Int64) (left right : RB) => RBNode(red, key, left, right)
julia_view RingV for "Ring" where
  | stop (v : Int64) => Ring(true, v, self)
  | step (v : Int64) (next : RingV) => Ring(false, v, next)
julia_view T for "Union{Nothing,MNode}" where
  | empty => nothing
  | node (val : Int64) (left right : T) => MNode(val, left, right)
EOF2
cat > Laws.lean <<'EOF2'
import Functions
open J2L

example : box_tag .empty = 0 ∧ box_tag .full = 1 := by decide
example : built_box = 0 := by decide
example (id : Int64) (r : R) : r_len (.cons id r) = 1 + r_len r := rfl
example (n : Int64) : w_tag (.mk n) = n := rfl
example (v : Int64) (r : RingV) : ring_len (.step v r) = 1 + ring_len r := rfl
example (v : Int64) (a b : T) : zero_all! (.node v a b) = .node 0 (zero_all! a) (zero_all! b) := by rw [zero_all!.eq]
example (t : T) : (zero_then_read t).1 = 0 := rfl
example : zero_then_read (.node 3 .empty (.node 4 .empty .empty)) = (0, .node 0 .empty (.node 0 .empty .empty)) := rfl
example : ¬ ∀ t : RB, no_red_red t = true := by refute
example : ¬ ∀ s t : RB, no_red_red s = no_red_red t := by refute
example (t : RB) : double_height.black_height t = black_height t := by
  induction t <;> grind [double_height.black_height.eq, black_height.eq]
-- `MaybeBox()` is stored with one field, and `MaybeBox(v)` with two.
example : ∃ (w : World) (box : JType), ∀ h v,
    MB.At h (.struct_ box [JuliaPrim.val w (0 : Int64)]) .empty ∧
    MB.At h (.struct_ box [JuliaPrim.val w (1 : Int64), v]) .full :=
  ⟨_, _, fun _ v => ⟨⟨[], rfl⟩, ⟨[v], rfl⟩⟩⟩
EOF2
lake build > "$log" 2>&1 || fail 'functions on objects with open and unset fields'
echo 'ok    a view covers objects with unset fields'
grep -Eq 'counterexample: t = node true .* \(node true' "$log" || fail 'refute on a function defined by well-founded recursion'
echo 'ok    refute evaluates functions defined by well-founded recursion'
for f in has_payload safe_tag read_payload_tag inner_str; do
  grep -Eq "$f\(.*not imported: .*unset" "$log" || fail "the result of $f depends on a field that can be unset"
done
for f in has_str pair_str last_number; do
  grep -Eq "$f\(.*not imported: .*leaves open" "$log" || fail "the result of $f depends on an open field"
done
echo 'ok    functions that depend on an unset field are refused'
# warns NAME TEXT
warns() { grep -Eq "warning: .*$2" "$log" || fail "$1"; echo "ok    $1: $(grep -Eo "[^ ]*$2.*" "$log" | head -1)"; }
warns 'a union without its struct' 'ListNode\(0, nothing\) fits no case of the view OnlyNil: laws about OnlyNil say nothing about it'
warns 'a struct without one of its flags' 'Flag\(false, 0x00\) fits no case of the view OnlyOn'
warns 'a subtype in another module' 'Extra\.Double\(.*\) fits no case of the view E'
warns 'a subtype that cannot be made' 'Extra\.Hidden.* no case of the view E'
warns 'arguments in another order than their fields' 'Swapped\.mk: .*`right`.*field `left`'
for v in MB H O PList Ev W R RB RingV T; do
  ! grep -Eq "no case of the view $v\b" "$log" || fail "the view $v covers every object that a constructor makes"
done
echo 'ok    no warning about views that cover every object'
# refused FUNCTION REASON
refused() { grep -Eq "$1\(.*not imported: .*$2" "$log" || fail "the reason why $1 is refused"; echo "ok    $(grep -Eo "$1\(.*not imported.*" "$log")"; }
refused ring_walk_self '(object identity|goes along a .* in a loop)'
! grep -q 'ends quickly in Julia' "$log" || fail 'samples of a view with open places'

cat > Impossible.lean <<'EOF2'
import Functions
example (l : PList) : all_pos l = true := by refute
example (e : Ev) : is_even e = true := by refute
example (l : PList) : all_pos l = false := by refute
EOF2
lake env lean Impossible.lean > "$log" 2>&1 && fail 'false laws'
grep -Eq 'PosNode\(0, nothing\) throws ArgumentError.*condition' "$log" || fail 'refute must say that the constructor throws'
grep -Eq 'no constructor of Even .*condition' "$log" || fail 'refute must say that no constructor makes the value'
[ "$(grep -c 'condition' "$log")" = 2 ] || fail 'the empty list is an ordinary value'
grep -v '^$' "$log" | head -12
echo 'ok    refute says when no constructor makes its counterexample'
