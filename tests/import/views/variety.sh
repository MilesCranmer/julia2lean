#!/usr/bin/env bash
# Usage: variety.sh WORK
# Other shapes of Julia types, and functions beyond those of structures.jl.
set -euo pipefail
work=$1
log=$work/variety.log
mkdir ../Variety
sed '/^defaultTargets/s/"Statements"/"Laws"/' lakefile.toml > ../Variety/lakefile.toml
cp Functions.lean ../Variety/
cd ../Variety
cat > structures.jl <<'EOF2'
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const List = Union{Nothing,ListNode}

first_or(l::List, x::Int) = l isa ListNode ? l.value : x
head(l::List) = l.value
tail(l::List) = l === nothing ? nothing : l.next
second(l::List) = first_or(tail(l), 0)
skip(l::List, n::Int) = l === nothing || n <= 0 ? l : skip(l.next, n - 1)
third(l::List) = first_or(skip(l, 2), -1)
extended(l::List, x::Int) = first_or(ListNode(x, l), 0) + first_or(l, 0)
same_object(a::List, b::List) = a === b

# Loops along a structure
function len_loop(l::List)
    n = 0
    while l !== nothing
        n += 1
        l = l.next
    end
    n
end
function largest(l::List)
    best = typemin(Int)
    while !(l isa Nothing)
        x = l.value
        if x > best
            best = x
        end
        l = l.next
    end
    best
end
function last_value(l::List)
    l === nothing && return 0
    while l.next !== nothing
        l = l.next
    end
    l.value
end
function product(a::List, b::List)
    sum = 0
    while a !== nothing && b !== nothing
        sum += a.value * b.value
        a, b = a.next, b.next
    end
    sum
end
twice(l::List) = 2 * len_loop(l)

# Functions that make new objects
copied(l::List) = l === nothing ? nothing : ListNode(l.value, copied(l.next))
last_of_copy(l::List) = last_value(copied(l))
nth(l::List, n::Int) = n <= 1 ? l.value : nth(l.next, n - 1)
function last_reversed(l::List)
    r = nothing
    while l !== nothing
        r = ListNode(l.value, r)
        l = l.next
    end
    last_value(r)
end
bump(l::List) = l === nothing ? 0 : (l.value += 1; l.value)
even_length(l::List) = l === nothing ? true : odd_length(l.next)
odd_length(l::List) = l === nothing ? false : even_length(l.next)
same_values(a::List, b::List) = a === nothing ? b === nothing :
    b !== nothing && a.value == b.value && same_values(a.next, b.next)
function back(l::List)
    start = l
    while l !== nothing
        l = l.value > 0 ? l.next : start
    end
    0
end

# A parametric abstract type, with a method for each of five subtypes
abstract type Shape{T} end
struct Dot{T} <: Shape{T}
    size::T
end
struct Blank{T} <: Shape{T} end
struct Beside{T} <: Shape{T}
    left::Shape{T}
    middle::Shape{T}
    right::Shape{T}
end
mutable struct Boxed{T} <: Shape{T}
    margin::T
    label::Union{Nothing,Int}
    inner::Shape{T}
end
struct Tagged{T,N} <: Shape{T}
    inner::Shape{T}
end
width(::Blank) = 0
width(s::Dot) = s.size
width(s::Beside) = width(s.left) + width(s.middle) + width(s.right)
width(s::Boxed) = 2 * s.margin + width(s.inner)
width(::Tagged{T,N}) where {T,N} = N
total_width(s::Shape{Int}) = width(s)
dots(s::Shape{Int}) = s isa Dot ? 1 : s isa Beside ? dots(s.left) + dots(s.middle) + dots(s.right) :
    s isa Union{Boxed,Tagged} ? dots(s.inner) : 0

# A new structure, which a function then reads
mirrored(s::Union{Dot,Blank,Tagged}) = s
mirrored(s::Beside) = Beside(mirrored(s.right), mirrored(s.middle), mirrored(s.left))
mirrored(s::Boxed) = mirrored(s.inner)
mirrored_width(s::Shape{Int}) = width(mirrored(s))

# Decisions that depend on the answer of a recursive helper
any_wider(::Blank, w) = false
any_wider(s::Dot, w) = s.size > w
any_wider(s::Beside, w) = any_wider(s.left, w) || any_wider(s.middle, w) || any_wider(s.right, w)
any_wider(s::Boxed, w) = any_wider(s.inner, w)
any_wider(s::Tagged, w) = any_wider(s.inner, w)
fits(s::Shape{Int}, w::Int) = any_wider(s, w) ? 0 : 1
later(l::List, s::Shape{Int}) = l === nothing ? 0 : any_wider(s, len_loop(l.next)) && dots(s) == 1 ? 1 : 2

# Immutable structs inside the fields of an object
struct Weight
    grams::Float64
    exact::Bool
end
struct Link
    weight::Weight
    to::Any
end
mutable struct Chain
    kind::Int8
    link::Link
    pair::Tuple{Int,Union{Nothing,Int}}
end
heaviest(c::Chain) = c.kind == -1 ? c.link.weight.grams : max(c.link.weight.grams, heaviest(c.link.to::Chain))
loose(c::Chain) = c.link.weight.exact

# A concrete immutable type that holds itself
struct Stack
    top::UInt8
    below::Union{Nothing,Stack}
end
height(s::Stack) = s.below === nothing ? 1 : 1 + height(s.below)
EOF2
cat > Views.lean <<'EOF2'
import Julia2Lean

julia_view L for "Union{Nothing,ListNode}" where
  | nil => nothing
  | cons (value : Int64) (next : L) => ListNode(value, next)

julia_view Figure for "Shape{Int}" where
  | dot (size : Int64) => Dot(size)
  | blank => Blank()
  | beside (left middle right : Figure) => Beside(left, middle, right)
  | boxed (margin : Int64) (inner : Figure) => Boxed(margin, _, inner)
  | seven (inner : Figure) => Tagged{Int, 7}(inner)

julia_view Weights for "Chain" where
  | last (grams : Float) => kind = -1, link = Link(Weight(grams, true), _)
  | more (grams : Float) (rest : Weights) => kind = 1, link = Link(Weight(grams, _), rest), pair = (3, nothing)

julia_view Bytes for "Stack" where
  | one (top : UInt8) => below = nothing, top = top
  | push (top : UInt8) (below : Bytes) => Stack(top, below)
EOF2
cat > Laws.lean <<'EOF2'
import Functions

example : first_or .nil 7 = 7 ∧ first_or (.cons 3 .nil) 7 = 3 := by decide
example : head (.cons 3 .nil) = .ok 3 := rfl
example : ∃ e, head .nil = .error e := ⟨_, rfl⟩
example (x y : Int64) (l : L) : second (.cons x (.cons y l)) = y := rfl
example (x : Int64) (l : L) : tail (.cons x l) = l ∧ tail .nil = .nil := ⟨rfl, rfl⟩
example (x : Int64) (l : L) : bump (.cons x l) = (x + 1, .cons (x + 1) l) ∧ bump .nil = (0, .nil) := ⟨rfl, rfl⟩
example : nth (.cons 5 (.cons 9 .nil)) 2 = .ok 9 ∧ ∃ e, nth (.cons 5 .nil) 2 = .error e := ⟨rfl, _, rfl⟩
example : third (.cons 1 (.cons 2 (.cons 3 .nil))) = 3 ∧ third (.cons 1 .nil) = -1 := by decide
example (x y : Int64) (l : L) : extended (.cons y l) x = x + y := rfl
example (x n : Int64) (l : L) : len_loop.loop (.cons x l) n = len_loop.loop l (n + 1) := rfl
example : len_loop (.cons 5 (.cons 6 .nil)) = 2 ∧ twice (.cons 5 .nil) = 2 := by decide
example : largest (.cons 5 (.cons 9 (.cons 7 .nil))) = 9 ∧ largest .nil = Int64.minValue := by decide
example : last_value (.cons 5 (.cons 9 (.cons 7 .nil))) = 7 := by decide
example : product (.cons 5 (.cons 9 .nil)) (.cons 2 .nil) = 10 := by decide
example : last_of_copy (.cons 5 (.cons 9 .nil)) = 9 := by decide
example : last_reversed (.cons 5 (.cons 9 .nil)) = 5 := by decide
example (x y : Int64) (l : L) : even_length (.cons x (.cons y l)) = even_length l := rfl
example (x : Int64) : fits (.beside (.dot x) .blank .blank) x = 1 := by
  simp [fits.eq, fits.any_wider.eq]
example : later (.cons 0 (.cons 0 .nil)) (.dot 2) = 1 ∧ later (.cons 0 .nil) .blank = 2 := by decide
example (a b c : Figure) : mirrored_width.mirrored (.beside a b c) =
    .beside (mirrored_width.mirrored c) (mirrored_width.mirrored b) (mirrored_width.mirrored a) := rfl
example (m : Int64) (a : Figure) : mirrored_width (.boxed m a) = mirrored_width a := rfl
example (x : Int64) (a b : L) : same_values (.cons x a) (.cons x b) = same_values a b := by
  rw [same_values.eq]; simp
theorem len_loop_pass (l : L) (n : Int64) : len_loop.loop l n = n + len_loop.loop l 0 := by
  induction l generalizing n with
  | nil => exact (Int64.add_zero n).symm
  | cons x l ih =>
    show len_loop.loop l (n + 1) = n + len_loop.loop l (0 + 1)
    rw [ih, ih (0 + 1), Int64.zero_add, Int64.add_assoc]
example (m : Int64) (f g : Figure) : total_width (.beside (.boxed m f) .blank (.seven g)) = 2 * m + total_width f + 0 + 7 := rfl
example (f g h : Figure) : dots (.beside f g h) = dots f + dots g + dots h := rfl
example : heaviest (.more 2.5 (.last 1.5)) = 2.5 := by decide
example : height (.push 1 (.push 2 (.one 3))) = 3 := by decide
#check @L.exists
#check @Figure.exists
#check @Weights.exists
#check @Bytes.exists
#print axioms total_width.agrees
#print axioms heaviest.agrees
#print axioms product.agrees
#print axioms last_of_copy.agrees
#print axioms mirrored_width.agrees
#print axioms len_loop_pass
EOF2
lake build > "$log" 2>&1 || { tail -60 "$log"; echo 'FAIL  other shapes of types'; exit 1; }
refused() {
  grep -Eq "$1\\(.*not imported: .*$2" "$log" || { cat "$log"; echo "FAIL  $1 must be refused"; exit 1; }
  echo "ok    $1: $(grep -Eo "$1\\(.*not imported: .*" "$log" | head -1)"
}
echo 'ok    parametric and nested types, three children, literals, loops, and functions that return a part of a list'
refused back 'in a loop that cannot be described: .*not smaller'
refused same_object 'identity'
refused loose 'view leaves open'
for f in total_width.agrees last_of_copy.agrees mirrored_width.agrees heaviest.agrees product.agrees; do
  grep -Fq "'$f' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log" || { echo "FAIL  axioms of $f"; exit 1; }
done
