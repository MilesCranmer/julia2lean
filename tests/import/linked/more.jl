# The list of functions.jl once more: both files have the same Lean type.
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end

# Methods that change a list
function raise!(l::Union{Nothing,ListNode}, d::Int)
    l === nothing && return nothing
    l.value += d
    raise!(l.next, d)
end
setfirst!(l::ListNode, x::Int) = (l.value = x; nothing)
mutable struct Node
    key::Int
    left::Union{Nothing,Node}
    right::Union{Nothing,Node}
end
function raise_all!(t::Union{Nothing,Node}, d::Int)
    t === nothing && return nothing
    t.key += d
    raise_all!(t.left, d)
    raise_all!(t.right, d)
end

# Methods that can throw
nth(l::Union{Nothing,ListNode}, n::Int) = n <= 1 ? l.value : nth(l.next, n - 1)
setat(l::Union{Nothing,ListNode}, n::Int, x::Int) =
    n <= 1 ? ListNode(x, l.next) : ListNode(l.value, setat(l.next, n - 1, x))

# A list of structs, enums, unions and text, and one of any type
struct Place
    x::Float64
    y::Float64
end
@enum Color red green
mutable struct Stop
    at::Place
    color::Color
    tag::Union{Nothing,Int}
    name::String
    next::Union{Nothing,Stop}
end
beyond(s::Union{Nothing,Stop}, p::Place) = s === nothing ? false : s.at.x > p.x || beyond(s.next, p)
tags(s::Union{Nothing,Stop}) = s === nothing ? 0 : (s.tag === nothing ? 0 : s.tag) + tags(s.next)

struct Cons{T}
    head::T
    tail::Union{Nothing,Cons{T}}
end
doubled(l::Union{Nothing,Cons{Int}}) = l === nothing ? nothing : Cons(2 * l.head, doubled(l.tail))

# Tuples of values that can have several types
struct Quad
    value::Int
    kids::Tuple{Union{Nothing,Quad},Union{Nothing,Quad}}
end
entries(q::Union{Nothing,Quad}) = q === nothing ? 0 : 1 + entries(q.kids[1]) + entries(q.kids[2])
mirror(q::Union{Nothing,Quad}) = q === nothing ? nothing : Quad(q.value, (mirror(q.kids[2]), mirror(q.kids[1])))

abstract type Shape end
struct Dot <: Shape
    size::Int
end
struct Duo <: Shape
    parts::Tuple{Shape,Shape}
end
area(s::Shape) = s isa Dot ? s.size : area(s.parts[1]) + area(s.parts[2])
duo(a::Shape, b::Shape) = Duo((a, b))

# Results with several types, and pairs
key_or_nothing(l::Union{Nothing,ListNode}, k::Int) =
    l === nothing ? nothing : l.value >= k ? l.value : key_or_nothing(l.next, k)
has_from(l::Union{Nothing,ListNode}, k::Int) = key_or_nothing(l, k) !== nothing
find(l::Union{Nothing,ListNode}, x::Int) = l === nothing ? nothing : l.value == x ? l : find(l.next, x)
split_first(l::Union{Nothing,ListNode}) = l === nothing ? (0, nothing) : (l.value, l.next)
take_first(l::Union{Nothing,ListNode}) = l === nothing ? nothing : (l.value, l.next)
function search(l::Union{Nothing,ListNode}, k::Int)
    while l !== nothing
        l.value >= k && return l.value
        l = l.next
    end
    nothing
end
label(l::Union{Nothing,ListNode}) = l === nothing ? "none" : l.value
three(l::ListNode) = (l.value, 1, l.next)

# Vectors next to a list
from_vector(v::Vector{Int}) = isempty(v) ? nothing : ListNode(v[1], nothing)
to_vector(l::ListNode) = [l.value]

# A type that holds itself in a vector
struct Many
    parts::Vector{Many}
end
parts(m::Many) = length(m.parts)
