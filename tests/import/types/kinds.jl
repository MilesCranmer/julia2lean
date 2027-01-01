# A plain, a nested and a generic struct.
struct Rect; w::Int; h::Int; end
area(r::Rect) = r.w * r.h
grow(r::Rect, k::Int) = Rect(r.w * k, r.h * k)
struct Frame; outer::Rect; inner::Rect; end
border(f::Frame) = area(f.outer) - area(f.inner)
struct Box{T}; lo::T; hi::T; end
width(b::Box{T}) where {T} = b.hi - b.lo

# Types of Base.
conjugate(z::Complex{Int}) = conj(z)
negate(q::Rational{Int}) = -q
span(r::UnitRange{Int}) = last(r) - first(r)
turned(p::Pair{Int,Float64}) = p.second => p.first
named(a::Int) = (x = a, y = a > 0)
chosen(p::NamedTuple{(:x,:y),Tuple{Int,Bool}}) = p.y ? p.x : 0
swap(t::Tuple{Int,Float64}) = (t[2], t[1])
isletter_(c::Char) = 'a' <= c <= 'z'
nothing_at(x::Int) = nothing

# Types with several constructors.
@enum Color red green=5 blue
turn(c::Color) = c == red ? green : c == green ? blue : red
orzero(x::Union{Nothing,Int}) = x === nothing ? 0 : x
half(x::Int) = iseven(x) ? x ÷ 2 : nothing
abstract type Shape end
struct Circle <: Shape; r::Int; end
struct Square <: Shape; s::Int; end
measure(c::Circle) = 3 * c.r * c.r
measure(s::Square) = s.s * s.s
total(a::Shape) = measure(a) + 1

# An untyped method and one with keywords.
twice(x) = x + x
clampto(x::Int; lo::Int=0, hi=10) = x < lo ? lo : x > hi ? hi : x

# A mutable struct: read, changed and returned.
mutable struct Counter; n::Int; end
count(c::Counter) = c.n
bump!(c::Counter) = (c.n += 1; c)
reset!(c::Counter, n::Int) = (c.n = n; nothing)
take!(c::Counter) = (n = c.n; c.n = 0; n)

# A callable struct, a type as an argument, any number of arguments, and a tuple in a tuple.
struct Line; a::Int; b::Int; end
(l::Line)(x::Int) = l.a * x + l.b
origin(::Type{Rect}, w::Int) = Rect(w, 0)
last_of(xs::Int...) = xs[end]
inner(t::Tuple{Int,Tuple{Bool,Int}}) = t[2]
