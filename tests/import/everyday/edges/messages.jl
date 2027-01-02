struct Point
    x::Int
    y::Int
end
Point(x::Int) = Point(x, 0)
norm1(p::Point) = abs(p.x) + abs(p.y)
struct Span <: AbstractSet{Int}
    lo::Int
    hi::Int
end
width(s::Span) = s.hi - s.lo
@enum Color red green
closure(x::Int) = (f = y -> y + x; f(2))
total(v::Array{Int,3}) = sum(v)
double(x) = 2x
bytes(x::AbstractString) = ncodeunits(x)
big_sum(x::Int) = Int(big(x) + 1)
exponential(x::Float64) = exp(x)
printed(x::Int) = length(string(x))

# The third power of ten in a table of Base, and a table of this file.
hundred(x::Int) = Int(Base.powers_of_ten[3]) + x
spoil(x::Int) = (Base.powers_of_ten[3] = x % UInt64; x)
const MINE = [1, 2, 3]
mine(x::Int) = MINE[2] + x

# Two methods fit `nothing` equally well.
either(::Union{Nothing,Int}) = 1
either(::Union{Nothing,Missing}) = 2
ambiguous(x::Int) = either(x == 0 ? nothing : x)
