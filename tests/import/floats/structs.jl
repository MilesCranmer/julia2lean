# Comparisons of structs with floats. `==` of a struct without a method of its own compares the bits of its fields, and
# Julia does not fix the bits of a NaN. A fixed number that is not a NaN has one encoding.

struct Spot
    x::Float64
    y::Float64
end
at_origin(p::Spot) = p == Spot(0.0, 0.0)
not_origin(p::Spot) = p != Spot(0.0, 0.0)
at_minus_zero(p::Spot) = p === Spot(-0.0, 0.0)
equal_spot(p::Spot) = isequal(p, Spot(1.0, 2.0))
sum_zero(a::Float64, b::Float64) = Spot(a + b, -a) == Spot(0.0, 1.0)
moved_home(p::Spot) = p == Spot(0.0, 0.0) ? Spot(1.0, 1.0) : p
is_one(x::Float64) = x === 1.0

struct Part
    size::Float32
    count::Int
end
struct Kit
    spot::Spot
    part::Part
end
is_standard(k::Kit) = k == Kit(Spot(0.0, 0.0), Part(1.0f0, 3))

# With a method of its own, `==` compares numbers.
struct Place
    x::Float64
    y::Float64
end
Base.:(==)(a::Place, b::Place) = a.x == b.x && a.y == b.y
same_place(a::Place, b::Place) = a == b
at_centre(a::Place) = a == Place(0.0, 0.0)

# These depend on the bits of a NaN.
same_spot(p::Spot, q::Spot) = p == q
same_bits(x::Float64, y::Float64) = x === y
at_nan(p::Spot) = p === Spot(NaN, 0.0)

# Everyday functions on floats.
sorted(a::Float64, b::Float64, c::Float64) = sort((a, b, c))
ends(a::Float64, b::Float64) = minmax(a, b)
clamped(x::Float64) = clamp(x, 0.0, 1.0)
signed(x::Float64) = sign(x)
equal(a::Float64, b::Float64) = isequal((a, 1.0), (b, 1.0))
before(a::Float64, b::Float64) = isless(a, b)
