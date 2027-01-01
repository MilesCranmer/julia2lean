parity(x::Int) = isodd(x) ? "odd" : "even"
direction(x::Int) = x > 0 ? :up : :down
sum_and_difference(a::Int, b::Int) = (a + b, a - b)
labelled(x::Int) = x > 3 ? ("big \$ é", x, nothing) : ("small", 0, nothing)
half_and_sign(x::Float64) = (x / 2.0, x < 0.0)
forget(x::Int) = nothing
checked_pair(x::Int) = x > 0 ? (x, "ok") : throw(ArgumentError("not positive"))
right_nested(x::Int) = (x, (x, x))
right_type(x::Int) = (x, (x, Int))
or_nothing(x::Int) = x > 0 ? x : nothing
or_type(x::Int) = x > 0 ? x : Int

ones_in(x::Int) = count_ones(x)
leading(x::UInt32) = leading_zeros(x)
trailing(x::Int16) = trailing_zeros(x)
swapped(x::UInt64) = bswap(x)
power_of_two(x::Int) = ispow2(x)
percent(a::Int, b::Int) = 100 * a / b

from_zeros(x::Int) = (v = zeros(Int, 3); v[1] = x; sum(v))
code_unit(x::Int) = codeunit("abc", 1) + x
squares(n::Int) = (v = [i^2 for i in 1:3]; v[2] + n)

# Julia compares `Type{Int}` itself with a bound, and can choose a larger type for a variable than that of the argument.
of_type(::Any) = 0
of_type(::T) where {T<:Type{Int}} = 1
picks_type(x::Int) = x == 987654321 ? of_type(Int) : 0
between(::Any) = 0
between(::T) where {Int<:T<:Real} = 1
picks_between(x::Float64) = x == 987654321.0 ? between(x) : 0
together(::Any, ::Any) = 0
together(::T, ::S) where {S,T<:S} = 1
picks_together(x::Int) = x == 987654321 ? together(x, 2.0) : 0
picks_same(x::Int) = together(x, 2)
defined_twice(::T) where {S,T} = 1
defined_twice(::T) where T = 2
runs_newer(x::Int) = defined_twice(x)

# Julia compares each member of a union with fresh variables, and writes the parameter `Type{<:Any}` as `Type`.
union_below(x::Int) = x == 987654321 ? Union{Type{Int}, Type{Float64}} <: Type : false
same_vector(::Any, ::Any, ::Any) = 0
same_vector(::T, ::T, ::Type{T}) where {T} = 1
invokes(x::Int) = x == 987654321 ? Core.invoke(same_vector, Tuple{Vector{Int}, Vector{Float64}, Type{Vector}}, [1], [1.0], Vector) : 0
parameter(::Type{T}) where {T} = T
names_type(x::Int) = x == 987654321 ? Core.invoke(parameter, Tuple{Type{Type{<:Any}}}, Type{<:Any}) === Type : false
same_object(x::Int) = x == 987654321 ? Ref{Vector{<:Any}} === Ref{Vector} : false
redefined(x::Int) = x + 1
redefined(x::Int) = x + 2
ring(i::Int) = (10, 20, 30, 40)[mod1(i, 4)]
