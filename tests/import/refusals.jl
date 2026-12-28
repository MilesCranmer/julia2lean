# `good` must be imported. Every other method must be refused by name, with a reason, in
# bounded time, and must leave nothing behind in Lean.
good(x::Int) = x + 1

square(x::Float64) = x * x + 1.0
total(v::Vector{Int}) = sum(v)
anything(x) = x
fact(n::Int) = n <= 1 ? 1 : n * fact(n - 1)
exact(a::Int, b::Int) = big(a) + big(b) > 0
