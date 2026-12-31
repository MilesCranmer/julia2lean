# `good` must be imported. Every other method must be refused by name, with a reason, in
# bounded time, and must leave nothing behind in Lean.
good(x::Int) = x + 1

printed(x::Int) = length(string(x))
total(v::Vector{Int}) = sum(v)
anything(x) = x
either(x::Int) = x > 0 ? x : nothing
exact(a::Int, b::Int) = big(a) + big(b) > 0
