# `good`, `anything`, `ornothing` and `contents` must be imported. Every other method must be refused by name, with a
# reason, in bounded time, and must leave nothing behind in Lean.
good(x::Int) = x + 1
anything(x) = x
ornothing(x::Int) = x > 0 ? x : nothing
contents(x::Ref) = x[]

printed(x::Int) = length(string(x))
total(v::Array{Int,3}) = sum(v)
entries(x::AbstractDict) = length(x)
either(x::Int) = x > 0 ? x : sin
exact(a::Int, b::Int) = big(a) + big(b) > 0
