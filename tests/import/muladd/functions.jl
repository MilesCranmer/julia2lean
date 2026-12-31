# `muladd(x, y, z)` rounds once or twice. Julia leaves the choice to the compiler, for each call that runs.

once(x::Float64, y::Float64, z::Float64) = muladd(x, y, z)
once32(x::Float32, y::Float32, z::Float32) = muladd(x, y, z)
quadratic(x::Float64) = evalpoly(x, (1.0, 2.0, 3.0))
branch(x::Float64) = x > 0 ? muladd(x, x, 1.0) + 1.0 : muladd(x, 2.0, muladd(x, x, 3.0))
# An argument with the name that the choice has in Lean.
clash(fused::Float64) = muladd(fused, fused, 1.0)

function horner(x::Float64, n::Int)
    s = 0.0
    for i in 1:n
        s = muladd(s, x, 1.0)
    end
    return s
end
recurse(x::Float64, n::Int) = n <= 0 ? 1.0 : muladd(x, recurse(x, n - 1), 1.0)

# No choice can change these results.
unused(x::Float64) = (muladd(x, x, x); x + 1.0)
integers(a::Int, b::Int, c::Int) = muladd(a, b, c)
