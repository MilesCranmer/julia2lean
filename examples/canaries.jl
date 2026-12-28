using Random

struct CanaryFrac <: Real
    num::Int64
    den::Int64
end
Base.decompose(x::CanaryFrac) = (x.num, 0, x.den)
Base.isequal(x::CanaryFrac, y::CanaryFrac) = x.num * y.den == y.num * x.den
Base.isequal(x::CanaryFrac, y::Integer) = x.num == y * x.den
Base.isequal(y::Integer, x::CanaryFrac) = isequal(x, y)

trydiv(a::Int, b::Int) = try div(a, b) catch e; e isa DivideError ? -1 : -2 end
refbump(n::Int) = (r = Ref(n); r[] += 1; r[])

const J2L_ENTRIES = [
    Tuple{typeof(hash), CanaryFrac}, Tuple{typeof(hash), Int64},
    Tuple{typeof(isequal), CanaryFrac, Int64},
    Tuple{typeof(//), Int8, Complex{Int8}},
    Tuple{typeof(gcd), Int64, Int64}, Tuple{typeof(trydiv), Int, Int},
    Tuple{typeof(refbump), Int},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
push!(J2L_CALLS, ("canary fractional hash", hash, (CanaryFrac(typemin(Int64), typemin(Int64)),)))
push!(J2L_CALLS, ("canary integer hash", hash, (1,)))
push!(J2L_CALLS, ("canary equality", isequal, (CanaryFrac(typemin(Int64), typemin(Int64)), 1)))
push!(J2L_CALLS, ("canary division", //, (Int8(8), Complex{Int8}(0, 100))))
let rng = Random.Xoshiro(20261031)
    for i in 1:200
        for (label, n, d, y) in (
            ("wide", rand(rng, Int64), rand(rng, Int64), rand(rng, Int64)),
            ("small", Int64(rand(rng, Int8)), Int64(rand(rng, Int8)), Int64(rand(rng, Int8))),
        )
            x = CanaryFrac(n, d)
            push!(J2L_CALLS, ("fractional hash $label $i", hash, (x,)))
            push!(J2L_CALLS, ("fractional equality $label $i", isequal, (x, y)))
        end
        push!(J2L_CALLS, ("integer hash $i", hash, (rand(rng, Int64),)))
        push!(J2L_CALLS, ("division $i", //, (rand(rng, Int8), Complex{Int8}(rand(rng, Int8), rand(rng, Int8)))))
        push!(J2L_CALLS, ("gcd wide $i", gcd, (rand(rng, Int64), rand(rng, Int64))))
        push!(J2L_CALLS, ("gcd small $i", gcd, (Int64(rand(rng, Int8)), Int64(rand(rng, Int8)))))
        push!(J2L_CALLS, ("trydiv $i", trydiv, (Int64(rand(rng, Int8)), Int64(rand(rng, Int8(-8):Int8(8))))))
        push!(J2L_CALLS, ("refbump $i", refbump, (rand(rng, Int64),)))
    end
end
