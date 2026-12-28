using Random

# Each function builds its arrays from scalar arguments and returns a scalar or a tuple of
# scalars, so real Julia's result can be recorded and compared.
vecsum(a::Int, b::Int, c::Int) = sum([a, b, c])
vecindex(i::Int) = [10, 20, 30][i]
aliasset(x::Int) = (a = [1, 2, 3]; b = a; b[2] = x; a[2])
copyset(x::Int) = (a = [1, 2, 3]; b = copy(a); b[2] = x; (a[2], b[2]))
pushsum(n::Int8) = (v = Int[]; for i in 1:n push!(v, i) end; (length(v), sum(v)))
popsum(n::Int8) = (v = collect(1:Int(n)); s = 0; while !isempty(v) s += pop!(v) end; s)
fillsum(n::Int8, x::Int16) = sum(fill(x, Int(n)))
vecequal(a::Int, b::Int) = [a, b] == [b, a]
vecmax(a::Float64, b::Float64, c::Float64) = maximum([a, b, c])
revfirst(a::Int, b::Int, c::Int) = first(reverse!([a, b, c]))
matsum(a::Int, b::Int) = (m = zeros(Int, 2, 3); m[2, 3] = a; m[1, 2] = b; (sum(m), m[2, 3], m[5]))

const J2L_ENTRIES = [
    Tuple{typeof(vecsum), Int, Int, Int}, Tuple{typeof(vecindex), Int},
    Tuple{typeof(aliasset), Int}, Tuple{typeof(copyset), Int},
    Tuple{typeof(pushsum), Int8}, Tuple{typeof(popsum), Int8},
    Tuple{typeof(fillsum), Int8, Int16}, Tuple{typeof(vecequal), Int, Int},
    Tuple{typeof(vecmax), Float64, Float64, Float64}, Tuple{typeof(revfirst), Int, Int, Int},
    Tuple{typeof(matsum), Int, Int},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261101)
    for i in 1:100
        push!(J2L_CALLS, ("vecsum $i", vecsum, (rand(rng, Int), rand(rng, Int), rand(rng, Int))))
        push!(J2L_CALLS, ("vecindex $i", vecindex, (rand(rng, -1:4),)))
        push!(J2L_CALLS, ("aliasset $i", aliasset, (rand(rng, Int),)))
        push!(J2L_CALLS, ("copyset $i", copyset, (rand(rng, Int),)))
        push!(J2L_CALLS, ("pushsum $i", pushsum, (rand(rng, Int8(-2):Int8(40)),)))
        push!(J2L_CALLS, ("popsum $i", popsum, (rand(rng, Int8(-2):Int8(20)),)))
        push!(J2L_CALLS, ("fillsum $i", fillsum, (rand(rng, Int8(-2):Int8(20)), rand(rng, Int16))))
        push!(J2L_CALLS, ("vecequal $i", vecequal, (rand(rng, -2:2), rand(rng, -2:2))))
        push!(J2L_CALLS, ("vecmax $i", vecmax, (rand(rng, (randn(rng), NaN, -0.0, 0.0, Inf)), randn(rng), rand(rng, (randn(rng), NaN, -0.0)))))
        push!(J2L_CALLS, ("revfirst $i", revfirst, (rand(rng, Int), rand(rng, Int), rand(rng, Int))))
        push!(J2L_CALLS, ("matsum $i", matsum, (rand(rng, Int), rand(rng, Int))))
    end
end
