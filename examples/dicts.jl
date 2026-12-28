using Random

# Dict, Set, hashing and string calls built from scalar arguments, returning scalars,
# strings or tuples of them, so real Julia's result can be recorded and compared.
dictcount(a::Int, b::Int, c::Int) =
    (d = Dict{Int,Int}(); for x in (a, b, c) d[x] = get(d, x, 0) + 1 end; (length(d), d[a]))
dictdelete(a::Int, b::Int) =
    (d = Dict(a => 1, b => 2); delete!(d, a); (length(d), haskey(d, b), get(d, a, -1)))
dictgrow(n::Int8) = (d = Dict{Int,Int}(); for i in 1:n d[i * 7919] = i end; (length(d), sum(values(d))))
setunique(a::Int, b::Int, c::Int) = length(Set([a, b, c]))
hashint(x::Int) = hash(x)
hashfloat(x::Float64) = hash(x)
hashtuple(a::Int, b::Int) = hash((a, b))
strdec(x::Int) = string(x)
strcat(a::Int, b::Int) = string(a, "-", b)
strroundtrip(x::Int) = parse(Int, string(x)) == x
strcmp(a::Int, b::Int) = cmp(string(a), string(b))
strrepeat(n::Int8) = length(repeat("ab", n))

const J2L_ENTRIES = [
    Tuple{typeof(dictcount), Int, Int, Int}, Tuple{typeof(dictdelete), Int, Int},
    Tuple{typeof(dictgrow), Int8}, Tuple{typeof(setunique), Int, Int, Int},
    Tuple{typeof(hashint), Int}, Tuple{typeof(hashfloat), Float64},
    Tuple{typeof(hashtuple), Int, Int}, Tuple{typeof(strdec), Int},
    Tuple{typeof(strcat), Int, Int}, Tuple{typeof(strroundtrip), Int},
    Tuple{typeof(strcmp), Int, Int}, Tuple{typeof(strrepeat), Int8},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261102)
    for i in 1:100
        push!(J2L_CALLS, ("dictcount $i", dictcount, (rand(rng, -2:2), rand(rng, -2:2), rand(rng, -2:2))))
        push!(J2L_CALLS, ("dictdelete $i", dictdelete, (rand(rng, -2:2), rand(rng, -2:2))))
        push!(J2L_CALLS, ("dictgrow $i", dictgrow, (rand(rng, Int8(-2):Int8(40)),)))
        push!(J2L_CALLS, ("setunique $i", setunique, (rand(rng, -2:2), rand(rng, -2:2), rand(rng, -2:2))))
        push!(J2L_CALLS, ("hashint $i", hashint, (rand(rng, (rand(rng, Int), rand(rng, -3:3), typemin(Int), typemax(Int))),)))
        push!(J2L_CALLS, ("hashfloat $i", hashfloat, (rand(rng, (randn(rng), NaN, -0.0, 0.0, Inf, 1.0, 2.0^63, -2.0^63, 0.5)),)))
        push!(J2L_CALLS, ("hashtuple $i", hashtuple, (rand(rng, Int), rand(rng, -3:3))))
        push!(J2L_CALLS, ("strdec $i", strdec, (rand(rng, (rand(rng, Int), rand(rng, -20:20), typemin(Int))),)))
        push!(J2L_CALLS, ("strcat $i", strcat, (rand(rng, -20:20), rand(rng, Int))))
        push!(J2L_CALLS, ("strroundtrip $i", strroundtrip, (rand(rng, (rand(rng, Int), typemin(Int), typemax(Int))),)))
        push!(J2L_CALLS, ("strcmp $i", strcmp, (rand(rng, -20:20), rand(rng, -20:20))))
        push!(J2L_CALLS, ("strrepeat $i", strrepeat, (rand(rng, Int8(-2):Int8(30)),)))
    end
end
