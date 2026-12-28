using Random

# Calls through invokelatest, splatting of general iterables, keyword calls, an
# optionally generated function, String hashing and subtyping, built from scalar
# arguments and returning scalars or tuples of them.
latestabs(x::Int) = Base.invokelatest(abs, x)
splatgen(n::Int8) = max(0, (i * i for i in 1:n)...)
splatrange(n::Int8) = +(0, 0, 1:n...)
splatfilter(n::Int8) = length(tuple(Iterators.filter(iseven, 1:n)...))
ntup(x::Int) = ntuple(i -> i * x, Val(3))
kwsort(a::Int, b::Int, c::Int) = Tuple(sort([a, b, c]; rev=true))
kwround(x::Float64) = round(x; digits=2)
hashstr(x::Int) = hash(string(x))
const TYPES = Any[Int, Integer, Real, Any, Union{}, Vector{Int}, AbstractVector{Int},
    Vector{<:Integer}, AbstractArray, Tuple{Int,Int}, Tuple{Vararg{Int}}, NTuple{2,Integer},
    Union{Int,String}, Type{Int}, DataType, Pair{Int,String}, Complex, Complex{Int},
    Ref{Int}, Base.RefValue{Int}]
issub(i::Int8, j::Int8) = TYPES[i] <: TYPES[j]
fma64(x::Float64, y::Float64, z::Float64) = fma(x, y, z)
fma32(x::Float32, y::Float32, z::Float32) = fma(x, y, z)
addnan(x::Float64, y::Float64) = x + y
const POOL = [0.0, -0.0, 1.0, -1.0, 0.1, 1/3, prevfloat(1.0), nextfloat(1.0), 1.0 + 2^-52,
    1.0 - 2^-53, 2.0^-1074, 3 * 2.0^-1074, floatmin(Float64), 1e308, -1e308, floatmax(Float64),
    Inf, -Inf, NaN, reinterpret(Float64, 0x7ff0000000000001), reinterpret(Float64, 0xfff8000000000123)]

const J2L_ENTRIES = [
    Tuple{typeof(latestabs), Int}, Tuple{typeof(splatgen), Int8},
    Tuple{typeof(splatrange), Int8}, Tuple{typeof(splatfilter), Int8},
    Tuple{typeof(ntup), Int}, Tuple{typeof(kwsort), Int, Int, Int},
    Tuple{typeof(kwround), Float64}, Tuple{typeof(hashstr), Int},
    Tuple{typeof(issub), Int8, Int8}, Tuple{typeof(fma64), Float64, Float64, Float64},
    Tuple{typeof(fma32), Float32, Float32, Float32}, Tuple{typeof(addnan), Float64, Float64},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261103)
    for i in 1:100
        push!(J2L_CALLS, ("latestabs $i", latestabs, (rand(rng, (rand(rng, Int), typemin(Int), -3, 0)),)))
        push!(J2L_CALLS, ("splatgen $i", splatgen, (rand(rng, Int8(-2):Int8(12)),)))
        push!(J2L_CALLS, ("splatrange $i", splatrange, (rand(rng, Int8(-2):Int8(20)),)))
        push!(J2L_CALLS, ("splatfilter $i", splatfilter, (rand(rng, Int8(-2):Int8(20)),)))
        push!(J2L_CALLS, ("ntup $i", ntup, (rand(rng, (rand(rng, Int), rand(rng, -5:5))),)))
        push!(J2L_CALLS, ("kwsort $i", kwsort, (rand(rng, -9:9), rand(rng, -9:9), rand(rng, Int))))
        push!(J2L_CALLS, ("kwround $i", kwround, (rand(rng, (randn(rng), 1.005, -2.675, 1e300, NaN, -0.0, 0.125)),)))
        push!(J2L_CALLS, ("hashstr $i", hashstr, (rand(rng, (rand(rng, Int), rand(rng, -20:20))),)))
        push!(J2L_CALLS, ("issub $i", issub, (rand(rng, Int8(1):Int8(20)), rand(rng, Int8(1):Int8(20)))))
        pick() = rand(rng) < 0.3 ? randn(rng) * 2.0^rand(rng, -60:60) : rand(rng, POOL)
        push!(J2L_CALLS, ("fma64 $i", fma64, (pick(), pick(), pick())))
        push!(J2L_CALLS, ("fma32 $i", fma32, (Float32(pick()), Float32(pick()), Float32(pick()))))
        push!(J2L_CALLS, ("addnan $i", addnan, (pick(), pick())))
    end
end

# Reflection: `applicable` (ambiguous calls included), calls in a given world, the
# world counter, global definedness, and the world an `UndefVarError` records.
amb(::Int, ::Any) = 1
amb(::Any, ::Int) = 2
const FUNCS = Any[+, abs, length, isempty, sin, string, amb]
const ARGSETS = Any[(), (1,), (1, 2), ([1, 2],), ("ab",), (1.0,), (Int8(3), 2.5), (1, "a")]
isapp(i::Int8, j::Int8) = applicable(FUNCS[i], ARGSETS[j]...)
inworld(x::Int, latest::Bool) = Base.invoke_in_world(latest ? typemax(UInt) : Base.get_world_counter(), abs, x)
getworld(x::Int) = (Base.get_world_counter(), Base.tls_world_age(), x)
hasglobals(x::Int) = (isdefinedglobal(Base, :sum), isdefinedglobal(Base, :sum, true, :unordered), x)
# `isdefinedglobal(Main, :sum, false)` is left out: inference folds it to `true`, unlike
# the builtin (DESIGN.md, section 3.7).
hasimported(x::Int) = (isdefinedglobal(Base, :sum, false), isdefinedglobal(Base.Math, :sin, false),
    isdefinedglobal(Base.Math, :sin), isdefinedglobal(Main, :sum),
    isdefinedglobal(Base, :j2l_undefined, false), isdefined(Base, :j2l_undefined), x)
uvworld(x::Int) = (UndefVarError(:x).world == Base.tls_world_age(), x)
append!(J2L_ENTRIES, [Tuple{typeof(isapp), Int8, Int8}, Tuple{typeof(inworld), Int, Bool},
    Tuple{typeof(getworld), Int}, Tuple{typeof(hasglobals), Int}, Tuple{typeof(hasimported), Int},
    Tuple{typeof(uvworld), Int}])
let rng = Random.Xoshiro(20261104)
    for i in 1:50
        push!(J2L_CALLS, ("isapp $i", isapp, (rand(rng, Int8(1):Int8(length(FUNCS))), rand(rng, Int8(1):Int8(length(ARGSETS))))))
        push!(J2L_CALLS, ("inworld $i", inworld, (rand(rng, (rand(rng, Int), typemin(Int))), rand(rng, Bool))))
        push!(J2L_CALLS, ("getworld $i", getworld, (i,)))
        push!(J2L_CALLS, ("hasglobals $i", hasglobals, (i,)))
        push!(J2L_CALLS, ("hasimported $i", hasimported, (i,)))
        push!(J2L_CALLS, ("uvworld $i", uvworld, (i,)))
    end
end

# Subtyping over every pair of a list of quantified, Vararg and union types.
const QTYPES = Any[Vector{<:Integer}, AbstractArray, AbstractVector, AbstractArray{<:Real},
    Vector, Array{T,1} where T<:Signed, Tuple{Vararg{Int}}, Tuple{Int, Vararg{Int}},
    Tuple{Vararg{Integer}}, NTuple{N,Int} where N, Tuple{}, Tuple{Int}, Ref{<:Integer},
    Union{Vector{<:Integer}, Nothing}, Type{<:Integer}, Pair{<:Integer, String}, Pair,
    Complex{<:Integer}, Integer, Any]
qsub(i::Int8, j::Int8) = QTYPES[i] <: QTYPES[j]
push!(J2L_ENTRIES, Tuple{typeof(qsub), Int8, Int8})
for i in 1:length(QTYPES), j in 1:length(QTYPES)
    push!(J2L_CALLS, ("qsub $i $j", qsub, (Int8(i), Int8(j))))
end

# `===` over quantified types that differ only in their variables' names or
# identities (`Vector{<:Integer}` written twice gets two differently named variables).
const ETYPES = Any[Vector{T} where T, Vector{S} where S, Vector, Vector{<:Integer}, Vector{<:Integer},
    Union{Vector{T} where T, Int}, Union{Vector{S} where S, Int}, Tuple{Vararg{Int}},
    NTuple{N,Int} where N, NTuple{M,Int} where M, Pair{A,B} where B where A, Pair,
    Tuple{Val{N}, Vararg{Int,N}} where N]
tyegal(i::Int8, j::Int8) = ETYPES[i] === ETYPES[j]
push!(J2L_ENTRIES, Tuple{typeof(tyegal), Int8, Int8})
for i in 1:length(ETYPES), j in 1:length(ETYPES)
    push!(J2L_CALLS, ("tyegal $i $j", tyegal, (Int8(i), Int8(j))))
end
