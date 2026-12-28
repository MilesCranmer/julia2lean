using Random

# Sorting, searching, reductions, ranges, iterators, views and set operations on
# vectors built inside each call from a seed (the element type and operation are
# picked by index), returning scalars or tuples so real Julia's result can be recorded
# and compared.
const ETYPES = (Int64, Int8, UInt16, Float64, Float32)
const FVALS = (NaN, -0.0, 0.0, Inf, -Inf, 1.0, -1.0, 0.5, 2.0, 3.0, -2.5, 1.0e300, -1.0e-300, 7.0, 7.0, 1.5)

# `n` elements of `ETYPES[k]` from a linear congruential sequence started at `s`, drawn
# from few values so that ties, duplicates, signed zeros and NaNs occur.
function seeded(k::Int8, n::Int8, s::Int)
    T = ETYPES[k]
    v = Vector{T}(undef, clamp(n, 0, 12))
    x = s % UInt64
    for i in eachindex(v)
        x = x * 0x5851f42d4c957f2d + 0x14057b7ef767814f
        r = Int(x >> 60)
        v[i] = T <: AbstractFloat ? T(FVALS[r+1]) : T <: Signed ? (r - 8) % T : r % T
    end
    v
end

const SORTS = (sort, v -> sort(v; rev=true), v -> sort(v; alg=InsertionSort),
    v -> sort(v; alg=MergeSort), v -> sort(v; alg=QuickSort), sortperm, v -> sortperm(v; rev=true),
    v -> sortperm(v; alg=MergeSort), v -> sort(v; by=abs), v -> sort(v; lt=(a, b) -> a > b),
    v -> sort(v; alg=Base.Sort.ScratchQuickSort()), v -> sort(v; by=x -> x % 3, alg=MergeSort),
    unique, reverse, v -> sort!(view(copy(v), 2:length(v))), v -> (w = copy(v); sort!(w; rev=true); w))
sorted(k::Int8, o::Int8, n::Int8, s::Int) = Tuple(SORTS[o](seeded(k, n, s)))
const SEARCHES = (issorted, allunique, v -> partialsort(v, cld(length(v), 2)),
    v -> searchsorted(sort(v), v[1]), v -> searchsortedfirst(sort(v), zero(eltype(v))),
    v -> searchsortedlast(sort(v), one(eltype(v))), v -> insorted(v[end], sort(v)),
    v -> findfirst(iszero, v), v -> findlast(x -> x > 1, v), v -> findnext(isone, v, 2),
    v -> findprev(x -> x < 0, v, length(v)), v -> Tuple(findall(x -> x >= 1, v)),
    v -> count(isequal(v[1]), v), v -> issorted(v; rev=true), v -> argmax(v), v -> argmin(v),
    v -> findmax(v), v -> findmin(v), v -> extrema(v), v -> (v[1] in v, NaN in v, -0.0 in v))
searched(k::Int8, o::Int8, n::Int8, s::Int) = SEARCHES[o](seeded(k, n, s))
const REDUCES = (sum, prod, maximum, minimum, v -> Tuple(cumsum(v)), v -> Tuple(accumulate(-, v)),
    v -> foldl(-, v), v -> foldr(-, v), v -> reduce(max, v), v -> mapreduce(abs2, +, v),
    v -> sum(v; init=zero(eltype(v))), v -> maximum(abs, v), v -> sum(x -> x * x, v),
    v -> Tuple(diff(v)), v -> Tuple(sum(reshape(v, 2, :); dims=1)),
    v -> Tuple(maximum(reshape(v, :, 2); dims=2)), v -> Tuple(cumprod(v)), v -> any(x -> x < 0, v),
    v -> all(isfinite, v), v -> sum(Float64, v), v -> prod(x -> x + 1, v; init=one(eltype(v))),
    v -> Tuple(extrema(reshape(v, 2, :); dims=2)), v -> minimum(v; init=typemax(eltype(v))))
reduced(k::Int8, o::Int8, n::Int8, s::Int) = REDUCES[o](seeded(k, n, s))
const RTYPES = (Int8, Int64, UInt8, Float64)
const RANGES = (r -> (first(r), last(r), length(r), step(r)), sum, maximum, r -> r[2],
    r -> Tuple(reverse(r)), r -> (3 in r, -1 in r), r -> findfirst(==(2), r),
    r -> searchsortedfirst(r, 1), r -> (s = r .+ 1; (first(s), last(s), length(s))),
    r -> (s = intersect(r, 0:2:20); (first(s), length(s))), r -> Tuple(r[2:end]),
    r -> (s = 2 .* r; (first(s), step(s), length(s))), r -> isempty(r), r -> hash(r) == hash(collect(r)),
    r -> r == collect(r), r -> Tuple(r), r -> (s = -r; (first(s), last(s))), r -> sum(abs, r))
ranged(k::Int8, o::Int8, a::Int8, st::Int8, b::Int8) =
    (T = RTYPES[k]; c = x -> T <: Integer ? x % T : T(x); RANGES[o](c(a):c(st):c(b)))
const FRANGES = (r -> (length(r), first(r), last(r)), r -> Tuple(r), sum, r -> r[end],
    r -> Tuple(reverse(r)), r -> (0.3 in r, findfirst(==(0.3), r)), r -> Tuple(r .* 3))
franged(o::Int8, a::Int8, st::Int8, b::Int8, d::Int8) = FRANGES[o](a / d:st / d:b / d)
const LRANGES = (r -> Tuple(r), r -> (first(r), last(r), length(r)), r -> r[2], sum,
    r -> Tuple(reverse(r)), r -> step(r))
lranged(o::Int8, a::Float64, b::Float64, n::Int8) = LRANGES[o](range(a, b; length=n))
lined(o::Int8, a::Float64, b::Float64, n::Int8) = LRANGES[o](LinRange(a, b, n))
const ITERS = ((v, k) -> Tuple(Iterators.take(v, k)), (v, k) -> Tuple(Iterators.drop(v, k)),
    (v, k) -> Tuple(zip(v, reverse(v))), (v, k) -> Tuple(enumerate(v)),
    (v, k) -> Tuple(map(sum, Iterators.partition(v, max(k, 1)))), (v, k) -> Tuple(Iterators.flatten((v, v))),
    (v, k) -> Tuple(Iterators.filter(x -> x > 0, v)), (v, k) -> Tuple(first(Iterators.cycle(v), k)),
    (v, k) -> Tuple(Iterators.reverse(v)), (v, k) -> Tuple(Iterators.product(1:2, v)),
    (v, k) -> Tuple(Iterators.rest(v, k)), (v, k) -> Tuple(Iterators.accumulate(+, v)),
    (v, k) -> Tuple(Iterators.takewhile(x -> x != 0, v)), (v, k) -> Tuple(Iterators.dropwhile(x -> x <= 0, v)),
    (v, k) -> Tuple(circshift(v, k)), (v, k) -> Tuple(Iterators.map(-, v, Iterators.countfrom(k))),
    (v, k) -> Tuple(Iterators.peel(v)[2]), (v, k) -> Tuple(Iterators.flatmap(x -> (x, x), v)),
    (v, k) -> (only(Iterators.filter(==(v[1]), v[1:1])),), (v, k) -> Tuple(pairs(v)))
iterated(k::Int8, o::Int8, n::Int8, s::Int, j::Int8) = ITERS[o](seeded(k, n, s), j)
const MUTATES = ((v, k) -> insert!(v, k, v[1]), (v, k) -> deleteat!(v, k), (v, k) -> splice!(v, k:k+1),
    (v, k) -> resize!(v, k), (v, k) -> append!(v, v), (v, k) -> prepend!(v, v[1:k]),
    (v, k) -> filter!(x -> x > 0, v), (v, k) -> unique!(v), (v, k) -> (popfirst!(v); v),
    (v, k) -> pushfirst!(v, v[end]), (v, k) -> (v[k:end] .= 0; v), (v, k) -> fill!(view(v, 1:k), 1),
    (v, k) -> copyto!(v, 2, v, 1, k), (v, k) -> reverse!(view(v, k:length(v))),
    (v, k) -> (sort!(view(v, k:-1:1)); v), (v, k) -> permute!(v, sortperm(v)),
    (v, k) -> invpermute!(v, reverse(1:length(v))), (v, k) -> circshift!(v, k),
    (v, k) -> keepat!(v, k:2k), (v, k) -> (empty!(v); push!(v, k)), (v, k) -> sizehint!(v, k))
mutated(k::Int8, o::Int8, n::Int8, s::Int, j::Int8) = (v = seeded(k, n, s); MUTATES[o](v, j); Tuple(v))
const VIEWS = ((v, k) -> sum(view(v, k:length(v))), (v, k) -> Tuple(view(v, length(v):-1:k)),
    (v, k) -> Tuple(permutedims(reshape(v, 2, :))), (v, k) -> Tuple(selectdim(reshape(v, 2, :), 1, k)),
    (v, k) -> Tuple(view(reshape(v, 3, :), :, k)), (v, k) -> Tuple(vec(transpose(reshape(v, :, 2)))),
    (v, k) -> (w = view(v, 2:2:length(v)); w[k] = w[1]; Tuple(v)),
    (v, k) -> Tuple(view(view(v, 2:length(v)), k:k+1)), (v, k) -> parentindices(view(v, k:2:length(v))),
    (v, k) -> Tuple(vcat(v, v[k:end])), (v, k) -> Tuple(hcat(v, v)), (v, k) -> size(reshape(v, k, :)),
    (v, k) -> Tuple(view(v, [k, 1, k])), (v, k) -> Tuple(v[v .> 0]), (v, k) -> Tuple(repeat(v, k)))
viewed(k::Int8, o::Int8, n::Int8, s::Int, j::Int8) = VIEWS[o](seeded(k, n, s), j)
const SETS = (union, intersect, setdiff, symdiff, issubset, (v, w) -> issetequal(v, w),
    (v, w) -> isdisjoint(v, w), (v, w) -> Tuple(union!(Set(v), w)) |> length,
    (v, w) -> length(intersect!(Set(v), w)), (v, w) -> length(Set(v)), (v, w) -> unique(vcat(v, w)),
    (v, w) -> v == w, (v, w) -> isequal(v, w), (v, w) -> isless(v, w), (v, w) -> cmp(v, w))
setop(k::Int8, o::Int8, n::Int8, s::Int, m::Int8, t::Int) =
    (r = SETS[o](seeded(k, n, s), seeded(k, m, t)); r isa AbstractVector ? Tuple(r) : r)

const J2L_ENTRIES = [
    Tuple{typeof(sorted), Int8, Int8, Int8, Int}, Tuple{typeof(searched), Int8, Int8, Int8, Int},
    Tuple{typeof(reduced), Int8, Int8, Int8, Int}, Tuple{typeof(ranged), Int8, Int8, Int8, Int8, Int8},
    Tuple{typeof(franged), Int8, Int8, Int8, Int8, Int8}, Tuple{typeof(lranged), Int8, Float64, Float64, Int8},
    Tuple{typeof(lined), Int8, Float64, Float64, Int8},
    Tuple{typeof(iterated), Int8, Int8, Int8, Int, Int8}, Tuple{typeof(mutated), Int8, Int8, Int8, Int, Int8},
    Tuple{typeof(viewed), Int8, Int8, Int8, Int, Int8}, Tuple{typeof(setop), Int8, Int8, Int8, Int, Int8, Int},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261105)
    i8(lo, hi) = rand(rng, Int8(lo):Int8(hi))
    vec3() = (i8(1, length(ETYPES)), i8(0, 12), rand(rng, Int))
    for i in 1:100
        push!(J2L_CALLS, ("sorted $i", sorted, (i8(1, length(ETYPES)), i8(1, length(SORTS)), i8(0, 12), rand(rng, Int))))
        push!(J2L_CALLS, ("searched $i", searched, (i8(1, length(ETYPES)), i8(1, length(SEARCHES)), i8(0, 12), rand(rng, Int))))
        push!(J2L_CALLS, ("reduced $i", reduced, (i8(1, length(ETYPES)), i8(1, length(REDUCES)), i8(0, 12), rand(rng, Int))))
        push!(J2L_CALLS, ("ranged $i", ranged, (i8(1, length(RTYPES)), i8(1, length(RANGES)),
            i8(-128, 127), rand(rng, (Int8(1), Int8(-1), Int8(0), Int8(3), i8(-128, 127))), i8(-128, 127))))
        push!(J2L_CALLS, ("franged $i", franged, (i8(1, length(FRANGES)), i8(-20, 20), i8(-5, 5), i8(-20, 20),
            rand(rng, (Int8(10), Int8(3), Int8(7), Int8(1))))))
        push!(J2L_CALLS, ("lranged $i", lranged, (i8(1, length(LRANGES)), randn(rng) * 10, randn(rng) * 10, i8(0, 6))))
        push!(J2L_CALLS, ("lined $i", lined, (i8(1, length(LRANGES)), randn(rng) * 10, randn(rng) * 10, i8(0, 6))))
        push!(J2L_CALLS, ("iterated $i", iterated, (i8(1, length(ETYPES)), i8(1, length(ITERS)), i8(0, 12), rand(rng, Int), i8(0, 4))))
        push!(J2L_CALLS, ("mutated $i", mutated, (i8(1, length(ETYPES)), i8(1, length(MUTATES)), i8(0, 12), rand(rng, Int), i8(0, 4))))
        push!(J2L_CALLS, ("viewed $i", viewed, (i8(1, length(ETYPES)), i8(1, length(VIEWS)), i8(0, 12), rand(rng, Int), i8(0, 4))))
        push!(J2L_CALLS, ("setop $i", setop, (vec3()[1], i8(1, length(SETS)), i8(0, 8), rand(rng, Int), i8(0, 8), rand(rng, Int))))
    end
end
