# Functions as people write them in scripts: loops with a flag, an early return, a struct made again in each pass, optional
# values, closures, comprehensions with a condition and vectors whose length is an argument.
struct Tally
    count::Int
    total::Int
end

struct Limits
    low::Int
    high::Int
end

struct Item
    name::String
    price::Int
end

mutable struct Counter
    hits::Int
    misses::Int
end

function tally(v::Vector{Int})
    t = Tally(0, 0)
    for x in v
        t = Tally(t.count + 1, t.total + x)
    end
    t
end

function spread(v::Vector{Int})
    r = nothing
    for x in v
        r = r === nothing ? Limits(x, x) : Limits(min(r.low, x), max(r.high, x))
    end
    r
end

function firstneg(v::Vector{Int})
    for (i, x) in enumerate(v)
        x < 0 && return i
    end
    nothing
end

function lastindexof(v::Vector{Int}, y::Int)
    found = nothing
    for i in eachindex(v)
        v[i] == y && (found = i)
    end
    found
end

function dotzip(a::Vector{Int}, b::Vector{Int})
    s = 0
    for (x, y) in zip(a, b)
        s += x * y
    end
    s
end

function matsum(m::Matrix{Int})
    s = 0
    for j in axes(m, 2), i in axes(m, 1)
        s += m[i, j]
    end
    s
end

function rowsums(m::Matrix{Int})
    out = zeros(Int, size(m, 1))
    for j in 1:size(m, 2), i in 1:size(m, 1)
        out[i] += m[i, j]
    end
    out
end

function collatz(n::Int)
    steps = 0
    while n > 1 && steps < 1000
        n = iseven(n) ? n ÷ 2 : 3n + 1
        steps += 1
    end
    steps
end

function issortedflag(v::Vector{Int})
    ok = true
    i = 1
    while ok && i < length(v)
        if v[i] > v[i+1]
            ok = false
        end
        i += 1
    end
    ok
end

function sumodd(v::Vector{Int})
    s = 0
    for x in v
        iseven(x) && continue
        x > 100 && break
        s += x
    end
    s
end

function minmaxpair(v::Vector{Int})
    lo, hi = typemax(Int), typemin(Int)
    for x in v
        lo, hi = min(lo, x), max(hi, x)
    end
    (lo, hi)
end

evens(v::Vector{Int}) = [x for x in v if iseven(x)]

squaresif(v::Vector{Int}) = [x^2 for x in v if x > 0]

function clampall(v::Vector{Int}; lo::Int = 0, hi::Int = 10)
    map(x -> clamp(x, lo, hi), v)
end

pick(v::Vector{Int}, idx::Vector{Int}) = map(i -> v[i], idx)

function doblock(v::Vector{Int}, k::Int)
    map(v) do x
        y = x + k
        y > 0 ? y : 0
    end
end

function countif(v::Vector{Int}, k::Int)
    count(v) do x
        x > k
    end
end

function runs(v::Vector{Int})
    isempty(v) && return 0
    n = 1
    prev = v[1]
    for x in v[2:end]
        if x != prev
            n += 1
            prev = x
        end
    end
    n
end

function cheapest(items::Vector{Item})
    best = nothing
    for it in items
        if best === nothing || it.price < best.price
            best = it
        end
    end
    best
end

function cheapestname(items::Vector{Item})
    name = ""
    low = typemax(Int)
    for it in items
        if it.price < low
            low = it.price
            name = it.name
        end
    end
    name
end

function total(items::Vector{Item})
    s = 0
    for it in items
        s += it.price
    end
    s
end

function named(items::Vector{Item}, name::String)
    for it in items
        it.name == name && return it
    end
    nothing
end

function track(v::Vector{Int}, k::Int)
    c = Counter(0, 0)
    for x in v
        if x == k
            c.hits += 1
        else
            c.misses += 1
        end
    end
    (c.hits, c.misses)
end

function binsearch(v::Vector{Int}, x::Int)
    lo, hi = 1, length(v)
    while lo <= hi
        mid = (lo + hi) ÷ 2
        if v[mid] == x
            return mid
        elseif v[mid] < x
            lo = mid + 1
        else
            hi = mid - 1
        end
    end
    nothing
end

function maxrun(v::Vector{Bool})
    best = cur = 0
    for b in v
        cur = b ? cur + 1 : 0
        best = max(best, cur)
    end
    best
end

function sumopt(v::Vector{Union{Nothing,Int}})
    s = 0
    for x in v
        x === nothing && continue
        s += x
    end
    s
end

function findin(m::Matrix{Int}, x::Int)
    for j in axes(m, 2)
        for i in axes(m, 1)
            m[i, j] == x && return (i, j)
        end
    end
    nothing
end

function vowels(s::String)
    n = 0
    for c in s
        c in ('a', 'e', 'i', 'o', 'u') && (n += 1)
    end
    n
end

function depth(s::String)
    d = 0
    for c in s
        if c == '('
            d += 1
        elseif c == ')'
            d -= 1
            d < 0 && return nothing
        end
    end
    d == 0
end

function parity(n::Int)
    while true
        n < 0 && error("negative")
        n < 2 && return n
        n -= 2
    end
end

function norm1(v::Vector{Int}; skip::Int = 0)
    s = 0
    for (i, x) in pairs(v)
        i == skip && continue
        s += abs(x)
    end
    s
end

function fact(n::Int)
    n < 0 && throw(DomainError(n, "no factorial"))
    p = 1
    for i in 2:n
        p *= i
    end
    p
end

function digitcount(v::Vector{Int})
    h = zeros(Int, 3)
    for x in v
        h[mod(x, 3) + 1] += 1
    end
    h
end

function rollbuf(v::Vector{Int})
    last3 = [0, 0, 0]
    for x in v
        last3[1] = last3[2]
        last3[2] = last3[3]
        last3[3] = x
    end
    last3
end

function swaploop(v::Vector{Int})
    a = [1, 2]
    b = [3, 4]
    for x in v
        a, b = b, a
    end
    a[1]
end

function charcount(s::String)
    c = zeros(Int, 2)
    for ch in s
        ch == 'a' && (c[1] += 1)
        ch == 'b' && (c[2] += 1)
    end
    (c[1], c[2])
end

midflags(v::Vector{Bool}, a::Int, b::Int) = v[a:b]

function histogram(v::Vector{Int}, n::Int)
    h = zeros(Int, n)
    for x in v
        if 1 <= x <= n
            h[x] += 1
        end
    end
    h
end

function indices(n::Int)
    out = Vector{Int}(undef, n)
    for i in 1:n
        out[i] = i * i
    end
    out
end

filled(n::Int, x::Int) = fill(x, n)

function shifted(v::Vector{Int}, k::Int)
    out = similar(v)
    for i in eachindex(v)
        out[i] = v[i] + k
    end
    out
end

function marks(v::Vector{Int}, n::Int)
    seen = falses_of(n)
    for x in v
        1 <= x <= n && (seen[x] = true)
    end
    seen
end

falses_of(n::Int) = fill(false, n)
