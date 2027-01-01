# Vectors of any length: read, made, changed and returned.

function total(v::Vector{Int})
    s = 0
    for x in v
        s += x
    end
    s
end

function largest(v::Vector{Int})
    m = v[1]
    for i in 2:length(v)
        if v[i] > m
            m = v[i]
        end
    end
    m
end

function position(v::Vector{Int}, x::Int)
    for i in eachindex(v)
        v[i] == x && return i
    end
    0
end

function dot(a::Vector{Float64}, b::Vector{Float64})
    s = 0.0
    for i in 1:length(a)
        s += a[i] * b[i]
    end
    s
end

function squares(n::Int)
    v = zeros(Int, n)
    for i in 1:n
        v[i] = i * i
    end
    v
end

doubled(v::Vector{Int}) = [2x for x in v]

# Each number changes places with the one that is as far from the other end.
function mirror!(v::Vector{Int})
    n = length(v)
    for i in 1:n÷2
        v[i], v[n+1-i] = v[n+1-i], v[i]
    end
    v
end

# The numbers of a vector in the opposite order, without changing it
reversed(v::Vector{Int}) = [v[length(v) + 1 - i] for i in 1:length(v)]

# A vector of structs
struct Point; x::Int; y::Int; end
function origin(ps::Vector{Point})
    for i in eachindex(ps)
        ps[i] == Point(0, 0) && return i
    end
    0
end
firstx(ps::Vector{Point}) = ps[1].x

# An index that can be out of range
second(v::Vector{Int}) = v[2]
put!(v::Vector{Int}, i::Int, x::Int) = (v[i] = x; nothing)
removed!(v::Vector{Int}) = pop!(v)

# Flags
negated(v::Vector{Bool}) = [!b for b in v]
switch!(v::Vector{Bool}, i::Int) = (v[i] = !v[i]; v)
function anytrue(v::Vector{Bool})
    for b in v
        b && return true
    end
    false
end
copied(v::Vector{Int}) = copy(v)

add!(v::Vector{Int}, x::Int) = push!(v, x)
taken!(v::Vector{Int}) = popfirst!(v)
absolute(v::Vector{Int}) = map(abs, v)

function drained!(v::Vector{Int})
    s = 0
    while !isempty(v)
        s += pop!(v)
    end
    s
end

# Vectors of a known length.
pair(x::Int, y::Int) = [x, y]
named(s::String) = [s, "b"]
single(x::Int) = push!(Int[], x)
