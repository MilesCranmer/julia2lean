struct Entry
    name::String
    hits::Int
end

headword(v::Vector{String}) = isempty(v) ? "" : v[1]
lasttag(v::Vector{Symbol}) = isempty(v) ? :none : v[end]
label(v::Vector{Entry}, i::Int) = v[i].name
hits(v::Vector{Entry}, i::Int) = v[i].hits
wordbytes(v::Vector{String}, i::Int) = ncodeunits(v[i])
paired(a::Vector{String}, b::Vector{String}, i::Int) = a[i] == b[i]

function wordcount(v::Vector{String})
    n = 0
    for s in v
        n += !isempty(s)
    end
    return n
end

function bytecount(v::Vector{String})
    n = 0
    for s in v
        n += ncodeunits(s)
    end
    return n
end

function tally(v::Vector{Entry})
    n = 0
    for e in v
        n += e.hits
    end
    return n
end

struct Reading
    value::Float64
    scale::Float64
end

firstsample(v::Vector{Float64}) = isempty(v) ? 0.0 : v[1]
unit(x::Float64) = clamp(x, 0.0, 1.0)
scaled(r::Reading) = r.value * r.scale
larger(x::Float64, y::Float64) = max(x, y)
pairmean(x::Float64, y::Float64) = (x + y) / 2
measured(v::Vector{Reading}, i::Int) = v[i].value * v[i].scale

function average(v::Vector{Float64})
    s = 0.0
    for x in v
        s += x
    end
    return s / length(v)
end

function peak(v::Vector{Float64})
    m = -Inf
    for x in v
        m = max(m, x)
    end
    return m
end

function normalise!(v::Vector{Float64}, scale::Float64)
    for i in eachindex(v)
        v[i] /= scale
    end
    return v
end

weighted(v::Vector{Float64}, w::Vector{Float64}, i::Int) = v[i] * w[i]
signofsum(x::Float64, y::Float64) = signbit(x + y)

wordvalue(words::Vector{String}, scores::Vector{Int}, i::Int) = isempty(words[i]) ? 0 : scores[i]
letterweight(words::Vector{String}, weights::Vector{Float64}, i::Int) = ncodeunits(words[i]) * weights[i]
tagvalue(tags::Vector{Symbol}, values::Vector{Int}, i::Int) = tags[i] === :skip ? 0 : values[i]

function running!(v::Vector{Float64})
    for i in 2:length(v)
        v[i] = max(v[i-1], v[i])
    end
    return v
end

finite_sign(x::Float64) = isfinite(x) && signbit(x)
zero_sign(x::Float64) = iszero(x) && signbit(x)
negative_diff(x::Float64, y::Float64) = isfinite(x - y) && signbit(x - y)
absolute_sign(x::Float64) = signbit(abs(x))

function oom_catch_sym(x::Int, n::Int)
    if x == 987654321
        try
            v = Vector{Int}(undef, n)
            if !isempty(v)
                v[1] = 1
            end
            return length(v)
        catch
            return -1
        end
    end
    return x
end
