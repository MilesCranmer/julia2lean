peek(v::Vector{Int}, i::Int) = @inbounds v[i]

total(v::Vector{Float64}) = sum(v)

function spread(v::Vector{Float64})
    m = sum(v) / length(v)
    s = 0.0
    for x in v
        s += (x - m)^2
    end
    return s / length(v)
end

function normalize_all!(v::Vector{Float64})
    t = sum(v)
    for i in eachindex(v)
        v[i] /= t
    end
    return v
end

two_sums(a::Vector{Float64}, b::Vector{Float64}) = sum(a) + sum(b)

function simd_float(v::Vector{Float64})
    s = 0.0
    @simd for i in eachindex(v)
        @inbounds s += v[i]
    end
    s
end

function simd_int(x::Int)
    s = 0
    @simd for i in 1:4
        s += x
    end
    s
end
