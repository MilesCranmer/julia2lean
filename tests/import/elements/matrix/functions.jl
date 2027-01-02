trace2(m::Matrix{Int}) = m[1, 1] + m[2, 2]
dimensions(m::Matrix{Int}) = size(m)
linear(m::Matrix{Int}, k::Int) = m[k]
entry(m::Matrix{Int}, i::Int, j::Int) = m[i, j]

function accumulated(m::Matrix{Int})
    s = 0
    for k in eachindex(m)
        s += m[k]
    end
    s
end
