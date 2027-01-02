# Ordinary functions whose runs end in a state that is hard to read.
struct Part; id::Int; count::Int; price::Float64; end

forget!(d::Dict{Int,Int}, k::Int) = delete!(d, k)
take_key!(d::Dict{Int,Int}, k::Int) = pop!(d, k)

function missing_ids(parts::Vector{Part})
    out = Int[]
    for p in parts
        if p.count == 0
            push!(out, p.id)
        end
    end
    return out
end
