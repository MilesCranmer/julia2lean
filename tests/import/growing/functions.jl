# Ordinary programs in which vectors grow. How much memory Julia keeps for them must not show.
function even_numbers(v::Vector{Int})
    out = Int[]
    for x in v
        if iseven(x)
            push!(out, x)
        end
    end
    return out
end

function move_all!(to::Vector{Int}, from::Vector{Int})
    while !isempty(from)
        push!(to, pop!(from))
    end
    return to
end

function with_squares(n::Int)
    out = Int[]
    for i in 1:n
        push!(out, i)
        push!(out, i * i)
    end
    return out
end

mutable struct Account
    owner::Int
    history::Vector{Int}
end

function deposit!(a::Account, amount::Int)
    push!(a.history, amount)
    return length(a.history)
end

join!(a::Vector{Int}, b::Vector{Int}) = append!(a, b)
take_out!(v::Vector{Int}, i::Int) = deleteat!(v, i)
