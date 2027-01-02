# Loops and functions of Base on vectors
total(v::Vector{Int}) = sum(v)
largest(v::Vector{Int}) = maximum(v)
positive(v::Vector{Int}) = filter(x -> x > 0, v)
sorted(v::Vector{Int}) = sort(v)
function evens(n::Int)
    v = Int[]
    for i in 1:n
        push!(v, 2i)
    end
    return v
end
function add_all!(a::Vector{Int}, b::Vector{Int})
    for x in b
        push!(a, x)
    end
    return a
end
function twice!(v::Vector{Int}, x::Int)
    push!(v, x)
    push!(v, x)
    return v
end
function pairsums(n::Int)
    s = 0
    for i in 1:n
        t = [i, 2i]
        s += sum(t)
    end
    return s
end
