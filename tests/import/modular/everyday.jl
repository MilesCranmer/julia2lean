# Everyday functions on vectors
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const LinkedList = Union{Nothing,ListNode}

smallest(v::Vector{Int}) = minimum(v)
product(v::Vector{Int}) = prod(v)
range_of(v::Vector{Int}) = extrema(v)
count_big(v::Vector{Int}) = count(x -> x > 10, v)
any_negative(v::Vector{Int}) = any(x -> x < 0, v)
all_positive(v::Vector{Int}) = all(x -> x > 0, v)
has(v::Vector{Int}, x::Int) = x in v
first_even(v::Vector{Int}) = findfirst(iseven, v)
where_largest(v::Vector{Int}) = argmax(v)
in_order(v::Vector{Int}) = issorted(v)
backwards(v::Vector{Int}) = reverse(v)
turn!(v::Vector{Int}) = reverse!(v)
duplicate(v::Vector{Int}) = copy(v)
join!(a::Vector{Int}, b::Vector{Int}) = append!(a, b)
joined(a::Vector{Int}, b::Vector{Int}) = vcat(a, b)
squares(v::Vector{Int}) = map(x -> x^2, v)
sums(a::Vector{Int}, b::Vector{Int}) = map(+, a, b)
kept(v::Vector{Int}) = [x for x in v if x > 0]
running(v::Vector{Int}) = cumsum(v)
peaks(v::Vector{Int}) = accumulate(max, v)
distinct(v::Vector{Int}) = unique(v)
order!(v::Vector{Int}) = sort!(v)
sum_abs(v::Vector{Int}) = sum(abs, v)
function histogram(v::Vector{Int}, k::Int)
    counts = zeros(Int, k)
    for x in v
        if 1 <= x <= k
            counts[x] += 1
        end
    end
    return counts
end
function weighted(v::Vector{Int})
    s = 0
    for (i, x) in enumerate(v)
        s += i * x
    end
    return s
end
function dot_zip(a::Vector{Int}, b::Vector{Int})
    s = 0
    for (x, y) in zip(a, b)
        s += x * y
    end
    return s
end
function drain!(v::Vector{Int})
    s = 0
    while !isempty(v)
        s += pop!(v)
    end
    return s
end
put_in!(v::Vector{Int}, i::Int, x::Int) = insert!(v, i, x)
take_out!(v::Vector{Int}, i::Int) = deleteat!(v, i)
function to_vector(l::LinkedList)
    v = Int[]
    while l !== nothing
        push!(v, l.value)
        l = l.next
    end
    return v
end
