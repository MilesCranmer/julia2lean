# All empty vectors that `Int[]` makes share one memory. The theorems speak about them too.

function total(v::Vector{Int})
    s = 0
    for x in v
        s += x
    end
    s
end
function dot(a::Vector{Float64}, b::Vector{Float64})
    s = 0.0
    for i in 1:length(a)
        s += a[i] * b[i]
    end
    s
end
first_or(v::Vector{Float64}, x::Float64) = isempty(v) ? x : v[1]
fresh_if_empty(v::Vector{Int}) = isempty(v) ? Int[] : v
set_first!(a::Vector{Int}, b::Vector{Int}) = (isempty(a) || (a[1] = 5); length(b))

# No index fits.
put_at!(v::Vector{Int}, i::Int, x::Int) = (v[i] = x; nothing)

# A vector inside a struct.
struct Named
    id::Int
    items::Vector{Int}
end
count_items(n::Named) = length(n.items) + n.id

made() = Int[]

# The answer depends on the memory behind the vector.
empty_mem_len(v::Vector{Int}, x::Int) = x == 987654321 ? (length(v.ref.mem) == 0 ? 1 : 0) : 0
empty_mem_same(v::Vector{Int}, x::Int) = x == 987654321 ? (v.ref.mem === Int[].ref.mem ? 1 : 0) : 0
two_empty_same(a::Vector{Int}, b::Vector{Int}, x::Int) = x == 987654321 ? (a.ref.mem === b.ref.mem ? 1 : 0) : 0
