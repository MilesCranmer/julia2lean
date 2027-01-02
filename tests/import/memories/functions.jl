dict_length(d::Dict{Int,Int}) = length(d)
dict_has(d::Dict{Int,Int}) = haskey(d, 3)
dict_empty(d::Dict{Int,Int}) = isempty(d)
dict_get(d::Dict{Int,Int}) = get(d, 3, 0)
dict_at(d::Dict{Int,Int}) = d[3]

function dict_total(d::Dict{Int,Int})
    s = 0
    for (k, v) in d
        s += v
    end
    s
end

dict_put!(d::Dict{Int,Int}, k::Int, v::Int) = (d[k] = v)
word_count(d::Dict{String,Int}) = length(d)
word_at(d::Dict{String,Int}) = get(d, "a", 0)
word_pairs(d::Dict{String,String}) = length(d)
set_length(s::Set{Int}) = length(s)

struct Numbers
    values::Memory{Int}
end

struct Counts
    values::Dict{Int,Int}
end

memory_length(x::Numbers) = length(x.values)
memory_id(x::Numbers) = x
nested_length(x::Counts) = length(x.values)
nested_id(x::Counts) = x
first_word(x::Memory{String}) = x[1]
first_symbol(x::Memory{Symbol}) = x[1]
write_first!(m::Memory{Int}, x::Int) = (m[1] = x; nothing)
nothings(n::Int) = length(Memory{Nothing}(undef, n))

function marks(n::Int, i::Int)
    m = Memory{Nothing}(undef, n)
    m[i] = nothing
    return m[i] === nothing
end
