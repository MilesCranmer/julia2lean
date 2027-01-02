# Numbers of several bytes, read from strings and byte vectors through pointers
function word_at(s::String, i::Int)
    1 <= i <= sizeof(s) - 7 || throw(BoundsError(s, i))
    GC.@preserve s unsafe_load(Ptr{UInt64}(pointer(s, i)))
end
tag_of(s::String) = sizeof(s) < 4 ? UInt32(0) : GC.@preserve s unsafe_load(Ptr{UInt32}(pointer(s)))
last_half(v::Vector{UInt8}) = length(v) < 2 ? 0x0000 : GC.@preserve v unsafe_load(Ptr{UInt16}(pointer(v, length(v) - 1)))
second_word(v::Vector{UInt8}, i::Int) =
    length(v) < 16 || !(1 <= i <= 2) ? 0 : GC.@preserve v unsafe_load(Ptr{Int64}(pointer(v)), i)
signed_byte(v::Vector{UInt8}, i::Int) = (checkbounds(v, i); GC.@preserve v unsafe_load(Ptr{Int8}(pointer(v)), i))

# Strings as keys
hash_text(s::String) = hash(s)
same_hash(s::String, t::String) = hash(s) == hash(t)
has_key(d::Dict{String,Int}, s::String) = haskey(d, s)
get_key(d::Dict{String,Int}, s::String) = get(d, s, 0)
at_key(d::Dict{String,Int}, s::String) = d[s]
in_set(x::Set{String}, s::String) = s in x

# Strings and their bytes
string_of(v::Vector{UInt8}) = String(copy(v))
units(s::String) = collect(codeunits(s))
