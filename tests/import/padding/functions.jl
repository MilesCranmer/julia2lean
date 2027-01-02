struct Padded
    a::UInt8
    b::Int64
end

function struct_padding_byte(x::Int)
    if x == 987654321
        v = Vector{Padded}(undef, 1)
        GC.@preserve v begin
            p = Ptr{UInt8}(pointer(v))
            ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), p, 0x55, 16)
            v[1] = Padded(0x01, 2)
            return unsafe_load(p, 2)
        end
    end
    return 0x00
end

function struct_padding_mem(x::Int)
    if x == 987654321
        m = Memory{Padded}(undef, 1)
        GC.@preserve m begin
            p = Ptr{UInt8}(pointer(m))
            ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), p, 0x55, 16)
            m[1] = Padded(0x01, 2)
            return unsafe_load(p, 2)
        end
    end
    return 0x00
end

function padding_copy(x::Int)
    if x == 987654321
        v = Vector{Tuple{Padded,Int64}}(undef, 2)
        GC.@preserve v begin
            p = Ptr{UInt8}(pointer(v))
            ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), p, 0x55, 48)
            unsafe_store!(pointer(v), (Padded(0x01, 2), 3))
            ccall(:memmove, Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t), p + 24, p, 24)
            return unsafe_load(p, 26)
        end
    end
    return 0x00
end

function union_tail(x::Int)
    if x == 987654321
        v = Vector{Union{UInt8,Int64}}(undef, 1)
        GC.@preserve v begin
            p = Ptr{UInt8}(pointer(v))
            ccall(:memset, Ptr{Cvoid}, (Ptr{Cvoid}, Cint, Csize_t), p, 0x55, 8)
            v[1] = 0x01
            return unsafe_load(p, 2)
        end
    end
    return 0x00
end

function padded_store(v::Vector{Padded}, x::Int)
    if isempty(v)
        return 0
    end
    v[1] = Padded(0x01, x)
    return v[1].b
end
