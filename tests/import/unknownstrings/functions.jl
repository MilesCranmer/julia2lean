function nested_string_equal(written::Bool)
    s = ccall(:jl_alloc_string, Ref{String}, (Csize_t,), 1)
    if written
        unsafe_store!(pointer(s), 0x41)
    end
    (s,) === ("A",)
end

function string_length_c(written::Bool)
    s = ccall(:jl_alloc_string, Ref{String}, (Csize_t,), 1)
    GC.@preserve s begin
        p = pointer(s)
        if written
            unsafe_store!(p, 0x41)
        end
        ccall(:strlen, Csize_t, (Ptr{UInt8},), p)
    end
end
