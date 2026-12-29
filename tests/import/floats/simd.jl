function norm2(x::Float64)
    a = (x, 2x, 3x, x/3, x/5, x/7, x/9, 1.1x)
    s = 0.0
    @simd for i in 1:8
        s += @inbounds a[i] * a[i]
    end
    return s
end
function norm2_plain(x::Float64)
    a = (x, 2x, 3x, x/3, x/5, x/7, x/9, 1.1x)
    s = 0.0
    for i in 1:8
        s += @inbounds a[i] * a[i]
    end
    return s
end
