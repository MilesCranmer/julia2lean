function accumulate_simd(x)
    s = x
    @simd for i in 1:8
        s += x
    end
    s
end

integer_simd(n::Int) = accumulate_simd(n)
mixed_simd(n::Int, x::Float64) = accumulate_simd(n) + accumulate_simd(x)

struct Weight
    value::Float64
end
@noinline add_weights(a::Weight, b::Weight) = Weight(a.value + b.value)
function struct_simd(x::Float64)
    s = Weight(0.0)
    @simd for i in 1:8
        s = add_weights(s, Weight(x))
    end
    s.value
end
array_sum(x::Float64) = sum(fill(x, 16))

unchecked(x::Float64) = unsafe_trunc(Int, x)
unchecked_unsigned(x::Float32) = unsafe_trunc(UInt8, x)
unchecked_constant() = unsafe_trunc(Int, Inf)
unchecked_alias(x::Float64) = Core.Intrinsics.fptosi(Int, x)
apply_conversion(f, x) = f(Int, x)
unchecked_helper(x::Float64) = apply_conversion(unsafe_trunc, x)
unchecked_noinline(x::Float64) = @noinline unsafe_trunc(Int, x)
unchecked_splat(x::Float64) = unsafe_trunc((Int, x)...)
unchecked_opaque(x::Float64) = Base.inferencebarrier(unsafe_trunc)((Int, x)...)
unchecked_union(x::Float64, b::Bool) = (b ? unsafe_trunc : trunc)(Int, x)
unchecked_invoke(x::Float64) = invoke(unsafe_trunc, Tuple{Type{Int}, Float64}, Int, x)
partial_guard(x::Float64) = isfinite(x) ? unsafe_trunc(Int, x) : 0
wrong_bound(x::Float64) = -0x1p63 <= x <= 0x1p63 ? unsafe_trunc(Int, x) : 0

checked(x::Float64) = trunc(Int, x)
guarded(x::Float64) = -0x1p63 <= x < 0x1p63 ? unsafe_trunc(Int, x) : 0
guarded_eager(x::Float64) = ifelse(0.0 <= x < 256.0, unsafe_trunc(UInt8, x), 0x00)
mixed_order(x::Float64, n::Int) = x < n
