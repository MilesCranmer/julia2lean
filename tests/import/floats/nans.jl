# LLVM may choose the sign and payload of a NaN anew each time an operation runs. The two sums of `same_add` can differ.
@noinline add(x::Float64, y::Float64) = x + y
@noinline mul(x::Float64, y::Float64) = x * y

same_add(v::Vector{Float64}, y::Float64, n::Int) =
    n == 987654321 && !isempty(v) ? add(v[1], y) === v[1] + y : true
same_mul(v::Vector{Float64}, y::Float64, n::Int) =
    n == 987654321 && !isempty(v) ? mul(v[1], y) === v[1] * y : true
same_add_bits(v::Vector{Float64}, y::Float64, n::Int) =
    n == 987654321 && !isempty(v) ? reinterpret(UInt64, add(v[1], y)) == reinterpret(UInt64, v[1] + y) : true
same_mul_bits(v::Vector{Float64}, y::Float64, n::Int) =
    n == 987654321 && !isempty(v) ? reinterpret(UInt64, mul(v[1], y)) == reinterpret(UInt64, v[1] * y) : true

isnan_commutes(x::Float64, y::Float64) = isnan(x + y) == isnan(y + x)
function total_equal(v::Vector{Float64})
    s = 0.0
    for x in v
        s += x
    end
    return s == s
end
