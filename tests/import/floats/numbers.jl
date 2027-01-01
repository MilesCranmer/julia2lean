square(x::Float64) = x * x + 1.0
square32(x::Float32) = x * x + 1.0f0
relu(x::Float64) = x < 0.0 ? 0.0 : x
safe_sqrt(x::Float64) = x >= 0 ? sqrt(x) : NaN
clip(x::Float64) = clamp(x, -1.0, 1.0)
average(x::Float64, y::Float64) = (x + y) / 2.0
blend(x::Float64) = 0.1x + 0.9
small_or_large(x::Float64) = x < 2.5e-7 ? 1.0e300 : -0.75
scaled(x::Float32) = 0.3f0 * x
from_int(n::Int) = Float64(n)
round_down(x::Float64) = floor(x)
function harmonic(n::Int)
    s = 0.0
    for k in 1:n
        s += 1.0 / k
    end
    s
end
plus(x::Float64, y::Float64) = x + y
minus_self(x::Float64) = x - x
cancel(x::Float64, y::Float64) = (x * y) / y
magnitude(x::Float64) = abs(x)
smallest(x::Float64, y::Float64) = min(x, y)
largest(x::Float64, y::Float64) = max(x, y)
not_number(x::Float64) = isnan(x)
finite_number(x::Float64) = isfinite(x)
unit_sign(x::Float64) = sign(x)
to_int(x::Float64) = Int(x)
negated(x::Float32) = -x
to_single(n::Int) = Float32(n)
single_root(x::Float32) = sqrt(x)
bit_sign(x::Float64) = signbit(x)
copy_sign(x::Float64) = copysign(1.0, x)
raw_bits(x::Float64) = reinterpret(UInt64, x)
computed_sign(x::Float64) = signbit(x - x)
guarded_sign(x::Float64) = isnan(x) ? false : signbit(x)
guarded_copy(x::Float64) = isnan(x) ? 0.0 : copysign(1.0, x)
guarded_bits(x::Float64) = isnan(x) ? UInt64(0) : reinterpret(UInt64, x)
function guarded_difference(x::Float64)
    y = x - x
    isnan(y) ? false : signbit(y)
end
