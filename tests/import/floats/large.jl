unchanged(x::Float64) = x
large_log(x::Float64) = log(x)
large_exp(x::Float64) = exp(x)
large_sin(x::Float64) = sin(x)
large_power(x::Float64, y::Float64) = x ^ y
maybe_fused(x::Float64, y::Float64, z::Float64) = muladd(x, y, z)
