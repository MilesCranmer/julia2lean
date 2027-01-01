# From floats to integers and Booleans. Outside the range of the integer type, `unsafe_trunc` can give any bits.

truncated(x::Float32) = trunc(Int32, x)
rounded(x::Float32) = round(Int, x)
floored(x::Float32) = floor(Int, x)
raised(x::Float32) = ceil(Int, x)
channel(x::Float32) = round(UInt8, 255 * clamp(x, 0.0f0, 1.0f0))
between(x::Float32) = 0.5f0 <= x <= 2.0f0

# The limits are powers of two, which a Float32 holds exactly.
exact_i32(x::Float32) = -2.0f0^31 <= x < 2.0f0^31 ? unsafe_trunc(Int32, x) : Int32(0)
exact_u32(x::Float32) = -1.0f0 < x < 2.0f0^32 ? unsafe_trunc(UInt32, x) : UInt32(0)
exact_i64(x::Float32) = -2.0f0^63 <= x < 2.0f0^63 ? unsafe_trunc(Int64, x) : 0

# Constants that Julia computes while the method runs.
wide_limit(x::Float64) = -2.0^31 <= x < 2.0^31 ? unsafe_trunc(Int32, x) : Int32(0)
converted_limit(x::Float32) = Float32(-2147483648.0) <= x < Float32(2147483648.0) ? unsafe_trunc(Int32, x) : Int32(0)
quarter(x::Float64) = x * (1.0 / 4.0) + sqrt(4.0)
at_half(x::Float64) = x == 1.0 / 2.0
never_a_number(x::Float64) = x + 0.0 / 0.0

# A Bool has one bit, for 0 and 1, or for -1 and 0 if it has a sign.
bit_u(x::Float64) = 0.0 <= x < 2.0 ? Core.Intrinsics.fptoui(Bool, x) : false
bit_s(x::Float64) = -2.0 < x < 1.0 ? Core.Intrinsics.fptosi(Bool, x) : false
bit_f(x::Float32) = 0.0f0 <= x < 2.0f0 ? Core.Intrinsics.fptoui(Bool, x) : false

# Some input of each of these is out of range.
open_i32(x::Float32) = unsafe_trunc(Int32, x)
limit_i32(x::Float32) = -2.0f0^31 <= x <= 2.0f0^31 ? unsafe_trunc(Int32, x) : Int32(0)
under_i32(x::Float32) = prevfloat(-2.0f0^31) <= x < 2.0f0^31 ? unsafe_trunc(Int32, x) : Int32(0)
limit_u32(x::Float32) = 0.0f0 <= x <= 2.0f0^32 ? unsafe_trunc(UInt32, x) : UInt32(0)
under_u32(x::Float32) = -1.0f0 <= x < 10.0f0 ? unsafe_trunc(UInt32, x) : UInt32(0)
limit_i64(x::Float32) = -2.0f0^63 <= x <= 2.0f0^63 ? unsafe_trunc(Int64, x) : 0
number_i32(x::Float32) = isnan(x) ? Int32(0) : unsafe_trunc(Int32, x)
open_bool(x::Float64) = Core.Intrinsics.fptoui(Bool, x)
limit_bool(x::Float64) = 0.0 <= x <= 2.0 ? Core.Intrinsics.fptoui(Bool, x) : false
signed_bool(x::Float64) = -2.0 < x <= 1.0 ? Core.Intrinsics.fptosi(Bool, x) : false
byte_bool(x::UInt8) = Core.Intrinsics.fptoui(Bool, Float64(x))
