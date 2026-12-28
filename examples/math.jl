using Random

# Integer, floating-point, Rational and Complex arithmetic on every BitInteger and
# IEEE type: division and rounding modes, powers, gcd, conversions with their
# InexactErrors, elementary functions, built from scalar arguments (the type and
# operation are picked by index) and returning scalars or tuples of them.
const INTS = (Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128)
const FLOATS = (Float16, Float32, Float64)
const IOPS = (+, -, *, div, rem, fld, mod, cld, divrem, fldmod, gcd, lcm, <<, >>, >>>,
    (x, y) -> x ^ (y % 9), (x, y) -> Base.checked_add(x, y), (x, y) -> Base.checked_mul(x, y),
    (x, y) -> div(x, y, RoundNearest), (x, y) -> div(x, y, RoundUp), (x, y) -> powermod(x, abs(y % 50), 7))
intop(k::Int8, o::Int8, a::Int, b::Int) = IOPS[o](a % INTS[k], b % INTS[k])
const IUNS = (-, count_ones, leading_zeros, trailing_zeros, bswap, bitreverse, abs, unsigned, signed,
    isqrt, sign, iseven, ndigits, x -> string(x), x -> string(x; base=16), x -> hash(x), Float64)
intun(k::Int8, o::Int8, a::Int) = IUNS[o](a % INTS[k])
const FOPS = (+, -, *, /, rem, mod, fld, cld, div, ^, min, max, hypot, atan, copysign,
    (x, y) -> rem(x, y, RoundNearest), (x, y) -> round(x, RoundNearest), (x, y) -> round(x, RoundToZero),
    (x, y) -> round(x; digits=3), (x, y) -> round(x; sigdigits=3), (x, y) -> clamp(x, -abs(y), abs(y)),
    (x, y) -> isless(x, y), (x, y) -> x == y, (x, y) -> isequal(x, y), (x, y) -> x < y, (x, y) -> fma(x, y, x),
    (x, y) -> muladd(x, y, y), (x, y) -> ldexp(x, Int(round(clamp(y, -2000.0, 2000.0)))))
fltop(k::Int8, o::Int8, x::Float64, y::Float64) = (T = FLOATS[k]; FOPS[o](T(x), T(y)))
const FUNS = (sqrt, cbrt, exp, exp2, exp10, expm1, log, log2, log10, log1p, sin, cos, tan, sinpi,
    cospi, asin, acos, atan, sinh, cosh, tanh, asinh, acosh, atanh, sincos, floor, ceil, trunc,
    round, abs, sign, exponent, significand, frexp, modf, nextfloat, prevfloat, isinteger,
    eps, inv, deg2rad, rad2deg, float, x -> x ^ 2, x -> x ^ -1, x -> x ^ 0.5, x -> 2 ^ x)
fltfun(k::Int8, o::Int8, x::Float64) = FUNS[o](FLOATS[k](x))
const ROUNDS = (trunc, round, floor, ceil, (T, x) -> unsafe_trunc(T, x), (T, x) -> T(x),
    (T, x) -> round(T, x, RoundNearestTiesAway), (T, x) -> convert(T, x))
fltint(k::Int8, j::Int8, r::Int8, x::Float64) = ROUNDS[r](INTS[k], FLOATS[j](x))
intflt(k::Int8, j::Int8, a::Int, b::Int) = (x = widemul(a, b) % INTS[k]; T = FLOATS[j];
    (T(x), T(x, RoundUp), T(x, RoundDown), float(x) == x, x == T(x), isless(T(x), x)))
const ROPS = (+, -, *, /, //, ^, (x, y) -> x == y, (x, y) -> x < y, (x, y) -> hash(x) == hash(y),
    (x, y) -> numerator(x) + denominator(y), (x, y) -> round(Int8, x), (x, y) -> floor(x),
    (x, y) -> inv(x), (x, y) -> float(x), (x, y) -> rationalize(Int8, float(y)), (x, y) -> isequal(x, float(y)))
ratop(o::Int8, a::Int8, b::Int8, c::Int8, d::Int8) = (op = ROPS[o]; o == 6 ? op(a // b, c % 4) : op(a // b, c // d))
const COPS = (+, -, *, /, ^, (x, y) -> x == y, (x, y) -> abs(x), (x, y) -> abs2(x), (x, y) -> angle(x),
    (x, y) -> sqrt(x), (x, y) -> exp(x), (x, y) -> log(x), (x, y) -> sin(x), (x, y) -> cos(x),
    (x, y) -> tanh(x), (x, y) -> asin(x), (x, y) -> acos(x), (x, y) -> atan(x), (x, y) -> asinh(x),
    (x, y) -> acosh(x), (x, y) -> atanh(x), (x, y) -> asech(x), (x, y) -> inv(x), (x, y) -> cis(real(x)),
    (x, y) -> round(x, RoundToZero), (x, y) -> x // y, (x, y) -> isequal(x, y), (x, y) -> hash(x) == hash(real(x)))
cplxop(k::Int8, o::Int8, a::Float64, b::Float64, c::Float64, d::Float64) =
    (T = FLOATS[k]; COPS[o](Complex(T(a), T(b)), Complex(T(c), T(d))))
cintop(k::Int8, o::Int8, a::Int8, b::Int8, c::Int8, d::Int8) =
    (T = INTS[k]; COPS[o](Complex(a % T, b % T), Complex(c % T, d % T)))

const POOL = (0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 1.5, 2.5, -2.5, 0.1, 1/3, prevfloat(1.0), nextfloat(1.0),
    2.0^-1074, floatmin(Float64), 1e308, floatmax(Float64), Inf, -Inf, NaN, 65504.0, 65520.0, 6.0e-8,
    3.4028235e38, 1.0e-45, 2.0^53, 2.0^53 + 2, 2.0^63, -2.0^63, 2.0^64, 9.2e18, 127.5, -128.5, 255.5,
    pi, 1e6, 1e-6)
const IPOOL = (0, 1, -1, 2, -2, 3, 7, 8, 63, 64, 127, 128, -128, 255, 256, 32767, -32768, 65535,
    typemax(Int32), typemin(Int32), typemax(UInt32), typemax(Int), typemin(Int), -3, 10, 100)

const J2L_ENTRIES = [
    Tuple{typeof(intop), Int8, Int8, Int, Int}, Tuple{typeof(intun), Int8, Int8, Int},
    Tuple{typeof(fltop), Int8, Int8, Float64, Float64},
    Tuple{typeof(fltfun), Int8, Int8, Float64}, Tuple{typeof(fltint), Int8, Int8, Int8, Float64},
    Tuple{typeof(intflt), Int8, Int8, Int, Int}, Tuple{typeof(ratop), Int8, Int8, Int8, Int8, Int8},
    Tuple{typeof(cplxop), Int8, Int8, Float64, Float64, Float64, Float64},
    Tuple{typeof(cintop), Int8, Int8, Int8, Int8, Int8, Int8},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261104)
    pick() = rand(rng) < 0.4 ? randn(rng) * 2.0^rand(rng, -30:30) : rand(rng, POOL)
    ipick() = rand(rng) < 0.4 ? rand(rng, Int) >> rand(rng, 0:62) : rand(rng, IPOOL)
    i8(lo, hi) = rand(rng, Int8(lo):Int8(hi))
    for i in 1:400
        push!(J2L_CALLS, ("intop $i", intop, (i8(1, length(INTS)), i8(1, length(IOPS)), ipick(), ipick())))
        push!(J2L_CALLS, ("intun $i", intun, (i8(1, length(INTS)), i8(1, length(IUNS)), ipick())))
        push!(J2L_CALLS, ("fltop $i", fltop, (i8(1, 3), i8(1, length(FOPS)), pick(), pick())))
        push!(J2L_CALLS, ("fltfun $i", fltfun, (i8(1, 3), i8(1, length(FUNS)), pick())))
        push!(J2L_CALLS, ("fltint $i", fltint, (i8(1, length(INTS)), i8(1, 3), i8(1, length(ROUNDS)), pick())))
    end
    for i in 1:200
        push!(J2L_CALLS, ("intflt $i", intflt, (i8(1, length(INTS)), i8(1, 3), ipick(), ipick())))
        push!(J2L_CALLS, ("ratop $i", ratop, (i8(1, length(ROPS)), i8(-128, 127), i8(-128, 127),
            rand(rng, Int8), rand(rng, (Int8(0), Int8(1), Int8(-1), rand(rng, Int8))))))
        push!(J2L_CALLS, ("cplxop $i", cplxop, (i8(1, 3), i8(1, length(COPS)), pick(), pick(), pick(), pick())))
        push!(J2L_CALLS, ("cintop $i", cintop, (i8(1, length(INTS)), i8(1, length(COPS)), i8(-128, 127),
            i8(-128, 127), i8(-128, 127), i8(-128, 127))))
    end
end
