# Every method here must be imported by `import_julia "numbers.jl"`, except the helper
# `len`, whose arguments are structs.

# Straight-line code and branches
clampadd(a::Int8, b::Int8) = a + b > 100 ? Int8(100) : a + b
midpoint(lo::Int, hi::Int) = (lo + hi) ÷ 2
avg(a::Int, b::Int) = (a & b) + ((a ⊻ b) >> 1)
signword(x::Int) = x >>> 63
absdiff(a::UInt8, b::UInt8) = a > b ? a - b : b - a

# Two methods of one function: imported as `double.Int8` and `double.Int64`
double(x::Int8) = x + x
double(x::Int64) = x + x

# Results that are true or false
isneg(x::Int) = x < 0
bothneg(a::Int, b::Int) = isneg(a) && isneg(b)

# Exceptions, escaping and caught
clampdiv(a::Int, b::Int) = b == 0 ? 0 : a ÷ b
trydiv(a::Int, b::Int) = try div(a, b) catch; -1 end

# Loops
function sumto(n::Int)
    s = 0
    i = 1
    while i <= n
        s += i
        i += 1
    end
    return s
end

function sumrange(n::Int)
    s = 0
    for i in 1:n
        s += i
    end
    return s
end

function sum4(a::Int)
    s = 0
    for i in 1:4
        s += a * i
    end
    return s
end

function gcd2(a::Int, b::Int)
    while b != 0
        a, b = b, rem(a, b)
    end
    return a
end

function collatz(n::Int)
    k = 0
    while n != 1
        n = iseven(n) ? n ÷ 2 : 3n + 1
        k += 1
    end
    return k
end

# Small arrays, and a method chosen by the data
pairsum(a::Int, b::Int) = (v = [a, b]; v[1] + v[2])

struct Meters; x::Int; end
struct Feet; x::Int; end
len(m::Meters) = m.x
len(f::Feet) = f.x * 3
pick(c::Bool, x::Int) = len(c ? Meters(x) : Feet(x))
