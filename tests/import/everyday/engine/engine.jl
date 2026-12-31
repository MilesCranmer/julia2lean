fact(n::Int) = n <= 1 ? 1 : n * fact(n - 1)
fib(n::Int) = n < 2 ? n : fib(n - 1) + fib(n - 2)
power(b::Int, e::Int) = e == 0 ? 1 : b * power(b, e - 1)
is_even(n::Int) = n == 0 ? true : is_odd(n - 1)
is_odd(n::Int) = n == 0 ? false : is_even(n - 1)
female(n::Int) = n == 0 ? 1 : n - male(female(n - 1))
male(n::Int) = n == 0 ? 0 : n - female(male(n - 1))
strict(n::Int) = n < 0 ? throw(DomainError(n, "negative")) : n == 0 ? 0 : 1 + strict(n - 1)
caught(n::Int) = try strict(n) catch; -1 end
waits(n::Int) = n > 0 ? 1 : waits(n)
halves(x::Float64) = x < 1.0 ? x : halves(x / 2) + 1.0
fibpair(n::Int) = n <= 0 ? (0, 1) : ((a, b) = fibpair(n - 1); (b, a + b))
fibfast(n::Int) = fibpair(n)[1]
function catalan(n::Int)
    n <= 0 && return 1
    s = 0
    for i in 0:n-1
        s += catalan(i) * catalan(n - 1 - i)
    end
    return s
end

pick(i::Int) = [10, 20, 30][i]
pick_tuple(a::Int, b::Int, i::Int) = (a, b)[i]
store(i::Int, x::Int) = (v = [1, 2, 3]; v[i] = x; v[1] + v[2])
among(x::Int) = x in [1, 2, 3]
greeting(x::Int) = x + length("hello")
byte(i::Int) = Int(codeunit("hello", i))
first_square(x::Int) = (for i in 1:4; i * i > x && return i; end; 0)
squares(n::Int) = sum(i^2 for i in 1:n)
median(a::Int, b::Int, c::Int) = sort([a, b, c])[2]
appended(a::Int) = (v = [a]; append!(v, [1, 2]); v[1] + length(v))
running(a::Int, b::Int) = cumsum([a, b, 1])[3]
lookup(x::Int) = get(Dict(1 => 10, 2 => 20), x, 0)

const BUFFER = [1, 2, 3]
@eval inlined_global(i::Int) = $BUFFER[1] + i
named_global(i::Int) = BUFFER[1] + i
grows(n::Int) = n <= 0 ? 0 : sum([n, 1]) + grows(n - 1)

function collatz(n::Int)
    k = 0
    while n != 1
        n = iseven(n) ? n ÷ 2 : 3n + 1
        k += 1
    end
    return k
end
