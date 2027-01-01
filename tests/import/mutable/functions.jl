# Mutable structs as arguments: read, changed and returned.

mutable struct Counter
    n::Int
end
bump!(c::Counter) = (c.n += 1; c)
reset!(c::Counter) = (c.n = 0; nothing)
value(c::Counter) = c.n
take!(c::Counter) = (old = c.n; c.n = 0; old)
maybe!(c::Counter, go::Bool) = (go && (c.n += 1); c.n)
function run!(c::Counter, k::Int)
    for i in 1:k
        c.n += i
    end
    c
end
fresh(c::Counter) = Counter(c.n)
larger(a::Counter, b::Counter) = a.n > b.n ? a : b

mutable struct Account
    balance::Int
    open::Bool
end
function withdraw!(a::Account, x::Int)
    x > a.balance && throw(ArgumentError("too much"))
    a.balance -= x
    a.balance
end
function transfer!(a::Account, b::Account, x::Int)
    a.balance -= x
    b.balance += x
    nothing
end

struct Vec2
    x::Float64
    y::Float64
end
mutable struct Particle
    pos::Vec2
    vel::Vec2
end
step!(p::Particle, dt::Float64) = (p.pos = Vec2(p.pos.x + dt * p.vel.x, p.pos.y + dt * p.vel.y); p)

# Objects inside other values.
struct Game
    score::Counter
    level::Int
end
win!(g::Game) = (g.score.n += g.level; nothing)
mutable struct Both
    a::Counter
    b::Counter
end
swap!(x::Both) = (t = x.a; x.a = x.b; x.b = t; nothing)
share!(x::Both, c::Counter) = (x.a = c; c.n = 7; x.a.n)
count!(c::Union{Nothing,Counter}) = c === nothing ? 0 : (c.n += 1)

increase!(r::Base.RefValue{Int}) = (r[] += 1; r[])
tick!(r::Ref{Int}) = (r[] += 1; nothing)
mutable struct Box{T}
    x::T
end
put_in!(b::Box{T}, y::T) where T = (b.x = y; b)

# Loops inside each other, and a method that calls itself.
function table!(b::Box{Int}, n::Int)
    for i in 1:n, j in 1:i
        b.x += i * j
    end
    b.x
end
function count_calls!(calls::Ref{Int}, n::Int)
    calls[] += 1
    n < 2 ? n : count_calls!(calls, n - 1) + count_calls!(calls, n - 2)
end

# Two arguments are different objects.
same(a::Counter, b::Counter) = a === b

# The answer depends on where the object is.
place(c::Counter) = objectid(c)
