# Ordinary code with types of its own. Each function stands for one way in which such code is written.

struct Vec2
    x::Float64
    y::Float64
end
Base.zero(::Type{Vec2}) = Vec2(0.0, 0.0)

struct Line
    slope::Int
    offset::Int
end
(l::Line)(x::Int) = l.slope * x + l.offset

struct Box{T}
    content::T
end
unwrap(b::Box) = b.content

largest(a::Int, rest::Int...) = max(a, rest...)
single(x::Int) = (x,)
swap(p::Tuple{Int,Tuple{Int,Int}}) = (p[2], p[1])

struct Item
    name::String
    price::Int
    category::Symbol
end
taxed(i::Item) = i.category === :food ? i.price : i.price + i.price * 20 ÷ 100
rename(i::Item, name::String) = Item(name, i.price, i.category)
is_called(i::Item, name::String) = i.name == name
sign_of(x::Int) = x > 0 ? :positive : :other

struct Card
    rank::Int
    function Card(rank::Int)
        2 <= rank <= 14 || error("bad rank $rank")
        new(rank)
    end
end
next_card(c::Card) = Card(c.rank + 1)

function days(m::Int)
    @assert 1 <= m <= 12 "month $m is out of range"
    m == 2 ? 28 : m in (4, 6, 9, 11) ? 30 : 31
end

# A name that Lean uses.
struct List
    n::Int
end
doubled(l::List) = List(2 * l.n)

digit(c::Char) = Int(c) - Int('0')

# `by` has no default value, so only `scaled_with` can run.
scaled(x::Int; by::Int) = x * by

# `tilt` and `tilt!` are two functions, also with keywords.
tilt(x::Int; by::Int=1) = x + by
tilt!(x::Int; by::Int=1) = x + 100 * by

# Julia prints `Sized{Int32(1)}` and `Sized{1}` in the same way.
struct Sized{N}
    x::Int
end
kind(s::Sized{Int32(1)}) = s.x == 987654321 ? 1 : 0
kind(s::Sized{1}) = s.x == 987654321 ? 2 : 0
kind(s::Sized{-1}) = s.x + 3

# `repr` makes the text of this error.
odd_only(x::Int) = isodd(x) ? x : error(repr(x))

# Numbers have no form as an image, so this `repr` throws.
drawn(x::Int) = (repr("image/png", x); 1)

# The text decides the result.
printed(x::Int) = length(string(x))
sametext(x::Int) = string(x) == "7"

# These read the text of an error that they catch.
function message_length(x::Int)
    try
        x == 7 && error("bad value: $x")
        0
    catch e
        e isa ErrorException ? length(e.msg) : -1
    end
end
function has_message(x::Int)
    try
        @assert x != 7 "failed at $x"
        1
    catch e
        e isa AssertionError && e.msg == "failed at 7" ? 2 : 3
    end
end
function outer_message(x::Int)
    try
        try
            x == 7 && error("inner $x")
            0
        catch e
            error("outer ", e.msg)
        end
    catch e
        e isa ErrorException ? length(e.msg) : -1
    end
end

# This one only asks for the type of the error.
function caught(x::Int)
    try
        x == 7 && error("bad value: $x")
        0
    catch e
        e isa ErrorException ? 1 : 2
    end
end

# A `show` method of the program makes the text of this error, and it throws an error of its own.
struct Loud
    n::Int
end
Base.show(io::IO, x::Loud) = throw(DomainError(x.n))
complain(x::Int) = error("bad: $(Loud(x))")

# The function to apply is an argument.
twice(f, x::Int) = f(f(x))

# How long a text is.
nameless(s::String) = isempty(s)
bytes_left(s::String, n::Int) = n - ncodeunits(s)

# What a text or a symbol is made of.
initial(s::String) = isempty(s) ? 0x00 : codeunit(s, 1)
same_tag(a::Symbol, b::Symbol) = a === b
codepoint_(c::Char) = UInt32(c)
