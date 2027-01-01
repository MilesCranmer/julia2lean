# Names and types that could clash in Lean. None of them keeps the others from being imported.
plain(x::Int) = x + 1

# A field with a union of two numbers
struct Reading; value::Union{Int,Float64}; ok::Bool; end
steady(r::Reading) = r.ok
count_of(r::Reading) = r.value isa Int ? r.value : 0

# Two lists of types with one name in Lean
struct A; x::Int; end
struct B; x::Int; end
struct A_B; x::Int; end
clash(t::A_B) = t.x + 1
clash(a::A, b::B) = a.x + b.x
clash(a::Int, b::Int) = a - b

# Keywords: with the type of an argument, and next to an argument without a name
add_one(x::T; d::T=one(T)) where {T} = x + d
unnamed(::Int; x1::Int=1) = x1

# Names of fields and of types
struct Made; mk::Int; mk_::Int; end
both_made(m::Made) = m.mk - m.mk_
abstract type Dotted end
module Left_Right
    import ..Dotted
    struct C <: Dotted; x::Int; end
end
module Left
    module Right
        import ...Dotted
        struct C <: Dotted; x::Int; end
    end
end
dotted(d::Dotted) = d.x
struct Tagged{S}; x::Int; end
quotes(t::Tagged{Symbol("a»b")}) = t.x
dollar(t::Tagged{Symbol("a\$b\"-/")}) = t.x + 1
opening(t::Tagged{Symbol("a/-b")}) = t.x + 2
struct Noted{A,B}; x::Int; end
noted(n::Noted{Int32(1), :number1_}) = n.x
var"m»1"(x::Int) = x + 1
var"m\n2"(x::Int) = x + 2
module Julia
    struct List; x::Int; end
end
struct List; x::Int; end
lists(a::Julia.List, b::List) = a.x - b.x

# An enumeration that Julia code defines by hand, with one value twice
primitive type Twice <: Enum{Int32} 32 end
const FIRST = reinterpret(Twice, Int32(7))
Base.instances(::Type{Twice}) = (FIRST, FIRST)
Base.Symbol(::Twice) = :first
number(t::Twice) = reinterpret(Int32, t)
primitive type Unlisted <: Enum{Int32} 32 end
unlisted(t::Unlisted) = reinterpret(Int32, t)

# Methods that share a line
module Inner
    sized(x::Int; by::Int=1) = x + by; sized!(x::Int; by::Int=1) = x + 100 * by
end
for f in (:third, :first_, :second), T in (Int, Bool)
    @eval $f(x::$T) = (x, $(QuoteNode(f)))
end
