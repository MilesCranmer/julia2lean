# Names that Lean cannot write, and shapes that the independent review found
mutable struct LNode
    v::Int
    next::Union{Nothing,LNode}
end
const LList = Union{Nothing,LNode}

# Two pairs that start with `nothing`, with different Lean types
first_two(l::LList) = l === nothing ? (0, nothing) : (l.v, l.next)
pair_int_maybe(l::LList) = l === nothing ? (0, nothing) : (1, l.v)

# The argument that changes is also what the method returns, or a part of it
mut_ret_self!(l::LNode, d::Int) = (l.v += d; l)
mut_ret_part!(l::LNode, d::Int) = (l.v += d; l.next)
function mut_two_args!(a::LNode, b::LNode)
    a.v += 1
    a.v + b.v
end

# Two lists in one struct
struct TwoLists
    a::LList
    b::LList
end
function mut_two_fields!(p::TwoLists)
    if p.a !== nothing
        p.a.v += 1
    end
    if p.b !== nothing
        p.b.v += 1
    end
    nothing
end

# A tuple with one element is written `(x,)`
mutable struct Tup1Node
    v::Int
    kids::Tuple{Union{Nothing,Tup1Node}}
end
t1_len(t::Union{Nothing,Tup1Node}) = t === nothing ? 0 : 1 + t1_len(t.kids[1])
t1_new(t::Tup1Node) = Tup1Node(t.v + 1, (t,))

mutable struct LinkedSym{S}
    v::Int
    next::Union{Nothing,LinkedSym{S}}
end
ls_guill(l::Union{Nothing,LinkedSym{Symbol("a»b")}}) = l === nothing ? 0 : l.v + ls_guill(l.next)
struct Odd
    var"v»1"::Int
    var"next «"::Union{Nothing,Odd}
end
odd_sum(o::Union{Nothing,Odd}) = o === nothing ? 0 : getfield(o, 1) + odd_sum(getfield(o, 2))
odd_new(o::Odd) = Odd(getfield(o, 1) + 1, o)
mutable struct var"Un»set"
    v::Int
    var"ne»xt"::var"Un»set"
    var"Un»set"(v) = new(v)
    var"Un»set"(v, n) = new(v, n)
end
unset_count(u::var"Un»set") = isdefined(u, 2) ? 1 + unset_count(getfield(u, 2)) : 0
