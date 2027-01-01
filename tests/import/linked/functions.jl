# A linked list
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end

len(l::Union{Nothing,ListNode}) = l === nothing ? 0 : 1 + len(l.next)
function total(l::Union{Nothing,ListNode})
    s = 0
    while l !== nothing
        s += l.value
        l = l.next
    end
    s
end
has(l::Union{Nothing,ListNode}, x::Int) = l !== nothing && (l.value == x || has(l.next, x))
prepend(l::Union{Nothing,ListNode}, x::Int) = ListNode(x, l)
firstvalue(l::ListNode) = l.value

# A search tree
struct Tree
    key::Int
    left::Union{Nothing,Tree}
    right::Union{Nothing,Tree}
end

lookup(t::Union{Nothing,Tree}, k::Int) = t === nothing ? false : k == t.key ? true : lookup(k < t.key ? t.left : t.right, k)
insert(t::Union{Nothing,Tree}, k::Int) = t === nothing ? Tree(k, nothing, nothing) :
    k < t.key ? Tree(t.key, insert(t.left, k), t.right) : Tree(t.key, t.left, insert(t.right, k))
depth(t::Union{Nothing,Tree}) = t === nothing ? 0 : 1 + max(depth(t.left), depth(t.right))

# Expressions, with one method for each kind
abstract type Ex end
struct Num <: Ex
    value::Int
end
struct Var <: Ex end
struct Add <: Ex
    l::Ex
    r::Ex
end
struct Mul <: Ex
    l::Ex
    r::Ex
end

evaluate(e::Num, x::Int) = e.value
evaluate(e::Var, x::Int) = x
evaluate(e::Add, x::Int) = evaluate(e.l, x) + evaluate(e.r, x)
evaluate(e::Mul, x::Int) = evaluate(e.l, x) * evaluate(e.r, x)
run(e::Ex, x::Int) = evaluate(e, x)
