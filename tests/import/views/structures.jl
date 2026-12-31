# A linked list
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const List = Union{Nothing,ListNode}

len(l::List) = l === nothing ? 0 : 1 + len(l.next)
total(l::List) = l === nothing ? 0 : l.value + total(l.next)
has(l::List, x::Int) = l !== nothing && (l.value == x || has(l.next, x))

# A binary search tree
mutable struct TreeNode
    key::Int
    left::Union{Nothing,TreeNode}
    right::Union{Nothing,TreeNode}
end
const BST = Union{Nothing,TreeNode}

entries(t::BST) = t === nothing ? 0 : 1 + entries(t.left) + entries(t.right)
function lookup(t::BST, k::Int)
    t === nothing && return false
    k == t.key && return true
    return lookup(k < t.key ? t.left : t.right, k)
end

# Expressions as immutable structs, with one method for each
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
evaluate(::Var, x::Int) = x
evaluate(e::Add, x::Int) = evaluate(e.l, x) + evaluate(e.r, x)
evaluate(e::Mul, x::Int) = evaluate(e.l, x) * evaluate(e.r, x)
value(e::Ex, x::Int) = evaluate(e, x)
