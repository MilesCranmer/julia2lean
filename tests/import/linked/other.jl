# Other types with the names of functions.jl
struct ListNode
    value::Float64
    next::Union{Nothing,ListNode}
end
first_or_zero(l::Union{Nothing,ListNode}) = l === nothing ? 0.0 : l.value

abstract type Tree end
struct Leaf <: Tree end
struct Fork <: Tree
    left::Tree
    right::Tree
end
fork(t::Tree) = Fork(t, t)
leaves(t::Tree) = t isa Leaf ? 1 : leaves(t.left) + leaves(t.right)
