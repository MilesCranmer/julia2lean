# Functions of DynamicExpressions.jl on its own tree type, and its constructors.
using DynamicExpressions

const Tree = Node{Float64,2}

nodes(t::Tree) = count_nodes(t)
depth(t::Tree) = count_depth(t)
constants(t::Tree) = count_constant_nodes(t)
hasconst(t::Tree) = has_constants(t)
hasops(t::Tree) = has_operators(t)
same(s::Tree, t::Tree) = s == t

constant(val::Float64) = Tree(; val)
variable(feature::UInt16) = Tree(; feature)
unary(op::UInt8, l::Tree) = Tree(; op, children=(l,))
binary(op::UInt8, l::Tree, r::Tree) = Tree(; op, children=(l, r))
