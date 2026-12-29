using DynamicExpressions

const Tree = Node{Float64,2}

nodes(t::Tree) = count_nodes(t)
depth(t::Tree) = count_depth(t)
constants(t::Tree) = count_constant_nodes(t)
hasconst(t::Tree) = has_constants(t)
hasops(t::Tree) = has_operators(t)
same(s::Tree, t::Tree) = s == t
