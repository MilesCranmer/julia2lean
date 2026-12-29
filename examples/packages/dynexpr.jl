# Functions of DynamicExpressions.jl on example trees, recorded in Julia and replayed in Lean.
using DynamicExpressions
import DynamicExpressions.NodeUtilsModule: is_node_constant

const OPS = OperatorEnum(1 => (abs, -), 2 => (+, *, -))
const N = Node{Float64,2}

x(i) = N(; feature=i)
c(v) = N(; val=v)
un(op, a) = N(; op, children=(a,))
bin(op, a, b) = N(; op, children=(a, b))

function tree(k::Int)
    k == 1 && return x(1)                                                   # x1
    k == 2 && return c(2.5)                                                 # 2.5
    k == 3 && return bin(1, x(1), c(1.0))                                   # x1 + 1
    k == 4 && return bin(2, bin(1, x(1), c(1.0)), un(1, x(2)))              # (x1 + 1) * abs(x2)
    k == 5 && return bin(1, c(1.0), c(2.0))                                 # 1 + 2
    k == 6 && return bin(1, bin(1, x(1), c(1.0)), c(2.0))                   # (x1 + 1) + 2
    k == 7 && return bin(2, c(2.0), bin(2, x(1), c(3.0)))                   # 2 * (x1 * 3)
    k == 8 && return un(2, un(1, c(-1.5)))                                  # -abs(-1.5)
    k == 9 && return bin(3, bin(2, x(1), x(1)), bin(2, x(2), c(0.5)))       # x1 * x1 - x2 * 0.5
    k == 10 && return bin(2, c(1e300), bin(2, x(1), c(1e300)))              # overflows
    return bin(2, bin(3, bin(2, bin(1, x(1), x(2)), c(2.0)), un(1, x(1))), un(2, bin(3, x(2), c(3.0))))
end

nodes(k::Int) = count_nodes(tree(k))
depth(k::Int) = count_depth(tree(k))
constants(k::Int) = count_constant_nodes(tree(k))
hasconst(k::Int) = has_constants(tree(k))
hasops(k::Int) = has_operators(tree(k))
isconst(k::Int) = is_node_constant(tree(k))
same(j::Int, k::Int) = tree(j) == tree(k)
copied(k::Int) = (t = tree(k); s = copy_node(t); (s == t, s === t))
hashed(k::Int) = hash(tree(k))
simplified(k::Int) = (t = simplify_tree!(tree(k), OPS); (count_nodes(t), count_constant_nodes(t)))
combined(k::Int) = (t = combine_operators(tree(k), OPS); (count_nodes(t), count_constant_nodes(t)))
printed(k::Int) = string_tree(tree(k), OPS)
evaluated(k::Int) = ((y, ok) = eval_tree_array(tree(k), [1.0 2.0; 3.0 -4.0], OPS); (y[1], y[2], ok))
function doubled(k::Int)
    t = tree(k)
    values, refs = get_scalar_constants(t)
    set_scalar_constants!(t, 2 .* values, refs)
    y, ok = eval_tree_array(t, [1.0 2.0; 3.0 -4.0], OPS)
    (length(values), y[1], y[2], ok)
end

const UNARY = (nodes, depth, constants, hasconst, hasops, isconst, copied, hashed, simplified, combined, printed, evaluated, doubled)
const J2L_ENTRIES = Any[Tuple{typeof(same), Int, Int}]
const J2L_CALLS = Tuple{String, Any, Tuple}[]
for f in UNARY
    push!(J2L_ENTRIES, Tuple{typeof(f), Int})
    for k in 1:11
        push!(J2L_CALLS, ("$(nameof(f)) $k", f, (k,)))
    end
end
for (j, k) in ((1, 1), (1, 2), (3, 3), (3, 6), (4, 4), (11, 11))
    push!(J2L_CALLS, ("same $j $k", same, (j, k)))
end
