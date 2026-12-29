# Additional DynamicExpressions.jl 2.14.0 calls, recorded independently of dynexpr.jl.
using DynamicExpressions
using DynamicExpressions: allocate_container, copy_into!

const OPS = OperatorEnum(1 => (abs,), 2 => (+, *))
const TRI_OPS = OperatorEnum(3 => (clamp,))
const N = Node{Float64,2}
const G = GraphNode{Float64,2}
const T3 = Node{Float32,3}

# (x + 2) * (x + 2), with the same branch or two equal branches (src/base.jl).
branch() = G(; op=1, children=(G(; feature=1), G(; val=2.0)))
function graph(k::Int)
    a = branch()
    return G(; op=2, children=(a, k == 1 ? a : branch()))
end
aliased(t) = get_child(t, 1) === get_child(t, 2)
function graph_nodes(k::Int)
    t = graph(k)
    return (count_nodes(t), count_nodes(t; break_sharing=Val(true)))
end
graph_constants(k::Int) = count_constant_nodes(graph(k))
graph_copy(k::Int) = aliased(copy_node(graph(k)))
graph_split(k::Int) = aliased(copy_node(graph(k); break_sharing=Val(true)))
graph_print(k::Int) = string_tree(graph(k), OPS)
function graph_buffer(k::Int)
    t = graph(k)
    dest = allocate_container(t)
    s = copy_into!(dest, t)
    return (s === dest[end], aliased(s), get_child(s, 1) !== get_child(t, 1))
end

function ternary(k::Int)
    a = k == 1 ? T3(; feature=1) : T3(; val=3f0)
    return T3(; op=1, children=(a, T3(; val=-1f0), T3(; val=2f0)))
end
function ternary_eval(k::Int)
    y, ok = eval_tree_array(ternary(k), [-3f0 1f0], TRI_OPS)
    return (y[1], y[2], ok)
end
ternary_print(k::Int) = string_tree(ternary(k), TRI_OPS)
function ternary_fold(k::Int)
    t = simplify_tree!(ternary(k), TRI_OPS)
    return (count_nodes(t), t.degree == 0 ? t.val : get_child(t, 3).val)
end
leaf_weight(t) = t.constant ? 1 : 2
branch_weight(t) = Int(t.degree)
weighted_sum(p, a, b, c) = p + a + 2b + 3c
ternary_weight(k::Int) = tree_mapreduce(leaf_weight, branch_weight, weighted_sum, ternary(k), Int)

# k selects addition or multiplication in (u op 2) op 3.
function binary(k::Int)
    a = N(; op=k, children=(N(; feature=1), N(; val=2.0)))
    return N(; op=k, children=(a, N(; val=3.0)))
end
expression(k::Int) = Expression(binary(k); operators=OPS, variable_names=["u"])
function expression_eval(k::Int)
    y, ok = eval_tree_array(expression(k), [1.0 -2.0])
    return (y[1], y[2], ok)
end
expression_print(k::Int) = string_tree(expression(k))
function expression_copy(k::Int)
    ex = expression(k)
    other = copy(ex)
    return (get_tree(other) == get_tree(ex), get_tree(other) === get_tree(ex))
end
function replaced(k::Int)
    ex = expression(k)
    return string_tree(with_contents(ex, get_child(get_tree(ex), 1)))
end
function parsed(k::Int)
    expr = k == 1 ? :(u + 2.0) : :(abs(u * v))
    return parse_expression(expr; operators=OPS, variable_names=["u", "v"])
end
function parsed_shape(k::Int)
    t = get_tree(parsed(k))
    return (count_nodes(t), count_depth(t), count_constant_nodes(t))
end
function parsed_eval(k::Int)
    y, ok = eval_tree_array(parsed(k), [1.0 -2.0; -3.0 4.0])
    return (y[1], y[2], ok)
end

# Leaf gradients need no Zygote extension (src/EvaluateDerivative.jl).
function feature_gradient(k::Int)
    y, d, ok = eval_grad_tree_array(N(; feature=k), [2.0 3.0; 4.0 5.0], OPS; variable=true)
    return (y[1], d[1, 1], d[2, 1], ok)
end
function joint_gradient(k::Int)
    t = k == 1 ? N(; feature=1) : N(; val=2.0)
    y, d, ok = eval_grad_tree_array(t, [-1.0 3.0], OPS; variable=Val(:both))
    return (y[1], size(d, 1), d[1, 1], d[end, 1], ok)
end

# src/NodePreallocation.jl copies children before their parent into the buffer.
function buffered_copy(k::Int)
    t = binary(k)
    dest = allocate_container(t)
    s = copy_into!(dest, t)
    return (s == t, s === dest[end], get_child(s, 1) !== get_child(t, 1))
end
function converted(k::Int)
    t = convert(T3, binary(k))
    return (get_child(t, 2).val, convert(N, t) == binary(k))
end
function unshared_conversion(k::Int)
    t = convert(N, graph(k))
    return (count_nodes(t), aliased(t))
end
function folded(k::Int)
    a = N(; op=k, children=(N(; val=2.0), N(; val=3.0)))
    t = N(; op=1, children=(N(; feature=1), a))
    simplify_tree!(t, OPS)
    return (count_nodes(t), get_child(t, 2).val)
end
function combined_value(k::Int)
    t = combine_operators!(binary(k), OPS)
    return (count_nodes(t), get_child(t, 2).val)
end
format_constant(v) = string("[", v, "]")
formatted(k::Int) = string_tree(binary(k), OPS; variable_names=["time"], f_constant=format_constant, pretty=true)

operator_index(t) = t.degree == 0 ? 0 : Int(t.op)
operator_sum(k::Int) = tree_mapreduce(operator_index, +, binary(k), Int)
unique_weight(w, shared) = shared ? 0 : w
graph_weight(k::Int) = tree_mapreduce(leaf_weight, branch_weight, +, graph(k), Int; f_on_shared=unique_weight)

const WRAPPERS = (
    graph_nodes, graph_constants, graph_copy, graph_split, graph_print, graph_buffer,
    ternary_eval, ternary_print, ternary_fold, ternary_weight,
    expression_eval, expression_print, expression_copy, replaced, parsed_shape, parsed_eval,
    feature_gradient, joint_gradient, buffered_copy, converted, unshared_conversion,
    folded, combined_value, formatted, operator_sum, graph_weight,
)
const J2L_ENTRIES = Any[Tuple{typeof(f), Int} for f in WRAPPERS]
const J2L_CALLS = Tuple{String, Any, Tuple}[("$(nameof(f)) $k", f, (k,)) for f in WRAPPERS for k in 1:2]
