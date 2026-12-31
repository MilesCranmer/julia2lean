# Emit Lean examples for the heap Julia actually built, including unused slots.
include("trees.jl")

v = Tree(; feature=1)
k = Tree(; val=1.0)
u = Tree(; op=1, children=(v,))
b = Tree(; op=1, children=(v, k))
changed = copy_node(b)
changed.degree = 1
assigned = Tree(; val=3.0)
set_node!(assigned, u)
cloned = deepcopy(assigned)
simplified = simplify_tree!(Tree(; op=1, children=(k,)), OperatorEnum(; unary_operators=[-]))
@assert assigned.children[2].x === u && cloned.children[2].x !== cloned
@assert !changed.children[2].null && simplified.degree == 0 && simplified.val == -1.0

# Keep identity even for equal nodes, and follow references past the active tree.
roots = [u, v, k, b, copy_node(u), assigned, cloned, simplified, changed]
heap = copy(roots)
function address(t)
    i = findfirst(x -> x === t, heap)
    isnothing(i) ? length(push!(heap, t)) - 1 : i - 1
end

function object(t)
    slot(s) = "(.struct_ slot [JuliaPrim.val w $(s.null), .obj $(address(s.x))])"
    children = if isdefined(t, :children)
        x, y = t.children
        "some (.struct_ (.dt w.wk.tuple [.ty slot, .ty slot]) [$(slot(x)), $(slot(y))])"
    else
        "none"
    end
    scalar(x) = "some (JuliaPrim.val w ($x : $(typeof(x))))"
    val = t.degree == 0 && t.constant ? "some (JuliaPrim.val w ($(t.val) : Float))" :
          "some (.bits (.dt w.wk.float64 []) 64 $(reinterpret(UInt64, t.val)))"
    fields = [scalar(t.degree), scalar(t.constant), val, scalar(t.feature), scalar(t.op), children]
    "{ ty := node, fields := #[$(join(fields, ", "))] }"
end

function tree(t)
    t.degree == 0 && return t.constant ? "(.constant ($(t.val)))" : "(.variable $(t.feature))"
    l, r = t.children
    t.degree == 1 && return "(.unary $(t.op) $(tree(l.x)))"
    "(.binary $(t.op) $(tree(l.x)) $(tree(r.x)))"
end

println("import Laws\nopen J2L\nnoncomputable section")
println("def snapshot (w : World) (node slot : JType) : Heap := #[")
println(join((object(t) for t in heap), ",\n"), "\n]")
println("example : ∃ w node slot, ", join(("Tree.At (snapshot w node slot) (.obj $(address(t))) $(tree(t))" for t in roots), " ∧\n    "), " := by")
println("  repeat apply Exists.intro\n  simp only [Tree.At]\n  repeat' first | apply Exists.intro | exact rfl | exact J2L.Import.read64_toBits _ | apply And.intro")
for t in roots
    for f in (nodes, depth, constants, hasconst, hasops)
        println("example : $f $(tree(t)) = $(f(t)) := by decide")
    end
    println("example : same $(tree(t)) $(tree(t)) = $(same(t, t)) := by decide")
end
