using TOML

# `nothing` leaves that part of a Nullable unconstrained. A child index
# denotes a binder, with zero reserved for self.
struct ViewSlot
    null::Union{Nothing, Bool}
    child::Union{Nothing, Int}
end

isviewslot(S, t) = isconcretetype(S) && nameof(S) === :Nullable && !ismutabletype(S) &&
                   fieldtypes(S) == (Bool, t)

const ViewField = Union{Bool, UInt8, Int, Vector{ViewSlot}}
struct TreeCase
    types::Vector{DataType}
    fields::Dict{Symbol, ViewField}
end

struct TreeView
    name::String
    type::DataType
    nullable::Union{Nothing, DataType}
    cases::Vector{TreeCase}
end

const VIEWS = Dict{DataType, TreeView}()

leanarg(t) = haskey(VIEWS, t) ? VIEWS[t].name : t === Float64 ? "Float" : string(t)
canview(t) = t isa DataType && isconcretetype(t) && ismutabletype(t) && isstructtype(t) && parentmodule(t) !== Core

function layout(e, t)
    v = VIEWS[t]
    (; name=v.name, type=J2LTranslator.jtype(e, t), fields=string.(fieldnames(t)),
       nullable=isnothing(v.nullable) ? "" : J2LTranslator.jtype(e, v.nullable))
end

# Resolve only names and type parameters, never calls or other Julia expressions.
function viewtype(text)
    bad() = fail("cannot resolve julia_view type `$text`: expected a Julia type name in the imported file")
    function lookup(x)
        x isa Int && return x
        if Meta.isexpr(x, :curly)
            args = map(lookup, x.args)
            first(args) isa UnionAll || bad()
            return Core.apply_type(args...)
        end
        mod, name = if x isa Symbol
            Main, x
        elseif Meta.isexpr(x, :., 2) && x.args[2] isa QuoteNode
            lookup(first(x.args)), x.args[2].value
        else
            bad()
        end
        name isa Symbol && Base.isidentifier(name) && mod isa Module && isdefined(mod, name) || bad()
        getglobal(mod, name)
    end
    t = lookup(Meta.parse(text; raise=false))
    canview(t) || fail("unsupported julia_view type `$text`: expected a concrete mutable struct")
    for (i, key) in enumerate(fieldnames(t))
        (isconst(t, key) || Base.isfieldatomic(t, i)) && fail("julia_view `$text`: unsupported const or atomic field `$key`")
    end
    t
end

function readview(spec)
    name = spec["name"]
    all(Base.isidentifier, split(name, '.')) || fail("invalid julia_view name `$name`")
    t = viewtype(spec["julia"])
    types = Dict(leanarg(u) => u for u in SUPPORTED)
    types[last(split(name, '.'))] = t
    nullable = nothing
    cases = TreeCase[]
    for c in spec["cases"]
        bad(msg) = fail("julia_view $name.$(c["name"]) for $t: $msg")
        args = c["args"]
        length(args) == length(c["types"]) && allunique(args) && all(Base.isidentifier, args) ||
            bad("expected a distinct, typed name for each argument")
        ts = DataType[haskey(types, u) ? types[u] : bad("unsupported argument type `$u`") for u in c["types"]]
        count(==(t), ts) <= 2 || bad("at most two children are supported")
        used = falses(length(args))
        function binder(x, expected)
            i = findfirst(==(x), args)
            isnothing(i) && bad("no argument `$x`")
            used[i] && bad("repeated argument `$x`")
            ts[i] === expected || bad("argument `$x` needs $(leanarg(expected)), got $(c["types"][i])")
            used[i] = true
            i
        end
        fields = Dict{Symbol, ViewField}()
        for (key, value) in c["fields"]
            f = Symbol(key)
            hasfield(t, f) || bad("no field `$key` on $t")
            value == "_" && continue
            F = fieldtype(t, f)
            fields[f] = if value isa Bool
                F === Bool || bad("field $key has type $F, expected Bool")
                value
            elseif value isa Integer
                F === UInt8 || bad("field $key has type $F, expected UInt8")
                UInt8(value)
            elseif value isa Vector
                slots = value
                F <: Tuple && isconcretetype(F) && 1 <= length(slots) <= 2 && fieldcount(F) == length(slots) ||
                    bad("field $key has type $F, got $(length(slots)) children slots")
                slot = fieldtype(F, 1)
                F === NTuple{length(slots),slot} && isviewslot(slot, t) && nullable in (nothing, slot) ||
                    bad("field $key must be a tuple of child slots with fields (Bool, $t)")
                nullable = slot
                map(slots) do s
                    if haskey(s, "ctor") && s["ctor"] != string(nameof(slot))
                        bad("field $key needs $(nameof(slot)), got $(s["ctor"])")
                    end
                    child = get(s, "child", nothing)
                    ViewSlot(get(s, "flag", nothing),
                             isnothing(child) ? nothing : child == "self" ? 0 : binder(child, t))
                end
            else
                F in SUPPORTED || bad("unsupported field $key of type $F")
                binder(value, F)
            end
        end
        all(used) || bad("argument $(args[findfirst(!, used)]) is missing from the fields")
        push!(cases, TreeCase(ts, fields))
    end
    any(c -> !(t in c.types), cases) || fail("julia_view $name needs a case without children")
    TreeView(name, t, nullable, cases)
end

@generated rawstruct(::Type{T}, xs...) where T = Expr(:new, T, [:(xs[$i]) for i in eachindex(xs)]...)

function construct(view, c, args, variant)
    t = view.type
    # As in Julia's base/deepcopy.jl, allocate before filling the fields. A null
    # slot can point back to the parent even when it has no zero-argument constructor.
    a = ccall(:jl_new_struct_uninit, Any, (Any,), t)
    # A spare reference may point anywhere, including back to this node.
    function spare()
        variant || return a
        leaf = first(c for c in view.cases if !(t in c.types))
        construct(view, leaf, zero.(leaf.types), false)
    end
    function slot(S, s=ViewSlot(nothing, nothing))
        null = something(s.null, !variant)
        x = isnothing(s.child) ? spare() : s.child == 0 ? a : args[s.child]
        rawstruct(S, null, x)
    end
    for (i, f) in enumerate(fieldnames(t))
        v = get(c.fields, f, nothing)
        if isnothing(v)
            F = fieldtype(t, f)
            # A compiled getfield can omit the undef check for fields all Julia
            # constructors initialize. Never leave such a reference unassigned.
            optional = i > Base.datatype_min_ninitialized(t)
            if F in SUPPORTED
                v = variant ? typemax(F) : zero(F)
            elseif optional && !variant
                continue
            elseif isviewslot(F, t)
                v = slot(F)
            elseif F <: Tuple && isconcretetype(F) && all(u -> isviewslot(u, t), fieldtypes(F))
                v = ntuple(i -> slot(fieldtype(F, i)), fieldcount(F))
            elseif String <: F
                v = variant ? "unused" : ""
            elseif t <: F
                v = spare()
            elseif Nothing <: F
                v = nothing
            elseif optional
                continue
            else
                fail("julia_view $(view.name): cannot initialize omitted field `$f` of type $F on $t")
            end
        elseif v isa Vector{ViewSlot}
            v = Tuple(slot(view.nullable, s) for s in v)
        elseif v isa Int
            v = args[v]
        end
        setfield!(a, f, v)
    end
    a
end

# Check the package independently of the functions being imported. Their answers
# alone may not detect, for instance, a view that swaps the left and right child.
function checknode(view)
    t = view.type
    nameof(Base.moduleroot(parentmodule(t))) === :DynamicExpressions || return
    nameof(t) === :GraphNode && fail("julia_view $(view.name): GraphNode is not supported")
    nameof(t) === :Node || return
    fieldcount(fieldtype(t, :children)) == 2 || fail("julia_view $(view.name): expected two children slots on $t")
    for c in view.cases
        bad(field) = fail("julia_view $(view.name): $t constructor disagrees on $field")
        degree = count(==(t), c.types)
        payload = degree > 0 ? :op : haskey(c.fields, :val) ? :val : :feature
        length(c.types) == degree + 1 && get(c.fields, payload, nothing) isa Int || bad(payload)
        scalar = one(fieldtype(t, payload))
        args = [u === t ? t(; val=zero(fieldtype(t, :val))) : scalar for u in c.types]
        children = Tuple(x for x in args if x isa t)
        a = construct(view, c, args, false)
        b = payload === :val ? t(; val=scalar) : payload === :feature ? t(; feature=scalar) : t(; op=scalar, children)
        for f in (:degree, payload, isempty(children) ? :constant : :children)
            haskey(c.fields, f) && isdefined(b, f) || bad(f)
            if f === :children
                for (s, x, y) in zip(c.fields[f], getfield(a, f), getfield(b, f))
                    isnothing(s.null) || x.null === y.null || bad(f)
                    isnothing(s.child) || x.x === (y.x === b ? a : y.x) || bad(f)
                end
            else
                getfield(a, f) === getfield(b, f) || bad(f)
            end
        end
        length(c.fields) == 3 || bad("fields the constructor leaves unset")
    end
end

function loadviews(file)
    path = joinpath(dirname(dirname(file)), "views.toml")
    isfile(path) || return
    for spec in get(TOML.parsefile(path), "views", [])
        view = readview(spec)
        haskey(VIEWS, view.type) && fail("duplicate julia_view for $(view.type)")
        VIEWS[view.type] = view
    end
end

struct TreeSample
    view::TreeView
    tokens::String
    variant::Bool
end

argument(x::TreeSample) = x.tokens
input(x) = x

function input(sample::TreeSample)
    view = sample.view
    tokens = Iterators.Stateful(split(sample.tokens, ','))
    next() = isempty(tokens) ? fail("incomplete $(view.name) tree input") : popfirst!(tokens)
    function node()
        index = parse(Int, next()) + 1
        checkbounds(Bool, view.cases, index) || fail("unknown $(view.name) constructor $(index-1)")
        c = view.cases[index]
        args = map(c.types) do t
            t === view.type && return node()
            t <: AbstractFloat ? reinterpret(t, parse(uinttype(t), next())) : parse(t, next())
        end
        construct(view, c, args, sample.variant)
    end
    root = node()
    isempty(tokens) || fail("extra tokens in $(view.name) tree input")
    root
end

# Only --call uses treeinput. Repeated occurrences of a counterexample variable
# denote one Julia object. Ordinary comparisons construct independent arguments.
const CALL_TREES = Dict{Tuple{String, String}, Any}()
function treeinput(name, tokens)
    get!(CALL_TREES, (name, tokens)) do
        for view in values(VIEWS)
            view.name == name && return input(TreeSample(view, tokens, false))
        end
        fail("unknown julia_view `$name`")
    end
end

function treecodes(view)
    t = view.type
    function pool(u)
        u === t && return String[]
        xs = edges(u)
        if u <: AbstractFloat
            push!(xs, reinterpret(u, reinterpret(uinttype(u), u(Inf)) + one(uinttype(u))))
        end
        [x isa Bool ? string(Int(x)) : argument(x) for x in xs]
    end
    pools = [map(pool, c.types) for c in view.cases]
    function code(i, seed, children...)
        args = String[string(i - 1)]
        j = 0
        for xs in pools[i]
            push!(args, isempty(xs) ? children[j += 1] : xs[mod1(seed, length(xs))])
        end
        join(args, ',')
    end
    degrees = [count(==(t), c.types) for c in view.cases]
    leaves = [code(i, 1) for i in findall(==(0), degrees)]
    corners = String[]
    shapes = String[]
    for (i, degree) in enumerate(degrees)
        for seed in 1:maximum(length, pools[i]; init=1)
            push!(corners, code(i, seed, first(leaves), last(leaves)))
        end
        degree == 0 && continue
        tree = first(leaves)
        for n in 1+degree:degree:12
            if degree == 2
                push!(shapes, code(i, n, last(leaves), tree))
                tree = code(i, n, tree, last(leaves))
            else
                tree = code(i, n, tree)
            end
            push!(shapes, tree)
        end
        for leaf in Iterators.take(corners, 5)
            push!(shapes, code(i, 2, leaf, last(leaves)))
        end
    end
    # The dispatch trace uses just the first sample. Exercise both arities there.
    trace = first(leaves)
    for degree in (1, 2)
        i = findfirst(==(degree), degrees)
        isnothing(i) || (trace = code(i, 2, trace, last(leaves)))
    end
    unique!([trace; corners; shapes])
end

function treesamples(types)
    pools = [haskey(VIEWS, t) ? treecodes(VIEWS[t]) : edges(t) for t in types]
    # Compare identical trees, then adjacent pairs in both orders, including +0 and -0.
    function sample(i, j, offset, variant)
        t, pool = types[j], pools[j]
        x = pool[mod1(i + (j-1)*offset, length(pool))]
        haskey(VIEWS, t) ? TreeSample(VIEWS[t], x, variant) : x
    end
    [[ntuple(j -> sample(i, j, offset, variant), length(types))
      for i in 1:maximum(length, pools) for variant in (false, true)]
     for offset in (length(types) == 1 ? (0,) : (0, 1, -1))]
end
