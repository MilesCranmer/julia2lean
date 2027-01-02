using TOML

# The right-hand side of a view's line, checked against Julia's types.
abstract type Pattern end
"""`_` or an omitted field: any value of the declared type."""
struct Free <: Pattern
    type::Type
end
"""A number, a Boolean or `nothing`."""
struct Literal <: Pattern
    value::Any
end
"""The argument of the Lean constructor with this index."""
struct Binder <: Pattern
    index::Int
    type::Type
end
"""The object that the line describes."""
struct Self <: Pattern end
"""A field of an object that is not set."""
struct Unset <: Pattern end
"""A value of the primitive type `type`, whose bits are the argument with this index."""
struct Raw <: Pattern
    index::Int
    type::Type
end
"""A struct or a tuple with all its fields in order."""
struct Composite <: Pattern
    type::DataType
    fields::Vector{Pattern}
end

struct ViewCase
    name::String
    """The Lean constructor."""
    constructor::String
    args::Vector{String}
    types::Vector{Type}
    pattern::Pattern
end

struct View
    name::String
    type::Type
    cases::Vector{ViewCase}
    """Made from the Julia type, and not by the user."""
    automatic::Bool
    """The Lean module with the user's view, or with the type if an earlier import defined it."""
    origin::String
end

const VIEWS = Dict{Type, View}()

"""The Lean type of a view. The generated files open namespaces that can have the name of a user's type too."""
leanname(view) = view.automatic ? view.name : "_root_." * view.name
"""What Lean calls the view when it asks for a value (`treeinput`)."""
viewkey(view) = view.automatic ? typetext(view.type) : view.name
leanarg(t) = haskey(VIEWS, t) ? leanname(VIEWS[t]) : leantype(t)

"""Can a `julia_view` describe values of type `t`?"""
function canview(t)
    t isa Union && return all(u -> u === Nothing || canview(u), Base.uniontypes(t))
    t isa DataType && t !== Any && parentmodule(t) !== Core &&
        (isabstracttype(t) ? parentmodule(t) !== Base : isconcretetype(t) && isstructtype(t))
end

valuetype(p::Literal) = typeof(p.value)
valuetype(p::Union{Binder, Composite, Raw}) = p.type

"""The types of the values that the views describe for a parameter of type `t`, if any do. `nothing`
has many other uses."""
function viewedtypes(t)
    t <: Nothing && return nothing
    types = Type[valuetype(c.pattern) for v in values(VIEWS) if t <: v.type for c in v.cases]
    isempty(types) ? nothing : unique!(filter!(u -> u <: t, types))
end

listed(names) = join(("`$n`" for n in names), ", ")
plural(n, word) = "$n $word" * (n == 1 ? "" : "s")
openparameters(t) = t isa UnionAll ? [t.var.name; openparameters(t.body)] : Symbol[]

"""The type that `text` names in one of `modules`. Resolves only names and type parameters, never
calls or other Julia expressions."""
function namedtype(text, modules, bad)
    unknown() = bad("cannot find the Julia type `$text` in the imported file")
    function lookup(x)
        x isa Int && return x
        if Meta.isexpr(x, :curly)
            f, params... = map(lookup, x.args)
            f === Union || f isa UnionAll || unknown()
            return try Core.apply_type(f, params...) catch; bad("`$text` is not a Julia type") end
        end
        path = Symbol[]
        while Meta.isexpr(x, :., 2) && x.args[2] isa QuoteNode
            pushfirst!(path, x.args[2].value)
            x = x.args[1]
        end
        x isa Symbol && all(Base.isidentifier, path) || unknown()
        i = findfirst(m -> isdefined(m, x), modules)
        i === nothing && unknown()
        foldl(path; init=getglobal(modules[i], x)) do m, name
            m isa Module && isdefined(m, name) || unknown()
            getglobal(m, name)
        end
    end
    t = lookup(Meta.parse(text; raise=false))
    t isa Type ? t : unknown()
end

closetype(t, text, bad) = t isa UnionAll ?
    bad("the type parameter $(listed(openparameters(t))) of $(nameof(t)) is left open in `$text`. " *
        "Write every parameter, as in `$(nameof(t)){$(join(Base.unwrap_unionall(t).parameters, ", "))}`") : t

function viewtype(text)
    bad(message) = fail("julia_view for \"$text\": $message")
    t = closetype(namedtype(text, [Main], bad), text, bad)
    canview(t) || bad("expected a struct type, a union of struct types and Nothing, or an abstract type of your own")
    t
end

"""The struct type that `text(...)` stands for as a value of type `F`. The result is not a subtype of `F` if
it does not fit."""
function structtype(text, F, modules, bad)
    named = [t for t in Base.uniontypes(F) if t isa DataType && string(nameof(t)) == text]
    t = length(named) == 1 ? only(named) : namedtype(text, modules, bad)
    if t isa UnionAll
        # The declared type can determine the parameters.
        s = typeintersect(t, F)
        s === Union{} && return t
        t = closetype(s, text, bad)
    end
    isabstracttype(t) && bad("`$text` is an abstract type. Name one of its subtypes")
    isconcretetype(t) && isstructtype(t) || bad("`$text` is not a struct type")
    t
end

"""The number that a literal stands for as a value of type `F`, if there is one."""
function literal(text, F)
    isint = !occursin(r"[.eE]", text)
    default = isint ? Int64 : Float64
    fits = [t for t in SUPPORTED if t <: F && t !== Bool && (isint || t <: AbstractFloat)]
    t = default in fits ? default : length(fits) == 1 ? only(fits) : return nothing
    t <: AbstractFloat && return parse(t, text)
    n = parse(BigInt, text)
    typemin(t) <= n <= typemax(t) ? t(n) : nothing
end

"""Is a field of type `F` always set? Julia stores such data in place, and an unset field is a reference."""
alwaysset(F) = isbitstype(F) || Base.isbitsunion(F)

"""The first field that can be unset in a value of the immutable type `t`, if the view leaves the fields
`open`, and `nothing` if there is none. `new` sets the first fields, as many as it gets."""
function firstunset(t, open)
    set = max(Base.datatype_min_ninitialized(t), something(findlast(i -> !open[i] && !alwaysset(fieldtype(t, i)), eachindex(open)), 0))
    findfirst(i -> i > set && !alwaysset(fieldtype(t, i)), eachindex(open))
end
firstunset(p::Composite) = ismutabletype(p.type) || p.type <: Tuple ? nothing : firstunset(p.type, [q isa Free for q in p.fields])

function readcase(c, view, V, types)
    name = c["name"]
    bad(message) = fail("julia_view $view.$name: $message")
    args = c["args"]
    length(args) == length(c["types"]) && allunique(args) && all(Base.isidentifier, args) ||
        bad("expected a distinct, typed name for each argument")
    ts = Type[get(() -> bad("unsupported argument type `$u`"), types, u) for u in c["types"]]
    used = falses(length(args))
    function read(x, F, place, modules, outer)
        inside(t, what) = t <: F || bad("$what is a value of type $t, but $place has type $F")
        composite(t, values) = begin
            n = fieldcount(t)
            names = t <: Tuple ? "" : " ($(join(fieldnames(t), ", ")))"
            length(values) == n || bad("$t has $(plural(n, "field"))$names, but this line gives $(plural(length(values), "value"))")
            where = unique([modules; parentmodule(t)])
            self = outer === nothing ? t : outer
            p = Composite(t, [read(v, fieldtype(t, i), t <: Tuple ? "part $i of $place" : "field `$(fieldname(t, i))` of $t", where, self)
                              for (i, v) in enumerate(values)])
            unset = firstunset(p)
            named = unset === nothing ? nothing : findnext(q -> !(q isa Free), p.fields, unset)
            named === nothing || bad("field `$(fieldname(t, unset))` of $t can be unset, and the field `$(fieldname(t, named))` after it " *
                                     "always has a value. Such an object is not modelled. Give `$(fieldname(t, unset))` a value too")
            p
        end
        if x isa Bool
            inside(Bool, "`$x`")
            Literal(x)
        elseif x == "_"
            Free(F)
        elseif x == "nothing"
            inside(Nothing, "`nothing`")
            Literal(nothing)
        elseif x == "self"
            outer === nothing && bad("`self` cannot be a whole line")
            ismutabletype(outer) || bad("`self` has no meaning here: $outer is immutable, so there is no object to refer to")
            inside(outer, "`self`")
            Self()
        elseif x isa String
            i = findfirst(==(x), args)
            i === nothing && bad("no argument is called `$x`")
            used[i] && bad("the argument `$x` occurs twice")
            used[i] = true
            inside(ts[i], "the argument `$x`")
            outer === nothing && ts[i] === V && bad("a line cannot be just `$x`, a value of the same view")
            Binder(i, ts[i])
        elseif haskey(x, "number")
            v = literal(x["number"], F)
            v === nothing && bad("`$(x["number"])` does not fit $place, which has type $F")
            Literal(v)
        elseif haskey(x, "type")
            t = structtype(x["type"], F, modules, bad)
            t <: F || bad(outer === nothing ? "$t is not one of the types in $F" : "$t does not fit $place, which has type $F")
            outer !== nothing && ismutabletype(t) &&
                bad("$t is mutable, and only immutable structs can stand inside a line. Write `_` for any value")
            any(i -> Base.isfieldatomic(t, i), 1:fieldcount(t)) && bad("$t has an atomic field, which is not supported")
            composite(t, x["values"])
        else
            n = length(x["values"])
            t = typeintersect(NTuple{n, Any}, F)
            t === Union{} && bad("a tuple of $(plural(n, "value")) does not fit $place, which has type $F")
            parts = composite(t, x["values"]).fields
            # A tuple's type has the types of its values, not the declared ones.
            stored = [q isa Self ? outer : q isa Free ? q.type : valuetype(q) for q in parts]
            i = findfirst(!isconcretetype, stored)
            i === nothing || bad("part $i of $place can have several types, and so can the tuple. That is not supported")
            Composite(Tuple{stored...}, parts)
        end
    end
    pattern = if haskey(c, "value")
        read(c["value"], V, "a value of the view $view", [Main], nothing)
    else
        if !isconcretetype(V)
            t = first([[t for t in Base.uniontypes(V) if t !== Nothing && isconcretetype(t)]; V])
            bad("`field = value` needs a view of one struct type. For $V, write all fields in order, as in `$t(...)`")
        end
        fields = c["fields"]
        for f in keys(fields)
            hasfield(V, Symbol(f)) || bad("no field `$f` in $V, which has the fields $(join(fieldnames(V), ", "))")
        end
        value = Dict("type" => string(nameof(V)), "values" => [get(fields, string(f), "_") for f in fieldnames(V)])
        read(value, V, "a value of the view $view", [Main], nothing)
    end
    all(used) || bad("the argument `$(args[findfirst(!, used)])` does not occur in its value")
    ViewCase(name, "_root_.$view.$name", args, ts, pattern)
end

"""Can one Julia value match both patterns? They stand at the same place in two lines of `cases`,
whose view has the type `V`. A value that refers to itself can match many lines, so a child
overlaps with `self`. `asked` has the questions that this one is a part of: a value that answers one of them
again would hold a smaller value that does too."""
function overlap(p, q, V, cases, asked=())
    any(((a, b),) -> a === p && b === q, asked) && return false
    both(a, b) = overlap(a, b, V, cases, ((p, q), asked...))
    p isa Free || q isa Free ? true :
    p isa Binder && p.type === V ? (q isa Union{Self, Binder} && valuetypeis(q, V) || any(c -> both(c.pattern, q), cases)) :
    q isa Binder && q.type === V ? both(q, p) :
    p isa Self || q isa Self ? p isa Self && q isa Self :
    p isa Unset || q isa Unset ? p isa Unset && q isa Unset :
    p isa Literal && q isa Literal ? p.value === q.value :
    p isa Composite && q isa Composite ?
        p.type === q.type && all(((a, b),) -> both(a, b), zip(p.fields, q.fields)) :
    valuetype(p) === valuetype(q)
end
valuetypeis(q, V) = q isa Self || q.type === V

function readview(spec)
    name = spec["name"]
    all(Base.isidentifier, split(name, '.')) || fail("invalid julia_view name `$name`")
    V = viewtype(spec["julia"])
    types = Dict{String, Type}(leanarg(u) => u for u in SUPPORTED)
    types[last(split(name, '.'))] = V
    cases = [readcase(c, name, V, types) for c in spec["cases"]]
    for (i, c) in enumerate(cases), d in cases[1:i-1]
        overlap(d.pattern, c.pattern, V, cases) &&
            fail("julia_view $name: the lines `$(d.name)` and `$(c.name)` overlap: one Julia value can match both. " *
                 "Check the field names and values, or merge the lines")
    end
    any(c -> !(V in c.types), cases) || fail("julia_view $name needs a line without an argument of type `$name`")
    View(name, V, cases, false, get(spec, "module", ""))
end

# What Lean needs to state the predicate: `julia_layout` in ViewSyntax.lean reads it.

"""Any value of type `t`, as far as its type determines how it is stored."""
function describefree(e, t)
    t in SUPPORTED && return (; kind="any", type=leanarg(t))
    t === Nothing && return (; kind="nothing")
    isconcretetype(t) && isstructtype(t) && (t <: Tuple || parentmodule(t) !== Core) || return (; kind="any", type="")
    ismutabletype(t) && return (; kind="reference")
    n = something(firstunset(t, trues(fieldcount(t))), fieldcount(t) + 1)
    (; kind="struct", type=J2LTranslator.jtype(e, t), fields=[describefree(e, u) for u in fieldtypes(t)[1:n-1]], unset=n <= fieldcount(t))
end

describe(e, c, p::Free) = describefree(e, p.type)
describe(e, c, ::Self) = (; kind="self")
describe(e, c, ::Unset) = (; kind="unset")
describe(e, c, p::Binder) = (; kind="argument", name=c.args[p.index])
describe(e, c, p::Raw) = (; kind="bits", type=J2LTranslator.jtype(e, p.type), width=8sizeof(p.type), name=c.args[p.index])
function describe(e, c, p::Literal)
    x = p.value
    x isa Enum && return (; kind="constant", type=J2LTranslator.jtype(e, typeof(x)), width=8sizeof(x), value=string(BigInt(Integer(x))))
    x === nothing ? (; kind="nothing") : (; kind="number", type=leanarg(typeof(x)), value=argument(x))
end
function describe(e, c, p::Composite)
    if isopentuple(p.type)
        types = [isconcretetype(t) ? J2LTranslator.jtype(e, t) : "" for t in fieldtypes(p.type)]
        return (; kind="tuple", types, fields=[describe(e, c, q) for q in p.fields])
    end
    if !ismutabletype(p.type)
        n = something(firstunset(p), length(p.fields) + 1)
        return (; kind="struct", type=J2LTranslator.jtype(e, p.type), fields=[describe(e, c, q) for q in p.fields[1:n-1]], unset=n <= length(p.fields))
    end
    # A field of an object can also be uninitialized.
    (; kind="object", type=J2LTranslator.jtype(e, p.type),
       fields=[q isa Free ? (; kind="field") : describe(e, c, q) for q in p.fields])
end
"""What `julia_layout` reads about `v`. `used` has the other views of the import. `root` is where the predicate is
defined in the module of the import, or empty for a type that has the predicate next to it."""
describe(e, v::View, used, owns) = (; name=leanname(v), key=viewkey(v), objects=hasobjects(v), owns,
    root=!v.automatic ? split(v.name, '.') : isdefinedhere(v) ? String[] : [typetext(v.type)],
    into=[(; name=leanname(u), map=embedding(v, u)) for u in used if embeds(v, u)],
    cases=[(; constructor=c.constructor, args=[[n, leanarg(t)] for (n, t) in zip(c.args, c.types)], value=describe(e, c, c.pattern)) for c in v.cases])

# Sample values

"""An object with the first fields `xs`, made without a constructor. The other fields are unset."""
@generated rawstruct(::Type{T}, xs...) where T = Expr(:new, T, [:(xs[$i]) for i in eachindex(xs)]...)

"""A value of type `F` for a place that the view leaves open, or `missing`. Nothing may depend on it, so
there are two: `variant` chooses. `object` is the object that the place belongs to, and `depth` counts the
objects made for this place, one inside the other."""
function spare(view, F, object, variant, depth=0)
    F in SUPPORTED && return variant ? typemax(F) : zero(F)
    F === Nothing && return nothing
    F === String && return variant ? "unused" : ""
    F === Symbol && return variant ? :unused : :_
    F isa DataType && F <: Tuple && !Base.isvatuple(F) && return Tuple(known(view, spare(view, u, object, variant, depth), u) for u in fieldtypes(F))
    isconcretetype(F) && isstructtype(F) && !ismutabletype(F) && return spareobject(view, F, object, variant, depth)
    leaves = variant ? [construct(view, c, zero.(c.types), false) for c in view.cases if all(in(SUPPORTED), c.types)] : []
    for x in (leaves..., object)
        x !== nothing && x isa F && return x
    end
    (!variant || depth > 2) && Nothing <: F && return nothing
    for u in (F isa Union ? Base.uniontypes(F) : [t for t in SUPPORTED if t <: F])
        u === Nothing && continue
        x = spare(view, u, object, variant, depth)
        x === missing || return x
    end
    Nothing <: F && return nothing
    if isconcretetype(F)
        ours(parentmodule(F)) && isstructtype(F) && return spareobject(view, F, object, variant, depth)
        return applicable(F) ? F() : missing
    end
    F === Function && return variant ? abs : identity
    subtypes = isabstracttype(F) && ours(parentmodule(F)) ? leaftypes(F) : [typeintersect(S, F) for S in (String, Vector, Dict)]
    for u in filter(isconcretetype, subtypes)
        x = spare(view, u, object, variant, depth)
        x === missing || return x
    end
    missing
end

"""An object of the user's type `F`, made without its constructors. Only a type that holds itself without end
has none."""
function spareobject(view, F, object, variant, depth)
    depth > 8 && return missing
    build(Composite(F, [Free(u) for u in fieldtypes(F)]), view, (), object, variant, depth + 1)
end

known(view, x, F) = x === missing ? fail("julia_view $(view.name): cannot make a value of type $F for an open place") : x

build(p::Literal, view, args, object, variant, depth) = p.value
build(p::Binder, view, args, object, variant, depth) = args[p.index]
build(::Self, view, args, object, variant, depth) = object
build(p::Raw, view, args, object, variant, depth) = reinterpret(p.type, args[p.index])
build(p::Free, view, args, object, variant, depth) = spare(view, p.type, object, variant, depth)
function build(p::Composite, view, args, object, variant, depth)
    t = p.type
    if !ismutabletype(t)
        n = something(variant ? nothing : firstunset(p), length(p.fields) + 1)
        make = isopentuple(t) ? tuple : (xs...) -> rawstruct(t, xs...)
        return make((known(view, build(q, view, args, object, variant, depth), fieldtype(t, i)) for (i, q) in enumerate(p.fields[1:n-1]))...)
    end
    # As in Julia's base/deepcopy.jl, allocate before filling the fields: they can refer to the object.
    a = ccall(:jl_new_struct_uninit, Any, (Any,), t)
    for (i, q) in enumerate(p.fields)
        # A compiled getfield can omit the undef check for fields all Julia constructors
        # initialize. Never leave such a reference unassigned.
        optional = q isa Free && i > Base.datatype_min_ninitialized(t) && !(q.type in SUPPORTED)
        optional && !variant && continue
        q isa Unset && continue
        x = build(q, view, args, a, variant, depth)
        x === missing && optional && continue
        # Unlike setfield!, this also sets `const` fields.
        ccall(:jl_set_nth_field, Cvoid, (Any, Csize_t, Any), a, i - 1, known(view, x, fieldtype(t, i)))
    end
    a
end
construct(view, c, args, variant) = build(c.pattern, view, args, nothing, variant, 0)

function loadviews(file)
    path = joinpath(dirname(dirname(file)), "views.toml")
    isfile(path) || return
    for spec in get(TOML.parsefile(path), "views", [])
        view = readview(spec)
        haskey(VIEWS, view.type) && fail("duplicate julia_view for $(view.type)")
        VIEWS[view.type] = view
    end
end

"""A value of a view, as the Lean constructors in preorder: `tokens` has the index of each,
followed by its arguments. With `variant`, equal nodes are one object, and what the view leaves
open holds other values."""
struct ViewSample
    view::View
    tokens::String
    variant::Bool
end

argument(x::ViewSample) = x.tokens

"""Do the parts of a sample share no object? A theorem about a method that changes its argument speaks only of such objects."""
const SEPARATE = Ref(false)

"""The Julia arguments for a sample, new for each call. The nodes that they share are in one table."""
function materialize(sample)
    nodes = IdDict{Any, Any}()
    map(x -> x isa ViewSample ? input(x, nodes) : copysample(x), sample)
end

function input(sample::ViewSample, nodes=IdDict{Any, Any}())
    tokens = Iterators.Stateful(split(sample.tokens, ','))
    next() = isempty(tokens) ? fail("incomplete $(sample.view.name) input") : popfirst!(tokens)
    function node(view)
        index = parse(Int, next()) + 1
        checkbounds(Bool, view.cases, index) || fail("unknown $(view.name) constructor $(index-1)")
        c = view.cases[index]
        args = map(c.types) do t
            t in SUPPORTED || return node(t === view.type ? view : valueview(t))
            t <: AbstractFloat ? reinterpret(t, parse(uinttype(t), next())) : parse(t, next())
        end
        sample.variant && !SEPARATE[] || return construct(view, c, args, sample.variant)
        # Two tuples are the same key when their parts are `===`.
        get!(() -> construct(view, c, args, true), nodes, (view, index, args...))
    end
    root = node(sample.view)
    isempty(tokens) || fail("extra tokens in $(sample.view.name) input")
    root
end

# Only --call uses treeinput. Repeated occurrences of a counterexample variable
# denote one Julia object. Ordinary comparisons construct independent arguments.
const CALL_TREES = Dict{Tuple{String, String}, Any}()
function treeinput(name, tokens)
    get!(CALL_TREES, (name, tokens)) do
        view = findview(name)
        view === nothing ? fail("unknown julia_view `$name`") : input(ViewSample(view, tokens, false))
    end
end

"""Values of a view as `tokens`: every constructor with every edge case of its numbers, then larger
ones that nest each constructor at each of its places."""
function viewcodes(view)
    t = view.type
    function pool(u)
        u === t && return String[]
        # A few values of another view, small and large.
        u in SUPPORTED || (codes = viewcodes(valueview(u)); return unique!([first(codes, 6); last(codes, 2)]))
        xs = edges(u)
        if u <: AbstractFloat
            push!(xs, reinterpret(u, reinterpret(uinttype(u), u(Inf)) + one(uinttype(u))))
        end
        [x isa Bool ? string(Int(x)) : argument(x) for x in xs]
    end
    pools = [map(pool, c.types) for c in view.cases]
    # Constructor `i` with numbers from place `seed` of their pools, and these children in turn.
    function code(i, seed, children)
        args = String[string(i - 1)]
        j = 0
        for xs in pools[i]
            push!(args, isempty(xs) ? children[mod1(j += 1, length(children))] : xs[mod1(seed, length(xs))])
        end
        join(args, ',')
    end
    degrees = [count(==(t), c.types) for c in view.cases]
    leaves = [code(i, 1, String[]) for i in findall(==(0), degrees)]
    corners = String[]
    shapes = String[]
    for (i, degree) in enumerate(degrees)
        for seed in 1:maximum(length, pools[i]; init=1)
            push!(corners, code(i, seed, [first(leaves), last(leaves)]))
        end
        degree == 0 && continue
        tree = first(leaves)
        for n in 1+degree:degree:12
            nested = [code(i, n, [j == k ? tree : last(leaves) for j in 1:degree]) for k in degree:-1:1]
            append!(shapes, nested)
            tree = last(nested)
            # Equal subtrees, which a variant sample shares.
            degree > 1 && n <= 6 && push!(shapes, code(i, n + 1, [tree]))
        end
        for leaf in Iterators.take(corners, 5)
            push!(shapes, code(i, 2, [leaf, last(leaves)]))
        end
    end
    # The dispatch trace uses just the first sample. It has every constructor with children.
    trace = first(leaves)
    for i in sort(findall(>(0), degrees); by=i -> degrees[i])
        trace = code(i, 2, [trace; reverse(leaves)])
    end
    unique!([trace; corners; shapes])
end

function viewsamples(types)
    views = map(valueview, types)
    pools = [view === nothing ? edges(t) : viewcodes(view) for (t, view) in zip(types, views)]
    # Compare identical trees, then adjacent pairs in both orders, including +0 and -0.
    function sample(i, j, offset, variant)
        x = pools[j][mod1(i + (j-1)*offset, length(pools[j]))]
        views[j] === nothing ? x : ViewSample(views[j], x, variant)
    end
    [[ntuple(j -> sample(i, j, offset, variant), length(types))
      for i in 1:maximum(length, pools) for variant in (false, true)]
     for offset in (length(types) == 1 ? (0,) : (0, 1, -1))]
end
