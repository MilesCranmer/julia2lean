# Views of the types that contain themselves, made from the Julia types.
#
# A union or an abstract type that contains itself becomes a Lean inductive type with a constructor for each struct
# in it, whose arguments are the fields of the struct. A struct on the way becomes a Lean structure:
#
#   mutable struct ListNode; value::Int; next::Union{Nothing,ListNode}; end
#
#   inductive «Union{Nothing, ListNode}» where
#     | nothing
#     | ListNode (value : Int64) (next : «Union{Nothing, ListNode}»)
#   structure ListNode where
#     value : Int64
#     next : «Union{Nothing, ListNode}»
#
# A field whose type has no Lean type is left open, as with `_` in a `julia_view`.

"""Is `t` a tuple type whose values can have several types, such as `Tuple{Int,Union{Nothing,T}}`?"""
isopentuple(t) = t isa DataType && t <: Tuple && !isconcretetype(t) && !Base.isvatuple(t)

"""The types of what a value of type `t` holds directly, as far as Lean types describe it."""
function held(t)
    ts = alternatives(t)
    ts === nothing || return ts
    isopentuple(t) && return collect(Type, fieldtypes(t))
    t isa DataType && isconcretetype(t) && isstructtype(t) && (t <: Tuple || isplainstruct(t)) ? collect(Type, fieldtypes(t)) : Type[]
end

const REACHED = Dict{Type, Set{Type}}()
"""The types of everything inside a value of type `t`."""
function reach(t)
    get!(REACHED, t) do
        found = Set{Type}()
        todo = copy(held(t))
        while !isempty(todo)
            u = pop!(todo)
            u in found && continue
            push!(found, u)
            append!(todo, held(u))
        end
        found
    end
end
containsitself(t) = t in reach(t)
"""Does `t` contain itself, or a type that does or that the user described?"""
islinked(t) = t isa Type && !(t in SUPPORTED) && (containsitself(t) || any(u -> containsitself(u) || haskey(VIEWS, u), reach(t)))

"""The vector, dictionary or other collection type in which a value of type `t` holds values that contain `t`, or `nothing`."""
function owncollection(t)
    for u in [t; collect(Type, reach(t))], F in (isconcretetype(u) && isstructtype(u) ? fieldtypes(u) : ())
        F isa DataType && F <: Union{AbstractArray, AbstractDict, AbstractSet, Ref} || continue
        any(P -> P isa Type && (P === u || u in reach(P)), F.parameters) && return u => F
    end
end

"""Of the types that contain each other and `t`, the one that gets the recursive Lean type, or `nothing` if there
are several candidates: a union or an abstract type, or else a mutable struct."""
function anchor(t)
    circle = [u for u in reach(t) if t in reach(u)]
    for choice in (u -> alternatives(u) !== nothing, u -> isconcretetype(u) && ismutabletype(u), u -> true)
        found = filter(choice, circle)
        isempty(found) || return length(found) == 1 ? only(found) : nothing
    end
end

"""The structs in `t` that contain each other, if that keeps a type in `t` from having a view, or `nothing`."""
function containeachother(t)
    parts = [t; collect(Type, reach(t))]
    i = findfirst(u -> containsitself(u) && anchor(u) === nothing, parts)
    i === nothing && return nothing
    circle = filter(v -> parts[i] in reach(v) && isconcretetype(v) && !(v <: Tuple), reach(parts[i]))
    sort!(collect(Type, circle); by=typetext)
end

"""Thrown for a type that has no automatic view."""
struct NoView <: Exception end

"""The places in the struct type `t` that hold a value of the recursive type of its cycle: the fields that lead to each."""
function slots(t)
    a = anchor(t)
    below(F, path) = F === a ? [path] : !containsitself(F) ? Vector{Int}[] :
        reduce(vcat, (below(G, [path; i]) for (i, G) in enumerate(fieldtypes(F))); init=Vector{Int}[])
    reduce(vcat, (below(F, [i]) for (i, F) in enumerate(fieldtypes(t))); init=Vector{Int}[])
end

"""How the objects of a struct use their slots, one variant for each way that was seen (`observed.jl`)."""
struct Variant
    """For each slot: `:used`, `:unset` or `:self`, if it holds the object itself. With a tag, only whether it is `:used`."""
    status::Vector{Symbol}
    """The number of the field whose value says which slots are used, and its value here."""
    tag::Union{Nothing, Pair{Int, Any}}
    """For each slot, the number of the `Bool` next to it and its value here."""
    flags::Vector{Union{Nothing, Pair{Int, Bool}}}
end

"""The pattern for a place of type `F`, which is called `name` and is at `path` in the struct type `t`. Adds the
arguments that it needs to `args`."""
function place!(args, F, name, path, t, variant)
    # A struct with only a flag and one more field adds nothing to the name.
    flags = variant === nothing ? 0 : any(((p, flag),) -> flag !== nothing && p[1:end-1] == path, zip(slots(t), variant.flags))
    inside(i) = F <: Tuple ? "$name$i" : fieldcount(F) - flags == 1 ? name : "$(name)_$(nameable(fieldname(F, i)))"
    below = variant === nothing ? Int[] : [i for (i, p) in enumerate(slots(t)) if first(p, length(path)) == path]
    if variant !== nothing
        variant.tag !== nothing && path == [first(variant.tag)] && return Literal(last(variant.tag))
        i = findfirst(((p, flag),) -> flag !== nothing && path == [p[1:end-1]; first(flag)], collect(zip(slots(t), variant.flags)))
        i === nothing || return variant.tag !== nothing && variant.status[i] !== :used ? Free(F) : Literal(last(variant.flags[i]))
        # The tag says that nothing is here.
        variant.tag !== nothing && !isempty(below) && all(i -> variant.status[i] !== :used, below) && return Free(F)
        if length(below) == 1 && slots(t)[only(below)] == path && variant.status[only(below)] !== :used
            variant.flags[only(below)] === nothing || return Free(F)
            return variant.status[only(below)] === :self ? Self() : Unset()
        end
    end
    if containsitself(F) && F !== anchor(F)
        anchor(F) === nothing && throw(NoView())
        isopentuple(F) || isconcretetype(F) && !ismutabletype(F) || throw(NoView())
        fields = [place!(args, G, inside(i), [path; i], t, variant) for (i, G) in enumerate(fieldtypes(F))]
        # The type of the tuple is made from the types of its values.
        isopentuple(F) && any(((G, p),) -> !isconcretetype(G) && !(p isa Union{Binder, Composite}), zip(fieldtypes(F), fields)) && throw(NoView())
        return Composite(F, fields)
    end
    F === Nothing && return Literal(nothing)
    F in SUPPORTED || containsitself(F) || valueview(F) !== nothing || return Free(F)
    push!(args, name => F)
    Binder(length(args), F)
end
place!(args, F, name) = place!(args, F, name, Int[], F, nothing)

"""What the argument for slot `k` of the struct type `s` is called, as in `place!`."""
function slotname(s, k, variant)
    path = slots(s)[k]
    name, F = fieldnames_(fieldnames(s))[first(path)], fieldtype(s, first(path))
    for (depth, i) in enumerate(path[2:end])
        flagged = depth == length(path) - 1 && variant.flags[k] !== nothing
        name *= F <: Tuple ? string(i) : fieldcount(F) - flagged == 1 ? "" : "_$(nameable(fieldname(F, i)))"
        F = fieldtype(F, i)
    end
    name
end

"""What the constructor for a variant of a struct is called, after `short`, the name of the struct, if that is not empty."""
function variantname(s, short, variant)
    word(x) = x isa Enum ? "_$(nameable(Symbol(x)))" : x isa Bool ? "_$x" : string(x)
    join_(a, b) = isempty(a) ? b : "$(a)_$b"
    variant.tag === nothing || return join_(short, "$(nameable(fieldname(s, first(variant.tag))))$(word(last(variant.tag)))")
    unused = [slotname(s, k, variant) for k in eachindex(slots(s)) if !(variant.status[k] in (:used, :self))]
    own = [slotname(s, k, variant) * "_is_itself" for k in eachindex(slots(s)) if variant.status[k] === :self]
    isempty(short) && (short = fieldname_(nameof(s)))
    isempty(unused) && isempty(own) && return short
    join([short; isempty(unused) ? [] : ["without"; unused]; own], "_")
end

"""The names of the Lean types for linked types."""
const LINKED_NAMES = Dict{Type, String}()
"""Does the import define the Lean type of `view` in `Views.lean`?"""
isdefinedhere(view) = view.automatic && haskey(LINKED_NAMES, view.type) && isempty(view.origin)

"""The Lean type for a linked type or one with a view by the user, or `nothing`."""
function linkedtype(t)
    view = valueview(t)
    view === nothing ? nothing : view.name
end

"""The view of the linked type `t`: a union or an abstract type that contains itself, or a struct. Lean may have another
meaning for its name. An earlier import can have defined the same type."""
function linkedview(t)
    for name in possiblenames(nameable(typetext(t)))
        (name in values(LINKED_NAMES) || any(d -> last(d).name == name, DEFINITIONS)) && continue
        view = linkedview(t, "_root_." * quoted(name))
        if name in TAKEN
            origin = earlier(typelines(view))
            origin === nothing && continue
            view = View(view.name, t, view.cases, true, origin)
        end
        LINKED_NAMES[t] = name
        return view
    end
    throw(NoView())
end

"""The same, with the Lean name `T`."""
function linkedview(t, T)
    structs = concretetypes(t)
    names = [string(nameof(s)) for s in structs]
    cases = ViewCase[]
    for (s, short) in zip(structs, names)
        short = fieldname_(count(==(short), names) == 1 ? short : replace(typetext(s), "." => "_"))
        for variant in variants(s)
            args = Pair{String, Type}[]
            name = s === Nothing ? "nothing" : variant !== nothing ? variantname(s, s === t ? "" : short, variant) : s === t ? "mk" : short
            pattern = if isconcretetype(s) && isstructtype(s) && isplainstruct(s) && s !== Nothing
                Composite(s, [place!(args, F, n, [i], s, variant) for (i, (n, F)) in enumerate(zip(fieldnames_(fieldnames(s)), fieldtypes(s)))])
            else
                place!(args, s, "value")
            end
            # Nothing would say which value a constructor for an open place stands for.
            pattern isa Free && throw(NoView())
            allunique(first.(args)) || throw(NoView())
            push!(cases, ViewCase(name, "$T.$(quoted(name))", first.(args), last.(args), pattern))
        end
    end
    any(c -> !(t in c.types), cases) || throw(NoView())
    View(T, t, cases, true, "")
end

"""The view of a type that is not linked, for a field of a linked value or an argument next to one. Its Lean type is
defined in `types.jl` or in Lean."""
function contentview(t)
    # Lean's `α × β × γ` is a pair in a pair, which is no value of Julia.
    t <: Tuple && !(t isa DataType && !Base.isvatuple(t) && fieldcount(t) == 2 && !(fieldtype(t, 2) <: Tuple)) && throw(NoView())
    # A union with linked members, such as `Maybe` of a list, has no definition of its own either.
    T = t isa Union ? uniontype(members(t)) : t <: Tuple ? tupletype(t) : leantype(t)
    T === nothing && throw(NoView())
    case(constructor, parts, pattern) = ViewCase(constructor, constructor, first.(parts), last.(parts), pattern)
    value(F) = (args = Pair{String, Type}[]; p = place!(args, F, "value"); isempty(args) ? throw(NoView()) : (args, p))
    none = Pair{String, Type}[]
    if t isa Union
        ts = members(t)
        rest = value(Union{ts[2:end]...})
        cases = first(ts) === Nothing ? [case("Maybe.nothing", none, Literal(nothing)), case("Maybe.some", rest...)] :
            [case("Sum.inl", value(first(ts))...), case("Sum.inr", rest...)]
    elseif t <: Tuple
        parts = [n => F for (n, F) in zip(("first", "second"), fieldtypes(t))]
        all(((_, F),) -> F in SUPPORTED || valueview(F) !== nothing, parts) || throw(NoView())
        cases = [case("Prod.mk", parts, Composite(t, [Binder(i, F) for (i, F) in enumerate(fieldtypes(t))]))]
    elseif t <: Union{Nothing, AbstractString, Symbol}
        throw(NoView())
    else
        i = findfirst(p -> first(p) === t, DEFINITIONS)
        # The Lean type of a vector is Lean's own.
        i === nothing && throw(NoView())
        d = last(DEFINITIONS[i])
        ctor(n) = "$T.$(quoted(n))"
        cases = if d.kind === :union
            [case(ctor(n), value(F)...) for (n, F) in d.parts]
        elseif d.kind === :enum
            [case(ctor(n), none, Literal(x)) for ((n, _), x) in zip(d.parts, instances(t))]
        elseif d.kind === :bits
            [case("$T.mk", [n => F for (n, F) in d.parts], Raw(1, t))]
        else
            all(((_, F),) -> F in SUPPORTED || valueview(F) !== nothing, d.parts) || throw(NoView())
            [case("$T.mk", [n => F for (n, F) in d.parts], Composite(t, [Binder(i, F) for (i, (_, F)) in enumerate(d.parts)]))]
        end
    end
    View(T, t, cases, true, "")
end

"""The views of types that are not linked."""
const CONTENTS = Dict{Type, Union{Nothing, View}}()
"""Linked types without an automatic view."""
const UNVIEWED = Set{Type}()

"""The view that describes a value of type `t`, or `nothing` for a number and for a type that has none. One that
the user wrote comes first."""
function valueview(t)
    haskey(VIEWS, t) && return VIEWS[t]
    (t in SUPPORTED || t in UNVIEWED) && return nothing
    haskey(CONTENTS, t) && return CONTENTS[t]
    linked = islinked(t)
    view = try
        # Most calls end above. This keeps Julia from compiling what makes a view for them.
        Base.invokelatest(linked && !(t <: Tuple) && !(t isa Union && !containsitself(t)) ? linkedview : contentview, t)
    catch e
        e isa NoView || rethrow()
        nothing
    end
    view === nothing && linked && push!(UNVIEWED, t)
    view !== nothing && linked ? (VIEWS[t] = view) : (CONTENTS[t] = view)
end

"""The views that describe values of the types `ts`, each after the ones it uses."""
function viewsfor(ts)
    found = View[]
    function add(t)
        view = valueview(t)
        (view === nothing || any(v -> v.type === t, found)) && return
        foreach(c -> foreach(u -> u === t || add(u), c.types), view.cases)
        push!(found, view)
    end
    foreach(add, ts)
    found
end

"""Does a value of type `t` belong to a linked type, or to one that the user described?"""
isviewed(t) = haskey(VIEWS, t) || islinked(t)

"""The type of what `f` returns for arguments of the types `ts`: a linked type that has all the types that Julia
infers, or else the inferred one. `nothing` if Julia infers too little."""
function resulttype(f, ts)
    R = withonetuple(Base.infer_return_type(f, Tuple{ts...}))
    (R === Union{} || R === Any) && return nothing
    (isconcretetype(R) || isviewed(R) && containsitself(R)) && return R
    known = Type[v.type for v in viewsfor(ts) if isviewed(v.type)]
    # `Union{Add, Mul}` is a part of `Ex`.
    R isa Union && push!(known, typejoin(Base.uniontypes(R)...))
    filter!(t -> R <: t && t !== Any && isviewed(t) && valueview(t) !== nothing, known)
    isempty(known) ? R : first(sort!(known; by=t -> length(concretetypes(t))))
end

"""`Union{Tuple{Int,Nothing},Tuple{Int,T}}` as `Tuple{Int,Union{Nothing,T}}`."""
function withonetuple(R)
    R isa Union || return R
    tuples = filter(t -> t isa DataType && t <: Tuple && !Base.isvatuple(t), Base.uniontypes(R))
    length(tuples) > 1 && allequal(map(fieldcount, tuples)) || return R
    together = Tuple{(Union{(fieldtype(t, i) for t in tuples)...} for i in 1:fieldcount(first(tuples)))...}
    Union{together, setdiff(Base.uniontypes(R), tuples)...}
end

"""The type that contains itself, in values of the linked type `t`, as a message names it."""
function selfcontained(t)
    found = filter(u -> containsitself(u) && !(u isa Union || u <: Tuple), [t; concretetypes(t); collect(Type, reach(t))])
    typetext(isempty(found) ? t : first(found))
end

"""Why a linked method cannot take an argument of the type `t`, if the method also takes or returns a `linked` one."""
argumentproblem(t, linked) = "it works on a `$(typetext(t))` and on a `$(selfcontained(linked))`, which contains itself. " *
    "Together they are not supported. Take what the method needs from the `$(typetext(t))` as numbers instead"

"""Why a method that takes or returns a `linked` type and has the inferred result type `R` cannot be imported, or `nothing`."""
function resultproblem(R, linked)
    R === nothing && return
    types = Base.uniontypes(R)
    all(t -> isconcretetype(t) || isopentuple(t), types) || return
    i = findfirst(t -> t !== Nothing && !(t in SUPPORTED) && valueview(t) === nothing, types)
    i === nothing && return
    "it works on a `$(selfcontained(linked))`, which contains itself, and returns a `$(typetext(types[i]))`. Together they are not supported. " *
        (types[i] <: Tuple ? "Return a pair or a struct" : "Return numbers, `nothing`, structs, pairs or values of a type that contains itself")
end

"""The types of what the program's own methods in `work` return for linked values, if they can have several."""
function helperresults(work)
    found = Set{Type}()
    for mi in work
        mi.def isa Method && ours(mi.def.module) || continue
        F, ts... = Base.unwrap_unionall(mi.specTypes).parameters
        F isa DataType && Base.issingletontype(F) && all(t -> t isa Type, ts) && any(isviewed, ts) || continue
        R = resulttype(F.instance, Type[ts...])
        (R isa Union || R isa Type && R <: Tuple) && push!(found, R)
    end
    found
end

"""Does a value of the view have mutable objects, as far as the view says?"""
function hasobjects(view::View, seen=Set{Type}())
    view.type in seen && return false
    push!(seen, view.type)
    mutable(p) = p isa Composite && (ismutabletype(p.type) || any(mutable, p.fields))
    any(view.cases) do c
        mutable(c.pattern) || any(t -> (part = valueview(t)) !== nothing && hasobjects(part, seen), c.types)
    end
end

"""Does the method instance `mi` set a field of an object of the user's?"""
changesobject(mi) = mi.def isa Method && mi.def.name in (:setproperty!, :swapproperty!, :modifyproperty!) &&
    (t = Base.unwrap_unionall(mi.specTypes).parameters[2]; t isa Type && isviewed(t))

"""Is a call of `f` with arguments of these types, which returns a `result`, about linked values?"""
islinkedcall(f, types, result) = any(isviewed, types) || result !== nothing && isviewed(result)
islinkedcall(f, types) = any(isviewed, types) || islinkedcall(f, types, resulttype(f, types))

"""The Lean type of what a linked method returns, if a view or a number type describes it."""
function leanresult(c)
    t = c.result
    c.linked && t !== nothing || return nothing
    t in SUPPORTED && return leanarg(t)
    view = valueview(t)
    view === nothing ? nothing : leanname(view)
end

"""The view for a result of the concrete type `t`: one that the user wrote comes first."""
function resultview(t)
    for v in values(VIEWS)
        !v.automatic && t <: v.type && return v
    end
    valueview(t)
end

opentext(::Free) = "_"
opentext(::Unset) = "#undef"
opentext(::Self) = "self"

"""What `x`, a value of the view, is as text in the notation of `resulttext`. An open place is `_`."""
function viewtext(view, x)
    i = view === nothing ? nothing : findfirst(c -> fits(c.pattern, x, x), view.cases)
    i === nothing && return "a $(typetext(typeof(x))) that the Lean type does not describe"
    text(p::Union{Free, Unset, Self}, y) = opentext(p)
    text(p::Literal, y) = resulttext(y)
    text(p::Binder, y) = (inner = valueview(p.type); inner === nothing ? resulttext(y) : viewtext(inner, y))
    text(::Raw, y) = resulttext(y)
    function text(p::Composite, y)
        parts = join((text(q, isdefined(y, i) ? getfield(y, i) : nothing) for (i, q) in enumerate(p.fields)), ", ")
        p.type <: Tuple ? "($parts$(length(p.fields) == 1 ? "," : ""))" : "$(typetext(p.type))($parts)"
    end
    text(view.cases[i].pattern, x)
end

knownview(name) = for view in [collect(values(VIEWS)); filter(!isnothing, collect(values(CONTENTS)))]
    viewkey(view) == name && return view
end

"""The view that Lean calls `name`, or `nothing`. Automatic views are made as they are needed."""
function findview(name)
    view = knownview(name)
    view === nothing ? Base.invokelatest(searchview, name) : view
end

"""Make views until one is called `name`: first those of the arguments of the methods in the file, then those of the
results."""
function searchview(name)
    calls = Tuple{Function, Vector{Any}}[]
    for m in filemethods(SOURCE[].original)
        F = Base.unwrap_unionall(m.sig).parameters[1]
        F isa DataType && F <: Function && Base.issingletontype(F) || continue
        for ts in instantiations(m, F.instance, isargument)
            push!(calls, (F.instance, ts))
            viewsfor(ts)
            view = knownview(name)
            view === nothing || return view
        end
    end
    for (f, ts) in calls
        result = resulttype(f, ts)
        result === nothing || viewsfor([result])
        view = knownview(name)
        view === nothing || return view
    end
end

# ## Lean

"""`x` as text in the notation of `resulttext`, as a Lean term. `argument(i)` is the text of an argument."""
leantext(p::Union{Free, Unset, Self}, argument) = leanstring(opentext(p))
leantext(p::Literal, argument) = leanstring(p.value isa Enum ? string(Symbol(p.value)) : resulttext(p.value))
leantext(p::Binder, argument) = argument(p.index)
leantext(p::Raw, argument) = "J2L.JuliaText.text ($(leanarg(p.type)).mk $(argument(p.index)))"
function leantext(p::Composite, argument)
    parts = "[" * join((leantext(q, argument) for q in p.fields), ", ") * "]"
    p.type <: Tuple ? "J2L.tupleText $parts" : "J2L.structText $(leanstring(typetext(p.type))) $parts"
end

"""Is every value of the view `v`, of a struct, also one of `u`, of a union or an abstract type that contains it?"""
embeds(v, u) = v !== u && v.automatic && u.automatic && isconcretetype(v.type) && v.type <: u.type && containsitself(u.type) &&
    length(v.cases) == 1 && any(c -> c.pattern isa Composite && c.pattern.type === v.type, u.cases)
"""The constructor of `u` for the values of `v`."""
constructorof(v, u) = only(c for c in u.cases if c.pattern isa Composite && c.pattern.type === v.type)
"""The Lean function that takes a value of `v` to the same one of `u`."""
embedding(v, u) = "$(u.name).$(quoted("of_" * constructorof(v, u).name))"

function embeddinglines(v, u)
    from, to = only(v.cases), constructorof(v, u)
    value = join([to.constructor; ["x.$(quoted(n))" for n in from.args]], " ")
    f = embedding(v, u)
    [leancomment("A `$(typetext(v.type))` as a `$(typetext(u.type))`."), "@[coe, reducible] def $f (x : $(v.name)) : $(u.name) := $value",
     "instance : Coe $(v.name) $(u.name) := ⟨$f⟩"]
end

"""Is the Lean type of `view` a structure?"""
isstructure(view) = length(view.cases) == 1 && !(view.type in only(view.cases).types)

"""The place at `path` in a value of type `t`, as Julia code writes it."""
placename(t, path) = isempty(path) ? "" : t <: Tuple ? "[$(first(path))]" * placename(fieldtype(t, first(path)), path[2:end]) :
    ".$(fieldname(t, first(path)))" * placename(fieldtype(t, first(path)), path[2:end])
quotedplace(t, path) = "`$(chopprefix(placename(t, path), "."))`"

"""The places that a value of the pattern needs, although `new` can leave them unset."""
function neededplaces(p::Composite, path=Int[])
    places = Vector{Int}[]
    for (i, q) in enumerate(p.fields)
        q isa Union{Free, Unset} && continue
        newcanomit(p.type, i) && push!(places, [path; i])
        q isa Composite && append!(places, neededplaces(q, [path; i]))
    end
    places
end
patternat(p, path) = isempty(path) || !(p isa Composite) ? p : patternat(p.fields[first(path)], path[2:end])

"""The objects of the struct type `s` that `new` can make and that none of the `patterns` for it describes, in words."""
function leftout(s, patterns)
    found = String[]
    ways = needsobjects(s) ? variants(s) : [nothing]
    places = needsobjects(s) ? slots(s) : Vector{Int}[]
    tagged = any(v -> v !== nothing && v.tag !== nothing, ways)
    for path in unique(reduce(vcat, map(neededplaces, patterns)))
        any(p -> patternat(p, path) isa Unset, patterns) && continue
        # The sentence about the tag speaks of these.
        tagged && any(slot -> first(slot, length(path)) == path, places) && continue
        slot = findfirst(==(path), places)
        flag = slot === nothing ? nothing : first(ways).flags[slot]
        although = flag === nothing ? "" : " although $(quotedplace(s, [path[1:end-1]; first(flag)])) says that it is used"
        push!(found, "$(quotedplace(s, path)) is not set$although")
    end
    unseen = get(UNSEEN, s, [])
    for way in first(unseen, 3)
        named(state) = [quotedplace(s, places[k]) for k in eachindex(way) if (way[k] === :used) == state]
        says(names, not) = isempty(names) ? String[] : ["$(join(names, ", ", " and ")) $(length(names) == 1 ? "is" : "are") $(not)set"]
        push!(found, join([says(named(true), ""); says(named(false), "not ")], " and "))
    end
    length(unseen) > 3 && push!(found, "$(length(unseen) - 3) other combinations of them are set, which no constructor was seen to make")
    found
end

"""Which objects the automatic view does not describe, although `new` can make them, or `nothing`."""
function assumption(view)
    view.automatic || return nothing
    says = String[]
    tags = unique("`$(fieldname(s, first(v.tag)))` of a `$(typetext(s))`" for s in concretetypes(view.type) for v in variants(s) if v !== nothing && v.tag !== nothing)
    isempty(tags) || push!(says, "It describes only objects where $(join(tags, " and ")) says which of the other objects in it are used, as in every object that the constructors made when they were tried on small values")
    patterns = [c.pattern for c in view.cases if c.pattern isa Composite && !(c.pattern.type <: Tuple)]
    for s in unique(p.type for p in patterns)
        out = leftout(s, filter(p -> p.type === s, patterns))
        isempty(out) || push!(says, "It leaves out every `$(typetext(s))` where $(join(out, ", or where "))")
    end
    isempty(says) ? nothing : join(says, ". ")
end

"""The fields of the structs in `view` that have no Lean type."""
openfields(view) = unique("`$(fieldname(c.pattern.type, i))`" for c in view.cases if c.pattern isa Composite
    for (i, p) in enumerate(c.pattern.fields) if p isa Free && !containsitself(p.type))

"""The Lean definition of the type of an automatic view, unless Lean or `types.jl` has it."""
function typelines(view)
    T = view.name
    says = ["`$(typetext(view.type))` in Julia"]
    left = openfields(view)
    isempty(left) || push!(says, "It leaves out $(join(left, ", ")), which can hold anything")
    assumed = assumption(view)
    assumed === nothing || push!(says, assumed)
    lines = [leancomment(join(says, ". ") * ".")]
    # Inside its own definition, Lean knows the type only without `_root_`.
    field(c, i) = "$(quoted(c.args[i])) : $(c.types[i] === view.type ? chopprefix(T, "_root_.") : leanarg(c.types[i]))"
    if isstructure(view)
        c = only(view.cases)
        push!(lines, "structure $T where")
        append!(lines, ("  " * field(c, i) for i in eachindex(c.args)))
    else
        push!(lines, "inductive $T where")
        append!(lines, ("  | $(quoted(c.name))" * join(" ($(field(c, i)))" for i in eachindex(c.args)) for c in view.cases))
    end
    push!(lines, "  deriving DecidableEq, Repr, Inhabited")
    # Lean shows `Ex.Add l r`, not `l.Add r`.
    isstructure(view) || append!(lines, ("attribute [pp_nodot] $(c.constructor)" for c in view.cases if !isempty(c.args)))
    lines
end

"""`JuliaText` for the Lean type of `view`, by the function `f`."""
function textlines(view, f)
    lines = ["def $f : $(leanname(view)) → String"]
    for c in view.cases
        argument(i) = (c.types[i] === view.type ? "($f " : "(J2L.JuliaText.text ") * quoted(c.args[i]) * ")"
        push!(lines, "  | $(join([c.constructor; map(quoted, c.args)], " ")) => $(leantext(c.pattern, argument))")
    end
    push!(lines, "instance : J2L.JuliaText $(leanname(view)) := ⟨$f⟩")
end

"""Write `Views.lean`: the Lean types of the linked types, and what the values of the views `used` are in this world."""
function write_views(dir, modules, used)
    defined = filter(isdefinedhere, used)
    open(joinpath(dir, "Views.lean"), "w") do io
        say(lines) = foreach(line -> println(io, line), lines)
        say(["import Julia2Lean.Import.ViewSyntax"; "import $modules.Structs"; unique("import $(v.origin)" for v in used if !isempty(v.origin))])
        say(["", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "set_option linter.all false", ""])
        # The names that Lean gives to instances differ between files.
        say(["namespace $modules", ""])
        foreach(v -> say([typelines(v); ""]), defined)
        foreach(((i, v),) -> say([textlines(v, "text$i"); ""]), enumerate(v for v in used if !v.automatic || v in defined))
        for v in used, u in used
            embeds(v, u) || continue
            lines = embeddinglines(v, u)
            earlier(lines) === nothing && say([lines; ""])
        end
        say(["end $modules", "", "open J2L $modules"])
        foreach(v -> println(io, "julia_layout ", leanstring(leanname(v)), " world \"layouts.json\""), used)
    end
end
