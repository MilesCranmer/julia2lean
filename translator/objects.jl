# Views compared with the objects that Julia's own constructors make.
#
# A view may leave out objects on purpose, and it may describe values that no constructor makes. Both are
# easy to do by mistake, so the user hears about them. This only calls constructors on a few small values:
# what it does not find proves nothing.

"""A value and the Julia code that made it."""
struct Made
    value::Any
    text::String
end

shortname(t) = replace(sprint(show, t), r"\bMain\." => "")
made(x) = Made(x, repr(x))

"""The loaded types without subtypes that belong to `T`."""
function leaftypes(T)
    T isa Union && return unique!(reduce(vcat, map(leaftypes, Base.uniontypes(T))))
    isabstracttype(Base.unwrap_unionall(T)) || return Any[T]
    utils = Base.require(Base.PkgId(Base.UUID("b77e0a4c-d291-57a0-90e8-8db25a27a240"), "InteractiveUtils"))
    reduce(vcat, map(leaftypes, Base.invokelatest(utils.subtypes, T)); init=Any[])
end

"""Small values of a type from Base."""
smallvalues(::Type{Bool}) = [made(false), made(true)]
smallvalues(T::Type{<:Signed}) = [made(T(n)) for n in (0, 1, 2, -1)]
smallvalues(T::Type{<:Union{Unsigned, AbstractFloat}}) = [made(T(n)) for n in (0, 1, 2)]
smallvalues(::Type{Nothing}) = [made(nothing)]
smallvalues(::Type{String}) = [made("a")]
smallvalues(::Type{Symbol}) = [made(:a)]
smallvalues(T::Type) = applicable(T) ? [Made(T(), "$(shortname(T))()")] : Made[]

"""The objects made so far for each type of the user's, in the order in which the types were met."""
struct Pools
    types::Vector{Type}
    objects::Dict{Type, Vector{Made}}
end
Pools(types) = Pools(types, Dict{Type, Vector{Made}}(T => Made[] for T in types))
function pool(v::Pools, T)
    haskey(v.objects, T) || push!(v.types, T)
    get!(() -> Made[], v.objects, T)
end

"""Values for an argument of type `F`, or none if the type says too little."""
function candidates(v::Pools, F)
    (F === Any || Base.has_free_typevars(F)) && return Made[]
    F isa Union && return interleave([candidates(v, T) for T in Base.uniontypes(F)])
    Base.isType(F) && return [Made(F.parameters[1], shortname(F.parameters[1]))]
    if F isa DataType && F <: Tuple
        Base.isvatuple(F) && return Made[]
        return [Made(Tuple(x.value for x in xs), "(" * join((x.text for x in xs), ", ") * (length(xs) == 1 ? ",)" : ")"))
                for xs in combinations([candidates(v, T) for T in fieldtypes(F)], 8)]
    end
    isconcretetype(F) || return interleave([candidates(v, T) for T in [SUPPORTED...; v.types] if T <: F])
    ours(parentmodule(F)) && !(F <: Function) ? pool(v, F) : smallvalues(F)
end
ours(m) = !(Base.moduleroot(m) in (Base, Core))

"""Values for an argument of a constructor of `T` that may have any type."""
function guesses(v::Pools, T)
    nodes = first(pool(v, T), 2)
    tuples = [Made(Tuple(x.value for x in nodes[1:n]), "(" * join((x.text for x in nodes[1:n]), ", ") * (n == 1 ? ",)" : ")"))
              for n in eachindex(nodes)]
    [nodes; tuples; made(1); made(1.0); made(true)]
end

interleave(lists) = [l[i] for i in 1:maximum(length, lists; init=0) for l in lists if i <= length(l)]

"""The first `most` ways to take one element of each list. The first list varies fastest."""
function combinations(lists, most)
    steps = accumulate((n, l) -> min(n * length(l), most), lists; init=1)
    # Vectors: a tuple would need new compiled code for each number of lists.
    [[l[k ÷ n % length(l) + 1] for (l, n) in zip(lists, [1; steps])] for k in 0:last([1; steps])-1]
end

"""Does the constructor `m` of `T` leave data unset that Julia does not mark as unset? Such an object holds
whatever was in memory before."""
function leavesgarbage(m, T)
    Base.hasgenerator(m) && return false
    any(Base.uncompressed_ast(m).code) do st
        ex = Meta.isexpr(st, :(=)) ? st.args[2] : st
        Meta.isexpr(ex, :new) && any(i -> alwaysset(fieldtype(T, i)), length(ex.args):fieldcount(T))
    end
end

"""Call `use(object, text)` for the objects of type `T` that its constructors make from `choose(F, field)`: the
values for an argument of type `F`, if it may be that field of `T`. Stops when `use` returns `true`, and says
whether it did. Constructors that leave data unset are left out, or with `partial` only those without arguments."""
function eachobject(use, T, choose; partial=false)
    names = fieldnames(T)
    wrapper = Base.typename(T).wrapper
    for f in unique(Any[T, wrapper]), m in methods(f)
        ours(m.module) && (partial && m.nargs > 1 || !leavesgarbage(m, T)) || continue
        types = [F isa TypeVar ? F.ub : F for F in Base.unwrap_unionall(m.sig).parameters[2:end]]
        any(Base.isvarargtype, types) && continue
        whole = length(types) == length(names)
        positional = [choose(whole && F === Any ? fieldtype(T, i) : F, whole ? names[i] : nothing) for (i, F) in enumerate(types)]
        keywords = [k => hasfield(T, k) ? choose(fieldtype(T, k), k) : choose(Any, nothing)
                    for k in Base.kwarg_decl(m) if !endswith(string(k), "...")]
        for n in 0:min(3, length(keywords)), kws in subsets(keywords, n)
            for xs in combinations([positional; last.(kws)], 100)
                args, given = xs[1:length(types)], xs[length(types)+1:end]
                named = [k => x.value for (k, x) in zip(first.(kws), given)]
                x = try
                    f((a.value for a in args)...; named...)
                catch e
                    e isa InterruptException && rethrow()
                    continue
                end
                typeof(x) === T || continue
                text = "$(shortname(f))(" * join((a.text for a in args), ", ") *
                       (isempty(kws) ? "" : "; " * join(("$k=$(x.text)" for (k, x) in zip(first.(kws), given)), ", ")) * ")"
                use(x, text) === true && return true
            end
        end
    end
    false
end
subsets(xs, n) = n == 0 ? [empty(xs)] : [[xs[i]; rest] for i in eachindex(xs) for rest in subsets(xs[i+1:end], n - 1)]

"""Is `x` stored as `p` says? A child of the same view counts as stored well: it is checked by itself."""
fits(::Free, x, object) = true
fits(p::Literal, x, object) = x === p.value
fits(p::Binder, x, object) = x isa p.type
fits(::Self, x, object) = x === object
fits(p::Raw, x, object) = x isa p.type
fits(p::Composite, x, object) = x isa p.type &&
    all(i -> p.fields[i] isa Free || (p.fields[i] isa Unset ? !isdefined(x, i) : isdefined(x, i) && fits(p.fields[i], getfield(x, i), object)), eachindex(p.fields))

"""Call `use(object, text)` for objects that the constructors of the types `ts` make from small values, from numbers
and from each other."""
function eachmade(use, ts; partial=false)
    v = Pools(ts)
    # An argument for a field can also have another type, which the constructor converts.
    choose(T) = (F, field) -> [candidates(v, F); F === Any || field !== nothing && !(F in SUPPORTED) ? guesses(v, T) : Made[]]
    for round in 1:3, T in copy(v.types)
        known = pool(v, T)
        eachobject(T, choose(T); partial) do x, text
            length(known) < 4 && !any(y -> y.text == text, known) && push!(known, Made(x, text))
            use(x, text)
            nothing
        end
    end
end

"""One line for each type of which a constructor makes an object that fits no case of `view`, and for each type that
no case mentions."""
function uncovered(report, view)
    missed(what) = report("$what fits no case of the view $(view.name): laws about $(view.name) say nothing about it")
    leaves = leaftypes(view.type)
    seen = Set{Any}()
    Nothing in leaves && !any(c -> fits(c.pattern, nothing, nothing), view.cases) && missed("nothing")
    eachmade(Type[T for T in leaves if isconcretetype(T) && T !== Nothing]) do x, text
        T = typeof(x)
        if x isa view.type && !(T in seen) && !any(c -> fits(c.pattern, x, x), view.cases)
            push!(seen, T)
            missed(text)
        end
    end
    for T in leaves
        T in seen || T === Nothing || any(c -> valuetype(c.pattern) <: T, view.cases) || missed(shortname(T))
    end
end

"""Arguments of a line that may have been exchanged."""
function exchanged(view)
    lines = String[]
    for c in view.cases
        c.pattern isa Composite || continue
        order = Int[]
        moved = false
        walk(p) = p isa Binder ? push!(order, p.index) : p isa Composite ? foreach(walk, p.fields) : nothing
        walk(c.pattern)
        names = fieldnames(c.pattern.type)
        for (field, p) in zip(names, c.pattern.fields)
            p isa Binder && Symbol(c.args[p.index]) in names && Symbol(c.args[p.index]) !== field || continue
            moved = true
            push!(lines, "julia_view $(view.name).$(c.name): the argument `$(c.args[p.index])` is stored in the field `$field`, " *
                         "although $(nameof(c.pattern.type)) also has a field `$(c.args[p.index])`")
        end
        moved && continue
        own(i) = any(((field, p),) -> p isa Binder && p.index == i && string(field) == c.args[i], zip(names, c.pattern.fields))
        for (j, b) in enumerate(order), a in order[1:j-1]
            a > b && c.types[a] === c.types[b] && !own(a) && !own(b) || continue
            push!(lines, "julia_view $(view.name).$(c.name): `$(c.args[a])` is stored before `$(c.args[b])`, but the line lists them " *
                         "in the other order. Check that they are not exchanged")
        end
    end
    lines
end

"""Does `y` store what `x` stores, as far as the view says?"""
agrees(::Free, x, y, a, b) = true
agrees(::Self, x, y, a, b) = y === b
agrees(::Pattern, x, y, a, b) = x === y
agrees(p::Composite, x, y, a, b) = typeof(x) === typeof(y) &&
    all(i -> p.fields[i] isa Free || (p.fields[i] isa Unset ? !isdefined(y, i) :
        isdefined(y, i) && agrees(p.fields[i], getfield(x, i), getfield(y, i), a, b)), eachindex(p.fields))

"""Why Julia code may never have the value `x` of `view`, or `nothing`: a constructor throws for what it stores, or
none makes it."""
function impossible(view, x)
    c = view.cases[findfirst(c -> fits(c.pattern, x, x), view.cases)]
    c.pattern isa Composite || return nothing
    children = Any[]
    parts = Any[]
    function walk(p, y)
        p isa Self && return
        p isa Binder && p.type === view.type && push!(children, y)
        push!(parts, y)
        p isa Composite && foreach(i -> isdefined(y, i) && walk(p.fields[i], getfield(y, i)), eachindex(p.fields))
    end
    foreach(i -> isdefined(x, i) && walk(c.pattern.fields[i], getfield(x, i)), eachindex(c.pattern.fields))
    for y in children
        reason = impossible(view, y)
        reason === nothing || return reason
    end
    append!(parts, (Tuple(children[1:n]) for n in eachindex(children)))
    T = typeof(x)
    choose(F, field) = field !== nothing && isdefined(x, field) && !(F <: Tuple) ? [Made(getfield(x, field), "")] :
        [Made(y, "") for y in unique(parts) if Base.has_free_typevars(F) || y isa F || F <: Tuple && y isa Tuple]
    eachobject((y, _) -> agrees(c.pattern, x, y, x, y), T, choose) && return nothing
    text = replace(sprint(Base.show_default, x), r"\bMain\." => "")
    if all(i -> isdefined(x, i), 1:fieldcount(T))
        try
            T((getfield(x, i) for i in 1:fieldcount(T))...)
        catch e
            e isa InterruptException && rethrow()
            e isa MethodError || return "$text throws $(nameof(typeof(e)))"
        end
    end
    "no constructor of $(shortname(T)) was found that makes $text"
end

"""Print a line for each warning about the views. Runs in a process of its own, because constructors can do
anything."""
function compareobjects(out)
    for view in values(VIEWS)
        uncovered(view) do line
            println(out, replace(line, '\n' => ' '))
            flush(out)
        end
    end
end

"""How long the constructors may take, in seconds."""
const CONSTRUCTORS_LIMIT = 60.0

"""What the user should check in the views."""
function viewwarnings(source)
    isempty(VIEWS) && return String[]
    lines = reduce(vcat, map(exchanged, values(VIEWS)))
    cmd = `$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no --compile=min $(@__DIR__)/import.jl --objects $(source.file) $(source.original)`
    process = open(pipeline(cmd; stderr=devnull))
    output = @async readlines(process)
    ended = timedwait(() -> process_exited(process), CONSTRUCTORS_LIMIT; pollint=0.05) === :ok
    ended || kill(process, Base.SIGKILL)
    append!(lines, fetch(output))
    ended && success(process) || push!(lines, "could not compare the views with all objects that Julia's constructors make: " *
        (ended ? "a constructor stopped Julia" : "the constructors took more than $(round(Int, CONSTRUCTORS_LIMIT)) seconds"))
    sort!(lines)
end

"""What a reader should know about the values that `treeinput` made for a call, or `nothing`."""
function doubtfulinput()
    for ((name, _), x) in CALL_TREES, view in values(VIEWS)
        reason = viewkey(view) == name ? impossible(view, x) : nothing
        reason === nothing || return "$reason, so Julia code may never have this value. To leave it out, add a condition to the law"
    end
end
