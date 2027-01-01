"""Read methods from Julia's session-wide method table."""
function session_methods()
    result = Method[]
    Base.visit(Core.methodtable) do m
        push!(result, m)
    end
    unique!(result)
    keys = [(string(m.module), string(m.name), string(m.file), m.line, m.primary_world) for m in result]
    result[sortperm(keys)]
end

"""The world range of each method's entry in Julia's session-wide method table. A method
that a later definition of the same signature replaced keeps its entry. This walks the
table as `Base.visit` does, which passes only the methods."""
function entry_worlds()
    worlds = IdDict{Method, Tuple{UInt, UInt}}()
    function walk(e::Core.TypeMapEntry)
        while e !== nothing
            range = (e.min_world, e.max_world)
            get!(worlds, e.func, range) == range || error("method with two table entries: $(e.func)")
            e = e.next
        end
    end
    walk(level::Memory{Any}) = foreach(i -> isassigned(level, i) && walk(level[i]), 2:2:length(level))
    function walk(level::Core.TypeMapLevel)
        for x in (level.targ, level.arg1, level.tname, level.name1, level.list, level.any)
            x !== nothing && walk(x)
        end
    end
    walk(Core.methodtable.defs)
    worlds
end

is_type_wrapper(t) = t isa DataType && t.name === Type.body.name
wrapped_type(t) = t.parameters[1]

function constructor_head(t)
    t = Base.unwrap_unionall(t)
    t isa DataType ? t.name : nothing
end

function singleton_value(t)
    t isa DataType && Base.issingletontype(t) && return t.instance
    is_type_wrapper(t) && return wrapped_type(t)
    nothing
end

"""Method instances the recorded calls of `script` reached through dynamic dispatch, read
in file order from the `.dispatches` file `observe.jl` writes next to the script, and the
recorded signatures that name no method in `world` (with the reason). Builtins and
intrinsics have no lowered body and are skipped."""
function dispatched_instances(script::AbstractString, world)
    path = script[1:end-3] * ".dispatches"
    isfile(path) || error("no recorded dispatches for $script: run `julia +1.13.3 $(joinpath(@__DIR__, "observe.jl")) $script` first")
    dispatched_instances(eachline(path), world)
end

function dispatched_instances(lines, world)
    seeds = Core.MethodInstance[]
    unresolved = String[]
    for line in lines
        startswith(line, "precompile(") || continue
        try
            T = Core.eval(Main, Meta.parse(line).args[2])
            Base.unwrap_unionall(T).parameters[1] <: Core.Builtin && continue
            match = Base._which(T; world=world, raise=false)
            if match === nothing
                push!(unresolved, "$line: no unique method")
            elseif match.method.module !== Core.Compiler
                # --compile=min also traces Julia's own requests for inference.
                push!(seeds, Core.Compiler.specialize_method(match))
            end
        catch err
            push!(unresolved, "$line: $(sprint(showerror, err))")
        end
    end
    seeds, unresolved
end

# Each top-level inference starts a fresh compiler stack. Reconstruct repeated
# caller/callee edges as in Compiler/src/abstractinterpretation.jl:edge_matches_sv.
# A single wrapper can be a finite change of representation; look for the same
# argument nested ever deeper on consecutive trips around the cycle.
function growing_cycle(queue, parents, index)
    caller = parents[index]
    caller == 0 && return false
    function previous(i)
        i = parents[i]
        while i != 0 && parents[i] != 0
            queue[i].def === queue[index].def && queue[parents[i]].def === queue[caller].def && return i
            i = parents[i]
        end
        0
    end
    p = previous(index)
    p == 0 && return false
    q = previous(p)
    q == 0 && return false
    args(i) = Base.unwrap_unionall(queue[i].specTypes).parameters
    for (a, b, c) in zip(args(q), args(p), args(index))
        a !== b && b !== c && Core.Compiler.is_derived_type(a, b, 2) &&
            Core.Compiler.is_derived_type(b, c, 2) && return true
    end
    false
end

# A longer tuple or an increasing Val parameter need not contain the previous
# argument type. Limit the number of fresh inference roots even in those cases.
const SPECIALIZATION_LIMIT = 1024
const RECURSION_LIMIT = 32

"""The lowered body that an import can inspect without running a generator on abstract types."""
function import_source(mi, world)
    m = mi.def
    if Base.hasgenerator(m) && !Core.Compiler.may_invoke_generator(mi)
        return isdefined(m, :source) && m.source !== nothing ? Base.uncompressed_ir(m) : nothing
    end
    Core.Compiler.retrieve_code_info(mi, world)
end

"""Follow Julia's recorded inference edges, plus the call sites of each inferred body,
from the entry signatures and from `seeds`, the method instances the recorded calls
reached through dynamic dispatch when Julia ran them (`dispatched_instances`).

Inference records no edge for a call it evaluated at compile time (for example a
type-level `promote_rule` call), but the lowered body still makes that call at run
time. So each call site of the unoptimized typed body is also looked up with
inference's own method limit; a site with more candidates than that is not
expanded unless a recorded call dispatched there. An absent body is never guessed:
complete dispatch tables still contain the method, and the runtime reports a gap if
it reaches it. An `@generated` method has no body for types too abstract to run its
generator; the types it is called with have their own instances.

`valuetypes(t)`, if given, lists the types of the values that a parameter of type `t` can have, or gives
`nothing` if that is not known. A call on a union or an abstract type is then followed for each of them
too, because each can run another method.

With `importing`, `suspect` names some code that these calls could reach and whose result Julia does not
fix (`suspect_reason`), or is `nothing`.

With `prune`, leave out what only code that is about to throw calls, such as the printing of numbers in an
error message, unless it is little. Lean reports when a run needs a body that is missing, and the import
adds it (`wanted`).
"""
function inferred_closure(entries, script_methods, seeds, world, cap; importing=false, valuetypes=nothing, prune=false, wanted=())
    queue = Core.MethodInstance[]
    parents = Int[]
    seen = IdDict{Core.MethodInstance, Nothing}()
    counts = IdDict{Method, Int}()
    limited = Dict{Method, String}()
    bodies = Set{Method}(script_methods)
    suspect = nothing
    postponed = Core.MethodInstance[]
    function enqueue(mi, parent=0)
        haskey(seen, mi) && return
        seen[mi] = nothing
        mi.def isa Method || error("inference edge has no Method definition")
        push!(queue, mi)
        push!(parents, parent)
        push!(bodies, mi.def)
        length(bodies) <= cap || error(something(suspect, "body set exceeds cap $cap at $(mi.specTypes)"))
        foreach(target -> enqueue(target, parent), narrower_targets(mi.specTypes, valuetypes, world))
    end
    for sig in entries
        ps = Base.unwrap_unionall(sig).parameters
        f = singleton_value(ps[1])
        f === nothing && error("entry callee has no singleton value: $sig")
        enqueue(Base.method_instance(f, Tuple{ps[2:end]...}; world=world))
    end
    # An import trace includes dispatches made by the compiler while expanding
    # generated functions. Only add trace entries at matching lowered call sites.
    importing || foreach(enqueue, seeds)
    foreach(enqueue, wanted)
    interp = Core.Compiler.NativeInterpreter(world)
    queries = Set{Type}()
    cursor = 1
    while true
        if cursor > length(queue)
            isempty(postponed) && break
            mi = popfirst!(postponed)
            haskey(seen, mi) && continue
            few = small_closure(mi, seen, interp, world)
            few === nothing || foreach(enqueue, few)
            continue
        end
        index = cursor
        mi = queue[index]
        cursor += 1
        lowered = importing ? import_source(mi, world) : nothing
        if importing && suspect === nothing
            suspect = suspect_reason(mi, interp, lowered)
        end
        # Keep every discovered instance for the exporter, even when we stop
        # following its edges. Many independent calls can share a method.
        n = get(counts, mi.def, 0)
        if n == SPECIALIZATION_LIMIT
            limited[mi.def] = "$SPECIALIZATION_LIMIT specializations"
            continue
        end
        if n >= RECURSION_LIMIT
            depth = 0
            i = parents[index]
            while i != 0 && depth < RECURSION_LIMIT
                queue[i].def === mi.def && (depth += 1)
                i = parents[i]
            end
            if depth == RECURSION_LIMIT
                limited[mi.def] = "$RECURSION_LIMIT specializations on one call path"
                continue
            end
        end
        counts[mi.def] = n + 1
        if Base.hasgenerator(mi.def) && !Core.Compiler.may_invoke_generator(mi)
            # `if @generated` can have an ordinary fallback (e.g. NamedTuple merge).
            (importing ? lowered : Core.Compiler.retrieve_code_info(mi, world)) === nothing && continue
        end
        growing_cycle(queue, parents, index) && continue
        ci = Core.Compiler.typeinf_ext_toplevel(interp, mi, Core.Compiler.SOURCE_MODE_ABI)
        ci === nothing && error("inference did not produce a CodeInstance for $mi")
        typed = Base.code_typed_by_type(mi.specTypes; optimize=false, world=world)
        src = length(typed) == 1 ? first(typed)[1] : nothing
        targets, sites = src === nothing ? (Core.MethodInstance[], Int[]) : call_site_targets(src, world, importing ? seeds : (), valuetypes)
        doomed = prune && src !== nothing ? throwing_statements(src) : nothing
        later = doomed === nothing ? falses(length(targets)) : doomed[sites]
        # An edge does not say which call it belongs to.
        rare = setdiff!(Set{Method}(t.def for t in targets[later]), (t.def for t in targets[.!later]))
        for edge in inferred_edges(ci)
            edge.def in rare ? push!(postponed, edge) : enqueue(edge, index)
        end
        foreach(target -> enqueue(target, index), targets[.!later])
        append!(postponed, targets[later])
        src === nothing && continue
        union!(queries, return_type_queries(src))
    end
    (; bodies, work=queue, queries, limited, suspect)
end

inferred_edges(ci) = Core.MethodInstance[e isa Core.CodeInstance ? e.def : e for e in ci.edges
    if e isa Core.MethodInstance || e isa Core.CodeInstance && e.def isa Core.MethodInstance]

"""For each statement of the unoptimized typed body `src`, whether every path from it throws."""
function throwing_statements(src)
    doomed = falses(length(src.code) + 1)
    changed = true
    while changed
        changed = false
        for i in length(src.code):-1:1
            doomed[i] && continue
            st = src.code[i]
            doomed[i] = if src.ssavaluetypes[i] === Union{}
                true
            elseif st isa Core.ReturnNode
                !isdefined(st, :val)
            elseif st isa Core.GotoNode
                doomed[st.label]
            elseif st isa Core.GotoIfNot
                doomed[st.dest] && doomed[i+1]
            else
                doomed[i+1]
            end
            changed |= doomed[i]
        end
    end
    doomed
end

"""The most method instances that a call before a `throw` may add to an import."""
const SMALL_CLOSURE = 40

"""`root` and what it reaches outside `seen`, or `nothing` if that is more than `SMALL_CLOSURE`."""
function small_closure(root, seen, interp, world)
    queue = [root]
    for mi in queue
        import_source(mi, world) === nothing && continue
        ci = Core.Compiler.typeinf_ext_toplevel(interp, mi, Core.Compiler.SOURCE_MODE_ABI)
        ci === nothing && return nothing
        src = Core.Compiler.typeinf_code(interp, mi, false)
        targets = src === nothing ? Core.MethodInstance[] : first(call_site_targets(src, world, (), nothing))
        for target in Iterators.flatten((inferred_edges(ci), targets))
            haskey(seen, target) || target in queue || push!(queue, target)
        end
        length(queue) > SMALL_CLOSURE && return nothing
    end
    queue
end

const INFERENCE_METHOD_LIMIT = 4

"""Method instances for a call with every combination of the types in `choices`: the callee's type first,
then those of the arguments."""
function targets_for(choices, world)
    targets = Core.MethodInstance[]
    for types in Iterators.product(choices...)
        match = Base._which(Tuple{types...}; world=world, raise=false)
        match === nothing || push!(targets, Core.Compiler.specialize_method(match))
    end
    targets
end

"""Method instances for the call `signature` with each of the types that `valuetypes` lists for its parameters."""
function narrower_targets(signature, valuetypes, world)
    (valuetypes === nothing || !(signature isa DataType)) && return Core.MethodInstance[]
    choices = [p isa Type ? something(valuetypes(p), (p,)) : (p,) for p in signature.parameters]
    all(((p, ts),) -> length(ts) == 1 && only(ts) === p, zip(signature.parameters, choices)) && return Core.MethodInstance[]
    targets_for(choices, world)
end

"""Method instances that the generic call sites of the unoptimized typed body `src` can reach.

Inference gives up on a call with more than three methods, such as a call on an abstract type with a
method for each subtype. Then it knows neither what the call returns nor what a call on the result does.
With `valuetypes`, look at the methods for each type of value instead: `results` has the types that they
return, for each statement and variable whose type inference does not know. Also gives the statement of
each target."""
function call_site_targets(src, world, observed, valuetypes)
    targets = Core.MethodInstance[]
    sites = Int[]
    results = Dict{Any, Vector{Type}}()
    known(x, t) = isconcretetype(t) ? (t,) : get(() -> something(valuetypes(t), (t,)), results, x)
    for (i, st) in enumerate(src.code)
        place = Core.SSAValue(i)
        if st isa Expr && st.head === :(=)
            place, st = st.args
        end
        if haskey(results, st)
            union!(get!(results, place, Type[]), results[st])
            continue
        end
        st isa Expr && st.head === :call || continue
        types = Any[operand_type(src, x) for x in st.args]
        any(t -> t === Union{}, types) && continue
        f = types[1]
        (f <: Core.Builtin) && continue
        signature = Tuple{types...}
        here = length(targets)
        matches = Base._methods_by_ftype(signature, INFERENCE_METHOD_LIMIT, world)
        if matches isa Vector
            for match in matches
                push!(targets, Core.Compiler.specialize_method(match))
            end
        elseif singleton_value(f) !== nothing
            for mi in observed
                mi.specTypes <: signature && push!(targets, mi)
            end
        end
        valuetypes === nothing || all(isconcretetype, types) || append!(targets, targets_for(map(known, st.args, types), world))
        append!(sites, fill(i, length(targets) - here))
        valuetypes === nothing && continue
        isconcretetype(operand_type(src, Core.SSAValue(i))) && continue
        returned = Type[Base._return_type(mi.specTypes, world) for mi in @view(targets[here+1:end]) if mi.specTypes isa DataType]
        filter!(isconcretetype, returned)
        isempty(returned) || union!(get!(results, place, Type[]), returned)
    end
    targets, sites
end

"""The methods of Base that turn their arguments into a `String`, for `World.textMethods`. There are none if another
module says how a number, a character, a string or a symbol prints."""
function textmethods()
    own(m) = Base.moduleroot(m.module) === Base
    plain = (Base.BitInteger_types..., Bool, Float16, Float32, Float64, Char, String, Symbol, Nothing)
    all(own(which(f, Tuple{IOBuffer, T})) for f in (print, show), T in plain) || return Method[]
    # `repr(mime, x)` throws if `x` has no such form.
    filter(own, [methods(string)..., methods(Base.print_to_string)..., which(repr, Tuple{Any})])
end

"""The signatures `Tuple{Core.Typeof(f), T...}` whose inferred return type the calls
`Compiler.return_type(f, Tuple{T...})` in the unoptimized typed body `src` ask for, where
inference knows `f`'s type and the tuple type exactly: the calls compiled code folds at
compile time (`return_type_tfunc`). `Base._return_type` and `Base.promote_op` call it."""
function return_type_queries(src)
    sigs = Type[]
    for st in src.code
        st isa Expr && st.head === :(=) && (st = st.args[2])
        st isa Expr && st.head === :call && length(st.args) == 3 || continue
        operand_type(src, st.args[1]) === typeof(Base._return_type) || continue
        F = operand_type(src, st.args[2])
        t = operand_lattice(src, st.args[3])
        Base.isdispatchelem(F) && t isa Core.Const && t.val isa DataType && t.val <: Tuple || continue
        push!(sigs, Tuple{F, t.val.parameters...})
    end
    sigs
end

"""The inference lattice element of operand `x` of `src`: a constant global, quoted value
or literal is a `Core.Const`."""
function operand_lattice(src, x)
    if x isa Core.SSAValue
        src.ssavaluetypes[x.id]
    elseif x isa Core.SlotNumber || x isa Core.Argument
        src.slottypes[getfield(x, 1)]
    elseif x isa GlobalRef
        isdefined(x.mod, x.name) && isconst(x.mod, x.name) ? Core.Const(getglobal(x.mod, x.name)) : Any
    elseif x isa QuoteNode
        Core.Const(x.value)
    else
        Core.Const(x)
    end
end

operand_type(src, x) = Core.Compiler.widenconst(operand_lattice(src, x))

function first_buckets(t)
    t = Base.unwrap_unionall(t)
    if t isa Union
        return unique!(vcat((first_buckets(x) for x in Base.uniontypes(t))...))
    elseif is_type_wrapper(t)
        head = constructor_head(wrapped_type(t))
        return head === nothing ? [(:ctorAny, nothing)] : [(:ctor, head)]
    elseif t isa TypeVar
        return first_buckets(t.ub)
    elseif t === DataType || t === UnionAll || t === Union || t === Core.TypeofBottom || t === Core.TypeofVararg
        # These are the kinds of type objects. Calls to them use constructor
        # buckets even when the signature does not spell the callee as Type{T}.
        return [(:ctorAny, nothing)]
    elseif t === Any
        return [(:fn, t.name), (:ctorAny, nothing)]
    elseif t isa DataType
        return [(:fn, t.name)]
    end
    Tuple{Symbol, Any}[]
end

method_buckets(m) = first_buckets(Base.unwrap_unionall(m.sig).parameters[1])
