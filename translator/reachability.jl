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
that a later definition of the same signature replaced keeps its entry, which ends the
world before its replacement's begins. This walks the table as `Base.visit` does, which
passes only the methods."""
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
function dispatched_instances(script, world)
    path = script[1:end-3] * ".dispatches"
    isfile(path) || error("no recorded dispatches for $script: run `julia +1.13.3 $(joinpath(@__DIR__, "observe.jl")) $script` first")
    seeds = Core.MethodInstance[]
    unresolved = String[]
    for line in eachline(path)
        startswith(line, "precompile(") || continue
        try
            T = Core.eval(Main, Meta.parse(line).args[2])
            Base.unwrap_unionall(T).parameters[1] <: Core.Builtin && continue
            match = Base._which(T; world=world, raise=false)
            if match === nothing
                push!(unresolved, "$line: no unique method")
            else
                push!(seeds, Core.Compiler.specialize_method(match))
            end
        catch err
            push!(unresolved, "$line: $(sprint(showerror, err))")
        end
    end
    seeds, unresolved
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
it reaches it.
"""
function inferred_closure(entries, script_methods, seeds, world, cap)
    queue = Core.MethodInstance[]
    seen = IdDict{Core.MethodInstance, Nothing}()
    bodies = Set{Method}(script_methods)
    function enqueue(mi)
        haskey(seen, mi) && return
        seen[mi] = nothing
        mi.def isa Method || error("inference edge has no Method definition")
        push!(queue, mi)
        push!(bodies, mi.def)
        length(bodies) <= cap || error("body set exceeds cap $cap at $(mi.specTypes)")
    end
    for sig in entries
        ps = Base.unwrap_unionall(sig).parameters
        f = singleton_value(ps[1])
        f === nothing && error("entry callee has no singleton value: $sig")
        enqueue(Base.method_instance(f, Tuple{ps[2:end]...}; world=world))
    end
    foreach(enqueue, seeds)
    interp = Core.Compiler.NativeInterpreter(world)
    queries = Set{Type}()
    cursor = 1
    while cursor <= length(queue)
        mi = queue[cursor]
        cursor += 1
        ci = Core.Compiler.typeinf_ext_toplevel(interp, mi, Core.Compiler.SOURCE_MODE_ABI)
        ci === nothing && error("inference did not produce a CodeInstance for $mi")
        for edge in ci.edges
            edge isa Core.CodeInstance && (edge = edge.def)
            edge isa Core.MethodInstance && enqueue(edge)
        end
        typed = Base.code_typed_by_type(mi.specTypes; optimize=false, world=world)
        length(typed) == 1 || continue
        src = first(typed)[1]
        foreach(enqueue, call_site_targets(src, world))
        union!(queries, return_type_queries(src))
    end
    bodies, queue, queries
end

const INFERENCE_METHOD_LIMIT = 4

"""Method instances that the generic call sites of the unoptimized typed body `src` can reach."""
function call_site_targets(src, world)
    targets = Core.MethodInstance[]
    for st in src.code
        st isa Expr && st.head === :(=) && (st = st.args[2])
        st isa Expr && st.head === :call || continue
        types = Any[operand_type(src, x) for x in st.args]
        any(t -> t === Union{}, types) && continue
        f = types[1]
        (f <: Core.Builtin) && continue
        matches = Base._methods_by_ftype(Tuple{types...}, INFERENCE_METHOD_LIMIT, world)
        matches isa Vector || continue
        for match in matches
            push!(targets, Core.Compiler.specialize_method(match))
        end
    end
    targets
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
    elseif t isa DataType && !isabstracttype(t)
        return [(:fn, t.name)]
    elseif t === Type || t isa TypeVar
        return [(:ctorAny, nothing)]
    end
    Tuple{Symbol, Any}[]
end

method_buckets(m) = first_buckets(Base.unwrap_unionall(m.sig).parameters[1])
