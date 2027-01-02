"""Names of facts about the machine or the Julia session."""
const HOST_FACTS = Set((:nthreads, :maxthreadid, :nthreadpools, :ngcthreads, :threadpoolsize,
    :CPU_THREADS, :CPU_NAME, :cpu_info, :free_memory, :total_memory, :free_physical_memory, :total_physical_memory,
    :maxrss, :gc_num, :gc_bytes, :gc_total_bytes, :gc_live_bytes, :uptime, :loadavg,
    :JLOptions, :versioninfo, :get_world_counter, :tls_world_age,
    # What Julia's C library calls them, for a method that asks it directly.
    :jl_options, :jl_get_world_counter, :jl_get_tls_world_age))

"""The binding that `g` names. It can get there through a chain of `using` and of `import ... as`."""
function owningref(g::GlobalRef)
    world = Base.get_world_counter()
    while true
        part = Base.lookup_binding_partition(world, g)
        kind = Base.binding_kind(part)
        if Base.is_some_binding_imported(kind)
            g = part.restriction.globalref
        elseif kind == Base.PARTITION_KIND_IMPLICIT_CONST
            g = exportedref(g, world)
        else
            return g
        end
    end
end

"""The export that `using` makes visible as the constant `g`. Julia stores the value of `g` and not where it came from."""
function exportedref(g::GlobalRef, world)
    for m in ccall(:jl_module_usings, Any, (Any,), g.mod)
        ref = GlobalRef(m, g.name)
        Base.isexported(m, g.name) && !Base.is_some_guard(Base.binding_kind(Base.lookup_binding_partition(world, ref))) && return ref
    end
    error("no module that `$(g.mod)` uses exports `$(g.name)`")
end

"""The fact that `x`, a statement of lowered code or an operand, reads, or `nothing`."""
function hostread(x)
    if x isa GlobalRef
        x.name in HOST_FACTS && return x.name
        name = owningref(x).name
        name in HOST_FACTS && return name
    elseif x isa QuoteNode
        # Qualified names are lowered to getproperty calls with a quoted field name.
        x.value in HOST_FACTS && return x.value
    elseif x isa Expr
        for arg in x.args
            name = hostread(arg)
            name === nothing || return name
        end
    end
    nothing
end
