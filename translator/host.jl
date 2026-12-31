"""Names of facts about the machine or the Julia session."""
const HOST_FACTS = Set((:nthreads, :maxthreadid, :nthreadpools, :ngcthreads, :threadpoolsize,
    :CPU_THREADS, :CPU_NAME, :cpu_info, :free_memory, :total_memory, :uptime, :loadavg,
    :JLOptions, :versioninfo))

"""The fact that `x`, a statement of lowered code or an operand, reads, or `nothing`."""
function hostread(x)
    if x isa GlobalRef
        x.name in HOST_FACTS && return x.name
        part = Base.lookup_binding_partition(Base.get_world_counter(), x)
        if part !== nothing && part.restriction isa Core.Binding
            name = part.restriction.globalref.name
            name in HOST_FACTS && return name
        end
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
