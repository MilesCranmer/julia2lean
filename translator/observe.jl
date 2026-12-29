#!/usr/bin/env julia
# Usage: julia +1.13.3 translator/observe.jl SCRIPT
# Package example: julia +1.13.3 --project=examples/packages translator/observe.jl examples/packages/dynexpr.jl
# Add --compile=min before translator/observe.jl to trace calls that compiled Julia
# inlines, such as converting an assigned value to a field's declared type.
#
# Records the method instances that SCRIPT's recorded calls (`J2L_CALLS`) reach through
# dynamic dispatch, which translate.jl reads to find the methods the calls reach at run
# time. They go to SCRIPT with `.jl` replaced by `.dispatches`, one `precompile(T)` line
# per instance, sorted, together with the lines the file already holds: a rerun only adds
# instances.
#
# A child process runs the calls once, so that Julia's compiler, which dispatches
# dynamically while it compiles them, is done, and then again under
# `Base.@trace_dispatch`, which prints `precompile(T)` on standard error the first time a
# dispatch to an instance misses Julia's per-call-site dispatch cache (src/gf.c,
# `jl_lookup_generic_`). That cache is indexed by the addresses of compiled code, which
# differ from run to run, so one run may miss instances whose cache entries survived the
# first pass; merging runs adds them, and the replay reports a body that is still missing
# as a gap. The calls run in their own process because running them in the translator's
# session would change the global state it exports.

const J2L_OBSERVE_CHILD = length(ARGS) == 2 && ARGS[1] == "--trace"
# The child includes SCRIPT before anything below is lowered, so the script's anonymous
# functions get the same names as in the translator (Julia numbers them per module).
J2L_OBSERVE_CHILD && include(abspath(ARGS[2]))

if J2L_OBSERVE_CHILD
    function runcalls()
        for (_, f, args) in Main.J2L_CALLS
            try
                Base.invokelatest(f, args...)
            catch
                # The translator records which calls throw; only their dispatches matter here.
            end
        end
    end
    runcalls()
    Base.@trace_dispatch runcalls()
else
    length(ARGS) == 1 || error("usage: observe.jl SCRIPT")
    VERSION == v"1.13.3" || error("observe with Julia 1.13.3 (julia +1.13.3), not $VERSION")
    script = abspath(ARGS[1])
    endswith(script, ".jl") || error("SCRIPT must be a .jl file: $script")
    output = script[1:end-3] * ".dispatches"
    trace = tempname()
    # Base.julia_cmd() does not inherit the parent's --project option.
    project = Base.active_project()
    cmd = Base.julia_cmd()
    if project !== nothing
        cmd = `$cmd --project=$(dirname(project))`
    end
    run(pipeline(`$cmd --startup-file=no $(@__FILE__) --trace $script`; stdout=devnull, stderr=trace))
    lines = Set(l for l in eachline(trace) if startswith(l, "precompile("))
    rm(trace)
    isfile(output) && union!(lines, l for l in eachline(output) if startswith(l, "precompile("))
    open(output, "w") do io
        println(io, "# Method instances the recorded calls of $(basename(script)) reached through dynamic")
        println(io, "# dispatch, written by translator/observe.jl.")
        foreach(l -> println(io, l), sort!(collect(lines)))
    end
    println("$(length(lines)) traced dispatches in $output")
end
