# Usage: julia world.jl FILE DIR MODULE CALLS...
# Translate what the calls, such as `count_nodes(::Node)`, reach in FILE. Writes the world as Lean
# modules `MODULE.*` to DIR/MODULE, and `MODULE.Names`, which names the functions of FILE that are
# called, the struct types of their arguments and the types of those structs' fields. Name a method
# that is only reached through dynamic dispatch, such as the `convert` in `setproperty!`, as a call
# of its own, or record it with `translator/observe.jl` next to FILE.

module TreesWorld

include(joinpath(@__DIR__, "..", "..", "..", "translator", "translate.jl"))
using .J2LTranslator: Target, value, jtype, inferred_closure, dispatched_instances, export_world, session_methods

parsecall(call) = (x = Meta.parse(call); (Core.eval(Main, x.args[1]), [Core.eval(Main, a.args[1]) for a in x.args[2:end]]))

function main(file, dir, modules, calls)
    Base.include(Main, abspath(file))
    Base.invokelatest(export_calls, abspath(file), joinpath(dir, modules), modules, calls)
end

"""Name the struct types in `t`: itself, and those of its fields."""
function nametypes!(names, e, t)
    t isa DataType && isconcretetype(t) && !Base.isprimitivetype(t) || return
    if t <: Tuple
        foreach(p -> nametypes!(names, e, p), t.parameters)
    elseif isstructtype(t)
        key = "type " * string(nameof(t))
        haskey(names, key) && return
        names[key] = "def «$(nameof(t))» : JType := " * jtype(e, t)
        foreach(p -> nametypes!(names, e, p), fieldtypes(t))
    end
end

function export_calls(file, dir, modules, calls)
    parsed = parsecall.(calls)
    world = Base.get_world_counter()
    entries = Type[Tuple{Core.Typeof(f), types...} for (f, types) in parsed]
    seeds = isfile(file[1:end-3] * ".dispatches") ? first(dispatched_instances(file, world)) : []
    closure = inferred_closure(entries, Method[], seeds, world, 20_000)
    mkpath(dir)
    foreach(f -> endswith(f, ".lean") && rm(joinpath(dir, f)), readdir(dir))
    names = Dict{String, String}()
    function named(e)
        for (f, types) in parsed
            parentmodule(f) === Main || continue
            names[string(nameof(f))] = "def «$(nameof(f))» : Val := " * value(e, f)
            foreach(t -> nametypes!(names, e, t), types)
        end
        ("noCalls", String[], "Val")
    end
    export_world(Target(dir, modules, modules, false), session_methods(), closure, world, named)
    open(joinpath(dir, "Names.lean"), "w") do io
        println(io, "import $modules.World\n\nopen J2L\nnamespace $modules\n")
        foreach(k -> println(io, "noncomputable ", names[k]), sort!(collect(keys(names))))
        println(io, "\nend $modules")
    end
end

end

TreesWorld.main(ARGS[1], ARGS[2], ARGS[3], ARGS[4:end])
