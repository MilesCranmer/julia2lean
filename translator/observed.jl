# How the objects of a struct use the places that can hold another object of its kind.
#
# A type does not say which of these places are used. A constructor can leave one unset, or store the object itself in
# it, and mark that in a field next to it or in a field such as `degree`. So the constructors of the struct run on
# small values, and the view gets a constructor for each way that they use the places (`Variant` in linked.jl). The
# predicate states what was seen, so a theorem about the view is true for the objects it describes. `new` can also make
# objects that were not seen. If no field says which places are used, the view has a constructor for every combination of
# them. What it still leaves out, the import and the Lean type say (`assumption` in linked.jl).

using Serialization

"""What one object of a struct shows about its slots."""
struct Observation
    status::Vector{Symbol}
    """For each slot, the `Bool`s next to it: field number and value."""
    flags::Vector{Vector{Pair{Int, Bool}}}
    """The fields that hold a number, a Boolean or an `@enum` value: field number and value."""
    tags::Vector{Pair{Int, Any}}
end
Base.:(==)(a::Observation, b::Observation) = a.status == b.status && a.flags == b.flags && a.tags == b.tags
Base.hash(a::Observation, h::UInt) = hash(a.tags, hash(a.flags, hash(a.status, h)))

istag(F) = F === Bool || F in INTEGERS || F <: Enum

function Observation(x, places)
    t = typeof(x)
    flags = Vector{Pair{Int, Bool}}[]
    status = map(places) do path
        y, seen = x, Pair{Int, Bool}[]
        for (depth, i) in enumerate(path)
            depth > 1 && depth == length(path) &&
                (seen = [j => getfield(y, j) for j in 1:fieldcount(typeof(y)) if fieldtype(typeof(y), j) === Bool])
            isdefined(y, i) || (push!(flags, seen); return :unset)
            y = getfield(y, i)
        end
        push!(flags, seen)
        y === x ? :self : :used
    end
    Observation(status, flags, [i => getfield(x, i) for i in 1:fieldcount(t) if istag(fieldtype(t, i))])
end

"""Can `new` leave field `i` of the type `t` unset?"""
newcanomit(t, i) = !(t <: Tuple) && i > Base.datatype_min_ninitialized(t) && !alwaysset(fieldtype(t, i))

"""Can the place at `path` in a value of type `t` be unset?"""
function canbeunset(t, path)
    for i in path
        newcanomit(t, i) && return true
        t = fieldtype(t, i)
    end
    false
end

"""Does the type `s` leave open how its objects use their slots?"""
function needsobjects(s)
    isconcretetype(s) && isstructtype(s) && s !== Nothing && containsitself(s) && anchor(s) !== nothing || return false
    alternatives(anchor(s)) === nothing || any(path -> canbeunset(s, path), slots(s))
end

"""Leave objects of type `t` with every number at `fill` behind, so that a number which a constructor does not set shows."""
function litter(t, fill)
    kept = Any[]
    for i in 1:4000
        x = ccall(:jl_new_struct_uninit, Any, (Any,), t)
        for (j, F) in enumerate(fieldtypes(t))
            F in SUPPORTED && ccall(:jl_set_nth_field, Cvoid, (Any, Csize_t, Any), x, j - 1, fill(F))
        end
        i % 8 == 0 && push!(kept, x)
    end
    GC.gc()
    kept
end

"""Run the constructors of `t` and record how each object uses its slots. Calls `save` with what is known so far."""
function observe(t, save=identity)
    places = slots(t)
    found = Set{Observation}()
    for fill in (zero, typemax)
        kept = litter(t, fill)
        eachmade(Type[t]; partial=true) do x, _
            typeof(x) === t && push!(found, Observation(x, places))
        end
        save(found)
        empty!(kept)
    end
    found
end

"""The most constructors that the combinations of used and unset places in a struct can give a view."""
const MOST_COMBINATIONS = 8
"""For a struct with more combinations: those that no constructor was seen to make, as the state of each slot."""
const UNSEEN = Dict{Type, Vector{Vector{Symbol}}}()

"""All ways to use the slots of `t`, if each can be in one of the states `choices`. Slots in one struct share its flag."""
function combinedways(t, choices, flags)
    places = slots(t)
    ways = [collect(way) for way in Iterators.product(choices...)]
    together(k, l) = flags[k] !== nothing && flags[l] !== nothing && places[k][1:end-1] == places[l][1:end-1] && first(flags[k]) == first(flags[l])
    filter!(vec(ways)) do way
        all((way[k] === :flag) == (way[l] === :flag) for k in eachindex(way) for l in 1:k-1 if together(k, l)) &&
            # `new` leaves out the last fields, and nothing can set those of an immutable struct later.
            (ismutabletype(t) || all(way[l] === :unset || first(places[l]) <= first(places[k]) || flags[l] !== nothing
                for k in eachindex(way) if way[k] === :unset for l in eachindex(way)))
    end
end

"""The variants that the observations of the struct `t` show, or `nothing` if there are none."""
function variantsof(t, found)
    isempty(found) && return nothing
    found = collect(found)
    n = length(first(found).status)
    # A `Bool` next to a slot is its flag if it has one value wherever the slot is not used, and sometimes the other.
    # Slots in structs of one type have the same flag.
    inside = [foldl(fieldtype, path[1:end-1]; init=t) for path in slots(t)]
    flags = map(1:n) do k
        seen = [(o.status[l], o.flags[l]) for o in found for l in 1:n if inside[l] === inside[k] && !isempty(o.flags[l])]
        isempty(seen) && return nothing
        for (j, (i, _)) in enumerate(last(first(seen)))
            unused = unique(last(flags[j]) for (status, flags) in seen if status !== :used)
            length(unused) == 1 && any(((_, flags),) -> last(flags[j]) != only(unused), seen) && return i => only(unused)
        end
        nothing
    end
    isused(o, k) = o.status[k] === :used && (flags[k] === nothing || (first(flags[k]) => !last(flags[k])) in o.flags[k])
    pattern(o) = [isused(o, k) for k in 1:n]
    groups = Dict{Vector{Bool}, Vector{Observation}}()
    foreach(o -> push!(get!(() -> Observation[], groups, pattern(o)), o), found)
    ways = sort!(collect(keys(groups)); by=way -> (count(way), reverse(way)))
    # A field is the tag if its value says which slots are used.
    for (j, (i, _)) in enumerate(first(found).tags)
        values = [unique(last(o.tags[j]) for o in groups[way]) for way in ways]
        length(ways) > 1 && all(v -> length(v) == 1, values) && allunique(only.(values)) || continue
        order = sortperm(only.(values); by=x -> x isa Enum ? Integer(x) : x)
        return [Variant([u ? :used : :unset for u in ways[w]], i => only(values[w]), [f === nothing ? nothing : first(f) => !last(f) for f in flags]) for w in order]
    end
    seen = unique([isused(o, k) ? :used : flags[k] === nothing ? o.status[k] : :flag for k in 1:n] for o in found)
    all_ = combinedways(t, [unique([:used; flags[k] === nothing ? Symbol[] : :flag; [way[k] for way in seen]]) for k in 1:n], flags)
    length(all_) > MOST_COMBINATIONS && (UNSEEN[t] = setdiff(all_, seen))
    ways = length(all_) > MOST_COMBINATIONS ? seen : all_
    sort!(ways; by=way -> (count(==(:used), way), reverse(way .=== :used), string(way)))
    [Variant(way, nothing, [f === nothing ? nothing : first(f) => xor(last(f), way[k] === :used) for (k, f) in enumerate(flags)]) for way in ways]
end

const OBSERVED = Dict{Type, Vector{Union{Nothing, Variant}}}()
"""The file that is being imported, for the process that runs its constructors."""
const SOURCE = Ref{Any}(nothing)

"""The ways in which a value of the struct type `t` can use its slots, or `[nothing]` if its type says it all."""
function variants(t)
    needsobjects(t) || return [nothing]
    get!(OBSERVED, t) do
        found = variantsof(t, observations(t))
        found === nothing ? throw(NoView()) : found
    end
end

"""What `observe(t)` finds, from the folder of the import or from a process of its own, because constructors can do
anything."""
function observations(t)
    folder = joinpath(dirname(dirname(SOURCE[].file)), "observed")
    path = joinpath(folder, string(hash(fulltext(t)); base=16))
    if !isfile(path)
        mkpath(folder)
        serialize(path * ".type", t)
        cmd = `$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no --compile=min $(@__DIR__)/import.jl --observe $(SOURCE[].file) $(SOURCE[].original) $path`
        process = run(pipeline(cmd; stdout=devnull, stderr=devnull); wait=false)
        timedwait(() -> process_exited(process), CONSTRUCTORS_LIMIT; pollint=0.05) === :ok || kill(process, Base.SIGKILL)
        wait(process)
        isfile(path) || serialize(path, Set{Observation}())
    end
    deserialize(path)
end

"""Write what `observe` finds about the type in `path.type` to `path`."""
function recordobjects(path)
    t = deserialize(path * ".type")
    observe(t, found -> (serialize(path * ".new", found); mv(path * ".new", path; force=true)))
end
