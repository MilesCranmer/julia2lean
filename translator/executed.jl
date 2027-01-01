# Julia does not fix the result of some code: a floating-point `@simd` loop, an out-of-range
# conversion to an integer, a fact about the machine. A method that runs such code for some input is
# refused. Inference finds more code than runs, such as printing and warnings, and cannot tell what a call
# with unknown argument types runs. The proof of the method decides: it goes through every state of the
# interpreter on every path, and `Executed.lean` lists the statements and argument types it has.

include("host.jl")

"""The builtins whose last argument says whether they check the index."""
const CHECKED_BUILTINS = (Core.memoryrefnew, Core.memoryrefget, Core.memoryrefset!, Core.memoryref_isassigned,
    Core.memoryrefswap!, Core.memoryrefreplace!, Core.memoryrefmodify!, Core.memoryrefsetonce!, Core.getfield)

"""What a call does that can only return or throw."""
const CHECK_ONLY = Core.Compiler.IR_FLAG_EFFECT_FREE | Core.Compiler.IR_FLAG_TERMINATES

"""Does more than an error depend on the statement `i` of `src`, which says whether to check bounds? Julia skips
`@boundscheck` code in a call inside `@inbounds` if it inlines the call. `typed` is `src` after inference."""
function decides_result(src, typed, i)
    code = src.code
    Meta.isexpr(code[i], :boundscheck) || return true
    typed !== nothing && length(typed.code) == length(code) || return true
    mentions(x, y) = x == y || x isa Expr && any(a -> mentions(a, y), x.args) ||
        x isa Core.ReturnNode && isdefined(x, :val) && mentions(x.val, y) || x isa Core.GotoIfNot && mentions(x.cond, y)
    for (j, use) in enumerate(code)
        mentions(use, Core.SSAValue(i)) || continue
        if use isa Core.GotoIfNot
            inside = j+1:use.dest-1
            for k in inside
                st = code[k]
                st isa Core.ReturnNode && isdefined(st, :val) && return true
                # A loop may not end.
                target = st isa Core.GotoNode ? st.label : st isa Core.GotoIfNot ? st.dest : use.dest
                k < target <= use.dest || return true
                Meta.isexpr(st, :(=)) && any(l -> !(l in inside) && mentions(code[l], st.args[1]), eachindex(code)) && return true
                st isa Expr && !(typed.code[k] isa Core.Const) && typed.ssaflags[k] & CHECK_ONLY != CHECK_ONLY && return true
            end
        else
            call = Meta.isexpr(use, :(=)) ? use.args[2] : use
            Meta.isexpr(call, :call) && length(call.args) >= 4 && call.args[end] == Core.SSAValue(i) || return true
            any(a -> mentions(a, Core.SSAValue(i)), call.args[1:end-1]) && return true
            f = call.args[1]
            f isa Core.SSAValue && (f = code[f.id])
            f isa GlobalRef && isdefined(f.mod, f.name) && (f = getglobal(f.mod, f.name))
            any(g -> f === g, CHECKED_BUILTINS) || return true
        end
    end
    false
end

"""Why a call of `mi` that runs the statements `ran` of its lowered code `src` can depend on more than
its arguments, or `nothing`."""
function suspect_reason(mi, interp, src, ran=nothing)
    mi.def.name in HOST_FACTS && return "it calls `$(mi.def.name)`, which depends on the machine or the Julia session"
    src === nothing && return nothing
    statements = something(ran, eachindex(src.code))
    for i in statements
        name = hostread(src.code[i])
        name === nothing || return "it reads `$name`, which depends on the machine or the Julia session"
    end
    reason = simd_reason(mi, interp, src, statements)
    reason === nothing || return reason
    typed = Core.Compiler.typeinf_code(interp, mi, false)
    for i in statements
        st = src.code[i]
        Meta.isexpr(Meta.isexpr(st, :(=)) ? st.args[2] : st, :boundscheck) && decides_result(src, typed, i) &&
            return "what $(mi.def.name) does depends on whether Julia checks bounds there. Use `@boundscheck` only to throw an error"
    end
    typed === nothing && return nothing
    # Inference keeps the numbers of the statements. If it ever does not, look at all of them.
    truncation_reason(mi, typed, interp, length(typed.code) == length(src.code) ? statements : eachindex(typed.code))
end

"""How another Julia process that loads the same file finds the type name `tn`: its module and its
name, and for the type of a function also the function's name."""
typekey(tn) = [string.(fullname(tn.module))..., string(tn.name), string(tn.singletonname)]

"""The module with the full name `path`, or `nothing`."""
function find_module(path)
    roots = [m for m in (Main, Core, Base.loaded_modules_array()...) if fullname(m) == (Symbol(first(path)),)]
    unique!(roots)
    length(roots) == 1 || return nothing
    mod = only(roots)
    for part in Symbol.(path[2:end])
        isdefined(mod, part) || return nothing
        mod = getglobal(mod, part)
        mod isa Module || return nothing
    end
    mod
end

function find_type_name(key)
    path..., name, singleton = key
    name, singleton = Symbol(name), Symbol(singleton)
    mod = find_module(path)
    mod === nothing && return nothing
    for s in (name, singleton)
        isdefined(mod, s) || continue
        x = getglobal(mod, s)
        t = Base.unwrap_unionall(x isa Type ? x : typeof(x))
        t isa DataType && t.name.name === name && t.name.module === mod && return t.name
    end
    nothing
end

struct UnknownType <: Exception end

"""Reads the types and values that `Executed.lean` writes. `names`, `symbols` and `modules` are those of the exported world."""
struct TypeReader
    names::Vector{Any}
    symbols::Vector{String}
    modules::Vector{Any}
    variables::Dict{Int, TypeVar}
end

function (r::TypeReader)(x)
    x === :unknown && throw(UnknownType())
    x isa Expr || return x
    f, args... = x.args
    if f === :type
        tn = find_type_name(r.names[args[1]+1])
        tn === nothing && throw(UnknownType())
        ps = map(r, args[2:end])
        tn === Tuple.name && return Tuple{ps...}
        return isempty(ps) ? tn.wrapper : Core.apply_type(tn.wrapper, ps...)
    elseif f === :union
        return Union{map(r, args)...}
    elseif f === :forall
        id, name, lower, upper, body = args
        v = r.variables[id] = TypeVar(Symbol(r.symbols[name+1]), r(lower), r(upper))
        return UnionAll(v, r(body))
    elseif f === :variable
        return get(() -> throw(UnknownType()), r.variables, args[1])
    elseif f === :vararg
        return Core.apply_type(Vararg, map(r, args)...)
    elseif f === :typeof
        name = Symbol(args[1])
        return typeof(getglobal(isdefined(Core, name) ? Core : Core.Intrinsics, name))
    elseif f === :symbol
        return Symbol(r.symbols[args[1]+1])
    elseif f === :bits
        t, width, bits = r(args[1]), args[2], args[3]
        # Julia parses a number of 2^63 or more as a macro call on its digits.
        bits isa Expr && (bits = parse(BigInt, last(bits.args)))
        return Base.bitcast(t, bits % Dict(8 => UInt8, 16 => UInt16, 32 => UInt32, 64 => UInt64, 128 => UInt128)[width])
    elseif f === :value
        t, fields... = map(r, args)
        return ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), t, collect(Any, fields), length(fields))
    elseif f === :module_
        mod = find_module(r.modules[args[1]+1])
        return mod === nothing ? throw(UnknownType()) : mod
    end
    error("not a type: $x")
end

"""The specialization of `m` for the argument types `T`, a tuple type that starts with the function's."""
function specialization(m, T)
    signature, parameters = ccall(:jl_type_intersection_with_env, Any, (Any, Any), T, m.sig)::Core.SimpleVector
    signature === Union{} ? nothing : Core.Compiler.specialize_method(m, signature, parameters)
end

"""Read a line of `Executed.lean`: the method, the types of its arguments and the statements that ran.
A line without statements is about a call, where a vararg method gets its arguments one by one.
Gives the specializations it can be about. `reached()` has the ones that inference finds, for a value
whose type the proof leaves open."""
function read_executed(line, methods, reader, reached)
    name, ran, types = split(line, '\t')
    candidates = get(methods, name, Method[])
    isempty(candidates) && error("the proof runs an unknown method: $name")
    empty!(reader.variables)
    known = map(Meta.parse(types).args) do t
        try
            reader(t)
        catch e
            e isa UnknownType || rethrow()
            nothing
        end
    end
    instances = Core.MethodInstance[]
    for m in candidates
        ts = copy(known)
        if m.isva && ran != "" && last(ts) !== nothing
            append!(ts, fieldtypes(pop!(ts)))
        end
        if isempty(ts)
            push!(instances, specialization(m, m.sig))
        elseif any(isnothing, ts)
            fits(mi) = mi.def === m && all(zip(ts, Base.unwrap_unionall(mi.specTypes).parameters)) do (t, p)
                t === nothing || !(p isa Type) || typeintersect(t, p) !== Union{}
            end
            found = filter(fits, reached())
            append!(instances, isempty(found) ? [specialization(m, m.sig)] : found)
        else
            mi = specialization(m, Tuple{ts...})
            mi === nothing || push!(instances, mi)
        end
    end
    isempty(instances) && error("no method fits the call that the proof runs: $line")
    instances, parse.(Int, split(ran, ','; keepempty=false))
end

"""Does Julia run the method for a call, with the static parameters, that a line `choice` or `invoke` of
`Executed.lean` says? `invoke` finds the method by a signature and its parameters by the arguments."""
function confirms_choice(line, methods, reader, world)
    _, name, types, rest... = split(line, '\t')
    empty!(reader.variables)
    # Code that builds a quantified type passes types with a free variable around.
    for id in eachmatch(r"variable\((\d+)\)", types)
        reader.variables[parse(Int, id[1])] = TypeVar(:T)
    end
    found = Base._which(Tuple{map(reader, Meta.parse(types).args)...}; world, raise=false)
    found !== nothing && found.method in get(methods, name, Method[]) || return false
    parameters = found.sparams
    if length(rest) == 2
        arguments = Tuple{map(reader, Meta.parse(rest[1]).args)...}
        parameters = (ccall(:jl_type_intersection_with_env, Any, (Any, Any), arguments, found.method.sig)::Core.SimpleVector)[2]
    end
    chosen = Meta.parse(rest[end]).args
    length(chosen) == length(parameters) && all(zip(chosen, parameters)) do (x, y)
        (x === :undefined || y isa TypeVar) && return x === :undefined && y isa TypeVar
        reader(x) === y
    end
end

"""Does Julia give the answer to a question about types that a line `subtype`, `isa` or `same` of `Executed.lean` says?"""
function confirms_answer(line, reader)
    question, a, b, answer = split(line, '\t')
    empty!(reader.variables)
    x, y = reader(Meta.parse(a)), reader(Meta.parse(b))
    (question == "isa" ? isa(x, y) : question == "same" ? x === y : x <: y) == (answer == "true")
end

"""Why the calls in `lines`, written by `Executed.lean`, depend on more than their arguments, or `nothing`."""
function executed_reason(lines, methods, reader, reached, world)
    interp = Core.Compiler.NativeInterpreter(world)
    for line in lines
        if any(startswith(line, "$question\t") for question in ("subtype", "isa", "same"))
            confirmed = try
                confirms_answer(line, reader)
            catch e
                e isa UnknownType || rethrow()
                # A type that no Julia code can name.
                true
            end
            confirmed && continue
            return "Julia and julia2lean disagree about a type relation. Please report this"
        end
        startswith(line, "unconfirmed\t") && return "it calls `$(split(line, '\t')[2])` in a way that is not supported"
        if startswith(line, "choice\t") || startswith(line, "invoke\t")
            confirmed = try
                confirms_choice(line, methods, reader, world)
            catch e
                e isa UnknownType || rethrow()
                false
            end
            confirmed && continue
            return "for a call of $(split(line, '\t')[2]), Julia chooses another method or other type parameters than julia2lean. Please report this"
        end
        instances, ran = read_executed(line, methods, reader, reached)
        for mi in instances
            src = import_source(mi, world)
            reason = suspect_reason(mi, interp, src, src === nothing ? nothing : filter(<=(length(src.code)), ran))
            reason === nothing || return reason
        end
    end
    nothing
end
