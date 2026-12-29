#!/usr/bin/env julia
# What Lean's `import_julia "file.jl"` runs:
#
#   import.jl FILE ORIGINAL DIR MODULE   Translate the methods of FILE that can be imported. Writes
#       their world as Lean modules `MODULE.*` and `import.json` (what to import, and what
#       not and why) to DIR.
#   import.jl --samples FILE ORIGINAL DIR   Run the same methods on sample inputs. Writes what Julia
#       returned to `samples.json` in DIR.
#   import.jl --sample FILE ORIGINAL CALL FIRST   Run a method of FILE, given as a call such as
#       `f(::Int8)`, on its sample inputs, from number FIRST on. The form above starts this
#       in a process it can kill.
#   import.jl --trace FILE ORIGINAL CALL   Trace dynamic dispatches on the first sample.
#   import.jl --call FILE ORIGINAL CALL   Print what a call such as `f(1, 2)` does.
#
# FILE holds the snapshot. ORIGINAL is its absolute filename in the user's project.
# As in translate.jl, everything but FILE lives in a module, so FILE is the only code in `Main`.

module J2LImport

# Do not fall back to packages from the user's global environment.
empty!(LOAD_PATH)
append!(LOAD_PATH, ["@", "@stdlib"])
using Random
# The last three forms run often and need no translator.
first(ARGS, 1) in (["--sample"], ["--trace"], ["--call"]) || include("translate.jl")

is_type_wrapper(t) = J2LTranslator.is_type_wrapper(t)

const INTEGERS = (Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64)
const SUPPORTED = (INTEGERS..., Bool, Float32, Float64)

"""A method of FILE to import. `path` is the function's name, with its modules below `Main`."""
struct Importable
    method::Method
    path::Vector{String}
    f::Function
    types::Vector{DataType}
end

struct Refusal
    signature::String
    reason::String
end

const HOST_FACTS = Set((:nthreads, :maxthreadid, :nthreadpools, :ngcthreads, :threadpoolsize,
    :CPU_THREADS, :CPU_NAME, :cpu_info, :free_memory, :total_memory, :uptime, :loadavg,
    :JLOptions, :versioninfo))

"""Check for inputs Lean cannot track. Follow references by name, including aliases
and functions passed as arguments. This does not resolve dispatch or expand macros."""
function checkinputs(syntax, original)
    untracked = Set((
        :include, :include_string, :include_dependency, :evalfile, :parsefile,
        :open, :read, :read!, :readbytes!, :readuntil, :readchomp, :readline, :readlines,
        :eachline, :copyline, :copyuntil, :readdlm, :deserialize, :mmap,
        :readdir, :walkdir, :readlink, :realpath, :ispath, :isfile, :isdir, :islink,
        :stat, :lstat, :filesize, :filemode, :mtime, :ctime, :pwd, :cd, :tempdir,
        :ENV, :ARGS, :PROGRAM_FILE, :LOAD_PATH, :DEPOT_PATH, :getenv, :run, :success,
        :pipeline, :which, :getpid, :gethostname, :hostname, :homedir, :expanduser,
        :username, :getusername, :getlogin, :getpw, :getpwuid, :getpwnam, :getuid, :geteuid,
        :time, :time_ns, :now, :today,
        :rand, :rand!, :randn, :randn!, :randexp, :randexp!, :bitrand, :randstring,
        :randperm, :randperm!, :randcycle, :randcycle!, :randsubseq, :randsubseq!,
        :shuffle, :shuffle!, :uuid1, :uuid4,
    ))
    union!(untracked, HOST_FACTS)
    function name(x)
        Meta.isexpr(x, :.) && last(x.args) isa QuoteNode && return last(x.args).value
        x isa QuoteNode && x.value in HOST_FACTS && return x.value
        x
    end
    roots = [(:__init__, 1)]
    bodies = Dict{Symbol, Vector{Tuple{Symbol, Int}}}()
    body(f) = get!(valtype(bodies), bodies, f)

    # Julia evaluates argument types at definition time, defaults and return types at call time.
    function signature(sig, line, outer, ismacro)
        if Meta.isexpr(sig, :where)
            for bound in Iterators.drop(sig.args, 1)
                bound isa Expr && walk(bound, line, outer)
            end
            return signature(sig.args[1], line, outer, ismacro)
        elseif Meta.isexpr(sig, :(::), 2)
            inner = signature(sig.args[1], line, outer, ismacro)
            walk(sig.args[2], line, inner)
            return inner
        end
        Meta.isexpr(sig, :call) || return outer
        f = name(sig.args[1])
        f isa Symbol || return outer
        inner = body(ismacro ? Symbol("@", f) : f)
        for arg in Iterators.drop(sig.args, 1)
            for a in (Meta.isexpr(arg, :parameters) ? arg.args : (arg,))
                if Meta.isexpr(a, :kw)
                    walk(a.args[2], line, inner)
                    a = a.args[1]
                end
                a isa Expr && walk(a, line, outer)
            end
        end
        inner
    end

    function walk(x, line, refs)
        ref = name(x)
        ref isa Symbol && push!(refs, (ref, line))
        x isa Expr || return
        x.head in (:quote, :export, :public) && return
        if x.head in (:import, :using)
            for item in x.args
                for a in (Meta.isexpr(item, :(:)) ? item.args : (item,))
                    Meta.isexpr(a, :as) && walk(a.args[1], line, body(a.args[2]))
                end
            end
            return
        elseif Base.is_function_def(x) || x.head === :macro
            length(x.args) == 1 && return
            inner = signature(x.args[1], line, refs, x.head === :macro)
            return walk(x.args[2], line, inner)
        elseif x.head === :(=) && x.args[1] isa Symbol && Base.is_function_def(x.args[2])
            return walk(x.args[2], line, body(x.args[1]))
        elseif x.head in (:(=), :kw, :(::)) && length(x.args) == 2 && x.args[1] isa Symbol
            return walk(x.args[2], line, refs)
        end
        # Macros expand even inside the body of a method that is never called.
        for (i, arg) in enumerate(x.args)
            if arg isa LineNumberNode
                line = arg.line
            else
                walk(arg, line, x.head === :macrocall && i == 1 ? roots : refs)
            end
        end
    end
    walk(syntax, 1, roots)
    # Each body is checked once, even when its calls lead back to it.
    for (ref, line) in roots
        ref in untracked && fail("$(basename(original)):$line: `import_julia` cannot track `$ref` while loading the file")
        append!(roots, pop!(bodies, ref, ()))
    end
end

"""Load the snapshot into `Main` with the same source location as `include(original)`."""
function load(file, original)
    text = read(file, String)
    syntax = Meta.parseall(text; filename=original)
    checkinputs(syntax, original)
    included = String[]
    push!(Base.include_callbacks, (m, path) -> Base.moduleroot(m) === Main && push!(included, path))
    project = Base.active_project()
    if dirname(project) != Sys.STDLIB
        manifest = joinpath(dirname(project), "Manifest.toml")
        Base.project_file_manifest_path(project) == manifest ||
            fail("Julia must use the manifest declared in Lake: $manifest")
    end
    redirect_stdout(devnull) do
        task_local_storage(:SOURCE_PATH, original) do
            Base.include_string(Main, text, original)
        end
    end
    isempty(included) || fail("$(basename(original)) includes $(join(unique(basename.(included)), ", ")). " *
        "`import_julia` reads one file: put the code in $(basename(original))")
    Base.invokelatest(loadviews, file)
    (; file, original, syntax)
end

struct Failure <: Exception
    message::String
end
fail(message) = throw(Failure(message))

include("views.jl")

"""The name of `f` as Julia code in `Main` writes it, split at the dots."""
function functionpath(f)
    name = nameof(f)
    isdefined(Main, name) && getglobal(Main, name) === f && return [string(name)]
    [string.(filter(!=(:Main), fullname(parentmodule(f))))...; string(name)]
end

"""The function named by `path` as Julia code: `f`, `Base.:+`, `var"end"`."""
function code(path)
    word(s) = Meta.parse(s; raise=false) === Symbol(s) ? s : "var" * repr(s)
    name = last(path)
    Base.isoperator(Symbol(name)) || return join(word.(path), ".")
    length(path) == 1 ? name : join(word.(path[1:end-1]), ".") * ".:" * name
end

"""The global constant of the file's modules that holds the anonymous function `f`."""
function boundname(f, mods)
    for m in mods, name in names(m; all=true)
        startswith(string(name), "#") && continue
        isdefined(m, name) && getglobal(m, name) === f && return string(name)
    end
    nothing
end

argtypes(m) = Any[p for p in Base.unwrap_unionall(m.sig).parameters[2:end]]
signature(name, types) = "$name($(join(("::$t" for t in types), ", ")))"

# Qualified names are lowered to getproperty calls with a quoted field name.
function hostread(x)
    if x isa GlobalRef
        x.name in HOST_FACTS && return x.name
        part = Base.lookup_binding_partition(Base.get_world_counter(), x)
        if part !== nothing && part.restriction isa Core.Binding
            name = part.restriction.globalref.name
            name in HOST_FACTS && return name
        end
    elseif x isa QuoteNode
        x.value in HOST_FACTS && return x.value
    elseif x isa Expr
        for arg in x.args
            name = hostread(arg)
            name === nothing || return name
        end
    end
    nothing
end

function checkhost(src)
    for st in src.code
        name = hostread(st)
        name === nothing || error("it reads `$name`, which depends on the machine or the Julia session")
    end
end

"""The methods FILE defines, in the order of the file: to import, or refused with a reason.
Constructors that Julia adds for a `struct` and the bodies of closures are neither."""
function choose(source)
    worlds = J2LTranslator.entry_worlds()
    methods = [m for m in J2LTranslator.session_methods() if string(m.file) == source.original && worlds[m][2] == typemax(UInt)]
    sort!(methods; by=m -> m.line)
    structs = structlines(source.syntax)
    mods = unique!([m.module for m in methods])
    chosen, refused = Importable[], Refusal[]
    for m in methods
        F = Base.unwrap_unionall(m.sig).parameters[1]
        types = argtypes(m)
        if is_type_wrapper(F) || F isa UnionAll || !(F isa DataType) || F === Type
            head = is_type_wrapper(F) ? J2LTranslator.constructor_head(J2LTranslator.wrapped_type(F)) : nothing
            head !== nothing && m.line in get(structs, string(head.name), Int[]) && continue
            push!(refused, Refusal(signature(string(m.name), types), "it is a constructor"))
        elseif F === typeof(Core.kwcall)
            f = types[2]
            name = f isa DataType && Base.issingletontype(f) ? code(functionpath(f.instance)) : string(m.name)
            startswith(name, "#") && continue
            push!(refused, Refusal("$name($(join(("::$t" for t in types[3:end]), ", ")); ...)",
                "it takes keyword arguments"))
        elseif !(F <: Function && Base.issingletontype(F))
            F <: Function && startswith(string(nameof(F)), "#") && continue
            push!(refused, Refusal("(::$F)($(join(("::$t" for t in types), ", ")))", "it is a callable object, not a function"))
        elseif startswith(string(nameof(F.instance)), "#")
            name = boundname(F.instance, mods)
            name === nothing && continue
            push!(refused, Refusal(signature(name, types), "it is an anonymous function. Write `$name(...) = ...` instead"))
        else
            path = functionpath(F.instance)
            name = code(path)
            unsupported = [t for t in types if !(t in SUPPORTED || haskey(VIEWS, t))]
            if startswith(string(nameof(F.instance)), "@")
                push!(refused, Refusal(name, "it is a macro"))
            elseif m.isva
                push!(refused, Refusal(signature(name, types), "it takes any number of arguments"))
            elseif !isempty(unsupported)
                t = first(unsupported)
                reason = if canview(t)
                    "missing view for `$t`. Import a module defining `julia_view Tree for \"$t\" where ...`"
                else
                    "arguments of type `$t` are not supported, only Int8 to Int64, UInt8 to UInt64, Bool, Float32, Float64 and types with a julia_view"
                end
                push!(refused, Refusal(signature(name, types), reason))
            else
                push!(chosen, Importable(m, path, F.instance, types))
            end
        end
    end
    chosen, refused
end

"""Julia gives generated constructors the first line of the struct body."""
function structlines(syntax)
    lines = Dict{String, Vector{Int}}()
    function walk(x)
        x isa Expr || return
        if x.head === :struct
            name = x.args[2]
            while name isa Expr
                name = name.args[1]
            end
            body = x.args[3].args
            if length(body) == 1 || !Base.is_function_def(body[2])
                push!(get!(lines, string(name), Int[]), body[1].line)
            end
        end
        foreach(walk, x.args)
    end
    walk(syntax)
    lines
end

# Sample inputs. The same method always gets the same ones.

edges(::Type{Bool}) = [false, true]
edges(t::Type{<:Signed}) = t[typemin(t), typemin(t) + 1, -1, 0, 1, 2, typemax(t) - 1, typemax(t)]
edges(t::Type{<:Unsigned}) = t[0, 1, 2, typemax(t) >> 1, (typemax(t) >> 1) + 1, typemax(t) - 1, typemax(t)]
function edges(t::Type{<:AbstractFloat})
    tiny = nextfloat(zero(t))
    nan = t(NaN)
    payload = reinterpret(t, reinterpret(uinttype(t), nan) + one(uinttype(t)))
    t[0, -zero(t), nan, -nan, payload, Inf, -Inf, -1, 1, 2, -2, floatmax(t), -floatmax(t),
      tiny, -tiny, floatmin(t), -floatmin(t), prevfloat(one(t)), nextfloat(one(t))]
end

uinttype(::Type{Float64}) = UInt64
uinttype(::Type{Float32}) = UInt32

random(rng, t::Type{<:AbstractFloat}) = reinterpret(t, rand(rng, uinttype(t)))

# Julia's isequal identifies NaNs. Keep every distinct argument bit pattern.
samplekey(x) = x
samplekey(x::AbstractFloat) = reinterpret(uinttype(typeof(x)), x)

"""A random number whose size is random too, so that small ones are common."""
random(rng, ::Type{Bool}) = rand(rng, Bool)
function random(rng, t)
    x = rand(rng, unsigned(t)) >>> rand(rng, 0:8sizeof(t)-1)
    t <: Signed && rand(rng, Bool) ? -(x % t) : x % t
end

"""Inputs for a method in three groups: small ones, random ones from small to large, and
combinations of extreme ones."""
function samples(types)
    isempty(types) && return [[()]]
    any(t -> haskey(VIEWS, t), types) && return treesamples(types)
    rng = Xoshiro(1)
    small = [Tuple(t === Bool ? rand(rng, Bool) : t(rand(rng, 0:12)) for t in types) for _ in 1:24]
    others = [Tuple(random(rng, t) for t in types) for _ in 1:80]
    sort!(others; by=args -> maximum(abs ∘ big, args))
    extremes = map(edges, types)
    corners = if length(types) <= 2
        vec(collect(Iterators.product(extremes...)))
    else
        # Cover every floating-point edge in each position before drawing with replacement.
        for xs in extremes
            eltype(xs) <: AbstractFloat && shuffle!(rng, xs)
        end
        [Tuple(eltype(xs) <: AbstractFloat && i <= length(xs) ? xs[i] : rand(rng, xs)
               for xs in extremes) for i in 1:64]
    end
    seen = Set{Tuple}()
    [filter!(args -> !in!(map(samplekey, args), seen), group) for group in (small, others, corners)]
end

errorname(e) = (t = typeof(e); "$(parentmodule(t)).$(nameof(t))")

argument(x) = string(x)
argument(x::AbstractFloat) = string(reinterpret(uinttype(typeof(x)), x))

# Compare results by bits, except that arithmetic may choose a different NaN sign or payload.
resulttext(x) = string(x)
function resulttext(x::AbstractFloat)
    isnan(x) && return string(x isa Float32 ? "NaN32:" : "NaN:", argument(x))
    "reinterpret($(typeof(x)), $(uinttype(typeof(x)))($(argument(x))))"
end

"""What `f(args...)` does, as text, and the nanoseconds it took."""
function outcome(f, args)
    started = time_ns()
    result = try
        x = f(args...)
        x isa Union{SUPPORTED...} ? resulttext(x) : "a $(typeof(x))"
    catch e
        "throws " * errorname(e)
    end
    result, time_ns() - started
end

"""Calls that take longer than this are not compared: Lean would need too long to repeat them."""
const LONGEST = 20_000

function runsamples(f, types, first, out)
    # Compile everything before the clock starts.
    precompile(f, Tuple(types))
    precompile(outcome, (typeof(f), Tuple{types...}))
    inputs = reduce(vcat, samples(types))
    for i in first:lastindex(inputs)
        args = map(input, inputs[i])
        if i == first
            # Compile the package's constructors before starting the per-call timeout.
            println(out, 0, '\t', last(outcome(+, (1, 1))), '\t', "ready")
            flush(out)
        end
        result, ns = outcome(f, args)
        if ns > LONGEST # compilation, garbage collection, or really a long call
            result, ns = outcome(f, map(input, inputs[i]))
        end
        println(out, i, '\t', ns, '\t', result)
        flush(out)
    end
end

"""Run one sample group at a time. Kill a call after `limit` seconds and skip the
remaining calls in the group after `patience` timeouts."""
function samplepass(source, call, ends, flags; limit=1.0, patience=(3, 2, 2))
    results = Dict{Int, Tuple{String, UInt64}}()
    next = 1
    killed = zeros(Int, length(ends))
    while next <= last(ends)
        cmd = `$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no $flags $(@__FILE__) --sample $(source.file) $(source.original) $call $next`
        process = open(pipeline(cmd; stderr=devnull))
        lines = Channel{String}(Inf)
        reader = @async (foreach(l -> put!(lines, l), eachline(process)); close(lines))
        waiting = 60.0
        while true
            if timedwait(() -> isready(lines) || !isopen(lines), waiting; pollint=0.002) !== :ok
                kill(process, Base.SIGKILL)
                group = findfirst(>=(next), ends)
                killed[group] += 1
                next = killed[group] < patience[group] ? next + 1 : ends[group] + 1
                break
            end
            isready(lines) || (next = last(ends) + 1; break)
            line = take!(lines)
            waiting = limit
            i, ns, result = split(line, '\t'; limit=3)
            i == "0" && continue
            i == "error" && fail(result)
            next = parse(Int, i) + 1
            results[next-1] = (result, parse(UInt64, ns))
        end
        wait(reader)
    end
    results
end

function sampled(source, call, types, timed)
    groups = samples(types)
    inputs = reduce(vcat, groups)
    ends = cumsum(length.(groups))
    actual = samplepass(source, call, ends, ``)
    # An optimized loop can run in constant time. Bound Lean's loop by the unoptimized timing.
    clock = timed ? samplepass(source, call, ends, `-O0`) : actual
    samples_out = NamedTuple[]
    for i in eachindex(inputs)
        haskey(actual, i) && haskey(clock, i) || continue
        result, _ = actual[i]
        other, ns = clock[i]
        if result != other
            reason = "Julia gives different results with default optimization and -O0 on sample $i: $result and $other"
            return (; signature=call, samples=NamedTuple[], reason)
        end
        ns <= 50LONGEST && push!(samples_out, (; arguments=[argument(x) for x in inputs[i]], result, nanoseconds=ns))
    end
    (; signature=call, samples=samples_out, reason="")
end

json(x::AbstractString) = "\"" * escape_string(x) * "\""
json(x::Integer) = string(x)
json(xs::Union{AbstractVector, Tuple}) = "[" * join((json(x) for x in xs), ", ") * "]"
json(x::NamedTuple) = "{" * join(("\"$k\": " * json(v) for (k, v) in pairs(x)), ", ") * "}"

"""The most methods a call may reach."""
const LARGEST_CLOSURE = 2000

function tracecall(f, types)
    args = map(input, first(first(samples(types))))
    # With --compile=min, @trace_dispatch can miss interpreted calls. Delimit the
    # command-line trace so package loading and sample construction stay out.
    println(stderr, "begin sample")
    flush(stderr)
    try
        f(args...)
    catch e
        # A call that throws can still reveal missing method bodies.
        e isa InterruptException && rethrow()
    finally
        println(stderr, "end sample")
        flush(stderr)
    end
end

"""Inference can omit even a call to `convert` in a package constructor. As in observe.jl,
only use the trace to find more bodies to export. A missing body is still a gap in Lean."""
function observed_instances(source, c, world)
    dirname(Base.active_project()) == Sys.STDLIB && return Core.MethodInstance[]
    call = signature(code(c.path), c.types)
    cmd = `$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no --compile=min --trace-dispatch=stderr $(@__FILE__) --trace $(source.file) $(source.original) $call`
    mktemp() do _, io
        child = run(pipeline(cmd; stdout=devnull, stderr=io); wait=false)
        if timedwait(() -> process_exited(child), 10.0; pollint=0.01) !== :ok
            kill(child, Base.SIGKILL)
            wait(child)
            return Core.MethodInstance[]
        end
        seekstart(io)
        success(child) || fail("could not trace $call: $(readline(io))")
        lines = eachline(io)
        for line in lines
            line == "begin sample" && break
        end
        first(J2LTranslator.dispatched_instances(Iterators.takewhile(!=("end sample"), lines), world))
    end
end

"""Compile independent type declarations together. Each `tyN` refers only to
earlier declarations. Keep the deep tail in order in the original module."""
function parallel_types(target, lines)
    size = 400
    length(lines) > 2size || return
    levels = Int[]
    for line in lines
        level = 1
        for m in eachmatch(r"\bty(\d+)\b", line)
            i = parse(Int, m[1]) + 1
            i <= length(levels) && (level = max(level, levels[i] + 1))
        end
        push!(levels, level)
    end
    imports = ["Julia2Lean.Syntax"]
    for level in 1:maximum(levels)
        if count(>=(level), levels) <= 2size
            J2LTranslator.emitfile(target, "Types001", imports, lines[levels .>= level])
            return
        end
        imports = J2LTranslator.emitchunks(target, "Types$(level)_", lines[levels .== level];
                                           imports, size, chain=false)
    end
    J2LTranslator.emitfile(target, "Types001", imports, String[])
end

function translate(source, dir, modules)
    # Running constructors in a tracing child would warm Julia's dispatch cache
    # and hide conversions used by the sample itself.
    foreach(checknode, values(VIEWS))
    chosen, refused = choose(source)
    world = Base.get_world_counter()
    imports, entries = Importable[], Type[]
    seeds = Core.MethodInstance[]
    timing = Dict{String, Bool}()
    traces = asyncmap(chosen; ntasks=min(4, Sys.CPU_THREADS)) do c
        try
            observed_instances(source, c, world)
        catch e
            e isa InterruptException && rethrow()
            e
        end
    end
    for (c, observed) in zip(chosen, traces)
        entry = Tuple{typeof(c.f), c.types...}
        try
            !Base.hasgenerator(c.method) && checkhost(Base.uncompressed_ast(c.method))
            observed isa Exception && throw(observed)
            candidate = J2LTranslator.inferred_closure([entry], Method[], observed, world, LARGEST_CLOSURE; importing=true)
            loop = false
            for mi in candidate.work
                mi.def.name in HOST_FACTS && error("it calls `$(mi.def.name)`, which depends on the machine or the Julia session")
                src = J2LTranslator.import_source(mi, world)
                src === nothing && continue
                checkhost(src)
                loop |= any(enumerate(src.code)) do (i, st)
                    (st isa Core.GotoNode && st.label <= i) || (st isa Core.GotoIfNot && st.dest <= i)
                end
            end
            timing[signature(code(c.path), c.types)] = loop && !any(t -> haskey(VIEWS, t), c.types)
            append!(seeds, intersect(observed, candidate.work))
        catch e
            push!(refused, Refusal(signature(code(c.path), c.types), "it reaches code that cannot be translated: $(first(split(sprint(showerror, e), '\n')))"))
            continue
        end
        push!(imports, c)
        push!(entries, entry)
    end
    methods = NamedTuple[]
    layouts = NamedTuple[]
    if !isempty(imports)
        closure = J2LTranslator.inferred_closure(entries, Method[], seeds, world, 10LARGEST_CLOSURE)
        functions = String[]
        function recorded(e)
            used = unique(t for c in imports for t in c.types if haskey(VIEWS, t))
            append!(layouts, layout(e, t) for t in used)
            ("functions", append!(functions, J2LTranslator.value(e, c.f) for c in imports), "Val")
        end
        target = J2LTranslator.Target(dir, modules, modules, false)
        exported = J2LTranslator.export_world(target, J2LTranslator.session_methods(), closure, world, recorded)
        parallel_types(target, exported.e.typedefs)
        count = Dict{Vector{String}, Int}()
        foreach(c -> count[c.path] = get(count, c.path, 0) + 1, chosen)
        for (c, f) in zip(imports, functions)
            several = count[c.path] > 1
            suffix = isempty(c.types) ? "NoArguments" : join((haskey(VIEWS, t) ? VIEWS[t].name : string(t) for t in c.types), "_")
            argnames = [startswith(string(n), "#") || !Base.isidentifier(n) ? "x$i" : string(n)
                        for (i, n) in enumerate(Base.method_argnames(c.method)[2:end])]
            allunique(argnames) || (argnames = ["x$i" for i in eachindex(argnames)])
            push!(methods, (; name=several ? [c.path; suffix] : c.path, call=code(c.path), f,
                signature=signature(code(c.path), c.types), line=c.method.line,
                arguments=[(; name=n, type=leanarg(t)) for (n, t) in zip(argnames, c.types)]))
        end
    end
    open(joinpath(dir, "sampling.toml"), "w") do io
        TOML.print(io, timing)
    end
    open(joinpath(dir, "layouts.json"), "w") do io
        println(io, json(layouts))
    end
    open(joinpath(dir, "import.json"), "w") do io
        println(io, json((; methods, refused=[(; signature=r.signature, reason=r.reason) for r in refused],
            cores=min(Sys.CPU_THREADS, something(tryparse(Int, get(ENV, "LEAN_NUM_THREADS", "")), Sys.CPU_THREADS)),
            memory=Sys.total_memory() ÷ 2^30)))
    end
end

"""Write `samples.json`: for each method of `source` that may be imported, what Julia returned."""
function sampleall(source, dir)
    chosen, _ = choose(source)
    timing = TOML.parsefile(joinpath(dir, "sampling.toml"))
    calls = [(signature(code(c.path), c.types), c.types) for c in chosen]
    filter!(p -> haskey(timing, first(p)), calls)
    results = asyncmap(calls; ntasks=Sys.CPU_THREADS) do (call, types)
        sampled(source, call, types, timing[call])
    end
    open(joinpath(dir, "samples.json"), "w") do io
        println(io, json(results))
    end
end

"""The message for an error in the user's file, without this script's stack trace."""
function explain(e)
    e isa LoadError && return "$(e.file):$(e.line): $(explain(e.error))"
    message = e isa Failure ? e.message : sprint(showerror, e)
    if e isa ArgumentError && startswith(message, "ArgumentError: Package ")
        message = first(split(message, '\n')) * "\nJulia project: $(Base.active_project())"
    end
    message
end

function main(args)
    VERSION == v"1.13.3" || fail("`import_julia` needs Julia 1.13.3, and this is Julia $VERSION")
    if (length(args) == 5 && args[1] == "--sample") || (length(args) == 4 && args[1] == "--trace")
        load(args[2], args[3])
        out = stdout
        redirect_stdout(devnull)
        call = Meta.parse(args[4])
        f, types... = Core.eval.(Ref(Main), [x isa Expr && x.head === :(::) ? x.args[1] : x for x in call.args])
        args[1] == "--trace" && return Base.invokelatest(tracecall, f, types)
        try
            Base.invokelatest(runsamples, f, types, parse(Int, args[5]), out)
        catch e
            e isa Failure || rethrow()
            println(out, "error\t0\t", e.message)
        end
    elseif length(args) == 4 && args[1] == "--samples"
        Base.invokelatest(sampleall, load(args[2], args[3]), args[4])
    elseif length(args) == 4 && args[1] == "--call"
        load(args[2], args[3])
        result = redirect_stdout(devnull) do
            f, inputs... = Core.eval.(Ref(Main), Meta.parse(args[4]).args)
            first(Base.invokelatest(outcome, f, inputs))
        end
        println(result)
    elseif length(args) == 4
        Base.invokelatest(translate, load(args[1], args[2]), args[3], args[4])
    else
        fail("usage: import.jl FILE ORIGINAL DIR MODULE")
    end
end

end

try
    J2LImport.main(ARGS)
catch e
    println(stderr, J2LImport.explain(e))
    exit(1)
end
