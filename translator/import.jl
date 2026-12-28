#!/usr/bin/env julia
# What Lean's `import_julia "file.jl"` runs, in four ways:
#
#   import.jl FILE ORIGINAL DIR MODULE   Translate the methods of FILE that can be imported. Writes
#       their world as Lean modules `MODULE.*` and `import.json` (what to import, and what
#       not and why) to DIR.
#   import.jl --samples FILE ORIGINAL DIR   Run the same methods on sample inputs. Writes what Julia
#       returned to `samples.json` in DIR.
#   import.jl --sample FILE ORIGINAL CALL FIRST   Run a method of FILE, given as a call such as
#       `f(::Int8)`, on its sample inputs, from number FIRST on. The form above starts this
#       in a process it can kill.
#   import.jl --call FILE ORIGINAL CALL   Print what a call such as `f(1, 2)` does.
#
# FILE holds the snapshot. ORIGINAL is its absolute filename in the user's project.
# As in translate.jl, everything but FILE lives in a module, so FILE is the only code in `Main`.

module J2LImport

using Random
# The last two forms run often and need no translator.
first(ARGS, 1) in (["--sample"], ["--call"]) || include("translate.jl")

is_type_wrapper(t) = J2LTranslator.is_type_wrapper(t)

const INTEGERS = (Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64)
const SUPPORTED = (INTEGERS..., Bool)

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
    name(x) = Meta.isexpr(x, :.) && last(x.args) isa QuoteNode ? last(x.args).value : x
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
    push!(Base.include_callbacks, (_, path) -> push!(included, path))
    before = Set(keys(Base.loaded_modules))
    redirect_stdout(devnull) do
        task_local_storage(:SOURCE_PATH, original) do
            Base.include_string(Main, text, original)
        end
    end
    isempty(included) || fail("$(basename(original)) includes $(join(unique(basename.(included)), ", ")). " *
        "`import_julia` reads one file: put the code in $(basename(original))")
    stdlib = realpath(Sys.STDLIB)
    packages = [id.name for (id, m) in Base.loaded_modules if !(id in before) && !startswith(something(pathof(m), stdlib), stdlib)]
    isempty(packages) || fail("$(basename(original)) uses the package $(join(sort(packages), ", ")). " *
        "`import_julia` supports only Base and the standard library")
    (; file, original, syntax)
end

struct Failure <: Exception
    message::String
end
fail(message) = throw(Failure(message))

"""The name of `f` as Julia code in `Main` writes it, split at the dots."""
function functionpath(f)
    name = nameof(f)
    isdefined(Main, name) && getglobal(Main, name) === f && return [string(name)]
    [string.(filter(!=(:Main), fullname(parentmodule(f)))); string(name)]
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
            unsupported = [t for t in types if !(t in SUPPORTED)]
            if startswith(string(nameof(F.instance)), "@")
                push!(refused, Refusal(name, "it is a macro"))
            elseif m.isva
                push!(refused, Refusal(signature(name, types), "it takes any number of arguments"))
            elseif !isempty(unsupported)
                push!(refused, Refusal(signature(name, types), "arguments of type `$(first(unsupported))` are not supported, " *
                    "only Int8 to Int64, UInt8 to UInt64 and Bool"))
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
    rng = Xoshiro(1)
    small = [Tuple(t === Bool ? rand(rng, Bool) : t(rand(rng, 0:12)) for t in types) for _ in 1:24]
    others = [Tuple(random(rng, t) for t in types) for _ in 1:80]
    sort!(others; by=args -> maximum(abs ∘ big, args))
    corners = length(types) <= 2 ? vec(collect(Iterators.product(map(edges, types)...))) :
        [Tuple(rand(rng, edges(t)) for t in types) for _ in 1:64]
    groups = unique!.([small, others, corners])
    [groups[1], setdiff(groups[2], groups[1]), setdiff(groups[3], groups[1], groups[2])]
end

errorname(e) = (t = typeof(e); "$(parentmodule(t)).$(nameof(t))")

"""What `f(args...)` does, as text, and the nanoseconds it took."""
function outcome(f, args)
    started = time_ns()
    result = try
        x = f(args...)
        x isa Union{SUPPORTED...} ? string(x) : "a $(typeof(x))"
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
    println(out, 0, '\t', last(outcome(+, (1, 1))), '\t', "ready")
    flush(out)
    for (i, args) in enumerate(reduce(vcat, samples(types)))
        i < first && continue
        result, ns = outcome(f, args)
        if ns > LONGEST # compilation, garbage collection, or really a long call
            result, ns = outcome(f, args)
        end
        println(out, i, '\t', ns, '\t', result)
        flush(out)
    end
end

"""Run the method `call` of `source` on its samples: `(args, result, nanoseconds)` for the calls
that end quickly. A call that does not is killed after `limit` seconds, and after `patience`
of those the rest of the group is skipped."""
function sampled(source, call, types; limit=1.0, patience=(3, 2, 2))
    groups = samples(types)
    inputs = reduce(vcat, groups)
    ends = cumsum(length.(groups))
    results = Tuple{Tuple, String, UInt64}[]
    next = 1
    killed = zeros(Int, length(groups))
    while next <= length(inputs)
        # Without optimization, a loop takes at least a cycle per pass: Lean bounds its own by it.
        cmd = `$(Base.julia_cmd()) --startup-file=no -O0 $(@__FILE__) --sample $(source.file) $(source.original) $call $next`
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
            isready(lines) || (next = length(inputs) + 1; break)
            line = take!(lines)
            waiting = limit
            i, ns, result = split(line, '\t'; limit=3)
            i == "0" && continue
            next = parse(Int, i) + 1
            parse(UInt64, ns) <= 50LONGEST && push!(results, (inputs[next-1], result, parse(UInt64, ns)))
        end
        wait(reader)
    end
    results
end

json(x::AbstractString) = "\"" * escape_string(x) * "\""
json(x::Integer) = string(x)
json(xs::Union{AbstractVector, Tuple}) = "[" * join((json(x) for x in xs), ", ") * "]"
json(x::NamedTuple) = "{" * join(("\"$k\": " * json(v) for (k, v) in pairs(x)), ", ") * "}"

"""The most methods a call may reach."""
const LARGEST_CLOSURE = 2000

function translate(source, dir, modules)
    chosen, refused = choose(source)
    world = Base.get_world_counter()
    imports, entries = Importable[], Type[]
    for c in chosen
        entry = Tuple{typeof(c.f), c.types...}
        try
            J2LTranslator.inferred_closure([entry], Method[], [], world, LARGEST_CLOSURE)
        catch e
            push!(refused, Refusal(signature(code(c.path), c.types), "it reaches code that cannot be translated: $(first(split(sprint(showerror, e), '\n')))"))
            continue
        end
        push!(imports, c)
        push!(entries, entry)
    end
    methods = NamedTuple[]
    if !isempty(imports)
        closure = J2LTranslator.inferred_closure(entries, Method[], [], world, 10LARGEST_CLOSURE)
        functions = String[]
        J2LTranslator.export_world(J2LTranslator.Target(dir, modules, modules, false), J2LTranslator.session_methods(), closure, world,
                                   e -> ("functions", append!(functions, J2LTranslator.value(e, c.f) for c in imports), "Val"))
        count = Dict{Vector{String}, Int}()
        foreach(c -> count[c.path] = get(count, c.path, 0) + 1, chosen)
        for (c, f) in zip(imports, functions)
            several = count[c.path] > 1
            suffix = isempty(c.types) ? "NoArguments" : join(c.types, "_")
            argnames = [startswith(string(n), "#") || !Base.isidentifier(n) ? "x$i" : string(n)
                        for (i, n) in enumerate(Base.method_argnames(c.method)[2:end])]
            allunique(argnames) || (argnames = ["x$i" for i in eachindex(argnames)])
            push!(methods, (; name=several ? [c.path; suffix] : c.path, call=code(c.path), f,
                signature=signature(code(c.path), c.types), line=c.method.line,
                arguments=[(; name=n, type=string(t)) for (n, t) in zip(argnames, c.types)]))
        end
    end
    open(joinpath(dir, "import.json"), "w") do io
        println(io, json((; methods, refused=[(; signature=r.signature, reason=r.reason) for r in refused],
            cores=Sys.CPU_THREADS, memory=Sys.total_memory() ÷ 2^30)))
    end
end

"""Write `samples.json`: for each method of `source` that may be imported, what Julia returned."""
function sampleall(source, dir)
    chosen, _ = choose(source)
    calls = [signature(code(c.path), c.types) for c in chosen]
    results = asyncmap((call, c) -> sampled(source, call, c.types), calls, chosen; ntasks=Sys.CPU_THREADS)
    open(joinpath(dir, "samples.json"), "w") do io
        println(io, json([(; signature=call, samples=[(; arguments=[string(x) for x in args], result, nanoseconds=ns) for (args, result, ns) in rs])
                          for (call, rs) in zip(calls, results)]))
    end
end

"""The message for an error in the user's file, without this script's stack trace."""
function explain(e)
    e isa LoadError && return "$(e.file):$(e.line): $(explain(e.error))"
    message = e isa Failure ? e.message : sprint(showerror, e)
    if e isa ArgumentError && startswith(message, "ArgumentError: Package ")
        message *= "\n`import_julia` supports only Base and the standard library"
    end
    message
end

function main(args)
    VERSION == v"1.13.3" || fail("`import_julia` needs Julia 1.13.3, and this is Julia $VERSION")
    if length(args) == 5 && args[1] == "--sample"
        load(args[2], args[3])
        out = stdout
        redirect_stdout(devnull)
        call = Meta.parse(args[4])
        f, types... = Core.eval.(Ref(Main), [x isa Expr && x.head === :(::) ? x.args[1] : x for x in call.args])
        Base.invokelatest(runsamples, f, types, parse(Int, args[5]), out)
    elseif length(args) == 4 && args[1] == "--samples"
        Base.invokelatest(sampleall, load(args[2], args[3]), args[4])
    elseif length(args) == 4 && args[1] == "--call"
        load(args[2], args[3])
        f, inputs... = Core.eval.(Ref(Main), Meta.parse(args[4]).args)
        println(first(Base.invokelatest(outcome, f, inputs)))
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
