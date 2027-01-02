#!/usr/bin/env julia
# What Lean's `import_julia "file.jl"` runs:
#
#   import.jl FILE ORIGINAL DIR MODULE   Translate the methods of FILE that can be imported. Writes
#       their world as Lean modules `MODULE.*` and `import.json` (what to import, and what
#       not and why) to DIR.
#   import.jl --samples FILE ORIGINAL DIR   Run the same methods on sample inputs. Writes what Julia
#       returned to `samples.json` and `Method1.json`, `Method2.json`, ... in DIR.
#   import.jl --sample FILE ORIGINAL CALL FIRST [LAST]   Run a method of FILE, given as a call such as
#       `f(::Int8)`, on its sample inputs, from number FIRST on. The form above starts this
#       in a process it can kill. With a further argument `separate`, the samples share no objects.
#   import.jl --check FILE ORIGINAL DIR PID   Look at the code that the proofs ran or needed, listed in the
#       files `*.executed` and `*.missing` in DIR, until DIR has the file `proved` or the process PID ends. Writes to `unfixed.json`
#       which methods run code whose result Julia does not fix, or need code that is too large to export, and why.
#   import.jl --trace FILE ORIGINAL CALL   Trace dynamic dispatches on the first sample.
#   import.jl --call FILE ORIGINAL CALL   Print what a call such as `f(1, 2)` does.
#   import.jl --compile   Only store the compiled code of this script, which every form does if it is missing.
#   import.jl --observe FILE ORIGINAL PATH   Run the constructors of the type in `PATH.type` and write to PATH how
#       their objects use the fields that can hold another object (`observed.jl`).
#
# FILE holds the snapshot. ORIGINAL is its absolute filename in the user's project.
# As in translate.jl, everything but FILE lives in a module, so FILE is the only code in `Main`. The module is a
# package, so that Julia keeps its compiled code: compiling it takes much longer than running it.

if abspath(PROGRAM_FILE) == @__FILE__
    let library = dirname(@__DIR__), depots = copy(DEPOT_PATH)
        # The compiled code stays in the first folder. Julia finds the source files below the second one, so a copy
        # of the library can use the compiled code that was copied with it.
        pushfirst!(DEPOT_PATH, joinpath(library, ".lake", "build", "julia"), library)
        append!(empty!(LOAD_PATH), [@__DIR__, "@stdlib"])
        package = Base.require(Base.PkgId(Base.UUID("86da85b9-b061-4856-b7f2-4f6e90eda3a6"), "J2LImport"))
        append!(empty!(DEPOT_PATH), depots)
        # Do not fall back to packages from the user's global environment.
        append!(empty!(LOAD_PATH), ["@", "@stdlib"])
        exit(Base.invokelatest(package.exitcode, ARGS))
    end
end

module J2LImport

using Random
import InteractiveUtils
include("host.jl")
include("translate.jl")

is_type_wrapper(t) = J2LTranslator.is_type_wrapper(t)

const INTEGERS = (Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64)
const SUPPORTED = (INTEGERS..., Bool, Float32, Float64)

include("types.jl")

"""A method of FILE to import. `path` is the function's name, with its modules below `Main`."""
struct Importable
    method::Method
    path::Vector{String}
    f::Function
    types::Vector{Type}
    """What it returns, if an argument or the result is linked and Julia infers the type."""
    result::Union{Type, Nothing}
    linked::Bool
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
        :objectid, :pointer, :pointer_from_objref,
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

    # A definition evaluates types, which calls no method of a type that it names.
    function walktype(x, line, refs)
        x isa Symbol && return
        Meta.isexpr(x, (:curly, :(<:), :(>:), :comparison)) ? foreach(a -> walktype(a, line, refs), x.args) : walk(x, line, refs)
    end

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
        # The method of a callable object, `(x::T)(...)`, runs when something calls a `T`.
        Meta.isexpr(f, :(::)) && (f = last(f.args); Meta.isexpr(f, :curly) && (f = f.args[1]); f = name(f))
        f isa Symbol || return outer
        inner = body(ismacro ? Symbol("@", f) : f)
        for arg in Iterators.drop(sig.args, 1)
            for a in (Meta.isexpr(arg, :parameters) ? arg.args : (arg,))
                if Meta.isexpr(a, :kw)
                    walk(a.args[2], line, inner)
                    a = a.args[1]
                end
                Meta.isexpr(a, :(::)) ? walktype(last(a.args), line, outer) : a isa Expr && walk(a, line, outer)
            end
        end
        inner
    end

    # Of quoted code, only what it interpolates runs here.
    function walkquoted(x, line, refs, depth)
        x isa Expr || return
        depth += (x.head === :quote) - (x.head === :$)
        next(a) = depth == 0 ? walk(a, line, refs) : walkquoted(a, line, refs, depth)
        foreach(next, x.args)
    end

    isgenerated(x) = Meta.isexpr(x, :macrocall) && name(x.args[1]) === Symbol("@generated")

    function walk(x, line, refs)
        ref = name(x)
        ref isa Symbol && push!(refs, (ref, line))
        x isa Expr || return
        x.head in (:export, :public) && return
        x.head === :quote && return foreach(a -> walkquoted(a, line, refs, 1), x.args)
        # `@eval f(x) = $n` runs `n` now and the body of `f` later.
        x.head === :macrocall && foreach(a -> walkquoted(a, line, refs, 1), x.args)
        # `eval` runs quoted code.
        if x.head === :call && name(x.args[1]) === :eval
            foreach(a -> Meta.isexpr(a, :quote) && foreach(b -> walk(b, line, refs), a.args), x.args)
        end
        # The import runs generators.
        if isgenerated(x) && Base.is_function_def(last(x.args))
            definition, code = last(x.args).args
            signature(definition, line, refs, false)
            return walk(code, line, roots)
        elseif x.head in (:if, :elseif) && isgenerated(x.args[1])
            walk(x.args[2], line, roots)
            return foreach(a -> walk(a, line, refs), x.args[3:end])
        end
        if x.head === :struct
            walktype(x.args[2], line, refs)
            return walk(x.args[3], line, refs)
        end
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
        ref in untracked && fail("$(basename(original)):$line: `import_julia` cannot track `$ref` while loading the file or generating code")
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
    SOURCE[] = (; file, original)
    methods = filemethods(original)
    Base.invokelatest(define_keyword_methods, methods, original)
    Base.invokelatest(define_callable_methods, methods, original)
    Base.invokelatest(loadviews, file)
    collectwords(syntax)
    (; file, original, syntax)
end

struct Failure <: Exception
    message::String
end
fail(message) = throw(Failure(message))

include("views.jl")
include("linked.jl")
include("objects.jl")
include("observed.jl")
include("session.jl")

"""The name of `f` as Julia code in `Main` writes it, split at the dots."""
function functionpath(f)
    name = nameof(f)
    isdefined(Main, name) && getglobal(Main, name) === f && return [string(name)]
    [string.(filter(!=(:Main), fullname(parentmodule(f))))...; string(name)]
end

"""The function named by `path` as Julia code: `f`, `Base.:+`, `var"end"`."""
function code(path)
    word(s) = Meta.parse(s; raise=false) === Symbol(s) ? s : "var\"$(Base.escape_raw_string(s))\""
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

"""Distinct names for `count` arguments of `m`: its own where it has them, and `xs1`, `xs2` for a final `xs...`. The names
that stand for a missing one are not in `taken`."""
function argumentnames(m, count=m.nargs - 1; taken=())
    names = [startswith(string(n), "#") || !Base.isidentifier(n) ? unused("x$i", taken) : string(n)
             for (i, n) in enumerate(Base.method_argnames(m)[2:end])]
    if count != length(names)
        xs = pop!(names)
        append!(names, "$xs$i" for i in 1:count-length(names))
    end
    allunique(names) ? names : [unused("x$i", taken) for i in eachindex(names)]
end

signature(name, types) = "$name($(join(("::$(fulltext(t))" for t in types), ", ")))"

"""The names and lines of the methods that the file itself writes down. `nothing` stands for a name that
the code makes, as in `@eval \$name(x) = x`."""
function writtenmethods(syntax)
    written = Set{Tuple{Union{Symbol, Nothing}, Int}}()
    name(x) = x isa Symbol ? x : x isa QuoteNode ? name(x.value) : nothing
    function name(x::Expr)
        x.head in (:where, :(::), :call, :curly) && return name(x.args[1])
        x.head === :. ? name(last(x.args)) : nothing
    end
    function walk(x)
        x isa Expr || return
        if Base.is_function_def(x) && length(x.args) == 2 && !Meta.isexpr(x.args[1], :tuple)
            body = x.args[2]
            line = Meta.isexpr(body, :block) ? findfirst(a -> a isa LineNumberNode, body.args) : nothing
            line === nothing || push!(written, (name(x.args[1]), body.args[line].line))
        end
        foreach(walk, x.args)
    end
    walk(syntax)
    written
end

"""Does the method `m` call its argument number `i`? `i` may be `nothing`."""
iscalled(m, i) = i !== nothing && any(Base.uncompressed_ast(m).code) do st
    Meta.isexpr(st, :(=)) && (st = st.args[2])
    Meta.isexpr(st, :call) && st.args[1] == Core.SlotNumber(i + 1)
end

"""The type that every value of a parameter's type is in."""
upperbound(t) = t isa TypeVar ? upperbound(t.ub) : t

"""Why a method with an argument of type `t` cannot be imported, and what to write instead. `name` is its function."""
function typeadvice(name, t)
    name, short = string(name), rstrip(string(name), '!')
    if !isconcretetype(t) && !(t isa Union) && !canview(t)
        i = findfirst(T -> T <: upperbound(t), (Int, Float64, String, Symbol))
        T = i === nothing ? nothing : ("Int", "Float64", "String", "Symbol")[i]
        "`$t` is not a concrete type. Write a method for one type" *
            (T === nothing ? "" : ", such as `$(short)_$(lowercase(T))(x::$T) = $name(x)`,") * " and import that"
    elseif t <: Union{Vector, Matrix, Memory}
        "elements of type `$(eltype(t))` in `$t` are not supported yet. Use numbers of up to 64 bits, Bool, Char, String, Symbol, enums, or immutable structs and tuples of these with nonzero size"
    elseif t <: Array
        "arrays with $(ndims(t)) dimensions are not supported yet, only vectors and matrices"
    elseif t <: AbstractArray
        "arguments of type `$t` are not supported. Take a `Vector`"
    elseif t <: Union{BigInt, BigFloat}
        "`$t` leaves the arithmetic to a C library. Use a number type of fixed size"
    elseif t isa DataType && t <: Enum
        "the `instances` of `$t` are missing or not all different, so it has no Lean type. Take the number that stands for a value as the argument instead"
    elseif canview(t) && owncollection(t) !== nothing
        u, F = map(typetext, owncollection(t))
        "`$u` holds values of its own type in a `$F`, which is not supported. A type can hold itself in a field, also in a " *
            "`Union` with `nothing`, through an abstract type, in a tuple or in an immutable struct. A linked list can replace the `$F`"
    elseif canview(t) && containeachother(t) !== nothing
        "$(join(("`$(typetext(u))`" for u in containeachother(t)), ", ", " and ")) contain each other, which is not supported. " *
            "One struct with a field that says which of them it is can replace them"
    elseif canview(t)
        advice = "missing view for `$t`. Import a module defining `julia_view Tree for \"$t\" where ...`"
        isconcretetype(t) && 0 < fieldcount(t) <= 4 && all(in(SUPPORTED), fieldtypes(t)) || return advice
        fields = join(("$n::$u" for (n, u) in zip(fieldnames(t), fieldtypes(t))), ", ")
        advice * ", or write a method on its fields, such as `$(short)_of($fields) = $name($t($(join(fieldnames(t), ", "))))`"
    else
        "arguments of type `$t` are not supported, only Int8 to Int64, UInt8 to UInt64, Bool, Float32, Float64 and types with a julia_view"
    end
end

"""The Lean names of the methods `chosen`, split at the dots. If a function has several methods, the types of the arguments
are a part of the name: `f.A_B`. Where two methods would get one name, they get `f.«A, B»` and `f.A_B`."""
function leannames(chosen)
    text(t) = nameable(haskey(VIEWS, t) && !VIEWS[t].automatic ? VIEWS[t].name : fulltext(t))
    path(c) = map(nameable, c.path)
    name(c, separator) = count(d -> path(d) == path(c), chosen) == 1 ? path(c) :
        [path(c); isempty(c.types) ? "NoArguments" : join(map(text, c.types), separator)]
    names = [name(c, "_") for c in chosen]
    [count(==(n), names) == 1 ? n : name(c, ", ") for (c, n) in zip(chosen, names)]
end

"""The methods FILE defines, in the order of the file: to import, or refused with a reason. Constructors,
the bodies of closures, and methods that a macro such as `@enum` adds and that cannot be imported are neither."""
function choose(source)
    worlds = J2LTranslator.entry_worlds()
    methods = [m for m in J2LTranslator.session_methods() if string(m.file) == source.original && worlds[m][2] == typemax(UInt)]
    # Of two methods with equal signatures, Julia runs the newer one.
    methods = filter(m -> !any(n -> n.primary_world > m.primary_world && n.sig == m.sig, methods), methods)
    # Every process of an import has to see them in the same order.
    sort!(methods; by=m -> (m.line, string(m.name), fulltext(m.sig)))
    written = writtenmethods(source.syntax)
    mods = unique!([m.module for m in methods])
    chosen, refused = Importable[], Refusal[]
    for m in methods
        F = Base.unwrap_unionall(m.sig).parameters[1]
        types = argtypes(m)
        iswritten(name) = (Symbol(name), Int(m.line)) in written || (nothing, Int(m.line)) in written
        function refuse(name, signature, reason)
            iswritten(name) || return
            push!(refused, Refusal(signature, reason))
        end
        if is_type_wrapper(F) || F isa UnionAll || !(F isa DataType) || F === Type
            continue
        elseif F === typeof(Core.kwcall)
            f = types[2]
            name = f isa DataType && Base.issingletontype(f) ? code(functionpath(f.instance)) : string(m.name)
            startswith(name, "#") && continue
            f isa DataType && Base.issingletontype(f) && takeskeywords(m, f.instance) && continue
            refuse(last(split(name, '.')), "$name($(join(("::$(fulltext(t))" for t in types[3:end]), ", ")); ...)",
                "it takes keyword arguments. Write a method that passes them on, such as `$(rstrip(name, '!'))_with(x::Int, by::Int) = $name(x; by)`, and import that")
        elseif !(F <: Function && Base.issingletontype(F))
            F <: Function && startswith(string(nameof(F)), "#") && continue
            (m.module, Symbol(nameof(F), "_call")) in CALLABLES && continue
            push!(refused, Refusal("(::$F)($(join(("::$t" for t in types), ", ")))", "it is a callable object, and `$(nameof(F))_call` already has another meaning"))
        elseif startswith(string(nameof(F.instance)), "#")
            name = boundname(F.instance, mods)
            name === nothing && continue
            push!(refused, Refusal(signature(name, types), "it is an anonymous function. Write `$name(...) = ...` instead"))
        else
            path = functionpath(F.instance)
            name = code(path)
            fits(t) = haskey(VIEWS, t) || isargument(t)
            instances = instantiations(m, F.instance, fits)
            unsupported = filter(!fits, map(Base.unwrapva, types))
            # Without a keyword that has no default value, the method always throws.
            if !isempty(Base.kwarg_decl(m)) && takeskeywords(m, F.instance)
                instances = filter(ts -> Base.infer_return_type(F.instance, Tuple{ts...}) !== Union{}, instances)
                isempty(instances) && continue
            end
            if startswith(string(nameof(F.instance)), "@")
                push!(refused, Refusal(name, "it is a macro"))
            elseif Base.moduleroot(parentmodule(F.instance)) in (Base, Core) && !iswritten(nameof(F.instance))
                # `@enum` adds methods to `typemax` and others.
                continue
            elseif !isempty(instances)
                for ts in instances
                    result = resulttype(F.instance, ts)
                    linked = islinkedcall(F.instance, ts, result)
                    i = linked ? findfirst(t -> !(t in SUPPORTED) && valueview(t) === nothing, ts) : nothing
                    if i !== nothing
                        refuse(nameof(F.instance), signature(name, ts), argumentproblem(ts[i], first(filter(isviewed, Any[ts; result]))))
                    elseif linked && resultproblem(result, first(filter(isviewed, Any[ts; result]))) !== nothing
                        refuse(nameof(F.instance), signature(name, ts), resultproblem(result, first(filter(isviewed, Any[ts; result]))))
                    else
                        push!(chosen, Importable(m, path, F.instance, ts, result, linked))
                    end
                end
            elseif !isempty(unsupported)
                t = first(unsupported)
                i = findfirst(v -> t <: v.type || t isa UnionAll && typeintersect(t, v.type) !== Union{}, collect(values(VIEWS)))
                reason = if i !== nothing
                    view = collect(values(VIEWS))[i]
                    whole = join(("$n::$(u === t ? view.type : u)" for (n, u) in zip(argumentnames(m), types)), ", ")
                    "the view `$(view.name)` describes `$(view.type)`, and `$t` is only a part of it. Import a function on the " *
                        "whole type, such as `$(nameof(F.instance))_any($whole) = $name($(join(argumentnames(m), ", ")))`"
                elseif t isa Type && t <: Function || iscalled(m, findfirst(==(t), types))
                    "it takes a function as an argument. Write a method that has the function in it, such as " *
                        "`$(rstrip(string(nameof(F.instance)), '!'))_abs(x::Int) = $name(abs, x)`, and import that"
                else
                    typeadvice(nameof(F.instance), t)
                end
                refuse(nameof(F.instance), signature(name, types), reason)
            else
                refuse(nameof(F.instance), signature(name, types), "each type it was tried with, $(join(INSTANCES, " and ")), lacks an operation that it needs. Write a method for one type")
            end
        end
    end
    chosen, refused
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

"""How large the numbers in `x` are."""
magnitude(t, x) = t in SUPPORTED ? abs(big(x)) : maximum((abs(something(tryparse(BigInt, n), 1)) for n in tokens(t, x)); init=big(0))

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
    any(isviewed, types) && return viewsamples(types)
    rng = Xoshiro(1)
    pick(n) = rand(rng, 1:n)
    small = [Tuple(made(t, F -> F === Bool ? rand(rng, Bool) : F(rand(rng, 0:12)), pick) for t in types) for _ in 1:24]
    others = [Tuple(made(t, F -> random(rng, F), pick) for t in types) for _ in 1:80]
    sort!(others; by=args -> maximum(map(magnitude, types, args)))
    extremes = map(edges, types)
    corners = if prod(length, extremes) <= 400
        vec(collect(Iterators.product(extremes...)))
    else
        # Cover every floating-point edge in each position before drawing with replacement.
        for xs in extremes
            eltype(xs) <: AbstractFloat && shuffle!(rng, xs)
        end
        [Tuple(eltype(xs) <: AbstractFloat && i <= length(xs) ? xs[i] : rand(rng, xs)
               for xs in extremes) for i in 1:64]
    end
    seen = Set{Any}()
    [filter!(args -> !in!(map(tokens, types, args), seen), group) for group in (small, others, corners)]
end

errorname(e) = (t = typeof(e); "$(parentmodule(t)).$(nameof(t))")

argument(x) = string(x)
argument(x::AbstractFloat) = string(reinterpret(uinttype(typeof(x)), x))

# Compare results by bits, except that arithmetic may choose a different NaN sign or payload.
function resulttext(x)
    t = typeof(x)
    isviewed(t) && return viewtext(resultview(t), x)
    leantype(t) === nothing && return "a $t"
    t <: Enum && return string(Symbol(x))
    name = typetext(t)
    isprimitivetype(t) && return "reinterpret($name, $(reinterpret(unsignedtype(t), x)))"
    all(i -> isdefined(x, i), 1:fieldcount(t)) || return "a $name with a field that is not set"
    "$name($(join((resulttext(getfield(x, i)) for i in 1:fieldcount(t)), ", ")))"
end
resulttext(x::Union{Nothing, INTEGERS..., Bool}) = string(x)
resulttext(x::Tuple) = "(" * join(map(resulttext, x), ", ") * (length(x) == 1 ? ",)" : ")")
resulttext(x::Vector) = isvector(typeof(x)) ? "[$(join(map(resulttext, x), ", "))]" : "a $(typeof(x))"
function resulttext(x::Matrix)
    ismatrix(typeof(x)) || return "a $(typeof(x))"
    "reshape([$(join((resulttext(v) for v in x), ", "))], $(size(x, 1)), $(size(x, 2)))"
end
function resulttext(x::Memory)
    ismemory(typeof(x)) || return "a $(typeof(x))"
    items = (isassigned(x, i) ? resulttext(x[i]) : "#undef" for i in eachindex(x))
    "[$(join(items, ", "))]"
end
resulttext(x::Symbol) = "Symbol($(resulttext(string(x))))"
function resulttext(x::String)
    plain(b) = 0x20 <= b < 0x7f && !(Char(b) in ('"', '\\', '$'))
    "\"" * join(plain(b) ? Char(b) : "\\x" * string(b; base=16, pad=2) for b in codeunits(x)) * "\""
end
function resulttext(x::AbstractFloat)
    isnan(x) && return string(x isa Float32 ? "NaN32:" : "NaN:", argument(x))
    "reinterpret($(typeof(x)), $(uinttype(typeof(x)))($(argument(x))))"
end

"""`x` as text, by the view of `t`, its type in the theorem."""
resulttext(x, t) = t isa Type && x isa t && isviewed(t) && valueview(t) !== nothing ? viewtext(valueview(t), x) : resulttext(x)

"""What the text of an answer has, by the types in the theorem: the result, if its type is known, and the arguments that
have objects."""
struct Answer
    result::Any
    own::Vector{Pair{Int, Type}}
end
"""What an answer of `f` for arguments of these types has. A linked method has another theorem."""
function answerfor(f, types)
    linked = islinkedcall(f, types)
    has(t) = linked ? (v = valueview(t)) !== nothing && hasobjects(v) : isargument(t) && hasobjects(t)
    Answer(linked ? resulttype(f, types) : nothing, Pair{Int, Type}[i => t for (i, t) in enumerate(types) if has(t)])
end
"""The types that the method for these arguments declares, or theirs."""
function declaredtypes(f, args)
    declared = argtypes(which(f, map(Core.Typeof, args)))
    Type[t isa Type && isargument(t) ? t : typeof(x) for (t, x) in zip(declared, args)]
end

"""What `f(args...)` does, as text, and the nanoseconds it took without the text. After a return, the text has the contents
of the arguments that have objects."""
function outcome(f, args, answer=answerfor(f, declaredtypes(f, args)))
    started = ended = time_ns()
    result = try
        # Julia removes a `catch` that it infers is never reached, but any call can run out of stack space.
        Base.inferencebarrier(identity)(nothing)
        value = f(args...)
        # Otherwise the compiler could compute `value` after the clock stops.
        Base.donotdelete(value)
        ended = time_ns()
        result = resulttext(value, answer.result)
        for (i, t) in answer.own
            result *= "; argument $i is then $(resulttext(args[i], t))"
        end
        result
    catch e
        ended = time_ns()
        "throws " * errorname(e)
    end
    result, ended - started
end

"""Calls that take longer than this are not compared: Lean would need too long to repeat them."""
const LONGEST = 20_000

"""Some value of the type `t`, or `nothing` if this file cannot make one."""
function example(t)
    t === nothing && return nothing
    if isviewed(t)
        view = valueview(t)
        return view === nothing ? nothing : input(ViewSample(view, viewcodes(view)[1], false))
    end
    isargument(t) ? made(t, F -> F(0), n -> 1) : nothing
end

function runsamples(f, types, first, out, last=typemax(Int))
    # Compile everything before the clock starts.
    precompile(f, Tuple(types))
    precompile(outcome, (typeof(f), Tuple{types...}, Answer))
    inputs = reduce(vcat, samples(types))
    answer = answerfor(f, types)
    for i in first:min(last, lastindex(inputs))
        args = materialize(inputs[i])
        if i == first
            # Compile the package's constructors and the code that writes an answer before starting the per-call timeout.
            outcome(Returns(example(resulttype(f, types))), args, answer)
            println(out, 0, '\t', outcome(+, (1, 1), Answer(nothing, Pair{Int, Type}[]))[2], '\t', "ready")
            flush(out)
        end
        result, ns = outcome(f, args, answer)
        if ns > LONGEST # compilation, garbage collection, or really a long call
            result, ns = outcome(f, materialize(inputs[i]), answer)
        end
        # The interpreter's stack has no limit, and its memory has another one than this machine.
        limited = result in ("throws $(errorname(StackOverflowError()))", "throws $(errorname(OutOfMemoryError()))")
        println(out, i, '\t', ns, '\t', limited ? "skipped" : result)
        flush(out)
    end
end

"""Run one sample group at a time. Kill a call after `limit` seconds. A call that ends the process, as an index out of range
inside `@inbounds` can, has the result `crashes`. Skip the remaining calls in the group after `patience` timeouts or one
crash, because a new process takes seconds to start. The first answer of a process may take longer, because Julia compiles the
code that writes it as text."""
function samplepass(source, call, ends, flags; separate, limit=1.0, patience=(3, 2, 2))
    results = Dict{Int, Tuple{String, UInt64}}()
    next = 1
    killed = zeros(Int, length(ends))
    while next <= last(ends)
        cmd = `$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no $flags $(@__FILE__) --sample $(source.file) $(source.original) $call $next $(separate ? ["separate"] : [])`
        errors = Pipe()
        process = open(pipeline(cmd; stderr=errors))
        close(errors.in)
        lines = Channel{String}(Inf)
        reader = @async (foreach(l -> put!(lines, l), eachline(process)); close(lines))
        # Julia names the signal at once, and then takes seconds to print where it was.
        crashed = Ref(false)
        watcher = @async foreach(l -> crashed[] |= startswith(l, r"\[\d+\] signal \d+ "), eachline(errors))
        # To start, a process loads the file and its packages. That says nothing about the method.
        waiting = 600.0
        ready = false
        while next <= last(ends)
            ended = timedwait(() -> isready(lines) || !isopen(lines) || crashed[], waiting; pollint=0.002) === :ok
            if !isready(lines)
                ready || !ended || fail("Julia stopped before the first sample input")
                ended && (results[next] = ("crashes", 0))
                kill(process, Base.SIGKILL)
                group = findfirst(>=(next), ends)
                killed[group] += ended ? patience[group] : 1
                next = killed[group] < patience[group] ? next + 1 : ends[group] + 1
                break
            end
            line = take!(lines)
            waiting = limit
            i, ns, result = split(line, '\t'; limit=3)
            i == "0" && (ready = true; waiting = 5limit; continue)
            i == "error" && fail(result)
            next = parse(Int, i) + 1
            result == "skipped" || (results[next-1] = (result, parse(UInt64, ns)))
        end
        # Every answer is there, or the next one needs a new process.
        kill(process, Base.SIGKILL)
        wait(reader)
        wait(watcher)
    end
    results
end

withoutnans(result) = replace(result, r"\bNaN(32)?:\d+" => "NaN")

function sampled(source, call, types, timed, separate)
    groups = samples(types)
    inputs = reduce(vcat, groups)
    ends = cumsum(length.(groups))
    actual, clock = try
        optimized = samplepass(source, call, ends, ``; separate)
        # An optimized loop can run in constant time. Bound Lean's loop by the unoptimized timing. Optimized code can also
        # return another NaN: on x86, `x >= 0 ? sqrt(x) : NaN` becomes `sqrt(x)`, which gives a negative one.
        again = timed || any(contains("NaN") ∘ first, values(optimized))
        optimized, again ? samplepass(source, call, ends, `-O0`; separate) : optimized
    catch e
        e isa Failure || rethrow()
        return (; signature=call, samples=NamedTuple[], reason=e.message)
    end
    samples_out = NamedTuple[]
    for i in eachindex(inputs)
        haskey(actual, i) && haskey(clock, i) || continue
        result, _ = actual[i]
        other, ns = clock[i]
        # The theorems do not distinguish NaNs either.
        result, unoptimized = "crashes" in (result, other) ? ("crashes", nothing) :
            withoutnans(result) == withoutnans(other) ? (other, nothing) : (result, other)
        ns <= 50LONGEST && push!(samples_out, (; index=i, separate, arguments=[x isa ViewSample ? argument(x) : join(tokens(t, x), ",") for (t, x) in zip(types, inputs[i])], result, unoptimized, nanoseconds=ns))
    end
    (; signature=call, samples=samples_out, reason="")
end

json(x::AbstractString) = "\"" * escape_string(x) * "\""
json(x::Integer) = string(x)
json(::Nothing) = "null"
json(xs::Union{AbstractVector, Tuple}) = "[" * join((json(x) for x in xs), ", ") * "]"
json(x::NamedTuple) = "{" * join(("\"$k\": " * json(v) for (k, v) in pairs(x)), ", ") * "}"

"""The most elements of an array that is exported as part of a global value. To prove what the session holds, Lean needs
about 0.02 seconds for each. Of the numeric tables in Base, only two that print floating-point numbers are larger."""
const LARGEST_MEMORY = 512

"""The most methods a call may reach."""
const LARGEST_CLOSURE = 2000

function tracecall(f, types)
    args = materialize(first(first(samples(types))))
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

"""Verify that every loaded local package's cached source files are tracked by Lake."""
function checkpackagesources(dir)
    project = Base.active_project()
    dirname(project) == Sys.STDLIB && return false
    manifest_path = joinpath(dirname(project), "Manifest.toml")
    isfile(manifest_path) || return false
    local_ids = Dict{Base.PkgId, String}()
    local_roots = String[]
    proj = TOML.parsefile(project)
    if haskey(proj, "name") && haskey(proj, "uuid")
        root = normpath(abspath(dirname(project)))
        local_ids[Base.PkgId(Base.UUID(proj["uuid"]), proj["name"])] = root
        push!(local_roots, root)
    end
    manifest = TOML.parsefile(manifest_path)
    deps = get(manifest, "deps", manifest)
    for (name, entries) in deps
        entries isa Vector || continue
        for dep in entries
            dep isa Dict && haskey(dep, "path") || continue
            root = normpath(abspath(joinpath(dirname(project), dep["path"])))
            push!(local_roots, root)
            if haskey(dep, "uuid")
                local_ids[Base.PkgId(Base.UUID(dep["uuid"]), name)] = root
            end
        end
    end
    unique!(local_roots)
    isempty(local_roots) && return false
    in_dir(path, d) = path == d || startswith(path, rstrip(d, '/') * "/")
    tracked_path = joinpath(dir, "tracked.toml")
    tracked = isfile(tracked_path) ? TOML.parsefile(tracked_path) : Dict{String, Any}()
    check_files = get(tracked, "check", false)
    tracked_files = Set(normpath(abspath(f)) for f in get(tracked, "files", String[]))
    tracked_dirs = [normpath(abspath(d)) for d in get(tracked, "dirs", String[])]
    is_tracked(f) = f in tracked_files || any(d -> in_dir(f, d), tracked_dirs)
    untracked = String[]
    for id in keys(Base.loaded_modules)
        id == Base.PkgId(@__MODULE__) && continue
        origin = get(Base.pkgorigins, id, nothing)
        is_local = haskey(local_ids, id) ||
            (origin !== nothing && origin.path !== nothing &&
             any(r -> in_dir(normpath(abspath(origin.path)), r), local_roots))
        is_local || continue
        if origin === nothing || origin.cachepath === nothing || !isfile(origin.cachepath)
            fail("local package $(id.name) has no precompile cache file, so `import_julia` cannot verify its source files")
        end
        header = try
            open(origin.cachepath, "r") do io
                iszero(Base.isvalid_cache_header(io)) &&
                    fail("the precompile cache file of local package $(id.name) is invalid")
                Base.parse_cache_header(io, origin.cachepath)
            end
        catch e
            e isa Failure && rethrow()
            fail("could not read the precompile cache file of local package $(id.name): $(sprint(showerror, e))")
        end
        check_files || continue
        for inc in header[2][1]
            f = normpath(abspath(inc.filename))
            is_tracked(f) || push!(untracked, f)
        end
    end
    isempty(untracked) && return false
    sort!(unique!(untracked))
    open(joinpath(dir, "untracked.json"), "w") do io
        println(io, json(untracked))
    end
    return true
end

const METHODS_BY_NAME = Dict{String, Vector{Method}}()
function methods_by_name()
    isempty(METHODS_BY_NAME) && foreach(m -> push!(get!(METHODS_BY_NAME, string(m), Method[]), m), J2LTranslator.session_methods())
    METHODS_BY_NAME
end

"""What Lean wrote about each method in the files `*\$extension` in `dir`: the method's signature, the
lines, what reads the types in them, and the file. Only for the files that are `wanted`."""
function reports(dir, extension, wanted=file -> true)
    files = filter(file -> endswith(file, extension) && wanted(file), readdir(dir; join=true))
    isempty(files) && return []
    exported = TOML.parsefile(joinpath(dir, "names.toml"))
    reader = J2LTranslator.TypeReader(exported["names"], exported["symbols"], exported["modules"], Dict())
    [(first(lines), lines[2:end], reader, file) for (lines, file) in zip(readlines.(files), files)]
end

"""For each signature, the bodies that earlier attempts found missing, from the folder of the last one."""
function wanted_bodies(dir, chosen, world)
    wanted = Dict{String, Vector{Core.MethodInstance}}()
    while isdir(dir)
        for (call, lines, reader, _) in reports(dir, ".missing"), line in lines
            instances, _ = J2LTranslator.read_executed(line, methods_by_name(), reader, () -> Core.MethodInstance[])
            append!(get!(wanted, call, Core.MethodInstance[]), instances)
        end
        dir = joinpath(dir, "previous")
    end
    wanted
end

"""The most method instances that a body which was missing may add to an import. Printing a number needs
more, and Lean could not run that for an unknown number."""
const LARGEST_ADDITION = 400

"""Why the import cannot add the body of `mi`, or `nothing`."""
function toolarge(mi, world)
    size = length(J2LTranslator.inferred_closure((), Method[], (), world, LARGEST_CLOSURE; prune=true, wanted=(mi,)).work)
    size <= LARGEST_ADDITION && return nothing
    mi.def.module === Base && mi.def.name in (:print_to_string, :string, :show, :print, :sprint, :repr) ?
        "it turns a value into text, which is only supported for the message of an error" :
        "it calls `$(mi.def.name)`, which reaches too much code to export"
end

"""The addresses of the numeric tables that are constants of Julia's own code, such as the powers of ten in
Base. The theorems assume that nobody changes them."""
function constant_tables(e)
    own(m) = (r = Base.moduleroot(m); r === Base || r === Core || something(pathof(r), "") |> startswith(Sys.STDLIB))
    addresses = Int[]
    for g in e.globals
        own(g.mod) && isdefined(g.mod, g.name) && isconst(g.mod, g.name) || continue
        x = getglobal(g.mod, g.name)
        x isa Union{Array, Memory} && isbitstype(eltype(x)) || continue
        for part in (x, x isa Array ? getfield(x, :ref).mem : x)
            haskey(e.heapids, part) && push!(addresses, e.heapids[part])
        end
    end
    sort!(unique!(addresses))
end

"""What `inferred_closure` needs when a view describes values of several types."""
view_value_types() = all(v -> isconcretetype(v.type), values(VIEWS)) ? nothing : viewedtypes

function translate(source, dir, modules)
    checkpackagesources(dir) && return
    # Running constructors in a tracing child would warm Julia's dispatch cache
    # and hide conversions used by the sample itself.
    warnings = @async viewwarnings(source)
    read_names(dir)
    chosen, refused = choose(source)
    world = Base.get_world_counter()
    imports, entries = Importable[], Type[]
    seeds = Core.MethodInstance[]
    timing = Dict{String, Bool}()
    likely = Dict{String, String}()
    extra = Core.MethodInstance[]
    changing = String[]
    helpers = Set{Type}()
    missing_bodies = wanted_bodies(joinpath(dir, "previous"), chosen, world)
    valuetypes = view_value_types()
    traces = asyncmap(chosen; ntasks=min(4, Sys.CPU_THREADS)) do c
        try
            observed_instances(source, c, world)
        catch e
            e isa InterruptException && rethrow()
            e
        end
    end
    for (c, observed) in zip(chosen, traces)
        calls = concretecalls(c.f, c.types)
        try
            observed isa Exception && throw(observed)
            wanted = get(missing_bodies, signature(code(c.path), c.types), Core.MethodInstance[])
            candidate = J2LTranslator.inferred_closure(calls, Method[], observed, world, LARGEST_CLOSURE; importing=true, valuetypes, prune=true, wanted)
            loop = any(candidate.work) do mi
                src = J2LTranslator.import_source(mi, world)
                src !== nothing && any(enumerate(src.code)) do (i, st)
                    (st isa Core.GotoNode && st.label <= i) || (st isa Core.GotoIfNot && st.dest <= i)
                end
            end
            append!(extra, wanted)
            candidate.suspect === nothing || (likely[signature(code(c.path), c.types)] = candidate.suspect)
            timing[signature(code(c.path), c.types)] = loop && !c.linked
            c.linked && any(changesobject, candidate.work) && push!(changing, signature(code(c.path), c.types))
            c.linked && union!(helpers, helperresults(candidate.work))
            append!(seeds, intersect(observed, candidate.work))
        catch e
            push!(refused, Refusal(signature(code(c.path), c.types), "it reaches code that cannot be translated: $(first(split(sprint(showerror, e), '\n')))"))
            continue
        end
        push!(imports, c)
        append!(entries, calls)
    end
    methods = NamedTuple[]
    layouts = NamedTuple[]
    assumptions = String[]
    prints = (; constants=[], code=[])
    if !isempty(imports)
        closure = J2LTranslator.inferred_closure(entries, Method[], seeds, world, 10LARGEST_CLOSURE; valuetypes, prune=true, wanted=extra)
        functions, tags = String[], String[]
        # The types of the results. Those of the arguments are known.
        foreach(leantype, u for c in imports for u in Base.uniontypes(Base.infer_return_type(c.f, Tuple{c.types...})))
        used = viewsfor(Iterators.flatten(((t for c in imports if c.linked for t in [c.types; c.result] if t !== nothing), helpers)))
        function recorded(e)
            append!(layouts, describe(e, v, used, !isempty(changing)) for v in used)
            append!(tags, J2LTranslator.jtype(e, t) for t in taggedtypes())
            ("functions", append!(functions, J2LTranslator.value(e, c.f) for c in imports), "Val")
        end
        target = J2LTranslator.Target(dir, modules, modules, false)
        # Lean writes the file `no_objects` if it cannot prove what the objects of the session are.
        exported = J2LTranslator.export_world(target, J2LTranslator.session_methods(), closure, world, recorded;
                                              objects=!isfile(joinpath(dir, "no_objects")), largest=LARGEST_MEMORY)
        prints = sessionprints(exported.e, closure)
        parallel_types(target, exported.e.typedefs)
        loops = String[]
        for (m, stage, range) in exported.simd
            reason = J2LTranslator.simd_message(m, !(Base.moduleroot(m.module) in (Base, Core)))
            push!(loops, "($(exported.ids[m]), $stage, $(first(range)), $(last(range)), $(J2LTranslator.leanstr(reason)))")
        end
        ops = J2LTranslator.leanstr.(J2LTranslator.FLOAT_ARITHMETIC)
        J2LTranslator.emitfile(target, "Tables", ["Julia2Lean.Syntax"], [
            "def constantTables : List Nat := [$(join(constant_tables(exported.e), ", "))]",
            "def simdBodies : List (Nat × Nat × Nat × Nat × String) := [$(join(loops, ", "))]",
            "def floatingArithmetic : List String := [$(join(ops, ", "))]"])
        write_definitions(dir, modules, tags)
        isempty(used) || write_views(dir, modules, used)
        append!(assumptions, "the Lean type `$(typetext(v.type))`: $(assumption(v)). Laws say nothing about other objects"
                for v in used if assumption(v) !== nothing)
        names = Dict(zip(chosen, leannames(chosen)))
        for (c, f) in zip(imports, functions)
            argnames = argumentnames(c.method, length(c.types))
            push!(methods, (; name=names[c], call=code(c.path), f,
                signature=signature(code(c.path), c.types), line=c.method.line,
                unfixed=get(likely, signature(code(c.path), c.types), ""), c.linked, result=something(leanresult(c), ""),
                arguments=[(; name=n, type=leanarg(t)) for (n, t) in zip(argnames, c.types)]))
        end
    end
    isempty(imports) || open(joinpath(dir, "names.toml"), "w") do io
        TOML.print(io, Dict("names" => J2LTranslator.typekey.(exported.e.names), "symbols" => string.(exported.e.symbols),
            "modules" => [collect(string.(fullname(m))) for m in exported.e.modules]))
    end
    open(joinpath(dir, "sampling.toml"), "w") do io
        TOML.print(io, Dict("timed" => timing, "separate" => changing, "constants" => prints.constants, "code" => prints.code))
    end
    open(joinpath(dir, "layouts.json"), "w") do io
        println(io, json(layouts))
    end
    open(joinpath(dir, "import.json"), "w") do io
        println(io, json((; methods, warnings=[fetch(warnings); namenotices(); assumptions], refused=[(; signature=r.signature, reason=r.reason) for r in refused],
            cores=min(Sys.CPU_THREADS, something(tryparse(Int, get(ENV, "LEAN_NUM_THREADS", "")), Sys.CPU_THREADS)),
            memory=Sys.total_memory() ÷ 2^30, other_session=other_session())))
    end
end

"""Compare the constants and the code of `source` with those of the process that exported them. Then write
`samples.json`: for each method of `source` that may be imported, what Julia returned. Before that, write the
samples of the first method to `Method1.json` as soon as they are there, and so on: the process that proves something
about a method waits for its file."""
function sampleall(source, dir)
    # The world that Lean compiles meanwhile is needed first.
    Sys.iswindows() || ccall(:nice, Cint, (Cint,), 10)
    sampling = TOML.parsefile(joinpath(dir, "sampling.toml"))
    checksession(sampling, !isfile(joinpath(dir, "no_objects")))
    chosen, _ = choose(source)
    timing = sampling["timed"]
    calls = [(signature(code(c.path), c.types), c.types) for c in chosen]
    filter!(p -> haskey(timing, first(p)), calls)
    results = asyncmap(enumerate(calls); ntasks=Sys.CPU_THREADS) do (i, (call, types))
        result = sampled(source, call, types, timing[call], call in sampling["separate"])
        file = joinpath(dir, "Method$i.json")
        write(file * ".new", json(result.samples))
        mv(file * ".new", file; force=true)
        result
    end
    open(joinpath(dir, "samples.json"), "w") do io
        println(io, json(results))
    end
end

"""Write `unfixed.json`: the methods whose proofs run code whose result Julia does not fix. Lean writes the file
`proved` when it is done with all methods; until then, look at those that it has compiled, as long as its process
`lean` runs. The methods that
need a missing body which is too large go there too, without their file `*.missing`."""
function checkall(source, dir, lean)
    chosen, _ = choose(source)
    world = Base.get_world_counter()
    valuetypes = view_value_types()
    unfixed = NamedTuple[]
    refuse(call, reason) = push!(unfixed, (; signature=call, reason))
    checked = Set{String}()
    function check((call, lines, reader, file))
        push!(checked, file)
        any(r -> r.signature == call, unfixed) && return
        c = only(c for c in chosen if signature(code(c.path), c.types) == call)
        reached = nothing
        function closure()
            if reached === nothing
                observed = observed_instances(source, c, world)
                reached = J2LTranslator.inferred_closure(concretecalls(c.f, c.types), Method[], observed, world, LARGEST_CLOSURE; importing=true, valuetypes, prune=true).work
            end
            reached
        end
        reason = J2LTranslator.executed_reason(lines, methods_by_name(), reader, closure, world)
        reason === nothing || refuse(call, "it runs code that cannot be translated: $reason")
    end
    while !isfile(joinpath(dir, "proved"))
        # Signal 0 only asks whether the process is there.
        ccall(:uv_kill, Cint, (Cint, Cint), lean, 0) == 0 || fail("Lean has stopped")
        foreach(check, reports(dir, ".executed", file -> !(file in checked) && isfile(chopsuffix(file, ".executed") * ".olean")))
        sleep(0.1)
    end
    for (call, lines, reader, file) in reports(dir, ".missing")
        bodies = Iterators.flatten(first(J2LTranslator.read_executed(line, methods_by_name(), reader, () -> Core.MethodInstance[])) for line in lines)
        reasons = filter!(!isnothing, [toolarge(mi, world) for mi in bodies])
        isempty(reasons) && continue
        refuse(call, first(reasons))
        rm(file)
    end
    foreach(check, reports(dir, ".executed", !in(checked)))
    open(joinpath(dir, "unfixed.json"), "w") do io
        println(io, json(unfixed))
    end
end

"""The message for an error in the user's file, without this script's stack trace."""
function explain(e)
    e isa CapturedException && return explain(e.ex)
    e isa LoadError && return "$(e.file):$(e.line): $(explain(e.error))"
    message = e isa Failure ? e.message : sprint(showerror, e)
    if e isa ArgumentError && startswith(message, "ArgumentError: Package ")
        message = first(split(message, '\n')) * "\nJulia project: $(Base.active_project())"
    end
    message
end

function main(args)
    VERSION == v"1.13.3" || fail("`import_julia` needs Julia 1.13.3, and this is Julia $VERSION")
    if (length(args) in 5:7 && args[1] == "--sample") || (length(args) == 4 && args[1] == "--trace")
        load(args[2], args[3])
        out = stdout
        redirect_stdout(devnull)
        call = Meta.parse(args[4])
        f, types... = Core.eval.(Ref(Main), [x isa Expr && x.head === :(::) ? x.args[1] : x for x in call.args])
        args[1] == "--trace" && return Base.invokelatest(tracecall, f, types)
        SEPARATE[] = args[end] == "separate"
        until = something(tryparse(Int, get(args, 6, "")), typemax(Int))
        try
            Base.invokelatest(runsamples, f, types, parse(Int, args[5]), out, until)
        catch e
            e isa InterruptException && rethrow()
            println(out, "error\t0\t", replace(explain(e), '\n' => ' '))
        end
    elseif length(args) == 3 && args[1] == "--objects"
        load(args[2], args[3])
        out = stdout
        redirect_stdout(devnull)
        Base.invokelatest(compareobjects, out)
    elseif length(args) == 4 && args[1] == "--observe"
        load(args[2], args[3])
        redirect_stdout(devnull)
        Base.invokelatest(recordobjects, args[4])
    elseif length(args) == 4 && args[1] == "--samples"
        vary_session()
        Base.invokelatest(sampleall, load(args[2], args[3]), args[4])
    elseif length(args) == 5 && args[1] == "--check"
        Base.invokelatest(checkall, load(args[2], args[3]), args[4], parse(Cint, args[5]))
    elseif length(args) == 4 && args[1] == "--call"
        load(args[2], args[3])
        # `Refute.lean` writes some arguments as calls such as `Main.J2LImport.treeinput(...)`.
        Core.eval(Main, :(const J2LImport = $(@__MODULE__)))
        result, doubts = redirect_stdout(devnull) do
            f, inputs... = Core.eval.(Ref(Main), Meta.parse(args[4]).args)
            # Before the call, which can change its arguments. `doubtfulinput` is about the ones with a view.
            doubts = Any[Base.invokelatest(doubtfulinput), [Base.invokelatest(unmade, x) for x in inputs if !any(y -> y === x, values(CALL_TREES))]...]
            first(Base.invokelatest(outcome, f, inputs)), filter!(!isnothing, doubts)
        end
        println(result)
        foreach(println, unique!(doubts))
    elseif length(args) == 4
        Base.invokelatest(translate, load(args[1], args[2]), args[3], args[4])
    elseif args != ["--compile"]
        fail("usage: import.jl FILE ORIGINAL DIR MODULE")
    end
end

"""Do what `args` say. An error in the user's file is a message without this script's stack trace."""
function exitcode(args)
    try
        main(args)
        0
    catch e
        println(stderr, explain(e))
        1
    end
end

include("precompile.jl")

end
