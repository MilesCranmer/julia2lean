#!/usr/bin/env julia

# The translator lives in its own module, so the script it includes into `Main` is the
# only code lowered there, and its anonymous functions get the same names as when
# `observe.jl` runs it (Julia numbers them per module).
module J2LTranslator

include("reachability.jl")
include("float_choices.jl")
include("executed.jl")
include("serialize.jl")

function known_types(e)
    for s in Symbol.(["if", "new", "local", "static_parameter", "getfield", "setfield!", "apply_type",
                      "Type", "Type{...} expression", "Union", "Tuple", "typeassert", "isa", "<:",
                      "not_atomic", "unordered", "monotonic", "acquire", "release",
                      "acquire_release", "sequentially_consistent", "atomic", "old", "success",
                      "memorynew", "memoryrefnew", "memoryrefoffest", "memoryrefget", "memoryrefset!",
                      "memoryref_isassigned", "pointerref", "pointerset", "fence",
                      "add_ptr", "sub_ptr", "invoke: argument type error", "Expr"])
        sym(e, s)
    end
    foreach(t -> jtype(e, t), (Core.ConcurrencyViolationError, OutOfMemoryError))
    # `Expr.args` is a `Vector{Any}`: the runtime allocates it and its memory.
    foreach(t -> jtype(e, t), (Expr, Vector{Any}, Memory{Any}, MemoryRef{Any}))
    roles = [
        :any => Any, :tuple => Tuple, :namedTuple => NamedTuple, :dataType => DataType,
        :unionAll => UnionAll, :union => Union, :typeofBottom => Core.TypeofBottom,
        :typeofVararg => Core.TypeofVararg, :typeVar => TypeVar, :symbol => Symbol,
        :typeName => Core.TypeName,
        :string => String, :module_ => Module, :simpleVector => Core.SimpleVector,
        :nothing => Nothing, :bool => Bool, :int8 => Int8, :int16 => Int16,
        :int32 => Int32, :int64 => Int64, :int128 => Int128, :uint8 => UInt8,
        :uint16 => UInt16, :uint32 => UInt32, :uint64 => UInt64, :uint128 => UInt128,
        :float16 => Float16, :float32 => Float32, :float64 => Float64, :char => Char,
        :function => Function, :builtin => Core.Builtin,
        :intrinsicFunction => Core.IntrinsicFunction, :box => Core.Box,
        :genericMemory => Core.GenericMemory, :genericMemoryRef => Core.GenericMemoryRef,
        :array => Array, :ptr => Ptr, :methodError => MethodError, :typeError => TypeError,
        :undefVarError => UndefVarError, :boundsError => BoundsError,
        :divideError => DivideError, :inexactError => InexactError,
        :overflowError => OverflowError, :argumentError => ArgumentError,
        :errorException => ErrorException, :fieldError => FieldError, :undefRefError => UndefRefError,
        :expr => Expr, :binding => Core.Binding, :bindingPartition => Core.BindingPartition,
        :globalRef => GlobalRef, :pair => Pair, :method_ => Method,
    ]
    fields = ["$k := $(nameid(e, Base.unwrap_unionall(t).name))" for (k, t) in roles]
    push!(fields, "type_ := $(nameid(e, Type.body.name))")
    push!(fields, "typeUniverse := $(jtype(e, Type))")
    push!(fields, "iterateFn := some $(value(e, iterate))")
    "{ " * join(fields, ", ") * " }"
end

function builtin_types(e)
    seen = Set{Symbol}()
    result = String[]
    for mod in (Core, Core.Intrinsics), n in names(mod; all=true)
        isdefined(mod, n) || continue
        x = getfield(mod, n)
        x isa Core.Builtin || x isa Core.IntrinsicFunction || continue
        name = nameof(x)
        sym(e, name)
        name in seen && continue
        push!(seen, name)
        push!(result, "(.«$name», $(jtype(e, typeof(x))))")
    end
    result
end

"""Request constructor buckets for, and export the runtime metadata of, every
concrete type in an inferred specialization's signature: types the code builds at run
time (`Memory{T}` from `apply_type`) appear there as constructor arguments."""
function collect_spec_types!(e, t)
    if t isa UnionAll
        collect_spec_types!(e, t.body)
    elseif is_type_wrapper(t)
        collect_spec_types!(e, wrapped_type(t))
    elseif t isa DataType
        if isconcretetype(t)
            push!(e.wanted, (:ctor, t.name))
            jtype(e, t)
        end
        for p in t.parameters
            (p isa Type || p isa TypeVar) && collect_spec_types!(e, p)
        end
    elseif t isa Union
        foreach(x -> collect_spec_types!(e, x), Base.uniontypes(t))
    end
end

"""Intern the bindings `Base.show_type_name` (base/show.jl) reads to print type name
`tn`: its name and its singleton name in its module (`check_world_bounded`,
`is_global_function`) and in `Main`, the module it prints types relative to by default
(`isvisible`)."""
function intern_shown_bindings!(e, tn)
    names = [tn.name]
    isdefined(tn, :singletonname) && tn.singletonname !== tn.name && push!(names, tn.singletonname)
    for m in (tn.module, Main), s in names
        intern!(e.globals, e.globalids, GlobalRef(m, s))
    end
end

function callcase(e, label, f, args)
    observed = try
        (:returned, Base.invokelatest(f, args...))
    catch err
        (:threwType, typeof(err))
    end
    r = observed[1] === :returned ? "(.returned $(value(e, observed[2])))" : "(.threwType $(jtype(e, observed[2])))"
    "{ label := $(leanstr(label)), f := $(value(e, f)), args := $(list(value(e, x) for x in args)), julia := $r }"
end

"""The key of `key`'s bucket in `World.table`; mirrors `BucketKey.index` in Julia2Lean/Syntax.lean."""
function bucketindex(e, key)
    k, n = key
    k === :ctorAny ? 0 : k === :fn ? 2 * nameid(e, n) + 1 : 2 * nameid(e, n) + 2
end

"""Where a world's Lean files go: the folder, and the prefixes of their module names and of
the names they define. Only a `compiled` world can be run by Lean's `#eval`; the kernel needs
no compiled code."""
struct Target
    dir::String
    modules::String
    namespace::String
    compiled::Bool
end

function emitfile(target, filename, imports, lines)
    open(joinpath(target.dir, filename * ".lean"), "w") do io
        for i in imports
            println(io, "import $i")
        end
        # Long literals (a bucket of hundreds of method ids) nest deeper than Lean's default limit.
        println(io, "\nset_option maxRecDepth 100000\n\nopen J2L\nnamespace $(target.namespace)\n")
        foreach(line -> println(io, target.compiled ? "" : "noncomputable ", line), lines)
        println(io, "\nend $(target.namespace)")
    end
    "$(target.modules).$filename"
end

"""Emit `lines` as files of `size` definitions. In a `chain`, each file imports the one
before it, for definitions that use earlier ones; otherwise Lean can read the files in
parallel. Returns the modules to import for all of them."""
function emitchunks(target, prefix, lines; imports=["Julia2Lean.Syntax"], size=100, chain=true)
    paths = String[]
    for (i, first) in enumerate(1:size:length(lines))
        filename = prefix * lpad(i, 3, '0')
        imp = isempty(paths) || !chain ? imports : [last(paths)]
        push!(paths, emitfile(target, filename, imp, lines[first:min(first+size-1, end)]))
    end
    isempty(paths) ? imports : chain ? [last(paths)] : paths
end

"""Emit `terms` as files of `size` entries, each list ending in the next file's list
(`%[a, b | next]`), so the Lean kernel walks the whole list without reducing `++`.
Returns the name and module path of the first part, or `nothing` if `terms` is empty."""
function emitchain(target, prefix, terms, ty, imports; size=100)
    head = nothing
    starts = collect(1:size:length(terms))
    for (i, first) in Iterators.reverse(enumerate(starts))
        name = prefix * string(i)
        tail = head === nothing ? "[]" : head[1]
        imp = head === nothing ? imports : [head[2]]
        elems = join(terms[first:min(first+size-1, end)], ", ")
        path = emitfile(target, uppercasefirst(name), imp, ["def $name : List $ty := %[$elems | $tail]"])
        head = (name, path)
    end
    head
end

"""Emit `terms` as files of `size` entries that Lean can read in parallel: each defines a
function that puts its entries in front of a list. Returns the term for the whole list and
the files' module paths."""
function emitlist(target, prefix, terms, ty, imports; size)
    starts = 1:size:length(terms)
    paths = map(enumerate(starts)) do (i, first)
        elems = join(terms[first:min(first+size-1, end)], ", ")
        emitfile(target, uppercasefirst(prefix) * string(i), imports, ["def $prefix$i (rest : List $ty) : List $ty := %[$elems | rest]"])
    end
    foldr((i, rest) -> "($prefix$i $rest)", eachindex(starts); init="[]"), paths
end

"""Emit the `IdMap` of `entries` (`(key, term)` pairs): every subtree with at most `size`
entries becomes a definition in its own file. Returns the root term, which refers to
those definitions, and the files' module paths."""
function emittrie(target, prefix, entries, ty, imports; size=100)
    paths = String[]
    function build(entries, path)
        isempty(entries) && return ".empty"
        if length(entries) <= size
            name = "$(prefix)_$(path)"
            push!(paths, emitfile(target, uppercasefirst(name), imports, ["def $name : IdMap $ty := $(trieterm(entries))"]))
            return name
        end
        here, zero, one = triesplit(entries)
        "(.node $(option(here)) $(build(zero, path * "0")) $(build(one, path * "1")))"
    end
    build(entries, "r"), paths
end

"""Recorded calls per replay module. Each module is one Lean process, and Lake runs
them in parallel, so a world's replay takes about as long as its slowest part."""
const REPLAY_PART = 25

"""Emit one module per part of the recorded calls (the `calls<i>` lists of
`emitchain`), each replaying that part, under `Replays/<output>/`, and the root
`Replays.lean` that imports the parts of every world."""
function emitreplays(output, ncalls)
    root = joinpath(@__DIR__, "..", "Replays")
    dir = joinpath(root, output)
    rm(dir; force=true, recursive=true)
    mkpath(dir)
    for i in 1:cld(ncalls, REPLAY_PART)
        open(joinpath(dir, "Part" * lpad(i, 3, '0') * ".lean"), "w") do io
            println(io, "import Checks.Report\nimport Gen.$output.World\n\nnamespace J2L.Checks\n")
            println(io, "#eval replay \"$(lowercase(output)) $i\" Gen.$output.world (Gen.$output.calls$i.take $REPLAY_PART).toArray\n")
            println(io, "end J2L.Checks")
        end
    end
    parts = sort!([(w, splitext(f)[1]) for w in readdir(root) if isdir(joinpath(root, w)) for f in readdir(joinpath(root, w)) if endswith(f, ".lean")])
    open(joinpath(root, "..", "Replays.lean"), "w") do io
        foreach(((w, f),) -> println(io, "import Replays.$w.$f"), parts)
    end
end

function translate(script, output; cap=4000)
    VERSION == v"1.13.3" || error("translate with Julia 1.13.3 (julia +1.13.3), not $VERSION")
    started = time()
    Base.include(Main, abspath(script))
    Base.invokelatest(translate_session, output, abspath(script), started; cap=cap)
end

function translate_session(output, script, started; cap=4000)
    allmethods = session_methods()
    scriptmethods = [m for m in allmethods if string(m.file) == script]
    world = Base.get_world_counter()
    seeds, unresolved = dispatched_instances(script, world)
    closure = inferred_closure(Main.J2L_ENTRIES, scriptmethods, seeds, world, cap)
    println("body methods: ", length(closure.bodies), "; inferred specializations: ", length(closure.work))
    dir = joinpath(@__DIR__, "..", "Gen", output)
    mkpath(dir)
    s = export_world(Target(dir, "Gen.$output", "J2L.Gen.$output", true), allmethods, closure, world,
                     e -> ("calls", [callcase(e, c...) for c in Main.J2L_CALLS], "CallCase"))
    root = joinpath(@__DIR__, "..", "Gen")
    worlds = sort!([n for n in readdir(root) if isfile(joinpath(root, n, "World.lean"))])
    open(joinpath(root, "..", "Gen.lean"), "w") do io
        foreach(n -> println(io, "import Gen.$n.World"), worlds)
    end
    ncalls = length(Main.J2L_CALLS)
    emitreplays(output, ncalls)
    elapsed = time() - started
    leanlines = sum(countlines(joinpath(dir, f)) for f in readdir(dir) if endswith(f, ".lean"))
    open(joinpath(dir, "SUMMARY.md"), "w") do io
        println(io, "# $output\n\n- Julia: $(s.info)\n- Architecture: $(Sys.ARCH)\n- Session world: $world\n- Body set: $(s.nbodies)\n- Inferred specializations: $(s.nspecializations)\n- Table methods: $(s.nmethods)\n- Complete buckets: $(s.nbuckets)\n- Type names: $(length(s.e.names))\n- Global bindings: $(length(s.e.globals))\n- Globals without values: $(length(s.e.missing))\n- Heap objects: $(length(s.e.heapdefs))\n- Staged generated specializations: $(s.nstaged)\n- Generated specializations without code: $(length(s.generated))\n- Inferred return types: $(s.nreturns)\n- Recorded calls: $ncalls\n- Generated Lean lines: $leanlines\n- Translation seconds: $(round(elapsed; digits=3))\n- Method worlds: the world range of each method's method-table entry.\n")
        println(io, "- Body discovery: Julia's recorded inference edges, plus every call site of each inferred body that matches at most 4 methods (inference's own limit), from the entry signatures and from the $(length(seeds)) method instances the recorded calls reached through dynamic dispatch when Julia ran them (`$(basename(script)[1:end-3]).dispatches`, written by `observe.jl`). Other calls keep untranslated bodies in complete dispatch tables.\n- Table methods without exported bodies: $(s.nmethods - s.nbodyterms)\n")
        println(io, "## Methods that reached a specialization limit during body discovery\n")
        for (m, limit) in sort!(collect(closure.limited); by=p -> string(first(p)))
            println(io, "- `", m, "`: ", limit)
        end
        println(io)
        println(io, "## Globals without exported values\n")
        foreach(x -> println(io, "- `", x, "`"), s.e.missing)
        println(io, "\n## Generated specializations without code\n")
        foreach(x -> println(io, "- `", x, "`"), s.generated)
        println(io, "\n## Traced dispatches that name no method\n")
        foreach(x -> println(io, "- `", x, "`"), unresolved)
    end
    println("exported $output: $(s.nmethods) methods, $(length(s.e.names)) type names, $ncalls calls, $leanlines Lean lines in $(round(elapsed; digits=2)) seconds")
end

# base/reflection.jl:method_instances and src/gf.c:jl_matching_methods.
# Ask Julia independently of our index. A missing body is safe, a missing
# competitor can change the winner.
function check_dispatch_tables(table, world)
    general = table[(:ctorAny, nothing)]
    for ((kind, name), methods) in table
        callees = kind === :fn ? (name.wrapper,) :
                  kind === :ctor ? (Type{<:name.wrapper},) : (Union, Core.TypeofBottom, Core.TypeofVararg)
        for callee in callees, match in Base._methods_by_ftype(Tuple{callee, Vararg{Any}}, -1, world)
            m = match.method
            m in methods && continue
            if kind === :ctor
                m in general && continue
                # Type{<:A} also finds constructors of A's subtypes. Only skip a
                # match if Julia narrowed every alternative to another family.
                if isabstracttype(name.wrapper)
                    f = Base.unwrap_unionall(match.spec_types).parameters[1]
                    other = true
                    for t in Base.uniontypes(Base.unwrap_unionall(f))
                        c = Base.unwrap_unionall(t)
                        head = is_type_wrapper(c) ? constructor_head(wrapped_type(c)) : nothing
                        other &= head !== nothing && head !== name
                    end
                    other && continue
                end
            end
            error("incomplete dispatch table for $callee: missing method $m")
        end
    end
end

"""Write the Lean files of the world that `closure` (`inferred_closure`) needs, with `world`
defined in `World.lean`. `recorded(e)` gives one more list to define there, exported with the
session's mutable objects as they were before it ran: its name, its terms and their type."""
function export_world(target, allmethods, closure, world, recorded; objects=true, largest=typemax(Int))
    (; bodies, work, queries) = closure
    worlds = entry_worlds()
    unbucketed = [m for m in allmethods if isempty(method_buckets(m))]
    isempty(unbucketed) || error("methods outside every dispatch bucket would never be dispatched: $(first(unbucketed, 5))")
    e = Exporter()
    e.objects, e.largest = objects, largest
    wk = known_types(e)
    builtins = builtin_types(e)
    for mi in work
        collect_spec_types!(e, mi.specTypes)
        union!(e.wanted, first_buckets(Base.unwrap_unionall(mi.specTypes).parameters[1]))
    end
    for m in bodies
        union!(e.wanted, method_buckets(m))
    end
    bodyterms = Dict{Method, String}()
    simd = Tuple{Method, Int, UnitRange{Int}}[]
    function lowered(m, stage, src)
        for range in simd_bodies(src.code)
            push!(simd, (m, stage, range))
        end
        codeinfo(e, src)
    end
    # Per generated method: (specialization types, lowered code) for each specialization
    # in the closure, as compiled Julia retrieves it.
    stagedterms = Dict{Method, Vector{Tuple{String, String}}}()
    generated = String[]
    for m in allmethods
        m in bodies || continue
        if isdefined(m, :generator) && m.generator !== nothing
            for mi in work
                mi.def === m || continue
                src = Core.Compiler.retrieve_code_info(mi, world)
                if src isa Core.CodeInfo
                    stages = get!(stagedterms, m, Tuple{String, String}[])
                    push!(stages, (jtype(e, mi.specTypes), lowered(m, length(stages)+1, src)))
                else
                    push!(generated, string(mi))
                end
            end
        else
            src = Base.uncompressed_ir(m)
            src isa Core.CodeInfo || error("no lowered CodeInfo for $m")
            bodyterms[m] = lowered(m, 0, src)
        end
    end
    # What `Compiler.return_type` answers for each signature the inferred bodies ask about:
    # Julia's inference run on it, as compiled code folds the call at compile time.
    returnterms = ["($(jtype(e, sig)), $(jtype(e, Base._return_type(sig, world))))"
                   for sig in sort!(collect(queries); by=string) if sig isa DataType]
    # Global values and binding objects, and the heap they reach, as the session holds
    # them before the recorded calls run: every replayed call starts from this state.
    globalterms = String[]
    while length(globalterms) < length(e.globals)
        push!(globalterms, globaldef(e, e.globals[length(globalterms)+1]))
    end
    # src/jloptions.h and base/options.jl: unsafe_load reads the C struct,
    # including its padding. Preserve nulls and pointer equality, never a process
    # address. Non-null pointers name opaque objects outside the modelled heap
    # (Runtime/Core.lean:opaqueBase).
    cglobals = Tuple{Int,Int}[]
    if haskey(e.symbolids, :jl_options)
        bytes = Memory{UInt8}(undef, sizeof(Base.JLOptions))
        GC.@preserve bytes unsafe_copyto!(pointer(bytes), cglobal(:jl_options, UInt8), length(bytes))
        pointers = Dict{Ptr{Cvoid}, UInt}()
        opts = Base.JLOptions()
        for i in 1:fieldcount(Base.JLOptions)
            p = getfield(opts, i)
            p isa Ptr && p != C_NULL || continue
            token = get!(pointers, Ptr{Cvoid}(p), 0x0000015a5a5a0000 + 16 * length(pointers))
            GC.@preserve bytes unsafe_store!(Ptr{UInt}(pointer(bytes) + fieldoffset(Base.JLOptions, i)), token)
        end
        push!(cglobals, (sym(e, :jl_options), heapobject!(e, bytes)))
    end
    # No finalizers are pending in the single-task model (src/gc-common.c).
    if haskey(e.symbolids, :jl_gc_have_pending_finalizers)
        bytes = fill!(Memory{UInt8}(undef, sizeof(Cint)), 0)
        push!(cglobals, (sym(e, :jl_gc_have_pending_finalizers), heapobject!(e, bytes)))
    end
    listname, listterms, listtype = recorded(e)
    # Only discovery from exported bodies/constants controls which tables are requested.
    # Only concrete function types occur as dispatch types. Querying an abstract
    # one would include every subtype's own methods as well.
    filter!(k -> k[1] !== :fn || !isabstracttype(k[2].wrapper), e.wanted)
    table = Dict{Tuple{Symbol, Any}, Vector{Method}}(k => Method[] for k in e.wanted)
    # A call overload declared on an abstract type participates in dispatch for
    # every exported concrete subtype, including competition with its own overloads.
    buckets = IdDict{Method, Vector{Tuple{Symbol, Any}}}()
    for m in allmethods
        slots = method_buckets(m)
        for (kind, name) in slots
            kind === :fn && isabstracttype(name.wrapper) || continue
            for k in e.wanted
                k[1] === :fn && !isabstracttype(k[2].wrapper) && k[2].wrapper <: name.wrapper || continue
                k in slots || push!(slots, k)
            end
        end
        # candidateMethods concatenates the two lists on a constructor call.
        (:ctorAny, nothing) in slots && filter!(k -> k[1] !== :ctor, slots)
        for k in slots
            haskey(table, k) || continue
            push!(table[k], m)
            buckets[m] = slots
        end
    end
    check_dispatch_tables(table, world)
    e.tables_done = true
    selected = [m for m in allmethods if haskey(buckets, m)]
    ids = Dict(m => i-1 for (i, m) in enumerate(selected))
    methodterms = String[]
    for (i, m) in enumerate(selected)
        peers = Set{Method}()
        for k in buckets[m]
            if k[1] === :fn
                union!(peers, get(table, k, Method[]))
            elseif k[1] === :ctor
                union!(peers, get(table, k, Method[]))
                union!(peers, get(table, (:ctorAny, nothing), Method[]))
            elseif k[1] === :ctorAny
                for (key, ms) in table
                    key[1] in (:ctor, :ctorAny) && union!(peers, ms)
                end
            end
        end
        # Of two methods with equal signatures, Julia runs the newer one. `==` compares the bounds of unused variables too.
        precedes(n) = Base.morespecific(m.sig, n.sig) || m.primary_world > n.primary_world && m.sig <: n.sig && n.sig <: m.sig
        more = sort!([ids[n] for n in peers if n !== m && typeintersect(m.sig, n.sig) !== Union{} && precedes(n)])
        sig = jtype(e, m.sig)
        nparams = 0
        s = m.sig
        while s isa UnionAll
            nparams += 1
            s = s.body
        end
        b = haskey(bodyterms, m) ? "some body$(i-1)" : "none"
        staged = list("($t, staged$(i-1)_$k)" for (k, (t, _)) in enumerate(get(stagedterms, m, Tuple{String, String}[])))
        push!(methodterms, "def method$(i-1) : MethodDef := { name := $(leanstr(m)), sig := $sig, nargs := $(m.nargs), isva := $(boolean(m.isva)), nsparams := $nparams, minWorld := $(worlds[m][1]), maxWorld := $(worlds[m][2]), moreSpecificThan := $(list(more)), body := $b, staged := $staged }")
    end
    keys_sorted = sort!(collect(keys(table)); by=k -> (string(k[1]), k[2] === nothing ? "" : string(k[2].module) * "." * string(k[2].name)))
    tableentries = [(bucketindex(e, k), list(ids[m] for m in table[k])) for k in keys_sorted]
    # Type names, DataType entries and globals can each discover more of the others.
    # Each type name also brings the bindings `Base.show_type_name` reads to print it.
    nameterms = String[]
    datatypeterms = String[]
    while length(nameterms) < length(e.names) || length(datatypeterms) < length(e.datatypes) || length(globalterms) < length(e.globals)
        if length(datatypeterms) < length(e.datatypes)
            push!(datatypeterms, datatypedef(e, e.datatypes[length(datatypeterms)+1]))
        elseif length(nameterms) < length(e.names)
            tn = e.names[length(nameterms)+1]
            push!(nameterms, typename(e, tn))
            intern_shown_bindings!(e, tn)
        else
            push!(globalterms, globaldef(e, e.globals[length(globalterms)+1]))
        end
    end
    # Lean looks a type up from the start of this list, for every element of the initial heap.
    first_types = sortperm(e.datatypes; by=!in(e.stored))
    datatypeterms = datatypeterms[first_types]
    typeimports = emitchunks(target, "Types", e.typedefs; size=target.compiled ? 150 : length(e.typedefs))
    # To start Lean for a file takes as long as to read a hundred definitions that need no compiled code.
    larger = target.compiled ? 1 : 4
    bodylines = String[]
    for (i, m) in enumerate(selected)
        haskey(bodyterms, m) && push!(bodylines, "def body$(i-1) : CodeInfo := " * bodyterms[m])
        for (k, (_, term)) in enumerate(get(stagedterms, m, Tuple{String, String}[]))
            push!(bodylines, "def staged$(i-1)_$k : CodeInfo := " * term)
        end
    end
    bodyimports = emitchunks(target, "Bodies", bodylines; imports=typeimports, size=10larger, chain=false)
    methodimports = emitchunks(target, "Methods", methodterms; imports=bodyimports, size=75larger, chain=false)
    imports = copy(methodimports)
    declarations = String[]
    tries = (("names", nameterms, "TypeNameDef"), ("globals", globalterms, "GlobalDef"), ("methods", ["method$i" for i in 0:length(selected)-1], "MethodDef"), ("symbols", [leanstr(s) for s in e.symbols], "String"), ("symbolObjectIds", [string(UInt64(objectid(s))) for s in e.symbols], "Nat"), ("modules", [leanstr(m) for m in e.modules], "String"))
    for (prefix, terms, ty) in tries
        root, paths = emittrie(target, prefix, [(i-1, t) for (i, t) in enumerate(terms)], ty, prefix == "methods" ? methodimports : typeimports; size=100larger)
        append!(imports, paths)
        push!(declarations, "def exported$(uppercasefirst(prefix)) : IdMap $ty := $root")
    end
    root, paths = emittrie(target, "table", tableentries, "(List Nat)", typeimports; size=50larger)
    append!(imports, paths)
    push!(declarations, "def exportedTable : IdMap (List Nat) := $root")
    lists = (("builtins", builtins, "(Builtin × JType)", 25, "exportedBuiltins"), ("datatypes", datatypeterms, "(JType × DataTypeInfo)", 50, "exportedDataTypes"), ("heap", e.heapdefs, "HeapDef", 25, "exportedHeap"), ("returntypes", returnterms, "(JType × JType)", 50, "exportedReturnTypes"), (listname, listterms, listtype, REPLAY_PART, listname))
    for (prefix, terms, ty, size, name) in lists
        if !target.compiled || prefix == "datatypes"
            term, paths = emitlist(target, prefix, terms, ty, typeimports; size=size * larger)
            append!(imports, paths)
            push!(declarations, "def $name : List $ty := $term")
            continue
        end
        head = emitchain(target, prefix, terms, ty, typeimports; size=size)
        head === nothing || push!(imports, head[2])
        push!(declarations, "def $name : List $ty := $(head === nothing ? "[]" : head[1])")
    end
    bindings = sort!([(e.globalids[b.globalref], a) for (b, a) in e.heapids if b isa Core.Binding])
    info = string(VERSION) * " " * string(Base.GIT_VERSION_INFO.commit)
    returnmethod = get(ids, which(Base._return_type, Tuple{Any, DataType}), nothing)
    have_fma_32 = boolean(Core.Intrinsics.have_fma(Float32))
    have_fma_64 = boolean(Core.Intrinsics.have_fma(Float64))
    push!(declarations, "def world : World := { julia := $(leanstr(info)), age := $world, arch := $(leanstr(Sys.ARCH)), haveFma := some ($have_fma_32, $have_fma_64), symbols := exportedSymbols, symbolObjectIds := exportedSymbolObjectIds, modules := exportedModules, typenames := exportedNames, globals := exportedGlobals, methods := exportedMethods, table := exportedTable, builtinTypes := exportedBuiltins, dataTypes := exportedDataTypes, wk := $wk, nextTVar := $(length(e.variables)), heap := exportedHeap, literalBindings := $(list(bindings)), cGlobals := $(list(cglobals)), returnTypeMethod := $(option(returnmethod)), textMethods := $(list(sort!([ids[m] for m in textmethods() if haskey(ids, m)]))), returnTypes := exportedReturnTypes }")
    emitfile(target, "World", unique(imports), declarations)
    (; e, info, generated, ids, simd, nbodies=length(bodies), nspecializations=length(work), nmethods=length(selected),
     nbodyterms=length(bodyterms), nbuckets=length(table), nreturns=length(returnterms),
     nstaged=sum(length, values(stagedterms); init=0))
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) in (2, 3) || error("usage: translate.jl INPUT OUTPUT [BODY_CAP]")
    J2LTranslator.translate(ARGS[1], ARGS[2]; cap=length(ARGS) == 3 ? parse(Int, ARGS[3]) : 4000)
end
