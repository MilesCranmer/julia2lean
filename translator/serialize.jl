struct UnexportableConstant <: Exception
    reason::String
end

mutable struct Exporter
    symbols::Vector{Symbol}
    symbolids::Dict{Symbol, Int}
    modules::Vector{Module}
    moduleids::IdDict{Module, Int}
    names::Vector{Core.TypeName}
    nameids::IdDict{Core.TypeName, Int}
    variables::IdDict{TypeVar, Int}
    types::IdDict{Any, String}
    typedefs::Vector{String}
    globals::Vector{GlobalRef}
    globalids::Dict{GlobalRef, Int}
    wanted::Set{Tuple{Symbol, Any}}
    missing::Vector{String}
    datatypes::Vector{DataType}
    # Mutable objects reachable from global values (`World.heap`), by address. `snapshot`
    # is set while a global value is exported; elsewhere a mutable value is unexportable.
    heapdefs::Vector{String}
    heapids::IdDict{Any, Int}
    snapshot::Bool
    # Whether global values with mutable objects are exported, and the most elements of an array in one.
    objects::Bool
    largest::Int
    # The types of the objects in `heapdefs` and of what they hold.
    stored::IdSet{DataType}
    # Set once the dispatch tables are computed (`request_callable!`).
    tables_done::Bool
end
Exporter() = Exporter(Symbol[], Dict(), Module[], IdDict(), Core.TypeName[], IdDict(), IdDict(), IdDict(), String[], GlobalRef[], Dict(), Set([(:ctorAny, nothing)]), String[], DataType[], String[], IdDict(), false, true, typemax(Int), IdSet{DataType}(), false)

function intern!(items, ids, x)
    get!(ids, x) do
        push!(items, x)
        length(items) - 1
    end
end
sym(e, x) = intern!(e.symbols, e.symbolids, x)
modid(e, x) = intern!(e.modules, e.moduleids, x)
nameid(e, x) = intern!(e.names, e.nameids, x)
leanstr(s) = "\"" * replace(string(s), '\\' => "\\\\", '"' => "\\\"", '\n' => "\\n", '\r' => "\\r", '\t' => "\\t", '\0' => "\\u0000") * "\""
list(xs) = "[" * join(xs, ", ") * "]"
arr(xs) = "#" * list(xs)
boolean(x) = x ? "true" : "false"
option(x) = x === nothing ? "none" : "(some $x)"

"""Split `(key, term)` entries the way `IdMap` stores them (Julia2Lean/IdMap.lean):
key 0 at the node, even keys `k > 0` in the `zero` subtree and odd keys in the `one`
subtree, both under key `k ÷ 2`."""
function triesplit(entries)
    i = findfirst(x -> x[1] == 0, entries)
    here = i === nothing ? nothing : entries[i][2]
    zero = [(k ÷ 2, t) for (k, t) in entries if k > 0 && iseven(k)]
    one = [(k ÷ 2, t) for (k, t) in entries if isodd(k)]
    here, zero, one
end

function trieterm(entries)
    isempty(entries) && return ".empty"
    here, zero, one = triesplit(entries)
    "(.node $(option(here)) $(trieterm(zero)) $(trieterm(one)))"
end

"""The `IdMap` term whose key `i - 1` holds `terms[i]`."""
idmap(terms) = trieterm([(i - 1, t) for (i, t) in enumerate(terms)])

function tvar(e, v)
    id = get!(e.variables, v) do
        length(e.variables)
    end
    "(.mk $id $(sym(e, v.name)) $(jtype(e, v.lb)) $(jtype(e, v.ub)))"
end

function jparam(e, p)
    p isa Type || p isa TypeVar || p isa Core.TypeofVararg ? "(.ty $(jtype(e, p)))" : "(.val $(value(e, p)))"
end

function jtype(e, t)
    haskey(e.types, t) && return e.types[t]
    text = if t === Union{}
        ".bottom"
    elseif t isa TypeVar
        id = get!(e.variables, t) do
            length(e.variables)
        end
        "(.var $id)"
    elseif t isa UnionAll
        "(.unionAll $(tvar(e, t.var)) $(jtype(e, t.body)))"
    elseif t isa Union
        "(.union $(list(jtype(e, x) for x in Base.uniontypes(t))))"
    elseif t isa Core.TypeofVararg
        elt = isdefined(t, :T) ? jtype(e, t.T) : nothing
        n = isdefined(t, :N) ? jparam(e, t.N) : nothing
        "(.vararg $(option(elt)) $(option(n)))"
    elseif t isa DataType
        Base.has_free_typevars(t) || push!(e.datatypes, t)
        "(.dt $(nameid(e, t.name)) $(list(jparam(e, p) for p in t.parameters)))"
    else
        error("unsupported type object $(typeof(t)): $t")
    end
    id = length(e.typedefs)
    ref = "ty$id"
    push!(e.typedefs, "def $ref : JType := $text")
    e.types[t] = ref
    ref
end

"""The identity hash of `t`, or `nothing` if each Julia session has another one. It contains the build id of the module of
each type in `t` (src/datatype.c:jl_new_typename_in), which is a clock and a random number for a new module
(src/module.c:jl_new_module__). `Main` is not new: it comes with Julia."""
identityhash(t) = hasnewtype(t) ? nothing : "$(UInt64(objectid(t)))"

isnewmodule(m) = m !== Main && Base.moduleroot(m) === Main
hasnewtype(x::Core.TypeName) = isnewmodule(x.module)
hasnewtype(x::TypeVar) = hasnewtype(x.lb) || hasnewtype(x.ub)
hasnewtype(x::UnionAll) = hasnewtype(x.var) || hasnewtype(x.body)
hasnewtype(x::Union) = any(hasnewtype, Base.uniontypes(x))
hasnewtype(x::Core.TypeofVararg) = any(i -> isdefined(x, i) && hasnewtype(getfield(x, i)), 1:2)
hasnewtype(x::DataType) = hasnewtype(x.name) || any(hasnewtype, x.parameters)
hasnewtype(x) = hasnewtype(typeof(x)) || any(i -> isdefined(x, i) && hasnewtype(getfield(x, i)), 1:nfields(x))

"""The `World.dataTypes` entry of `t`: its `flags` field, the `Base.DataTypeLayout`
its `layout` pointer points to, the field descriptors stored right after that struct
(`jl_fielddesc8/16/32_t`, chosen by the layout's `fielddesc_type` bits), and whether
`instance` is set, all read from Julia's runtime data."""
function datatypedef(e, t::DataType)
    layout = nothing
    fields = String[]
    if t.layout != C_NULL
        L = unsafe_load(convert(Ptr{Base.DataTypeLayout}, t.layout))
        layout = value(e, L)
        kind = (L.flags >> 1) & 0x3
        kind == 3 && error("foreign layout of $t")
        W = (UInt8, UInt16, UInt32)[kind+1]
        base = convert(Ptr{W}, t.layout + sizeof(Base.DataTypeLayout))
        for i in 1:L.nfields
            word = unsafe_load(base, 2i - 1)
            offset = unsafe_load(base, 2i)
            push!(fields, "{ isptr := $(boolean(isodd(word))), size := $(Int(word >> 1)), offset := $(Int(offset)) }")
        end
    end
    "($(jtype(e, t)), { flags := $(value(e, t.flags)), layout := $(option(layout)), fields := $(list(fields)), hasInstance := $(boolean(isdefined(t, :instance))), storedInline := $(boolean(Base.allocatedinline(t))), objectId := $(option(identityhash(t))) })"
end

"""Request the dispatch bucket that calling `x` uses: its constructor bucket if `x` is a
type, its function bucket if `x` is a function. Once `e.tables_done` is set the tables
are already computed, so requests are dropped: a value exported after that point (such
as the bindings exported for the type names) has a bucket only if an earlier request
made one, and a call to it reaches a bucket that was not exported, which the runtime
reports as a gap (`candidateMethods` in Julia2Lean/Runtime/Machine.lean)."""
function request_callable!(e, x)
    e.tables_done && return
    if x isa Type
        head = constructor_head(x)
        head === nothing || push!(e.wanted, (:ctor, head))
    elseif x isa Function && !(x isa Core.Builtin || x isa Core.IntrinsicFunction)
        push!(e.wanted, (:fn, typeof(x).name))
    end
end

function value(e, x)
    request_callable!(e, x)
    # A quoted GlobalRef contains the binding itself (src/module.c:jl_new_globalref).
    # A later jl_get_module_binding must return this same heap object.
    if x isa Core.Binding
        isdefined(x, :backedges) && throw(UnexportableConstant("binding backedges"))
        isdefined(x, :value) && throw(UnexportableConstant("nonconstant binding value"))
        intern!(e.globals, e.globalids, x.globalref)
    end
    if x isa Core.Builtin || x isa Core.IntrinsicFunction
        return "(.builtin .«$(nameof(x))»)"
    elseif x isa TypeVar
        return "(.tvar $(tvar(e, x)))"
    elseif x isa Core.TypeName
        return "(.typeName $(nameid(e, x)))"
    elseif x isa Type || x isa Core.TypeofVararg
        return "(.type_ $(jtype(e, x)))"
    elseif x isa Symbol
        return "(.sym $(sym(e, x)))"
    elseif x isa String
        return "(.str $(list(Int(b) for b in codeunits(x))))"
    elseif x isa Module
        return "(.module_ $(modid(e, x)))"
    elseif x isa Core.SimpleVector
        return "(.svec $(list(value(e, y) for y in x)))"
    end
    t = typeof(x)
    e.snapshot && push!(e.stored, t)
    if isprimitivetype(t)
        x isa Ptr && x != C_NULL && throw(UnexportableConstant("pointer into the Julia process"))
        n = sizeof(t)
        u = n == 1 ? UInt8 : n == 2 ? UInt16 : n == 4 ? UInt32 : n == 8 ? UInt64 : n == 16 ? UInt128 : nothing
        bits = if u !== nothing
            BigInt(reinterpret(u, x))
        else
            bytes = reinterpret(NTuple{n, UInt8}, x)
            ordered = ENDIAN_BOM == 0x04030201 ? reverse(bytes) : bytes
            foldl((acc, byte) -> (acc << 8) | byte, ordered; init=BigInt(0))
        end
        return "(.bits $(jtype(e, t)) $(8n) (BitVec.ofNat $(8n) $bits))"
    end
    x isa GenericMemoryRef && throw(UnexportableConstant("memory reference outside a heap object field"))
    if ismutabletype(t)
        e.snapshot || throw(UnexportableConstant("mutable value of type $t"))
        return "(.obj $(heapobject!(e, x)))"
    end
    fs = String[]
    for i in 1:fieldcount(t)
        isdefined(x, i) || throw(UnexportableConstant("undefined field $i of $t"))
        push!(fs, value(e, getfield(x, i)))
    end
    "(.struct_ $(jtype(e, t)) $(list(fs)))"
end

"""The `World.heap` address of mutable object `x`, exporting it, and every mutable
object its fields or elements reach, on first use: one Julia object is one address."""
function heapobject!(e, x)
    haskey(e.heapids, x) && return e.heapids[x]
    a = length(e.heapdefs)
    e.heapids[x] = a
    push!(e.heapdefs, "")
    e.heapdefs[a+1] = heapdef(e, x)
    a
end

function heapdef(e, x)
    t = typeof(x)
    if x isa GenericMemory
        length(x) > e.largest && throw(UnexportableConstant("$t with $(length(x)) elements"))
        instance = isdefined(t, :instance) && t.instance === x
        # src/genericmemory.c:jl_ptr_to_genericmemory can wrap an empty foreign
        # buffer in a distinct object, even though ordinary empty memories share one.
        isempty(x) && !instance && throw(UnexportableConstant("$t with a distinct empty buffer"))
        # src/staticdata.c copies each image memory's bytes into the image.
        # For other memories, follow src/julia.h:jl_genericmemory_how. Inline
        # data starts at JL_SMALL_BYTE_ALIGNMENT and has no owner slot.
        if !instance && ccall(:jl_object_in_image, UInt8, (Any,), x) == 0
            GC.@preserve x begin
                obj = pointer_from_objref(x)
                if getfield(x, :ptr) != obj + 16 && ccall(:jl_genericmemory_data_owner, Ptr{Cvoid}, (Any,), x) != obj
                    throw(UnexportableConstant("$t wraps memory it does not own"))
                end
            end
        end
        eltype(t) isa DataType && push!(e.stored, eltype(t))
        elems = [isassigned(x, i) ? "(some $(value(e, x[i])))" : "none" for i in 1:length(x)]
        return "(.memory $(jtype(e, t)) $(list(elems)))"
    end
    fs = map(1:fieldcount(t)) do i
        isdefined(x, i) || return "none"
        f = getfield(x, i)
        f isa GenericMemoryRef || return "(some (.val $(value(e, f))))"
        "(some (.memoryRef $(heapobject!(e, f.mem)) $(Base.memoryrefoffset(f))))"
    end
    "(.struct_ $(jtype(e, t)) $(list(fs)))"
end

function arg(e, x)
    if x isa Core.SSAValue
        "(.ssa $(x.id))"
    elseif x isa Core.SlotNumber || x isa Core.Argument
        "(.slot $(getfield(x, 1)))"
    elseif x isa GlobalRef
        "(.global_ $(intern!(e.globals, e.globalids, owningref(x))))"
    elseif x isa Expr
        "(.untranslated $(leanstr("nested operand expression: $x")))"
    else
        literal(e, x isa QuoteNode ? x.value : x)
    end
end

"""A literal operand. Lowered code holds one object per literal, so evaluating a
mutable literal (a quoted `Expr`) yields that same object every time: it is a
`World.heap` object."""
function literal(e, x)
    try
        "(.lit $(snapshotvalue(e, x)))"
    catch err
        err isa UnexportableConstant || rethrow()
        "(.untranslated $(leanstr("unexported literal: " * err.reason)))"
    end
end

function rhs(e, x)
    x isa Expr || return "(.arg $(arg(e, x)))"
    a = x.args
    h = x.head
    if h === :call
        "(.call $(arg(e, a[1])) $(list(arg(e, y) for y in a[2:end])))"
    elseif h === :new
        "(.new_ $(arg(e, a[1])) $(list(arg(e, y) for y in a[2:end])))"
    elseif h === :splatnew
        "(.splatnew $(arg(e, a[1])) $(arg(e, a[2])))"
    elseif h === :static_parameter
        "(.staticParam $(a[1]))"
    elseif h === :the_exception
        ".theException"
    elseif h === :isdefined && a[1] isa Core.SlotNumber
        "(.isdefinedSlot $(a[1].id))"
    elseif h === :isdefined && a[1] isa GlobalRef
        "(.isdefinedGlobal $(intern!(e.globals, e.globalids, owningref(a[1]))))"
    elseif h === :isdefined && a[1] isa Expr && a[1].head === :static_parameter
        "(.isdefinedStaticParam $(a[1].args[1]))"
    elseif h === :boundscheck
        "(.boundscheck $(isempty(a) ? "none" : option(boolean(a[1]))))"
    elseif h === :foreigncall
        # Julia 1.13.3's lowering writes every target as `(name,)` or `(name, library)`.
        target = a[1]
        target isa Expr && target.head === :tuple && length(target.args) in (1, 2) ||
            error("unexpected foreign target: $target")
        unquote(y) = y isa QuoteNode ? y.value : y
        name = unquote(target.args[1])
        lib = length(target.args) == 2 ? leanstr(unquote(target.args[2])) : nothing
        nargs = length(a[3])
        "(.foreigncall $(leanstr(name)) $(option(lib)) $(jtype(e, a[2])) $(list(arg(e, y) for y in a[6:5+nargs])))"
    elseif h === :gc_preserve_begin
        "(.gcPreserveBegin $(list(arg(e, y) for y in a)))"
    elseif h === :gc_preserve_end
        "(.gcPreserveEnd $(arg(e, a[1])))"
    elseif h === :copyast
        "(.copyast $(arg(e, a[1])))"
    else
        "(.other $(leanstr(h)))"
    end
end

function statement(e, st)
    if st === nothing || st isa LineNumberNode
        ".nop"
    elseif st isa Core.GotoNode
        "(.goto $(st.label))"
    elseif st isa Core.GotoIfNot
        "(.gotoIfNot $(arg(e, st.cond)) $(st.dest))"
    elseif st isa Core.ReturnNode
        isdefined(st, :val) ? "(.ret $(arg(e, st.val)))" : ".unreachable"
    elseif st isa Core.NewvarNode
        "(.newvar $(st.slot.id))"
    elseif st isa Core.EnterNode
        scope = !isdefined(st, :scope) || st.scope === nothing ? nothing : arg(e, st.scope)
        "(.enter $(st.catch_dest) $(option(scope)))"
    elseif st isa Expr && st.head === :(=)
        st.args[1] isa Core.SlotNumber || error("non-slot assignment: $st")
        "(.assign $(st.args[1].id) $(rhs(e, st.args[2])))"
    elseif st isa Expr && st.head === :leave
        "(.leave $(list(arg(e, x) for x in st.args)))"
    elseif st isa Expr && st.head === :pop_exception
        "(.popException $(arg(e, st.args[1])))"
    elseif st isa Expr && st.head in (:meta, :loopinfo)
        ".nop"
    else
        "(.eval $(rhs(e, st)))"
    end
end

function discover!(e, x)
    if x isa GlobalRef
        intern!(e.globals, e.globalids, owningref(x))
    elseif x isa Expr
        foreach(y -> discover!(e, y), x.args)
    elseif x isa QuoteNode
        request_callable!(e, x.value)
    elseif x isa Core.ReturnNode && isdefined(x, :val)
        discover!(e, x.val)
    elseif x isa Core.GotoIfNot
        discover!(e, x.cond)
    elseif x isa Core.EnterNode && isdefined(x, :scope)
        discover!(e, x.scope)
    else
        request_callable!(e, x)
    end
end

"""The constant an operand of `code` denotes, or `nothing` if it is not a compile-time
constant. A qualified read of a `const` binding (`getproperty`, `getglobal`, or
`getfield`, which `Core` calls `getproperty`) is constant when the module and name are,
as in the chain `Base.Core`, `.Intrinsics`, `.ctlz_int`."""
function operand_constant(code, x)
    while x isa Core.SSAValue
        x = code[x.id]
    end
    x isa QuoteNode && return Some(x.value)
    if x isa GlobalRef
        return isdefined(x.mod, x.name) && isconst(x.mod, x.name) ? Some(getglobal(x.mod, x.name)) : nothing
    end
    if x isa Expr && x.head === :call && length(x.args) == 3
        f, m, s = (operand_constant(code, y) for y in x.args)
        (f === nothing || m === nothing || s === nothing) && return nothing
        f, m, s = something(f), something(m), something(s)
        if f in (getproperty, getglobal, getfield) && m isa Module && s isa Symbol && isdefined(m, s) && isconst(m, s)
            return Some(getglobal(m, s))
        end
        return nothing
    end
    x isa Expr || x isa Core.SlotNumber || x isa Core.Argument ? nothing : Some(x)
end

"""Lowering keeps `M.name` as `getproperty(M, :name)` (in `Core`, `getfield(M, :name)`),
which the runtime resolves with `getglobal(M, :name)`. Export every defined binding read
that way, and every binding tested with `isdefinedglobal(M, :name, ...)` or
`isdefined(M, :name, ...)` (defined or not), with constant `M` and `name`, keyed by `M`
as accessed (an imported binding is owned by another module)."""
function discover_qualified_reads!(e, code)
    for st in code
        st isa Expr && st.head === :(=) && (st = st.args[2])
        st isa Expr && st.head === :call && length(st.args) >= 3 || continue
        f, m, s = (operand_constant(code, y) for y in st.args[1:3])
        (f === nothing || m === nothing || s === nothing) && continue
        f, m, s = something(f), something(m), something(s)
        reads = f in (getproperty, getglobal, getfield) && length(st.args) == 3
        if m isa Module && s isa Symbol && (f in (isdefinedglobal, isdefined) || (reads && isdefined(m, s)))
            intern!(e.globals, e.globalids, GlobalRef(m, s))
        end
    end
end

function codeinfo(e, ci::Core.CodeInfo)
    foreach(x -> discover!(e, x), ci.code)
    discover_qualified_reads!(e, ci.code)
    stmts = [statement(e, x) for x in ci.code]
    flags = [boolean((f & 0x01) != 0) for f in ci.ssaflags]
    "{ code := $(idmap(stmts)), inbounds := $(arr(flags)), slotNames := $(arr(sym(e, s) for s in ci.slotnames)), propagateInbounds := $(boolean(ci.propagate_inbounds)) }"
end

const SPECIAL_NAMES = Set([:Tuple, :DataType, :UnionAll, :Union, :TypeofBottom, :TypeofVararg, :TypeVar, :Symbol, :String, :Module, :SimpleVector, :GenericMemory, :GenericMemoryRef, :IntrinsicFunction])
function typename(e, tn)
    wrapper = tn.wrapper
    params = String[]
    while wrapper isa UnionAll
        push!(params, tvar(e, wrapper.var))
        wrapper = wrapper.body
    end
    wrapper isa DataType || error("type-name wrapper is not a datatype: $tn")
    kind = if tn.name in SPECIAL_NAMES && tn.module in (Core, Base)
        ".special"
    elseif isabstracttype(wrapper)
        ".abstract"
    elseif isprimitivetype(wrapper)
        "(.primitive $(8sizeof(wrapper)))"
    else
        "(.struct_ $(boolean(ismutabletype(wrapper))))"
    end
    fields = isdefined(wrapper, :types) ? collect(wrapper.types) : Any[]
    fieldnames = collect(tn.names)
    constfields = [i for i in eachindex(fieldnames) if Base.isconst(wrapper, i)]
    atomicfields = [i for i in eachindex(fieldnames) if Base.isfieldatomic(wrapper, i)]
    "{ name := $(leanstr("$(tn.module).$(tn.name)")), params := $(list(params)), super := $(jtype(e, wrapper.super)), kind := $kind, fieldNames := $(list(sym(e, s) for s in fieldnames)), fieldTypes := $(list(jtype(e, t) for t in fields)), constFields := $(list(constfields)), atomicFields := $(list(atomicfields)), nInitialized := $(max(0, length(fields) - Int(tn.n_uninitialized))), " *
    "metadata := some { symbol := $(sym(e, tn.name)), singletonName := $(sym(e, tn.singletonname)), module_ := $(modid(e, tn.module)), " *
    "flags := $(Int(tn.flags)), maxMethods := $(Int(tn.max_methods)), constpropHeuristic := $(Int(tn.constprop_heuristic)), concreteOnly := $(boolean(tn.concrete_only)), objectId := $(option(identityhash(tn))) } }"
end

"""The value of `x`, with every mutable object it reaches joining `World.heap` at its
address. If any part of `x` cannot be exported, the heap objects added for it are
removed and the `UnexportableConstant` propagates."""
function snapshotvalue(e, x)
    mark = length(e.heapdefs)
    e.snapshot = e.objects
    try
        value(e, x)
    catch err
        if err isa UnexportableConstant
            resize!(e.heapdefs, mark)
            filter!(p -> p.second < mark, e.heapids)
        end
        rethrow()
    finally
        e.snapshot = false
    end
end

"""A global binding with its value and binding object; a value that cannot be exported
leaves the binding without one. Globals that translated code names are exported before
the recorded calls run, the ones named by exported type names after them
(`translate_session`)."""
function globaldef(e, g)
    v = nothing
    if isdefined(g.mod, g.name) && isconst(g.mod, g.name)
        x = getfield(g.mod, g.name)
        request_callable!(e, x)
        try
            v = snapshotvalue(e, x)
        catch err
            err isa UnexportableConstant || rethrow()
            push!(e.missing, "$(g.mod).$(g.name): $(err.reason)")
        end
    else
        push!(e.missing, "$(g.mod).$(g.name): nonconstant or undefined binding")
    end
    bound, here = isdefinedglobal(g.mod, g.name), isdefinedglobal(g.mod, g.name, false)
    constant = isconst(g.mod, g.name)
    "{ mod := $(modid(e, g.mod)), name := $(sym(e, g.name)), value := $(option(v)), " *
        "bound := $(boolean(bound)), boundHere := $(boolean(here)), constant := $(boolean(constant)), " *
        "binding := $(option(bindingdef(e, g))) }"
end

"""The binding object of `g` (src/julia.h:jl_binding_t) after `globaldef`'s queries,
which resolve it, or `nothing` when the module has none (`jl_get_module_binding` with
`alloc = 0` returns NULL). Its partitions are the chain from `partitions` along `next`,
each with its whole `kind` word (kind and flags)."""
function bindingdef(e, g)
    p = ccall(:jl_get_module_binding, Ptr{Cvoid}, (Any, Any, Cint), g.mod, g.name, 0)
    p == C_NULL && return nothing
    b = unsafe_pointer_to_objref(p)::Core.Binding
    parts = String[]
    bpart = isdefined(b, :partitions) ? b.partitions : nothing
    while bpart !== nothing
        push!(parts, "{ kind := $(Int128(bpart.kind)), minWorld := $(Int128(bpart.min_world)), maxWorld := $(Int128(bpart.max_world)), restriction := $(restriction(e, bpart)) }")
        bpart = isdefined(bpart, :next) ? bpart.next : nothing
    end
    "{ flags := $(Int(b.flags)), hasValue := $(boolean(isdefined(b, :value))), hasBackedges := $(boolean(isdefined(b, :backedges))), partitions := $(list(parts)) }"
end

"""The `restriction` of a binding partition: a binding (an import) as the global id of
that binding's own `globalref`, interned without following imports with `owningref` so
the id names that binding object; any other value as a snapshot, so a mutable constant
shares its heap address with the global's value."""
function restriction(e, bpart)
    isdefined(bpart, :restriction) || return ".none"
    r = bpart.restriction
    r isa Core.Binding && return "(.binding $(intern!(e.globals, e.globalids, r.globalref)))"
    try
        "(.value $(snapshotvalue(e, r)))"
    catch err
        err isa UnexportableConstant || rethrow()
        "(.unexported $(leanstr(err.reason)))"
    end
end
