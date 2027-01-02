# Lean types for the Julia types of a program. `leantype(t)` is the Lean type that stands for `t`, or `nothing`.
# A struct, an `@enum` type, a primitive type such as `Char` and an abstract type with few subtypes get a Lean
# definition with Julia's names. `Julia2Lean/Import/Values.lean` takes their values apart in the same order as here.

struct Definition
    name::String
    julia::String
    kind::Symbol # :struct, :object, :bits, :enum, :union or :type
    parts::Vector{Tuple{String, Type}}
end

"""The definitions so far, each after the ones it uses."""
const DEFINITIONS = Pair{Type, Definition}[]
const LEAN_TYPES = Dict{Type, Union{Nothing, String}}()
"""Each element type needs one `JuliaVector` instance, whether used by a vector, a memory or both."""
const VECTOR_ELEMENTS = Type[]

"""Can `t` be stored without objects of its own? Reference fields can hold strings or symbols.
For an enum, only the bit patterns of its declared instances are covered, as for enum arguments."""
function iselement(t)
    if t isa Union
        ts = Base.uniontypes(t)
        return length(ts) == 2 && all(iselement, ts)
    end
    (t in SUPPORTED || t in (String, Symbol)) && return true
    t isa DataType && isconcretetype(t) && !ismutabletype(t) && !(t <: Ptr) && !Base.isType(t) || return false
    isprimitivetype(t) ? sizeof(t) in (1, 2, 4, 8) : all(iselement, fieldtypes(t))
end

"""Is an element of type `t` a reference to an object that a method can change, or a struct with such a reference?
`outer` are the types that contain it."""
function isinner(t, outer=())
    t isa DataType && isconcretetype(t) && !(t in outer) || return false
    within(F) = iselement(F) || isinner(F, (outer..., t))
    t <: Vector && return within(eltype(t)) && !Base.issingletontype(eltype(t))
    !isprimitivetype(t) && isplainstruct(t) && fieldcount(t) > 0 && !islinked(t) && all(within, fieldtypes(t)) &&
        (ismutabletype(t) || any(F -> isinner(F, (outer..., t)), fieldtypes(t)))
end
isvector(t) = t isa DataType && isconcretetype(t) && t <: Vector && (iselement(eltype(t)) || isinner(eltype(t))) && !Base.issingletontype(eltype(t))
ismatrix(t) = t isa DataType && isconcretetype(t) && t <: Matrix && iselement(eltype(t)) && !Base.issingletontype(eltype(t))
isrefmemory(t) = t <: Memory && eltype(t) in (String, Symbol)
function ismemory(t)
    t isa DataType && isconcretetype(t) && t <: Memory || return false
    T = eltype(t)
    isrefmemory(t) || T === Nothing || T isa Union && iselement(T) || (Base.allocatedinline(T) && !Base.issingletontype(T) && iselement(T))
end

function vectortype(t)
    T = eltype(t)
    element = leantype(T)
    element === nothing && return nothing
    T in VECTOR_ELEMENTS || push!(VECTOR_ELEMENTS, T)
    t <: Vector && return "(Array $element)"
    t <: Matrix && return "(JuliaMatrix $element)"
    isrefmemory(t) ? "(JuliaMemory (Option $element))" : "(JuliaMemory $element)"
end

"""The names at the top level of the Lean file that imports, and the text of the types in earlier imports by their
module. `Command.lean` writes both."""
const TAKEN = Set{String}()
const EARLIER = Pair{String, String}[]
function read_names(dir)
    lines(file) = isfile(joinpath(dir, file)) ? eachline(joinpath(dir, file)) : ()
    union!(TAKEN, lines("names.txt"))
    append!(EARLIER, name => read(path, String) for (name, path) in split.(lines("earlier.txt"), '\t'))
end

"""The most subtypes that an argument of an abstract type may have."""
const MOST_SUBTYPES = 12

"""`name` as Lean code writes it. A type with a name that Lean uses already is in the namespace `Julia`, `Julia2`, ..."""
function quoted(name)
    m = match(r"^(Julia\d*)\.(.+)$"s, string(name))
    m === nothing ? "«$name»" : "$(m[1]).«$(m[2])»"
end
"""`text` as a part of a Lean name. Between `«` and `»`, a name can have every other character."""
nameable(text) = replace(string(text), "«" => "<<", "»" => ">>", r"[[:cntrl:]]" => " ")
"""`name`, or with `_` at the end as often as it takes to be none of the names `taken`."""
unused(name, taken) = name in taken ? unused(name * "_", taken) : name
"""What Lean calls the field `n`. Lean uses some names for what belongs to every structure."""
fieldname_(n) = string(n) in ("mk", "rec", "recOn", "casesOn", "cases", "noConfusion", "noConfusionType", "ctorIdx") ? "$(n)_" : nameable(n)
"""What Lean calls the fields `names` of one struct."""
fieldnames_(names) = [fieldname_(n) == string(n) ? string(n) : unused(fieldname_(n), string.(names)) for n in names]

"""`text` as a string in Lean code."""
function leanstring(text)
    escaped(c) = c in ('"', '\\') ? "\\$c" : iscntrl(c) ? "\\u" * string(UInt32(c); base=16, pad=4) : string(c)
    "\"" * join(map(escaped, collect(text))) * "\""
end
"""`text` as a comment in front of a Lean declaration."""
leancomment(text) = "/-- $(replace(replace(text, "-/" => "- /"), "/-" => "/ -")) -/"

"""The type `t`, or the type parameter `t`, as Julia code. Julia prints `Val{Int32(1)}` as `Val{1}`, which is another type,
and every NaN as `NaN`. This text says which number such a parameter is."""
function fulltext(t)
    # A word that the text of `t` itself does not have.
    mark = "number"
    while occursin(mark, repr(t))
        mark *= "_"
    end
    texts = String[]
    text = repr(spelled(t, texts, mark))
    for (i, x) in enumerate(texts)
        text = replace(text, ":$mark$(i)_" => x)
    end
    text
end
"""`t` with a symbol, which starts with `mark`, for each number in it that Julia prints like another one. `texts` gets the
text for each symbol."""
function spelled(t, texts, mark)
    symbol(text) = (push!(texts, text); Symbol(mark, length(texts), "_"))
    if t isa Union
        Union{(spelled(u, texts, mark) for u in Base.uniontypes(t))...}
    elseif t isa DataType
        ps = Any[spelled(p, texts, mark) for p in t.parameters]
        all(map(===, ps, t.parameters)) ? t : t.name.wrapper{ps...}
    elseif t isa Union{Int8, Int16, Int32, Int128}
        symbol("$(typeof(t))($t)")
    elseif t isa Union{Float16, Float32, Float64} && isnan(t) && t !== typeof(t)(NaN)
        symbol("reinterpret($(typeof(t)), $(repr(reinterpret(Unsigned, t))))")
    elseif t isa Union{Tuple, NamedTuple}
        map(x -> spelled(x, texts, mark), t)
    elseif isbits(t) && isstructtype(typeof(t))
        fields = Any[getfield(t, i) for i in 1:fieldcount(typeof(t))]
        # The type of the struct says which integers are in the fields.
        clear = all(x -> x isa Integer || spelled(x, String[], mark) === x, [typeof(t); fields])
        clear ? t : symbol("$(fulltext(typeof(t)))($(join(map(fulltext, fields), ", ")))")
    else
        t
    end
end
"""The type as Julia code in `Main` writes it."""
typetext(t) = replace(fulltext(t), r"\bMain\." => "")

"""The members of a union in the order of the Lean constructors: `nothing` first."""
members(t::Union) = sort!(collect(Type, Base.uniontypes(t)); by=!=(Nothing))

"""The concrete subtypes of the abstract type `t`, or `nothing` if they are not known or too many."""
function leaves(t)
    t isa DataType && isabstracttype(t) && parentmodule(t) ∉ (Core, Base) || return nothing
    found = Type[]
    for s in InteractiveUtils.subtypes(t)
        if isabstracttype(s)
            more = leaves(s)
            more === nothing && return nothing
            append!(found, more)
        else
            isconcretetype(s) || return nothing
            push!(found, s)
        end
    end
    0 < length(found) <= MOST_SUBTYPES ? found : nothing
end

"""The constructors of the Lean type for `t`, for a type that has several: the types of their values."""
alternatives(t) = t isa Union ? members(t) : isabstracttype(t) ? leaves(t) : nothing

function leantype(t)
    t isa Type || return nothing
    haskey(LEAN_TYPES, t) && return LEAN_TYPES[t]
    LEAN_TYPES[t] = nothing
    LEAN_TYPES[t] = haskey(VIEWS, t) || islinked(t) ? linkedtype(t) :
    t === Nothing ? "Unit" :
    t in SUPPORTED ? (t === Float64 ? "Float" : string(t)) :
    t === String ? "String" :
    t === Symbol ? "JuliaSymbol" :
    t isa Union ? uniontype(members(t)) :
    !(t isa DataType) ? nothing :
    Base.isType(t) ? (Base.has_free_typevars(t) ? nothing : define(t, :type, Tuple{String, Type}[])) :
    isvector(t) || ismatrix(t) || ismemory(t) ? vectortype(t) :
    isabstracttype(t) ? abstracttype(t) :
    !isconcretetype(t) ? nothing :
    t <: Tuple ? tupletype(t) : definedtype(t)
end

function uniontype(ts)
    names = map(leantype, ts)
    any(isnothing, names) && return nothing
    first(ts) === Nothing || return foldr((a, b) -> "($a ⊕ $b)", names)
    "(Maybe $(foldr((a, b) -> "($a ⊕ $b)", names[2:end])))"
end

function tupletype(t)
    ts = fieldtypes(t)
    # `α × β × γ` stands for a flat tuple. A shorter one, or one that ends in a tuple, is a structure.
    length(ts) >= 2 && !(last(ts) <: Tuple) || return define(t, :struct, Tuple{String, Type}[(string(i), F) for (i, F) in enumerate(ts)])
    names = map(leantype, ts)
    any(isnothing, names) ? nothing : "($(join(names, " × ")))"
end

function define(t, kind, parts)
    all(p -> leantype(p[2]) !== nothing, parts) && allunique(map(first, parts)) || return nothing
    text = typetext(t)
    any(d -> last(d).julia == text, DEFINITIONS) && return nothing
    given = [[last(d).name for d in DEFINITIONS]; collect(values(LINKED_NAMES))]
    # Lean may have another meaning for the name. An earlier import can have defined the same type.
    free = Iterators.filter(d -> !(d.name in given) && (!(d.name in TAKEN) || earlier(t, d) !== nothing),
        Definition(name, text, kind, parts) for name in possiblenames(nameable(text)))
    isempty(free) && return nothing
    push!(DEFINITIONS, t => first(free))
    # A constructor can have the name of a type.
    "_root_." * quoted(first(free).name)
end

"""Names for a type that is called `text` in Julia, the best one first."""
possiblenames(text) = (text, "Julia.$text", ("Julia$i.$text" for i in 2:9)...)

"""What to say about types of the program that have another name in Lean."""
namenotices() = ["the type `$julia` is `$name` in Lean, because " * (nameable(julia) == julia ? "`$julia` already has another meaning there" : "a Lean name cannot have all of these characters")
    for (t, julia, name) in [[(t, d.julia, d.name) for (t, d) in DEFINITIONS]; [(t, typetext(t), name) for (t, name) in LINKED_NAMES]]
    if name != julia && (t isa Union || Base.moduleroot(parentmodule(t)) ∉ (Base, Core))]

"""The module of an earlier import that has these lines, or `nothing`."""
function earlier(lines)
    i = findfirst(((_, text),) -> occursin(join(lines, '\n'), text), EARLIER)
    i === nothing ? nothing : first(EARLIER[i])
end
"""The module of an earlier import that defines `t` as `d` says, or `nothing`."""
earlier(t, d) = earlier(sharedlines(t, d))

function abstracttype(t)
    ts = leaves(t)
    ts === nothing && return nothing
    names(dot) = [fieldname_(replace(typetext(s), "." => dot)) for s in ts]
    define(t, :union, collect(Tuple{String, Type}, zip(names(allunique(names("_")) ? "_" : "__"), ts)))
end

function definedtype(t)
    if t <: Enum
        # Julia code can define such a type without `@enum`.
        hasmethod(instances, Tuple{Type{t}}) && allunique(instances(t)) || return nothing
        return define(t, :enum, Tuple{String, Type}[(n, Nothing) for n in fieldnames_(map(Symbol, instances(t)))])
    end
    if isprimitivetype(t)
        # The rules of these belong to C libraries or to the compiler.
        t <: Union{Ptr, AbstractFloat, Core.IntrinsicFunction, Integer} && return nothing
        number = get(Dict(1 => UInt8, 2 => UInt16, 4 => UInt32, 8 => UInt64), sizeof(t), nothing)
        return number === nothing ? nothing : define(t, :bits, Tuple{String, Type}[("bits", number)])
    end
    isplainstruct(t) || return nothing
    define(t, ismutabletype(t) ? :object : :struct, collect(Tuple{String, Type}, zip(fieldnames_(fieldnames(t)), fieldtypes(t))))
end

"""Does a Lean structure with its fields say what a value of the struct type `t` is?"""
isplainstruct(t) = isstructtype(t) &&
    (t <: Union{AbstractRange, Base.RefValue} || !(t <: Union{AbstractArray, AbstractString, Function, Type, Module, IO, Task, Ref, BigInt, BigFloat})) &&
    !(parentmodule(t) === Core && fieldcount(t) > 0 && !(t <: Union{NamedTuple, Pair}))

"""Can a method with an argument of type `t` be imported?"""
function isargument(t)
    (t in SUPPORTED || t in (String, Symbol)) && return true
    (haskey(VIEWS, t) || islinked(t)) && return valueview(t) !== nothing
    leantype(t) === nothing && return false
    (Base.isType(t) || isvector(t) || ismatrix(t) || ismemory(t)) && return true
    ts = alternatives(t)
    ts === nothing || return all(isargument, ts)
    if t <: Union{AbstractDict, AbstractSet}
        applicable(t) && hasmethod(push!, Tuple{t, eltype(t)}) && iselement(eltype(t)) || return false
    end
    isprimitivetype(t) || all(isargument, fieldtypes(t))
end

"""Can a value of type `t`, one that `leantype` knows, have objects, which a method can change?"""
function hasobjects(t)
    (t in SUPPORTED || t in (Nothing, String, Symbol) || Base.isType(t)) && return false
    ts = alternatives(t)
    ts === nothing || return any(hasobjects, ts)
    (isvector(t) || ismatrix(t) || ismemory(t)) && return true
    !isprimitivetype(t) && (ismutabletype(t) || any(hasobjects, fieldtypes(t)))
end

"""A method with type parameters or untyped arguments is imported for these."""
const INSTANCES = (Int64, Float64)

"""The most arguments that a final `xs...` stands for."""
const MOST_VARARGS = 3

"""The argument types to import the method `m` of `f` for. `fits(t)` says whether an argument of type `t` can be
imported."""
instantiations(m, f, fits) = unique!(reduce(vcat, [instantiations(m, f, fits, n) for n in (m.isva ? (1:MOST_VARARGS) : 0)]))

"""The same with `n` arguments in the place of `xs...`."""
function instantiations(m, f, fits, n)
    arguments(sig) = (ts = sig.parameters[2:end]; m.isva ? Any[ts[1:end-1]...; fill(Base.unwrapva(ts[end]), n)] : Any[ts...])
    runs(ts) = hasmethod(f, Tuple{ts...}) && which(f, Tuple{ts...}) === m
    if m.sig isa DataType
        types = arguments(m.sig)
        all(fits, types) && (!m.isva || runs(types)) && return [types]
    end
    found = Vector{Any}[]
    for I in INSTANCES
        ts = try
            Any[instantiated(t, I, fits) for t in arguments(filled(m.sig, I))]
        catch e
            e isa TypeError || e isa ArgumentError || rethrow()
            continue
        end
        all(fits, ts) && runs(ts) || continue
        # An operation that this type does not have.
        Base.infer_return_type(f, Tuple{ts...}) === Union{} && continue
        ts in found || push!(found, ts)
    end
    found
end

"""The type `t` with `I` for each open parameter."""
filled(t, I) = t isa UnionAll ? filled(t{I}, I) : t

"""The type `t` of an argument with `I` for each open parameter, or `I` itself if `t` is an abstract type for it."""
function instantiated(t, I, fits)
    fits(t) && return t
    t = filled(t, I)
    # `Ref{T}` is abstract, and `Ref(x)` makes a `Base.RefValue{T}`.
    t isa DataType && t.name === Ref.body.name && return Base.RefValue{t.parameters[1]}
    !fits(t) && isabstracttype(t) && I <: t ? I : t
end

"""The keywords of the method `m` with their types: the declared one, or else the type of the default value.
`nothing` if it has none or takes any keyword."""
function keywords(m)
    names = Base.kwarg_decl(m)
    (isempty(names) || any(n -> endswith(string(n), "..."), names)) && return nothing
    body = Base.bodyfunction(m)
    body isa Function || return nothing
    whole = only(methods(body)).sig
    # A type with parameters of the positional arguments, as in `f(x::T; d::T) where T`, stays as it is.
    parameters = Set(v.name for v in typevariables(m.sig))
    types = map(Base.unwrap_unionall(whole).parameters[2:1+length(names)]) do t
        ps = typevariables(Base.rewrap_unionall(Tuple{t}, whole))
        isempty(ps) || !all(v -> v.name in parameters, ps) ? Base.rewrap_unionall(t, whole) : t
    end
    isopen(t) = !Base.has_free_typevars(t) && !isconcretetype(t)
    f = Base.unwrap_unionall(m.sig).parameters[1]
    for I in INSTANCES
        any(isopen, types) || break
        given = Any[isconcretetype(t) ? t : I for t in Base.unwrap_unionall(m.sig).parameters[2:end]]
        for (code, _) in Base.code_typed_by_type(Tuple{f, given...}; optimize=false), st in code.code
            Meta.isexpr(st, :call) && length(st.args) > length(names) || continue
            callee = st.args[1]
            callee isa Core.SSAValue && Core.Compiler.widenconst(code.ssavaluetypes[callee.id]) === typeof(body) || continue
            for (i, a) in enumerate(st.args[2:1+length(names)])
                T = a isa Core.SSAValue ? Core.Compiler.widenconst(code.ssavaluetypes[a.id]) : a isa GlobalRef ? typeof(getglobal(a.mod, a.name)) :
                    a isa QuoteNode ? typeof(a.value) : a isa Union{Core.SlotNumber, Core.Argument, Expr} ? Any : typeof(a)
                isopen(types[i]) && T <: types[i] && T !== Any && (types[i] = T)
            end
        end
    end
    collect(zip(names, types))
end

"""The variables of the type `t`, from the outside in."""
typevariables(t) = t isa UnionAll ? TypeVar[t.var; typevariables(t.body)] : TypeVar[]

"""The name of the function that takes the keywords of `f` as arguments: `f_with`, or `f_with!` for `f!`."""
keywordname(f) = Symbol(replace(string(nameof(f)), r"!*$" => s"_with\0"; count=1))
"""Does a function take the keywords of the method `m` of `f` as arguments?"""
takeskeywords(m, f) = (m.module, keywordname(f)) in WITH_KEYWORDS

"""For each method of the file with keywords, define `f_with`, which takes them as arguments after the others."""
function define_keyword_methods(methods, original)
    for m in methods
        F = Base.unwrap_unionall(m.sig).parameters[1]
        F isa DataType && F <: Function && Base.issingletontype(F) && !startswith(string(nameof(F.instance)), "#") && !m.isva || continue
        ks = keywords(m)
        ks === nothing && continue
        name = keywordname(F.instance)
        isdefined(m.module, name) && !takeskeywords(m, F.instance) && continue
        push!(WITH_KEYWORDS, (m.module, name))
        names = Symbol.(argumentnames(m; taken=string.(map(first, ks))))
        arguments = [Expr(:(::), k, named(t)) for (k, t) in ks]
        define_method(m, original, name, names, Expr(:call, F.instance, Expr(:parameters, (Expr(:kw, k, k) for (k, _) in ks)...), names...), arguments)
    end
end

"""For each method `(x::T)(...)` of the file, define `T_call(x, ...)`."""
function define_callable_methods(methods, original)
    for m in methods
        F = Base.unwrap_unionall(m.sig).parameters[1]
        F isa DataType && !(F <: Function) && !(F <: Type) || continue
        name = Symbol(nameof(F), "_call")
        isdefined(m.module, name) && !((m.module, name) in CALLABLES) && continue
        push!(CALLABLES, (m.module, name))
        self = string(first(Base.method_argnames(m)))
        others = argumentnames(m; taken=(self,))
        names = Symbol.([startswith(self, "#") ? unused("self", others) : self; others])
        call = Any[names...]
        m.isva && (call[end] = Expr(:..., call[end]))
        define_method(m, original, name, names, Expr(:call, call...))
    end
end
const CALLABLES = Set{Tuple{Module, Symbol}}()

"""Define a method `name` with the type parameters and the arguments of `m`, called `names`, and with `more` arguments.
A function that is called like an object is an argument too."""
function define_method(m, original, name, names, body, more=[])
    vars = typevariables(m.sig)
    types = Base.unwrap_unionall(m.sig).parameters[end-length(names)+1:end]
    arguments = Any[Expr(:(::), n, named(Base.unwrapva(t))) for (n, t) in zip(names, types)]
    m.isva && (arguments[end] = Expr(:..., arguments[end]))
    head = Expr(:call, name, arguments..., more...)
    isempty(vars) || (head = Expr(:where, head, (Expr(:comparison, named(v.lb), :(<:), v.name, :(<:), named(v.ub)) for v in reverse(vars))...))
    line = LineNumberNode(Int(m.line), Symbol(original))
    Core.eval(m.module, Expr(:(=), head, Expr(:block, line, body)))
end
const WITH_KEYWORDS = Set{Tuple{Module, Symbol}}()

"""The type `t` as an expression where its free variables are names."""
function named(t)
    t isa TypeVar && return t.name
    t isa DataType && Base.has_free_typevars(t) || return t
    Expr(:curly, t.name.wrapper, map(named, t.parameters)...)
end

"""The methods that the file `original` has defined so far."""
function filemethods(original)
    found = Method[]
    Base.visit(m -> string(m.file) == original && push!(found, m), Core.methodtable)
    found
end

"""The concrete types that an argument of type `t` can have."""
concretetypes(t) = (ts = alternatives(t); ts === nothing ? Type[t] : reduce(vcat, map(concretetypes, ts)))

"""The calls with concrete arguments that a call with these types can be."""
concretecalls(f, types) = vec([Tuple{typeof(f), ts...} for ts in Iterators.product(map(concretetypes, types)...)])

"""The Lean type for `t`, which does not depend on the exported session. It stands in the namespace of the import, so that the
names that Lean gives to instances differ between files. The type itself has its full name, because a program can use any."""
function sharedlines(t, d)
    lines = String[]
    say(x...) = push!(lines, string(x...))
    T = "_root_." * quoted(d.name)
    text = leanstring(d.julia)
    say(leancomment("`$(d.julia)` in Julia."))
    if d.kind === :enum || d.kind === :union
        say("inductive ", T, " where")
        foreach(((n, F),) -> say("  | ", quoted(n), d.kind === :union ? " (value : $(leantype(F)))" : ""), d.parts)
    else
        say("structure ", T, " where")
        foreach(((n, F),) -> say("  ", quoted(n), " : ", leantype(F)), d.parts)
    end
    say("  deriving DecidableEq, Repr, Inhabited\n")
    numbers = d.kind === :enum ? join((" $(BigInt(Integer(x)))" for x in instances(t))) : ""
    say("julia_type ", T, " ", text, " ", d.kind, numbers)
    d.kind === :object && say("instance : J2L.JuliaObject ", T, " := ⟨⟩")
    if d.kind === :enum || d.kind === :union
        branch(F) = d.kind === :union ? "$(leantype(F)) → R" : "R"
        say("@[reducible] def ", T, ".cases {R : Type} (x : ", T, ") ", join(("($(quoted(n)) : $(branch(F)))" for (n, F) in d.parts), " "), " : R :=")
        say("  match x with")
        foreach(((n, _),) -> say(d.kind === :union ? "  | .$(quoted(n)) value => $(quoted(n)) value" : "  | .$(quoted(n)) => $(quoted(n))"), d.parts)
    end
    if d.kind === :enum
        say("instance : J2L.JuliaEnum ", T, " where")
        say("  width := ", 8sizeof(t))
        say("  number x := match x with")
        foreach(((n, _), x) -> say("    | .", quoted(n), " => ", BigInt(Integer(x))), d.parts, instances(t))
        say("theorem ", T, ".enumBits_inj (x y : ", T, ") : J2L.enumBits x = J2L.enumBits y ↔ x = y := by")
        say("  let read (b : BitVec ", 8sizeof(t), ") : ", T, " := match b.toNat with")
        foreach(((n, _), x) -> say("    | ", reinterpret(unsignedtype(t), x), " => .", quoted(n)), d.parts, instances(t))
        say("    | _ => default")
        say("  have h (a : ", T, ") : read (J2L.enumBits a) = a := by cases a <;> rfl")
        say("  exact ⟨fun e => (h x).symm.trans ((congrArg read e).trans (h y)), congrArg _⟩")
    end
    say("instance : J2L.JuliaText ", T, " where")
    if d.kind === :union
        say("  text x := match x with")
        foreach(((n, _),) -> say("    | .", quoted(n), " value => J2L.JuliaText.text value"), d.parts)
    elseif d.kind === :enum
        say("  text x := match x with")
        foreach(((n, _), x) -> say("    | .", quoted(n), " => ", leanstring(string(Symbol(x)))), d.parts, instances(t))
    elseif d.kind === :bits
        say("  text x := \"reinterpret(\" ++ ", text, " ++ s!\", {x.bits})\"")
    elseif d.kind === :type
        say("  text _ := ", leanstring(typetext(t.parameters[1])))
    else
        texts = "[$(join(("J2L.JuliaText.text x.$(quoted(n))" for (n, _) in d.parts), ", "))]"
        say("  text x := J2L.", t <: Tuple ? "tupleText " : "structText $text ", texts)
    end
    lines
end

"""Which Julia values in the session `world` the Lean type for `t` stands for. `tag` is `t` as a Lean term."""
function instancelines(t, d, world, tag)
    lines = String[]
    say(x...) = push!(lines, string(x...))
    say("noncomputable instance : J2L.JuliaType ", world, " _root_.", quoted(d.name), " where")
    say("  type := ", tag)
    if d.kind === :type
        say("  represents _ _ v := v = .type_ (J2L.typeArgument ", tag, ")")
    elseif d.kind === :union
        say("  represents heap x v := match x with")
        foreach(((n, F),) -> say("    | .", quoted(n), " value => J2L.JuliaType.represents ", world, " heap value v"), d.parts)
        say("  placed x before v after := match x with")
        foreach(((n, F),) -> say("    | .", quoted(n), " value => J2L.JuliaType.placed ", world, " value before v after"), d.parts)
    elseif d.kind === :enum
        say("  represents _ x v := J2L.EnumOf ", tag, " x v")
    elseif d.kind === :bits
        say("  represents _ x v := v = .bits ", tag, " ", 8sizeof(t), " x.bits.toBitVec")
    else
        fields(f) = join(("J2L.JuliaType.$f x.$(quoted(n))" for (n, _) in d.parts), ", ")
        say("  represents heap x := ", d.kind === :object ? "J2L.ObjectOf heap " : "J2L.StructOf ", tag, " [", fields("represents $world heap"), "]")
        say("  placed x := ", d.kind === :object ? "J2L.PlacedObject " : "J2L.PlacedStruct ", tag, " [", fields("placed $world"), "]")
    end
    say("instance : J2L.Movable ", world, " _root_.", quoted(d.name), d.kind === :union ? " where" : " :=")
    if d.kind === :union
        say("  represents {_ _ x _} hp hn hv := by")
        say("    cases x <;> rename_i y <;> exact J2L.Movable.represents (x := y) hp hn hv")
    elseif d.kind in (:type, :bits, :enum)
        say("  J2L.Movable.literal (by intros; rfl)")
    else
        proof = foldr(((n, _), tail) -> "(.cons x.$(quoted(n)) $tail)", d.parts; init=".nil")
        say("  J2L.Movable.", d.kind === :object ? "objectOf" : "structOf", " (fun x => ", proof, ")")
    end
    push!(lines, "")
end

"""How `Vector{T}` is made, for each `T` in `elements`. `tag(t)` is the Julia type `t` as a Lean term."""
vectorlines(elements, world, tag) = ["""
    noncomputable instance : J2L.JuliaVector $world $(leantype(T)) where
      vector := $(tag(Vector{T}))
      parameters := J2L.typeParameters $(tag(Memory{T}))
      element := $(tag(T))$(isinner(T) ? "\n  inner := some fun lo home x => $(innertext(T, world, tag, "x"))" : "")
    """ for T in elements]

"""Which values can stand for the element `x` of type `t`, whose objects are in `home`."""
function innertext(t, world, tag, x)
    isinner(t) || return "J2L.JuliaType.represents $world home $x"
    t <: Vector && return "J2L.ArrayIn $world lo home $x"
    fields = join((innertext(F, world, tag, "$x.$(quoted(n))") for (n, F) in DEFINITIONS[findfirst(d -> d[1] === t, DEFINITIONS)][2].parts), ", ")
    ismutabletype(t) ? "J2L.ObjectIn lo home $(tag(t)) [$fields]" : "J2L.StructOf $(tag(t)) [$fields]"
end

"""The types with a definition that the description of an element of type `t` mentions."""
innertypes(t) = isinner(t) ? (t <: Vector ? innertypes(eltype(t)) : Type[t; reduce(vcat, map(innertypes, fieldtypes(t)); init=Type[])]) : Type[t]

"""The types that the Lean definitions mention. `write_definitions` gets the Lean term for each, in this order."""
taggedtypes() = unique!(Type[map(first, DEFINITIONS); (u for T in VECTOR_ELEMENTS for u in (Vector{T}, Memory{T}, T))...])

function write_definitions(dir, modules, tags)
    found = [earlier(t, d) for (t, d) in DEFINITIONS]
    types = taggedtypes()
    tag(t) = "$modules.tag$(findfirst(==(t), types))"
    open(joinpath(dir, "Structs.lean"), "w") do io
        println(io, "import Julia2Lean.Import.Values\nimport Julia2Lean.Import.PlaceVector\nimport $modules.World")
        foreach(m -> println(io, "import $m"), unique(filter(!isnothing, found)))
        println(io, "\nset_option maxRecDepth 100000\nset_option linter.all false\n")
        println(io, "namespace $modules\nopen J2L")
        foreach(((i, tag),) -> println(io, "noncomputable abbrev tag$i : JType := $tag"), enumerate(tags))
        println(io, "end $modules\n\nnamespace $modules\n")
        for (i, (t, d)) in enumerate(DEFINITIONS)
            found[i] === nothing && foreach(line -> println(io, line), sharedlines(t, d))
        end
        # Products and sums need no type declaration of their own. Emit all element instances once their types exist,
        # before a containing struct needs them to describe an array field. One that describes objects needs the instances
        # of their fields.
        emit(elements) = foreach(text -> println(io, text), vectorlines(elements, "$modules.world", tag))
        emit(filter(!isinner, VECTOR_ELEMENTS))
        waiting = filter(isinner, VECTOR_ELEMENTS)
        pending = Set{Type}(map(first, DEFINITIONS))
        function emitready()
            ready = filter(T -> !any(in(pending), innertypes(T)), waiting)
            filter!(T -> !(T in ready), waiting)
            emit(ready)
        end
        emitready()
        for (t, d) in DEFINITIONS
            foreach(line -> println(io, line), instancelines(t, d, "$modules.world", tag(t)))
            delete!(pending, t)
            emitready()
        end
        for T in VECTOR_ELEMENTS
            Base.isbitsunion(T) || continue
            println(io, "noncomputable instance : J2L.PackedElement $modules.world $(leantype(T)) := packed_element")
        end
        println(io, "end $modules")
    end
end

# ## Values as samples

"""Strings and symbols for samples: those that the file writes down, and others."""
const WORDS = Union{String, Symbol}["", "a", "é, \"x\"", :a, :b]
function collectwords(x)
    x isa QuoteNode && (x = x.value)
    # Lean's strings are valid UTF-8.
    x isa Union{String, Symbol} && isvalid(String(x)) && !(x in WORDS) && push!(WORDS, x)
    x isa Expr && foreach(a -> a isa Symbol || collectwords(a), x.args)
end

"""A value of the struct type `t` with these fields, made without a constructor."""
madestruct(t, xs) = Base.issingletontype(t) ? t.instance : ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), t, collect(Any, xs), length(xs))

# `deepcopy` can reinsert entries into a fresh table, changing the slots that Lean sees.
function copysample(x)
    t = typeof(x)
    isbits(x) && return x
    x isa Memory && return copy(x)
    table(u) = u <: Union{AbstractDict, AbstractSet}
    table(t) || any(table, reach(t)) || return deepcopy(x)
    madestruct(t, (copysample(getfield(x, i)) for i in 1:fieldcount(t)))
end

"""A remark if a constructor of the program refuses or changes the fields of `x`, or else `nothing`."""
function unmade(x)
    t = typeof(x)
    # `doubtfulinput` is about these.
    isviewed(t) && return
    isstructtype(t) && !(x isa Union{String, Symbol, Type}) && fieldcount(t) > 0 || return
    all(i -> isdefined(x, i), 1:fieldcount(t)) || return
    fields = Any[getfield(x, i) for i in 1:fieldcount(t)]
    for y in fields
        remark = unmade(y)
        remark === nothing || return remark
    end
    t <: Union{Tuple, NamedTuple} && return
    applicable(t, fields...) || return
    what = try
        resulttext(t(fields...)) == resulttext(x) && return
        "gives another value"
    catch e
        "throws $(errorname(e))"
    end
    name = typetext(t)
    "$name($(replace(join((repr(y) for y in fields), ", "), '\n' => ' '))) $what, so Julia code may never have this value. To leave it out, add a condition to the law"
end

"""`x` as the numbers that Lean reads: the fields in order, and the position of a constructor before its value."""
function tokens(t, x)
    t in SUPPORTED && return String[argument(x)]
    # The bytes as the digits of one number, after a 1.
    t in (String, Symbol) && return String[string(foldl((n, b) -> 256n + b, codeunits(string(x)); init=big(1)))]
    (Base.isType(t) || t === Nothing) && return String[]
    if isvector(t) || ismatrix(t) || ismemory(t)
        found = [string(n) for n in size(x)]
        for i in eachindex(x)
            if isrefmemory(t)
                assigned = isassigned(x, i)
                push!(found, assigned ? "1" : "0")
                assigned || continue
            end
            append!(found, tokens(eltype(t), x[i]))
        end
        return found
    end
    ts = alternatives(t)
    if ts !== nothing
        i = findfirst(u -> x isa u, ts)
        t isa Union || return [string(i - 1); tokens(ts[i], x)]
        # `Maybe (α ⊕ β ⊕ γ)`
        path = String[]
        first(ts) === Nothing && (push!(path, i == 1 ? "0" : "1"); i -= 1; ts = ts[2:end]; i == 0 && return path)
        append!(path, fill("1", i - 1))
        i < length(ts) && push!(path, "0")
        return [path; tokens(ts[i], x)]
    end
    t <: Enum && return String[string(findfirst(==(x), collect(instances(t))) - 1)]
    isprimitivetype(t) && return String[string(reinterpret(unsignedtype(t), x))]
    reduce(vcat, (tokens(fieldtype(t, i), getfield(x, i)) for i in 1:fieldcount(t)); init=String[])
end
unsignedtype(t) = Dict(1 => UInt8, 2 => UInt16, 4 => UInt32, 8 => UInt64)[sizeof(t)]

# A fresh table can leave inline slots unwritten. Give them the same contents in each sample process.
function initializestorage!(x)
    # A custom collection may also hold metadata, including nonempty tables.
    builtin = parentmodule(typeof(x)) === Base
    builtin && !isempty(x) && return
    for i in 1:fieldcount(typeof(x))
        m = getfield(x, i)
        if m isa Union{AbstractDict, AbstractSet}
            initializestorage!(m)
        elseif builtin && m isa Memory && Base.allocatedinline(eltype(m))
            fill!(m, made(eltype(m), zero, _ -> 1))
        end
    end
end

# Inserting an entry can call user code, such as `hash`. Only use values that their constructors accept.
function tableitem(t, number, pick)
    (isprimitivetype(t) || t in (String, Symbol, Nothing)) && return Some(made(t, number, pick))
    fields = map(F -> tableitem(F, number, pick), fieldtypes(t))
    any(isnothing, fields) && return nothing
    x = try
        t(map(something, fields)...)
    catch e
        e isa InterruptException && rethrow()
        return nothing
    end
    x isa t ? Some(x) : nothing
end

"""A value of type `t` with its numbers from `number(F)`. `pick(n)` chooses a constructor from `n`."""
function made(t, number, pick)
    t in SUPPORTED && return number(t)
    t in (String, Symbol) && return (xs = filter(x -> x isa t, WORDS); xs[pick(length(xs))])
    Base.isType(t) && return t.parameters[1]
    if isvector(t) || ismatrix(t) || ismemory(t)
        x = ismatrix(t) ? t(undef, pick(5) - 1, pick(5) - 1) : t(undef, (0, 1, 2, 3, 17, 40)[pick(6)])
        for i in eachindex(x)
            isrefmemory(t) && pick(2) == 1 && continue
            x[i] = made(eltype(t), number, pick)
        end
        return x
    end
    ts = alternatives(t)
    ts === nothing || return made(ts[pick(length(ts))], number, pick)
    if t <: Union{AbstractDict, AbstractSet}
        n = pick(4) - 1
        x = t()
        sizehint!(x, n)
        initializestorage!(x)
        # Some sets allocate storage up to the largest key.
        small(F) = F === Bool ? number(F) : F(pick(8) - 1)
        for _ in 1:n
            key = tableitem(t <: AbstractDict ? keytype(t) : eltype(t), small, pick)
            key === nothing && continue
            if t <: AbstractDict
                value = tableitem(valtype(t), number, pick)
                value === nothing || push!(x, something(key) => something(value))
            else
                push!(x, something(key))
            end
        end
        return x
    end
    t <: Enum && return instances(t)[pick(length(instances(t)))]
    isprimitivetype(t) && return reinterpret(t, number(unsignedtype(t)))
    madestruct(t, [made(F, number, pick) for F in fieldtypes(t)])
end

"""Values with extreme numbers: every constructor, and every extreme number at each place."""
function edges(t)
    place = 0
    found = Any[]
    for i in 1:40
        place = 0
        number(F) = (xs = edges(F); xs[mod1(i + 5 * (place += 1), length(xs))])
        pick(n) = mod1(i + (place += 1), n)
        push!(found, made(t, number, pick))
    end
    unique(x -> tokens(t, x), found)
end
