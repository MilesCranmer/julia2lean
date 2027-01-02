# What each Julia session decides anew, such as an address or a clock. A law about it would hold in one session only, so two
# processes that load the same file compare what the exporter writes for its constants and its code.

"""The memory of `x` and the cells of it that `x` uses. Julia does not clear the others, so they hold what was there before."""
usedcells(x) = ()
usedcells(x::Array) = (x.ref.mem => range(Base.memoryrefoffset(x.ref); length=length(x)),)
function usedcells(x::Dict)
    cells = filter(i -> Base.isslotfilled(x, i), eachindex(x.slots))
    (x.keys => cells, x.vals => cells)
end

"""Describe each memory of plain numbers by the cells that a vector or a dictionary uses."""
function hide_unused!(e)
    used = IdDict{Memory, Set{Int}}()
    for x in keys(e.heapids), (memory, cells) in usedcells(x)
        T = eltype(memory)
        (isbitstype(T) || Base.isbitsunion(T)) && union!(get!(Set{Int}, used, memory), cells)
    end
    for (memory, cells) in used
        text = J2LTranslator.list("$i: $(J2LTranslator.value(e, memory[i]))" for i in sort!(collect(cells)))
        e.heapdefs[e.heapids[memory]+1] = "$(J2LTranslator.jtype(e, typeof(memory))) $(length(memory)) $text"
    end
end

"""A hash of what the exporter writes in `term(e)`, with the types, names and objects that this text numbers. It is empty
for a value that cannot be exported."""
function fingerprint(term, objects)
    e = J2LTranslator.Exporter()
    e.objects, e.largest = objects, LARGEST_MEMORY
    text = try
        term(e)
    catch err
        err isa J2LTranslator.UnexportableConstant || rethrow()
        return ""
    end
    hide_unused!(e)
    names = (join(J2LTranslator.typekey(n), ' ') for n in e.names)
    string(hash(join(Iterators.flatten(((text,), e.typedefs, e.heapdefs, e.symbols, e.modules, names, e.globals)), '\n')))
end

"""Count the time that Julia compiles, as `@time` does. A session in which nobody has used `@time` always says 0."""
function vary_session()
    Base.cumulative_compile_timing(true)
    Core.eval(Module(), :(f() = 1; f()))
end

"""Environment variables for the other process, so that what a file reads about this session, under whatever name, differs there.
None of them changes where Julia finds packages or compiled code. The processor, the memory, the operating system and the names
of the machine and its user stay the same."""
function other_session()
    users = [[name, get(ENV, name, "") * "_other"] for name in ("USER", "LOGNAME", "USERNAME")]
    [users; [
        ["JULIA2LEAN_SESSION", "other"],
        ["JULIA_CPU_THREADS", string(Sys.CPU_THREADS + 1)],
        ["JULIA_NUM_THREADS", "$(Threads.nthreads(:default) + 1),$(Threads.nthreads(:interactive) + 1)"],
        ["JULIA_NUM_GC_THREADS", string(Threads.ngcthreads() + 1)]]]
end

isown(m) = Base.moduleroot(m) === Main

function constantprint(mod, name, objects)
    isdefined(mod, name) && isconst(mod, name) || return ""
    fingerprint(e -> J2LTranslator.snapshotvalue(e, getglobal(mod, name)), objects)
end

"""The methods of the file's own modules by their text. Methods that a loop defines can share one."""
function ownmethods()
    methods = Dict{String, Vector{Method}}()
    foreach(m -> isown(m.module) && push!(get!(Vector{Method}, methods, string(m)), m), J2LTranslator.session_methods())
    methods
end

"""The print of the code of these methods, for a generator that of what it makes for the argument types `types`."""
function codeprint(methods, types, objects)
    world = Base.get_world_counter()
    fingerprint(objects) do e
        join(map(methods) do m
            source = if isempty(types)
                Base.hasgenerator(m) ? nothing : Base.uncompressed_ir(m)
            else
                mi = J2LTranslator.specialization(m, Core.eval(Main, Meta.parse(types)))
                mi === nothing ? nothing : Core.Compiler.retrieve_code_info(mi, world)
            end
            source === nothing ? "" : J2LTranslator.codeinfo(e, source)
        end, '\n')
    end
end

"""The prints of the file's own constants and code in the world that `e` exported for `closure`."""
function sessionprints(e, closure)
    isowned(g) = isown(g.mod) && isdefined(g.mod, g.name) && isown(J2LTranslator.owningref(g).mod)
    constants = [[string.(fullname(g.mod))..., string(g.name), constantprint(g.mod, g.name, e.objects)] for g in e.globals if isowned(g)]
    filter!(!isempty ∘ last, constants)
    methods = ownmethods()
    code = Set((string(m), "") for m in closure.bodies if isown(m.module) && !Base.hasgenerator(m))
    union!(code, ((string(mi.def), string(mi.specTypes)) for mi in closure.work if isown(mi.def.module) && Base.hasgenerator(mi.def)))
    (; constants, code=[[m, types, codeprint(methods[m], types, e.objects)] for (m, types) in sort!(collect(code))])
end

"""Refuse the file if its constants or its code differ from `prints`, those of another process."""
function checksession(prints, objects)
    once = "in every Julia session, so a law about it would hold in one session only"
    differing = String[]
    for (path..., name, print) in prints["constants"]
        mod = J2LTranslator.find_module(path)
        mod !== nothing && constantprint(mod, Symbol(name), objects) == print && continue
        push!(differing, "`$(join([path[2:end]; name], '.'))` has another value $once. Give it a fixed value")
    end
    methods = ownmethods()
    for (method, types, print) in prints["code"]
        codeprint(get(methods, method, Method[]), types, objects) == print && continue
        push!(differing, "the code of `$method` is different $once. Write fixed values in it")
    end
    isempty(differing) || fail(join(differing, '\n'))
end
