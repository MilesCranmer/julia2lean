using Random

# Calls into Julia's memory builtins and the Base code above them, with arguments that
# reach their edge cases. Every function returns a scalar or a tuple of scalars.

fill4() = (m = Memory{Int}(undef, 4); for j in 1:4 m[j] = 10j end; m)
# memoryrefnew(ref, k) adds k - 1 to the ref's index as a size_t, so k = 0 steps back.
refstep(k::Int) = Core.memoryrefget(Core.memoryrefnew(Core.memoryrefnew(Core.memoryrefnew(fill4()), 3, true), k, true), :not_atomic, true)
refoffset(k::Int) = Core.memoryrefoffset(Core.memoryrefnew(fill4(), k, true))
memlength(n::Int) = length(Memory{Int16}(undef, n))
nothinglength(n::Int) = length(Memory{Nothing}(undef, n))
emptysame(n::Int8) = (Memory{Int}(undef, Int(n)) === Memory{Int}(undef, 0), Memory{Int8}(undef, 0) === Memory{Int8}(undef, 0))
const empty_in_session = Memory{Int}(undef, 0)
function empty_vectors()
    a, b = Int[], Int[]
    (a == b, isempty(a), a.ref.mem === b.ref.mem, a.ref.mem === Int8[].ref.mem, a.ref.mem === empty_in_session)
end
empty_id() = objectid(Int[].ref.mem) == objectid(Int[].ref.mem)
function empty_pointers()
    a, b = Int[], Int[]
    GC.@preserve a b pointer(a) == pointer(b)
end
function unionmem(x::Int, b::Bool)
    m = Memory{Union{Nothing, Int}}(undef, 3)
    m[1] = b ? nothing : x
    m[2] = x
    (m[1] === nothing, m[2], isassigned(m, 3), m[3] === nothing)
end
function boxedundef(x::Int)
    m = Memory{Any}(undef, 2)
    m[1] = x
    (isassigned(m, 1), isassigned(m, 2), (try m[2]; false catch e; e isa UndefRefError end), m[1])
end
function complexbytes(a::Int8, b::Int8)
    m = Memory{Complex{Int8}}(undef, 2)
    m[1] = Complex(a, b)
    m[2] = Complex(b, a)
    GC.@preserve m (unsafe_load(Ptr{Int16}(pointer(m)), 1), unsafe_load(Ptr{Int16}(pointer(m)), 2), unsafe_load(Ptr{Int8}(pointer(m)), 4))
end
function refpairs(x::Int)
    m = Memory{Tuple{Int, String}}(undef, 2)
    before = isassigned(m, 1)
    m[1] = (x, "a")
    (before, isassigned(m, 1), m[1][1], length(m[1][2]), isassigned(m, 2))
end
overlapcopy(k::Int8) = (v = collect(1:6); copyto!(v, 2, v, 1, Int(k)); (v[1], v[2], v[3], v[4], v[5], v[6]))
boolmem(a::Bool, b::Bool) = (m = Memory{Bool}(undef, 2); m[1] = a; m[2] = b; (m[1], m[2], m[1] & m[2]))
settype(x::Float64) = (m = Memory{Int}(undef, 1); Core.memoryrefset!(Core.memoryrefnew(m), x, :not_atomic, true))
# pointer_from_objref gives the address of a mutable object's fields: an Int32 read from
# one Ref and stored, as part of an Int, into another, then the object at that address.
function refptr(x::Int, y::Int32)
    r = Ref(x); q = Ref(y)
    GC.@preserve r q begin
        p = Base.unsafe_convert(Ptr{Int}, r)
        unsafe_store!(p, unsafe_load(Base.unsafe_convert(Ptr{Int32}, q)) + x)
        (r[], q[], unsafe_pointer_to_objref(Ptr{Cvoid}(p)) === r)
    end
end
function badorder(k::Int8)
    m = fill4()
    order = (:not_atomic, :sequentially_consistent, :monotonic, :bogus)[mod(k, 4) + 1]
    Core.memoryrefget(Core.memoryrefnew(m), order, true)
end

const J2L_ENTRIES = [
    Tuple{typeof(refstep), Int}, Tuple{typeof(refoffset), Int}, Tuple{typeof(emptysame), Int8},
    Tuple{typeof(empty_vectors)}, Tuple{typeof(empty_id)}, Tuple{typeof(empty_pointers)},
    Tuple{typeof(memlength), Int}, Tuple{typeof(nothinglength), Int}, Tuple{typeof(unionmem), Int, Bool},
    Tuple{typeof(boxedundef), Int},
    Tuple{typeof(complexbytes), Int8, Int8}, Tuple{typeof(refpairs), Int}, Tuple{typeof(overlapcopy), Int8},
    Tuple{typeof(boolmem), Bool, Bool}, Tuple{typeof(settype), Float64}, Tuple{typeof(badorder), Int8},
    Tuple{typeof(refptr), Int, Int32},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261102)
    for f in (empty_vectors, empty_id, empty_pointers)
        push!(J2L_CALLS, (string(nameof(f)), f, ()))
    end
    for k in -3:5
        push!(J2L_CALLS, ("refstep $k", refstep, (k,)))
        push!(J2L_CALLS, ("refoffset $k", refoffset, (k,)))
    end
    # Sizes whose outcome compiled Julia fixes: an unused allocation that passes the
    # size check may be deleted by the optimizer, so huge valid sizes are left out.
    for n in (-1, 0, 3, 1 << 62, typemax(Int))
        push!(J2L_CALLS, ("memlength $n", memlength, (n,)))
        push!(J2L_CALLS, ("nothinglength $n", nothinglength, (n,)))
    end
    push!(J2L_CALLS, ("nothinglength max-1", nothinglength, (typemax(Int) - 1,)))
    for k in Int8(0):Int8(3)
        push!(J2L_CALLS, ("badorder $k", badorder, (k,)))
    end
    for i in 1:30
        push!(J2L_CALLS, ("emptysame $i", emptysame, (rand(rng, Int8(0):Int8(2)),)))
        push!(J2L_CALLS, ("unionmem $i", unionmem, (rand(rng, Int), rand(rng, Bool))))
        push!(J2L_CALLS, ("boxedundef $i", boxedundef, (rand(rng, Int),)))
        push!(J2L_CALLS, ("complexbytes $i", complexbytes, (rand(rng, Int8), rand(rng, Int8))))
        push!(J2L_CALLS, ("refpairs $i", refpairs, (rand(rng, Int),)))
        push!(J2L_CALLS, ("overlapcopy $i", overlapcopy, (rand(rng, Int8(0):Int8(5)),)))
        push!(J2L_CALLS, ("boolmem $i", boolmem, (rand(rng, Bool), rand(rng, Bool))))
        push!(J2L_CALLS, ("settype $i", settype, (rand(rng, (1.0, 2.5, -0.0, NaN)),)))
        push!(J2L_CALLS, ("refptr $i", refptr, (rand(rng, Int), rand(rng, Int32))))
    end
end
