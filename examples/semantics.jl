# Callee types in method signatures, including a type variable inside a union.
abstract type UA end
struct UA1 <: UA end
(f::Union{F,Missing})(x::Int) where {F<:UA} = 2
abstract type UB end
struct UB1 <: UB end
(f::Union{UB,Missing,Nothing})(x) = 1
(f::Union{F,Missing})(x::Float64) where {F<:UB} = 2
struct D1 end
(t::UnionAll)(x::D1) = :unionall
only_method() = UA1()(1)
more_specific() = UB1()(1.0)
unionall_method() = Vector(D1())

mutable struct MB
    a::Int
end
function set_order(n)
    s = Set{MB}()
    for i in 1:n
        push!(s, MB(i))
    end
    v = 0
    for x in s
        v = 10v + x.a
    end
    v
end
function dict_first(n)
    d = Dict{Any,Int}()
    for i in 1:n
        d[MB(i)] = i
    end
    first(values(d))
end
fresh_value() = objectid(Ref(1))
fresh_hash() = hash(MB(3))
same_id() = (a = Ref(1); objectid(a) == objectid(a))
ptrval() = UInt(pointer_from_objref(Ref(1)))
cpu_target() = unsafe_string(Base.JLOptions().cpu_target)

# A pointer can outlive its referent. Julia may reuse the same stack slot.
@noinline paddr(x) = (r = Ref(x); GC.@preserve r pointer_from_objref(r))
@noinline addr(x) = (r = Ref(x); GC.@preserve r UInt(pointer_from_objref(r)))
w_stack_eq() = addr(1) == addr(2)
w_stack_ne() = addr(1) != addr(2)
w_stack_ptr() = paddr(1) == paddr(2)
w_stack_uegal() = addr(1) === addr(2)
w_stack_tuple() = (addr(1), 1) == (addr(2), 1)
w_stack_int(n) = addr(n) == addr(n + 1) ? n : -n
c_arg(x::Int) = paddr(x) === paddr(x + 1)
@noinline refaddr(x) = (r = Ref(x); GC.@preserve r UInt(Base.unsafe_convert(Ptr{Int}, r)))
d_next(n) = refaddr(n) != refaddr(n + 1) ? n : 0
d_ccall_ref(n) = refaddr(n) - refaddr(n + 1) == 0
function w_stack_loop(n)
    p = addr(0)
    c = 0
    for i in 1:n
        c += addr(i) == p
    end
    c
end
function d_loop(n)
    c, q = 0, C_NULL
    for i in 1:n
        r = Ref(i)
        GC.@preserve r begin
            p = pointer_from_objref(r)
            c += p == q
            q = p
        end
    end
    c
end
@noinline keep(x) = (Base.donotdelete(x); x)
@noinline vaddr(x) = (v = [x, x]; GC.@preserve v pointer(v))
c_vectors() = vaddr(1) === vaddr(2)
d_mem() = pointer(keep(Vector{UInt8}(undef, 128))) == pointer(keep(Vector{UInt8}(undef, 128)))
function d_grown()
    a = Vector{Int}(undef, 16)
    p = pointer(a)
    resize!(a, 80)
    p == pointer(keep(Vector{Int}(undef, 16)))
end
w_stack_egal() = paddr(1) === paddr(2)
stack_tuple() = (paddr(1), 1) === (paddr(2), 1)
mutable struct PointerCell
    p::Ptr{Cvoid}
end
stack_replace() = replacefield!(PointerCell(paddr(1)), :p, paddr(2), C_NULL).success
same_pointer() = (p = paddr(1); p === p)
null_pointer() = C_NULL === Ptr{Cvoid}(0)
struct HeldPointer
    p::Ptr{Cvoid}
    n::Int
end
c_struct() = HeldPointer(paddr(1), 1) === HeldPointer(paddr(2), 1)
c_named() = (; a = (paddr(1),), b = 2) === (; a = (paddr(2),), b = 2)
c_reint() = reinterpret(UInt, paddr(1)) == reinterpret(UInt, paddr(2))
c_isless() = isless(paddr(1), paddr(2)) || isless(paddr(2), paddr(1))
c_hash() = hash(paddr(1)) == hash(paddr(2))
c_in() = paddr(1) in (paddr(2), C_NULL)
c_dict() = haskey(Dict(paddr(1) => 1), paddr(2))
c_set() = length(Set([paddr(1), paddr(2)]))
c_idset() = length(push!(push!(Base.IdSet{Any}(), paddr(1)), paddr(2)))
c_union() = (v = Union{Int,Ptr{Cvoid}}[paddr(1), paddr(2)]; v[1] === v[2])
function c_memcmp()
    a, b = [paddr(1)], [paddr(2)]
    GC.@preserve a b ccall(:memcmp, Cint, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t),
                           pointer(a), pointer(b), sizeof(Ptr{Cvoid})) == 0
end
mutable struct AtomicCell
    @atomic s::HeldPointer
end
function c_atomic()
    c = AtomicCell(HeldPointer(paddr(1), 1))
    (@atomicreplace c.s HeldPointer(paddr(2), 1) => HeldPointer(C_NULL, 0)).success
end
function c_memreplace()
    m = AtomicMemory{Ptr{Cvoid}}(undef, 1)
    @atomic m[1] = paddr(1)
    (@atomicreplace m[1] paddr(2) => C_NULL).success
end

mutable struct Empty end
w_empty_eq() = (a = Empty(); b = Empty(); GC.@preserve a b pointer_from_objref(a) == pointer_from_objref(b))
w_empty_low() = UInt(pointer_from_objref(Empty())) & UInt(15)
function w_empty_heap()
    a, b, c = keep(Empty()), keep(Empty()), keep(Empty())
    GC.@preserve a b c lowbits(a) + lowbits(b) + lowbits(c)
end
lowbits(x) = UInt(pointer_from_objref(x)) & UInt(15)
m_ref_none() = (a = keep(Ref(nothing)); b = keep(Ref(nothing)); GC.@preserve a b lowbits(a) + lowbits(b))
m_ref_none_eq() = (a = Ref(nothing); b = Ref(nothing); GC.@preserve a b pointer_from_objref(a) == pointer_from_objref(b))
k_nothing() = (a = Vector{Nothing}(undef, 3); GC.@preserve a (pointer(a, 2) == pointer(a), pointer(a) == C_NULL))
k_null_empty() = (a = Int[]; GC.@preserve a pointer(a) == C_NULL)
dead_nonnull() = addr(1) != 0
zero_nonnull() = pointer_from_objref(Empty()) != C_NULL
layout_nonnull() = Int.layout != C_NULL
symbol_nonnull() = pointer_from_objref(:abc) != C_NULL
type_nonnull() = pointer_from_objref(Int) != C_NULL
module_nonnull() = pointer_from_objref(Base) != C_NULL
session_nonnull() = Base.JLOptions().julia_bin != C_NULL
function d_opaque_end()
    a = zeros(UInt8, 32)
    GC.@preserve a pointer(a) + 32 == Ptr{UInt8}(Base.JLOptions().julia_bin)
end

function same_allocation()
    a = [10, 20]
    GC.@preserve a begin
        p, q = pointer(a), pointer(a, 2)
        (p != C_NULL, q - p, p - q, p < q, p <= p, p === q,
         UInt(p) == UInt(q), Int(q) - Int(p), UInt(q) === UInt(p) + UInt(8))
    end
end
function one_past()
    a = [10, 20]
    GC.@preserve a begin
        p, q = pointer(a), pointer(a) + sizeof(a)
        (q != C_NULL, p < q, q - p, q === pointer(a, 3), UInt(q) - UInt(p), q - 16 == p)
    end
end
function k_round()
    a = [10, 20, 30]
    GC.@preserve a begin
        u = UInt(8) + UInt(pointer(a))
        i = Int(pointer(a)) + 16
        unsafe_store!(Ptr{Int}(u), 21)
        (unsafe_load(Ptr{Int}(i)), a[2], reinterpret(Ptr{Int}, u) == pointer(a, 2),
         reinterpret(Int, u) == i - 8, Ptr{Int}(u - UInt(8)) === pointer(a))
    end
end
function address_types()
    a = [1]
    GC.@preserve a begin
        u = UInt(pointer(a))
        (u isa Unsigned, typeof(Int(pointer(a))) === Int, u === nothing,
         u === Int(pointer(a)), (u, (u,)) === (u, (u,)), Core.svec(u)[1] === u)
    end
end
address_tuple() = ((addr(1),), 2) === ((addr(2),), 2)
address_svec() = Core.svec(addr(1)) === Core.svec(addr(2))
address_svec_get() = Core.svec(addr(1))[1] == addr(2)
address_replace() = replacefield!(Ref(addr(1)), :x, addr(2), UInt(0)).success
live_eq() = (a = [1]; b = [2]; GC.@preserve a b pointer(a) == pointer(b))
live_egal() = (a = [1]; b = [2]; GC.@preserve a b pointer(a) === pointer(b))
g_end() = (a = [1, 2]; b = [3]; GC.@preserve a b pointer(a) + 16 == pointer(b))
g_end_egal() = (a = [1, 2]; b = [3]; GC.@preserve a b pointer(a) + 16 === pointer(b))
g_order() = (a = [1]; b = [2]; GC.@preserve a b UInt(pointer(a)) < UInt(pointer(b)))
g_diff() = (a = [1]; b = [2]; GC.@preserve a b UInt(pointer(a)) - UInt(pointer(b)))
before_start() = (a = [1]; GC.@preserve a pointer(a) - 1 == C_NULL)
after_end() = (a = [1]; GC.@preserve a pointer(a) + 9 == C_NULL)
outside_order() = (a = [1]; GC.@preserve a pointer(a) < pointer(a) + 9)
outside_diff() = (a = [1]; GC.@preserve a pointer(a) - 1 - pointer(a))
outside_egal() = (a = [1]; GC.@preserve a pointer(a) + 9 === pointer(a))

# Plain integers can coincide with the numbers used to identify objects and layouts.
plain_bits(x) = (x == 0, x === x + UInt(1), x & UInt(15), x - UInt(1), x % UInt8, hash(x))
g_eqself(x) = addr(1) == x
g_window() = addr(1) === UInt(2)^41
g_layouts() = Int.layout == UInt.layout
g_layoutord() = Int.layout < Float32.layout
g_layoutnum() = UInt(Int.layout) & UInt(7)
g_and31() = addr(1) & UInt(31)
g_shift() = addr(1) >> 2
g_rem() = addr(1) % UInt(7)
g_print() = string(addr(1))
g_heap_string() = (s = String(UInt8[97, 98]); GC.@preserve s UInt(pointer(s)) & UInt(8))
g_bytes() = reinterpret(UInt8, [addr(1)])[1]
g_hash() = hash(addr(1))
g_id() = objectid(addr(1))
g_trunc() = addr(1) % UInt32
g_widen() = UInt128(addr(1)) == 0
g_floatbits() = reinterpret(Float64, addr(1)) == 0.0
g_mul() = addr(1) * UInt(2)
g_add2() = addr(1) + addr(2)
g_store() = (m = Memory{UInt}(undef, 1); GC.@preserve m unsafe_store!(pointer(m), addr(1)); m[1] == 0)
g_array() = UInt[addr(1)][1] == 0
g_ptrreint() = (v = [paddr(1)]; reinterpret(UInt, v)[1])
g_val() = Val(addr(1)) isa Val{UInt(1)}
c_valstruct() = Val((paddr(1), 1)) === Val((paddr(2), 1))

const A = String(UInt8['a', 'b', 'c'])
const B = String(UInt8['a', 'b', 'c'])
m_val_str(s, t) = GC.@preserve s t Val(pointer(s)) === Val(pointer(t))
m_tuple_str(s, t) = GC.@preserve s t (pointer(s), 1) === (pointer(t), 1)
m_substr(s, t) = (u = SubString(s, 2); GC.@preserve s t pointer(u) - pointer(t))
m_wrap_str(s, t) = (v = unsafe_wrap(Vector{UInt8}, s); GC.@preserve s v t pointer(v) - pointer(t))
w_str_eq(s, t) = GC.@preserve s t pointer(s) == pointer(t)
w_str_lt(s, t) = GC.@preserve s t pointer(s) < pointer(t)
w_str_next(s, t) = GC.@preserve s t pointer(s) < pointer(t, 2)
w_str_sub(s, t) = GC.@preserve s t pointer(s) - pointer(t)
w_str_isub(s, t) = GC.@preserve s t Int(pointer(s)) - Int(pointer(t))
w_sym_sub() = Base.unsafe_convert(Ptr{UInt8}, :abc) - pointer("abc")
function k_substring()
    s = String(UInt8['a', 'b', 'c'])
    t = SubString(s, 2, 3)
    GC.@preserve s (pointer(t) == pointer(s, 2), pointer(t) - pointer(s), pointer(t) > pointer(s))
end
function heap_strings()
    s, t = String(UInt8['a', 'b']), String(UInt8['a', 'b'])
    GC.@preserve s t pointer(s) === pointer(t)
end

# The view and the buffer have different Memory objects but share bytes.
const BUF = zeros(UInt8, 64)
const PART = unsafe_wrap(Vector{UInt8}, pointer(BUF), 8)
const OFF1 = unsafe_wrap(Vector{UInt8}, pointer(BUF) + 1, 8)
const TAKEN = (io = IOBuffer(); write(io, "hello, world"); take!(io))
const WRAPPED = unsafe_wrap(Vector{UInt8}, A)
w_const_part() = pointer(PART) == pointer(BUF)
w_start_eq(a, b) = GC.@preserve a b pointer(a) == pointer(b)
w_const_starts() = w_start_eq(PART, BUF)
w_const_same() = pointer(PART) === pointer(BUF)
w_const_starts1() = pointer(OFF1) == pointer(BUF) + 1
w_const_text() = pointer(WRAPPED) == pointer(A)
w_const_taken() = UInt(pointer(TAKEN)) & UInt(15)
w_const_wrapped() = UInt(pointer(WRAPPED)) & UInt(15)
w_const_off() = UInt(pointer(OFF1)) & UInt(15)
w_const_unaligned() = UInt(pointer(OFF1)) & UInt(7)
w_const_branch(n) = w_const_taken() == 0 ? n : -n
w_const_store() = (@inbounds PART[1] = 0x07; r = BUF[1]; PART[1] = 0x00; r)

grow(t, n) = n == 0 ? length(t) : grow((t..., n), n - 1)
up(::Val{N}, n) where {N} = n == 0 ? N : up(Val{N + 1}(), n - 1)

const J2L_CALLS = Any[(string(f), f, ()) for f in
    (only_method, more_specific, unionall_method, fresh_value, fresh_hash, same_id, ptrval, cpu_target)]
push!(J2L_CALLS, ("set_order 3", set_order, (3,)), ("dict_first 3", dict_first, (3,)),
      ("grow 3", grow, ((), 3)), ("up 3", up, (Val(0), 3)))
for f in (w_stack_egal, stack_tuple, stack_replace, same_pointer, null_pointer, w_const_store,
          w_stack_eq, w_stack_ne, w_stack_ptr, w_stack_uegal, w_stack_tuple, c_vectors, d_mem,
          d_grown, c_struct, c_named, c_reint, c_isless, c_hash, c_in, c_dict, c_set, c_idset,
          c_union, c_memcmp, c_atomic, c_memreplace, w_empty_eq, w_empty_low, w_empty_heap,
          m_ref_none, m_ref_none_eq, k_nothing, k_null_empty, same_allocation, one_past,
          dead_nonnull, zero_nonnull, layout_nonnull, symbol_nonnull, type_nonnull, module_nonnull,
          session_nonnull, d_opaque_end, g_shift, g_rem, g_print, g_heap_string, g_bytes,
          k_round, address_types, address_tuple, address_svec, address_svec_get, address_replace,
          live_eq, live_egal, g_end, g_end_egal, g_order, g_diff, before_start, after_end,
          outside_order, outside_diff, outside_egal, g_window, g_layouts, g_layoutord, g_layoutnum,
          g_and31, g_hash, g_id, g_trunc, g_widen, g_floatbits, g_mul, g_add2, g_store, g_array,
          g_ptrreint, g_val, c_valstruct, w_sym_sub, k_substring, heap_strings, w_const_part,
          w_const_same, w_const_starts,
          w_const_starts1, w_const_text, w_const_taken, w_const_wrapped, w_const_off, w_const_unaligned)
    push!(J2L_CALLS, (string(f), f, ()))
end
push!(J2L_CALLS, ("w_stack_int 5", w_stack_int, (5,)), ("w_stack_loop 4", w_stack_loop, (4,)),
      ("d_loop 5", d_loop, (5,)), ("w_const_branch 3", w_const_branch, (3,)),
      ("c_arg", c_arg, (5,)), ("d_next 7", d_next, (7,)), ("d_ccall_ref 1", d_ccall_ref, (1,)))
for f in (m_val_str, m_tuple_str, m_substr, m_wrap_str, w_str_eq, w_str_lt, w_str_next, w_str_sub, w_str_isub)
    push!(J2L_CALLS, (string(f), f, (A, B)), ("$f swapped", f, (B, A)))
end
for x in (UInt(0), UInt(4096), UInt(2)^41, UInt(3) * UInt(2)^41, UInt(2)^62, UInt(0x15a5a5a0000))
    push!(J2L_CALLS, ("plain_bits $x", plain_bits, (x,)), ("g_eqself $x", g_eqself, (x,)))
end

# Julia makes a tuple type with an element type that is not concrete anew each time, and
# looks up every other type (src/jltypes.c:inst_datatype_inner).
struct HoldTypes
    made_twice::Tuple{Union{Int,String}}
    stored_once::Vector{Tuple{Union{Int,String}}}
end
@noinline union_of(X, Y) = Union{X,Y}
@noinline int_or_string() = union_of(Base.inferencebarrier(Int), Base.inferencebarrier(String))
type_made_twice() = pointer_from_objref(Tuple{int_or_string()}) == pointer_from_objref(Tuple{int_or_string()})
type_made_twice_egal() = pointer_from_objref(Tuple{int_or_string()}) === pointer_from_objref(Tuple{int_or_string()})
type_stored_once() = pointer_from_objref(Vector{Tuple{int_or_string()}}) == pointer_from_objref(Vector{Tuple{int_or_string()}})
hold_types() = HoldTypes((1,), []).made_twice === (1,)
# Julia returns the lower bound itself for an equal type.
equals_bound(::Type{T}) where {T>:(Type{<:Any})} = T
bound_twice() = equals_bound(Type) === Type
above_bound() = equals_bound(Any) === Any
# As a parameter, a type equal to its type name's own type becomes that type.
struct Wrapped{T<:Integer,S} end
struct Depends{A,B<:AbstractArray{A}} end
@noinline same_parameter(x, y) = Ref{x} === Ref{y}
const WRAPPED_TYPES = (Wrapped{T,S} where {T,S}, Wrapped{T,S} where {T<:Integer,S}, Wrapped{T,S} where {S,T<:Integer}, Wrapped{T,S} where {T<:Int,S})
const DEPENDS_TYPES = (Depends{X,Y} where {X,Y<:AbstractArray{X}}, Depends{X,Y} where {X,Y})
const OTHER_TYPES = (Array{T,T} where T, Type{<:Any}, Vector{<:Any})
wrapper_parameters() = map(x -> same_parameter(x, Wrapped), WRAPPED_TYPES)
dependent_parameters() = map(x -> same_parameter(x, Depends), DEPENDS_TYPES)
other_parameters() = map(same_parameter, OTHER_TYPES, (Array, Type, Array))
# Equal types written with other variables are one object as the type of a value or with parameters, but tuple types need not be.
const WRITTEN = (Ref{Vector{<:Any}}, Ref{Union{Int,Type{<:Any}}}, Ref{Tuple{Int,T} where T}, Ref{Union{Int,Array{T,N} where {N,T}}}, Ref{Vector{<:Integer}})
const WRITTEN_AGAIN = (Ref{Vector}, Ref{Union{Int,Type}}, Ref{Tuple{Int,S} where S}, Ref{Union{Int,Array}}, Ref{Vector})
@noinline same_types(@nospecialize(x), @nospecialize(y)) = x === y
written_twice() = map(same_types, WRITTEN, WRITTEN_AGAIN)
written_values() = (same_types(Val(Vector{<:Any}), Val(Vector)), same_types(Val(Vector{<:Integer}), Val(Vector)))
written_unionall() = same_types(Vector{<:Any}, Vector)
written_tuple() = same_types(Tuple{Vector{<:Any}}, Tuple{Vector})
# Each member of a union on the left has variables of its own.
union_members() = (Union{Type{Int},Type{Float64}} <: Type, Union{Tuple{Int,Int},Tuple{Float64,Float64}} <: (Tuple{T,T} where T),
    Union{Tuple{Int,Int},Tuple{Int,Float64}} <: (Tuple{T,T} where T), Union{Vector{Int},Vector{String}} <: (Vector{T} where T<:Real))
for f in (wrapper_parameters, dependent_parameters, other_parameters, written_twice, written_values, written_unionall, written_tuple, union_members, type_made_twice, type_made_twice_egal, type_stored_once, hold_types, bound_twice, above_bound)
    push!(J2L_CALLS, (string(f), f, ()))
end
const J2L_ENTRIES = Any[Tuple{Core.Typeof(f), map(Core.Typeof, args)...} for (_, f, args) in J2L_CALLS]
