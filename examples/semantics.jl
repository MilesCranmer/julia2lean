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
w_stack_egal() = paddr(1) === paddr(2)
stack_tuple() = (paddr(1), 1) === (paddr(2), 1)
mutable struct PointerCell
    p::Ptr{Cvoid}
end
stack_replace() = replacefield!(PointerCell(paddr(1)), :p, paddr(2), C_NULL).success
same_pointer() = (p = paddr(1); p === p)
null_pointer() = C_NULL === Ptr{Cvoid}(0)

const A = String(UInt8['a', 'b', 'c'])
const B = String(UInt8['a', 'b', 'c'])
m_val_str(s, t) = GC.@preserve s t Val(pointer(s)) === Val(pointer(t))

# The view and the buffer have different Memory objects but share bytes.
const BUF = zeros(UInt8, 64)
const PART = unsafe_wrap(Vector{UInt8}, pointer(BUF), 8)
w_const_store() = (@inbounds PART[1] = 0x07; r = BUF[1]; PART[1] = 0x00; r)

grow(t, n) = n == 0 ? length(t) : grow((t..., n), n - 1)
up(::Val{N}, n) where {N} = n == 0 ? N : up(Val{N + 1}(), n - 1)

const J2L_CALLS = Any[(string(f), f, ()) for f in
    (only_method, more_specific, unionall_method, fresh_value, fresh_hash, same_id, ptrval, cpu_target)]
push!(J2L_CALLS, ("set_order 3", set_order, (3,)), ("dict_first 3", dict_first, (3,)),
      ("grow 3", grow, ((), 3)), ("up 3", up, (Val(0), 3)))
for f in (w_stack_egal, stack_tuple, stack_replace, same_pointer, null_pointer, w_const_store)
    push!(J2L_CALLS, (string(f), f, ()))
end
push!(J2L_CALLS, ("m_val_str", m_val_str, (A, B)))
const J2L_ENTRIES = Any[Tuple{Core.Typeof(f), map(Core.Typeof, args)...} for (_, f, args) in J2L_CALLS]
