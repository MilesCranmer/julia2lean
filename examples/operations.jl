const I = Core.Intrinsics

# Conversions, checked unsigned arithmetic, copysign, fma, have_fma
op_fpext(x::Float32) = I.fpext(Float64, x)
op_fptrunc(x::Float64) = I.fptrunc(Float32, x)
op_uitofp64(x::UInt64) = I.uitofp(Float64, x)
op_uitofp32(x::UInt32) = I.uitofp(Float32, x)
op_uitofp8(x::UInt8) = I.uitofp(Float64, x)
op_cuadd64(x::UInt64, y::UInt64) = I.checked_uadd_int(x, y)
op_cusub64(x::UInt64, y::UInt64) = I.checked_usub_int(x, y)
op_cumul64(x::UInt64, y::UInt64) = I.checked_umul_int(x, y)
op_cuadd8(x::UInt8, y::UInt8) = I.checked_uadd_int(x, y)
op_cusub8(x::UInt8, y::UInt8) = I.checked_usub_int(x, y)
op_cumul8(x::UInt8, y::UInt8) = I.checked_umul_int(x, y)
op_cuadd_bool(x::Bool, y::Bool) = I.checked_uadd_int(x, y)
op_cusub_bool(x::Bool, y::Bool) = I.checked_usub_int(x, y)
op_cumul_bool(x::Bool, y::Bool) = I.checked_umul_int(x, y)
op_copysign64(x::Float64, y::Float64) = I.copysign_float(x, y)
op_copysign32(x::Float32, y::Float32) = I.copysign_float(x, y)
op_fma64(x::Float64, y::Float64, z::Float64) = I.fma_float(x, y, z)
op_fma32(x::Float32, y::Float32, z::Float32) = I.fma_float(x, y, z)
op_have_fma(T) = I.have_fma(T)

# Fields: modifyfield!, setfieldonce!, swapfield!, replacefield! and @atomic macros
struct ImmCell; x::Int; end
mutable struct MixCell
    const c::Int
    @atomic a::Int
    @atomic r::Any
    b::Int
    u::Any
    MixCell(c::Int, a::Int, b::Int) = new(c, a, nothing, b)
end
mutable struct UndefAtomic
    @atomic r::Any
    UndefAtomic() = new()
end

f_modify_non(x::Int) = (c = MixCell(1, 2, 3); p = modifyfield!(c, :b, +, x); (p.first, p.second, c.b))
f_modify_atom(x::Int, ord::Symbol) = (c = MixCell(1, 2, 3); p = modifyfield!(c, :a, +, x, ord); (p.first, p.second, @atomic c.a))
f_modify_macro(x::Int) = (c = MixCell(1, 2, 3); @atomic c.a += x; @atomic c.a)
f_modify_wrong_type() = (c = MixCell(1, 2, 3); modifyfield!(c, :b, (a, b) -> "bad", 1))
f_modify_unset() = (c = MixCell(1, 2, 3); modifyfield!(c, :u, +, 1))
f_modify_const() = (c = MixCell(1, 2, 3); modifyfield!(c, :c, +, 1))
f_modify_imm() = modifyfield!(ImmCell(1), :x, +, 1)
f_modify_wrong_ord1() = (c = MixCell(1, 2, 3); modifyfield!(c, :a, +, 1))
f_modify_wrong_ord2() = (c = MixCell(1, 2, 3); modifyfield!(c, :b, +, 1, :sequentially_consistent))
f_modify_bad_ord() = (c = MixCell(1, 2, 3); modifyfield!(c, :a, +, 1, :unordered))

f_setonce_non() = (c = MixCell(1, 2, 3); r1 = setfieldonce!(c, :u, 42); r2 = setfieldonce!(c, :u, 99); r3 = setfieldonce!(c, :b, 7); (r1, r2, r3, c.u, c.b))
f_setonce_atom(s::Symbol, f::Symbol) = (c = UndefAtomic(); r1 = setfieldonce!(c, :r, 11, s, f); r2 = setfieldonce!(c, :r, 22, s, f); (r1, r2, @atomic c.r))
f_setonce_macro() = (c = UndefAtomic(); r1 = @atomiconce c.r = 5; r2 = @atomiconce c.r = 6; (r1, r2, @atomic c.r))
f_setonce_bad_pair() = (c = UndefAtomic(); setfieldonce!(c, :r, 1, :monotonic, :sequentially_consistent))
f_setonce_wrong_type() = (c = MixCell(1, 2, 3); setfieldonce!(c, :a, "bad", :sequentially_consistent))
f_setonce_wrong_ord() = (c = UndefAtomic(); setfieldonce!(c, :r, 1))
f_swap_macro(x::Int) = (c = MixCell(1, 2, 3); old = @atomicswap c.a = x; (old, @atomic c.a))
f_replace_macro(e::Int, x::Int) = (c = MixCell(1, 2, 3); r = @atomicreplace c.a e => x; (r.old, r.success, @atomic c.a))

# Memory: AtomicMemory + memoryrefswap!, memoryrefmodify!, memoryrefreplace!, memoryrefsetonce!
function m_atomic_rw(x::Int, ord::Symbol)
    m = AtomicMemory{Int}(undef, 2)
    r = memoryref(m, 1)
    Core.memoryrefset!(r, x, ord, true)
    Core.memoryrefget(r, :acquire, true)
end
function m_swap(x::Int, ord::Symbol)
    m = AtomicMemory{Int}(undef, 1)
    @atomic m[1] = 10
    old = (@atomicswap :sequentially_consistent m[1] = x)
    old2 = Core.memoryrefswap!(memoryref(m, 1), x + 1, ord, true)
    (old, old2, @atomic m[1])
end
function m_swap_undef()
    m = AtomicMemory{Any}(undef, 1)
    r = memoryref(m, 1)
    caught = false
    try
        Core.memoryrefswap!(r, 77, :sequentially_consistent, true)
    catch e
        caught = e isa UndefRefError
    end
    (caught, Core.memoryrefget(r, :sequentially_consistent, true))
end
function m_modify(x::Int, ord::Symbol)
    m = AtomicMemory{Int}(undef, 1)
    @atomic m[1] = 5
    p = Core.memoryrefmodify!(memoryref(m, 1), +, x, ord, true)
    (p.first, p.second, @atomic m[1])
end
function m_modify_non(x::Int)
    m = Memory{Int}(undef, 1)
    m[1] = 5
    p = Core.memoryrefmodify!(memoryref(m, 1), *, x, :not_atomic, true)
    (p.first, p.second, m[1])
end
function m_replace(e::Int, x::Int, s::Symbol, f::Symbol)
    m = AtomicMemory{Int}(undef, 1)
    @atomic m[1] = 5
    r = Core.memoryrefreplace!(memoryref(m, 1), e, x, s, f, true)
    (r.old, r.success, @atomic m[1])
end
function m_setonce_any(s::Symbol, f::Symbol)
    m = AtomicMemory{Any}(undef, 1)
    r = memoryref(m, 1)
    a0 = Core.memoryref_isassigned(r, :acquire, true)
    ok1 = Core.memoryrefsetonce!(r, 123, s, f, true)
    a1 = Core.memoryref_isassigned(r, :acquire, true)
    ok2 = Core.memoryrefsetonce!(r, 456, s, f, true)
    (a0, ok1, a1, ok2, Core.memoryrefget(r, :acquire, true))
end
function m_setonce_bits()
    m = AtomicMemory{Int}(undef, 1)
    r = memoryref(m, 1)
    Core.memoryrefsetonce!(r, 9, :sequentially_consistent, :acquire, true)
end
m_empty_swap() = Core.memoryrefswap!(memoryref(AtomicMemory{Int}(undef, 0)), 1, :sequentially_consistent, true)
m_bad_ord_non() = (m = Memory{Int}(undef, 1); Core.memoryrefget(memoryref(m, 1), :acquire, true))
m_bad_ord_atom() = (m = AtomicMemory{Int}(undef, 1); Core.memoryrefget(memoryref(m, 1), :not_atomic, true))
m_bad_pair() = (m = AtomicMemory{Int}(undef, 1); Core.memoryrefreplace!(memoryref(m, 1), 0, 1, :monotonic, :acquire, true))
m_wrong_type() = (m = AtomicMemory{Int}(undef, 1); Core.memoryrefset!(memoryref(m, 1), "bad", :sequentially_consistent, true))

# Globals: get_binding_type, setglobal!, swapglobal!, modifyglobal!, replaceglobal!, setglobalonce!
global G_TYPED::Int
global G_UNTYPED
const G_CONST = 77

g_btype_typed() = (if false; G_TYPED; end; Core.get_binding_type(Main, :G_TYPED))
g_btype_untyped() = (if false; G_UNTYPED; end; Core.get_binding_type(Main, :G_UNTYPED))
g_btype_const() = (if false; G_CONST; end; Core.get_binding_type(Main, :G_CONST))
function g_set_swap_mod_rep()
    setglobal!(Main, :G_TYPED, 10)
    a = getglobal(Main, :G_TYPED, :acquire)
    b = swapglobal!(Main, :G_TYPED, 20, :sequentially_consistent)
    p = modifyglobal!(Main, :G_TYPED, +, 5, :acq_rel === :acq_rel ? :acquire_release : :monotonic)
    r1 = replaceglobal!(Main, :G_TYPED, 25, 30, :sequentially_consistent, :acquire)
    r2 = replaceglobal!(Main, :G_TYPED, 99, 40, :sequentially_consistent, :acquire)
    ok = setglobalonce!(Main, :G_TYPED, 50, :sequentially_consistent, :acquire)
    (a, b, p.first, p.second, r1.old, r1.success, r2.old, r2.success, ok, getglobal(Main, :G_TYPED))
end
function g_setonce_undef()
    d0 = isdefinedglobal(Main, :G_UNTYPED)
    ok1 = setglobalonce!(Main, :G_UNTYPED, 111)
    d1 = isdefinedglobal(Main, :G_UNTYPED)
    ok2 = setglobalonce!(Main, :G_UNTYPED, 222)
    (d0, ok1, d1, ok2, getglobal(Main, :G_UNTYPED))
end
g_wrong_type() = setglobal!(Main, :G_TYPED, "bad")
g_bad_ord() = setglobal!(Main, :G_TYPED, 1, :not_atomic)
g_const_err() = setglobal!(Main, :G_CONST, 1)
g_bad_pair() = replaceglobal!(Main, :G_TYPED, 1, 2, :monotonic, :acquire)

# Pointers: atomic_pointerset, atomic_pointerswap, atomic_pointermodify, atomic_pointerreplace, atomic_fence
function p_atomic_ops(x::Int64)
    r = Ref{Int64}(1)
    GC.@preserve r begin
        p = Ptr{Int64}(pointer_from_objref(r))
        p2 = I.atomic_pointerset(p, 10, :release)
        same = (p === p2)
        v1 = I.atomic_pointerref(p, :acquire)
        old = I.atomic_pointerswap(p, x, :sequentially_consistent)
        pr = I.atomic_pointermodify(p, +, 3, :acquire_release)
        rep1 = I.atomic_pointerreplace(p, x + 3, 99, :sequentially_consistent, :acquire)
        rep2 = I.atomic_pointerreplace(p, 0, 100, :sequentially_consistent, :acquire)
        I.atomic_fence(:sequentially_consistent)
        (same, v1, old, pr.first, pr.second, rep1.old, rep1.success, rep2.old, rep2.success, r[])
    end
end
function p_atomic_any()
    r = Ref{Any}(1)
    GC.@preserve r begin
        p = Ptr{Any}(pointer_from_objref(r))
        I.atomic_pointerset(p, 2, :release)
        old = I.atomic_pointerswap(p, 3, :sequentially_consistent)
        pr = I.atomic_pointermodify(p, +, 4, :sequentially_consistent)
        rep = I.atomic_pointerreplace(p, 7, 8, :sequentially_consistent, :acquire)
        (old, pr.first, pr.second, rep.old, rep.success, r[])
    end
end
p_bad_ord() = (r = Ref(1); GC.@preserve r I.atomic_pointerset(Ptr{Int64}(pointer_from_objref(r)), 2, :acquire))
p_bad_pair() = (r = Ref(1); GC.@preserve r I.atomic_pointerreplace(Ptr{Int64}(pointer_from_objref(r)), 1, 2, :monotonic, :acquire))
p_wrong_type() = (r = Ref(1); GC.@preserve r I.atomic_pointerset(Ptr{Int64}(pointer_from_objref(r)), 2.0, :release))
struct ThreeInts; a::Int; b::Int; c::Int; end
p_bad_size() = (r = Ref(ThreeInts(1, 2, 3)); GC.@preserve r I.atomic_pointerset(Ptr{ThreeInts}(pointer_from_objref(r)), ThreeInts(4, 5, 6), :release))
p_fence_bad() = I.atomic_fence(:unordered)

# Other reachable builtins: throw_methoderror, _call_in_world, _call_in_world_total, _compute_sparams, Core.getproperty/setproperty!
b_throw_me(x::Int) = Core.throw_methoderror(abs, x)
b_abs_warm(x::Int) = abs(x)
b_call_in_world(x::Int) = Core._call_in_world(Base.get_world_counter(), abs, x)
b_call_in_world_total(x::Int) = Core._call_in_world_total(Base.get_world_counter(), abs, x)
sp_helper(x::T, y::S) where {T, S} = (x, y)
const SP_METHOD = which(sp_helper, Tuple{Int, Float64})
b_compute_sparams() = (Core._compute_sparams(SP_METHOD, sp_helper, 1, 2.0), Core._compute_sparams(SP_METHOD, sp_helper, 1))
b_core_prop(x::Int) = (c = MixCell(1, 2, 3); Core.setproperty!(c, :b, x); Core.getproperty(c, :b))

# Errors that name the operation, functions that change what they update, and globals read through an import
said(e::TypeError) = (e.func, e.expected)
said(e::Union{ErrorException,ConcurrencyViolationError}) = e.msg
said(e) = typeof(e)
f_modify_error() = try modifyfield!(MixCell(1, 2, 3), :b, (a, b) -> "bad", 1) catch e; said(e) end
m_modify_error() = try Core.memoryrefmodify!(memoryref(Memory{Int}(undef, 1)), (a, b) -> "bad", 1, :not_atomic, true) catch e; said(e) end
function p_modify_error()
    r = Ref{Int64}(1)
    GC.@preserve r try
        I.atomic_pointermodify(Ptr{Int64}(pointer_from_objref(r)), (a, b) -> "bad", 1, :sequentially_consistent)
    catch e
        said(e)
    end
end
function f_modify_again()
    c = MixCell(1, 2, 3); calls = Ref(0)
    p = modifyfield!(c, :b, (old, x) -> (calls[] += 1; calls[] == 1 && (c.b = 10); old + x), 100)
    (p.first, p.second, c.b, calls[])
end
function m_modify_again()
    m = Memory{Int}(undef, 1); m[1] = 1; calls = Ref(0)
    p = Core.memoryrefmodify!(memoryref(m), (old, x) -> (calls[] += 1; calls[] == 1 && (m[1] = 10); old + x), 100, :not_atomic, true)
    (p.first, p.second, m[1], calls[])
end
module OpsOwner; global later::Int; global later_field::Int; const fixed = 3; end
module OpsImporter; import ..OpsOwner: later, later_field, fixed; end
function g_import_after_write()
    before = isdefinedglobal(OpsImporter, :later)
    setglobal!(OpsOwner, :later, 5)
    (before, isdefinedglobal(OpsImporter, :later), isdefinedglobal(OpsImporter, :later, false), getglobal(OpsImporter, :later))
end
function g_field_after_write()
    setglobal!(OpsOwner, :later_field, 6)
    (getfield(OpsOwner, :later_field), getfield(OpsImporter, :later_field), isdefined(OpsImporter, :later_field))
end
g_errors(M::Module, order::Symbol) = try setglobal!(M, :fixed, 4, order) catch e; said(e) end
g_imported_error() = (getglobal(OpsImporter, :fixed), g_errors(OpsImporter, :release), g_errors(OpsImporter, :not_atomic))
g_constant_error() = (getglobal(OpsOwner, :fixed), g_errors(OpsOwner, :release), g_errors(OpsOwner, :not_atomic))

const J2L_CALLS = Any[]
for x in (0.0f0, -0.0f0, 1.5f0, -3.25f0, Float32(Inf), Float32(-Inf), NaN32, floatmin(Float32), nextfloat(0.0f0))
    push!(J2L_CALLS, ("fpext $x", op_fpext, (x,)))
end
for x in (0.0, -0.0, 1.5, -3.25, Inf, -Inf, NaN, 1e300, 1e-40, 1.0 + 2.0^-24)
    push!(J2L_CALLS, ("fptrunc $x", op_fptrunc, (x,)))
end
for x in (UInt64(0), UInt64(1), UInt64(2)^53, UInt64(2)^53 + 1, typemax(UInt64))
    push!(J2L_CALLS, ("uitofp64 $x", op_uitofp64, (x,)))
end
for x in (UInt32(0), UInt32(1), typemax(UInt32))
    push!(J2L_CALLS, ("uitofp32 $x", op_uitofp32, (x,)))
end
push!(J2L_CALLS, ("uitofp8 255", op_uitofp8, (UInt8(255),)))
for (a, b) in ((UInt64(0), UInt64(0)), (UInt64(0), UInt64(1)), (typemax(UInt64), UInt64(1)), (typemax(UInt64), typemax(UInt64)), (UInt64(1) << 32, UInt64(1) << 32))
    push!(J2L_CALLS, ("cuadd64 $a $b", op_cuadd64, (a, b)))
    push!(J2L_CALLS, ("cusub64 $a $b", op_cusub64, (a, b)))
    push!(J2L_CALLS, ("cumul64 $a $b", op_cumul64, (a, b)))
end
for (a, b) in ((0x00, 0x01), (0xc8, 0x64), (0xff, 0xff))
    push!(J2L_CALLS, ("cuadd8 $a $b", op_cuadd8, (a, b)))
    push!(J2L_CALLS, ("cusub8 $a $b", op_cusub8, (a, b)))
    push!(J2L_CALLS, ("cumul8 $a $b", op_cumul8, (a, b)))
end
push!(J2L_CALLS, ("cuadd_bool tt", op_cuadd_bool, (true, true)), ("cuadd_bool ft", op_cuadd_bool, (false, true)),
      ("cusub_bool ft", op_cusub_bool, (false, true)), ("cumul_bool tt", op_cumul_bool, (true, true)))
for (x, y) in ((1.0, -2.0), (-1.0, 0.0), (1.0, -0.0), (0.0, -1.0), (Inf, -1.0), (NaN, -1.0), (1.0, NaN))
    push!(J2L_CALLS, ("copysign64 $x $y", op_copysign64, (x, y)))
end
push!(J2L_CALLS, ("copysign32", op_copysign32, (1.5f0, -0.0f0)))
for (x, y, z) in ((1.0 + 2.0^-52, 1.0 - 2.0^-52, -1.0), (1.5, 2.5, 0.25), (-0.0, 0.0, -0.0), (0.0, 0.0, -0.0),
                  (Inf, 0.0, 1.0), (Inf, 1.0, -Inf), (Inf, 1.0, Inf), (NaN, 1.0, 2.0), (1.0, NaN, 2.0), (1.0, 2.0, NaN),
                  (NaN, NaN, NaN), (Inf, 0.0, NaN))
    push!(J2L_CALLS, ("fma64 $x $y $z", op_fma64, (x, y, z)))
end
for (x, y, z) in ((1.0f0 + 2.0f0^-23, 1.0f0 - 2.0f0^-23, -1.0f0), (Inf32, 0.0f0, NaN32), (NaN32, 1.0f0, 2.0f0))
    push!(J2L_CALLS, ("fma32 $x $y $z", op_fma32, (x, y, z)))
end
for T in (Float64, Float32, Float16, Int64, Union{Int, Float64}, 1)
    push!(J2L_CALLS, ("have_fma $T", op_have_fma, (T,)))
end
push!(J2L_CALLS,
    ("f_modify_non", f_modify_non, (7,)),
    ("f_modify_atom mono", f_modify_atom, (7, :monotonic)),
    ("f_modify_atom acq", f_modify_atom, (7, :acquire)),
    ("f_modify_atom rel", f_modify_atom, (7, :release)),
    ("f_modify_atom acqrel", f_modify_atom, (7, :acquire_release)),
    ("f_modify_atom seqcst", f_modify_atom, (7, :sequentially_consistent)),
    ("f_modify_macro", f_modify_macro, (5,)),
    ("f_modify_wrong_type", f_modify_wrong_type, ()),
    ("f_modify_unset", f_modify_unset, ()),
    ("f_modify_const", f_modify_const, ()),
    ("f_modify_imm", f_modify_imm, ()),
    ("f_modify_wrong_ord1", f_modify_wrong_ord1, ()),
    ("f_modify_wrong_ord2", f_modify_wrong_ord2, ()),
    ("f_modify_bad_ord", f_modify_bad_ord, ()),
    ("f_setonce_non", f_setonce_non, ()),
    ("f_setonce_atom", f_setonce_atom, (:sequentially_consistent, :acquire)),
    ("f_setonce_macro", f_setonce_macro, ()),
    ("f_setonce_bad_pair", f_setonce_bad_pair, ()),
    ("f_setonce_wrong_type", f_setonce_wrong_type, ()),
    ("f_setonce_wrong_ord", f_setonce_wrong_ord, ()),
    ("f_swap_macro", f_swap_macro, (9,)),
    ("f_replace_macro hit", f_replace_macro, (2, 9)),
    ("f_replace_macro miss", f_replace_macro, (99, 9)),
    ("m_atomic_rw rel", m_atomic_rw, (42, :release)),
    ("m_atomic_rw seqcst", m_atomic_rw, (42, :sequentially_consistent)),
    ("m_swap", m_swap, (7, :acquire_release)),
    ("m_swap_undef", m_swap_undef, ()),
    ("m_modify", m_modify, (8, :sequentially_consistent)),
    ("m_modify_non", m_modify_non, (4,)),
    ("m_replace hit", m_replace, (5, 9, :sequentially_consistent, :acquire)),
    ("m_replace miss", m_replace, (0, 9, :sequentially_consistent, :acquire)),
    ("m_setonce_any", m_setonce_any, (:sequentially_consistent, :acquire)),
    ("m_setonce_bits", m_setonce_bits, ()),
    ("m_empty_swap", m_empty_swap, ()),
    ("m_bad_ord_non", m_bad_ord_non, ()),
    ("m_bad_ord_atom", m_bad_ord_atom, ()),
    ("m_bad_pair", m_bad_pair, ()),
    ("m_wrong_type", m_wrong_type, ()),
    ("g_btype_typed", g_btype_typed, ()),
    ("g_btype_untyped", g_btype_untyped, ()),
    ("g_btype_const", g_btype_const, ()),
    ("g_set_swap_mod_rep", g_set_swap_mod_rep, ()),
    ("g_setonce_undef", g_setonce_undef, ()),
    ("g_wrong_type", g_wrong_type, ()),
    ("g_bad_ord", g_bad_ord, ()),
    ("g_const_err", g_const_err, ()),
    ("g_bad_pair", g_bad_pair, ()),
    ("p_atomic_ops", p_atomic_ops, (42,)),
    ("p_atomic_any", p_atomic_any, ()),
    ("p_bad_ord", p_bad_ord, ()),
    ("p_bad_pair", p_bad_pair, ()),
    ("p_wrong_type", p_wrong_type, ()),
    ("p_bad_size", p_bad_size, ()),
    ("p_fence_bad", p_fence_bad, ()),
    ("b_throw_me", b_throw_me, (-3,)),
    ("b_abs_warm", b_abs_warm, (-5,)),
    ("b_call_in_world", b_call_in_world, (-7,)),
    ("b_call_in_world_total", b_call_in_world_total, (-9,)),
    ("b_compute_sparams", b_compute_sparams, ()),
    ("b_core_prop", b_core_prop, (55,)),
    ("f_modify_error", f_modify_error, ()),
    ("m_modify_error", m_modify_error, ()),
    ("p_modify_error", p_modify_error, ()),
    ("f_modify_again", f_modify_again, ()),
    ("m_modify_again", m_modify_again, ()),
    ("g_import_after_write", g_import_after_write, ()),
    ("g_field_after_write", g_field_after_write, ()),
    ("g_imported_error", g_imported_error, ()),
    ("g_constant_error", g_constant_error, ()),
)
const J2L_ENTRIES = Any[Tuple{Core.Typeof(f), map(Core.Typeof, args)...} for (_, f, args) in J2L_CALLS]
