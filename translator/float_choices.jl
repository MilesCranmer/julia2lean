# Import needs a single answer for every argument. Recorded calls can instead
# replay the lowered loop in order and pick the target's conversion result.
function known_operand(src, x)
    t = operand_lattice(src, x)
    t isa Core.Const ? t.val : singleton_value(Core.Compiler.widenconst(t))
end

call_target(src, st) = Meta.isexpr(st, :call) ? known_operand(src, st.args[1]) : nothing

"""Can a value of type `T` be a float or have one in a field?"""
holdsfloat(T) = typeintersect(T, AbstractFloat) !== Union{} || isbitstype(T) && any(holdsfloat, fieldtypes(T))

const FLOAT_ARITHMETIC = (:add_float, :sub_float, :mul_float, :div_float, :neg_float,
    :add_float_fast, :sub_float_fast, :mul_float_fast, :div_float_fast, :neg_float_fast,
    :muladd_float, :fma_float, :min_float, :max_float, :sqrt_llvm, :sqrt_llvm_fast,
    :ceil_llvm, :floor_llvm, :rint_llvm, :trunc_llvm)
function floating_arithmetic(src, i)
    st = src.code[i]
    Meta.isexpr(st, :invoke) && return holdsfloat(operand_type(src, Core.SSAValue(i)))
    Meta.isexpr(st, :call) || return false
    f = call_target(src, st)
    f isa Core.IntrinsicFunction || return !(f isa Core.Builtin)  # unresolved call
    nameof(f) in FLOAT_ARITHMETIC
end

"""The statements of the body of each `@simd` loop in lowered code, without the loop's test."""
function simd_bodies(code)
    bodies = UnitRange{Int}[]
    for (i, st) in pairs(code)
        Meta.isexpr(st, :loopinfo) && Symbol("julia.simdloop") in st.args || continue
        back = findnext(s -> s isa Core.GotoNode && s.label <= i, code, i)
        test = back === nothing ? nothing : findnext(s -> s isa Core.GotoIfNot, code, code[back].label)
        push!(bodies, test === nothing || test > i ? (1:length(code)) : (test+1:i))
    end
    bodies
end

function simd_message(m, advice=true)
    reason = "@simd in $(m.name) lets Julia change the order of floating-point operations and round differently"
    advice ? "$reason. Write a plain loop without @simd instead" :
        "$reason. To fix the order, use a plain loop instead of calling this method"
end
"""Why a call of `mi` that runs the statements `ran` of its lowered code `src` can give different
floating-point results in compiled Julia, or `nothing`."""
function simd_reason(mi, interp, src, ran=eachindex(src.code))
    any(body -> any(in(body), ran), simd_bodies(src.code)) || return nothing
    # Check each specialization after inlining. For example, the loop in
    # Base.mapreduce_impl calls an operator parameter, which can be integer or float addition.
    opt = Core.Compiler.typeinf_code(interp, mi, true)
    opt !== nothing && !any(i -> floating_arithmetic(opt, i), eachindex(opt.code)) && return nothing
    simd_message(mi.def)
end

"""The bits of the integer type `T` in LLVM, where a `Bool` has one."""
bitwidth(T) = T === Bool ? 1 : 8sizeof(T)

function truncation_limits(T, signed)
    width = bitwidth(T)
    high = 2.0^(signed ? width - 1 : width)
    low = signed ? -high : 0.0
    # -128.9 still truncates to -128. For Int64, low - 1 rounds back to low.
    min(low - 1, prevfloat(low)), high
end

# For one class of invalid inputs, evaluate only comparisons whose truth is
# fixed across the whole class. Each class lies on one side of zero, or is NaN.
function comparison_fact(src, st, x, bounds)
    function interval(y)
        y === x && return bounds
        if y isa Core.SSAValue
            op = src.code[y.id]
            if call_target(src, op) === Core.Intrinsics.abs_float && op.args[2] === x
                return minmax(abs(first(bounds)), abs(last(bounds)))
            end
        end
        v = known_operand(src, y)
        v isa Union{Float16, Float32, Float64} ? (v, v) : nothing
    end
    a = interval(st.args[2])
    b = interval(st.args[3])
    (a === nothing || b === nothing) && return nothing
    (isnan(a[1]) || isnan(b[1])) && return false
    f = call_target(src, st)
    if f === Core.Intrinsics.lt_float
        a[2] < b[1] && return true
        a[1] >= b[2] && return false
    elseif f === Core.Intrinsics.le_float
        a[2] <= b[1] && return true
        a[1] > b[2] && return false
    else
        a[1] == a[2] == b[1] == b[2] && return true
        (a[2] < b[1] || a[1] > b[2]) && return false
    end
    nothing
end

# A fact is a known Bool, an unknown value, or a value that may depend on
# the frozen bits. Follow both sides of unknown tests. A comparison or ifelse
# can discard a frozen value even when Julia evaluated the conversion eagerly.
function ignores_frozen(src, site, x, bounds)
    live = falses(length(src.code))
    live[1] = true
    facts = Vector{Union{Nothing, Bool, Symbol}}(nothing, length(src.code))
    fact(v) = v isa Core.SSAValue ? facts[v.id] : v isa Bool ? v : nothing
    function merge(a, b)
        a === b && return a
        a === :frozen || b === :frozen ? :frozen : nothing
    end
    for (i, st) in pairs(src.code)
        live[i] || continue
        if i == site
            facts[i] = :frozen
        elseif st isa Core.GotoIfNot
            test = fact(st.cond)
            (test === :frozen || st.dest <= i) && return false
            test === true || (live[st.dest] = true)
            test === false && continue
        elseif st isa Core.GotoNode
            st.label > i || return false
            live[st.label] = true
            continue
        elseif st isa Core.EnterNode
            return false
        elseif st isa Core.ReturnNode
            isdefined(st, :val) && fact(st.val) === :frozen && return false
            continue
        elseif st isa Core.PhiNode
            first = true
            for j in eachindex(st.edges)
                edge = st.edges[j]
                edge > 0 && edge < i && isassigned(st.values, j) || return false
                live[edge] || continue
                v = fact(st.values[j])
                facts[i] = first ? v : merge(facts[i], v)
                first = false
            end
        else
            f = call_target(src, st)
            if f === Core.ifelse
                test, a, b = fact.(st.args[2:4])
                test === :frozen && return false
                facts[i] = test === nothing ? merge(a, b) : test ? a : b
            elseif (f === Core.Intrinsics.and_int || f === Core.Intrinsics.or_int) && src.ssavaluetypes[i] === Bool
                a, b = fact(st.args[2]), fact(st.args[3])
                mask = f === Core.Intrinsics.or_int
                facts[i] = a === mask || b === mask ? mask : merge(a, b)
            elseif f === Core.Intrinsics.not_int && src.ssavaluetypes[i] === Bool
                a = fact(st.args[2])
                facts[i] = a isa Bool ? !a : a
            elseif any(r -> fact(r[]) === :frozen, Core.Compiler.userefs(st))
                f isa Core.Builtin && f in (===, Core.Intrinsics.slt_int, Core.Intrinsics.sle_int,
                    Core.Intrinsics.ult_int, Core.Intrinsics.ule_int, Core.Intrinsics.eq_int, Core.Intrinsics.ne_int) || return false
                facts[i] = :frozen
            elseif f isa Core.IntrinsicFunction && f in (Core.Intrinsics.lt_float, Core.Intrinsics.le_float, Core.Intrinsics.eq_float)
                facts[i] = comparison_fact(src, st, x, bounds)
            end
        end
        i < length(live) && (live[i+1] = true)
    end
    true
end

function guarded_conversion(src, site, f)
    st = src.code[site]
    T = known_operand(src, st.args[end-1])
    T isa DataType && isprimitivetype(T) && 0 < sizeof(T) <= 8 || return false
    signed = f === unsafe_trunc ? T <: Signed : f === Core.Intrinsics.fptosi
    low, high = truncation_limits(T, signed)
    x = st.args[end]
    # Mixed integer/float comparisons convert an integer to float and back.
    # Rounding can put it exactly at the exclusive upper bound, never beyond.
    if x isa Core.SSAValue
        cast = src.code[x.id]
        op = call_target(src, cast)
        if (op === Core.Intrinsics.sitofp || op === Core.Intrinsics.uitofp) && operand_type(src, x) in (Float32, Float64)
            S = operand_type(src, cast.args[3])
            if S isa DataType && isprimitivetype(S) && bitwidth(S) == bitwidth(T) && signed == (op === Core.Intrinsics.sitofp)
                return ignores_frozen(src, site, x, (high, high))
            end
        end
    end
    all(bounds -> ignores_frozen(src, site, x, bounds), ((NaN, NaN), (-Inf, low), (high, Inf)))
end

is_truncation(f) = f === unsafe_trunc || f === Core.Intrinsics.fptosi || f === Core.Intrinsics.fptoui

function possible_truncation(src, v)
    f = known_operand(src, v)
    f !== nothing && return is_truncation(f)
    t = operand_type(src, v)
    typeof(unsafe_trunc) <: t || Core.IntrinsicFunction <: t
end

function conversion_call(src, st)
    Meta.isexpr(st, :call) && length(st.args) >= 3 || return nothing
    f = call_target(src, st)
    if f === Core._apply_iterate || f === Core._apply || f === Core.invoke
        return possible_truncation(src, st.args[f === Core._apply_iterate ? 3 : 2]) ? :indirect : nothing
    end
    length(st.args) == 3 || return nothing
    operand_type(src, st.args[3]) <: Integer && return nothing
    is_truncation(f) && return f
    f === nothing || return nothing
    can_be(a, T) = typeintersect(operand_type(src, a), T) !== Union{}
    possible_truncation(src, st.args[1]) && can_be(st.args[2], Type) && can_be(st.args[3], AbstractFloat) ? :indirect : nothing
end

"""Why the conversions to integers among the statements `ran` of the unoptimized typed body `src` of `mi`
can give arbitrary bits, or `nothing`."""
function truncation_reason(mi, src, interp, ran=eachindex(src.code))
    # Check the primitive wrapper at its callers, where the range guard lives.
    mi.def.module === Base && Base.unwrap_unionall(mi.def.sig).parameters[1] === typeof(unsafe_trunc) && return nothing
    reason = "unsafe_trunc in $(mi.def.name) can return arbitrary bits outside the integer range. Use trunc(T, x) to check the conversion to T or guard the range first"
    dynamic = 0
    for i in ran
        statement = src.code[i]
        assigned = Meta.isexpr(statement, :(=))
        st = assigned ? statement.args[2] : statement
        # Nothing checks the argument of a conversion that another function calls.
        Meta.isexpr(st, :call) && any(a -> is_truncation(known_operand(src, a)) || operand_type(src, a) === typeof(unsafe_trunc), st.args[2:end]) &&
            return "$(mi.def.name) hands unsafe_trunc to another function, and it can return arbitrary bits outside the integer range. Use trunc(T, x) instead"
        f = conversion_call(src, st)
        f === nothing && continue
        # A standalone call whose result has no uses cannot expose the frozen bits.
        assigned || any(s -> any(r -> r[] === Core.SSAValue(i), Core.Compiler.userefs(s)), src.code) || continue
        # Optimizing this call can already have folded an out-of-range constant.
        x = known_operand(src, st.args[3])
        if is_truncation(f) && x isa Union{Float16, Float32, Float64}
            T = known_operand(src, st.args[2])
            T isa DataType && isprimitivetype(T) && 0 < sizeof(T) <= 8 || return reason
            signed = f === unsafe_trunc ? T <: Signed : f === Core.Intrinsics.fptosi
            low, high = truncation_limits(T, signed)
            low < x < high || return reason
        else
            dynamic += 1
        end
    end
    dynamic == 0 && return nothing
    opt = Core.Compiler.typeinf_code(interp, mi, true)
    opt === nothing && return reason
    for (i, st) in pairs(opt.code)
        f = Meta.isexpr(st, :invoke) ? known_operand(opt, st.args[2]) : conversion_call(opt, st)
        f === :indirect && return "$(mi.def.name) calls a function that Julia's inference does not know. It could be unsafe_trunc, which can return arbitrary bits. Give the function or the struct that holds it a concrete type"
        is_truncation(f) || continue
        guarded_conversion(opt, i, f) || return reason
        dynamic -= 1
    end
    dynamic <= 0 ? nothing : reason
end
