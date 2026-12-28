using Random

# Calls that build, copy and compare `Expr` trees (quoted code, interpolation,
# `Expr(...)`, a Base macro body) from scalar arguments, returning scalars or tuples
# of them, so real Julia's result can be recorded and compared.
q() = :(f(1, 2))
quotesame(x::Int) = (a = q(); b = q(); (a === b, a == b, a.args === b.args, a.args[2] + x))
quotemutate(x::Int) = (e = q(); e.args[2] = x; e2 = q(); (e.args[2], e2.args[2], length(e2.args)))
interp(x::Int, y::Int8) = (e = :($x + $y * z); (e.head, length(e.args), e.args[2] === x, e.args[3].args[2] === y))
splatexpr(n::Int8) = (e = Expr(:tuple, 1:n...); (length(e.args), isempty(e.args) ? 0 : e.args[end]))
nestdepth(n::Int8) = (e = :x; for i in 1:n; e = :($e + 1); end; d = 0; while e isa Expr; e = e.args[2]; d += 1; end; d)
exprequal(a::Int, b::Int) = (Expr(:call, :+, a, 1) == Expr(:call, :+, b, 1), isequal(:(f($a)), :(f($b))))
headcmp(x::Int8) = (Meta.isexpr(Expr(:call, :f, x), :call, 2), Meta.isexpr(:(a.b), :., 2), Meta.isexpr(x, :call))
hornerlen(n::Int8) = (e = Base.Math.var"@horner"(LineNumberNode(0, :none), Main, :x, (1:n)...); (e.head, length(e.args)))
exprbad(x::Int) = Expr(x)

const J2L_ENTRIES = [
    Tuple{typeof(quotesame), Int}, Tuple{typeof(quotemutate), Int},
    Tuple{typeof(interp), Int, Int8}, Tuple{typeof(splatexpr), Int8},
    Tuple{typeof(nestdepth), Int8}, Tuple{typeof(exprequal), Int, Int},
    Tuple{typeof(headcmp), Int8}, Tuple{typeof(hornerlen), Int8}, Tuple{typeof(exprbad), Int},
]

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261105)
    for i in 1:50
        push!(J2L_CALLS, ("quotesame $i", quotesame, (rand(rng, Int),)))
        push!(J2L_CALLS, ("quotemutate $i", quotemutate, (rand(rng, (rand(rng, Int), 1, 2)),)))
        push!(J2L_CALLS, ("interp $i", interp, (rand(rng, -9:9), rand(rng, Int8))))
        push!(J2L_CALLS, ("splatexpr $i", splatexpr, (rand(rng, Int8(-2):Int8(20)),)))
        push!(J2L_CALLS, ("nestdepth $i", nestdepth, (rand(rng, Int8(-2):Int8(12)),)))
        push!(J2L_CALLS, ("exprequal $i", exprequal, (rand(rng, -3:3), rand(rng, -3:3))))
        push!(J2L_CALLS, ("headcmp $i", headcmp, (rand(rng, Int8),)))
        push!(J2L_CALLS, ("hornerlen $i", hornerlen, (rand(rng, Int8(0):Int8(6)),)))
        push!(J2L_CALLS, ("exprbad $i", exprbad, (rand(rng, Int),)))
    end
end
