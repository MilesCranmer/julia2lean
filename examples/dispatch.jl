# Random signatures with type variables, unions, tuples and `Type{...}`, called on random values and types.
# Each call returns which method ran and what its type variables were.
using Random

const VALUES = Any[1, 2.0, true, Int8(3), "s", :s, nothing, (), (1,), (1, 2.0), (2.0, 2.0), (Int,), Int[1], Real[1, 2.0], Any[1],
    Float64[], DataType[Int], Type[Int], Ref(1), Ref{Any}(1), 1 => 2.0, 1 => 1, Int, Float64, Real, Any, String, Nothing, DataType,
    Type, Vector, Vector{Int}, Vector{<:Real}, Union{Int,Float64}, Tuple{Int}, Tuple{Vararg{Int}}, Union{}, sum]

const RNG = Xoshiro(41)
pick(xs) = xs[rand(RNG, eachindex(xs))]

function random_type(vars, depth)
    !isempty(vars) && rand(RNG) < 0.4 && return pick(vars)
    (depth == 0 || rand(RNG) < 0.35) &&
        return pick([:Int, :Float64, :Real, :Number, :Integer, :Any, :String, :Nothing, :DataType, :Type])
    X, Y = random_type(vars, depth - 1), random_type(vars, depth - 1)
    pick([:(Vector{$X}), :(Vector{<:$X}), :(Vector{>:$X}), :(AbstractVector{$X}), :(Tuple{$X}), :(Tuple{$X,$Y}), :(Tuple{Vararg{$X}}),
        :(Type{$X}), :(Type{<:$X}), :(Union{$X,$Y}), :(Ref{$X}), :(Pair{$X,$Y})])
end
function random_variable(name, vars)
    X, Y = random_type(vars, 1), random_type(vars, 1)
    pick([name, name, name, :($name <: $X), :($name <: $X), :($name <: $X), :($name >: $X), :($X <: $name <: $Y)])
end

function define_random_method(f, number, nargs)
    vars = pick([Symbol[], [:T], [:T], [:S, :T], [:S, :T]])
    bounds = [random_variable(v, vars[1:i-1]) for (i, v) in enumerate(vars)]
    types = Any[random_type(vars, 2) for _ in 1:nargs]
    rand(RNG) < 0.1 && (types[end] = :(Vararg{$(types[end])}))
    signature = Expr(:where, :($f($((:(::$t) for t in types)...))), bounds...)
    try
        Core.eval(Main, :($signature = ($number, $((:(@isdefined($v) ? $v : :unset) for v in vars)...))))
    catch  # Julia refuses a bound such as `T <: 1`.
    end
end

const FUNCTIONS = Function[]
for k in 1:400
    f = Core.eval(Main, :($(Symbol(:random, k))(::Any...) = 0))
    nargs = pick([1, 1, 2])
    foreach(number -> define_random_method(nameof(f), number, nargs), 1:2)
    push!(FUNCTIONS, f)
end
call1(k::Int, i::Int) = FUNCTIONS[k](VALUES[i])
call2(k::Int, i::Int, j::Int) = FUNCTIONS[k](VALUES[i], VALUES[j])

const J2L_CALLS = Tuple{String,Any,Tuple}[]
for (k, f) in enumerate(FUNCTIONS)
    nargs = maximum(m -> m.nargs - 1, filter(m -> !m.isva, methods(f)); init=1)
    inputs = nargs == 1 ? [(i,) for i in eachindex(VALUES)] : [Tuple(rand(RNG, eachindex(VALUES), 2)) for _ in 1:300]
    # Few random calls fit a random signature, so prefer those that do and those that are ambiguous.
    taken = filter(inputs) do is
        found = Base._which(Tuple{typeof(f), (Core.Typeof(VALUES[i]) for i in is)...}; raise=false)
        found === nothing || found.method.sig != Tuple{typeof(f), Vararg{Any}}
    end
    for is in unique!([first(shuffle(RNG, taken), 6); first(shuffle(RNG, inputs), 3)])
        push!(J2L_CALLS, ("$(nameof(f))($(join((repr(VALUES[i]) for i in is), ", ")))", nargs == 1 ? call1 : call2, (k, is...)))
    end
end
const J2L_ENTRIES = [Tuple{typeof(call1), Int, Int}, Tuple{typeof(call2), Int, Int, Int}]
