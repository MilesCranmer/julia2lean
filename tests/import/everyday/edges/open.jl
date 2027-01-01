# What Julia leaves open: the contents of memory that nothing has written, an index out of range inside
# `@inbounds`, and global variables that other code can set.
mutable struct Partial
    a::Int
    b::Int
    Partial(a) = new(a)
end
struct Half
    a::Int
    b::Int
    Half(a) = new(a)
end
global LATER
const NOW = 1

never_written(x::Int) = Memory{Int}(undef, 3)[1] + x
rarely_written(x::Int) = x == 987654321 ? Memory{Bool}(undef, 3)[1] : x == 0
unset_field(x::Int) = Partial(x).b
unset_part(x::Int) = Half(x).b + x
undef_string(x::Int) = String(Vector{UInt8}(undef, 3)) == "abc" ? x : 0
set_field(x::Int) = Partial(x).a
function filled(x::Int)
    m = Memory{Int}(undef, 2)
    m[1] = x
    m[2] = 1
    m[1] + m[2]
end
function copied(x::Int)
    m = Memory{Int}(undef, 3)
    m[1] = x
    copyto!(Memory{Int}(undef, 3), m)[1]
end

skipped_array(i::Int) = i == 987654321 ? (@inbounds [10, 20, 30][i]) : i
skipped_tuple(i::Int) = @inbounds (10, 20, 30)[i]
checked_index(i::Int) = 1 <= i <= 3 ? (@inbounds [10, 20, 30][i]) : 0

# Julia can skip a `@boundscheck` block in a call inside `@inbounds`.
Base.@propagate_inbounds catches(a, i) = try a[i] catch; -1 end
caught_index(i::Int) = i == 987654321 ? (@inbounds catches([10, 20, 30], i)) : i
@inline checks_argument(i::Int) = (@boundscheck (1 <= i <= 3 || throw(ArgumentError("not 1 to 3"))); i)
skipped_argument(i::Int) = i == 987654321 ? (@inbounds checks_argument(i)) : i
@inline two_answers(x::Int) = (@boundscheck return x + 1; x + 2)
either_answer(x::Int) = x == 987654321 ? (@inbounds two_answers(x)) : x
@inline counts_checks(r, i::Int) = (@boundscheck r[] += 1; i)
counted_checks(i::Int) = (r = Ref(0); @inbounds counts_checks(r, i); r[])

later_defined(x::Int) = isdefined(@__MODULE__, :LATER) ? 1 : x
tests_later(x::Int) = x == 987654321 && !isdefinedglobal(@__MODULE__, :LATER) ? 0 : x
always_defined(x::Int) = isdefined(@__MODULE__, :NOW) ? x : 0
sets_global(x::Int) = (setglobal!(@__MODULE__, :LATER, x); x)

one_byte(x::Int8) = Core.Intrinsics.bswap_int(x)
nested_nan(x::Float64) = ((x + 1, 1), 2.0)

# Code inside `@boundscheck` that may not end, the answer of the check stored as a value, a field without a check,
# and a conversion behind a function that inference does not know.
@inline checks_forever(x::Int) = (@boundscheck while x == 987654321 end; x)
loops_in_check(x::Int) = @inbounds checks_forever(x)
macro checks_bounds() Expr(:boundscheck) end
@inline stores_answer!(m) = Core.memoryrefset!(Core.memoryref(m), @checks_bounds(), :not_atomic, true)
stores_answer(x::Int) = x == 987654321 && (m = Memory{Bool}(undef, 1); @inbounds stores_answer!(m); m[1])
unchecked_field(x::Int) = x == 987654321 ? getfield((10, 20), 5, false) : x
asks_for(n::Int) = length(Vector{Int}(undef, n))
struct Held
    f::Any
    type::Any
    x::Any
end
const HELD = Held(unsafe_trunc, Int, 1e30)
calls_held(h::Held) = h.f(h.type, h.x)
holds_trunc(x::Int) = x == 987654321 ? calls_held(HELD) : x
