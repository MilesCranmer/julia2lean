# Julia does not fix the result of a floating-point `@simd` loop, of an out-of-range `unsafe_trunc` or of a
# thread count. A method that runs such code for some input is refused, and one that never does is imported.
function simd_sum(x)
    a = (x, 2x, 3x, x)
    s = zero(x)
    @simd for i in 1:4
        s += @inbounds a[i]
    end
    s
end
simd_first(x::Float64) = x < 0 ? simd_sum(x) : x
simd_second(x::Float64) = x >= 0 ? x : simd_sum(x)
simd_int(x::Int) = simd_sum(x)

# Inference cannot tell what these calls run.
hidden_simd(x::Float64) = x == 987654321.0 ? simd_sum(Base.inferencebarrier(x)) : x
convert_by_bits(x) = unsafe_trunc(Int, x)
hidden_trunc(x::Int) = x == 987654321 ? convert_by_bits(Base.inferencebarrier(1e30)) : convert_by_bits(x)

threads_first(x::Int) = x < 0 ? Threads.nthreads() : x
threads_second(x::Int) = x >= 0 ? x : Threads.nthreads()

trunc_first(x::Float64) = x < 0 ? unsafe_trunc(Int, x) : 1
trunc_second(x::Float64) = x >= 0 ? 1 : unsafe_trunc(Int, x)

# A conversion that another function calls.
hands_over(x::Int) = x == 987654321 ? Base.invokelatest(unsafe_trunc, Int, 1e30) : x
calls(f, a, b) = f(a, b)
hides(x::Int) = x == 987654321 ? calls(Base.inferencebarrier(unsafe_trunc), Base.inferencebarrier(Int), Base.inferencebarrier(1e30)) : x
# Loading the file does not call this.
struct CountsThreads end
(::CountsThreads)() = Threads.nthreads()

only_message(x::Int) = x < 0 ? throw(ArgumentError("negative")) : x
function never_message(x::Int)
    x > 100 && x < 50 && error("impossible $(1.5x) on $(Threads.nthreads()) threads")
    x + 1
end
@noinline function old(x)
    x > 100 && x < 50 && Base.depwarn("old is deprecated", :old)
    x + 1
end
uses_old(x::Int) = old(x)
prints_number(x::Int) = x < 0 ? error("negative: $x") : x
prints_pair(x::Int) = x < 0 ? error("negative: $(x => x)") : x
