# `WEIGHTS` is too large to write down in Lean. Each part of `POWERS` can be written down, but to prove what all of them hold
# takes longer than the limit in Tables.lean.
const WEIGHTS = collect(1.0:100_000.0)
const POWERS = [Dict(i => i^k for i in 1:150) for k in 1:10]
weight(i::Int) = WEIGHTS[i]
power(i::Int, k::Int) = POWERS[k][i]
beside_tables(x::Int) = x + 1
