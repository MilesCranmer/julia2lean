# Stating and proving laws

`import_julia "mycode.jl"` gives each Julia method a Lean function with the same name. If a function has several methods, their names end in the argument types: `double.Int8`, `double.Int64`, `f.Int8_Int64`. People review the statements of laws. Lean checks the proofs.

Import the file itself, not a symbolic link. Lake must track that path through the library's `needs` (see [project setup](../README.md#setting-up-a-project)). If Lean or a previous import already uses the name, rename the Julia function and its calls. The command stops before adding any methods from the conflicting file.

Julia loads a snapshot under the original absolute filename, so `@__DIR__`, `@__FILE__` and `Base.source_path()` keep their usual values. Lake cannot track other inputs read at load time. The command checks top-level expressions and follows references to helpers in the file by name. It rejects `include`, `include_string`, `evalfile`, file and directory access, `ENV`, external commands, clocks, random numbers, and host or user information. An unused `save(path)` does not prevent importing numeric methods. The check can flag an untaken branch and miss dynamically generated code. Keep all load-time inputs in the file.

## Result types

| Lean type | The Julia method |
|---|---|
| `Int64` | always returns |
| `Except JuliaError Int64` | returns `.ok x`, or throws, for example `.error .DivideError` |
| `Option Int64` | returns `some x`, or never ends: `none` |
| `Option (Except JuliaError Int64)` | any of these |

When `f` throws, `f.agrees` guarantees the Julia exception type. The message and fields can differ.

## Stating a law

Machine integers wrap in Lean as in Julia, so `(100 : Int8) + 100 = -56`. To speak about exact numbers, convert first: `(avg a b).toInt = (a.toInt + b.toInt) / 2` is a statement about unbounded integers. These differences make a law say something you did not mean:

- On `Int`, `/` rounds down for a positive divisor: `(-7 : Int) / 2 = -4`. On `Int64`, `/` is Julia's `÷`: `(-7 : Int64) / 2 = -3`. Likewise `%` is Julia's `rem` on `Int64` and never negative on `Int`.
- `x / 0 = 0` in Lean. Julia throws, and the imported function says so.
- On `Nat`, `3 - 5 = 0`. Use `toInt` when a difference can be negative.
- `>>>` on `Int64` is Julia's `>>`; Julia's `>>>` prints as `(x.toUInt64 >>> k).toInt64`. Lean takes shift amounts modulo the width, so `(1 : Int64) >>> 64 = 1`.

Before proving a law, try `by refute`. It looks for an input that breaks the law and shows what real Julia returns there. If it finds none, that proves nothing.

## Proving

Start with `#print f`. Without loops, `unfold f` and then `grind`, `omega` or `bv_decide` (with `import Std.Tactic.BVDecide`) is often enough; `rfl` or `decide` settles concrete calls.

A loop prints as `whileLoop step start`, where `step` returns `.inl` with the next values of the variables or `.inr` with the result (`whileLoop?` if the loop contains another).

- `whileLoop_eq n rfl` computes a concrete call that ends within `n` passes.
- `whileLoop_total` proves that a loop ends with a result satisfying a property. Give it an invariant that each pass keeps, and a natural number that each pass makes smaller.
- `whileLoop_forever` proves that a loop never ends, from an invariant under which no pass ends it.

`sumrange_sum` and `sumto_forever` in [tests/import/Laws.lean](../tests/import/Laws.lean) show both.

## Axioms

`#print axioms my_law` lists what a proof trusts. `propext`, `Classical.choice` and `Quot.sound` are Lean's own, and every `f.agrees` uses only these. `bv_decide` adds one with `bv_decide` in its name: it trusts Lean's compiler to run a certificate checker. That is fine for most purposes; say so when you report the law. `sorryAx` means that a proof is missing.
