# Stating and proving laws

`import_julia "mycode.jl"` gives each Julia method a Lean function with the same name. If a function has several methods, their names end in the argument types: `double.Int8`, `double.Int64`, `f.Int8_Int64`, ``width.«Box{Int64}»``. An untyped or generic method such as `twice(x) = x + x` becomes `twice.Int64` and `twice.Float64`. For `clampto(x::Int; lo::Int=0, hi=10)`, `clampto x` uses the default values, and `clampto_with x lo hi` takes the keywords after the other arguments. A method `(l::Line)(x::Int)` of a callable struct becomes `Line_call l x`. People review the statements of laws. Lean checks the proofs.

Put `import_julia` in `Functions.lean` and write your proofs in `Laws.lean` after `import Functions`. This keeps Lean from reloading the generated code when you edit a proof. In `lakefile.toml`, list the Julia file in the `needs` of `Functions`. For example, `import_julia "src/functions.jl"` can use this input with `"wrapper"` in `needs`:

```toml
[[input_file]]
name = "wrapper"
path = "src/functions.jl"
```

See [project setup](../README.md#setting-up-a-project) for the complete Lake file. Import the file itself, not a symbolic link. If Lean or a previous import already uses the name, rename the Julia function and its calls. The command stops before adding any methods from the conflicting file.

Julia loads a snapshot under the original absolute filename, so `@__DIR__`, `@__FILE__` and `Base.source_path()` keep their usual values. Lake cannot track other inputs read at load time. The command checks top-level expressions and the generators of `@generated` functions, and follows references to helpers in the file by name. It rejects `include`, `include_string`, `evalfile`, file and directory access, `ENV`, external commands, clocks, random numbers, and host or user information. An unused `save(path)` does not prevent importing numeric methods. The check can flag an untaken branch and miss dynamically generated code. As a second check, two Julia processes with different numbers of threads and cores and another `USER` load the file and compare the constants and the code of its own modules that the import uses. If one of them differs, such as a constant made from an address or a clock, the command rejects the file and names it. Keep all load-time inputs in the file.

## What a theorem assumes

An agreement theorem describes the interpreter running the code that Julia supplied at import time. To apply it to your Julia program, check these assumptions:

- It is Julia 1.13.3 on the kind of machine where the import ran, with the same operating system and processor family. Julia compiles facts such as `Sys.islinux()`, `Sys.MACHINE` and `Sys.WORD_SIZE` into the code, so they are fixed values in Lean. If the file computes a constant from the processor's name, the amount of memory or the name of the machine or user in a way that the import does not recognize, the theorem is about that machine.
- Julia has enough stack space and memory. For example, `count_nodes` can throw `StackOverflowError` on a chain of 200,000 nodes even when Lean proves its count. If the interpreter asks for more than 2 TiB in a single allocation, the agreement theorem makes no claim about the call. Julia's own limit depends on the machine, and compiled code can leave out memory that nothing uses, as in `length(Vector{Int}(undef, n))`.
- No other package adds or overwrites methods after the import. Loading a package can activate an extension that changes which method Julia calls.
- If the code uses `@__DIR__`, the project stays where you built it. After moving it, rebuild from a clean copy.
- No code changes the numeric tables that Base and the standard libraries keep as constants, such as the powers of ten that `ndigits` reads. `import_julia` refuses a method that changes one itself.
- Julia checks bounds as usual. A function that catches a `BoundsError` can behave differently with `--check-bounds=no`.
- The memory of a vector argument has at most `2 ^ 41` bytes, which is 2 TiB. The elements can start anywhere in it, and there can be unused memory on both sides. For elements with strings or symbols, the unused memory can hold other strings and symbols, such as elements that were removed, but no reference to another kind of object. Only a memory wrapped by hand can differ.
- A `String` argument has fewer than `2 ^ 41` bytes, as Julia stores one more byte behind them.
- The two branches of an `if @generated` give the same result, as Julia requires. The theorem follows the generated one.
- A `String` or `Symbol` argument is valid UTF-8, as every Lean `String` is. Julia can also make strings of other bytes, such as `String(UInt8[0xff])`. A theorem says nothing about those.
- An error message can include numbers, `Bool`s, `Char`s, `String`s, `Symbol`s, or `nothing`. When `f.agrees` quantifies over `text`, it holds for any bytes that Base's printing returns. It assumes that printing these values finishes and has no side effects.
- Unsafe code keeps its objects alive, as Julia requires. A method that reads through a pointer after its object may have been freed can import, although Julia does not fix the result. Use `GC.@preserve`.
- Different arguments are different objects and share no part. `transfer!(a, a, 5)` is not the call that `transfer! a a 5` describes, and the same holds for a method that gets one vector twice. Nor does one argument hold a vector or a mutable struct in two places: a theorem says nothing about `PairVec(v, v)`, for `struct PairVec; a::Vector{Int}; b::Vector{Int}; end`, where a change of `p.a` changes `p.b` too. An argument is not an object that a global variable refers to either, and all its fields are set. Lists and trees that a method only reads can share parts. If a method changes one, the theorem speaks only of a tree whose nodes are all different objects: where two places hold the same node, `t.key += 1` in both changes it twice.
- Your lists and trees are values of the [Lean type](#trees-and-other-linked-objects). For a mutable or self-containing struct whose fields can be unset or unused, that type describes objects of the forms that its constructors made when the import tried them on small values. An object of another form, or one that refers back to itself, is not covered.
- Your [`julia_view`](#choosing-the-constructors-julia_view), if you write one, describes the objects your program constructs. `import_julia` builds its samples from the view itself. Wrong flags or a missing case of your own type can go unnoticed.

To check an object of your program, add a function without arguments to the Julia file. For the [list](#a-linked-list) below:

```julia
built_list() = len(ListNode(3, ListNode(4, nothing)))
```

Check in `Laws.lean` that the answer is the one for the Lean value that you mean:

```lean
example : built_list = len (.ListNode 3 (.ListNode 4 .nothing)) ∧ built_list = 2 := by decide
```

Repeat the check for each constructor. Each example tests one call. It does not prove that the Lean type describes every object.

## Result types

| Lean type | The Julia method |
|---|---|
| `Int64` | always returns |
| `Except JuliaError Int64` | returns `.ok x`, throws an exception such as `.error .DivideError`, or gives `.error .undefined` |
| `Option Int64` | returns `some x`, or never ends: `none` |
| `Option (Except JuliaError Int64)` | any of these |

The value itself can be:

| Julia | Lean |
|---|---|
| an integer of up to 64 bits, `Bool`, `Float64`, `Float32` | `Int64`, `Bool`, `Float`, `Float32`, and so on |
| `nothing` | `()` of type `Unit` |
| a string that is fixed on each path, as in `isodd(x) ? "odd" : "even"` | `String` |
| a symbol such as `:up` | `⟨"up"⟩` of type `JuliaSymbol` |
| a tuple of these, such as `(a, b, true)` | `(a, b, true)` of type `Int64 × Int64 × Bool` |
| a struct, a named tuple, a `Char`, a value of an `@enum` type | a value of the [Lean type](#structs-and-other-types) with that name |
| `nothing` on some paths and an `Int64` on others | `.nothing` or `.some x` of type `Maybe Int64` |
| an `Int64` on some paths and a `Bool` on others | `.inl x` or `.inr b` of type `Int64 ⊕ Bool` or `Bool ⊕ Int64` |

`f.agrees` states what the Julia value is, down to the bytes of a string and the type of a tuple (`JuliaReturn` in [Result.lean](../Julia2Lean/Import/Result.lean)). A tuple whose last element is a tuple is not supported.

When `f` throws, `f.agrees` guarantees the Julia exception type. The message and fields can differ.

### Undefined results

Julia can skip a bounds check inside `@inbounds`. If the index is out of range, Julia promises no particular result. The function in Lean marks that input with `.error .undefined`:

```julia
peek(v::Vector{Int}, i::Int) = @inbounds v[i]
```

```lean
example : peek #[13] 1 = .ok 13 := by decide
example : peek #[13] 2 = .error .undefined := by decide
```

`peek.agrees` requires `peek v i ≠ .error .undefined`. On the second input you cannot use the theorem to say that Julia returns a value, throws an exception or even finishes. A Julia `catch` cannot turn an unchecked read into a safe one. With ordinary indexing, the same access raises `BoundsError`.

To prove that an access is safe, state the bounds you know:

```lean
example (v : Array Int64) (i : Int64) (h : 1 ≤ i ∧ i ≤ v.size.toInt64) :
    peek v i = .ok (v.getAt i) := by simp [peek, h]
```

The import names the method and explains where a result might be undefined. The interpreter can also leave an input undefined when it cannot model the code on that path. A warning alone does not prove that the path is reachable. `refute` reports an undefined counterexample without running that call in Julia. The import skips comparisons on undefined inputs and refuses the method if every sample is undefined.

The importer explores up to 10,000 new interpreter steps per method. It reuses steps it has already proved, including after a restart. When the budget runs out, unfinished paths return `.error .undefined`. To raise the budget, put `set_option julia.stepLimit 20000` before `import_julia`. Methods on lists and trees have their own step limit. The time limit (`set_option julia.timeLimit 1200` for 1,200 seconds of work, counted in heartbeats) still applies to the whole method.

Broadcasting, as in `a .* 2`, asks whether two arrays share memory. If the result is the same either way, `f.agrees` covers both answers, as its argument `same`. If not, the import is refused.

### Arguments that a method changes

A mutable struct or a `Ref` as an argument is a Lean structure with its contents before the call. The function returns what Julia returns, and then the new contents of each argument that the method changes on some path:

```julia
mutable struct Counter; n::Int; end
value(c::Counter) = c.n                          # Counter → Int64
take!(c::Counter) = (old = c.n; c.n = 0; old)    # Counter → Int64 × Counter
bump!(c::Counter) = (c.n += 1; c)                # Counter → Counter
reset!(c::Counter) = (c.n = 0; nothing)          # Counter → Counter
```

An argument that the method itself returns, as in `bump!`, appears once. A `nothing` is left out if there are new contents, as in `reset!`. After an exception the theorem does not say what the arguments hold.

`f.agrees` starts with the arguments in memory right behind the objects of the session, one after the other (`JuliaType.placed` in [Data.lean](../Julia2Lean/Import/Data.lean)). It says what the memory holds after the call for every such argument, changed or not (`AgreesIn` in [Result.lean](../Julia2Lean/Import/Result.lean)). It does not say whether two of them share an object then: after `b.owner = a`, a change of `a` is one of `b` too.

### Code whose result Julia does not fix

Compiled Julia may add the terms of a floating-point `@simd` loop in any order. An `unsafe_trunc` outside the range of the integer type gives arbitrary bits, and `Threads.nthreads()` depends on the session. An input that reaches such code gives an [undefined result](#undefined-results), or `import_julia` refuses the method. Either way it names the code. Code that no input reaches does not count.

## Structs and other types

`import_julia` defines a Lean type for each Julia type that a method takes or returns, with the names that Julia uses:

```julia
struct Point{A,B}
    t::Val{A}
    x::B
end
shift(p::Point{2,Float64}, d::Float64) = Point(p.t, p.x + d)
```

```lean
#print shift  -- fun p d => { t := p.t, x := p.x + d }

example (p : «Point{2, Float64}») (d : Float) : (shift p d).x = p.x + d := rfl
example : shift { t := {}, x := 1.0 } 0.5 = { t := {}, x := 1.5 } := by decide +kernel
```

A name with braces, commas or spaces stands between `«` and `»` (type `\f<<` and `\f>>`), spelled as Julia prints the type: `«Point{2, Float64}»`, with a space after the comma and `Int64` for `Int`. `#check @shift` shows it. If the Lean file already uses the name for something else, the type is in the namespace `Julia`, as `Julia.Char`, or in `Julia2`, `Julia3` and so on. The import says so.

| Julia | Lean type | A value |
|---|---|---|
| `struct Rect; w::Int; h::Int; end` | `Rect` | `⟨3, 4⟩` or `{ w := 3, h := 4 }`, with the fields `r.w` and `r.h` |
| `Rational{Int}` | `«Rational{Int64}»` | `{ num := 1, den := 2 }` |
| `(x = 3, y = true)` | `«@NamedTuple{x::Int64, y::Bool}»` | `{ x := 3, y := true }` |
| `Char` | `Julia.Char` | `⟨0x61000000⟩` is `'a'`: the bits that Julia stores, `reinterpret(UInt32, 'a')` |
| `@enum Color red green` | `Color` | `.red` |
| `Union{Nothing,Int}` | `Maybe Int64` | `.nothing` or `.some 3` |
| `Union{Int,Bool}` | `Int64 ⊕ Bool` or `Bool ⊕ Int64`, in the order that Julia prints | `.inl 3`, `.inr true` |
| `abstract type Shape end` with the subtypes `Circle` and `Square` | `Shape` | `.Circle ⟨2⟩` or `.Square ⟨3⟩` |

`Maybe` is not Lean's `Option`: an `Option` result says whether the call ends.

To prove a law about an enum, an abstract type or a `Maybe`, take the cases first, as in `cases c <;> rfl`. The Lean type of an abstract type has the subtypes that are loaded at the import. A package can add another one later, and the theorem says nothing about it.

**A theorem covers every value of a struct**, including those that its constructors refuse. (An `@enum` has only the values that it lists. `reinterpret` can make others, which no law covers.) `Rational` throws for `0//0` and reduces `2//4`, but both are values of `«Rational{Int64}»`. State what the constructor guarantees as a hypothesis, such as `q.den ≠ 0`. `refute` adds a line if its counterexample is such a value:

```text
Rational{Int64}(0, 0) throws Core.ArgumentError, so Julia code may never have this value. To leave it out, add a condition to the law
```

The [worked laws](../tests/import/types/KindLaws.lean) have one law and one false law for each kind of type. A type that contains itself, such as a tree, gets a [recursive Lean type](#trees-and-other-linked-objects).

## Vectors

A `Vector{T}` of any length is a Lean `Array`, for `T` one of `Int8` to `Int64`, `UInt8` to `UInt64`, `Bool`, `Float32`, `Float64`, `String`, `Symbol` and the immutable structs of these:

```julia
# vectors.jl
put!(v::Vector{Int}, i::Int, x::Int) = (v[i] = x; nothing)

function position(v::Vector{Int}, x::Int)
    for i in eachindex(v)
        v[i] == x && return i
    end
    0
end
```

```lean
#print put!
-- fun v i x => if 1 ≤ i ∧ i ≤ v.size.toInt64 then Except.ok (v.setAt i x) else throw JuliaError.BoundsError

example : put! #[5, 6] 2 9 = .ok #[5, 9] := by decide
```

| Julia | Lean |
|---|---|
| `length(v)` | `v.size.toInt64`, where `v.size` is a natural number |
| `v[i]` | `v.getAt i`, which counts from 1. Lean's own `v[k]` counts from 0 |
| `v` after `v[i] = x` | `v.setAt i x` |
| `v` after `push!(v, x)` | `v.push x` |
| `v` after `pop!(v)` | `v.pop` |
| `Int[]`, `[1, 2]` | `#[]`, `#[1, 2]` |

With bounds checks, an index out of range gives `.error .BoundsError`. Inside `@inbounds` it can give [`.error .undefined`](#undefined-results). A method that changes a vector [returns its new contents](#arguments-that-a-method-changes), as `put!` does here. `refute` tries short vectors and prints them as Julia does, for example `v = [1, 0]` or `v = Int64[]`.

### A law about a loop over a vector

`position` prints with a loop. Its first argument is the vector, and `position.step` is one pass:

```lean
#print position
-- fun v x => if v.size.toInt64 < 1 then some 0 else whileLoop (fun x_1 => position.step v x x_1) 1

#print position.step
-- fun v x x3 => if v.getAt x3 = x then Sum.inr x3 else if x3 = v.size.toInt64 then Sum.inr 0 else Sum.inl (x3 + 1)
```

`whileLoop_passes inv post n` proves that such a loop ends with a result that satisfies `post`. You say what holds for the loop's variables after `k` passes, and that there are at most `n` passes. The law here says that `position` gives 0 or a place where `x` is:

```lean
theorem position_correct (v : Array Int64) (x : Int64) (small : v.size < 2 ^ 62) :
    ∃ i, position v x = some i ∧ (i = 0 ∨ v.getAt i = x) := by
  have size := v.size_conditions (by omega)
  simp only [position, size]
  split
  · exact ⟨0, rfl, .inl rfl⟩
  -- After `k` passes, the loop looks at the position `k + 1`, and there is such a position.
  refine whileLoop_passes (fun k i => i = (k + 1).toInt64 ∧ k < v.size) _ v.size ?_ ?_ 0 ⟨rfl, by omega⟩
  · -- a pass that goes on
    rintro k _ i ⟨rfl, hk⟩ next
    have last : (k + 1).toInt64 = v.size.toInt64 ↔ k + 1 = v.size := Nat.toInt64_inj (by omega) (by omega)
    grind [position.step, Nat.toInt64_add_one]
  · -- the last pass
    rintro k _ i ⟨rfl, hk⟩ done
    grind [position.step]
```

The law asks for `v.size < 2 ^ 62`, because an `Int64` cannot count further than `2 ^ 63 - 1`. The [worked laws](../tests/import/vectors/VectorLaws.lean) also prove that 0 means that `x` is not in `v`. They have a sum, a maximum, a reversal in place and vectors of `Bool` too.

These lemmas ([VectorLaws.lean](../Julia2Lean/Import/VectorLaws.lean), [WhileLoop.lean](../Julia2Lean/Import/WhileLoop.lean)) help with the positions and with the loop:

- `v.size_conditions` turns the conditions on `length(v)` at the start of a loop into conditions on `v.size`.
- `v.getAt_toInt64` says that `v.getAt (k + 1).toInt64` is `v[k]`. `Nat.toInt64_le`, `Nat.toInt64_lt` and `Nat.toInt64_inj` compare positions as natural numbers.
- `whileLoop_through` is for a loop whose variables you can write down after every pass, such as a sum. It gives the exact result.
- `comprehension_eq` is for `[f(x) for x in v]`. For `doubled(v::Vector{Int}) = [2x for x in v]`, `comprehension_eq (2 * ·) h fun _ _ => rfl` proves `doubled v = some (v.map (2 * ·))`, where `h : v.size < 2 ^ 63 - 1`.

### What methods on vectors can do

They can read and set elements in loops, use `length`, `isempty`, `map`, comprehensions and broadcasting such as `v .* 2`, and return a vector. `push!` also works in a loop, on vectors of numbers, `String`s, `Symbol`s, tuples and structs. A struct can have a vector as a field.

On vectors of `Int`, these functions of Base have [tests](../tests/import/modular/everyday.jl):

- `sum`, `prod`, `minimum`, `maximum`, `extrema`, `count`, `any`, `all`, `in`, `findfirst`, `argmax`, `issorted`
- `filter`, `map`, `reverse`, `copy`, `vcat`, `enumerate`, `zip`, `zeros`
- `push!`, `pop!`, `append!`, `deleteat!`, `reverse!`
- `cumsum`, `accumulate`, `sort` and `sort!`, with an [undefined result](#undefined-results) for some vectors: `sort` is defined up to 40 elements

Methods can read a matrix with `m[i, j]`, `m[k]`, `size` and loops. They can read a `Dict` or a `Set` with `Int` or `String` keys with `haskey`, `get`, `d[k]`, `length` and `in`. In Lean, a `Dict` has the fields of Julia's own hash table, such as `d.count`, and a table that Julia could not have built can give an undefined result.

Not supported:

- Parts with fixed ends such as `v[2:3]`. `v[a:b]` with arguments `a` and `b` is imported.
- `insert!`, `unique`, and setting or adding a key of a `Dict`.
- `@simd` reductions on floats, where Julia can change the order of the operations. `sum(v)` on a `Vector{Float64}` uses one from 16 elements on, and is undefined there.
- Changing a vector of vectors, of mutable structs, or of structs that have such a part, or anything in it. Methods can read one, in loops too, and return numbers or texts from it. Two elements can be the same object, so a method that compares them with `===` is not imported.
- Returning a new matrix, and arrays with more than two dimensions.

## Stating a law

Machine integers wrap in Lean as in Julia, so `(100 : Int8) + 100 = -56`. To speak about exact numbers, convert first: `(avg a b).toInt = (a.toInt + b.toInt) / 2` is a statement about unbounded integers. These differences make a law say something you did not mean:

- On `Int`, `/` rounds down for a positive divisor: `(-7 : Int) / 2 = -4`. On `Int64`, `/` is Julia's `÷`: `(-7 : Int64) / 2 = -3`. Likewise `%` is Julia's `rem` on `Int64` and never negative on `Int`.
- `x / 0 = 0` in Lean. Julia throws, and the imported function says so.
- On `Nat`, `3 - 5 = 0`. Use `toInt` when a difference can be negative.
- `>>>` on `Int64` is Julia's `>>`; Julia's `>>>` prints as `(x.toUInt64 >>> k).toInt64`. Lean takes shift amounts modulo the width, so `(1 : Int64) >>> 64 = 1`.

Bit counting has the functions `x.countOnes`, `x.leadingZeros`, `x.trailingZeros` and `x.byteSwap`, for Julia's `count_ones`, `leading_zeros`, `trailing_zeros` and `bswap`. `bv_decide` can prove laws about them.

Before proving a law, try `by refute`. It looks for an input that breaks the law and shows what real Julia returns there. The variables of the law can have any type that a method takes, except vectors of `String`s or `Symbol`s. If it finds none, that proves nothing.

## Floating-point laws

Julia's `Float64` becomes Lean's `Float`, and `Float32` keeps its name. Choose the equality that expresses your law:

| Lean expression | At NaN | At `0.0` and `-0.0` |
|---|---|---|
| `x = y` (equality in a proof) | All NaNs are the same value | Different |
| `x == y` (IEEE comparison, a `Bool`) | Always `false` | Equal |

For every `x : Float`, `x = x` follows by `rfl`. But `x == x` fails at `Float.nan`, just as in Julia. Comparisons such as `x < 0.0` and `0.0 ≤ x` both fail at NaN. So `¬ relu x < 0.0` allows a NaN result, while `0.0 ≤ relu x` rules it out. The [worked examples](../tests/import/floats/FloatLaws.lean) prove that `relu` preserves NaN and that addition commutes up to the choice of NaN bits.

Rounding can break associativity, even for finite inputs. `x - x == 0.0` fails at infinity as well as NaN. Division by a floating-point zero can return infinity or NaN. Julia's `sqrt` throws on negative inputs. For a checked conversion to an integer, account for `InexactError`. Lean's `Float.floor` is opaque to the kernel, so `floor(x)` prints as `J2L.round64 J2L.Rounding.floor x`. Julia's `min` and `max` have their own functions because they propagate NaNs and distinguish the signs of zero.

### What the agreement theorem covers

`f.agrees` covers every Julia encoding of a float argument. For each Lean `x : Float`, it quantifies over every Julia value `v` satisfying `JuliaPrim.represents w x v`. The type and width must match, and decoding the bits of `v` must give `x`. The same rule applies to results. Every non-NaN bit pattern survives decoding, including the sign of zero.

Checking only Lean's canonical NaN as an input would miss bugs. For example, Julia's `signbit` distinguishes a positive NaN from a negative one. No function of a Lean `Float` alone can do that. `import_julia` refuses such a method. Give all NaNs the same answer first, as in `isnan(x) ? false : signbit(x)`. For laws about the payload itself, use raw bits and the interpreter.

Julia also lets arithmetic choose the sign and payload of a computed NaN, each time an operation runs: `x + y === x + y` can be `false` if the sum is a NaN. `f.agreesWithNaNs` proves agreement for every `Config.nanChoice`, which gives each operation of a run its own NaN, either default sign and, for methods on numbers, every rounding of `muladd`, with the other settings from `Config.forWorld`. `f.agrees` specializes that theorem to `callIn` on the exported target. The sample check compares bits with real Julia. It allows a different NaN from arithmetic, while exact operations such as `abs` still have to give the specified sign.

`muladd(x, y, z)` rounds once, like `fma`, or twice, like `x * y + z`. Julia leaves that to the compiler, and it can change a finite answer. A method that calls `muladd` therefore takes the choice as its first argument, `fused`:

```lean
#print once  -- fun fused x y z => J2L.muladd (fused 0) x y z
```

`J2L.muladd fused x y z` is `if fused then J2L.fma x y z else x * y + z`. `fused k` is the choice for call number `k` of a run, counting both `muladd` and C's `memcmp` from 0. A law for all `fused` holds however Julia rounds. To prove it, split on the choices, as in `unfold once J2L.muladd; cases fused 0`. `refute` tries them too, and says so if Julia rounded in another way than its counterexample. See [tests/import/muladd](../tests/import/muladd/Laws.lean).

C fixes only the sign of `memcmp`, even for the same bytes twice. Compare its result with 0. `f.agrees` covers every magnitude on each call, so a method that returns the number itself is refused.

Julia's `fma` always rounds once and imports as `J2L.fma x y z`. `have_fma(T)` reflects the exporting machine's CPU features (recorded in `World.haveFma` alongside `World.arch`), so a theorem about code that calls `have_fma` holds on machines that agree on `have_fma(Float32)` and `have_fma(Float64)`.

## Trees and other linked objects

A struct, a union or an abstract type that contains itself becomes a recursive Lean type. You write nothing for it.

### A linked list

```julia
# structures.jl
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const LinkedList = Union{Nothing,ListNode}

len(l::LinkedList) = l === nothing ? 0 : 1 + len(l.next)
prepend(l::LinkedList, x::Int) = ListNode(x, l)
```

`import_julia "structures.jl"` defines two Lean types:

```lean
#print LinkedList  -- the constructors `nothing` and `ListNode value next`
#print ListNode    -- a structure with the fields `value` and `next`
```

The union has a constructor for each struct in it, with the name of the struct, and its arguments are the fields in their order. `LinkedList` is the name of the `const`. Without that line, the type is `«Union{Nothing, ListNode}»`. A `ListNode` can stand where a `LinkedList` is expected.

`#print` does not show a recursive function in a readable form. Use `#check @f.eq`, which shows all cases and the recursive calls:

```lean
#check @len.eq
-- len l = match l with
--   | LinkedList.nothing => 0
--   | LinkedList.ListNode value next => 1 + len next

example (x : Int64) (l : LinkedList) : len (.ListNode x l) = 1 + len l := rfl
```

A law about every list usually needs an induction. In each case, rewrite with the equation `f.eq`, then use the hypothesis `ih` about the rest of the list. This function adds `d` to every number of a list, and the law says that the length stays the same:

```julia
function raise!(l::LinkedList, d::Int)
    l === nothing && return nothing
    l.value += d
    raise!(l.next, d)
end
```

```lean
theorem len_raise (l : LinkedList) (d : Int64) : len (raise! l d) = len l := by
  induction l with
  | nothing => rfl
  | ListNode value next ih =>
    rw [raise!.eq, len.eq, len.eq (.ListNode value next)]
    simp [ih]
```

The [worked laws](../tests/import/linked/Laws.lean) prove that `len` is the length of the list, if that fits in `Int64`, and that `lookup` in a search tree finds a key after `insert`.

A loop that goes along the structure becomes a recursive function of the variables that the loop changes. For

```julia
function len_loop(l::LinkedList)
    n = 0
    while l !== nothing
        n += 1
        l = l.next
    end
    n
end
```

`#check @len_loop.loop.eq` shows `len_loop.loop (.ListNode value next) n = len_loop.loop next (n + 1)`. Laws about a loop usually need an induction that holds for every start value of `n`.

### An expression type with subtypes

An abstract type has a constructor for each subtype. The subtypes can be mutable or not.

```julia
abstract type Ex end
struct Num <: Ex; value::Int; end
struct Var <: Ex end
struct Add <: Ex; l::Ex; r::Ex; end

evaluate(e::Num, x::Int) = e.value
evaluate(::Var, x::Int) = x
evaluate(e::Add, x::Int) = evaluate(e.l, x) + evaluate(e.r, x)

value(e::Ex, x::Int) = evaluate(e, x)
```

The function on the whole type has all the cases in its equation. Laws are easiest to state about it:

```lean
example (a b : Ex) (x : Int64) : value (.Add a b) x = value a x + value b x := rfl

example (a : Ex) (x : Int64) : value (.Add a a) x = value a x := by refute
-- error: this law is false: a = Num 1, x = 0
-- value(Add (Num 1) (Num 1), 0) = 2
-- value(a, 0) = 1
```

**An abstract type is open.** Any package can add a subtype later. The theorem covers the subtypes that are loaded at the import and says nothing about others.

### Objects that the Lean type leaves out

A type does not always say which of its fields are in use. The nodes of DynamicExpressions have room for two children, and the field `degree` says how many of them count. To find such a rule, the import runs the constructors of the struct on small values and looks at the objects that they make. The Lean type gets a constructor for each form that it saw:

```lean
#print «Node{Float64, 2}»  -- the constructors `degree0`, `degree1` and `degree2`
```

The import then warns:

```text
the Lean type `Node{Float64, 2}`: It describes only objects where `degree` of a `Node{Float64, 2}` says which of the other objects in it are used, as in every object that the constructors made when they were tried on small values. Laws say nothing about other objects
```

Julia code can break the rule, for example by setting `degree` to 1 on a node without a child, or to 3. No value of the Lean type stands for such a node, so no law speaks about it. The warning asks you to check that your program never makes one.

If a constructor leaves a field unset, that form gets a Lean constructor such as `Chain_without_rest`. Here too, laws speak only about the forms that the import saw, but there is no warning.

A field of a type that has no Lean type is not an argument of the constructor. A method that reads such a field is refused.

### What linked methods can do

They can go along the structure by recursion or in a loop, throw, and return a number, a part of the structure or a new one that they build by recursion or in a loop. They can also change one argument: its numbers, and which objects it links to. The Lean function then returns the new contents after Julia's value, and only the new contents if Julia returns `nothing` or the argument itself:

| Julia | Lean |
|---|---|
| `raise!(l, d)` adds `d` to every value and returns `nothing` | `raise! : LinkedList → Int64 → LinkedList` |
| `pushfront!(s, x)` puts `x` in front and returns `s` | `pushfront! : Stack → Int64 → Stack` |
| `popfront!(s)` takes the first value off, returns it, and throws if there is none | `popfront! : Stack → Except JuliaError (Int64 × Stack)` |

Not supported: changing a list when the method takes two of them, a loop that changes a list other than by going along it element by element, such as one that takes the first element off a stack until it is empty (write that as a recursive function), linking an object into a second place or into itself, and a test such as `a === b` for two lists. A type that holds itself in an array or a dictionary is not supported either.

### Choosing the constructors: `julia_view`

The constructors of the automatic type have Julia's names and all of Julia's fields. To choose your own, describe the type with a `julia_view`. Each line has a constructor with its arguments on the left, and the Julia value that it stands for on the right:

```lean
-- Views.lean
import Julia2Lean

julia_view Chain for "Union{Nothing,ListNode}" where
  | nil                                 => nothing
  | cons (value : Int64) (next : Chain) => ListNode(value, next)
```

`ListNode(value, next)` is an object of that type with all its fields in order. It describes what is stored, so no constructor runs. The type after `for` is the one that your functions declare for the argument, in the scope of `structures.jl`. It can be a struct, a union, or an abstract type with a line for each subtype.

The view needs a module of its own, because each imported method is compiled in a separate process that reads it. Add `Views` as a library in [lakefile.toml](../tests/import/views/lakefile.toml), and import it next to the Julia file:

```lean
-- Functions.lean
import Julia2Lean
import Views
import_julia "structures.jl"
```

`len` is then a function on `Chain`:

```lean
example (x : Int64) (l : Chain) : len (.cons x l) = 1 + len l := rfl
```

### A view of a type from a package

[trees.jl](../tests/import/trees/trees.jl) calls DynamicExpressions. Give each argument a concrete type:

```julia
using DynamicExpressions
const Tree = Node{Float64,2}

nodes(t::Tree) = count_nodes(t)
depth(t::Tree) = count_depth(t)
same(s::Tree, t::Tree) = s == t
```

Every node has the same Julia type here, and its fields say what kind of node it is. For a view of one struct type you can name the fields that matter:

```lean
julia_view Tree for "Node{Float64,2}" where
  | constant (val : Float)           => degree = 0, constant = true, val = val
  | variable (feature : UInt16)      => degree = 0, constant = false, feature = feature
  | unary (op : UInt8) (l : Tree)    => degree = 1, op = op, children = (Nullable(false, l), _)
  | binary (op : UInt8) (l r : Tree) => degree = 2, op = op, children = (Nullable(false, l), Nullable(false, r))
```

A unary node ignores its second slot, which can still point to another node after a copy or an edit, so the view says `_` there.

```lean
example (t : Tree) : same t t = true := by refute
-- error: this law is false: t = constant NaN
-- same(t, t) = false
```

### What a line can say

| On the right | The Julia value |
|---|---|
| `T(v1, v2)` | of the concrete struct type `T`, with all its fields in order. Only a whole line can be a mutable `T`; the structs inside it must be immutable |
| `field = v1, ...` | the same for a view of one struct type. The other fields are as if you had written `_` |
| `nothing`, `true`, `3`, `-1`, `2.5` | exactly this value, with the number in the field's type |
| an argument of the constructor | the number, or the value that the child stands for |
| `(v1, v2)` | a tuple |
| `_` | any value of the declared type. If a constructor can leave the field unset, it can also be unset |
| `self` | the object that the line describes |

Arguments have the type of the view itself, `Bool`, `Float`, `Float32` or a machine integer such as `Int64`. A `Float` argument allows every encoding of its value, including all NaNs. You can leave out type parameters that the declared type determines, as in `Nullable(false, l)`. Otherwise write them all, as in `Tagged{Int,7}(inner)`.

Julia checks the view when you import: every value must fit the declared type of its field, every type must belong to the union or abstract type, and no Julia value may match two lines. The errors name your Julia types.

A view can leave out some of your objects, on purpose or by mistake. The import therefore calls the constructors of the type with a few small values, looks for loaded subtypes that no line mentions, and warns:

```text
Flag(false, 0x00) fits no case of the view OnlyOn: laws about OnlyOn say nothing about it
```

It also warns when an argument is stored in a field with the name of another argument. No warning does not prove that the view covers everything, because only a few values are tried.

**A view covers every value that its fields can hold**, including those that your constructors refuse. If `PosNode(v, next)` throws for `v <= 0`, laws about its view still speak about a node with value 0, and `refute` can answer with one. It then adds a line:

```text
PosNode(0, nothing) throws ArgumentError, so Julia code may never have this value. To leave it out, add a condition to the law
```

State the condition as a Lean function on the view, such as `Positive : PList → Prop`, and write `Positive l → ...`.

### What the theorem says

`LinkedList.At heap v l` says that the Julia value `v`, with the objects on `heap` that it refers to, stores `l`. `LinkedList.exists` proves that every `l` has such a value and heap. `len.agrees` says that for any such `v` and `heap`, with any caller, the interpreter returns `len l` and leaves the heap unchanged. For a method that changes its argument, such as `raise!`, the theorem says that the argument holds the new contents afterwards, in its own objects and new ones, and that no other object changed. A part that the method also returns can share objects with the argument.

Two parts of a structure can be one object: the theorem covers lists that share a tail and trees that share nodes, unless the method changes them. The theorem about a method that changes a tree requires that no two parts of it are one object. No theorem speaks about cycles, because no finite Lean value describes one. The Lean type describes the contents of an object, so it cannot distinguish two equal copies from two references to the same object. A function whose answer depends on that, such as `a === b` for two lists, is refused.

Check the type against the Julia constructors, as shown [above](#what-a-theorem-assumes). The importer compares the Lean function with real Julia on values with up to about twelve nodes that it builds from the Lean type. It builds them with separate nodes and with equal nodes shared, varies what the type leaves open, and includes both signs of zero, infinities and several NaN encodings. These checks can catch a wrong tag or a bad translation. They cannot establish that the type describes the result of every constructor call or that two programs agree beyond the samples. Lean checks the agreement theorem for every input satisfying its hypotheses.

If `#check @f.eq` shows a call to a helper such as `f.any` or `f.loop`, use `#check @f.any.eq` to see the helper's cases. Each function has its own copy of its helpers. If `f` calls `len`, which you also imported, prove `f.len l = len l` once, by `induction l <;> grind [f.len.eq, len.eq]`. Then you can use your laws about `len`. Avoid `open J2L.Import`, since it brings an unrelated `Tree` into scope.

When two imported modules use the same view, specify which module's Julia code you mean. For example, `Functions.Tree.At` and `Review.Tree.At` describe the layouts in `Functions` and `Review`, respectively. The unqualified `Tree.At` suffices with one import.

The worked laws about DynamicExpressions, for the [automatic type](../tests/import/linked/nodes/Laws.lean) and for a [view](../tests/import/trees/Laws.lean), use induction and the generated equations. The condition `t.count < 2 ^ 63` there prevents integer overflow.

## Proving

Start with `#print f`. Without loops, `unfold f` and then `grind`, `omega` or `bv_decide` (with `import Std.Tactic.BVDecide`) is often enough; `rfl` or `decide` settles concrete calls.

If `#print f` shows a call to another method, look under `f` for the helper. For example, `total(v::Vector{Int}) = sum(v)` uses `total.mapreduce_impl` on long vectors. `#check @total.mapreduce_impl.eq` shows where Julia splits a block and adds the sums of its halves. The [sum proof](../tests/import/modular/SumLaw.lean) uses induction on the number of elements in a block.

A loop prints as `whileLoop step start`, where `step` returns `.inl` with the next values of the variables or `.inr` with the result (`whileLoop?` if the loop contains another).

- `whileLoop_eq n rfl` computes a concrete call that ends within `n` passes.
- `whileLoop_total` proves that a loop ends with a result satisfying a property. Give it an invariant that each pass keeps, and a natural number that each pass makes smaller.
- `whileLoop_forever` proves that a loop never ends, from an invariant under which no pass ends it.

`sumrange_sum` and `sumto_forever` in [tests/import/Laws.lean](../tests/import/Laws.lean) show both.

## Axioms

`#print axioms my_law` lists what a proof trusts. `propext`, `Classical.choice` and `Quot.sound` are Lean's own, and every `f.agrees` uses only these. `bv_decide` adds one with `bv_decide` in its name: it trusts Lean's compiler to run a certificate checker. That is fine for most purposes; say so when you report the law. `sorryAx` means that a proof is missing.
