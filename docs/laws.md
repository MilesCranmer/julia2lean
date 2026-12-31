# Stating and proving laws

`import_julia "mycode.jl"` gives each Julia method a Lean function with the same name. If a function has several methods, their names end in the argument types: `double.Int8`, `double.Int64`, `f.Int8_Int64`. People review the statements of laws. Lean checks the proofs.

Put `import_julia` in `Functions.lean` and write your proofs in `Laws.lean` after `import Functions`. This keeps Lean from reloading the generated code when you edit a proof. In `lakefile.toml`, list the Julia file in the `needs` of `Functions`. For example, `import_julia "src/functions.jl"` can use this input with `"wrapper"` in `needs`:

```toml
[[input_file]]
name = "wrapper"
path = "src/functions.jl"
```

See [project setup](../README.md#setting-up-a-project) for the complete Lake file. Import the file itself, not a symbolic link. If Lean or a previous import already uses the name, rename the Julia function and its calls. The command stops before adding any methods from the conflicting file.

Julia loads a snapshot under the original absolute filename, so `@__DIR__`, `@__FILE__` and `Base.source_path()` keep their usual values. Lake cannot track other inputs read at load time. The command checks top-level expressions and follows references to helpers in the file by name. It rejects `include`, `include_string`, `evalfile`, file and directory access, `ENV`, external commands, clocks, random numbers, and host or user information. An unused `save(path)` does not prevent importing numeric methods. The check can flag an untaken branch and miss dynamically generated code. Keep all load-time inputs in the file.

## What a theorem assumes

An agreement theorem describes the interpreter running the code that Julia supplied at import time. To apply it to your Julia program, check these assumptions:

- Julia has enough stack space and memory. For example, `count_nodes` can throw `StackOverflowError` on a chain of 200,000 nodes even when Lean proves its count.
- No other package adds or overwrites methods after the import. Loading a package can activate an extension that changes which method Julia calls.
- If the code uses `@__DIR__`, the project stays where you built it. After moving it, rebuild from a clean copy.
- No code changes the numeric tables that Base and the standard libraries keep as constants, such as the powers of ten that `ndigits` reads. `import_julia` refuses a method that changes one itself.
- Julia checks bounds as usual. A function that catches a `BoundsError` can behave differently with `--check-bounds=no`.
- Unsafe code keeps its objects alive, as Julia requires. A method that reads through a pointer after its object may have been freed can import, although Julia does not fix the result. Use `GC.@preserve`.
- Your [view](#trees-and-other-linked-objects) describes the objects your program constructs. `import_julia` builds its samples from the view itself. Wrong flags or a missing case of your own type can go unnoticed.

To check a case against the real constructor, add a function without arguments to the Julia file. For the list below:

```julia
built_list() = len(ListNode(3, ListNode(4, nothing)))
```

Check in `Laws.lean` that the answer is the one for the Lean value that you mean:

```lean
example : built_list = len (.cons 3 (.cons 4 .nil)) ∧ built_list = 2 := by decide
```

Repeat the check for each case. Each example tests one constructor call. It does not prove that every object satisfies the view.

## Result types

| Lean type | The Julia method |
|---|---|
| `Int64` | always returns |
| `Except JuliaError Int64` | returns `.ok x`, or throws, for example `.error .DivideError` |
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

A method must return the same type on every path. `f.agrees` states what the Julia value is, down to the bytes of a string and the type of a tuple (`JuliaReturn` in [Result.lean](../Julia2Lean/Import/Result.lean)). A tuple whose last element is a tuple is not supported.

When `f` throws, `f.agrees` guarantees the Julia exception type. The message and fields can differ.

Broadcasting, as in `a .* 2`, asks whether two arrays share memory. If the result is the same either way, `f.agrees` covers both answers, as its argument `same`. If not, the import is refused.

### Code whose result Julia does not fix

Compiled Julia may add the terms of a floating-point `@simd` loop in any order. An `unsafe_trunc` outside the range of the integer type gives arbitrary bits, and `Threads.nthreads()` depends on the session. `import_julia` refuses a method that runs such code for some input, and names the code. It reads what runs from the proof, which goes through every path. Code that no input reaches does not count.

## Stating a law

Machine integers wrap in Lean as in Julia, so `(100 : Int8) + 100 = -56`. To speak about exact numbers, convert first: `(avg a b).toInt = (a.toInt + b.toInt) / 2` is a statement about unbounded integers. These differences make a law say something you did not mean:

- On `Int`, `/` rounds down for a positive divisor: `(-7 : Int) / 2 = -4`. On `Int64`, `/` is Julia's `÷`: `(-7 : Int64) / 2 = -3`. Likewise `%` is Julia's `rem` on `Int64` and never negative on `Int`.
- `x / 0 = 0` in Lean. Julia throws, and the imported function says so.
- On `Nat`, `3 - 5 = 0`. Use `toInt` when a difference can be negative.
- `>>>` on `Int64` is Julia's `>>`; Julia's `>>>` prints as `(x.toUInt64 >>> k).toInt64`. Lean takes shift amounts modulo the width, so `(1 : Int64) >>> 64 = 1`.

Bit counting has the functions `x.countOnes`, `x.leadingZeros`, `x.trailingZeros` and `x.byteSwap`, for Julia's `count_ones`, `leading_zeros`, `trailing_zeros` and `bswap`. `bv_decide` can prove laws about them.

Before proving a law, try `by refute`. It looks for an input that breaks the law and shows what real Julia returns there. If it finds none, that proves nothing.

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

Julia also lets arithmetic choose the sign and payload of a computed NaN. `f.agreesWithNaNs` proves agreement for every `Config.nanChoice`, either default sign and, for methods on numbers, every rounding of `muladd`, with the other settings from `Config.forWorld`. `f.agrees` specializes that theorem to `callIn` on the exported target. The sample check compares bits with real Julia. It allows a different NaN from arithmetic, while exact operations such as `abs` still have to give the specified sign.

`muladd(x, y, z)` rounds once, like `fma`, or twice, like `x * y + z`. Julia leaves that to the compiler, and it can change a finite answer. A method that calls `muladd` therefore takes the choice as its first argument, `fused`:

```lean
#print once  -- fun fused x y z => J2L.muladd (fused 0) x y z
```

`J2L.muladd fused x y z` is `if fused then J2L.fma x y z else x * y + z`. `fused k` is the choice for call number `k` of a run, counted from 0; in a loop, the variable `muladds` counts the calls. A law for all `fused` holds however Julia rounds. To prove it, split on the choices, as in `unfold once J2L.muladd; cases fused 0`. `refute` tries them too, and says so if Julia rounded in another way than its counterexample. See [tests/import/muladd](../tests/import/muladd/Laws.lean).

Julia's `fma` always rounds once and imports as `J2L.fma x y z`. `have_fma(T)` reflects the exporting machine's CPU features (recorded in `World.haveFma` alongside `World.arch`), so a theorem about code that calls `have_fma` holds on machines that agree on `have_fma(Float32)` and `have_fma(Float64)`.

## Trees and other linked objects

To prove laws about Julia functions on a linked structure, say once how Julia stores it. `julia_view` defines a Lean inductive type. Each line has a constructor with its arguments on the left, and the Julia value that it stands for on the right.

### A linked list

```julia
# structures.jl
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const List = Union{Nothing,ListNode}

len(l::List) = l === nothing ? 0 : 1 + len(l.next)
```

```lean
-- Views.lean
import Julia2Lean

julia_view LinkedList for "Union{Nothing,ListNode}" where
  | nil                                      => nothing
  | cons (value : Int64) (next : LinkedList) => ListNode(value, next)
```

`ListNode(value, next)` is an object of that type with all its fields in order. It describes what is stored, so no constructor runs. The type after `for` is the one that your functions declare for the argument, in the scope of `structures.jl`.

The view needs a module of its own, because each imported method is compiled in a separate process that reads it. Add `Views` as a library in [lakefile.toml](../tests/import/views/lakefile.toml), and import it next to the Julia file:

```lean
-- Functions.lean
import Julia2Lean
import Views
import_julia "structures.jl"
```

`len` is now a function on `LinkedList`, and its laws are ordinary Lean:

```lean
-- Laws.lean
import Functions

#check @len.eq
-- len l = match l with
--   | LinkedList.nil => 0
--   | LinkedList.cons value next => 1 + len next

example (x : Int64) (l : LinkedList) : len (.cons x l) = 1 + len l := rfl
```

The [worked laws](../tests/import/views/Laws.lean) prove that `len` is the length of the list, if that fits in `Int64`, and that `lookup` in a search tree finds every key when the tree is ordered.

A loop that goes along the structure becomes a recursive function of the variables that the loop changes. For

```julia
function len_loop(l::List)
    n = 0
    while l !== nothing
        n += 1
        l = l.next
    end
    n
end
```

`#check @len_loop.loop.eq` shows `len_loop.loop (.cons value next) n = len_loop.loop next (n + 1)`. Laws about a loop usually need an induction that holds for every start value of `n`.

### An expression type with subtypes

An abstract type gets one line for each subtype. The subtypes can be mutable or not.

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

```lean
julia_view Ex for "Ex" where
  | num (value : Int64) => Num(value)
  | var                 => Var()
  | add (l r : Ex)      => Add(l, r)
```

`import_julia` refuses the methods of `evaluate`, because each covers only one subtype. Import a function on the whole type, such as `value`. Its equation has all the cases:

```lean
example (a b : Ex) (x : Int64) : value (.add a b) x = value a x + value b x := rfl

example (a : Ex) (x : Int64) : value (.add a a) x = value a x := by refute
-- error: this law is false: a = num 1, x = 0
-- value(add (num 1) (num 1), 0) = 2
-- value(a, 0) = 1
```

**An abstract type is open.** Any package can add a subtype later. The theorem covers the subtypes that the view lists and says nothing about others.

### A type from a package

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

`LinkedList.At heap v l` says that the Julia value `v`, with the objects on `heap` that it refers to, stores `l`. `LinkedList.exists` proves that every `l` has such a value and heap. `len.agrees` says that for any such `v` and `heap`, with any caller, the interpreter returns `len l` and leaves the heap unchanged. When a call needs temporary storage, existing objects stay unchanged, and the theorem requires a tidy heap (each shared empty memory has the form Julia's runtime allocates) and room for that storage below `2 ^ 21` objects, about two million in total.

Two parts of a structure can be one object: the theorem covers lists that share a tail and trees that share nodes. It says nothing about cycles, because no finite Lean value describes one. A view describes the contents of an object, so it cannot distinguish two equal copies from two references to the same object. A function whose answer depends on that, such as `a === b` for two lists, is refused.

Check the view against the Julia constructors, as shown [above](#what-a-theorem-assumes). The importer compares the Lean function with real Julia on values with up to about twelve nodes that it builds from the view. It builds them with separate nodes and with equal nodes shared, varies what the view leaves open, and includes both signs of zero, infinities and several NaN encodings. These checks can catch a wrong tag or a bad translation. They cannot establish that every constructor call satisfies the view or that two programs agree beyond the samples. Lean checks the agreement theorem for every input satisfying its hypotheses.

The function can read the structure by recursion or in a loop, and return a number or a Boolean, wrapped in `Except JuliaError` if it can throw. Its helpers can also return a part of the structure or a new one: `slope(e::Ex, x::Int) = value(derivative(e), x)` is imported, although `derivative` itself is not. Not supported: changing a structure, returning one from the imported function itself, a recursive function that can throw, a loop that makes new objects, a view with another view inside, atomic fields, and tuples whose type depends on the values in them, such as `Tuple{Int,Union{Nothing,Int}}` with an unknown second part.

Use `#check @f.eq` to see all cases and the recursive calls. If it shows a call to a helper such as `f.any` or `f.loop`, use `#check @f.any.eq` to see the helper's cases. Each function has its own copy of its helpers. If `f` calls `len`, which you also imported, prove `f.len l = len l` once, by `induction l <;> grind [f.len.eq, len.eq]`. Then you can use your laws about `len`. Avoid `open J2L.Import` here, since it brings an unrelated `Tree` into scope.

When two imported modules use the same view, specify which module's Julia code you mean. For example, `Functions.Tree.At` and `Review.Tree.At` describe the layouts in `Functions` and `Review`, respectively. The unqualified `Tree.At` suffices with one import.

The [worked laws about DynamicExpressions](../tests/import/trees/Laws.lean) use induction on `Tree` and the generated equations. The condition `t.count < 2 ^ 63` there prevents integer overflow. It is separate from the interpreter's heap limit.

## Proving

Start with `#print f`. Without loops, `unfold f` and then `grind`, `omega` or `bv_decide` (with `import Std.Tactic.BVDecide`) is often enough; `rfl` or `decide` settles concrete calls.

A loop prints as `whileLoop step start`, where `step` returns `.inl` with the next values of the variables or `.inr` with the result (`whileLoop?` if the loop contains another).

- `whileLoop_eq n rfl` computes a concrete call that ends within `n` passes.
- `whileLoop_total` proves that a loop ends with a result satisfying a property. Give it an invariant that each pass keeps, and a natural number that each pass makes smaller.
- `whileLoop_forever` proves that a loop never ends, from an invariant under which no pass ends it.

`sumrange_sum` and `sumto_forever` in [tests/import/Laws.lean](../tests/import/Laws.lean) show both.

## Axioms

`#print axioms my_law` lists what a proof trusts. `propext`, `Classical.choice` and `Quot.sound` are Lean's own, and every `f.agrees` uses only these. `bv_decide` adds one with `bv_decide` in its name: it trusts Lean's compiler to run a certificate checker. That is fine for most purposes; say so when you report the law. `sorryAx` means that a proof is missing.
