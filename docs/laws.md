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
- Your [view](#trees-and-other-linked-objects) describes the objects your program constructs. `import_julia` builds its samples from the view itself. Wrong flags or a missing case of your own type can go unnoticed.

To check a case against the real constructor, add a function without arguments to the Julia file. For the tree example below, build a unary node with one constant child:

```julia
built_nodes() = nodes(Tree(; op=1, children=(Tree(; val=1.0),)))
```

Check the answer in `Laws.lean`:

```lean
example : built_nodes = 2 := by decide
```

Repeat the check for each case. Each example tests one constructor call. It does not prove that every object satisfies the view.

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

Julia also lets arithmetic choose the sign and payload of a computed NaN. `f.agreesWithNaNs` proves agreement for every `Config.nanChoice` and either default sign, with the other settings from `Config.forWorld`. `f.agrees` specializes that theorem to `callIn` on the exported target. The sample check compares bits with real Julia. It allows a different NaN from arithmetic, while exact operations such as `abs` still have to give the specified sign.

`muladd` can round once or twice, and that choice can change a finite answer. `import_julia` refuses it. Write `x * y + z` if you want two roundings. Julia's `fma` specifies a single rounding, but the importer does not promise to support it. A proof about `muladd` would need a rounding decision for each call site (`muladdSites`), even inside a helper. Large Base functions can reach `muladd` or exceed `julia.timeLimit`.

## Trees and other linked objects

To prove laws about a Julia function that reads a tree, give each argument a concrete type. For example, [trees.jl](../tests/import/trees/trees.jl) calls DynamicExpressions:

```julia
using DynamicExpressions
const Tree = Node{Float64,2}

nodes(t::Tree) = count_nodes(t)
depth(t::Tree) = count_depth(t)
same(s::Tree, t::Tree) = s == t
```

Describe the node once, in a separate Lean module. Use the Julia type name as it appears in the scope of `trees.jl`. Each line names a Lean constructor and the Julia fields that distinguish it.

```lean
-- TreeView.lean
import Julia2Lean

julia_view Tree for "Node{Float64,2}" where
  | constant (val : Float)           => degree = 0, constant = true, val = val
  | variable (feature : UInt16)      => degree = 0, constant = false, feature = feature
  | unary (op : UInt8) (l : Tree)    => degree = 1, op = op, children = (Nullable(false, l), _)
  | binary (op : UInt8) (l r : Tree) => degree = 2, op = op, children = (Nullable(false, l), Nullable(false, r))
```

`_` allows any value of the declared type. A unary node ignores its second slot, which can still point to another node after a copy or an edit. `Nullable(true, _)` specifies the flag but leaves the reference free. Use `self` only when the reference must point to the node itself. If you omit a whole field or write `field = _`, it may even be uninitialized. A `Float` field allows every encoding of its value, including all NaNs.

Add `TreeView` as a Lean library in [lakefile.toml](../tests/import/trees/lakefile.toml). Import the view in [Functions.lean](../tests/import/trees/Functions.lean) so each method's Lean process can use it. Changing the view makes the next build import the methods again.

```lean
-- Functions.lean
import Julia2Lean
import TreeView
import_julia "trees.jl"
```

Inspect the functions and try your laws separately:

```lean
-- Laws.lean
import Functions

#check @nodes.eq
example (o : UInt8) (l r : Tree) :
    nodes (.binary o l r) = 1 + nodes l + nodes r := rfl

example (t : Tree) : same t t = true := by refute
-- error: this law is false: t = constant NaN
-- same(t, t) = false
```

`Tree.At heap a t` says that the objects reachable from address `a` store `t` as the view describes. `Tree.exists` proves that every tree has such a heap. `nodes.agrees` says that on any such heap, with any caller, the interpreter returns `nodes t` and leaves existing objects unchanged. When a call needs temporary storage, the theorem requires a tidy heap (each shared empty memory has the form Julia's runtime allocates) and room for that storage below `2 ^ 21` objects, about two million in total.

Check the view against the Julia constructors. The importer compares the Lean function with real Julia on trees of up to about twelve nodes. It varies omitted fields and includes both signs of zero, infinities and several NaN encodings. For DynamicExpressions it also checks trees made by the package's own constructors. These checks can catch a wrong tag, reversed children or a bad translation. They cannot establish that every constructor call satisfies the view or that two programs agree beyond the samples. Lean checks the agreement theorem for every input satisfying its hypotheses.

Use `#check @nodes.eq` to see all four cases and the recursive calls. `#print nodes` shows the call to the package's helper instead. If `#check @f.eq` shows a wrapper around a recursive helper such as `f.any`, use `#check @f.any.eq` to see the helper's cases. Avoid `open J2L.Import` here, since it brings an unrelated `Tree` into scope.

When two imported modules use the same view, specify which module's Julia code you mean. For example, `Functions.Tree.At` and `Review.Tree.At` describe the layouts in `Functions` and `Review`, respectively. The unqualified `Tree.At` suffices with one import.

The [worked laws](../tests/import/trees/Laws.lean) use induction on `Tree` and the generated equations. The condition `t.count < 2 ^ 63` there prevents integer overflow. It is separate from the interpreter's heap limit. The importer supports read-only recursion on at most two children in a tuple of `Nullable` slots. The result can be a number or a Boolean, wrapped in `Except JuliaError` if the method can throw. It does not infer a view from a Julia type, prove laws about cycles or import methods that change a tree in place. A view describes the contents of an object, so it cannot distinguish two equal copies from two references to the same object.

## Proving

Start with `#print f`. Without loops, `unfold f` and then `grind`, `omega` or `bv_decide` (with `import Std.Tactic.BVDecide`) is often enough; `rfl` or `decide` settles concrete calls.

A loop prints as `whileLoop step start`, where `step` returns `.inl` with the next values of the variables or `.inr` with the result (`whileLoop?` if the loop contains another).

- `whileLoop_eq n rfl` computes a concrete call that ends within `n` passes.
- `whileLoop_total` proves that a loop ends with a result satisfying a property. Give it an invariant that each pass keeps, and a natural number that each pass makes smaller.
- `whileLoop_forever` proves that a loop never ends, from an invariant under which no pass ends it.

`sumrange_sum` and `sumto_forever` in [tests/import/Laws.lean](../tests/import/Laws.lean) show both.

## Axioms

`#print axioms my_law` lists what a proof trusts. `propext`, `Classical.choice` and `Quot.sound` are Lean's own, and every `f.agrees` uses only these. `bv_decide` adds one with `bv_decide` in its name: it trusts Lean's compiler to run a certificate checker. That is fine for most purposes; say so when you report the law. `sorryAx` means that a proof is missing.
