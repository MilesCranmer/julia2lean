# julia2lean

julia2lean translates Julia code into Lean 4 so that the Lean copy behaves like Julia, bugs included. It starts from Julia's lowered IR, the form Julia's own interpreter executes, and runs that data in a small-step machine written in Lean. [DESIGN.md](DESIGN.md) explains the choices and the limits.

This is a research prototype for Julia 1.13.3.

## How to use

Write ordinary Julia:

```julia
# mycode.jl
clampadd(a::Int8, b::Int8) = a + b > 100 ? Int8(100) : a + b
avg(a::Int, b::Int) = (a & b) + ((a ⊻ b) >> 1)
```

Keep the import in its own Lean file so that editing a proof does not repeat the import:

```lean
-- Functions.lean
import Julia2Lean
import_julia "mycode.jl"
```

State laws in a second file:

```lean
-- Laws.lean
import Functions

#print clampadd      -- fun a b => if 100 < a + b then 100 else a + b

theorem avg_exact (a b : Int64) : (avg a b).toInt = (a.toInt + b.toInt) / 2 := by
  ...                -- you or an agent write this part, and Lean checks it
```

`import_julia` adds a readable Lean function for each supported method. A theorem such as `clampadd.agrees` says that the interpreter in this repository runs Julia's lowered code with the result the function gives. For an exception, the theorem guarantees only its type. It says nothing about the message or fields.

If the function returns `.error .undefined`, **the theorem says nothing about that input**. For example, `peek(v::Vector{Int}, i::Int) = @inbounds v[i]` gives `peek #[13] 1 = .ok 13`, but `peek #[13] 2 = .error .undefined`. Julia can skip the bounds check, so indexing past the end can even crash. The import [shows where a result can be undefined](docs/laws.md#undefined-results). It compares the other sample calls with real Julia and stops on a difference.

Before you apply a law to a Julia program, check [what the theorem assumes](docs/laws.md#what-a-theorem-assumes) about resources, loaded methods, project paths, and lists and trees.

If `refute` finds a counterexample, it shows what Julia returned or where the result is undefined. Numbers and structs look as in Julia, for example `p = Point{2, Float64}(Val{2}(), 1.5)`. For lists and trees, it shows the constructors of the Lean type, for example `a = Num 1`.

```lean
example (a b : Int8) : (clampadd a b).toInt = min (a.toInt + b.toInt) 100 := by refute
-- error: this law is false: a = 1, b = 127
-- clampadd(Int8(1), Int8(127)) = -128
```

[docs/laws.md](docs/laws.md) explains how to state and prove laws, for people and for agents. [tests/import/Laws.lean](tests/import/Laws.lean) has twenty worked examples.

### Laws about structs and vectors

You write no Lean type for a struct. `import_julia` makes it from the Julia definition:

```julia
# points.jl
struct Point{A,B}
    t::Val{A}
    x::B
end
shift(p::Point{2,Float64}, d::Float64) = Point(p.t, p.x + d)
record!(v::Vector{Float64}, p::Point{2,Float64}) = push!(v, p.x)
```

After `import_julia "points.jl"`, a law can speak about every `Point` and about vectors of every length:

```lean
#print shift         -- fun p d => { t := { }, x := p.x + d }
#print «record!»     -- fun v p => v.push p.x

theorem shift_x (p : «Point{2, Float64}») (d : Float) : (shift p d).x = p.x + d := rfl
```

A method that changes its argument, such as `record!`, gives the new contents in Lean. A name with braces or `!` stands between `«` and `»`, typed `\f<<` and `\f>>`. [The guide](docs/laws.md#structs-and-other-types) shows the Lean type of each kind of Julia type.

### Laws about lists and trees

A type that contains itself needs nothing more:

```julia
# list.jl
mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end
const LinkedList = Union{Nothing,ListNode}

len(l::LinkedList) = l === nothing ? 0 : 1 + len(l.next)
prepend(l::LinkedList, x::Int) = ListNode(x, l)
```

After `import_julia "list.jl"`, `LinkedList` is a Lean type with the constructors `nothing` and `ListNode`. A law can speak about every list, of any length:

```lean
theorem len_prepend (l : LinkedList) (x : Int64) :
    len (prepend l x) = 1 + len l := rfl

example (l : LinkedList) : 0 < len l := by refute
-- error: this law is false: l = nothing
-- len(l) = 0
```

[tests/import/linked](tests/import/linked) has laws about a list, a search tree and an expression type. [The guide](docs/laws.md#trees-and-other-linked-objects) explains the Lean types and how to do induction on them.

### Laws about a real package

[DynamicExpressions.jl](https://github.com/SymbolicML/DynamicExpressions.jl) stores a mathematical expression as a tree of `Node` objects. Name the functions you care about, with concrete types:

```julia
# trees.jl
using DynamicExpressions
const Tree = Node{Float64,2}
nodes(t::Tree) = count_nodes(t)
depth(t::Tree) = count_depth(t)
same(s::Tree, t::Tree) = s == t
```

After `import_julia "trees.jl"`, a law can speak about every tree, of any shape and with any contents:

```lean
theorem depth_le_nodes (t : «Node{Float64, 2}») (h : t.count < 2 ^ 63) :
    depth t ≤ nodes t := by
  ...
```

Here `t.count` is a Lean function that counts the nodes. [Laws.lean](tests/import/linked/nodes/Laws.lean) defines it and has the proof. To choose the names of the constructors yourself, such as `constant` and `binary`, describe the type with a [`julia_view`](docs/laws.md#choosing-the-constructors-julia_view). [tests/import/trees](tests/import/trees) does that for the same package.

### Setting up a project

You need [elan](https://github.com/leanprover/elan) for Lean and [juliaup](https://github.com/JuliaLang/juliaup) for Julia 1.13.3 (`juliaup add 1.13.3`). Set the environment variable `JULIA` to use a Julia 1.13.3 other than `julia +1.13.3`.

In the root of a Julia package, or any folder with Julia code, run:

```sh
curl -fsSL https://raw.githubusercontent.com/MilesCranmer/julia2lean/main/init.sh | sh
```

It creates a `lean/` folder and leaves everything else untouched:

- `lean/functions.jl`: the Julia functions to verify, starting with `double(x::Int) = 2x` (and `using MyPkg` in a package)
- `lean/Functions.lean`: imports `functions.jl` into Lean
- `lean/Laws.lean`: `#print double`, a proved law, and a commented-out false law
- `lean/lakefile.toml`, `lean/lean-toolchain` and `lean/.gitignore`, plus `lean/Project.toml` and `lean/Manifest.toml` linked to `..` when run in a package

Build the project:

```sh
cd lean && lake build
```

Lean imports `functions.jl` and checks `Laws.lean`. Remove the dashes on the false law in `Laws.lean` and run `lake build` again to see `refute` print a counterexample from Julia. The import of 20 small methods took about two minutes on eight cores. Methods that run through much of a large package take longer. The very first import also compiles the translator, once. Each method imported at the same time needs 2 to 3 GB of memory, and at most 4 GB. Editing only `Laws.lean` reuses the compiled `Functions` module; editing `functions.jl` or the package's source re-runs the import and re-checks the laws.

To verify a function of your own, add a wrapper with concrete argument types in `lean/functions.jl`, state the law in `lean/Laws.lean`, and run `lake build`:

```julia
# lean/functions.jl
using MyPkg
increment(x::Int64) = stepbyone(x)
```

```lean
-- lean/Laws.lean
import Functions

theorem increment_eq (x : Int64) : increment x = x + 1 := by rfl
```

If you write the files by hand, follow the layout in [init.sh](init.sh): put `import_julia` right after the Lean imports (pointing at the file itself, not a symbolic link), declare `functions.jl` and any Julia `Project.toml`, `Manifest.toml` and local package folders as `[[input_file]]` and `[[input_dir]]` targets in `lakefile.toml`, and list them in `Functions`'s `needs`. `import_julia` uses only the Julia project whose `Manifest.toml` is in `needs` (ignoring `JULIA_PROJECT` and nearby projects), checks that every file included by a local package is tracked, and prints the exact lines to add if anything is missing. For `lakefile.lean`, declare the same targets in `needs` and put `set_option julia.checkLakefile false` before `import_julia` (plus `set_option julia.project "."` or `".."` for a package).

### What can be imported

Methods defined in the named file whose arguments and results are:

- `Int8` to `Int64`, `UInt8` to `UInt64`, `Bool`, `Float32`, `Float64`, `Char` and `nothing`
- `String`: comparing with `==`, `<` or `cmp`, `length`, `s[i]`, `startswith`, `'x' in s`, loops over the characters, `s * t` and `"hello $name"`
- `Symbol`, which a method can compare with a fixed one such as `:a`
- structs, also mutable ones, nested ones and ones with type parameters, such as `struct Point{A,B}; t::Val{A}; x::B; end`
- tuples, named tuples, `Pair`, `Complex`, `Rational` and ranges
- `@enum` types, unions such as `Union{Nothing,Int}`, and abstract types with up to 12 concrete subtypes
- [vectors of any length](docs/laws.md#what-methods-on-vectors-can-do) of numbers, `Bool`s, characters, strings, symbols, enums, tuples, immutable structs and unions such as `Union{Nothing,Int}`: loops, `v[i] = x`, `push!`, comprehensions, and on vectors of `Int` most of what Base offers, such as `sum`, `maximum`, `filter`, `sort`, `findfirst` and `append!`
- matrices, which a method can read, and vectors of vectors or of mutable structs, which it can read but not change
- `Dict` and `Set` with `Int` or `String` keys, which a method can read: `haskey`, `get`, `d[k]`, `length` and `x in s`
- linked lists, trees and expression types: a struct, a union or an abstract type that contains itself

You write no Lean type for them: `import_julia` defines [Lean types with Julia's names](docs/laws.md#structs-and-other-types). A method can also return a fixed string or symbol. If it changes a mutable argument, the Lean function [returns the new contents](docs/laws.md#arguments-that-a-method-changes). A method with type parameters or untyped arguments, such as `twice(x) = x + x`, is imported for `Int64` and `Float64`. A method `f` with keywords is imported with their default values, and as `f_with`, which takes the keywords as arguments (`f_with!` for `f!`). A method with `xs...` is imported for one to three arguments, and a callable struct `(l::Line)(x)` as `Line_call`.

Methods can use branches, `while` and `for` loops, recursion, exceptions, and calls to Base or packages. Two laws about vectors of every length:

```julia
total(v::Vector{Int}) = sum(v)
positive(v::Vector{Int}) = filter(x -> x > 0, v)
```

- [`total_eq_sum`](tests/import/modular/SumLaw.lean): `sum(v)` adds all the elements, even when Julia splits the work into smaller blocks.
- [`positive_law`](tests/import/modular/Laws.lean): `filter(x -> x > 0, v)` is Lean's `v.filter (0 < ·)`.

Not yet:

- setting or adding a key of a `Dict` (`d[k] = v`, counting words) and `unique`
- `split`, `strip`, `lowercase`, `replace`, `join`, `parse`, and turning a number into text other than in an error message
- `insert!`, and `sort` beyond 40 elements, where the result is [undefined](docs/laws.md#undefined-results)
- `sum` or `maximum` over a broadcast, such as `sum([a, b] .* 2)`
- returning a new matrix, arrays with more dimensions, and `kwargs...`
- `BigInt`, and large numeric functions of Base such as `exp`, `sin`, `log` and `x^y`
- mutable global state, and files that `include` others

Small changes can decide whether a method imports. On 120 ordinary functions that were written for this test and kept out of development, 81 import, compared with 36 in the previous version.

Methods can go along a list or a tree by recursion or in a loop, build one, change the numbers in one, and add or remove elements. [The guide](docs/laws.md#what-linked-methods-can-do) lists what is not supported.

Julia's `Float64` becomes Lean's `Float`, and `Float32` keeps its name. The proof covers every NaN encoding, so methods that distinguish NaN encodings are refused. See [floating-point laws](docs/laws.md#floating-point-laws).

The file must load without reading outside state, such as `ENV` or another file. [The guide](docs/laws.md) describes the checks. A function with the name of a Lean declaration, such as `max`, gets the namespace `Julia`: `Julia.max`. A name from an earlier import stops the command: rename the Julia function and update its callers. Other unsupported methods get a warning with the reason. If no methods can be imported, the command fails.

`import_julia` gives up on a method after 300 seconds of work, or after 900 seconds if it works on lists or trees. Work is counted in Lean's heartbeats, so the speed and the load of your machine do not change what is imported. To choose another limit, put `set_option julia.timeLimit 1200` before `import_julia`.

After 10,000 new interpreter steps per method, unfinished paths return [`.error .undefined`](docs/laws.md#undefined-results). To explore more paths, put `set_option julia.stepLimit 20000` before `import_julia`. Methods on lists and trees have a separate step limit.

## Status

- Lean's kernel checks concrete calls and proofs for every input of an imported method. See the [DynamicExpressions example](tests/import/dynamicexpressions) for laws about constructing and copying nodes.
- The interpreter replays all 149 [DynamicExpressions calls](examples/packages/dynexpr.jl) in agreement with Julia. Unsupported operations, such as top-level `eval`, stop a replay with a named gap.
- The interpreter models some atomic operations, but does not schedule tasks or threads. I/O, GMP and MPFR remain unsupported.

## Layout

| Path | Contents |
|---|---|
| `translator/` | Julia scripts that export lowered IR, types and method tables |
| `Julia2Lean/` | The hand-written Lean runtime, and `import_julia` in `Import/` |
| `docs/` | How to state and prove laws |
| `tests/import/` | A project that uses `import_julia`, and its acceptance test |
| `examples/` | Input scripts, one per example set |
| `Checks/` | Unit checks and kernel checks |
| `Gen/`, `Replays/` | Generated Lean files, not tracked in git |

## Replaying recorded calls

The runtime itself is tested by replaying calls that real Julia ran:

```bash
scripts/generate.sh   # or, for example, scripts/generate.sh canaries collections
set -o pipefail       # so a failed build is not hidden by the summary
scripts/build.sh build 2>&1 | scripts/replay-summary.sh
scripts/kernel-checks.sh
```

Generating all twelve example sets takes a few minutes, and the Lean build of all of them is large: use a machine with many cores, and set `LEAN_NUM_THREADS` (default 4). `scripts/kernel-checks.sh` needs only the set `canaries`, and the full build needs `canaries` and `collections`, which `Checks/` imports. The generated files are data for the runtime and are not meant to be read. Replaying `text` and `collections` takes hours, because calls that look at memory addresses run once for each of eight possible placements.

For the optional DynamicExpressions examples, run `julia +1.13.3 --project=examples/packages -e 'using Pkg; Pkg.instantiate()'` once.
Then run `scripts/generate.sh packages/dynexpr packages/dynexpr_more` before the replay build.

Replay results depend on the host: out-of-range `unsafe_trunc` calls can disagree across machines, because Julia documents the result as arbitrary. On an AMD x86-64 machine, 12 of the 2,800 calls of `math` do.

## Related

[julia-in-lean](https://github.com/MilesCranmer/julia-in-lean) holds Lean models of Julia Base written by language models, with properties proved or refuted about them.

## License

Apache-2.0. Generated files contain code derived from Julia, and `Julia2Lean/Runtime/UnicodeData.lean` contains tables derived from utf8proc; their licenses are in `licenses/`.
