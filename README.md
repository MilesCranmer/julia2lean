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

`import_julia` adds a readable Lean function for each supported method. A theorem such as `clampadd.agrees` says that for every input, the interpreter in this repository runs Julia's lowered code with the result the function gives. For an exception, the theorem guarantees only its type. It says nothing about the message or fields. The command also compares sample calls with real Julia and stops on a difference.

Before you apply a law to a Julia program, check [what the theorem assumes](docs/laws.md#what-a-theorem-assumes) about resources, loaded methods, project paths and views.

If `refute` finds a counterexample, it shows what Julia returned. You can paste numeric calls into Julia. For trees, it shows the Lean constructors from your view, for example `t = constant NaN`.

```lean
example (a b : Int8) : (clampadd a b).toInt = min (a.toInt + b.toInt) 100 := by refute
-- error: this law is false: a = 1, b = 127
-- clampadd(Int8(1), Int8(127)) = -128
```

[docs/laws.md](docs/laws.md) explains how to state and prove laws, for people and for agents. [tests/import/Laws.lean](tests/import/Laws.lean) has twenty worked examples.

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

Say once how Julia stores a tree:

```lean
-- TreeView.lean
import Julia2Lean

julia_view Tree for "Node{Float64,2}" where
  | constant (val : Float)           => degree = 0, constant = true, val = val
  | variable (feature : UInt16)      => degree = 0, constant = false, feature = feature
  | unary (op : UInt8) (l : Tree)    => degree = 1, op = op, children = (Nullable(false, l), _)
  | binary (op : UInt8) (l r : Tree) => degree = 2, op = op, children = (Nullable(false, l), Nullable(false, r))
```

After `import_julia "trees.jl"`, a law can speak about every tree, of any shape and with any contents:

```lean
theorem depth_le_nodes (t : Tree) (h : t.count < 2 ^ 63) : depth t ≤ nodes t := by
  ...

example (t : Tree) : same t t = true := by refute
-- error: this law is false: t = constant NaN
-- same(t, t) = false
```

[tests/import/trees](tests/import/trees) is the complete project, with all proofs.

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

Lean imports `functions.jl` and checks `Laws.lean`. Remove the dashes on the false law in `Laws.lean` and run `lake build` again to see `refute` print a counterexample from Julia. The first import takes from half a minute to about ten minutes for functions that run through much of a large package, and about 1 GB of memory per method imported at the same time. Editing only `Laws.lean` reuses the compiled `Functions` module; editing `functions.jl` or the package's source re-runs the import and re-checks the laws.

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

Methods defined in the named file whose arguments are `Int8` to `Int64`, `UInt8` to `UInt64`, `Bool`, `Float32` or `Float64`. They return such a number, `nothing`, a fixed string or symbol, or a [tuple](docs/laws.md#result-types) of these. They can use branches, `while` and `for` loops, recursion, exceptions, small arrays with `push!`, `sort`, `map` or broadcasting, tuples, structs and calls to Base or packages. Not yet: arrays of unknown length, methods with keyword arguments, error messages that print a value, `BigInt`, large numeric functions of Base such as `exp`, `sin`, `log` and `x^y`, mutable global state or files that `include` others.

Methods can also read linked lists, trees and expression types, by recursion or in a loop. Say how Julia stores them with [`julia_view`](docs/laws.md#trees-and-other-linked-objects):

```lean
julia_view LinkedList for "Union{Nothing,ListNode}" where
  | nil                                      => nothing
  | cons (value : Int64) (next : LinkedList) => ListNode(value, next)
```

The type after `for` can be a struct, a union, or an abstract type with a line for each subtype. [tests/import/views](tests/import/views) has laws about a list, a search tree and an expression type.

Julia's `Float64` becomes Lean's `Float`, and `Float32` keeps its name. The proof covers every NaN encoding, so methods that distinguish NaN encodings are refused. See [floating-point laws](docs/laws.md#floating-point-laws).

The file must load without reading outside state, such as `ENV` or another file. [The guide](docs/laws.md) describes the checks. A name already used by Lean or an earlier import stops the command. Rename the Julia function and update its callers. Other unsupported methods get a warning with the reason. If no methods can be imported, the command fails.

`import_julia` gives up on a method after 300 seconds, or 900 seconds when the Lean file imports a view. Broadcasting, as in `[a, b] .* 2`, can take longer. To choose another limit, put `set_option julia.timeLimit 1200` before `import_julia`.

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
