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

To prove laws about your own Julia package, create a `lean/` folder next to `src/`. Run `julia +1.13.3 --project=. -e 'using Pkg; Pkg.instantiate()'` in the package root to install dependencies and create `Manifest.toml`.

In `lean/functions.jl`, call your package with concrete argument types. For the [test package](tests/import/packages/Toy):

```julia
using Toy
increment(x::Int64) = stepbyone(x)
```

In `lean/Functions.lean`, import the wrapper:

```lean
import Julia2Lean
import_julia "functions.jl"
```

In `lean/Laws.lean`, import the compiled functions and prove the law:

```lean
import Functions

theorem increment_eq (x : Int64) : increment x = x + 1 := by rfl
```

Put `leanprover/lean4:v4.34.1` in `lean/lean-toolchain`. Use this `lean/lakefile.toml`:

```toml
name = "myproject"
defaultTargets = ["Laws"]

[[require]]
name = "julia2lean"
git = "https://github.com/MilesCranmer/julia2lean"

[[input_file]]
name = "functions.jl"

[[input_file]]
name = "Project.toml"
path = "../Project.toml"

[[input_file]]
name = "Manifest.toml"
path = "../Manifest.toml"

[[input_dir]]
name = "src"
path = "../src"

[[lean_lib]]
name = "Functions"
needs = ["functions.jl", "Project.toml", "Manifest.toml", "src"]

[[lean_lib]]
name = "Laws"
```

If the package has an `ext/` folder, add `"ext"` to the `needs` of `Functions` and append this block:

```toml
[[input_dir]]
name = "ext"
path = "../ext"
```

Run `lake build` in `lean/`. Lake checks `Laws.lean` again when any input changes. Track `src/` and `ext/` even if the manifest omits the package itself. Tracking the whole package would include Lake's own build output.

For each **other** local package listed by `path` in the manifest, add an `[[input_dir]]` for its whole folder and list its name in `needs`. Lake resolves paths relative to `lakefile.toml`. For example, if the manifest says `path = "../Other"`, use `path = "../../Other"` in `lean/lakefile.toml`. For registered packages, the manifest records the version and source tree hash. Leave those installed copies unchanged.

For a **standalone Julia file** that uses only Base and the standard library, keep just the Julia file as an input. For the first example, name it `mycode.jl` and set `needs = ["mycode.jl"]`. `import_julia` uses only the Julia project whose `Manifest.toml` you list in `needs`. It ignores `JULIA_PROJECT` and nearby projects.

Put `import_julia` right after the Lean imports. Its path is relative to the Lean file and must name the same file as the Lake input. Import the file itself, not a symbolic link.

For a wrapper in `lean/src/functions.jl`, write `import_julia "src/functions.jl"` in `lean/Functions.lean`. Replace the wrapper's input declaration with the following and use `"wrapper"` in `needs`:

```toml
[[input_file]]
name = "wrapper"
path = "src/functions.jl"
```

The check for outside inputs at load time runs only on the file you import. Packages can include their own source files. Use packages whose behavior at load time depends only on the tracked files. Lake cannot see a package reading, for example, `ENV` or a preferences file outside those folders.

`import_julia` checks the declarations in `lakefile.toml`. For `lakefile.lean`, declare the same `input_file` and `input_dir` targets and list them in `needs`. Put `set_option julia.checkLakefile false` before `import_julia` to confirm the declarations. For packages, also put `set_option julia.project ".."` there, replacing `..` with the Julia project folder relative to `lakefile.lean`.

The first import takes from half a minute to about ten minutes, for functions that run through much of a large package, and about 1 GB of memory per method imported at the same time. Editing only `Laws.lean` reuses the compiled `Functions` module. Keeping proofs in the file with `import_julia` would make Lean reload the generated code after every proof edit.

### What can be imported

Methods defined in the named file whose arguments and results are `Int8` to `Int64`, `UInt8` to `UInt64`, `Bool`, `Float32` or `Float64`. They can use branches, `while` and `for` loops, exceptions, small arrays, tuples, structs and calls to Base or packages. Not yet: arrays of unknown length, general recursion, methods with keyword arguments, mutable global state or files that `include` others.

For a method that reads a tree, use [`julia_view`](docs/laws.md#trees-and-other-linked-objects) to describe how Julia stores each node. A view describes a mutable struct whose children are stored as in DynamicExpressions, in a tuple of `Nullable` slots. Children in fields of type `Union{Nothing,T}` and immutable node types are not supported yet.

Julia's `Float64` becomes Lean's `Float`, and `Float32` keeps its name. The proof covers every NaN encoding, so methods that distinguish NaN encodings are refused. See [floating-point laws](docs/laws.md#floating-point-laws).

The file must load without reading outside state, such as `ENV` or another file. [The guide](docs/laws.md) describes the checks. A name already used by Lean or an earlier import stops the command. Rename the Julia function and update its callers. Other unsupported methods get a warning with the reason. If no methods can be imported, the command fails.

`import_julia` gives up on a method after 300 seconds, or 900 seconds when the Lean file imports a view. To choose another limit, put `set_option julia.timeLimit 1200` before `import_julia`.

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

Generating all nine example sets takes a minute or two, and the Lean build of all of them is large: use a machine with many cores, and set `LEAN_NUM_THREADS` (default 4). `scripts/kernel-checks.sh` needs only the set `canaries`, and the full build needs `canaries` and `collections`, which `Checks/` imports. The generated files are data for the runtime and are not meant to be read. Replaying `text` and `collections` takes hours, because calls that look at memory addresses run once for each of eight possible placements.

For the optional DynamicExpressions examples, run `julia +1.13.3 --project=examples/packages -e 'using Pkg; Pkg.instantiate()'` once.
Then run `scripts/generate.sh packages/dynexpr packages/dynexpr_more` before the replay build.

Replay results depend on the host. The runtime has no default on AMD x86-64 for whether a multiply and an add are fused. Out-of-range `unsafe_trunc` calls can disagree across machines because Julia documents the result as arbitrary.

## Related

[julia-in-lean](https://github.com/MilesCranmer/julia-in-lean) holds Lean models of Julia Base written by language models, with properties proved or refuted about them.

## License

Apache-2.0. Generated files contain code derived from Julia, and `Julia2Lean/Runtime/UnicodeData.lean` contains tables derived from utf8proc; their licenses are in `licenses/`.
