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

Import it into Lean and state what should be true:

```lean
import Julia2Lean
import_julia "mycode.jl"

#print clampadd      -- fun a b => if 100 < a + b then 100 else a + b

theorem avg_exact (a b : Int64) : (avg a b).toInt = (a.toInt + b.toInt) / 2 := by
  ...                -- you or an agent write this part, and Lean checks it
```

`import_julia` adds a readable Lean function for each supported method. A theorem such as `clampadd.agrees` says that for every input, the interpreter in this repository runs Julia's lowered code with the result the function gives. For an exception, the theorem guarantees only its type. It says nothing about the message or fields. The command also compares sample calls with real Julia and stops on a difference.

A law that is false gives an input you can paste into Julia:

```lean
example (a b : Int8) : (clampadd a b).toInt = min (a.toInt + b.toInt) 100 := by refute
-- error: this law is false: a = 1, b = 127
-- clampadd(Int8(1), Int8(127)) = -128
```

[docs/laws.md](docs/laws.md) explains how to state and prove laws, for people and for agents. [tests/import/Laws.lean](tests/import/Laws.lean) has twenty worked examples.

### Setting up a project

You need [elan](https://github.com/leanprover/elan) for Lean and [juliaup](https://github.com/JuliaLang/juliaup) for Julia 1.13.3 (`juliaup add 1.13.3`). Set the environment variable `JULIA` to use a Julia 1.13.3 other than `julia +1.13.3`.

The project has a file `lean-toolchain` with the line `leanprover/lean4:v4.34.1`, and this `lakefile.toml`:

```toml
name = "myproject"
defaultTargets = ["Laws"]

[[require]]
name = "julia2lean"
git = "https://github.com/MilesCranmer/julia2lean"

[[input_file]]
name = "mycode.jl"

[[lean_lib]]
name = "Laws"
needs = ["mycode.jl"]
```

With `[[input_file]]` and `needs`, `lake build` checks `Laws.lean` again whenever `mycode.jl` changes. Both paths must name the same file. `import_julia` resolves its path relative to the Lean file, and Lake resolves its path relative to the project root. Import the file itself, not a symbolic link. Put `import_julia` right after the Lean imports.

`import_julia` checks these dependencies in `lakefile.toml`. For `lakefile.lean`, declare the file with `input_file` and list that target in the library's `needs`. Then put `set_option julia.checkLakefile false` before `import_julia` to confirm both declarations. Without them, Lake can reuse proofs after the Julia code changes.

The first import of a file takes from half a minute to several minutes, and about 1 GB of memory for each method imported at the same time. After that the result is reused until the Julia file or julia2lean changes.

### What can be imported

Methods defined in the named file whose arguments are `Int8` to `Int64`, `UInt8` to `UInt64` or `Bool`, and that return one of these. They can use branches, `while` and `for` loops, exceptions, small arrays, tuples and structs, and other methods, including those of Base. Not yet: floating point, arrays of unknown length, recursion, keyword arguments, mutable global state, and files that `include` others or use packages outside the standard library.

The file must load without reading outside state, such as `ENV` or another file. [The guide](docs/laws.md) describes the checks. A name already used by Lean or an earlier import stops the command. Rename the Julia function and update its callers. Other unsupported methods get a warning with the reason. If no methods can be imported, the command fails.

`import_julia` gives up on a method after 300 seconds; `set_option julia.timeLimit 900` before it raises the limit.

## Status

- All 12,094 recorded calls into Julia code, across nine example sets, replay in Lean without a disagreement. Four of them agree under a choice Julia leaves open, such as the contents of uninitialized memory.
- 17,610 of the 18,376 Base and Core methods with source (95.8%) use only operations the runtime models. The functions they call may still reach an operation it does not. Such a call ends in a named gap, never in a guessed result.
- Concrete calls can be checked in Lean's kernel. `import_julia` proves for every input what integer and Boolean methods do.
- Tasks, threads, I/O, GMP and MPFR are not modelled.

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

Generating all nine example sets takes a minute or two, and the Lean build of all of them is large: use a machine with many cores, and set `LEAN_NUM_THREADS` (default 4). `scripts/kernel-checks.sh` needs only the set `canaries`, and the full build needs `canaries` and `collections`, which `Checks/` imports. The generated files are data for the runtime and are not meant to be read.

The results above are for files generated on an ARM Mac. On an AMD x86-64 machine, 11,352 of the 12,094 calls agree. Another 730 end in a named gap, because the runtime has no default there for whether a multiply and an add are fused. The last 12 disagree, which fails the build: each is an `unsafe_trunc` of a number outside the integer type's range, where Julia documents the result as arbitrary.

## Related

[julia-in-lean](https://github.com/MilesCranmer/julia-in-lean) holds Lean models of Julia Base written by language models, with properties proved or refuted about them.

## License

Apache-2.0. Generated files contain code derived from Julia, and `Julia2Lean/Runtime/UnicodeData.lean` contains tables derived from utf8proc; their licenses are in `licenses/`.
