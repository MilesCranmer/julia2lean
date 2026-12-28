# julia2lean

julia2lean translates Julia code into Lean 4 so that the Lean copy behaves like Julia, bugs included. It starts from Julia's lowered IR, the form Julia's own interpreter executes, and runs that data in a small-step machine written in Lean. [DESIGN.md](DESIGN.md) explains the choices and the limits.

This is a research prototype for Julia 1.13.3.

## Status

- All 12,094 recorded calls into Julia code, across nine example sets, replay in Lean without a disagreement. Four of them agree under a choice Julia leaves open, such as the contents of uninitialized memory.
- 17,610 of the 18,376 Base and Core methods with source (95.8%) use only operations the runtime models. The functions they call may still reach an operation it does not. Such a call ends in a named gap, never in a guessed result.
- Concrete calls can be checked in Lean's kernel. Proving general properties of translated code needs a lemma library that does not exist yet.
- Tasks, threads, I/O, GMP and MPFR are not modelled.

## Layout

| Path | Contents |
|---|---|
| `translator/` | Julia scripts that export lowered IR, types and method tables |
| `Julia2Lean/` | The hand-written Lean runtime |
| `examples/` | Input scripts, one per example set |
| `Checks/` | Unit checks and kernel checks |
| `Gen/`, `Replays/` | Generated Lean files, not tracked in git |

## Usage

You need [elan](https://github.com/leanprover/elan) for Lean and [juliaup](https://github.com/JuliaLang/juliaup) for Julia 1.13.3:

```bash
juliaup add 1.13.3
scripts/generate.sh
set -o pipefail   # so a failed build is not hidden by the summary
scripts/build.sh build 2>&1 | scripts/replay-summary.sh
scripts/kernel-checks.sh
```

Generating all nine example sets takes a minute or two. Name a set to generate only that one: `scripts/generate.sh canaries` takes a few seconds and is all that `scripts/kernel-checks.sh` needs. The full build needs `canaries` and `collections`, which `Checks/` imports.

The Lean build of all nine sets is large: use a machine with many cores, and set `LEAN_NUM_THREADS` (default 4).

The generated files are data for the runtime and are not meant to be read. A method that returns the constant 1023, for example, becomes:

```lean
def body743 : CodeInfo := { code := (.node (some (.ret (.lit (.bits ty3 64 (BitVec.ofNat 64 1023))))) .empty .empty), inbounds := #[false], slotNames := #[179, 224], propagateInbounds := false }
```

The results above are for files generated on an ARM Mac. Files generated on another architecture differ. On an AMD x86-64 machine, 11,352 of the 12,094 calls agree. Another 730 end in a named gap, because the runtime has no default there for whether a multiply and an add are fused. The last 12 disagree, which fails the build: each is an `unsafe_trunc` of a number outside the integer type's range, where Julia documents the result as arbitrary.

## Related

[julia-in-lean](https://github.com/MilesCranmer/julia-in-lean) holds Lean models of Julia Base written by language models, with properties proved or refuted about them.

## License

Apache-2.0. Generated files contain code derived from Julia, and `Julia2Lean/Runtime/UnicodeData.lean` contains tables derived from utf8proc; their licenses are in `licenses/`.
