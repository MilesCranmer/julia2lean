# julia2lean: design

julia2lean translates Julia code into Lean 4 so that the Lean copy behaves like Julia for every input, bugs included. It starts from Julia's lowered IR, the form Julia's own interpreter executes, after parsing, macro expansion and lowering but before type inference. The translator only re-encodes data that Julia itself produced (lowered code, method signatures, type declarations, the specificity order of methods). All of Julia's semantics lives in one hand-written Lean runtime: a small-step machine for about twenty IR statement forms, the builtins and intrinsics, dispatch, and a heap. Nothing in the runtime knows which method it is running, so it cannot simplify one method's arithmetic or drop one method's branch.

## 1. Prior art

**LLVM to Lean.** Translators exist only for small fragments; no tool translates whole LLVM modules into Lean that Lean can run.

- [Lean-MLIR](https://github.com/opencompl/lean-mlir) (Lean 4, active): an SSA framework with an LLVM dialect covering integer arithmetic, shifts, comparisons and select, used to prove peephole rewrites. No floats, memory or calls, and division by zero is modelled as poison rather than undefined behaviour.
- [Trivet](https://arxiv.org/html/2609.19583v1) (Lean 4, preprint, September 2026) extends Lean-MLIR to translate restricted LLVM functions (integers, simple loops) for translation validation. It excludes memory and floating point.
- [AliveInLean](https://github.com/microsoft/AliveInLean) (Lean 3, archived) checks LLVM peephole optimizations.
- Outside Lean: [Vellvm](https://github.com/vellvm/vellvm) (Rocq) is the most complete executable LLVM semantics, [K-LLVM](https://github.com/kframework/llvm-semantics) targets LLVM 6, [Alive2](https://github.com/AliveToolkit/alive2) checks refinement with SMT.

These are useful later for one job: checking Julia's compiled code against the lowered-IR semantics (section 3.7). They cannot be the entry point, for the reasons in section 2.

**Formal models of Julia.** Each covers one piece; none executes Base.

- [Julia subtyping: a rational reconstruction](https://fzn.fr/projects/lambdajulia/) (OOPSLA 2018) reimplements `jl_subtype` in Julia and validated it on traces of real subtype queries. Its query corpus is a ready test set for our subtyping rules.
- [World age in Julia](https://julbinb.github.io/projects/juliette) (OOPSLA 2020): the Juliette calculus in Redex models dispatch, method redefinition and world age over a small built-in type universe; it does not model Julia's specificity rules.
- [Type stability in Julia](https://julbinb.github.io/projects/jules) (OOPSLA 2021), [decidable subtyping](https://julbinb.github.io/projects/julia-sub) (Belyakova, PLDI 2024) and [MiniJl](https://julbinb.github.io/projects/minijl) (Rocq, nominal subtyping only).
- [Julia: dynamism and performance reconciled by design](https://janvitek.org/pubs/oopsla18b.pdf) (OOPSLA 2018) states that specificity has no formal definition. We therefore take the specificity relation from Julia itself instead of reimplementing it (section 3.3).

**Julia translators.**

- A [Julia-to-Lean translator](https://git.ista.ac.at/itylevna/julia-lean-translator-v2) (ISTA, last commit September 2026) parses surface syntax with JuliaSyntax and emits Lean for a handful of example functions. It maps Julia `Int` to Lean's unbounded `Int`, so overflow is not modelled, and `div(a, b)` to Lean's `/`, which rounds differently for negative operands (`(-7 : Int) / 2 = -4` in Lean, `div(-7, 2) == -3` in Julia).
- [JuliaInterpreter.jl](https://juliadebug.github.io/JuliaInterpreter.jl/stable/dev_reference/) interprets the same lowered IR we translate. It delegates builtins, intrinsics and `ccall` to the running Julia, so it is a structural guide and an oracle, not an independent semantics.
- Everything else starts from typed or LLVM IR (GPUCompiler, StaticCompiler, WebAssemblyCompiler, Charlotte) or transforms IR inside Julia (IRTools, Cassette, JET). [JuliaLowering.jl](https://github.com/JuliaLang/JuliaLowering.jl) is an experimental reimplementation of lowering in Julia.

**Translators for other languages.** [Aeneas](https://arxiv.org/html/2206.07185) translates Rust's MIR, the compiler's own mid-level IR after macro expansion and type checking, into Lean, because MIR has "fewer, simpler rules" than surface Rust. [hax](https://hax.cryspen.com/dev/architecture/) and [rocq-of-rust](https://formal.land/docs/tools/rocq-of-rust/introduction) make the same choice one step earlier (THIR). [λJS](https://github.com/brownplt/LambdaJS) and [λπ](https://github.com/brownplt/lambda-py) desugar a dynamic language into a small core and give the core an executable semantics. julia2lean follows this pattern: take the compiler's own desugared form, and write the semantics once for its small core.

**Floating point in Lean.** Since Lean 4.33 ([release notes](https://lean-lang.org/doc/reference/latest/releases/v4.33.0/)), core `Float` and `Float32` arithmetic is backed by a logical model that the kernel can evaluate; we checked that `example : ((0.1 : Float) + 0.2).toBits = 0x3FD3333333333334 := by decide` succeeds on v4.34.1. Lean canonicalizes NaN payloads (`(Float.ofBits 0x7FF8000000000001).toBits` evaluates to `0x7FF8000000000000`), while Julia keeps them, so the runtime stores all values as bit patterns and applies NaN rules itself. [FloatLib](https://github.com/lean-dojo/FloatLib) and [FloatSpec](https://github.com/Beneficial-AI-Foundation/FloatSpec) are candidates for Float16 and fused multiply-add.

## 2. Which representation of Julia to translate

| Representation | One translation per | Dispatch and world age | Who desugars | Compiler choices baked in |
|---|---|---|---|---|
| Surface syntax (JuliaSyntax) | method | kept | we would reimplement macro expansion and lowering | none |
| **Lowered IR** (`code_lowered`) | **method** | **kept** | **Julia** | **none** |
| Typed IR (`code_typed`) | specialization (method + argument types) | resolved where inference could | Julia | inference, constant propagation; inlining if optimized |
| LLVM IR | specialization | resolved, inlined away | Julia | all of the above, plus LLVM passes |

Measured on `hash(x::Real, h::UInt64)` (`base/hashing.jl:200`, Julia 1.13.3), the method behind JuliaLang/julia#63269:

- Lowered IR: one body of 206 statements, with 60 calls, each dispatched at run time on the values it receives. It is valid for every `Real` type, including ones defined after Base.
- Typed and optimized IR exists separately for each argument type: 544 statements for a user type `CanaryFrac` with `Int64` fields, 561 for the same type with `Int32` fields. Inference and inlining replaced the generic calls by intrinsics; the user's `decompose` method was inlined and no longer appears.
- LLVM IR: 322 and 292 lines for those two specializations, again with `decompose` gone. There is no LLVM IR for the generic method at all.

So typed and LLVM IR exist only after someone chooses argument types. Choosing them is choosing test inputs one level up, which is how the hand-written copies lost Float16, Float32 and rarely used type paths. The steps before LLVM matter for three concrete reasons: (1) generic methods and run-time dispatch exist only before specialization; (2) dispatch, world age and the method table are themselves sources of bugs; (3) LLVM IR fixes choices the language leaves open, such as whether a bounds check runs (section 3.7).

Surface syntax is the wrong level for the opposite reason: the lowered form is already Julia's own reading of the source. `num, pow, den = decompose(x)` becomes calls to `Base.indexed_iterate`; keyword arguments, closures, `do` blocks, `@inbounds`, `@eval` loops and destructuring all become ordinary calls and statements. Translating surface syntax would mean writing our own lowering, and the Lean copy would then model our lowering instead of Julia's, losing exactly the lowering bugs we want to keep.

Lowered IR is small. Across all 18,463 methods of Base and Core in Julia 1.13.3 (485,692 statements), lowered bodies use 8 kinds of statement node besides literal constants, 17 expression heads, 36 of Julia's 69 builtins, 84 of its 92 intrinsics, and 951 `ccall` sites naming 737 C functions. Only 20 methods are `@generated` and 67 have no stored source.

**Decision: translate lowered IR**, obtained with `Base.uncompressed_ir(method)` from the Julia build being modelled: Julia 1.13.3, the one version this project models. The translator runs inside that Julia and refuses to run under any other; nothing is parsed from source files.

## 3. How the translation models Julia

```mermaid
flowchart LR
  J["Julia session<br/>Base + user code"] --> T["translator/translate.jl<br/>serializes Julia's data"]
  T --> G["Gen/&lt;World&gt;/*.lean<br/>lowered IR, signatures, types, constants"]
  R["Julia2Lean/Runtime<br/>machine, dispatch, builtins, intrinsics, heap"] --> E["Lean: #eval, decide, proofs"]
  G --> E
```

**Deep embedding.** Generated files contain data of the types in `Julia2Lean/Syntax.lean`: each method's `CodeInfo` statement by statement, its signature, its world range, and the methods it is more specific than; each type name's parameters, supertype, kind and fields; constant globals; and a list of calls that real Julia ran with their recorded results. The runtime (`Julia2Lean/Runtime/`) executes that data. We chose this over generating one Lean function per Julia method (a shallow embedding) because it keeps the translator a serializer with no semantic decisions, and puts every semantic rule in one place where it can be audited against Julia's C sources. Proof ergonomics are recovered later by deriving shallow functions from the deep semantics with machine-checked equivalence proofs (section 3.10). Every table indexed by an id (type names, methods, globals, symbols, a method's statements, a frame's SSA values and slots) is an `IdMap` (`Julia2Lean/IdMap.lean`), a binary trie on the id's bits: Lean's kernel looks up an id in about log₂ steps, where an `Array` or `List` takes one step per element skipped, and those walks alone exhausted memory in kernel checks.

**Execution.** A small-step machine with an explicit stack of frames (method, program counter, SSA values, slots, static parameters, exception handlers), a heap, and an exception stack. `run fuel state` applies `step` at most `fuel` times. A call ends in one of five outcomes: Julia returned a value; Julia threw an exception value; `ub` (the program reached undefined behaviour, so Julia guarantees nothing); `gap` (the model is incomplete here: an untranslated method body, a C function without a model, an unsupported IR form); or out of fuel. A gap or ub is never reported as a Julia result. Lean evaluates calls with `#eval`, using compiled code. Everything is also structurally recursive, so Lean's kernel can evaluate a call itself, which is what julia-lean needs to check a concrete refutation. `decide` does that in one kernel check, and the kernel keeps every intermediate term until the check ends, so memory grows with the call's length. `kernel_replay` (`Checks/Checkpoint.lean`) proves the same statement in pieces: compiled code proposes the machine state every few steps, the kernel runs each piece from the proposed start and checks that it ends at the proposed state, and a lemma about `run` (`run (a + b) s = run b (run a s)`) chains the pieces. Each piece is a separate declaration, so the kernel frees its memory before the next; only the kernel's results are trusted.

### 3.1 Values, memory and aliasing

A value is a primitive instance (its type and a bit vector of its width, so `Int64` and `UInt64` share `add_int` exactly as in Julia), an immutable struct (type and fields; tuples, `Complex`, function singletons, `nothing`), a heap reference, a type, a `TypeVar`, a `Symbol`, a string literal (bytes), a `SimpleVector`, a builtin, a module, or a `TypeName` (the name a family of types such as `Rational{T}` shares, with the fields Julia stores for it: `ismutable` and `pointer_from_objref` read its `flags`). Mutable structs, `Core.Box` (captured variables) and `Memory` live in the heap and are compared by address, so two names for one array alias exactly as in Julia (the hand-written copy of JuliaLang/julia#39385 used arrays that could not alias). `Array` is a mutable struct holding a `MemoryRef` and a size tuple, as in Julia 1.11 and later. `memoryrefnew(ref, i, false)` with an out-of-range index, which is what `@inbounds` produces once bounds checks are removed, is `ub`. A `Memory` stores its elements as Julia lays them out (`Julia2Lean/Runtime/Memory.lean`, following `src/genericmemory.c`): isbits elements as little-endian bytes at the offsets of their type's exported layout, boxed elements as reference slots, isbits unions with a selector byte. `Ptr` arithmetic, `pointerref`/`pointerset` (behind `unsafe_load` and `unsafe_store!`), `memmove` and `memcmp` act on those bytes. Memory Julia leaves uninitialized reads as a configuration choice. Strings built at run time (`jl_alloc_string`, `jl_pchar_to_string`) are heap objects with a length word, bytes and a NUL byte, as in `src/array.c`; `jl_string_to_genericmemory` gives a `Memory{UInt8}` that shares the string's bytes, and `jl_genericmemory_to_string` hands that string back shortened in place, so writes through the memory afterwards change the string, as they do in Julia. `===` and the comparison with Julia's recorded results read strings by content, as `jl_egal` does. A string literal's bytes get a read-only address on first use, shared by equal literals; this is the one place where the model's addresses can compare equal for two Julia objects that would have distinct ones. Mutable objects reachable from constant globals (`Base._dec_d100`, a `Dict` in a global) are exported with their identity as the world's starting heap, taken before the recorded calls run, and every call starts from it. Each exported binding also records whether it was defined in the session, with and without following imports (`jl_boundp`), which `isdefined` and `isdefinedglobal` read; global writes (`setglobal!`) are still a gap, so no replayed call can change that. A mutable literal in lowered code (a quoted `Expr`) is one Julia object that every evaluation of the statement returns, so it joins the same heap; `Expr(:copyast, x)` deep-copies it as `jl_copy_ast` does, and `Core._expr` allocates an `Expr` and its `Vector{Any}` as `jl_exprn` does.

Julia's binding objects (`Core.Binding` and its chain of `Core.BindingPartition`s, `src/module.c`), which code such as `Base.show_type_name` reads through `jl_get_module_binding` and `jl_get_binding_partition`, are created lazily. The translator exports each binding's partitions (world range, kind and restriction), and the runtime builds the objects when code first asks for one, so each binding has one object per run. The export shows the session after the translator's own lookups and the recorded calls, and both resolve bindings deterministically, so a replay can differ from Julia only where code asks whether a binding object or its partitions already exist. Resolving an implicit import, which Julia does when no partition covers the current world, is a gap.

### 3.2 Machine arithmetic

Integer intrinsics operate on bit vectors of the type's width and follow `src/runtime_intrinsics.c`: `add_int`, `sub_int`, `mul_int` and `neg_int` wrap; `checked_*` return a value and an overflow flag; `sdiv_int` by zero, or `typemin ÷ -1`, is `ub` because LLVM leaves it undefined, while `checked_sdiv_int` throws `DivideError` as Julia does. This is the rule that keeps JuliaLang/julia#63269 (`-typemin(Int64)` wraps inside `hash`) and #53435 (`abs2` of a `Complex{Int8}` wraps inside `//`). Floats use Lean's kernel-evaluable IEEE model on bit patterns, with NaN handling written out explicitly: an input NaN propagates quieted, and an invalid operation produces the target's default NaN (`0x7FF8000000000000` on aarch64, `0xFFF8000000000000` on x86_64), chosen by the architecture the translator recorded. BigInt and BigFloat call GMP and MPFR through `ccall`; GMP's operations are exact integer arithmetic, so a model with Lean's `Int` is faithful for them, unlike for `Int64`.

### 3.3 Dispatch and subtyping

Every call to a non-builtin value is dispatched the way `jl_apply_generic` does it (`src/gf.c`, `_gf_invoke_lookup` calling `ml_matches` with `lim = 1`): among the methods visible in the current world whose signature matches the argument values, choose the one that is more specific than every other match; no match, or no unique most specific match, throws `MethodError`. The runtime implements matching (`isa` of concrete values against a signature, including type variables with bounds, `Type{T}` arguments, `Vararg`, unions, existential parameters such as `Complex{<:Integer}`, and the diagonal rule) and computes static parameters from it, including variables bound only through another variable's bound (`E` in `eltype(::Type{<:AbstractArray{E}}) where E`). Invariant equality between two quantified types, as in dispatch on `Type{Array}`, is decided in two cases and is a gap otherwise: the types are equal up to renaming of their variables, with enclosing variables bound to make them so; or one of them leaves a parameter free that the other fixes, so they are never equal. Matching uses only the arguments' dispatch types, computed once per call. Before the full subtype test, a cheap test rules a method out when its arity does not fit or when a fixed parameter names a DataType that is not on the argument's supertype chain, the same idea as Julia's method-table index (`src/typemap.c`). Such a method cannot match in Julia: the full test would say no, or would stop earlier at a gap on another argument. In the kernel, this test cuts the time of a dispatch over the 272 `iterate` methods by a third and its memory by a quarter. The specificity relation is not reimplemented: the translator records, for every pair of methods whose signatures intersect, Julia's own `Base.morespecific` answer. The method table is exported complete for every function the translated code can call, so dispatch never picks a wrong method because a method was left out; methods whose bodies were not translated are marked, and calling one is a gap. The `<:` builtin and `apply_type` (type construction and union normalization, `src/jltypes.c`) are implemented for the fragment needed and report a gap elsewhere. Release builds of Julia answer `<:` and `==` on types from the fast paths `jl_obvious_subtype` and `obviously_unequal` (`src/subtype.c`) when these are conclusive, and run the full relation only otherwise; debug builds assert that the two agree. The runtime does not model these fast paths yet: it gives the full relation's answer, so a case where a fast path disagrees with the full relation would show up as a replay disagreement instead of being reproduced. Porting them (about 400 lines of C, plus the `has_concrete_subtype` and `maybe_subtype_of_cache` flags they read) is planned. Our subtyping rules will be checked against `jl_subtype` on the query corpus from the LambdaJulia paper and on random types.

The translator indexes a callee type variable by its upper bound. A method on an abstract type also belongs to each exported concrete subtype's table. Calls to type objects consult both the constructor table for that type name and a shared table that includes methods on `UnionAll` and `DataType`. Before export, the translator asks Julia for matching methods with arbitrary arguments and no limit (`Base._methods_by_ftype`). If the table lacks a competitor, translation stops and names the missing method.

Body discovery follows at most 1,024 specializations of each method and at most 32 on any one call path. The world's `SUMMARY.md` lists the methods that reached either limit. The translator keeps the ordinary body and the dispatch entries it has already found. A call that needs an undiscovered body or generated specialization stops with a gap.

### 3.4 Builtins and intrinsics

These are Julia's primitive operations, the trusted base of the model. Each is written once in Lean from its C definition (`src/builtins.c`, `src/runtime_intrinsics.c`, `src/intrinsics.cpp`, `src/datatype.c`), cites it, and throws the same exception types (`TypeError` from `typeassert`, `FieldError` from `getfield`, `UndefVarError` for unassigned locals, `TypeError` for a non-`Bool` condition). A builtin without a model is a gap that names it. Because the set is fixed and small, each one can be tested exhaustively on 8-bit types and randomly on wider ones, against Julia.

### 3.5 Exceptions

`throw` produces an exception value; `EnterNode`, `leave`, `pop_exception` and `the_exception` follow `src/interpreter.c`, unwinding handler stacks across frames and keeping Julia's exception stack. Exceptions are real Julia values built from the exported type table, so `catch e; e isa DivideError` works on translated code.

### 3.6 World age

Every method carries the world range in which it is visible; a call runs in the world recorded when the translator ran, and dispatch ignores methods outside it. `invokelatest`, `invoke_in_world` and `Base.@world` will change the current world as Julia's `ct->world_age` does. Defining methods or evaluating code while the program runs (`eval`, `include`) is out of scope for now; the table is a snapshot, with each entry's world range kept so that later snapshots can extend it.

### 3.7 Behaviour that depends on how Julia compiles

Julia lets the compiler choose some behaviour that the lowered code leaves open. A replay can select one allowed result. A law that depends on that choice need not hold for compiled Julia.

- **Bounds checks.** `@inbounds` sets a flag on the statements it covers; a callee's `@boundscheck` block is skipped only if the compiler inlines that callee into a flagged statement. The model evaluates `Expr(:boundscheck)` through a configuration choice (one flag per run in the prototype, a per-call-site choice later), `true` by default (the interpreter's and `--check-bounds=yes` behaviour); julia-lean's memory-safety properties would quantify over the choice and require no `ub`.
- **`muladd`** rounds once (as `fma`) or twice, decided for each compiled call site: LLVM fuses a multiply and an add only when nothing else uses the product, so Julia 1.13.3's `Base.Math.pow_body` fuses two of its three `muladd`s and leaves the third, whose `x*y` is also computed for the other branch of an `ifelse`, unfused. The model takes the decision from a choice function of the call's frame stack; the default for an AArch64 world fuses every site, and an x86 world has no default because fusion there also depends on the CPU's features.
- **`@simd` loops.** Julia can reorder a floating-point reduction and round it differently. Replay chooses sequential execution, treating the `:loopinfo` marker as a no-op. For `import_julia`, the translator checks each reached specialization of a method with `@simd` after Julia has inlined calls. It refuses the import unless it can rule out floating-point arithmetic in that specialization. This includes `sum` on floating-point arrays, which can reach a loop in `Base.mapreduce_impl` at 16 elements. To specify the order, accumulate the terms in a plain `for` loop without `@simd`.
- **NaN results.** LLVM leaves the sign and payload of a NaN produced by arithmetic unspecified, and its optimizations change them: `(-r)/z` compiles to `-(r/z)`, so `atanh(complex(floatmax(), NaN))` has a negative real NaN in compiled Julia and a positive one on the instruction sequence the lowered code describes. The model takes them from a choice function (`Config.nanChoice`); the default is the target instruction's result. Only `neg`, `abs` and `copysign` are exact.
- **Object addresses.** Julia hashes a newly allocated mutable struct by its address (`src/builtins.c:jl_object_id__cold`). Two runs can therefore iterate over the same `Set` in different orders. By default, `objectid` on such an object or a conversion that exposes a model address as a number stops with a gap. This also prevents `import_julia` from proving a result that depends on an invented address. `Config.addressChoice` selects a layout for a replay. The replay tries eight layouts and reports `agree` if all eight match Julia, `choice` if some match, and a gap if none match. Agreement on the samples does not establish independence of the layout.
- Fast-math intrinsics: not modelled yet (a gap).
- **Inferred element types.** `Base.promote_op`, `collect` over a generator and broadcasting ask `Compiler.return_type(f, Tuple{T...})` for the type inference gives a call, and compiled code folds that question at compile time. The model does not run inference: the translator records Julia's answer for every signature an inferred body asks about with `f`'s type and the tuple type known, and the runtime returns it; any other signature is a gap. Bugs in inference that change such element types are therefore inherited from the recorded Julia, not found.
- **Out-of-range float-to-integer conversion.** For 8- to 64-bit integers, `unsafe_trunc` uses `fptosi` or `fptoui`. If the truncated value does not fit, or the input is infinite or NaN, Julia freezes LLVM's poison result into arbitrary bits (`src/intrinsics.cpp`, `generic_cast`). Replay takes those bits from `Config.floatToIntChoice` or the model's default for the recorded architecture. `import_julia` refuses conversions whose result might depend on those bits. It recognises range checks and some cases where code discards an eagerly computed result, as Base does when comparing `Float64` and `Int64` at `2^63`. A guard in another method can be too far away for this check. Use `trunc(Int, x)` to throw `InexactError` outside the range, or guard `unsafe_trunc(Int, x)` with `-0x1p63 <= x < 0x1p63` for a 64-bit `Int`.

Bugs in Julia's compiler, where compiled code disagrees with the lowered semantics, are not captured by translating lowered IR. The replays already found one in Julia 1.13.3 (and nightly 1.15.0-DEV.307): inference folds `isdefinedglobal(Main, :sum, false)` to `true`, while the builtin it stands for, `jl_boundp(Main, :sum, 0)`, returns `false`. Main's `sum` is an implicit constant import (`PARTITION_KIND_IMPLICIT_CONST`), which `jl_bkind_is_some_import` counts as an import and inference's `is_some_binding_imported` does not (`abstract_eval_isdefinedglobal`), so `f() = isdefinedglobal(Main, :sum, false)` returns `true` and `g(m, s) = isdefinedglobal(m, s, false)` returns `false` for the same binding. The model follows the builtin. The planned extension translates `code_typed` output for chosen specializations into the same runtime (it uses the same statement forms plus `invoke` and `phi` nodes) and checks equivalence with the lowered version, a translation validation of inference and the optimizer. LLVM-level validation could later reuse Lean-MLIR and Trivet.

### 3.8 Foreign calls and the C runtime

A `ccall` runs C code, so the model needs a Lean model of each C function called: about 50 runtime functions for strings, memory and hashing (`jl_alloc_string`, `memcmp`, `memhash`, `jl_object_id`, ...), GMP and MPFR for big numbers, and libuv for I/O. Until a function has a model, calling it is a gap that names it. The runtime passes each model the call's declared return type, with the method's static parameters substituted. Models exist for `memmove`, `memcpy`, `memset`, `memcmp`, `jl_genericmemory_copyto`, `jl_stored_inline`, and the string functions `jl_alloc_string`, `jl_pchar_to_string`, `jl_string_ptr`, `jl_string_to_genericmemory` and `jl_genericmemory_to_string`. julia-lean's `CRuntime` models are a starting point. For C code, translating LLVM IR is a reasonable source, since C has no dispatch layer above LLVM; this is where LLVM-to-Lean work could be reused.

The identity-set models (`jl_idset_peek_bp`, `jl_idset_put_key`, `jl_idset_put_idx`, `jl_idset_pop`) keep Julia's boxed key memory and integer index table, including probe limits, tombstones, compaction and index-width promotion. Identity hashes of exported Symbols, DataTypes and TypeNames come from Julia's runtime data. A zero-size immutable uses the complement of its type hash. Fresh mutable structs use the address choice in section 3.7. Hashing another kind of key, or a type whose hash was not exported, is a gap.

`Base.JLOptions()` contains pointers into the Julia process. The translator preserves nulls and equality between these pointers. Their numeric values and the objects they point to are unavailable, so reading a string such as `unsafe_string(Base.JLOptions().cpu_target)` stops with a gap. A replay that reaches `ub` fails the build and the replay summary.

`jl_crc32c` uses the byte recurrence in `src/crc32c.c`, including continuation from an input checksum. `Checks.Crc32c` compares it with Julia's hardware and software implementations across seeds, buffer offsets and lengths around word and parallel-block boundaries; translated calls cover strings, byte arrays, tuples and UInt128 values.

### 3.9 Nontermination

Fuel bounds the number of machine steps. A property is stated for every fuel at which the call finishes, and termination is proved by exhibiting enough fuel.

### 3.10 What proofs see

A Julia call is `J2L.callIn world fuel f args`, returning an outcome. The translator can also emit typed wrappers per entry signature (for example a function of `BitVec 64` arguments for `hash(::Int64)`), so that julia-lean statements quantify over Lean types rather than raw values. Refutations of concrete counterexamples are kernel evaluation (`decide`). Proving universal properties needs symbolic execution through the machine; the plan is a lemma library (cached dispatch results per argument-type tuple, step lemmas per statement form) and, if needed, shallow Lean functions generated from the deep semantics together with proofs that they agree with it, so that provers work with readable code while the deep semantics stays the reference.

`import_julia` (`Julia2Lean/Import/`) goes further for methods on machine integers and Booleans: it derives a readable Lean function from the machine and proves that the two agree for every argument.

1. An untrusted program runs the machine on unknown arguments. In `.bits ty 64 a` only `a` is unknown, so the kernel can evaluate one `step`, and each `run 1 s = s'` becomes a theorem checked by evaluation (`Execute.lean`). Dispatch depends only on types and is proved once for each combination.
2. Where evaluation depends on a comparison of unknowns, the program follows both ways. At a loop head it replaces the values that change by variables, describes one pass, and applies one theorem, `Does.loop`, which also covers loops that never end (`Does.lean`). That theorem needs the fact that leftover SSA values never change what the machine does (`Ssa.lean`).
3. The result is rewritten on `Int64`, `Bool` and the like, with proof (`Readable.lean`, `Function.lean`). `f.agrees` states it for `callIn` (`Agrees` in `Result.lean`).
4. The theorem is about the exported world. To catch a wrong export or a wrong runtime rule, the command also compares `f` with what real Julia returned on sample inputs, and imports nothing if one differs.

Lean allows imports only at the top of a file. The command therefore compiles generated modules into the project's build folder and replaces the environment of the file by one that imports them too, which is why it must come before every declaration (`Command.lean`).

## 4. Out of scope for now

Tasks, thread interleavings, garbage-collection timing and finalizers, I/O and libuv, `llvmcall` and `@cfunction`, defining methods while the program runs, compiler and LLVM bugs (section 3.7), and exact error-message text produced by `show` (exceptions and their fields are modelled).

The translator runs generators in Julia for specializations it discovers. A missing specialization is a gap. Julia may use either branch of `if @generated`, while the interpreter looks up code by the actual dispatch types. The two branches must behave identically. Julia also forbids generators from reading or changing mutable global state: a generator run at export can see a different value from the one it saw at compilation. Neither violation is detected in general (Julia manual, `doc/src/manual/metaprogramming.md`).

A call runs on one task with no pending finalizers on entry and no garbage collection during the call. In Julia's release build (`src/gc-common.c`), disabling and enabling finalizers only increment and decrement an inhibition count. Both calls return `nothing`. The machine omits the count because no finalizer can run and any attempt to read the count (`jl_gc_get_finalizers_inhibited`) stops with a gap. The atomic load of `jl_gc_have_pending_finalizers` in `base/gcutils.jl` reads zero under this assumption. A non-atomic access to the flag is a gap. Atomic operations execute in program order. An uncontended spin lock can be acquired and released, but waiting for another task to release a lock stops with a gap.

## 5. Why the translation is faithful without anyone picking test inputs

The hand-written copies were unfaithful because a model decided each method's semantics separately, and it chose the common, bug-free reading: unbounded integers, exact division, arrays that cannot alias, the Float64 branch only. Three properties of this design remove that freedom.

1. **Julia produced every input to the translator.** Lowered code comes from Julia's own parser, macro expander and lowering; signatures, type declarations and specificity come from Julia's runtime. The translator re-encodes them without interpretation, so every statement of every translated method and every method of every called function is present. Something missing shows up as a gap, never as a different answer.
2. **The semantics is generic.** One machine executes every method. `neg_int` on a 64-bit value wraps whether it appears in `hash`, in `abs`, or in user code; arrays are heap objects everywhere; dispatch is Julia's rule over Julia's complete table everywhere. To drop a bug in one method, someone would have to edit a rule that every method shares, where the change would be visible and would break the checks below.
3. **The trusted part is small and checked rule by rule.** The trusted base is the runtime: about twenty statement forms, the builtins and intrinsics Base uses, matching, and the C-function models. Each rule cites its C source. Each will also be tested against Julia directly (intrinsics exhaustively on 8-bit types and randomly on wider ones, subtyping on a published query corpus); that is planned work. Every translated world already replays seeded-random calls that real Julia ran and recorded, and a call whose replayed outcome differs from Julia's fails the build, unless it agrees under a choice the runtime leaves open: the NaN sign and payload or one or two `muladd` sites unfused (section 3.7), or the contents of memory read before anything wrote it, which Julia leaves uninitialized (the call returns a value of Julia's type that changes when such bytes are `0xff` instead of zero). The replay tries these and reports the call as `choice` with the choice it needed. Gaps are reported by name. The translator splits each world's calls into parts of 25, one module each under `Replays/`, so Lake replays the parts in parallel; `scripts/replay-summary.sh` adds up their reports per world. These are tests of the translator and the runtime rules, not of any property: a property's counterexample comes from a refutation in Lean.

What remains unmodelled is listed by name, as gaps, choices (section 3.7), or out of scope (section 4).

## 6. Prototype

This section records the first prototype, built on 31 October 2026 for Julia 1.12.7 and a nightly build. The repository now models Julia 1.13.3 only, so it does not produce the two worlds measured here. `scripts/generate.sh` generates the current worlds under `Gen/`, each with a `SUMMARY.md`.

To check the generated worlds, run `scripts/build.sh build` (everything except the kernel checks) and `scripts/kernel-checks.sh` (the kernel checks).

| Part | Files | Lines |
|---|---|---:|
| Translator (Julia, Base only) | `translator/reachability.jl`, `serialize.jl`, `translate.jl` | 750 |
| Interface | `Julia2Lean/Syntax.lean`, `Julia2Lean/IdMap.lean` | 495 |
| Runtime (the trusted semantics) | `Julia2Lean/Runtime/*.lean` | 2,371 |
| Checks | `Checks/*.lean`, `Checks/Kernel/*.lean` | 667 |
| Input script | `examples/canaries.jl` | 45 |

**Input.** `examples/canaries.jl` contains the #63269 canary's user type `CanaryFrac` and its three methods verbatim, two small user functions (`trydiv`, with `try`/`catch`; `refbump`, with a mutable `Ref`), seven entry signatures, the four canary calls, and 2,000 further calls drawn from `Random.Xoshiro(20261031)`: `hash` and `isequal` on random fractions, `hash` on random integers, `//` on random `Int8` and `Complex{Int8}`, `gcd`, `trydiv` and `refbump`.

**Translation.** The translator ran unchanged under Julia 1.12.7 and the nightly (1.15.0-DEV.126):

| World | Julia | Bodies translated | Methods in dispatch tables | Type names | Generated Lean lines | Translation time |
|---|---|---:|---:|---:|---:|---:|
| `Gen/Canary112` | 1.12.7 | 198 | 2,688 | 550 | 11,768 | 7 s |
| `Gen/CanaryNightly` | 1.15.0-DEV.126 | 255 | 3,276 | 666 | 14,260 | 6 s |

The bodies are the methods Julia's inference reaches (its recorded edges, plus each call site that matches at most four methods) from the entry signatures and from every method instance the recorded calls reach through dynamic dispatch. `translator/observe.jl` finds those in a separate Julia process: it runs the calls once so they are compiled, then again under `Base.@trace_dispatch`, which prints each method instance a call dispatches to at run time; a separate process keeps the calls from changing the global state the translator exports. The trace misses a dispatch that Julia's per-call-site dispatch cache answers, and that cache depends on where compiled code sits in memory, so one run can miss instances; `observe.jl` therefore merges each run's instances into `examples/<name>.dispatches`, which the translator reads, so translation depends only on files in the repository and a body that is still missing is a gap in the replay. The dispatch tables are complete for every function those bodies call. Regenerating both worlds gives byte-identical files. The nightly world needed two new type forms, because the nightly represents `Type{T}` as a new native object (`TypeEq`, `base/boot.jl`) instead of a `DataType`; reading Julia's own runtime data per version is what exposed this.

**Results.** A clean `scripts/build.sh build` took 524 s with a peak of 601 MB; since then the build also compiles `Checks/Checkpoint.lean`, whose imports of Lean's elaborator raise the peak to 771 MB. It runs every check except the kernel checks:

- The four canary calls, evaluated by the translated code and compared with what real Julia returned:

  | Julia | Call | Lean result | Julia result |
  |---|---|---|---|
  | 1.12.7 | `isequal(x, 1)`, `x = CanaryFrac(typemin(Int64), typemin(Int64))` | `true` | `true` |
  | 1.12.7 | `hash(x)` | `0x0008b2a7ad65bc0c` | `0x0008b2a7ad65bc0c` |
  | 1.12.7 | `hash(1)` | `0x5bca7c69b794f8ce` | `0x5bca7c69b794f8ce` |
  | 1.12.7 | `Int8(8) // Complex{Int8}(0, 100)` | `0//1 - 50//1*im` | `0//1 - 50//1*im` |
  | nightly | `Int8(8) // Complex{Int8}(0, 100)` | `0//1 - 2//25*im` | `0//1 - 2//25*im` |

  So the translated `hash` keeps #63269 (equal values, different hashes, because `-typemin(Int64)` wraps), and the translated `//` keeps #53435 on 1.12.7 (`abs2` wraps in `Int8`) and loses it on the nightly, where Julia fixed it. Neither the translator nor the runtime mentions `hash`, `decompose`, `Rational`, `Complex` or `//`; a search of both directories for those names finds nothing.
- All 4,008 recorded calls (2,004 per world) agree with Julia: 0 disagreements, 0 gaps, 0 undefined behaviour, 0 out of fuel. Native replay takes 197 s and 202 s, about 100 ms per call. It took 94 s and 80 s before frames and tables became `IdMap`s, which compiled code cannot update in place as it does arrays; we accepted that cost because the kernel checks below need the `IdMap`s.
- 65 kernel-checked (`decide`) unit examples on small hand-built worlds pass, covering intrinsics, matching, `apply_type`, floats and field rules.

**Kernel checks.** julia-lean checks refutations in Lean's kernel, which does not use compiled code. `decide` on a whole canary call failed: with a 1.2 GB limit on resident memory, one dispatch over the 30 `isequal` methods already exceeded it. Counting what the kernel unfolds (`set_option diagnostics true`) found the costs, and each was fixed without changing what the runtime computes:

1. Lookups by id walked lists. Checking `world.methods.size` alone took 320 MB, because generated tables were joined with `++`. Ids now index `IdMap`s (section 3), and the translator emits tables as tries.
2. Each machine step fetched its statement and stored its SSA value by walking or rebuilding arrays as long as the method body. Frames now hold `IdMap`s.
3. `getfield(T, :flags)` searched the whole symbol table by name, more than 390 MB in one step. Symbols are now looked up by id.
4. Dispatch tested every method in a bucket; the cheap arity and supertype test (section 3.3) now rules methods out before the full test.
5. One `decide` keeps every intermediate term until it ends. `kernel_replay` checks a call in pieces of 10 machine steps instead (section 3).

After these changes, one dispatch over the 30 `isequal` methods takes about 0.4 s and 110 MB on top of the imported modules, and every canary call passes in the kernel under the same 1.2 GB limit:

| Julia | Call | Machine steps | Pieces | Time | Peak memory |
|---|---|---:|---:|---:|---:|
| 1.12.7 | `isequal(x, 1)` | 45 | 5 | 7 s | 909 MB |
| 1.12.7 | `hash(1)` | 4,629 | 463 | 115 s | 982 MB |
| 1.12.7 | `hash(x)` | 17,506 | 1,751 | 442 s | 979 MB |
| 1.12.7 | `Int8(8) // Complex{Int8}(0, 100)` | 25,596 | 2,560 | 771 s | 1,039 MB |
| nightly | `Int8(8) // Complex{Int8}(0, 100)` | 13,842 | 1,385 | 450 s | 1,001 MB |

Each row is one Lean process (`scripts/kernel-checks.sh`); about 700 MB of each peak is the imported modules, Lean's elaborator and the world. The kernel spends about 30 ms per machine step. Each check proves `checkLabel world calls label = true`, the statement the earlier `decide` checks stated, and uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). As a negative test, the kernel rejected a piece whose proposed end state was taken from the wrong piece.

## 7. Plan for covering Base

The steps are ordered by risk.

1. **Kernel checks at scale.** The canary criterion (the four canary checks pass in the kernel within julia-lean's 30-minute limit) is met (section 6), at about 30 ms of kernel time per machine step. Refutations in Base will involve longer calls. Next: check the pieces of one call in parallel (each piece is independent once its start state is proposed), use longer pieces where memory allows, and run the checks for whole-Base worlds.
2. **Runtime coverage.** In Julia 1.13.3, 17,610 of the 18,376 Base and Core methods with source (95.8%) use, in their own bodies, only IR forms, builtins, intrinsics and C functions the runtime models (their callees may still reach gaps); when this step started the share was 92% (Julia 1.12.7). Modelled in this step so far: `Memory`/`Array` builtins with byte-level storage, `invoke`, `invokelatest`, `invoke_in_world`, `applicable`, `_apply_iterate` over general iterables, keyword calls, `@generated` bodies per specialization, `Expr` construction and `copyast`, `isdefinedglobal`, `isconst` on modules, binding objects and their partitions, `Core.TypeName` values, TypeVars and `UnionAll`s created at run time, `Compiler.return_type` from recorded inference results, and the C functions behind strings, memory copies, string hashing, number parsing, Unicode properties, identifier characters, identity sets and CRC32C checksums. Of the 766 methods left, 690 are blocked only by C calls, spread over a long tail of distinct functions (the most common sole blockers are `jl_type_intersection_with_env`, `jl_eqtable_get` behind `IdDict`, and MPFR); the other 76 need a builtin, intrinsic or `@cfunction` not yet modelled, such as `setglobal!`, `cglobal`, the atomic field and pointer operations, fast-math intrinsics or `llvmcall`.
3. **Validation (alongside step 2).** Test every intrinsic exhaustively on 8-bit types and randomly on wider ones; test subtyping against `jl_subtype` on the LambdaJulia query corpus and random types; for each Base file, generate random arguments from method signatures and replay them as in the prototype. Gaps found here drive step 2.
4. **Whole-Base translation.** Translate all of Base in Julia 1.13.3 with complete tables. Extrapolating from the prototype, about 30 MB of Lean, with generated files arranged so Lake can build them in parallel.
5. **julia-lean integration (after step 1).** Generate typed wrappers per entry signature, and restate one Base file's julia-lean properties against the translated code.
6. **Later.** Translation validation of Julia's compiler (typed IR against lowered IR, section 3.7), tasks and threads, GMP and MPFR, I/O.

Steps 2 and 3 split cleanly by Base area.
