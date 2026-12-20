# KikkoScript Architecture

This document gives a bird's-eye map of the KikkoScript workspace, how code moves from source text to bytecode execution, where each subsystem lives, and the cross-cutting invariants every change must uphold.

## Crate Dependency Graph

The workspace has four crates and zero third-party normal, build, or proc-macro dependencies (`proptest` is dev-only):

```text
          kikkoscript-common  (#![no_std] + alloc, #![forbid(unsafe_code)])
              ^         ^
              |         |
   kikkoscript-derive   |   (optional `derive` feature; zero external deps)
              ^         |
              |         |
             kikkoscript      (#![no_std] + alloc, #![forbid(unsafe_code)])
                  ^
                  |
           kikkoscript-cli    (`kk` binary: run, check, repl, test, fmt, doc, lsp, build, debug-grammar, Umibudo deps)
```

| Crate | Role | `no_std` | Public Surface |
|---|---|---|---|
| `crates/kikkoscript-common` | Shared runtime values (`Data`, `KkStr`, `KkBytes`, `Closure`, `Rat`), static type IR (`Ty`, `Scheme`, `RecordConstraint`, `EffectRow`), portable Core `.kkb` v2 codec + verifier (`bytecode`, `lambda`, `opcode`), generative `effect` tags, `sha256`, `Source`/`Span`, zero-dep Unicode 17.0 (`unicode`: UAX #29 graphemes, UAX #15 NFC/NFD/NFKC/NFKD, `CaseFolding.txt` C+F), and the Raku S05 `regex`/`CompiledGrammar`/`IncrementalHighlighter` engine. | Yes (`--no-default-features`) | Flat crate-root re-exports plus seven domain modules (`bytecode`, `effect`, `lambda`, `opcode`, `regex`, `sha256`, `unicode`). |
| `crates/kikkoscript-derive` | Pure-Rust zero-dependency proc-macro crate providing `#[derive(Inject)]` and `#[derive(Effect)]` via `kikkoscript::__private` with `#[automatically_derived]`, shadowed-prelude hygiene, and `rustc` compile-fail UI tests. | Proc-macro host | `Inject`, `Effect`. |
| `crates/kikkoscript` | Multi-pass compiler, Hybrid-B + `HasFields` static type/effect checker, dictionary elaborator, bytecode VM (`Fiber`), capability-based `Host` sandbox, persistent `Session` REPL engine, `#![no_std]` `ii` and `json` codecs, formatter, docgen, doctest runner, and IDE `inspect` engine. | Yes (`--no-default-features`) | Curated root facade plus public domain modules (`common`, `docgen`, `doctest`, `format`, `host`, `host_term`, `ii`, `inspect`, `json`, `kernel`, `prelude`, `session`). Internal `compiler`, `construct`, and `vm` modules stay `pub(crate)`. |
| `crates/kikkoscript-cli` | Standalone `kk` developer CLI (runner, checker, REPL, test runner, formatter, doc generator, JSON-RPC 2.0 LSP server, `.kkb`/standalone `KKBEXEC2` executable builder, interactive grammar debugger, and Umibudo package manager). | `std` binary | CLI entrypoint (`main.rs` with private internal modules). |

## Compilation & Execution Pipeline

```text
Source (.kk)
   |
   v
1. Lexer           (compiler/lex.rs)          -> Spanned<Tokens>
2. Reader          (compiler/read.rs)         -> Spanned<TokenTree> (zero-copy token iterator, `end`/`do` punning)
3. Expander        (compiler/expand.rs)       -> Spanned<TokenTree> (hygienic macros, `<name>#mh` private helpers, quote/unquote)
4. Parser          (compiler/parse/*.rs)      -> Spanned<AST> (Pratt parser, `record`, `actions Name for Grammar`, `impl` equations)
5. Desugarer       (compiler/desugar.rs)      -> Spanned<CST> (lower sugar, pipes, groups, `HasFields`)
6. Hoister         (compiler/hoist.rs)        -> Spanned<SST> + Scope + HoistMeta (lexical capture resolution, private-by-default `mod`)
7. Unifier         (compiler/unify/*.rs)      -> InferredType + TraitPlan + TypedSideTable
                   (Hybrid B: Hindley-Milner + nominal `record` + unified `HasFields` + opt-in unions/intersections + Koka effects + Maranget exhaustiveness)
8. Elaborate       (compiler/elaborate.rs)    -> Spanned<SST> (dictionary passing, struct-variant ADT braces, boundary contracts, SmartMatch, `IsRecord` union guards)
9. Uncurry         (compiler/uncurry.rs)      -> Multi-argument closures (`CallN` / `TailCallSelfN`, including irrefutable `Tuple` & `Record` params)
10. Vaporize       (compiler/vaporize.rs)     -> MovePlan (cursor-indexed backward last-use analysis: `Move`, per-field `field_slots`-guarded multi-field `TakeField`/`TakeFieldAt`, guarded `TakeCap` on captured `mut` updates, one-shot `handle`/`restart` by-move captures; zero raw pointers)
11. Compiler       (compiler/compile.rs)      -> Tier-1 tuple worker-wrapper + portable Core `.kkb` v2 ISA (71 wire opcodes) + load-time fusion of 16 VM superinstructions -> verified Arc<Lambda>
   |
   v
Fiber VM           (vm/fiber/*.rs)            -> Step::Done(Data) | Step::Effect(Effect)
   |
   v
Host / Session     (host/*.rs, session.rs)    -> Capability-gated effect dispatch, sandbox budgets, deterministic replay
```

Separate compilation (`compiler/interface.rs` and `compiler/separate.rs`) caches `prelude.kk` in a two-stage lazy `PreludeSnapshot` (Stage 1 `ModuleInterface` for typechecking/LSP/docgen, Stage 2 `init_lambda` codegen on first runtime link), individually caches all 18 `std.*` `CompiledModule` artifacts via `OnceLock`, prunes unused pure dependencies for compact `.kkb` v2 bundles, and tracks internal verification provenance across `ModuleCache`.

## Portable Core `.kkb` ISA vs. Load-Time VM Superinstructions

`crates/kikkoscript-common/src/opcode.rs` defines 87 total opcodes (`0..=86`), cleanly split into two layers:
- **71 Normative Portable Core `.kkb` Wire Opcodes**: All semantic VM operations, including Vaporization ownership opcodes (`Move`, `TakeField`, `TakeFieldAt`, `TakeCap`), lexical block-scoped defer frames (`EnterDeferScope`, `ExitDeferScope`), untagged-record union guards (`IsRecord`), guarded O(1) field projection (`FieldAt`), multi-argument/tail calls (`CallN`, `TailCallN`, `CallSelfN`, `TailCallSelfN`), and `Noop`.
- **16 Interpreter-Local Peephole Superinstructions** (`Opcode::is_vm_superinstruction`): `LoadAdd`, `LoadSub`, `MoveAdd`, `MoveSub`, `LoadAddCon`, `LoadSubCon`, `MoveAddCon`, `MoveSubCon`, `LoadJumpIfFalse`, `LoadConEqJump`, `LoadConLtJump`, `LoadConLeJump`, `LoadConGtJump`, `LoadConGeJump`, `LoadField`, and `LoadFieldAt`. `.kkb` v2 serialization de-fuses superinstructions back to Core opcodes, untrusted/trusted decoders reject any superinstruction on the wire (`Lambda::verify_portable_core`), and `Lambda::fuse_superinstructions` re-fuses them transparently after verification at load time.

## Code Map

### `crates/kikkoscript/src/`
- `compiler/`: Private multi-pass compiler (`lex`, `read`, `expand`, `parse/`, `desugar`, `hoist`, `unify/`, `exhaust`, `elaborate`, `uncurry`, `vaporize`, `peephole`, `compile`, `interface`, `separate`, `syntax`).
  - `compiler/unify/mod.rs`: `Unifier` is decomposed into six domain sub-structs: `InferArena` (unification variables + WAM trail), `CheckLimits` (step/depth/alias budgets), `EffectCtx` (generative effects, aliases, Skolems), `TypeEnv` (lexical schemes, modules, nominal records, ADTs, contracts), `TraitCtx` (trait/impl resolution + `TraitPlan`), and `ElaborateTrackers` (decimal defaulting, guarded field slots, Castagna intersection arm context, opt-in LSP side-table).
- `construct/`: Private IR definitions (`token`, `tree`, `symbol`, `scope`). `SST` is layout-guarded to `<= 64` bytes.
- `vm/`: Private register/stack bytecode VM (`fiber/`, `stack`, `slot`, `math`, `trace`).
  - `vm/fiber/mod.rs`: `Fiber` separates local `SandboxBudgets` from optional `Option<Box<ParallelBudget>>` (8 bytes when single-threaded), executes an iterative single-stack loop with segmented one-shot continuation prompts, lexical block-scoped LIFO `defer` queues (`EnterDeferScope`/`ExitDeferScope`), guarded `Upvalue::take_for_update` (`TakeCap`), and breaks isolated `mut` upvalue cycles on `Drop` without ever holding two `Lock`s simultaneously.
  - `vm/fiber/json.rs`: Single `#![no_std]` RFC 8259 JSON parser/serializer backing both `std.json` and the public `kikkoscript::json` module used by `kk lsp` and `kk debug-grammar`.
- `ii/`: `#![no_std]` inert `.ii` data format parser, canonical emitter, and comment-preserving formatter (`std.ii`, `kikkoscript::ii`, `kk fmt` on `.ii`, and `KKBEXEC2` capability policies).
- `host/`: Capability-based embedding host (`Host` including `extract_grammar`/`eval_grammar_str`/`eval_grammar_bytecode`, reusable `Send + Sync` `CompileConfig` and `SandboxConfig`, `HostModule`, `HostBytecode`, `HostError`, `par` with 3-way `ParSafetyCheck`, `exec`, `dir`, `net`, `streams`, `replay`, `runtime`).
- `prelude.rs` + `src/{prelude,std_*}.kk`: Embedded standard prelude (`prelude.kk`) and 18 lazy `std.*` modules (`std.ii`, `std.spec`, `std.io`, `std.map`, `std.fmt`, `std.pred`, `std.json`, `std.grammar`, `std.stream`, `std.ord`, `std.path`, `std.os`, `std.cli`, `std.term`, `std.net`, `std.par`, `std.concurrency`, `std.supervisor`).
- `inspect/`: Pure `#![no_std]` IDE/LSP analysis engine (hover, go-to-definition, signature help, document symbols, semantic tokens, quick-fix actions, rename, completions backed by `PreludeSnapshot`, lint diagnostics, macro provenance traces, zero `<name>#mh` helper leaks).
- `session.rs`, `format.rs`, `docgen.rs`, `doctest.rs`, `kernel/`, `host_os.rs`, `host_term.rs`.

## Cross-Cutting Invariants

Every PR and release must preserve these compile-time and test-enforced invariants:

1. **Zero Unsafe Code**: `#![forbid(unsafe_code)]` is enforced at workspace lint level and crate root across all four crates and benchmarks.
2. **Zero External Runtime Dependencies**: All four crates compile with zero third-party normal, build, or proc-macro dependencies (`proptest` is dev-only for offline fuzz/property tests).
3. **Additive `#![no_std] + alloc` Features**: `kikkoscript-common` and `kikkoscript` compile and pass unit tests with `--no-default-features` (including `unicode`, `CompiledGrammar`, `IncrementalHighlighter`, `ii`, and `json`). Public types and signatures never change representation across `std` and `no_std` (public maps/sets use `BTreeMap`/`BTreeSet`; `Source` stores uniform `String` paths with additive `as_path(&self)` under `std`; `kikkoscript-cli` uses additive `default = ["color"]`).
4. **Compact Value, IR, and Error Layouts** (enforced by `const` assertions):
   - `size_of::<KkStr>() == 16` (14-byte inline SSO + zero-copy sliced `Arc<String>` CoW + packed `is_flat_ascii` metadata + 4 KiB / 1/4 retention compaction)
   - `size_of::<KkBytes>() == 16` (`Owned`, `SliceSmall`, `SliceLarge`; zero-copy O(1) slicing + 4 KiB / 1/4 retention compaction + CoW `make_mut`)
   - `size_of::<Data>() <= 24`
   - `size_of::<Slot>() <= 32`
   - `size_of::<SST>() <= 64`
   - Thin boxed errors: `Syntax <= 8B`, `Trace <= 8B`, `EditionError <= 8B`, `KernelError <= 8B`, `TermError <= 8B`, `BytecodeError <= 8B`, `VerifyError <= 8B`, `ModuleLoadError <= 8B`, `RegexCompileError <= 8B`, `InvalidOpcodeError <= 8B`, `HostError <= 16B`, `SessionError <= 16B`, `JsonError <= 16B`.
5. **Stack-Safe Iterative Drops & Algorithms**: Recursive value drops (`Data`, `Closure`, `SpanNode`, `ParseNode`), bytecode verification, JSON/II serialization, and VM error/defer unwinding are strictly iterative so maliciously deep inputs cannot trigger native stack overflow.
6. **One-Shot Continuations & Static Vaporization**: Delimited continuations are strictly one-shot (`Option<StackSegment>` taken on resume), making static backward last-use `Opcode::Move`, `TakeField`/`TakeFieldAt`, and guarded `TakeCap` analysis sound across algebraic effects, conditions, and restarts.
7. **Capability Boundary & Authenticated Built-in Effects**: `Host::new()` and `Host::sandbox()` grant zero ambient OS capabilities. Reserved `std.*` effect IDs (`1..99`) can only be minted by built-in `SourceOrigin::BuiltinStd` sources and are rejected by the untrusted `.kkb` v2 bytecode verifier (`decode_host_bytecode_untrusted`).
8. **Fail-Closed Resource Limits & Integrity Checks**: Step budgets, frame limits, cumulative memory budgets, parallel shared atomic budgets, regex/grammar budgets (including `max_lookbehind_bytes` and budgeted Unicode fold / proto dispatch), DNS concurrency caps, and standalone `KKBEXEC2` (plus legacy `KKBEXEC1`) SHA-256 trailers fail closed on exhaustion, tamper, or mutex poison.
9. **Pure Functional Stdlib**: Prelude and standard library `.kk` modules contain zero `mut` bindings outside `std.concurrency`'s internal cooperative scheduler.
