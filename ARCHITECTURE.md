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
| `crates/kikkoscript-common` | Shared runtime values (`Data`, `KkStr`, `KkBytes`, 8-byte `Arc`-backed `LabelBox` + canonical empty/`None` singletons, `Data::record_from_sorted_small`, `Closure`, `Rat`), static type IR (`Ty`, `Scheme`, `RecordConstraint`, `EffectRow`), portable Core `.kkb` v2 codec + verifier (`bytecode`, `lambda`, `opcode`), generative `effect` tags, `sha256`, `Source`/`Span`, zero-dep Unicode 17.0 (`unicode`: UAX #29 graphemes, UAX #15 NFC/NFD/NFKC/NFKD, `CaseFolding.txt` C+F), and the Raku S05 `regex`/`CompiledGrammar`/`FlatCst`/`IncrementalHighlighter` engine. | Yes (`--no-default-features`) | Flat crate-root re-exports plus seven domain modules (`bytecode`, `effect`, `lambda`, `opcode`, `regex`, `sha256`, `unicode`). |
| `crates/kikkoscript-derive` | Pure-Rust zero-dependency proc-macro crate providing `#[derive(Inject)]` and `#[derive(Effect)]` via `kikkoscript::__private` with `#[automatically_derived]`, shadowed-prelude hygiene, and `rustc` compile-fail UI tests. | Proc-macro host | `Inject`, `Effect`. |
| `crates/kikkoscript` | Multi-pass compiler, Hybrid-B + `HasFields` static type/effect checker, dictionary elaborator, bytecode VM (`Fiber`), capability-based `Host` sandbox, persistent `Session` REPL engine, `#![no_std]` `ii` and `json` codecs, formatter, docgen, doctest runner, and IDE `inspect` engine. | Yes (`--no-default-features`) | Curated root facade plus public domain modules (`common`, `docgen`, `doctest`, `format`, `host`, `host_term`, `ii`, `inspect`, `json`, `kernel`, `prelude`, `session`). Internal `compiler`, `construct`, and `vm` modules stay `pub(crate)`. |
| `crates/kikkoscript-cli` | Standalone `kk` developer CLI (runner, checker, REPL, test runner, formatter, doc generator, JSON-RPC 2.0 LSP server, `.kkb`/fail-closed `KKBEXEC2`/`--emit-rust` executable builder backed by `flake.nix` `mkKikkoScriptBin`, interactive grammar debugger, and Umibudo package manager). | `std` binary | CLI entrypoint (`main.rs` with private internal modules). |

## Compilation & Execution Pipeline

```text
Source (.kk)
   |
   v
1. Lexer           (compiler/lex.rs)          -> Spanned<Tokens>
2. Reader          (compiler/read.rs)         -> Spanned<TokenTree> (zero-copy token iterator, `end`/`do` punning)
3. Expander        (compiler/expand.rs)       -> Spanned<TokenTree> (hygienic macros, `<name>#mh` private helpers, quote/unquote)
4. Parser          (compiler/parse/*.rs)      -> Spanned<AST> (Pratt parser, `record`, `grammar`, `actions Name for [mod.]Grammar` -> `GrammarReduceFlat` / `GrammarReduceFlatOpts`, `impl` equations)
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

Separate compilation (`compiler/interface.rs` and `compiler/separate.rs`) caches `prelude.kk` in a two-stage lazy `PreludeSnapshot` (Stage 1 `ModuleInterface` for typechecking/LSP/docgen, Stage 2 `init_lambda` codegen on first runtime link) backed by cached `OnceLock<Arc<Source>>`, flattened prelude macros, lazy built-in stdlib macro compilation, and budgeted trait-head prefilters. `ModuleInterface` exports `internal_nominal_defs` (sealing private non-exported ADTs/records and lowering transitively referenced private contracts for separate compilation without dangling checkers), `backing_traits` (keeping hidden trait backing definitions referenced by exported methods/impls isolated from publicly exported `traits` and loaded strictly into `TraitCtx::backing_trait_defs` so unexported traits cannot be imported directly), `grammar_schemas` (enabling cross-module `actions Name for mod.Grammar`), and `ElabNamesSummary` (enabling whole-dependency `ElabNamesView` elision and lazy `PortableModuleShape` binding on warm compiles). It individually caches all 20 `std.*` `CompiledModule` artifacts via `OnceLock`, prunes unused pure dependencies for compact `.kkb` v2 bundles, and tracks internal verification provenance across `ModuleCache`.

## Portable Core `.kkb` ISA vs. Load-Time VM Superinstructions

`crates/kikkoscript-common/src/opcode.rs` defines 87 total opcodes (`0..=86`), cleanly split into two layers:
- **71 Normative Portable Core `.kkb` Wire Opcodes**: All semantic VM operations, including Vaporization ownership opcodes (`Move`, `TakeField`, `TakeFieldAt`, `TakeCap`), lexical block-scoped defer frames (`EnterDeferScope`, `ExitDeferScope`), untagged-record union guards (`IsRecord`), guarded O(1) field projection (`FieldAt`), multi-argument/tail calls (`CallN`, `TailCallN`, `CallSelfN`, `TailCallSelfN`), and `Noop`.
- **16 Interpreter-Local Peephole Superinstructions** (`Opcode::is_vm_superinstruction`): `LoadAdd`, `LoadSub`, `MoveAdd`, `MoveSub`, `LoadAddCon`, `LoadSubCon`, `MoveAddCon`, `MoveSubCon`, `LoadJumpIfFalse`, `LoadConEqJump`, `LoadConLtJump`, `LoadConLeJump`, `LoadConGtJump`, `LoadConGeJump`, `LoadField`, and `LoadFieldAt`. `.kkb` v2 serialization de-fuses superinstructions back to Core opcodes, untrusted/trusted decoders reject any superinstruction on the wire (`Lambda::verify_portable_core`), and `Lambda::fuse_superinstructions` re-fuses them transparently after verification at load time.

## Code Map

### `crates/kikkoscript-common/src/regex/` (Raku S05 Bytecode VM, Hybrid LTM-DFA & Flat CST Engine)
- `ast.rs`, `parser.rs`, `program.rs`, `unicode.rs`: Raku S05 pattern parser (`|`, `||`, `&`, `&&`, `~`, `::`, `:::`, `%`/`%%`, `<*>`, `:sym<...>`, named parameters `$param`, named capture backreferences `$<name>`, lookaround, `<(` `)>`, declarative grammar-level `flags #{...}`, and in-body modifiers `:i`/`:!i`/`:a`/`:!a`/`:r`/`:!r`/`:s`/`:!s`/`:token`/`:rule`) with Unicode 17.0 UAX #15 NFC canonical equivalence, `CaseFolding.txt` C+F folding, and UAX #29 grapheme atomicity. Self-contained standalone `RegexProgram`s eagerly compile a bounded `standalone_bc: Option<Arc<BytecodeModule>>` paired with a `FirstSet` lead-byte prefilter.
- `compiled.rs` + `grammar.rs`: Iterative budgeted left-recursion checker (`check_grammar_left_recursion_budgeted`), fixed-point conservative 128-bit ASCII `FirstSet` analysis, `CompiledGrammar` pre-indexing into dense `RuleId` tables backed by a flat `BytecodeModule`, read-only `CompiledGrammar::inspect()` (`GrammarInspection` / `DfaRejectReason`), and `CompiledGrammar::without_ltm_dfa()` for differential inspection.
- `vm/` (`ir.rs`, `compile.rs`, `exec.rs`, `ltm.rs`, `ltm_dfa.rs`, `atoms.rs`, `mod.rs`):
  - **Flat `BytecodeModule` Arena IR**: Compiles standalone regexes and multi-rule grammars into compact contiguous arenas (`Op <= 16B`, 32-bit `Pc`, interned string/literal/class pools, 128-bit ASCII character-class masks, fused atomic repeat opcodes, and 64-way `Dispatch64` `FirstSet` bitmask pruning for `ProtoDispatch` (`<*>`) and cut-free `AltOrdered` (`||`)).
  - **Non-Recursive Explicit Heap-Stack LPeg-Style VM & `FlatCst` Arena**: Executes on an explicit heap frame stack (`FRAME_SIZE <= 64B`, `PROBE_FRAME_SIZE <= 64B`) with `const TRACE: bool`, `const FLAT: bool`, and `const DIAG: bool` monomorphization, pre-charged step/stack/memory budgets, bounded reusable `VmScratch`, `MAX_SUB_VM_DEPTH` nested sub-VM protection, opt-in runtime `DfaTelemetry` fallback attribution, step/alloc-stamped `TraceEvent` emission, and a 32-byte `Copy` `FlatCstNode` + 12-byte `Copy` `FlatCap` arena (`FlatCst`) with O(1) append-only capture/span/CST trail rewind. Deep compound nesting, long escaped strings, and wide alternations execute without native call-stack recursion while recursive rule calls enforce `max_depth`.
  - **Barrier-Compositional Unicode/CRLF Hybrid LTM-DFA Compiler (`ltm_dfa.rs`)**: Compiles `ProtoDispatch` (`<*>`) and `AltLongest` (`|`) declarative prefixes into equivalence-class compressed, pre-multiplied `u16` byte-transition tables (`LtmDfa`) with per-branch declarative-prefix barrier accepts (so an ineligible branch never collapses an entire `proto` or `AltLongest` site), UTF-8 byte-range DFAs for non-combining Unicode scalars, explicit `\r\n` handling, targeted combining-mark lead-byte checks, `<ws>`/`SigSpace`, non-tail `<ident>`, `%`/`%%` separators, per-rule NFA caching, reciprocal `state_id_from_row`, `FirstAnalysis` + `MAX_SUB_VM_DEPTH`, inline `fast_accept` slots, trailing zero-width `DfaAccept::guard` post-conditions (`>>`, `<<`, `\b`, `\B`, `$$`, `$` honoring `SliceContext`), and packed `BranchMeta` (`<= 8B`) shortcuts for pure-terminal (`BRANCH_PURE_FLAT` / `BRANCH_PURE_CST`) and single-rule-span (`BRANCH_SINGLE_RULE_SPAN`) branches. Enforces fail-closed `MAX_DFA_STATES` (`2,048`), `MAX_DFA_BYTES` (`512 KiB`), `MAX_DFA_BRANCHES` (`256`), and compile step/memory caps with seamless fallback to the bytecode LTM prober when combining marks, complex Unicode boundaries, or budget ceilings are encountered.
- `highlight.rs` + `types.rs`: `#![no_std]` `IncrementalHighlighter` with per-line `LexerState` checkpointing, 4 KiB sub-line byte-stride checkpoints (`SUBLINE_CHECKPOINT_STRIDE`) and `highlight_viewport_clipped` horizontal clipping for multi-megabyte minified single-line files, `transparent_mask` span filtering, early convergence, reusable `VmScratch`, `SliceContext` viewport anchoring, and 3-tier O(N) `flatten_non_overlapping` (inline disjoint fast path, O(N) reverse pre-order stack for nested post-order spans, and general sweep fallback).

### `crates/kikkoscript/src/`
- `compiler/`: Private multi-pass compiler (`lex`, `read`, `expand`, `parse/`, `desugar`, `hoist`, `unify/`, `exhaust`, `elaborate`, `uncurry`, `vaporize`, `peephole`, `compile`, `interface`, `separate`, `syntax`).
  - `compiler/interface.rs` & `compiler/separate.rs`: `ModuleInterface::internal_nominal_defs` (sealing private non-exported ADTs/records and lowering transitively referenced private contracts for separate compilation without dangling checkers), `ModuleTraitExports::backing_traits` / `TraitCtx::backing_trait_defs` (private trait backing isolation for exported methods and impls), `ModuleInterface::grammar_schemas` (cross-module `actions Name for mod.Grammar`), `ElabNamesSummary` / whole-dep `ElabNamesView` elision, lazy `PortableModuleShape` binding, lazy built-in stdlib macro compilation, and budgeted trait-head prefilters.
  - `compiler/unify/mod.rs`: `Unifier` is decomposed into six domain sub-structs: `InferArena` (unification variables + WAM trail), `CheckLimits` (step/depth/alias budgets), `EffectCtx` (generative effects, aliases, Skolems), `TypeEnv` (lexical schemes, modules, nominal records, ADTs, contracts), `TraitCtx` (trait/impl resolution, isolated `backing_trait_defs`, and `TraitPlan`), and `ElaborateTrackers` (decimal defaulting, guarded field slots, Castagna intersection arm context, opt-in LSP side-table).
- `construct/`: Private IR definitions (`token`, `tree`, `symbol`, `scope`). `SST` is layout-guarded to `<= 64` bytes.
- `vm/`: Private register/stack bytecode VM (`fiber/`, `stack`, `slot`, `math`, `trace`).
  - `vm/fiber/mod.rs`: `Fiber` separates local `SandboxBudgets` from optional `Option<Box<ParallelBudget>>` (8 bytes when single-threaded), executes an iterative single-stack loop with segmented one-shot continuation prompts (including `PromptKind::GrammarReduce` backing compiler-internal `Builtin::GrammarReduceFlat` and `Builtin::GrammarReduceFlatOpts` to lower typed `actions Name for Grammar` `Name.parse.<rule>` / `Name.parse-opts.<rule>` directly over `FlatCst` arenas with zero `.kkb` v2 wire-format changes), lexical block-scoped LIFO `defer` queues (`EnterDeferScope`/`ExitDeferScope`), guarded `Upvalue::take_for_update` (`TakeCap`), and breaks isolated `mut` upvalue cycles on `Drop` without ever holding two `Lock`s simultaneously.
  - `vm/fiber/builtins/regex_grammar.rs`: Drives direct `FlatCst` `actions` reduction (`GrammarReduceFlat` / `GrammarReduceFlatOpts`), resynchronizing `grammar-scan-spans` / `grammar-scan-spans-opts` flat-span scanning, bounded `grammar-trace-opts`, zero-copy `Span-Node` materialization via `Data::record_from_sorted_small` and canonical empty/`None` singletons, and shared `HostGrammarCache` lookups.
  - `vm/fiber/json.rs`: Single `#![no_std]` RFC 8259 JSON parser/serializer backing both `std.json` (including finite-checked `json-stringify-strict` and `json-stringify-pretty-strict`) and the public `kikkoscript::json` module used by `kk lsp` and `kk debug-grammar`.
- `ii/`: `#![no_std]` inert `.ii` data format parser, canonical emitter, and comment-preserving formatter (`std.ii`, `kikkoscript::ii`, `kk fmt` on `.ii`, and `KKBEXEC2` capability policies).
- `host/`: Capability-based embedding host (`Host` with weak-keyed `HostGrammarCache` and `extract_grammar`/`eval_grammar_str`/`eval_grammar_bytecode`, reusable `Send + Sync` `CompileConfig` and `SandboxConfig`, `HostModule`, `HostBytecode`, `HostError`, `par` with 4-way `ParSafetyCheck` keeping `std.par` strictly pure-only, `exec` with unified two-tier `ExecEnvKeyTier` host-inherit vs. explicit guest-override policy, unified `Proc-Cwd` [`Cwd-Path` / capability-bearing `Cwd-Dir`] across `Proc-Req` and `Interactive-Proc-Req`, and bounded parallel `Exec-Proc-Batch` over `std::thread::scope`, `dir` with pinned `JailedDirCap`, `Write-Opts`-driven atomic writes, `dir-remove-temp`, `dir-walk-entries`, and bounded `dir-sha256-hex`, `net`, `streams`, `replay`, `runtime`).
- `prelude.rs` + `src/{prelude,std-*}.kk`: Embedded standard prelude (`prelude.kk`, including `trait Ord` backing polymorphic `list-sort` and strict-by-default `bytes-from-hex`), canonical KK-in-KK highlight grammar (`kk-highlight.kk`), and 20 on-demand `std.*` modules (`std.ii`, `std.spec`, `std.io`, `std.map`, `std.fmt`, `std.pred`, `std.json`, `std.queue`, `std.grammar` including `make-line-index`/`scan-spans`/`scan-spans-opts`/`find-all`/`find-all-opts`, `std.stream`, `std.ord`, `std.path`, `std.os`, `std.cli`, `std.term` including DEC 2026 synchronized-output row-clipped `run-app-dirty`, `with-suspended-tui`, and pure zero-`mut` layout primitives `wrap-text`/`hstack`/`vstack`, `std.net`, `std.par`, `std.concurrency`, `std.supervisor`, `std.crypto`).
- `inspect/`: Pure `#![no_std]` IDE/LSP analysis engine (hover, go-to-definition, signature help, document symbols, semantic tokens, quick-fix actions, rename, completions backed by `PreludeSnapshot`, lint diagnostics, macro provenance traces, zero `<name>#mh` helper leaks) plus `#![no_std]` `inspect/kk_highlight.rs` wrapping `crates/kikkoscript/src/kk-highlight.kk` to power `kk repl`, `kk doc`, and resilient broken-buffer `semanticTokens/range` in `kk lsp`.
- `session.rs`, `format.rs`, `docgen.rs`, `doctest.rs`, `kernel/`, `host_os.rs`, `host_term.rs` (`TermDriver::suspend`/`resume` with `is_raw`/`is_active` tracking coordinating clean raw-mode suspension around `Exec-Interactive` and `Read-Password`).

### `crates/kikkoscript-cli/src/`
- `debug_grammar.rs`: Interactive & batch grammar debugger (`kk debug-grammar`) providing compiled-engine & LTM-DFA inspection (`CompiledGrammar::inspect()` + `DfaRejectReason` via `dfa` / `--dfa-report`), runtime `DfaTelemetry` fallback attribution (`why-fallback` / `--explain-dfa`), `CompiledGrammar::without_ltm_dfa()` differential parity checks (`diff-dfa` / `--verify-dfa` / `--json`) and `bench`, bytecode disassembly (`disasm`), step/alloc-stamped `TraceEvent` profiling (`profile`, terminal byte `heatmap`, `--flamegraph`), live `Goal`/`Cut` provenance stacks, watchpoints, `--max-depth`, and `--highlight` mode.
- `build.rs`, `repl.rs`, `doc.rs`, `lsp.rs`, `run.rs`, `check.rs`, `test.rs`, `fmt.rs`, `manifest.rs`: Developer CLI commands sharing `inspect/kk_highlight.rs` for ANSI REPL highlighting, HTML doc-block highlighting, and resilient broken-buffer `semanticTokens/range` in `kk lsp`. `build.rs` embeds a `.data` `STANDALONE_SENTINEL: [AtomicU8; 24]` patched into `KKBEXEC2` binaries so standalone executables fail closed on `current_exe()` or trailer failure rather than falling through to CLI parsing, alongside `--emit-rust` offline static-PIE packaging via `flake.nix` `lib.${system}.mkKikkoScriptBin` (supporting multi-binary packages via `bin`, opt-in `trustManifestCaps`, and setting `dontStrip` / `dontPatchELF` alongside static-PIE `postFixup` ELF verification).

## Cross-Cutting Invariants

Every PR and release must preserve these compile-time and test-enforced invariants:

1. **Zero Unsafe Code**: `#![forbid(unsafe_code)]` is enforced at workspace lint level and crate root across all four crates and benchmarks.
2. **Zero External Runtime Dependencies**: All four crates compile with zero third-party normal, build, or proc-macro dependencies (`proptest` is dev-only for offline fuzz/property tests).
3. **Additive `#![no_std] + alloc` Features**: `kikkoscript-common` and `kikkoscript` compile and pass unit tests with `--no-default-features` (including `unicode`, `CompiledGrammar`, `FlatCst`, `IncrementalHighlighter`, `inspect::kk_highlight`, `ii`, and `json`). Public types and signatures never change representation across `std` and `no_std` (public maps/sets use `BTreeMap`/`BTreeSet`; `Source` stores uniform `String` paths with additive `as_path(&self)` under `std`; `kikkoscript-cli` uses additive `default = ["color"]`).
4. **Compact Value, IR, and Error Layouts** (enforced by `const` assertions):
   - `size_of::<KkStr>() == 16` (14-byte inline SSO + zero-copy sliced `Arc<String>` CoW + packed `is_flat_ascii` metadata + 4 KiB / 1/4 retention compaction)
   - `size_of::<KkBytes>() == 16` (`Owned`, `SliceSmall`, `SliceLarge`; zero-copy O(1) slicing + 4 KiB / 1/4 retention compaction + CoW `make_mut`)
   - `size_of::<LabelBox>() == 8` (`Arc`-backed label with canonical `None` singleton)
   - `size_of::<Data>() <= 24`
   - `size_of::<Slot>() <= 32`
   - `size_of::<SST>() <= 64`
   - Regex bytecode, `FlatCst`, & highlight layouts: `size_of::<Op>() <= 16`, `FRAME_SIZE <= 64`, `PROBE_FRAME_SIZE <= 64`, `size_of::<FlatCstNode>() == 32`, `size_of::<FlatCap>() == 12`, `size_of::<HighlightSpan>() <= 24`, `size_of::<BranchMeta>() <= 8`.
   - Thin boxed errors: `Syntax <= 8B`, `Trace <= 8B`, `EditionError <= 8B`, `KernelError <= 8B`, `TermError <= 8B`, `BytecodeError <= 8B`, `VerifyError <= 8B`, `ModuleLoadError <= 8B`, `RegexCompileError <= 8B`, `InvalidOpcodeError <= 8B`, `HostError <= 16B`, `SessionError <= 16B`, `JsonError <= 16B`.
5. **Stack-Safe Iterative Drops & Algorithms**: Recursive value drops (`Data`, `Closure`, `SpanNode`, `ParseNode`), bytecode verification, JSON/II serialization, VM error/defer unwinding, and regex/grammar bytecode VM execution (explicit heap frame stack + `MAX_SUB_VM_DEPTH` cap) are strictly iterative so maliciously deep inputs cannot trigger native stack overflow.
6. **One-Shot Continuations & Static Vaporization**: Delimited continuations are strictly one-shot (`Option<StackSegment>` taken on resume), making static backward last-use `Opcode::Move`, `TakeField`/`TakeFieldAt`, and guarded `TakeCap` analysis sound across algebraic effects, conditions, and restarts.
7. **Capability Boundary & Authenticated Built-in Effects**: `Host::new()` and `Host::sandbox()` grant zero ambient OS capabilities. Reserved `std.*` effect IDs (`1..99`) can only be minted by built-in `SourceOrigin::BuiltinStd` sources and are rejected by the untrusted `.kkb` v2 bytecode verifier (`decode_host_bytecode_untrusted`).
8. **Fail-Closed Resource Limits & Integrity Checks**: Step budgets, frame limits, cumulative memory budgets, parallel shared atomic budgets, bounded `Exec-Proc-Batch` concurrency and `max_hash_bytes` ceilings, regex/grammar VM and LTM-DFA compile/runtime budgets (`MAX_DFA_STATES`, `MAX_DFA_BYTES`, `max_lookbehind_bytes`, bounded `VmScratch`, uniform `16 MiB` default grammar `max_bytes`, and budgeted Unicode fold / proto dispatch), DNS concurrency caps, and standalone `KKBEXEC2` `.data` `STANDALONE_SENTINEL` + SHA-256 trailers (plus legacy `KKBEXEC1`) fail closed on exhaustion, tamper, missing trailer, or mutex poison.
9. **Pure Functional Stdlib**: Prelude and standard library `.kk` modules contain zero `mut` bindings outside `std.concurrency`'s internal cooperative scheduler.
