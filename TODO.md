# KikkoScript Roadmap & Prioritized TODO

> Living backlog distilled from architectural audits, red-team security reviews,
> and design trade-off analyses. Items are ordered by **compounding value** and
> **dependency order**—fixing safety holes and locking foundational semantics
> before layering higher-level syntax or package tooling.
>
> **Standing Architectural Invariants (Enforced by `nix flake check`):**
> - `#![forbid(unsafe_code)]` across all four workspace crates (`0` `unsafe` blocks).
> - **Zero external runtime or proc-macro dependencies** across all four workspace crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`; `proptest` is dev-only).
> - **`#![no_std]` + `alloc` compatibility** on `kikkoscript-common` and `kikkoscript` (`default = ["std", "derive"]`, additive features, pure `#![no_std]` unit tests executed for both crates in `flake.nix` and CI). Any change that threatens `no_std` must raise a warning before proceeding.
> - **Honest MSRV & Workspace Lints**: `rust-version = "1.82"` verified in CI alongside `cargo clippy --workspace --all-targets -- -D warnings`.
> - **Eager / strict evaluation by default** (use delimited effect coroutines via `handle`/`resume` for lazy streams).
>
> **Conceptual North Star (Two Orthogonal Axes):**
> 1. **Immutable Data & Scopes**: `Record`, `ADT`, `Map`/`Set`, `mod` (= lexical export record), `use` (= record destructuring), and static `trait` / `impl` (= pure compile-time records of functions).
> 2. **Delimited Effect Scopes**: `handle` (= capability/control interceptor), `restart` (= named recovery point), `defer` (= LIFO scope-exit cleanup), and library-level structured concurrency.

---

## Tier 0 — Architectural Decision Gate (Closed: Hybrid B Adopted)

- [x] **Type-System Philosophy Decision: Hybrid B (Hindley-Milner + Leijen Scoped Labels + Koka Effect Rows + Dotty-Style Opt-In Unions + Occurrence Typing)**
  - [x] Brought both HM and `Simple-Sub` to full feature parity and ran unbiased head-to-head split-tests, then **selected and completed Hybrid B** as KikkoScript's sole static type system (retiring parallel `simplesub.rs`).
  - [x] **Core Hybrid B Guarantees (1-Page Spec Wall)**:
    - Zero implicit union widening on unannotated `if`/`match` branches (immediate definition-site diagnostics).
    - Opt-in `A | B` union types on explicit annotations, with exact automatic ADT parameter variance (`Bivariant`/`Covariant`/`Contravariant`/`Invariant`).
    - Flow-sensitive occurrence typing (`is-int`, `is-string`, `is-list`, `is-record`, etc.) integrated into `if` and `match` guards.
    - Castagna/Maranget unified union exhaustiveness directly inside `compiler/exhaust.rs` (`Ty::Union` splitting, `Pat::TypeGuard`, `Ctor::ListAny`, `Ctor::Regex`).
    - Property-based type-soundness fuzzing (`tests/soundness_fuzzer.rs`) and effect-row polymorphism boundary tests (`effect_row_polymorphism_challenge_scenarios`).
  - [x] **16-Round Rockstar Games & Phone-a-Friend Audit**: Completed 16 rounds of deep codebase hardening across VM continuations, bytecode verification, regex backtracking, lexer/parser/macro hygiene, type inference, FFI/derive, REPL/CLI tooling, `std.concurrency` O(1) Perceus FIFO queues, module collision checks, and prelude combinators (recorded in `docs/audits/16-round-rockstar-and-friends-audit.md`).

---

## Tier 1 — Immediate Security, Core Primitives & High-Compounding Foundations

### Sandbox & VM Correctness Fixes (Completed)
- [x] **Cap compile-time macro `Fiber` execution (`crates/kikkoscript/src/compiler/expand.rs`)** — bounded by `MAX_MACRO_FRAMES`, `MAX_MACRO_STEPS`, and `MAX_MACRO_MEMORY_BYTES`.
- [x] **Add heap memory-byte budget to `Fiber` and `Host::sandbox`** — `with_memory_budget` + `SANDBOX_MEMORY_BUDGET` (16 MiB) halting string/list/record/`str-replace` OOM bombs cleanly.
- [x] **Harden `Host::with_read_root`** — enforces `SANDBOX_MAX_READ_BYTES` (4 MiB) / `with_read_root_max_bytes`, rejects non-regular files (FIFOs/sockets/devices), and reads strictly bounded via `File::take`.
- [x] **Eliminate `ProtocolInner` lock-poison panics & local recursive `Arc` cycle leaks** — poison-safe `lock_impls()`, `ProtocolRef::Weak` self-capture downgrading with frame-pinned handles (proven zero-leak via `Weak::strong_count() == 0`), and `seal-protocol` (`Protocol-Sealed` condition).

### Core Math, Numeric Conversions, Effect Replay & Hickey Bridges (Completed)
- [x] **Core math, numeric conversion, bitwise ops & deterministic PRNG** — `abs`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `sqrt`, `exp`, `ln`, `sin`, `cos`, `tan`, `int-to-float`, `float-to-int`, `parse-int`, `parse-float`, `bit-and`, `bit-or`, `bit-xor`, `bit-not`, `bit-shl`, `bit-shr`, plus `kernel::Random` + `Host::with_seed`.
- [x] **Deterministic Effect-Trace Record & Replay (`Host`)** — `EffectEvent`, `EffectTrace`, `eval_*_recorded`, `replay_*`, and `HostError::ReplayDivergence` for offline deterministic replay with zero host capabilities.
- [x] **Rich Hickey HM-Friendly Friction Reducers** — `record-keys`, `record-has`, sound `record-to-map`, `seal-protocol`, and Clojure 1.13-style data-driven `select-map` / `select-all-map` in `prelude.kk`.

### Phase 8b ("Platinum" Rust Embedding & FFI) & Phase 8c (Strings, Macros & Dogfooding) (Completed)
- [x] **"Platinum" Rust Embedding & FFI Upgrade (`Host` & `kikkoscript-derive`)**
  - `Host::with_fn` / `with_raw_fn`: inline pure native Rust functions (`Data::HostFn`, zero `Fiber` suspend/resume overhead).
  - Opaque `UserDataHandle` (`Data::UserData`, `Arc<dyn Any + Send + Sync>`).
  - `Host::call_fn` / `call_fn_as` / `call_method` / `call_method_as`: repeatedly invoke named exported `.kk` functions from Rust.
  - `#[derive(Inject)]` for plain Rust structs (named, tuple, newtype, unit) and enums (`kikkoscript-derive`).
  - O(1) `HashMap` effect dispatch (`named_effect_handlers`) replacing linear `Vec` scans.
  - Typed `HostModule` bundles (`host.with_module(...)`) auto-registering runtime functions/effects and values.
  - Precompiled bytecode reuse (`Host::compile_bytecode` / `Host::run_bytecode`) and runtime-agnostic `Host::eval_str_async` / `eval_str_async_as` (pure `Future`, zero Tokio dependency).
- [x] **Strings & Text Foundations**
  - Recursive `#{expr}` string interpolation (with `\#{` escape opt-out and exact spans).
  - Raku-style indented heredocs (`q:to/END/` with arbitrary delimiter text and closing-delimiter column indent stripping).
  - Explicit UTF-8 layers (`str-bytes`, `str-scalars`, `str-graphemes` with zero-dep UAX #29 extended grapheme cluster splitting).
- [x] **Macro Ergonomics (`quote` Quasiquote) & `match` Guards**
  - Compile-time `quote do ... end` / `quote { ... }` / `quote (...)` / `quote [...]` quasiquote with `$var`, `$(expr)`, and `..$list` splicing preserving macro hygiene.
  - Pattern `match` guards (`| pat if cond -> body`) wired through parser, exhaustiveness, HM, `Simple-Sub`, Vaporization, and compiler.
- [x] **Stage-1 & Stage-2 Real-World Dogfooding & Soundness Suite (`tests/dogfood_experiments.rs`, `tests/hm_vs_simplesub.rs`)**
  - Metacircular evaluator in `.kk`, pure-`.kk` condition-powered TOML parser (Exp #3), mini O'Doyle Rules (Exp #5), Kikko/Nix config evaluator (Exp #9), JSON/`jq`-lite (Exp #14), and 40-case HM soundness `proptest` fuzz suite.

### Exact Numerics, Binary Buffers, Dense Arrays & Structured Concurrency (Completed)
- [x] **Exact `Rat` (`i128/u128` normalized via GCD), Immutable `Bytes` & Dense `F64Array`** — `kikkoscript_common::Rat` integrated into arithmetic/comparisons/`abs`/`min`/`max`/`clamp`; copy-on-write Vaporized `Bytes` (UTF-8, hex, XOR, big-endian `u32`/`u64`, `+` concat) and `F64Array` (`f64-sum`, `f64-dot`, `f64-add`, `f64-scale`) all keeping `size_of::<Data>() <= 32`, `memory_budget` checked, `no_std + alloc` clean, and `Inject`-enabled.
- [x] **Zero-Opcode Library-Level Structured Concurrency (`prelude.kk`) & Multi-Core `Host::par_call`** — lexically scoped Trio-style nurseries (`scope`), polymorphic typed `fork`/`await`, cooperative `yield`, `cancel-task`, `race`, bounded backpressure `make-queue`, LIFO `defer` cleanup on sibling failure/cancellation, and circular `await` deadlock detection (`Scope-Deadlock`) built purely on `handle`/`resume`/`defer` with zero new VM opcodes (passes both HM and `Simple-Sub`), plus `#[cfg(feature = "std")] Host::par_call` via `std::thread::scope`.

### Next High-Compounding Priorities
- [x] **14 of 16 Dogfood Experiments Realized**: Exp #2 (`std.term` fleet TUI in `examples/kikko-fleet-tui.kk`), #3 (TOML parser), #4 (standalone Rust-crate TOML & policy adapter in `examples/rust-adapter/`), #5 (Mini O'Doyle Rules), #6 (Shell-free `cmd` / `Exec-Proc`), #8 (u64 wrapping + `Bytes` crypto primitives), #9 (Kikko/Nix config evaluator & `examples/kikko-nixos-policy.kk`), #10 (Non-blocking TCP health checker + `std.concurrency`), #11 (Raku regexes + composable record grammars + `quote` DSL), #12 (streaming RFC 4180 CSV ETL & exact `Rat` ledger in `examples/streaming-csv-etl.kk`), #13 (Deterministic `EffectTrace` replay + `Host::with_seed`), #14 (JSON/`jq`-lite), #15 (pure-`.kk` static style & security linter in `examples/kk-linter.kk`), #16 (`F64Array` math).
- [ ] **Remaining Stage-3 Dogfooding Experiments (Optional)**: XitDB slice (Exp #1), HTTP recipe scraper (Exp #7).
- [x] **Closed-Pure & Exact/Open Effect Rows + Transactional Union Backtracking (`7d244c0`)**: Added `/ {}` and `/ <>` closed-pure annotations, exact `/ <Eff>` vs. open `/ <Eff | e>` syntax, covariant closed-effect subtyping, and two-pass non-polluting union matching.
- [x] **Static Single-Parameter Traits (`trait` / `impl`) & Records-of-Functions Dictionaries (`51d76e0`)**: Deleted all dynamic mutable `protocol`/`extend`/`seal-protocol` runtime state and opcodes; replaced with statically coherent single-parameter traits elaborated into pure immutable records of functions (`compiler/unify/traits.rs` + `compiler/elaborate.rs`).
- [x] **CFG Stack-Height Bytecode Verifier, Adversarial Async Closure Tests & QuickCheck Interpolation Suite (`8ff62ef`)**: Full 56-opcode CFG abstract-interpreting bytecode verifier (`Lambda::verify_detailed`), zero malformed-bytecode VM `unreachable!` panics, adversarial async/closure/cancellation/defer/budget tests, canonical `escape_kk_string`, and 128-case `proptest` interpolation/shell-quoting smoke suite.
- [x] **`opaque type` Module Boundaries & Nickel-Style Boundary Contracts (`where`)**: Contextual `opaque type` sealing across `mod`/`use` (ADTs, zero-cost nominal aliases, parametric variance, distinct trait impls) and `[opaque] type Name = Base where pred-or-regex` (arbitrary `.kk` predicates + Raku `rx{...}` regexes including `\h`/`\H`/`\v`/`\V`, lowering to recoverable `Contract-Failed` + `use-value` restarts, keeping sealed opaque consumers pure `/ {}`).
- [x] **Optional Castagna Semantic-Subtyping Extensions**: Shipped `not A`, singleton literal types, `A & B` function intersections, `[&]`/`[|]` type reductions, and `==`/`!=` singleton guard narrowing + homogeneous singleton-union widening.

---

## Tier 2 — Compounding Compiler, VM & Tooling Improvements

### VM Performance, Packaging & `no_std` Foundations (Completed)
- [x] **Compact 24-byte `Data` & 24-byte `Slot` + O(1) `ListSlice` + iterative stack-safe `Drop`/`Eq`/`Ord`/`Display` + Perceus borrowed stack reads** — shrank `size_of::<Data>()` to 24 bytes (`SharedString`, `SharedTuple`, `ListSlice`, `SharedMap`, `SharedSet`), turning `UnListSlice` and prelude list ops from O(N²) to O(N) with DAG-bomb bounded `to-string` and sound `Closure` `Eq`/`Ord`.
- [x] **Full Audit Security, Panic & Ergonomics Hardening** — iterative `Fiber` unwind + untrusted `defer` skip on budget exhaustion, complete `memory_budget` accounting, post-open `with_read_root` symlink TOCTOU check, cyclic directory symlink check, Unicode 15.1 UAX #29 extended grapheme cluster splitting + UAX #11 display width (`vm/fiber/grapheme.rs`), `\xHH`/`\u{...}` escapes & scientific floats, formatter interpolation/heredoc/shebang fixes, macro punning/guard/quote-splice hygiene, `OnceLock` prelude AST cache, split `parse/` & `unify/`, Trio concurrency edge-case & child-tree cancellation fixes (`make-queue`/`race`/`race-all`/`await-all`), pure zero-`mut` `std.supervisor`, bounded `Host::par_call` worker pool with atomic shared step budgets, static Host FFI typing + `HostBytecode` global fingerprint, `#[derive(Inject)]` generics & `Title-Kebab` support, async/`Session` `defer` unwinding, and `kk check --json`.
- [x] **Single-stack segmented continuation frames for `handle` / `restart` / `defer`** — unified all delimited control onto a flat non-recursive interpreter loop with O(1) tail-resumptive effects (zero per-handle child `Fiber` allocation) plus LIFO `defer`-unwinding `Exit` (`Fiber::exit_with_defers`).
- [x] **Zero external runtime dependencies across all 4 crates** — hand-rolled CLI parser (`crates/kikkoscript-cli/src/cli.rs`), zero-dep `NO_COLOR`/TTY-aware ANSI status formatting (dropped `colored`), zero-dep `PosixTermDriver` (`host_term.rs`), and zero-dep `kk lsp` JSON-RPC 2.0 server.
- [x] **`#![no_std]` + `alloc` compatibility invariant (`kikkoscript-common` & `kikkoscript`)** — additive `default = ["std", "derive"]`, pure-`core` fallback math (`vm/math.rs`), native `#![no_std]` RFC 8259 JSON builtins & `kikkoscript::json` codec, `#![no_std]` `.kkb` v2 bytecode codec, opaque uniform `Lock`/`LockGuard`, and pure `#![no_std]` unit tests executed on both crates in `flake.nix` and CI.
- [x] **Record pattern field punning & unambiguous inline macro expansion** — `{ target, amount }`, `{ target, .. }`, punned record updates `{ ..base, target }`, and inline macros after `if`, `else`, `defer`, `=`, `:=`, `->`.
- [x] **Macro expansion stack traces & provenance diagnostics** (`MacroOrigin` frames on `Span`, `Display for Syntax`, `kk check --json`).
- [x] **Zero-dependency LSP (`kk lsp`)** (side-table-backed diagnostics, unused-variable lint warnings, hover types/effects/docs, go-to-definition across sibling modules, completion, signature help, document symbols, format-on-save, bounded framing, shared `kikkoscript::json`).
- [x] **Live function redefinition in `kk repl`** (interactive patching mid-session without replaying side effects, plus `:type`, `:env`, `:reset`, `--sandbox`).
- [x] **v2.2 Core Overhaul, Separate Compilation & `.kkb` v2 Bytecode (Waves A–F)** — removed infix `~` and stale `qx`/`qqx`; added multi-parameter `trait`/`impl` with effect-row capture (`std.fmt` `Show`, `std.pred` `Accepts`, open `~~`); 16-byte `KkStr` (14B SSO + zero-copy `Arc<String>` slicing + retention guard); `TypedSideTable`-backed `inspect/`; fixed-width `.kkb` v2 bytecode with guarded `FieldAt`, multi-arg `CallN`/`TailCallN`/`CallSelfN`/`TailCallSelfN`, `PromptKind::OverApply`, and full `Lambda::verify_detailed()`; `ModuleInterface` + `CompiledModule` separate compilation with cached `PreludeSnapshot` (`303.9x` warm compile speedup) and 16 individually cached `std.*` modules.
- [x] **v2.2 Independent Security Re-Audit & Rust FOSS Critic Review (Waves G–H)** — remediated all 20 Wave G findings (`SEC-01`–`SEC-20`), grammar-trace capture amplification (`H-01`), parser reserved-ident choke point (`intern_user_symbol`), `Exec-Interactive` revocation, `symlink_jailed` `..` rejection, lazy-cursor JSON step/memory budgets, and LSP header caps (`docs/audits/2026-12-v2-2-security-infra-reaudit.md`, `VERDICT: PASS`); rewrote `kikkoscript-derive` with zero external deps + UI compile-fail tests, boxed thin errors (`<= 8B`/`<= 16B`), curated `lib.rs` facades, decomposed `Unifier`/`Host`/`Fiber`, replaced raw pointers in `vaporize.rs` with cursor indexing (`SST <= 64B`), consolidated integration tests + `.snap` snapshots, pinned MSRV `1.82` + `[workspace.lints]`, and added `ARCHITECTURE.md` (`docs/audits/2026-12-v2-2-rust-critic-review.md`, `VERDICT: PASS`, `9.61 / 10`).
- [x] **Raku Completeness & CLI/TUI/OS Standard Library** (`~~`, callable `Regex`, S05 lookbehind/inline adverbs/`proto`/`multi` `:sym<...>`, `TraceEvent`-driven `kk debug-grammar`, `#!` shebangs, `std.io`, `std.cli`, `std.term`, `std.path`, `std.fmt`, `std.pred`, extended `std.os`/`Dir-Cap`, and full `kk run` confinement flags including `--allow-exec-interactive` and `--allow-exec-env`).

### Remaining Compiler, VM & Tooling Work
- [x] **Gate 11a-0 — Read-Only Generic Type Syntax Panel, Congruency Dossier, Holm-Tarver-Wall Panel & Core Bloat Audit** *(`6cae98d`, `docs/logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md`: signed off on `(C2) Box[a]` + `List[a]` + mandatory `for`, Full Holm minimalism keeping inline `:: Type`, Option I `if`/`if-let`/`when-match` `do ... [else ...] end` retiring `then`, Option A retiring all constructorless `opaque type` aliases & contracts, and `-7.6k..-9.8k` prod LOC cleanup plan across Waves 11a + 11b)*.
- [x] **Wave 11a — `unify/` Prep Hygiene, `(C2)` & `do...end` Overhaul, Full Holm Indexing Fix, Explicit `opaque type`, REPL/LSP DX & Collision Audit** *(`2879c7e`..`9eef0a2` + Pass 3: Pass 1 prep hygiene `-2,884` prod LOC unifying `unify/walk.rs`, `unify/cost.rs`, 3 intra-file twins, and deleting all 8 legacy migration shims; Pass 2a retiring all constructorless `opaque type` aliases & contracts `-1,423` prod LOC; Pass 2b `(C2) Box[a]` + `List[a]` + mandatory `for` in `impl`; Pass 2c Option I pure `do ... [else ...] end` for `if`/`if-let`/`when-match` retiring `then`; Pass 2d1 Full Holm `list-get` congruency across `std_cli.kk`/`std_json.kk`/`std_ii.kk`/`std_supervisor.kk`, standalone REPL `f :: T` buffering, LSP `"typeParameter"`, 7 parser / 4 Tree-sitter collision fixes, and `(code :: Int)` on `std.io.exit`; Pass 2d2 `.0`/`.0.1` `TupleIndexConstraint` + Option 2 Pattern `|` or-patterns with 0 new `.kkb` opcodes; 18-round delta-scoped dual `PASS (0C/0H)` audit; Pass 3 8-panelist Full-Holm review signed off 8/8 in `docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`)*.
- [ ] **Wave 11a Pass 3 Tier 1 Pre-`Edition 2026` Full-Holm Polish Candidates** *(zero-syntax library, formatter, and macro hygiene bundle recommended 8/8 in `docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`)*:
  - Fix `crates/kikkoscript/src/format.rs::should_continuation_indent` nested-ADT `|` dedent bug (`TypeMode::TypeDeclBody` instead of `delim_stack.is_empty()`), check `std_spec.kk::explain-str` `~` alignment, and drop leftover parens on `std_supervisor.kk::Child-Slot`.
  - Complete orthogonal `List` verbs (`list-last`, `list-get-or`, `list-slice`, FBIP `list-set`/`list-update` retiring `std_supervisor.kk::list-set-at` and O(N) `reverse` hacks in `std_cli.kk::get-opt` / `examples/kikko-fleet-tui.kk::run-headless-demo`) and resolve `prelude.kk::map-map` docstring/body mismatch vs `update-vals`.
  - Upgrade `std_json.kk::get-in` to `List[String | Int] -> Json -> Option[Json]` for object+array traversal.
  - Dogfood `|?>`, `.0`/`.1`, and `|` or-patterns across `prelude.kk`, `std_*.kk`, and `examples/*.kk`; fix stale `{ ... | r }` docstrings in `std_ord.kk`, `std_stream.kk`, and `docs/api.md`; align `prelude.kk::Token-Tree` with `compiler/expand.rs::encode_spanned_tree` and deduplicate `prelude.kk` macro helpers; decide on retiring twin exports in `std_path.kk` / `std_grammar.kk`.
- [ ] **Rustacean Onboarding Guide (`docs/coming-from-rust.md`)** *(deferred out of near-term waves alongside the formal core spec: cover Lisp `;` comments, exact `Rat` decimals vs `Float`, Raku S05 regexes vs Rust `regex`, `=` vs `:=`, `as` postfix aliases vs `@`, `|>` precedence, pure-by-default annotated arrows, `mut` shared-cell closure capture, generic type syntax & explicit-constructor `opaque type`, UTF-8 byte vs UAX #29 grapheme indices, macro sub-expression parenthesization, and v1 pattern omissions)*.
- [x] **Pattern `|` Or-Patterns (Option 2: Same-Line, Nested & Stacked Cross-Line `| A\n| B -> ...`)** *(shipped in Wave 11a Pass 2d2 `6f8afc3`, hardened through Audit Rounds 1–18 `9eef0a2`, 0 new `.kkb` opcodes; refutable positions only, Rust-style `(A | B) as x`, parens for `(x :: Int) | (x :: String)` across parser, hoister, Maranget exhaustiveness, Castagna narrowing, Vaporization, compiler, formatter, LSP, and editors)*.
- [x] **Deferred `TupleIndexConstraint` for unannotated `.0` / `.0.1` / `.coords.1` tuple accessor sections** *(shipped in Wave 11a Pass 2d2 `6f8afc3`, `compiler/unify/traits.rs::DeferredTupleIndex`, enabling unannotated `pairs |> map .0`, `nested |> map .0.1`, and `users |> map .coords.1` identically to `.active` / `.name`)*.
- [ ] **Hybrid LTM-DFA + PEG Grammar Bytecode VM (`kikkoscript-common/src/regex/`, Two-Stage Cutover)** *(Phase 1: LPeg-style flat backtracking VM with explicit heap backtrack stack eliminating `MAX_CPS_DEPTH = 256` forever + zero-overhead `const TRACE: bool` for `kk debug-grammar`, ~4–8x speedup; Phase 2: declarative-prefix LTM byte-transition DFA tables with strict state/byte caps and VM fallback, ~8–15x speedup for Helix `IncrementalHighlighter`; verify >= 5e7 cumulative differential parity soak against old recursive `Matcher`, then delete old ~8.1k LOC `matcher/` and keep DFA-on vs. DFA-off as the permanent fuzz oracle; zero `.kkb` v2 wire-format churn)*.
- [x] **Post-Wave-9b Deferred Hardening Notes** *(closed in Wave 11a Pass 2d1 `3fec795`: `inspect/hover.rs` per-entry 4096 B / cumulative 512 KiB caps + `Scheme::format_capped`, `hybrid/subtype.rs::{check_subtype_record_record, check_subtype_variant_variant}` shared-label metering, and `solve.rs::add_effect_tag` metering)*.
- [ ] **Wave 11a Audit Non-Blocking & Pre-Existing Out-of-Diff Backlog** *(routed out of Wave 11a per Section 2 Convergent Audit Contract)*:
  - `compiler/unify/hybrid/narrow.rs`: meter Case 5 fallbacks (`pattern_domain_against_inner` -> `pat_can_match_ty_conservative_metered` / `pattern_exact_lit` + `ty_exact_lit_outcome_metered`, returning consumed steps to `enter_set_match_arm`, `R18-A-M1`), switch `is_irrefutable_for_ty_ref` from `pattern_exact_ty` to zero-copy `pattern_exact_lit` (`R18-A-L1`), meter Case 4 `narrow_ty_by_exact_lit`, tighten Case 6 `st.remaining` / `synthesize_pattern_target_ty` deep clones, and render empty closed records as `{}` in `fmt_portable`.
  - `compiler/unify/hybrid/{subtype.rs, check.rs}` & `compiler/unify/{solve.rs, infer.rs, decls.rs}`: charge `str_cost` on direct `(Ty::Singleton, Ty::Singleton)` equality in `check_subtype_inner` and `unify_inner`; add per-pair `ty_dag_cost_capped` metering in right-intersection `(lhs, Ty::Intersection)` and `check_subtype_inter_inter`; charge `merge_rcs` `homogeneous` fan-out clones in `solve.rs::bind_ty_var`; meter `check.rs::{refine_expr_ty_shallow, apply_intersection_arrows}`; fix `infer.rs::Unifier::clamp_wanted_from` `prev_sm_len` compaction indexing; meter `solve.rs::enforce_deep_merge_closed`, `unify::mod::box_mono_ty` `Ty::Skolem` name length cap, `decls.rs::instantiate_adt_ctor` pre-debit clone, and remove `solve.rs::is_bare_label_ctor` `.unwrap()`.
  - `compiler/exhaust.rs`: guard `(Ctor::Tuple(n), Ty::Tuple(elems))` length in `ctor_arg_types`, check `Pat::TypeGuard` on single-member record scrutinee, avoid double `resolve_adt_ctors` in `is_record_col_ty` / `prepare_record_col`, and walk keys directly in `MemberFilterInfo::new`.
  - `session.rs`, `prelude.kk`, & `format.rs`: align `session.rs::is_balanced_input` `do`/`end` punning exemptions with `Reader::is_do_opener`/`is_end_closer`; match all four `Op*` variants in `prelude.kk::when-pipe`; evaluate `TokenTree`-guided `format.rs` simplification (`Pass 3 T2.1`) post-Wave-11b.
- [ ] **Uniform Collection Protocols (`trait Lookup[coll, key, val]` / `trait Sized[coll]`)** *(deferred to `v1.1+` per Pass 3 T2.2 — additive library module once third-party `umibudo` collections justify polymorphism over monomorphic O(1) primitives)*.
- [ ] **Arbitrary-precision `BigInt` + `BigRat` numeric tower extension** *(deferred until post-`v1.0`; must upgrade `Rat` from `i128/u128` alongside `BigInt` to preserve integer-to-exact-decimal arithmetic closure)*.
- [ ] **Polymorphic aborting / typed custom effects (`effect Name :: Arg -> Never` / `Arg -> Ret`)** *(deferred to `v1.1` alongside general typed effects; 1-line `Int` annotation on `std.io.exit` covers immediate safety pre-`v1.0`)*.
- [ ] **Rank-2 scoped effect lifetimes** *(post-`v1.0` architectural upgrade enabling first-class lexically scoped effect capabilities without dynamic escape-payload tracking)*.
- [ ] **Typed sequence / `[Token-Tree]` / `Bytes` grammar & parser combinators** *(deferred post-`v1.0` as an external `umibudo` package over direct-style `(src, Int)` cursors; revisit macro `[Token-Tree]` only after aligning `expand.rs` token encoding and staged macro imports)*.
- [ ] **Formal core language specification** *(deferred out of near-term waves / post-`v1.0` alongside mechanized soundness proof)*.
- [x] **Portable Core `.kkb` ISA separation from VM-internal peephole superinstructions** *(all 16 interpreter-local peephole fusions are de-fused on `.kkb` encode, rejected on `.kkb` decode by `Lambda::verify_portable_core`, and re-fused at load time via `Lambda::fuse_superinstructions`)*.
- [x] **Type-specialized arithmetic opcodes (`AddInt`, `LessInt`)** *(evaluated via CPU flamegraphs in Wave 10 `docs/logs/2026-12-19-wave10-profile-guided-optimization.md`: deliberately declined because polymorphic integer fast-paths + `MoveAdd`/`MoveSub` + tuple worker-wrapper flattening + zero-pop `TailCallSelfN` achieved 5.00x on `vm_tco_sum_50k` and 2.06x on `vm_fib_24` while untrusted `.kkb` v2 safety still requires runtime tag checks)*.
- [x] **Cross-construct & inter-procedural `Opcode::Move` (`sink`) Vaporization** *(Wave 10: closed all three `O(N^2)` seams across failed `match`/`handle`/`restart` arm bindings, dead-base `RecordUpdate` `TakeField`/`TakeFieldAt` field moves, and strictly one-shot `ScopedHandle`/`ScopedRestart` by-move body captures, preserving `Arc::strong_count == 1` across helper calls)*.
- [x] **Evaluate persistent HAMT / RRB-vector structural sharing** *(evaluated in Wave 10 via `shared_map_10_branches_2k` (`1.58 ms`) and unique-owner FBIP benchmarks: retained `Arc::make_mut` + `ListSlice` + `BTreeMap`/`BTreeSet` for deterministic ordering, O(1) slicing, and zero hash-DoS surface)*.
- [ ] **External `v0.9` -> `v1.0` Release Bake**: Run the 6 `fuzz/` targets to `>= 10^8` corpus executions on CI hardware, conduct public RC soak period, sign reproducible release binaries, and publish to crates.io.

---

## Tier 3 — Gated on Tier 0 (Completed)

- [x] **Resolved dual prelude naming** into one canonical kebab-case vocabulary (`first`, `rest`, `count`, `nth`, `reduce`, `reduce-right`, `flat-map`, `any`, `all`, `compose`, `constantly`, `flip`).
- [x] **Final `protocol` dispatch model** — retired dynamic mutable protocols in favor of static single-parameter traits (`trait` / `impl`) elaborated to plain immutable records of functions.
- [x] **Module visibility & unforgeable invariants** — implemented `@pub { ... }` / `@pub use ...` private-by-default file modules, `opaque type` / `opaque record` module sealing, and `where` boundary contracts.
- [x] **`Record` vs. `Map` separation** — nominal `record Name = { ... }` for fixed domain schemas, bare `{ :key val }` persistent maps + callable `:ns/name` keywords + `#{...}` callable sets + `std.map` selectors/nested paths.

---

## Tier 4 — Umibudo Package Manager & Long-Term Formalization

- [x] **Hardened `umibudo` package manager (`Umibudo.toml` + `Umibudo.lock`)** — Git-native, 40-hex commit-pinned & local `path = "..."` dependencies (zero central registry server), `--` flag-injection barriers, URL scheme allowlisting, symlink rejection, FIPS 180-4 SHA-256 content-tree lockfile verification, and `[package] edition = "2026"` validation cooperating with Nix flake inputs.
- [ ] **Mechanized soundness proof of the frozen formal core** *(builds atop the pre-`v1.0` formal core specification)*.
