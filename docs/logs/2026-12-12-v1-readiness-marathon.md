# KikkoScript v1.0 Readiness & Hardening Marathon Log (2026-12-12)

> **Session Goal**: Execute Waves 1–4 of the KikkoScript real-world readiness
> roadmap alongside all remaining v1.0 security audit items, maintaining all
> architectural invariants (`#![forbid(unsafe_code)]`, `#![no_std] + alloc` on
> core crates, zero external runtime dependencies, `size_of::<Data>() <= 24`,
> zero `mut` in `prelude.kk`, zero exclamation marks in prose/docs/comments,
> and clean `nix flake check` exit `0`).
>
> **Starting Commit**: `ad91584` (`master`).

---

## Phase 0 — Research, Design Audit & Execution Plan (06:16–06:22 UTC)

### Key Architectural Decisions Made Before Coding
1. **Standard Library Alignment with Isaac Clayton's Passerine Vision**:
   - Researched Isaac Clayton's Passerine/Aspen design notes: Passerine intentionally stays minimalist like Lua/Scheme/OCaml — a compact VM, lean pure-language prelude, algebraic effects for host capabilities, Rust FFI for heavy libraries, and Aspen (`umibudo`) for external packages.
   - Decision: Do **not** bloat `prelude.kk` or core `kikkoscript` with `std.csv`, `std.path`, `std.fmt`, or OS/hardware-specific privacy modules (`pledge`, webcam/mic/fingerprint kill-switches, RAM wipe, MAC randomization).
   - Instead:
     - Keep core `#![no_std]` capability additions minimal and universal: add `kernel::ClockNow` / `kernel::ClockMonotonic` (`Host::with_clock()` / `Host::with_fixed_clock(...)`), matching `kernel::Random` (`Host::with_seed`).
     - Ship `std.json` as a lazily-loaded pure-`.kk` module (`crates/kikkoscript/src/std_json.kk`, mirroring `std_concurrency.kk` with zero VM opcodes and zero cost unless referenced), serving as the universal structured-document interchange layer for Kikko and CLI tools.
     - Demonstrate CSV/Nix config transformation, cooperative TCP/HTTP health checking, and Kikko's two-layer security/privacy architecture (typed declarative policy ADTs + `where` contracts + host-defined `#[derive(Effect)]` capabilities) via real-world programs in `examples/` and `umibudo` packages.
2. **Fiber-Owned Upvalue Cycle Reclamation (H1 Remainder)**:
   - Designed a 100% safe-Rust (`#![forbid(unsafe_code)]`, `#![no_std] + alloc`) exact internal-vs-external reference counter + reachability sweep triggered in `Fiber::drop` over weak references to `Upvalue::Strong` cells allocated during that fiber's execution.
   - Guarantees zero false positives for closures escaping a dropped fiber (including closures inside shared `Arc` containers) while deterministically breaking and reclaiming all unreachable `mut` closure reference cycles.
3. **Commit Sequence**:
   - **Commit 1 (Security Wave 3A, `1439b38`)**: Upvalue cycle reclamation, Tarjan `O(V + E)` SCC in `compile.rs`, proportional step charges on `O(N)` builtins, `Host::with_macros(bool)`, subprocess timeout + clean env allowlist, CLI `--sandbox`/`--allow-shell`, and `SECURITY.md`.
   - **Commit 2 (Security Wave 3B, `646adc0`)**: 6-target `fuzz/` `cargo-fuzz` workspace + deterministic offline `fuzz_smoke.rs` suite.
   - **Commit 3 (Wave 1, `b572aaa`)**: `kernel::Clock` capabilities, lazy pure-`.kk` `std.json`, and 3 real-world dogfooding examples + tests.
   - **Commit 4 (Wave 2A, `39e51d4`)**: Macro-expansion provenance traces in `Syntax` diagnostics + live function redefinition and `:env`/`:reset` in `kk repl` / `Session`.
   - **Commit 5 (Wave 2B, `3ea2993`)**: `kk lsp` zero-dep JSON-RPC 2.0 stdio LSP server (`inspect::analyze_document` hover/definition/symbols/diagnostics/formatting) + TextMate and Tree-sitter editor grammars.
   - **Commit 6 (Waves 2C & 3C, `996075d`)**: `docs/reference.md`, `docs/embedding-rust.md`, zero-dep `benches/vm_bench.rs`, and `docs/benchmarks.md`.
   - **Commit 7 (Wave 4)**: `umibudo` local-path & commit-pinned git dependency resolver + `Umibudo.lock` (`kk fetch` / `kk lock`), `.github/workflows/ci.yml`, `docs/stability.md`, Epic 0002 update, `flake.nix` update, and final `nix flake check`.

---

## Execution Log

### Commit 1 — Security Wave 3A (Complete)
- **Fiber Upvalue Cycle Collector (`crates/kikkoscript/src/vm/fiber/mod.rs`)**: Tracked `Weak<Lock<Option<Data>>>` handles on `Fiber::allocated_upvalues` and implemented an exact internal-vs-external reference accounting + transitive reachability sweep in `Drop for Fiber`. Verified zero-leak reclamation of direct self-referential and mutual `mut` closure cycles while preserving escaping `mut` closures returned to `Host`.
- **Iterative Tarjan SCC (`crates/kikkoscript/src/compiler/compile.rs`)**: Replaced `O(N^4)` pairwise `can_reach` in `analyze_scope_cycles` with iterative `O(V + E)` Tarjan SCC (`tarjan_scc_iterative`). Caught and fixed a `#![no_std]` `BTreeMap` incompatibility (`HashMap::with_capacity` -> `HashMap::new`).
- **Proportional Builtin Step Charging (`crates/kikkoscript/src/vm/fiber/{mod,builtins}.rs`)**: Added `Fiber::charge_work_steps(units)` (`units / 64`) across string, map, set, list, byte-buffer, and f64-array `O(N)` primitives.
- **Host & Subprocess Hardening (`compiler/expand.rs`, `prelude.rs`, `kernel/mod.rs`, `host.rs`)**: Added `Host::with_macros(bool)`, `Host::with_exec_timeout(Duration)`, `Host::with_exec_env_allowlist`, and `Host::with_exec_env_map` backed by concurrent supervised pipe draining in `kernel::run_command_bounded_with_timeout`.
- **Safe-by-Default CLI & Threat Model (`kikkoscript-cli/src/{cli,main,run,repl}.rs`, `SECURITY.md`)**: Disabled `Exec-Shell`/`Exec` by default in `kk run` and `kk repl` (requiring `--allow-shell`), added `--sandbox` mode, and published root `SECURITY.md`.
- **Verification**: Full workspace `cargo test`, both `--no-default-features` `#![no_std]` checks, and 5 new regression tests in `security_audit_regressions.rs` all passed with `-D warnings`.

### Commit 2 — Security Wave 3B: Continuous `cargo-fuzz` Workspace (`fuzz/`) & Offline Smoke Suite (Complete)
- Created standalone `fuzz/` workspace (excluded from main workspace in root `Cargo.toml`) with 6 `#![forbid(unsafe_code)]` `libfuzzer-sys` targets: `fuzz_lex_read`, `fuzz_parse_expand`, `fuzz_typecheck`, `fuzz_bytecode_verify_vm`, `fuzz_regex_grammar`, and `fuzz_format_idempotent`, plus `fuzz/README.md`.
- Added offline deterministic `proptest` mirror in `crates/kikkoscript/tests/fuzz_smoke.rs` exercising all 6 fuzz invariants plus systematic verified-bytecode VM fuzzing inside every `cargo test` and `nix flake check`.
- **Two real bugs immediately caught and fixed by `fuzz_smoke.rs`**:
  1. `fuzz_smoke_4_bytecode_verifier_and_vm_never_panic` found minimal counterexample `decls = 1, ops = []` where `Fiber::drive_loop` checked `has_value_above_frame()` instead of `has_value_above_locals(decls)` at EOF, popping an uninitialized local slot and panicking at `vm/slot.rs:55`. Fixed via `Stack::has_value_above_locals`.
  2. `fuzz_smoke_6_formatter_is_crash_free_and_idempotent` found minimal counterexample `": : |"` where `format_source` glued adjacent operator tokens (`:` + `:`) into `::`, changing the re-lexed token stream on pass 2. Fixed in `format.rs::needs_space_between` by preserving separation between adjacent operator tokens.

### Commit 3 — Wave 1: Minimalist Isaac-Clayton Stdlib (`kernel::Clock` + Lazy `std.json`) & Real-World Dogfooding Examples (Complete)
- **Capability-Gated Clock (`kernel/mod.rs`, `host.rs`)**: Added `#![no_std]` `ClockNow` (`Clock-Now`) and `ClockMonotonic` (`Clock-Monotonic`) algebraic effects with `Host::with_clock()` (std wall/monotonic ms) and `Host::with_fixed_clock(epoch_ms, mono_ms)` (deterministic offline replay).
- **Lazy Pure-`.kk` `std.json` (`crates/kikkoscript/src/std_json.kk`, `prelude.rs`, `session.rs`)**: Added RFC 8259 JSON parser, compact/pretty serializers, and typed accessors (`Json` ADT, zero `mut`, depth cap 64, O(N) `ListSlice` scanning), lazily loaded and cached only when referenced and cleanly composed with `std.concurrency` inside a single `std = mod { ... }` record.
- **Real-World Dogfooding Examples (`examples/`, `tests/examples_dogfood.rs`)**:
  1. `examples/config-transformer.kk` (CSV + JSON + Nix config transformer with `where` contracts and Castagna `[&]` tier dispatch).
  2. `examples/tcp-health-cli.kk` (cooperative multi-endpoint TCP health checker combining `std.concurrency`, non-blocking TCP sockets, `Clock-Monotonic`, and `std.json`).
  3. `examples/kikko-privacy-policy.kk` (two-layer Kikko OS privacy/security policy demonstrating typed declarative ADTs + Raku `<xdigit>` MAC-address `where` contracts + host-defined `Pledge`/`Apply-Privacy-Policy` effects + `HostBytecode` + offline `EffectTrace` replay).
- **Ergonomic Bug Caught & Fixed During Dogfooding (`compiler/unify/{hybrid,infer}.rs`)**: `replicas: Int = match ... { | 'prod' -> tier 'prod' | ... }` previously rejected distinct singleton branch returns (`3` vs `2`) even under an explicit `: Int` annotation because `ty_needs_bidirectional` returned `false` for concrete base types (`Int`, `Bool`, `String`). Extended bidirectional `check_expr` dispatch for explicit `Int`/`Bool`/`String` annotations on control-flow/list expressions; verified against `hybrid_type_system` and `soundness_fuzzer`.

### Commit 4 — Wave 2A: Macro-Expansion Provenance Traces & Live Function Redefinition in `kk repl` (Complete)
- **Macro-Expansion Provenance Traces (`kikkoscript-common/src/span.rs`, `compiler/expand.rs`, `compiler/syntax.rs`, `kikkoscript-cli/src/check.rs`)**:
  - Added `MacroOrigin { macro_name, call_site }` and shared `Option<Arc<MacroOrigin>>` tracking on `Span` (preserving structural `PartialEq`/`Eq` on `(source, offset, length)` and propagating the deepest provenance across `Span::combine`), plus `Span::start`, `Span::source`, `Span::with_macro_origin`, `Span::with_shared_macro_origin`, `Span::macro_origin`, and depth-capped `Span::macro_trace`.
  - Updated `Expander::invoke_macro` to allocate one shared `Arc<MacroOrigin>` per expansion and recursively stamp every token in `apply_hygiene`'s output so parse, hoist, and HM/Castagna type errors automatically carry the full innermost-to-outermost macro provenance chain.
  - Updated `Display for Syntax` to append `note: in expansion of macro \`<name>\` at <path>:<line>:<col>` frames and added `"macro_trace":[...]` to `kk check --json` diagnostic notes.
- **Live Function Redefinition & REPL Ergonomics (`crates/kikkoscript/src/session.rs`, `kikkoscript-cli/src/repl.rs`)**:
  - Added `Session::user_bindings`, `Session::is_mutable`, and `live_fn_defs` tracking so redefining a pure top-level function (`f = x -> ...`) automatically rebinds dependent functions (`g = x -> f x * 2`, `h = x -> g x + 1`) in definition order without replaying any runtime IO effects.
  - **Two bugs caught and fixed by `tooling_and_diagnostics.rs`**:
    1. When `f` changed signature (`Int -> Int` -> `String -> String`), blindly rebinding an incompatible dependent (`g = x -> f x * 2`) poisoned `type_history` for subsequent `:type` queries; fixed by gating each dependent rebind through `typecheck_with_tail`.
    2. Removing an earlier function name directly from `symbols` in `typecheck_with_tail` shrank `symbols.len()`, causing `Parser` (`SharedSymbol(self.symbols.len())`) to alias a freshly interned symbol onto an existing variable (`captured`). Fixed by moving shadowed names to un-lexable tombstone keys (`name#shadowN`) so `symbols.len()` remains strictly monotonic.
  - Added `:env` (prints sorted user-defined bindings with `mut` markers and inferred types, excluding prelude/std) and `:reset` (alias for `:clear`) to `kk repl`.
- **Verification**: `tooling_and_diagnostics` (4 tests), `kikkoscript-cli` (19 tests), `doctests` (zero-exclamation-mark invariant), and both `--no-default-features` `#![no_std]` checks passed with `-D warnings`.

### Commit 5 — Wave 2B: `kk lsp` Zero-Dep LSP Server & Editor Syntax Grammars (Complete)
- **Compiler Document Inspection API (`crates/kikkoscript/src/inspect.rs`, `prelude.rs`, `compiler/unify/mod.rs`, `lib.rs`)**:
  - Added `#![no_std] + alloc` `kikkoscript::inspect::analyze_document(Arc<Source>) -> DocumentAnalysis` backed by the cached post-prelude `Hoister` + `Unifier` baseline under `feature = "std"` and `Unifier::check_for_inspect` under `no_std`.
  - Extracts LSP 0-based UTF-16 `TextRange` diagnostics (including nested `MacroTraceFrame` stacks), top-level `DocumentSymbolInfo` entries (`Function`, `Variable`, `Module`, `Type`, `Trait`, `Effect`, and pre-expansion `Macro`), inferred type/effect hover signatures (`HoverEntry`) across user definitions, local parameters, and prelude calls, and hoisted `UniqueSymbol` go-to-definition links (`DefinitionLink`) — preserving partial hover and outline results even when a later statement has a type error.
- **Zero-Dependency JSON-RPC 2.0 LSP Server (`crates/kikkoscript-cli/src/lsp.rs`, `cli.rs`, `main.rs`)**:
  - Added `kk lsp` over stdio with a self-contained RFC 8259 JSON parser/serializer (depth-capped at 64, payload-capped at 16 MiB) implementing `initialize`, `initialized`, `shutdown`, `exit`, `textDocument/didOpen`, `textDocument/didChange`, `textDocument/didClose`, `textDocument/publishDiagnostics`, `textDocument/hover`, `textDocument/definition`, `textDocument/documentSymbol`, and `textDocument/formatting` (`kikkoscript::format_source`).
  - Verified end-to-end over in-memory JSON-RPC streams in `lsp::tests::lsp_end_to_end_initialize_diagnostics_hover_definition_symbols_and_format`.
- **Editor Grammars (`editors/`)**:
  - Added TextMate grammar `editors/vscode/syntaxes/kikkoscript.tmLanguage.json` and `editors/vscode/language-configuration.json` (validated as strict JSON), Tree-sitter grammar `editors/tree-sitter-kikkoscript/grammar.js`, and Neovim/Helix/VS Code setup guide `editors/README.md`.
- **Verification**: `tooling_and_diagnostics` (5 tests), `kikkoscript-cli` (20 tests), `doctests` (zero-exclamation-mark invariant), and both `--no-default-features` `#![no_std]` checks passed with `-D warnings`.

### Commit 6 — Waves 2C & 3C: Language Reference Manual, Rust Embedder's Guide & Zero-Dep Benchmark Suite (Complete)
- **Concise Language Reference Manual (`docs/reference.md`)**: Documented lexical structure, the exact 15-level Pratt operator precedence table (from `compiler/parse/mod.rs`), strict call-by-value evaluation and `mut` / `defer`, data types and Maranget pattern matching, Hybrid B + Castagna types and `where` contracts, static `trait`/`impl`, algebraic effects/conditions/restarts, `mod`/`use`, hygienic `macro`/`quote`, Raku S05 regexes/grammars, and prelude + lazy `std.concurrency` / `std.json`. Wired `docs/reference.md` directly into `crates/kikkoscript/tests/doctests.rs` so all 9 embedded `kk` blocks execute on every test run and are checked by the zero-exclamation-mark invariant.
- **Rust Embedder's Guide (`docs/embedding-rust.md`)**: Documented `Host::sandbox`, `#[derive(Inject)]`, `HostModule`, `#[derive(Effect)]`, all 11 built-in capability builders (`with_io`, `with_seed`, `with_clock`, `with_fixed_clock`, `with_env_map`, `with_read_root`, `with_tcp_allowlist`, `with_exec_allowlist`, `with_shell`, `with_exec_timeout`, `with_exec_env_allowlist`), `HostBytecode`, `par_call`, `EffectTrace` record/replay, and `#![no_std] + alloc` embedding.
- **Zero-Dependency Benchmark Suite (`crates/kikkoscript/benches/vm_bench.rs`, `docs/benchmarks.md`)**: Added `[[bench]] name = "vm_bench" harness = false` measuring startup, recursive/TCO VM throughput, Perceus FBIP CoW `List`/`Map` reuse, `std.json`, Raku S05 grammars, `std.concurrency` bounded queues, and `Data`/`Slot` byte sizes (`24` / `24`). Executed in release mode and recorded measured baselines in `docs/benchmarks.md` (`prelude_warm_typecheck`: `201.0 us`, `vm_tco_sum_50k`: `10.9 ms`, `fbip_cow_list_push_5k_unique`: `2.94 ms`, `raku_grammar_parse_200x`: `1.99 ms`, `std_concurrency_queue_200_msgs`: `3.55 ms`).
- **Verification**: `doctests` (including all 9 new `docs/reference.md` doctests and zero-exclamation-mark invariant across all new docs), release `cargo bench --bench vm_bench`, and both `--no-default-features` `#![no_std]` checks passed with `-D warnings`.

### Commit 7 — Wave 4: `umibudo` Dependency Resolver & Lockfile, CI Matrix, Stability Contract & Final Verification (Complete)
- **Umibudo Dependency Resolver & Deterministic `Umibudo.lock` (`kikkoscript-common/src/module.rs`, `kikkoscript-cli/src/{manifest,deps,cli,main,run,check}.rs`)**:
  - Added `Module::with_name` on `kikkoscript_common::Module` so external package dependencies mount cleanly under their declared kebab-case import name (`use math-lib.triple`) while preserving real filesystem source paths in diagnostics.
  - Extended `Manifest` (`Umibudo.toml`) with `DependencySpec::Path { path }` and `DependencySpec::Git { git, rev }`, enforcing exact 40-character hexadecimal commit SHA pinning (explicitly rejecting floating `branch`/`tag` refs, short SHAs, and option-injecting URLs starting with `-`).
  - Added `crates/kikkoscript-cli/src/deps.rs` with zero-dependency FIPS 180-4 SHA-256 package tree hashing (tested against standard FIPS test vectors), cycle detection, `.umibudo/deps/<name>-<rev12>/` checkout caching, tamper-detecting `Umibudo.lock` serialization/verification, and `kk fetch` / `kk lock` subcommands integrated into `kk run` (sandbox offline-only), `kk check`, and `kk test`.
  - Verified end-to-end with unit tests covering local path deps + tamper detection AND real temporary `git init` repos pinned to a 40-hex commit SHA.
- **Cross-Platform CI & Nix Flake Hardening (`.github/workflows/ci.yml`, `flake.nix`)**:
  - Added GitHub Actions matrix covering Linux (`x86_64`, `aarch64`), macOS, Windows, `wasm32-unknown-unknown` (`--no-default-features`), `#![no_std]` core crates, `fuzz_smoke` + `soundness_fuzzer`, `cargo bench --no-run`, and `nix flake check`.
  - Updated `flake.nix` `fileset` to include `./SECURITY.md`, `./docs`, `./editors`, and `./examples`, added `nativeCheckInputs = [ pkgs.git ]`, and added `cargo bench --offline --no-run -p kikkoscript` to `postCheck`.
- **Stability Contract & Roadmap Closure (`docs/stability.md`, `docs/epics/0002-hardening-types-and-structured-concurrency.md`)**:
  - Authored `docs/stability.md` specifying the `1.x` surface grammar freeze and edition mechanism, prelude/lazy-`std` guarantees, Rust FFI SemVer policy, internal bytecode versioning policy, MSRV commitment, and `v0.1` -> `v0.9` -> `v1.0-rc1` -> `v1.0.0` release playbook.
  - Updated Epic 0002 Track A and Track B milestones to reflect completion of Waves 1–4 and all security audit items.
- **Final Verification Gate**:
  - `RUSTFLAGS='-D warnings' cargo test -j 2 --workspace -- --test-threads=1` -> passed (0 failures, 0 warnings).
  - `RUSTFLAGS='-D warnings' cargo check -j 2 -p kikkoscript-common --no-default-features` -> passed.
  - `RUSTFLAGS='-D warnings' cargo check -j 2 -p kikkoscript --no-default-features` -> passed.
  - `RUSTFLAGS='-D warnings' cargo bench --no-run -p kikkoscript` -> passed.
  - `kk test` on `docs/learn-kikkoscript-in-y-minutes.md` (19 passed, 1 ignored), `docs/bidirectional-types.md` (1 passed), and `docs/reference.md` (10 passed) -> all passed.
  - `timeout 300 nix flake check --max-jobs 1 --cores 2` -> exited `0` (`aarch64-linux`, full workspace tests + both `#![no_std]` checks + offline `cargo bench --no-run` + clean binary install).
