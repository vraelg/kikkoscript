# KikkoScript Language, Prelude, and Rust FFI Stability Contract

This document specifies what KikkoScript freezes at `v1.0.0`, how evolution works after `v1.0`, and the release checklist governing the path from `v0.1` through `v1.0.0`.

## 1. Surface Grammar Freeze and Editions

- **Core Grammar Integrity Invariant**: KikkoScript maintains a single minimal surface grammar across all `1.x` releases, including lowercase `true`/`false` booleans, unified `;` line comments (including inside `/regex/` and `grammar` blocks), `#_` structural discard, `#{...}` sets (with compile-time duplicate-literal detection), `#:ns{...}` auto-namespaced maps, Raku-tier multi-quote dedenting strings (`"""..."""`, `'''...'''`, `${= ... =}`), strict operator roles (`+`/`-` numeric, `~` strings, `++` sequences), and language-wide whitespace-sensitive operator spacing with tight prefix unary `-`/`+`/`.`. Any valid `1.0` program remains syntactically valid and preserves its runtime semantics across all `1.x` minor releases.
- **Edition Mechanism**: Breaking surface-syntax changes (new reserved keywords or precedence adjustments) are prohibited inside `1.x` and may only be introduced behind an explicit `[package] edition = "<year>"` opt-in in `Umibudo.toml` (and matching `Host::with_edition(...)` option), with earlier editions continuing to compile cleanly on newer `1.x` toolchains.
- **Canonical Formatter (`kk fmt`)**: `kikkoscript::format_source` is guaranteed to be crash-free and idempotent (`format(format(s)) == format(s)`).

## 2. Type System, Effects, and Runtime Semantics

Frozen across `1.x`:
- **Hybrid B + Castagna Static Type System**: Strict Hindley-Milner inference, declared nominal `record`s with Leijen Scoped Labels row projection, opt-in `A | B` unions, `A & B` function intersections, `not A` negation, first-class `:keyword` and singleton literals, flow-sensitive occurrence typing, Maranget pattern exhaustiveness, static single- and multi-parameter `trait` / `impl` dictionary elaboration with effect-row capture, `opaque type` / `opaque record` module sealing, and `where` boundary contracts.
- **Koka Effect Rows and Conditions**: Closed (`can ()`, `can Eff`) and open (`can (Eff, ..e)`) effect rows, `effect`, `handle ... with [k] do ... end`, `handler [k] do ... end`, `on-effect`, `on-raise`, `on-warn`, `on-restart`, `restart ... with do ... end`, `raise`, `warn`, `defer`, and `:keyword` conditions & restarts (`:ns/name`, `:use-value`, `err.restart`, `err.try-restart`, `err.has-restart`, `err.restarts`, `k.resume`, `k.decline`).
- **Evaluation Model**: Strict left-to-right call-by-value, immutable-by-default bindings with explicit `mut` / `:=`, hygienic token-tree `macro` / `quote`, and deterministic `Fiber` drop reclamation of `mut` upvalue cycles.
- **Memory Layout Invariants**: `size_of::<KkStr>() == 16`, `size_of::<Data>() <= 24`, `size_of::<Slot>() <= 32`, `size_of::<SST>() <= 64`, and thin boxed errors (`<= 8` / `<= 16` bytes), all enforced statically by `const` assertions.

## 3. Standard Prelude and Lazy `std` Modules

Following Isaac Clayton's Passerine minimalism, KikkoScript keeps its core standard library intentionally lean:
- **`prelude.kk`**: Frozen signatures and zero-`mut` purity across `1.x`, including static `trait To-String` (`to-string`, backing `"${expr}"` interpolation, `std.io`, and `std.fmt`) and universal bounded DAG-safe `inspect :: a -> String`. Additive functions may appear in minor `1.x` releases, subject to shadowing immunity in user modules; existing names and curried data-last parameter orders will not change incompatibly.
- **Lazy `std` modules (18 modules: `std.concurrency`, `std.supervisor`, `std.ii`, `std.json`, `std.fmt`, `std.pred`, `std.spec`, `std.par`, `std.os`, `std.io`, `std.cli`, `std.term`, `std.path`, `std.net`, `std.grammar`, `std.map`, `std.stream`, `std.ord`)**: Individually compiled and cached on demand when referenced. Existing exports and return shapes (`Ok`/`Err`, `Some`/`None`) remain backwards-compatible across `1.x`.
- **Higher-level libraries**: Domain packages (HTTP, CSV, SQL, OS/hardware policy schemas) live outside core `kikkoscript` as Rust `HostModule` / `#[derive(Effect)]` adapters or commit-pinned `umibudo` packages.

## 4. Rust FFI and SemVer Policy

`kikkoscript` and `kikkoscript-common` follow strict Rust Cargo Semantic Versioning (`MAJOR.MINOR.PATCH`):
- **Public Stable API Surface**: Curated crate-root facades (`Host`, `CompileConfig`, `SandboxConfig`, `HostModule`, `HostBytecode` (`to_bytes`, `from_bytes`, `from_bytes_untrusted`), thin boxed `Send + Sync` error types (`HostError`, `SessionError`, `Syntax`, `Trace`, `TraceKind`, `BytecodeError`, `VerifyError`, `EditionError`, `KernelError`, `TermError`, `IIError`, `JsonError`), `EffectTrace`, `EffectEvent`, `TermDriver`, `PosixTermDriver`, `MockTermDriver`, `Inject`, optional `derive` feature (`#[derive(Inject)]`, `#[derive(Effect)]`), `Session`, `Module`, `PackageEntry`, `Source`, `Span`, `SpanKey`, `MacroOrigin`, `Data`, `KkStr`, `Fiber`, `Step`, `ResumeSignal`, `ii` (`IIValue` including `from_ii_data_bounded` / `try_to_string_compact` / `try_to_string_pretty`, `IIError`, `TagRegistry`, `ParseOptions`, `parse`, `parse_with_registry`, `parse_with_options`, `stringify`, `stringify_pretty`, `try_stringify`, `try_stringify_pretty`, `format`), `json` (`JsonValue`, `parse`, `stringify`, `stringify_pretty`), `kernel` effect structs/handlers, `inspect::analyze_document`, `format_source`, `compile_with_prelude`, `typecheck_with_prelude`). Internal compiler, AST, and VM modules are `pub(crate)`.
- **Default-Deny Security Invariant**: `Host::new`, `Host::sandbox`, `kk run`, `kk build` (default `cli` and `pure` profiles), and `kk repl` remain default-deny for ambient OS capabilities (`Exec-Proc`, `Exec-Interactive`, `Exec-Shell`, `Exit`, filesystem, network, env, clock, stdin, term). Security fixes that tighten validation of malformed or abusive inputs (e.g. path traversal, SSRF, budget bypasses) may ship in patch releases.
- **Zero-Unsafe, Zero-Dep & Additive `#![no_std]` Commitment**: `#![forbid(unsafe_code)]`, strictly additive Cargo features (`std`, `derive`, `color`), pure `#![no_std] + alloc` unit tests on both library crates (`--no-default-features --lib`), and zero external normal, build, or proc-macro dependencies across all four workspace crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`) are permanent CI-enforced release gates.

## 5. Bytecode (`Lambda` / `.kkb` v2 / `Opcode`) Stability

- On-disk `.kkb` v2 bytecode (`HostBytecode::to_bytes` / `HostBytecode::from_bytes` / `HostBytecode::from_bytes_untrusted`, `kk build --bytecode`, `.umibudo/cache/kkb/*.kkb`, and `KKBEXEC2` / legacy `KKBEXEC1` standalone executables produced by `kk build`) carries an explicit `KKB\0` magic header, `u32` format version (`2`), fixed-width operand encoding, constant-time FIPS 180-4 SHA-256 integrity verification (covering both `.kkb` payload and `.ii` capability policy in `KKBEXEC2`), strict preallocation/depth bounds, untrusted reserved `EffectId` (`< 100`) rejection and user-ID remapping, and mandatory full `Lambda::verify_detailed` CFG stack-height verification on load.
- Individual `Opcode` discriminant encodings are versioned with the `.kkb` format version tag; incompatible opcode changes bump `BYTECODE_VERSION` cleanly while preserving source-level compatibility across `1.x`.

## 6. Minimum Supported Rust Version (MSRV)

- **MSRV Policy**: KikkoScript declares and enforces **`rust-version = "1.82"`** (`edition = "2021"`) across all four workspace crates via `[workspace.package]`. MSRV bumps are treated as **minor** version changes (never patch releases) and are announced in release notes.
- **CI Platforms**: Every commit is gated on Linux (`x86_64`, `aarch64`), macOS, Windows, Rust `1.82.0` MSRV check, `cargo clippy --workspace --all-targets -- -D warnings`, `wasm32-unknown-unknown` (`--no-default-features`), pure `#![no_std]` unit tests on both `kikkoscript-common` and `kikkoscript`, deterministic fuzz smoke suites, and reproducible `nix flake check` builds.

## 7. Release Playbook (`v0.1` -> `v1.0.0`)

1. **`v0.1.0` (Public Preview)**:
   - Complete Hybrid B + Castagna type-checker, hygienic macros with provenance traces, zero-dep `kk lsp`, `umibudo` path/commit-pinned git resolver + `Umibudo.lock`, Reference Manual, Rust Embedder's Guide, `SECURITY.md`, and `fuzz/` harness.
   - Solicit early-adopter feedback from Kikko OS policy/config integration and standalone CLI users.
2. **`v0.9.0` (Feature Freeze & Beta)**:
   - Freeze surface grammar, prelude vocabulary, and Rust `Host` / `Inject` / `Effect` traits.
   - Run all 6 `fuzz/` targets to `>= 10^8` corpus executions with zero panics or OOMs.
   - Dry-run `cargo publish --dry-run` across `kikkoscript-derive`, `kikkoscript-common`, `kikkoscript`, and `kikkoscript-cli`.
3. **`v1.0.0-rc1` (Release Candidate Bake)**:
   - Minimum 4-week soak window with zero unresolved soundness, security, or cycle-reclamation bugs.
   - Publish signed reproducible `kk` release binaries and verify cross-platform CI matrix green.
4. **`v1.0.0` (General Availability)**:
   - Tag signed release, publish crates to crates.io, and enforce full `1.x` stability contract above.
