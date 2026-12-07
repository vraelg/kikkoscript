# Epic 0002: Production Hardening, Embedding FFI, Type-System Split-Testing & Structured Concurrency

> **Purpose**: Continues directly from [Epic 0001](0001-completing-passerines-core.md)
> (`fe596fb`, Phase 7c). Records every engineering milestone from codebase
> modularization and red-team sandbox hardening through VM compactness,
> Platinum Rust Host FFI, `#![no_std] + alloc` enforcement, `Simple-Sub`
> split-testing, exact/binary/dense data primitives, and Isaac Clayton-style
> zero-opcode structured concurrency.

---

## Standing Architectural Invariants

Enforced on every commit and automatically verified by `nix flake check`:
1. **`#![forbid(unsafe_code)]`** across all four crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`).
2. **Zero external runtime dependencies** on `kikkoscript-common` and `kikkoscript`.
3. **`#![no_std]` + `alloc` compatibility** on `kikkoscript-common` and `kikkoscript` (`default = ["std"]`; `flake.nix` runs `RUSTFLAGS="-D warnings" cargo check --offline --no-default-features` on both crates). Any change threatening `no_std` must raise a warning before proceeding.
4. **Compact value representation**: compile-time assertions enforce `size_of::<Data>() <= 24` and `size_of::<Slot>() <= 32` in 100% safe Rust.
5. **Eager / strict evaluation by default** (delimited effect coroutines via `handle`/`resume` provide lazy streams and concurrency without space leaks).
6. **Two Orthogonal Core Axes**:
   - *Immutable Data & Scopes*: `Record`, `ADT`, `Map`/`Set`, `Rat`/`Bytes`/`F64Array`, `mod`, `use`.
   - *Delimited Effect Scopes*: `handle`, `restart`, `defer`, and library-level structured concurrency (`scope`/`fork`/`await`/`yield`/`race`/`make-queue`).

---

## Part I — Completed Engineering Milestones (`9f5b10e..HEAD`)

### 1. Structural Modularization & Security Hardening (`9f5b10e`, `db4a560`, `89d2225`)
- Split monolithic `unify.rs`, `fiber.rs`, and `fledgling.rs` into focused submodules (`compiler/unify/{mod,decls,infer,solve}.rs`, `vm/fiber/{mod,ops,effects,builtins}.rs`, plus themed integration suites `types_and_data.rs`, `effects_and_conditions.rs`, `host_embedding.rs`).
- Capped compile-time macro `Fiber` execution (`MAX_MACRO_FRAMES`, `MAX_MACRO_STEPS`, `MAX_MACRO_MEMORY_BYTES`) to prevent compile-time DoS in sandboxed hosts.
- Added heap memory-byte budgeting (`Fiber::with_memory_budget`, `SANDBOX_MEMORY_BUDGET = 16 MiB`) halting string/list/record/`str-replace`/buffer OOM bombs cleanly.
- Hardened `Host::with_read_root` with `SANDBOX_MAX_READ_BYTES` (4 MiB), regular-file checks (rejecting FIFOs/sockets/devices), and bounded `File::take`.
- Eliminated `ProtocolInner` lock-poison panics (`lock_unpoisoned`), broke protocol self-capture `Arc` leaks via `ProtocolRef::Weak` + frame-pinned handles, and added `seal-protocol` (`Protocol-Sealed`).

### 2. Phase 8a — Math, Replay, Seeded Random & Hickey Bridges (`ad12457`)
- Added 22 core math, conversion, and bitwise primitives (`abs`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `sqrt`, `exp`, `ln`, `sin`, `cos`, `tan`, `int-to-float`, `float-to-int`, `parse-int`, `parse-float`, `bit-and`, `bit-or`, `bit-xor`, `bit-not`, `bit-shl`, `bit-shr`).
- Added deterministic `kernel::Random` (`Host::with_seed`) and full offline **Effect-Trace Record & Replay** (`EffectEvent`, `EffectTrace`, `eval_*_recorded`, `replay_*`, `HostError::ReplayDivergence`).
- Added HM-friendly Rich Hickey bridges: `record-keys`, `record-has`, sound `record-to-map`, and Clojure 1.13-style data-driven `select-map` / `select-all-map`.

### 3. Zero-Dep CLI & `Simple-Sub` Tier 0 Prototype (`4d627b5`, `dccc429`)
- Replaced legacy `structopt` / `clap` dependency tree in `kikkoscript-cli` with a hand-rolled zero-dep parser (`crates/kikkoscript-cli/src/cli.rs`).
- Implemented prototype Parreaux polar algebraic-subtyping checker (`compiler/simplesub.rs`, `kk check --types=union`) alongside HM (`--types=hm`) and built the Stage-1 split-test suite (`tests/hm_vs_simplesub.rs`).

### 4. VM Speed, Compact Values & Segmented Continuation Frames (`e5b1397`)
- Boxed cold wide variants (`ProtocolMethod`, `Effect`, `Label`, `Slot::Suspend`), shrinking both `Data` and `Slot` from **80 bytes → 32 bytes** (2.5× smaller, compile-time asserted).
- Added flat sorted `RecordData::Small(Vec<(String, Data)>)` for `<= 8` fields with transparent promotion to `RecordData::Large(BTreeMap<...>)`.
- Implemented Perceus-style borrowed stack reads (`peek_data`, `peek_at`, `replace_top_data`) eliminating pop/push `Arc` refcount traffic on read-only ops.
- Unified `handle`, `restart`, and `defer` onto a **single flat stack with segmented continuation frames** (`StackSegment`, `Prompt`, `PromptKind::{Handler, Restart, Cleanup}`) and O(1) tail-resumptive effects — eliminating per-handle child `Fiber` heap allocations.

### 5. Phase 8b — "Platinum" Rust Host FFI (`75ed049`)
- Added inline native Rust callbacks (`Host::with_fn` / `with_raw_fn`, `Data::HostFn` — zero fiber suspension overhead).
- Added opaque `UserDataHandle` (`Data::UserData`, `Arc<dyn Any + Send + Sync>`), typed `HostModule` bundles, `Host::call_fn`/`call_method`/`call_method_as`, O(1) `HashMap` effect dispatch, and precompiled bytecode loading (`Host::compile_bytecode` / `run_bytecode`).
- Extended `kikkoscript-derive` with `#[derive(Inject)]` for plain Rust structs (named, tuple, newtype, unit) and rich Rust enums, fixing tuple deserialization order.
- Added runtime-agnostic `Host::run_closure_async` / `eval_str_async` / `eval_str_async_as` (`core::future::Future`, zero Tokio dependency).
- Explicitly rejected Babashka-style subprocess Pods due to cross-compilation and IPC maintenance burden.

### 6. Phase 8c — Strings, Quasiquote, Guards & Dogfooding (`4facb99`, `9e3c0b1`)
- Added `match` guards (`| pat if cond -> body`) across parser, Maranget exhaustiveness (guarded arms never satisfy coverage), HM, `Simple-Sub`, Vaporization, and compiler.
- Added Raku-style `Q:to/END/` indented heredocs, recursive `#{expr}` string interpolation (with `\#{` opt-out and exact spans), and zero-dep UTF-8 `str-bytes`/`str-scalars`/`str-graphemes` (UAX #29 extended grapheme clusters).
- Added compile-time `quote { ... }` / `quote (...)` / `quote [...]` quasiquote with `$var`, `$(expr)`, and `..$list` splicing preserving macro hygiene.
- Built Stage-2 dogfooding & soundness suite (`tests/dogfood_experiments.rs`): metacircular `.kk` evaluator, pure-`.kk` condition-powered TOML parser (Exp #3), mini O'Doyle Rules (Exp #5), Kikko/Nix config evaluator (Exp #9), JSON/`jq`-lite (Exp #14), and a 40-case `proptest` HM soundness fuzzer.
- Fixed ergonomic friction discovered during dogfooding (`9e3c0b1`): added shorthand **record pattern punning** (`{ target, amount }`, `{ target }`, `{ target, amount: a }`, `{ target, .. }`, plus punned record updates `{ ..base, target }`) and **inline macro expansion** after `if`, `else`, `defer`, `=`, `:=`, and `->` (so `if and a b { ... }` and `| n if and (n > 0) (n < 10) -> ...` work without redundant parens).

### 7. `#![no_std]` + `alloc` Compatibility Invariant (`8bc948d`)
- Made `kikkoscript-common` and `kikkoscript` compile cleanly with `--no-default-features` (`default = ["std"]`).
- Added `kikkoscript_common::sync::Lock<T>` (`std::sync::Mutex` under `std`; single-threaded `core::cell::RefCell` under `no_std`), `compat.rs` (`BTreeMap`/`BTreeSet` fallback in `no_std`), and pure-`core` tested transcendental math in `vm/math.rs`.
- Locked `--no-default-features` verification into `flake.nix` `postCheck`.

### 8. Exact `Rat`, Immutable `Bytes` & Dense `F64Array` (`434081d`)
- Added zero-dep, `#![no_std]` exact normalized rational numbers (`kikkoscript_common::Rat`, `i128 / u128` with GCD cross-cancellation and overflow-free 256-bit `Ord`) integrated directly into `+`, `-`, `*`, `/`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `abs`, `min`, `max`, `clamp`, HM (`Numeric`/`Addable`), `Simple-Sub`, and `Inject`.
- Added immutable copy-on-write `Bytes` (`Arc<Vec<u8>>`, Vaporized `+`/`bytes-set`/`bytes-push`, UTF-8, hex, XOR, big-endian `u32`/`u64` framing, `memory_budget` checked, `Inject` via `Bytes` newtype).
- Added dense contiguous `F64Array` (`Arc<Vec<f64>>`, 4× denser than `[Float]`, Vaporized updates, native Rust `f64-sum`/`f64-dot`/`f64-add`/`f64-scale`, `memory_budget` checked, `Inject` via `FloatArray` newtype).
- Verified `size_of::<Data>() <= 32` still holds with all three types boxed/Arc-wrapped.

### 9. Zero-Opcode Library-Level Structured Concurrency & `Host::par_call` (`3eb138c`)
- Realized Isaac Clayton’s *"Coroutines and Pattern Matching"* vision with **zero new VM opcodes** and **zero Go keywords**: implemented `scope`, `fork`, `await`, `yield`, `cancel-task`, `race`, and bounded backpressure `make-queue` as pure KikkoScript in `prelude.kk` directly atop our single-stack segmented continuation frames (`handle`/`resume` + `defer`) and generative scoped effects.
- Fixed an HM effect-row cycle bug in `infer_handle`'s `decline ()` typing discovered during prelude type-checking, and added a union-hit fast path in `simplesub.rs` speeding up full-prelude `Simple-Sub` checking by 44× (6.58s → 0.15s).
- Verified heterogeneous typed `fork`/`await`, deterministic round-robin interleaving, Trio nursery lifetime guarantees, nested scopes, outer host effect pass-through, structured sibling cancellation firing LIFO `defer` cleanups, bounded queue backpressure, and circular `await` deadlock detection (`Scope-Deadlock`) under **both HM and `Simple-Sub`**.
- Added `#[cfg(feature = "std")] Host::par_call` for true multi-core CPU fan-out over independent `Send` fibers via `std::thread::scope`.

### 10. Comprehensive Audit Hardening, 24-Byte `Data` / O(1) `ListSlice`, Trio Concurrency Fixes & Fair Tier 0 Parity (`efdeafd..HEAD`)
- **Dead-code removal & cleanup (`efdeafd`)**: Deleted orphaned Passerine carcasses (`code.rs`, `kernel/logic.rs`, `std/mod.kk`, `std/kernel.kk`), removed unused Cargo deps and dead opcodes/types (`Opcode::FFICall`, `Opcode::Print`, `ArbInt`, `Lit::Label`), and fixed `manifest.rs`.
- **24-byte `Data`, O(1) `ListSlice` & DAG safety (`c010688`)**: Arc-wrapped `SharedString`/`SharedTuple`/`ListSlice`/`SharedMap`/`SharedSet` (shrinking `Data` to **24 bytes**), turning `UnListSlice` and prelude `map`/`filter`/`fold`/`reverse` from O(N²) into O(N); added iterative stack-safe `Drop`/`Eq`/`Ord`/`Display`, sound `Closure` `Eq`/`Ord`, bounded DAG-bomb `to-string`/`cmp`, `no_std` `try_borrow_mut` lock, and `Rat` `%`/`**` + `2^127` normalization fixes.
- **Red-team sandbox, panic & Unicode hardening (`a402504`)**: Iterative `Fiber` error/defer unwinding, untrusted `defer` skip on budget exhaustion, complete `memory_budget` coverage across Map/Set/Tuple/List/Label/Rat/String/StackSegment/Defer/Protocol, post-open `with_read_root` symlink TOCTOU check, cyclic directory symlink check, depth caps across lex/read/parse/desugar/expand, recoverable conditions on invalid float/range/length conversions, full `no_std` **UAX #29** extended grapheme clusters (`vm/fiber/grapheme.rs`), `\xHH`/`\u{...}` escapes, scientific floats, formatter interpolation/heredoc fixes, and REPL bracket balancing.
- **Macro hygiene, `OnceLock` prelude cache & modular `parse/` (`c410595`)**: Fixed record-punning & match-guard macro hygiene, multi-line `..$lines` `quote` splicing, `$$` dollar escaping, `OnceLock` cached prelude AST/macros, and split `parse.rs` into `compiler/parse/{mod,decls,control,atoms}.rs`.
- **Trio concurrency edge cases, static Host FFI & `kk check --json` (`06260d4`)**: Fixed cancel-before-start, self-cancellation, dual-cancel `race`, `fork`-in-`defer`, and replaced busy-polling in `race`/`make-queue` with real waiter signals (`s.new-signal`/`park`/`wake`/`wake-all`, enabling `Scope-Deadlock` on blocked queues); added `Inject::ty()` + static Host FFI typing (`compile_ast_checked_with_globals`), `HostBytecode` global fingerprinting (`HostError::GlobalMismatch`), bounded `Host::par_call` worker pool, `#[derive(Inject)]` generics & `Title-Kebab`, `defer` unwinding on async/`Session` errors, `:type` on REPL-defined `type`s, and `kk check --json`.
- **HM Leijen Scoped Labels & soundness (`2fe4be5`)**: Upgraded HM `RecordUpdate` with **Leijen Scoped Labels** (passing both Test B1 & B2 polymorphic record extension with zero annotations), added rigid `Ty::Skolem` / `SkolemField` for `extend Any/List/Map/Set/Record/ADT`, first-class homogeneous `record-to-map`, guarded catch-all & partial-`handle` effect-discharge fixes, higher-order/multi-arg/open-record type annotations, typed self/mutual recursion `LoadSelf`, richer missing-field errors, and HM + Maranget DoS caps.
- **Full feature-parity `Simple-Sub` & unbiased Tier 0 split-test**: Modularized into `compiler/simplesub/{mod,solve,infer,coalesce}.rs` with `TypeDecl` ADTs/aliases, `Protocol`/`Extend` rigid skolems, Maranget exhaustiveness, covariant effect rows + irrefutable `handle` discharge, `mut` Value Restriction, static Host FFI typing, **polar `RecordOverlay`** (passing both Test B1 & B2 with zero annotations!), **flow-sensitive occurrence typing** (`is-unit`..`is-set` builtins in `if`/`match` guards), persistent `extrude_cache` + memoized `Coalescer` + step/backtrack caps, and human-readable **union provenance diagnostics** (eliminating raw `Never -> Any` leaks).

---

## Part II — Open Gate & Next Milestones

- [ ] **Tier 0 Decision Gate**: Choose final static type system between two now full-parity, unbiased contenders (HM + Leijen Scoped Labels vs. Polar Algebraic Subtyping `Simple-Sub` + `RecordOverlay` + Occurrence Typing) — unblocks Tier 3 (canonical prelude vocabulary, final `protocol` dispatch, module visibility / `opaque type`, map literals).
- [ ] **Stage-3 Dogfooding**: XitDB binary slice (using `Bytes`), Ratatui TUI (using `Host::with_fn` + `UserDataHandle`), Rust-crate TOML bridge, pure-`.kk` crypto slice (using `Bytes` + bitwise ops).
- [ ] **Diagnostics, Numerics & Tooling**: Macro expansion provenance traces, lightweight LSP (building on `kk check --json`), live function redefinition in `kk repl`, and optional unsigned `u64` / `BigInt` numeric-tower extension.
- [ ] **Umibudo (`umibudo`) Package Manager**: Git-native commit-pinned & local path dependencies cooperating with Nix flakes (deferred until Tier 0 & core stdlib settle).
