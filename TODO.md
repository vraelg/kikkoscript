# KikkoScript Roadmap & Prioritized TODO

> Living backlog distilled from architectural audits, red-team security reviews,
> and design trade-off analyses. Items are ordered by **compounding value** and
> **dependency order**—fixing safety holes and locking foundational semantics
> before layering higher-level syntax or package tooling.
>
> **Standing Architectural Invariants (Enforced by `nix flake check`):**
> - `#![forbid(unsafe_code)]` across all four workspace crates (`0` `unsafe` blocks).
> - **Zero external runtime dependencies** on `kikkoscript-common` and `kikkoscript`.
> - **`#![no_std]` + `alloc` compatibility** on `kikkoscript-common` and `kikkoscript` (`default = ["std"]`, verified via `cargo check --no-default-features` in `flake.nix`). Any change that threatens `no_std` must raise a warning before proceeding.
> - **Eager / strict evaluation by default** (use delimited effect coroutines via `handle`/`resume` for lazy streams).
>
> **Conceptual North Star (Two Orthogonal Axes):**
> 1. **Immutable Data & Scopes**: `Record`, `ADT`, `Map`/`Set`, `mod` (= lexical export record), `use` (= record destructuring).
> 2. **Delimited Effect Scopes**: `handle` (= capability/control interceptor), `restart` (= named recovery point), `defer` (= LIFO scope-exit cleanup), and scoped concurrency / protocol dispatch.

---

## Tier 0 — Architectural Decision Gate (Unblocks Tier 3)

- [ ] **Type-System Philosophy Decision: Hindley-Milner + Leijen Scoped Labels vs. Polar Algebraic Subtyping (`Simple-Sub`) + Row-Preserving Overlays**
  - [x] **Brought BOTH checkers to full feature parity (`compiler/unify/` & `compiler/simplesub/`)** and ran unbiased head-to-head split-tests (`tests/hm_vs_simplesub.rs`, `tests/dogfood_experiments.rs`):
    - **HM (`--types=hm`)**: Upgraded with **Leijen Scoped Labels** (polymorphic `{ ..cfg, new: val }` extension passes BOTH Test B1 & B2 with zero annotations), rigid protocol `Skolem`s, first-class homogeneous `record-to-map`, guard/handle soundness fixes, higher-order/multi-arg/open-record annotations, and HM/exhaustiveness DoS caps.
    - **`Simple-Sub` (`--types=union`)**: Modularized into `compiler/simplesub/{mod,solve,infer,coalesce}.rs` at full feature parity (`TypeDecl` ADTs/aliases, `Protocol`/`Extend` rigid skolems, Maranget exhaustiveness, covariant effect rows + irrefutable `handle` discharge, `mut` Value Restriction, static Host FFI typing), **polar `RecordOverlay`** (passes BOTH Test B1 & B2 with zero annotations!), **flow-sensitive occurrence typing** (`is-string`, `is-list`, ... in `if`/`match` guards), persistent `extrude_cache` + step/memo DoS caps, and human-readable **union provenance diagnostics** (eliminating raw `Never -> Any` leaks!).
  - **Empirical Findings (Truly Fair Comparison, Ready for Final Choice):**
    - *`Simple-Sub` wins on:* wrapper-free `(A | B)` unions, heterogeneous collections (`[Int | String]`, `Map String (Int | String)`), open heterogeneous fact lists, and flow-sensitive occurrence typing (`if is-string tf` — Test A is shorter & wrapper-free).
    - *HM + Leijen Scoped Labels wins on:* simpler mental model & smaller solver surface, immediate definition-site error reporting on accidental branch mismatches (`if prod { 443 } else { "8080" }` fails at line 2 rather than at call site + provenance note), and principal types without union widening.
    - *Tie:* Both now pass 3-stage Kikko/NixOS record override (Test B1) AND brand-new field extension (Test B2) with zero annotations, and both enforce ADTs, protocols, exhaustiveness, effects, and static Host FFI!
  - Directly governs prelude single-vocabulary consolidation, `Record` vs. `Map` unification, `opaque type` vs. boundary contracts, lexical/immutable `protocol` dispatch, and concurrency typing.

---

## Tier 1 — Immediate Security, Core Primitives & High-Compounding Foundations

### Sandbox & VM Correctness Fixes (Completed!)
- [x] **Cap compile-time macro `Fiber` execution (`crates/kikkoscript/src/compiler/expand.rs`)** — bounded by `MAX_MACRO_FRAMES`, `MAX_MACRO_STEPS`, and `MAX_MACRO_MEMORY_BYTES`.
- [x] **Add heap memory-byte budget to `Fiber` and `Host::sandbox`** — `with_memory_budget` + `SANDBOX_MEMORY_BUDGET` (16 MiB) halting string/list/record/`str-replace` OOM bombs cleanly.
- [x] **Harden `Host::with_read_root`** — enforces `SANDBOX_MAX_READ_BYTES` (4 MiB) / `with_read_root_max_bytes`, rejects non-regular files (FIFOs/sockets/devices), and reads strictly bounded via `File::take`.
- [x] **Eliminate `ProtocolInner` lock-poison panics & local recursive `Arc` cycle leaks** — poison-safe `lock_impls()`, `ProtocolRef::Weak` self-capture downgrading with frame-pinned handles (proven zero-leak via `Weak::strong_count() == 0`), and `seal-protocol` (`Protocol-Sealed` condition).

### Core Math, Numeric Conversions, Effect Replay & Hickey Bridges (Completed!)
- [x] **Core math, numeric conversion, bitwise ops & deterministic PRNG** — `abs`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `sqrt`, `exp`, `ln`, `sin`, `cos`, `tan`, `int-to-float`, `float-to-int`, `parse-int`, `parse-float`, `bit-and`, `bit-or`, `bit-xor`, `bit-not`, `bit-shl`, `bit-shr`, plus `kernel::Random` + `Host::with_seed`.
- [x] **Deterministic Effect-Trace Record & Replay (`Host`)** — `EffectEvent`, `EffectTrace`, `eval_*_recorded`, `replay_*`, and `HostError::ReplayDivergence` for offline deterministic replay with zero host capabilities.
- [x] **Rich Hickey HM-Friendly Friction Reducers** — `record-keys`, `record-has`, sound `record-to-map`, `seal-protocol`, and Clojure 1.13-style data-driven `select-map` / `select-all-map` in `prelude.kk`.

### Phase 8b ("Platinum" Rust Embedding & FFI) & Phase 8c (Strings, Macros & Dogfooding) (Completed!)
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
  - Raku-style indented heredocs (`Q:to/END/` with arbitrary delimiter text and closing-delimiter column indent stripping).
  - Explicit UTF-8 layers (`str-bytes`, `str-scalars`, `str-graphemes` with zero-dep UAX #29 extended grapheme cluster splitting).
- [x] **Macro Ergonomics (`quote` Quasiquote) & `match` Guards**
  - Compile-time `quote { ... }` / `quote (...)` / `quote [...]` quasiquote with `$var`, `$(expr)`, and `..$list` splicing preserving macro hygiene.
  - Pattern `match` guards (`| pat if cond -> body`) wired through parser, exhaustiveness, HM, `Simple-Sub`, Vaporization, and compiler.
- [x] **Stage-1 & Stage-2 Real-World Dogfooding & Soundness Suite (`tests/dogfood_experiments.rs`, `tests/hm_vs_simplesub.rs`)**
  - Metacircular evaluator in `.kk`, pure-`.kk` condition-powered TOML parser (Exp #3), mini O'Doyle Rules (Exp #5), Kikko/Nix config evaluator (Exp #9), JSON/`jq`-lite (Exp #14), and 40-case HM soundness `proptest` fuzz suite.

### Exact Numerics, Binary Buffers, Dense Arrays & Structured Concurrency (Completed!)
- [x] **Exact `Rat` (`i128/u128` normalized via GCD), Immutable `Bytes` & Dense `F64Array`** — `kikkoscript_common::Rat` integrated into arithmetic/comparisons/`abs`/`min`/`max`/`clamp`; copy-on-write Vaporized `Bytes` (UTF-8, hex, XOR, big-endian `u32`/`u64`, `+` concat) and `F64Array` (`f64-sum`, `f64-dot`, `f64-add`, `f64-scale`) all keeping `size_of::<Data>() <= 32`, `memory_budget` checked, `no_std + alloc` clean, and `Inject`-enabled.
- [x] **Zero-Opcode Library-Level Structured Concurrency (`prelude.kk`) & Multi-Core `Host::par_call`** — lexically scoped Trio-style nurseries (`scope`), polymorphic typed `fork`/`await`, cooperative `yield`, `cancel-task`, `race`, bounded backpressure `make-queue`, LIFO `defer` cleanup on sibling failure/cancellation, and circular `await` deadlock detection (`Scope-Deadlock`) built purely on `handle`/`resume`/`defer` with zero new VM opcodes (passes both HM and `Simple-Sub`), plus `#[cfg(feature = "std")] Host::par_call` via `std::thread::scope`.

### Next High-Compounding Priorities
- [ ] **Remaining Stage-3 Dogfooding Experiments**
  - XitDB slice (Exp #1, now unblocked by `Bytes`), Ratatui TUI via `Host::with_fn` + `UserDataHandle` (Exp #2), Rust-crate TOML bridge (Exp #4), CLI shell-out config tool (Exp #6), pure-`.kk` crypto primitives (Exp #8, now unblocked by `Bytes` + bitwise ops).

---

## Tier 2 — Compounding Compiler, VM & Tooling Improvements

### VM Performance, Packaging & `no_std` Foundations (Completed!)
- [x] **Compact 24-byte `Data` & 32-byte `Slot` + O(1) `ListSlice` + iterative stack-safe `Drop`/`Eq`/`Ord`/`Display` + Perceus borrowed stack reads** — shrank `size_of::<Data>()` to 24 bytes (`SharedString`, `SharedTuple`, `ListSlice`, `SharedMap`, `SharedSet`), turning `UnListSlice` and prelude list ops from O(N²) to O(N) with DAG-bomb bounded `to-string` and sound `Closure` `Eq`/`Ord`.
- [x] **Full Audit Security, Panic & Ergonomics Hardening** — iterative `Fiber` unwind + untrusted `defer` skip on budget exhaustion, complete `memory_budget` accounting, post-open `with_read_root` symlink TOCTOU check, cyclic directory symlink check, real UAX #29 extended grapheme cluster splitting (`vm/fiber/grapheme.rs`), `\xHH`/`\u{...}` escapes & scientific floats, formatter interpolation/heredoc fixes, macro punning/guard/quote-splice hygiene, `OnceLock` prelude AST cache, split `parse/` & `simplesub/`, Trio concurrency edge-case & real waiter-signal fixes (`make-queue`/`race`), bounded `Host::par_call` worker pool, static Host FFI typing + `HostBytecode` global fingerprint, `#[derive(Inject)]` generics & `Title-Kebab` support, async/`Session` `defer` unwinding, and `kk check --json`.
- [x] **Single-stack segmented continuation frames for `handle` / `restart` / `defer`** — unified all delimited control onto a flat non-recursive interpreter loop with O(1) tail-resumptive effects (zero per-handle child `Fiber` allocation).
- [x] **Hand-rolled zero-dep CLI parser (`crates/kikkoscript-cli/src/cli.rs`)** — removed legacy `structopt` + `clap` dependency tree.
- [x] **`#![no_std]` + `alloc` compatibility invariant (`kikkoscript-common` & `kikkoscript`)** — `default = ["std"]`, pure-`core` fallback math (`vm/math.rs`), single-threaded `RefCell` `Lock` (`try_borrow_mut`) in `no_std` vs. `Mutex` in `std`, enforced in `flake.nix`.

- [x] **Record pattern field punning & unambiguous inline macro expansion** — `{ target, amount }`, `{ target, .. }`, punned record updates `{ ..base, target }`, and inline macros after `if`, `else`, `defer`, `=`, `:=`, `->` (`if and a b { ... }`, `| n if and (n > 0) (n < 10) -> ...`).

### Remaining Compiler, VM & Tooling Work
- [ ] **Unsigned `u64` / arbitrary-precision `BigInt` numeric tower extension** *(deferred until binary storage / XitDB offsets > $2^{63}$ or crypto workloads require unsigned 64-bit / big integers)*.
- [ ] **Polymorphic aborting custom effects** (`effect Parse-Error (String) -> Never`).
- [ ] **Macro expansion stack traces & provenance diagnostics** (show both macro definition span and call-site expansion chain).
- [ ] **Lightweight LSP** (building on shipped `kk check --json`: hover inferred types, go-to-definition, live diagnostics).
- [ ] **Live function redefinition in `kk repl`** (Common Lisp-style interactive patching mid-session).
- [ ] **Evaluate typed-AST macro introspection** (for ORM/serialization/DSL macros).
- [ ] **Type-specialized bytecode (`AddInt`, `LessInt`) & static/inline-cached protocol fast paths (PIC)** *(after Tier 0 type-system decision)*.
- [ ] **Inter-procedural `Opcode::Move` (`sink`) Vaporization** (extending intra-scope last-use moves across function call boundaries).
- [ ] **Evaluate persistent HAMT / RRB-vector structural sharing** only if benchmarks on large *multi-version shared* maps/lists justify ~2k LOC complexity over `Arc::make_mut` Vaporization.
- [ ] **Cross-platform CI matrix & versioned bytecode ABI** (`x86_64-linux`, `aarch64-linux`, `aarch64-darwin` + microbenchmarks).

---

## Tier 3 — Gated on Tier 0 (HM vs. Rich Hickey Type-System Decision)

- [ ] **Resolve dual prelude naming (`first`/`head`, `reduce`/`fold`, `count`/`length`)** into one canonical vocabulary.
- [ ] **Final `protocol` dispatch model** (sealed/lexically scoped immutable protocol handlers vs. static dictionary passing).
- [ ] **Module visibility & unforgeable invariants** (`opaque type` vs. generative sealer/unsealer brands vs. boundary specs) + optional/default record params.
- [ ] **`Record` vs. `Map` deeper convergence** (map literal syntax `%{ ... }`, unified `Lookup` protocol).

---

## Tier 4 — Umibudo Package Manager & Long-Term Formalization

- [ ] **Implement `umibudo` package manager (`Umibudo.toml` + `Umibudo.lock`)** *(after core concurrency & parsing)*
  - Git-native, commit-pinned & local `path = "..."` dependencies (zero central registry server), cooperating with Nix flake inputs.
- [ ] **Formal core language specification & mechanized soundness proof** *(deferred until syntax & type system stabilize)*.
