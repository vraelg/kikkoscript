# KikkoScript Roadmap & Prioritized TODO

> Living backlog distilled from architectural audits, red-team security reviews,
> and design trade-off analyses. Items are ordered by **compounding value** and
> **dependency order**—fixing safety holes and locking foundational semantics
> before layering higher-level syntax or package tooling.
>
> **Conceptual North Star (Two Orthogonal Axes):**
> 1. **Immutable Data & Scopes**: `Record`, `ADT`, `Map`/`Set`, `mod` (= lexical export record), `use` (= record destructuring).
> 2. **Delimited Effect Scopes**: `handle` (= capability/control interceptor), `restart` (= named recovery point), `defer` (= LIFO scope-exit cleanup), and scoped concurrency / protocol dispatch.

---

## Tier 0 — Architectural Decision Gate (Unblocks Tier 3)

- [ ] **Type-System Philosophy Decision: Hindley-Milner + Rémy Rows vs. Rich Hickey-Inspired Set-Theoretic / Union Typing**
  - Run the 16-experiment split-test suite to evaluate HM + Rémy rows + Koka effect rows against a statically typed set-theoretic `(A | B)` union system (à la Dotty/Scala 3 & Castagna/Elixir).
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

### Next Immediate High-Compounding Priorities
- [ ] **"Platinum" Rust Embedding & FFI Upgrade (`Host` & `kikkoscript-derive`)**
  - `Host::with_fn`: inline pure native Rust functions (zero `Fiber` suspend/resume overhead for hot loops).
  - Opaque `UserData` handles (`Arc<dyn Any + Send + Sync>`) + batch/streaming effect helpers (e.g., compiled `Regex` / Ratatui / SQLite handles).
  - `Host::call_fn`: repeatedly invoke named exported `.kk` functions from Rust.
  - `#[derive(Inject)]` for plain Rust structs and enums.
  - O(1) effect handler dispatch map (replacing linear `Vec<EffectHandler>` scan).
  - Typed `HostModule` bundles (`host.with_module("regex", RegexPlugin)`) auto-registering both runtime functions/effects and static HM signatures.
  - Precompiled bytecode loading (`Host::run_bytecode`) and runtime-agnostic `Host::eval_async`.
- [ ] **Strings & Text Foundations (High Priority)**
  - `#{expr}` string interpolation (with raw-string opt-out).
  - Raku-style indented heredocs (`Q:to/END/` with arbitrary delimiter text and closing-column indent stripping).
  - Explicit UTF-8 layers (`str-bytes`, `str-scalars`, `str-graphemes` / grapheme indexing + NFC normalization).
- [ ] **Macro Ergonomics (`quote` Quasiquote) & `match` Guards**
  - Compile-time `quote { ... }` quasiquote with `$var` / `..$list` splicing so macros read like KikkoScript instead of raw `Form [Iden "if", ...]`.
  - Pattern `match` guards (`| n if n > 0 -> ...`).
- [ ] **Exact `Rat` Stdlib Type, Dense `Float64` & Immutable `Bytes` Buffers**
  - Zero-dep exact `Rat` (`i128/u128` with GCD reduction) + `Bytes` binary slicing/I/O + dense contiguous `Float64` arrays for numerical/storage workloads (XitDB, crypto, simulations).
- [ ] **Babashka-Style Pod / RPC Bridge (`effect Pod-Call`)**
  - Single generic stdin/stdout JSON/CBOR pod capability for standalone `kk run` scripts, 100% mockable in `kk test` via `handle`.
- [ ] **Structured Concurrency & Parallelism** *(after Tier 0 HM vs. Hickey decision + explicit cost review)*
  - First-class `Fiber` / coroutine primitives (`spawn`, `yield`, `join`), Trio-style lexical nurseries with `defer` cancellation, Concurrent ML `select` over bounded typed channels, `popol`-style lightweight non-blocking reactor for `kk run`, and multi-core `par-map` over `Send` fibers.
- [ ] **16-Experiment Split-Test & Real-World Dogfooding Suite**
  - Execute the staged real-world `.kk` experiments (TOML parser, O'Doyle Rules, XitDB slice, Ratatui TUI, CLI shell-out config tool, self-contained recipe graph script, pure crypto primitives, etc.) to pressure-test HM vs. set-theoretic unions and surface missing primitives.

---

## Tier 2 — Compounding Compiler, VM & Tooling Improvements

### Diagnostics, REPL & Editor Tooling
- [ ] **Macro expansion stack traces & provenance diagnostics** (show both macro definition span and call-site expansion chain).
- [ ] **`kk check --json` + lightweight LSP** (hover inferred types, go-to-definition, agent-friendly structured errors).
- [ ] **Live function redefinition in `kk repl`** (Common Lisp-style interactive patching mid-session).
- [ ] **Evaluate typed-AST macro introspection** (for ORM/serialization/DSL macros).

### VM Performance & Compilation Hygiene (Defer Heavy Caching Until Core Settles)
- [ ] **`OnceLock` in-memory `prelude.kk` AST/macro cache** (~15 LOC win; full static bytecode embedding deferred until prelude stabilizes).
- [ ] **Compact `Data` (~16-byte safe enum) + flat sorted small-records (`<= 8` fields)** + borrowed stack reads (`&Data` instead of `.clone()`).
- [ ] **Segmented stack frames for `handle` / `restart`** (avoid per-scope child `Fiber` + `Vec<Slot>` heap allocations).
- [ ] **Type-specialized bytecode (`AddInt`, `LessInt`) & static/inline-cached protocol fast paths (PIC)** *(after Tier 0 type-system decision)*.
- [ ] **Inter-procedural `Opcode::Move` (`sink`) Vaporization** (extending intra-scope last-use moves across function call boundaries).
- [ ] **Evaluate persistent HAMT / RRB-vector structural sharing** only if benchmarks on large *multi-version shared* maps/lists justify ~2k LOC complexity over `Arc::make_mut` Vaporization.
- [ ] **Replace legacy `structopt` in `kikkoscript-cli`** with `lexopt`, `pico-args`, or a 60-line zero-dep `std::env::args()` parser (NOT heavy `clap`).
- [ ] **Cross-platform CI matrix & versioned bytecode ABI** (`x86_64-linux`, `aarch64-linux`, `aarch64-darwin` + microbenchmarks).
- [ ] **`no_std + alloc` / WASM feature gating** (`std-fs` Cargo feature so `kikkoscript` compiles cleanly to `wasm32-unknown-unknown`).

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
