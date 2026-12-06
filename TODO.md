# KikkoScript Roadmap & Prioritized TODO

> Living backlog distilled from architectural audits, red-team security reviews,
> and design trade-off analyses. Items are ordered by **compounding value** and
> **dependency order**—fixing safety holes and locking foundational semantics
> before layering higher-level syntax or package tooling.

---

## Tier 0 — Architectural Decision Gate (Unblocks Tier 3)

- [ ] **Type-System Philosophy Decision: Hindley-Milner + Rémy Rows vs. Rich Hickey-Inspired Semantics**
  - Compare HM + open Rémy rows + Koka effect rows against Rich Hickey's set-theoretic / Spec / data-first philosophy on real KikkoScript examples.
  - Directly governs prelude naming consolidation, `Record` vs. `Map` convergence, `opaque type` vs. boundary specs, and lexical/immutable `protocol` dispatch.

---

## Tier 1 — Immediate Security, Correctness & High-Compounding Foundations

### Sandbox & VM Correctness Fixes (Code-Verified Red-Team Findings)
- [ ] **Cap compile-time macro `Fiber` execution (`crates/kikkoscript/src/compiler/expand.rs`)**
  - Pass a deterministic `step_budget` into `Fiber::call_closure` during macro expansion so untrusted scripts cannot hang `Host::sandbox` at compile time with an infinite tail-recursive macro.
- [ ] **Add heap memory-byte budget to `Fiber` and `Host::sandbox`**
  - Track/cap allocated collection & string bytes (`+`, `str-repeat`, `str-replace`, list doubling) so a 30-step `s := s + s` loop cannot OOM a sandboxed host.
- [ ] **Harden `Host::with_read_root` (`crates/kikkoscript/src/host.rs`)**
  - Enforce a configurable max-bytes read cap and reject non-regular files (FIFOs/devices) + minimize symlink TOCTOU risk.
- [ ] **Eliminate `ProtocolInner` lock-poison panics & local recursive `Arc` cycle leaks**
  - Replace `.lock().unwrap()` in `crates/kikkoscript/src/vm/fiber/effects.rs` with poison-safe recovery (or an immutable/cycle-free dispatch structure) and ensure locally created recursively extended protocols drop with zero reference cycles.

### "Platinum" Rust Embedding & Interop (`Host`, `Inject`, Pods)
- [ ] **Upgrade `Host` embedding API (`crates/kikkoscript/src/host.rs`)**
  - `Host::with_fn`: inline pure native Rust functions (executed like `Builtin`, skipping `Fiber` suspend/resume overhead for hot loops).
  - Opaque `UserData` handles (`Arc<dyn Any + Send + Sync>`) + batch/streaming effect helpers (e.g., pass a compiled `Regex` or DB handle once instead of re-serializing across the boundary).
  - `Host::call_fn`: repeatedly invoke named exported `.kk` functions from Rust with typed `Inject` args/returns.
  - `#[derive(Inject)]` for plain Rust structs and enums (not just `#[derive(Effect)]`).
  - O(1) effect dispatch table keyed by effect name / `EffectId` (replacing linear `Vec<EffectHandler>` scan).
  - Precompiled bytecode loading (`Host::run_bytecode`) and `Host::eval_async` (runtime-agnostic `Future` driver over `Send` fibers).
  - **Deterministic Effect-Trace Record & Replay**: record yielded `Step::Effect` logs and replay executions deterministically for debugging & regression tests.
- [ ] **Babashka-Style Pod / RPC Bridge (`effect Pod-Call`)**
  - Single capability-gated host effect speaking JSON/CBOR over stdin/stdout to standalone external CLI helpers (`kk run`), 100% mockable in `kk test` via `handle`.

### Core Math, Binary Data & String Ergonomics
- [ ] **Bake core math & numeric conversion primitives into core/stdlib**
  - `abs`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `sqrt`, `exp`, `log`, `sin`, `cos`, `tan`, `int-to-float`, `float-to-int`, `parse-int`, `parse-float`, bitwise ops (`band`, `bor`, `bxor`, `shl`, `shr`), and a seedable deterministic PRNG effect (`Random`).
  - Evaluate dense contiguous `Float64` / immutable `Bytes` buffer primitives for binary I/O, storage engines, and numerical workloads.
- [ ] **String interpolation & multi-line heredocs**
  - Add ergonomic string interpolation (weighing `#{expr}` vs. `{expr}` against record syntax).
  - Add multi-line heredocs after carefully comparing Raku (`Q:to/END/`, indentation stripping) vs. Zig (`\\` line-prefix literals).
  - Clarify and support explicit UTF-8 grapheme cluster vs. Unicode scalar value operations.

### Concurrency & Parallelism (Design Before More Syntax!)
- [ ] **First-class structured concurrency & parallelism** *(after Tier 0 type-system decision)*
  - First-class `Fiber` / coroutine primitives (`spawn`, `yield`, `join`), bounded typed channels + `select`, and structured cancellation wired directly into LIFO `defer` cleanup.
  - Lightweight `popol`-style `poll()` reactor option for standalone `kk run` (zero Tokio bloat, zero colored functions inside `.kk`).
  - Parallel multi-core primitives (`par-map`, task pools) leveraging KikkoScript's already-`Send` `Fiber`s.

### Real-World Dogfooding
- [ ] **Write a real 500–1,000-line KikkoScript application + `kk test` suite**
  - Build a non-trivial `.kk` program (e.g., a real parser/JSON evaluator or Kikko/Nix config tool) to uncover ergonomic paper cuts before adding more surface syntax.

---

## Tier 2 — Compounding Compiler, VM & Tooling Improvements

### Diagnostics, Macros & Editor Tooling
- [ ] **Macro expansion stack traces & provenance diagnostics**
  - Show both macro definition spans and call-site expansion chains in compile & runtime errors.
- [ ] **`kk check --json` + lightweight LSP foundation**
  - Machine-readable JSON diagnostics (great for editors and agent loops) and hover inferred types / go-to-definition.
- [ ] **Review `quote` / `eval` & typed-AST macro introspection**
  - Evaluate cleaner quasiquote ergonomics for writing `TokenTree` macros and whether opt-in typed-AST introspection is warranted for DSL/serialization macros.

### VM Performance & Compilation Latency (Implement Cleanly Once Core Settles)
- [ ] **Pre-compile / cache `prelude.kk`**
  - Avoid re-lexing, re-parsing, and re-typechecking all ~450 lines of `prelude.kk` on every `Host::eval_str` call (embed serialized/cached prelude AST/schemes/bytecode once core prelude stabilizes).
- [ ] **Compact `Data` & small-record representation**
  - Reduce stack slot footprint from wide tagged Rust enum; represent small records (<=8 fields) with flat sorted arrays instead of pointer-chasing `BTreeMap`s.
- [ ] **Segmented frames for `handle` / `restart`**
  - Avoid allocating a fresh child `Fiber` + `Vec<Slot>` heap buffer on every `handle` / `restart` block.
- [ ] **Type-specialized bytecode & inline polymorphic caches (PIC)**
  - Leverage static HM type metadata to emit specialized unboxed/fast opcodes (`AddInt`, `AddFloat`) and inline caches for `ProtocolMethod` dispatch.
- [ ] **Evaluate persistent HAMT / RRB-vector structural sharing**
  - Benchmark `Arc::make_mut` Vaporization vs. persistent HAMT/RRB trees for large shared `Map`/`Set`/`List` workloads; keep copy-on-write for small collections and adopt structural sharing only if real workloads justify the complexity.
- [ ] **Replace `structopt` in `kikkoscript-cli` with a tiny CLI parser**
  - Swap legacy `structopt` for a minimal parser (e.g., `lexopt` or `pico-args`, avoiding heavy `clap` bloat).
- [ ] **Cross-platform CI matrix & versioned bytecode ABI**
  - Automate checks across `x86_64-linux`, `aarch64-linux`, and `aarch64-darwin`, plus microbenchmark tracking once VM layout stabilizes.

---

## Tier 3 — Gated on Tier 0 (HM vs. Rich Hickey Type-System Decision)

- [ ] **Resolve dual prelude naming (`first`/`head`, `reduce`/`fold`, `count`/`length`)** into one canonical vocabulary.
- [ ] **Immutable / lexically sound `protocol` dispatch** (revisit mutable `ProtocolInner.impls` vs. lexically scoped handlers / implicit modules / static typeclass dictionaries).
- [ ] **`Record` vs. `Map` ergonomics & data-driven selection schemas** (evaluate Clojure 1.13 `:select`/`:all`/`:missing`/`:excess` data selectors + optional record defaults).
- [ ] **Module visibility & unforgeable invariants** (`opaque type` vs. generative tokens/brands vs. boundary specs).
- [ ] **Conceptual unification ("Going Picasso")**: review whether `handle`, `restart`, `defer`, `protocol`, and `mod` can be unified onto an even smaller orthogonal core.

---

## Tier 4 — Umibudo Package Manager & Long-Term Formalization

- [ ] **Implement `umibudo` package manager (`Umibudo.toml` + `Umibudo.lock`)** *(after core concurrency & parsing)*
  - Git-native, commit-pinned and local `path = "..."` dependencies with deterministic lockfile resolution (zero centralized registry server).
  - First-class cooperation with Nix flake inputs for Kikko.
- [ ] **Written soundness sketch & core language specification** *(deferred until core syntax & type system stabilize)*
  - Document formal invariants for `EffectRow` polymorphism, `mut` Value Restriction, `RecordUpdate` row splitting, and protocol dispatch.
