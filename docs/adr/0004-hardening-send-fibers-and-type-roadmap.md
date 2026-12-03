# ADR-0004: Zero-Unsafe Safe Stack, Send-Safe Fibers, Copy-on-Write Data, and Type-Roadmap Sequencing

- **Status**: Accepted
- **Date**: 2026-12-03

## Context

At the completion of Phase 4 (`bbd09ab`), we conducted a multi-perspective
architectural review of KikkoScript’s codebase and Phase 5 plan from the
vantage points of Nim’s creator (@Araq / Nimony Nim 3), the OCaml stewards at
INRIA, Rust core committers, Rich Hickey (Clojure), John McCarthy (Lisp), and
Daan Leijen (Koka). That audit uncovered concrete flaws in the existing code
and sequencing hazards ahead of static type inference (`unify.rs`):

1. **`vm/tag.rs` NaN-boxing anti-optimization & safety risk**: `Tagged` used
   `unsafe` 48-bit pointer-to-integer bit-packing (violating Rust Strict
   Provenance and panicking on 57-bit LA57 / ARM64 MTE pointers) while *still*
   heap-allocating (`Box::new`) every single `Data::Integer(i64)` pushed onto
   the VM stack.
2. **Non-`Send` errors and fibers (upstream Issue #46)**: Using `Rc` for
   `Source`, `Lambda`, upvalues, `RecGroup`, and `ContinuationHandle` prevented
   `Fiber`, `Closure`, `Data`, `Syntax`, and `Trace` from crossing Rust thread
   boundaries or integrating with `anyhow` / `tokio` / `Box<dyn Error + Send + Sync>`.
3. **`O(n²)` collection copying**: `Data::List(Vec<Data>)` and
   `Data::Record(BTreeMap<String, Data>)` deep-cloned all elements on every
   `Load` and list concatenation (`[..log, msg]`).
4. **Incomplete bytecode verification & missing runtime guardrails**:
   `Lambda::verify()` only inspected the top-level lambda without recursing
   into nested `Data::Lambda` constants, `Data::Map` panicked in `Display`/`Debug`,
   and `Fiber` had no call-frame depth or optional step-budget limits.
5. **Phase 5 sequencing prerequisites**:
   - Combining Hindley-Milner polymorphism with unrestricted mutable bindings
     requires either immutable-by-default bindings or the ML Value Restriction
     to preserve soundness (Milner / Wright / Hickey).
   - Following OCaml 5 and Koka (Daan Leijen), Phase 5 should implement
     **value types + Rémy row polymorphism** cleanly first and layer **effect
     rows** cleanly second—using the same row-unification engine.
   - Record literal syntax `{ x: val }` must be disambiguated from type
     annotations `x: Type` before enabling `Sugar::Is`.
   - Aborting effect handlers (`| Fail msg -> -1`) will eventually want
     deterministic cleanup hooks (`finally` / `discontinue`) when OS resource
     handles are introduced.

## Decisions (Phase 4.5 — Hardening & Embeddability)

1. **Delete `vm/tag.rs` and enforce `#![forbid(unsafe_code)]` on ALL 4 crates**
   - Replace `Vec<Tagged>` in `Stack` with `Vec<Slot>` directly.
   - `Data::Integer(i64)`, `Float`, `Boolean`, and `Unit` now live inline on
     the VM stack with zero per-push heap allocations, full 32-bit/WASM/ARM64
     MTE/LA57 portability, and zero `unsafe` code anywhere in the workspace.
2. **`Arc`-backed `Send` Runtime & `Send + Sync + Error` Diagnostics**
   - Migrate immutable `Source` and `Lambda` from `Rc` to `Arc`.
   - Migrate `Upvalue`, `RecGroup`, and `ContinuationHandle` to `Arc<Mutex<...>>`
     / `Weak<RecGroup>` / `Box<dyn Any + Send>` so `Fiber`, `Closure`, `Data`,
     `Effect`, and `Module` are automatically `Send` via Rust auto-traits with
     zero `unsafe impl Send`.
   - Implement `std::error::Error` for `Syntax` and `Trace` (both `Send + Sync`).
3. **Copy-on-Write Lists and Records (`Arc::make_mut`)**
   - Wrap `Data::List(Arc<Vec<Data>>)` and `Data::Record(Arc<BTreeMap<String, Data>>)`.
   - `Load`, pattern destructuring, and passing collections to functions become
     `O(1)` reference-count increments, while unique-owner list concatenation
     (`+` / `[..xs, y]`) mutates in-place via `Arc::make_mut`—laying the exact
     foundation of Koka’s Perceus / Isaac’s Vaporization model.
4. **Recursive Bytecode Verification, Safe Formatting, and Fiber Guardrails**
   - Make `Lambda::verify()` recursively validate every nested `Data::Lambda`
     constant.
   - Implement `Display` and `Debug` for `Data::Map` (eliminating all
     `_ => panic!` arms in `data.rs`).
   - Add `Fiber::with_max_frames(usize)` (default `1024`) and
     `Fiber::with_step_budget(usize)` (optional fuel limit) returning clean
     runtime `Trace` errors instead of hanging or exhausting host memory.
   - Add `proptest` compiler fuzzing asserting no arbitrary input panics
     `compile()` and all compiled bytecodes pass recursive `Lambda::verify()`.

## Consequences

- Every crate in the workspace (`kikkoscript-common`, `kikkoscript-derive`,
  `kikkoscript`, `kikkoscript-cli`) enforces `#![forbid(unsafe_code)]` with
  zero external runtime dependencies in the core crates.
- Rust hosts (such as Kikko) can compile scripts, propagate `Syntax`/`Trace`
  via `?`, and move suspended `Fiber`s freely across OS threads or async tasks.
- Phase 5 can now proceed onto a clean, fast, thread-safe, fuzz-hardened core.
