# ADR-0002: Core Architecture, Runtime Model, and Incremental Roadmap

- **Status**: Accepted
- **Date**: 2026-12-02

## Context

KikkoScript inherits Passerine at the end of `big-refactor` (`passerine-base`).
As documented in [`docs/upstream/passerine-vision-audit.md`](../upstream/passerine-vision-audit.md),
that branch established Isaac Clayton’s target architecture—token-tree macros,
effect-driven fibers, zero-copy Rust FFI via `#[derive(Effect)]`, and a
multi-crate workspace—but was merged while the compiler passes and VM were
disconnected.

## Architectural Precedents

1. **Embeddable Rust Bytecode VM as Primary Runtime**
   - KikkoScript’s primary value is an in-process, Lua-like embeddable Rust VM
     plus standalone CLI execution.
   - We do **not** retire the Rust VM in favor of external MiniVM or LLVM
     dependencies. Instead, we preserve clean IR boundaries between compiler
     passes so alternative backends (e.g., WASM or native codegen) remain
     possible in the future without distorting the core.

2. **Effect-Driven Fiber FFI (Pure Core, Host-Injected Capabilities)**
   - Following `fiber.rs` and `std/kernel.kk`, `Fiber` execution remains pure
     and raises typed algebraic effects (`#[derive(Effect)]` / `Inject`) to the
     host scheduling environment rather than storing raw Rust function pointers
     or ambient OS IO inside the VM.
   - This directly implements Isaac’s FFI design while giving embedders natural
     capability control and a clean path to execution budgeting/sandboxing.

3. **Decoupled Compilation Staging**
   - Canonical pipeline order:
     `Source -> Lexer -> Reader (TokenTree) -> Expander (hygienic macros) -> Parser (AST) -> Desugarer (CST) -> Hoister (SST) -> Typechecker/Unifier (HM + effects) -> Compiler (Bytecode Lambda) -> Fiber VM`.
   - Hygienic macro expansion completes *before* static type inference runs,
     keeping both phases tractable and debuggable.

4. **Soundness & Memory Safety Before Optimization**
   - Every `unsafe` block in `crates/kikkoscript*` must be justified by a
     `// SAFETY:` invariant or replaced with safe Rust (starting with removing
     the unsound `unsafe impl Send for Fiber {}` over `Rc`/`RefCell` and
     replacing raw `mem::transmute` on `Opcode` / precedence enums).
   - Closure capture semantics and reference-cycle behavior will be audited
     explicitly on the path toward Isaac’s vaporization (functional-in-place)
     memory model.

5. **Incremental Delivery (No Big-Bang Rewrites)**
   - Heeding Isaac’s July 2022 postmortem, every milestone keeps `cargo test`
     green and ships small, verifiable passes.

## Roadmap Milestones

- **Milestone 0 — Bootstrap & Green Baseline**:
  Self-contained Nix flake, zero runtime deps on core (`proptest` gated behind
  optional feature), clean Rust 2021/Clippy build, unsound `unsafe` fixed, and
  baseline snippet test harness executing.
- **Milestone 1 — Finish `big-refactor` End-to-End**:
  Reconnect `Fiber` execution in `fledgling.rs` and `kk run`, work through the
  29 tests in `tests/regressions/`, and restore an interactive `kk repl`.
- **Milestone 2 — Algebraic-Effect Fiber FFI & Core Kernel**:
  Complete the `Effect`/`Handler`/`Inject` suspension loop on `Fiber`, wire the
  standard `Write`/`Show`/`Choice`/math/logic kernel effects, and provide a
  clean ergonomic Rust embedding API (`kikkoscript::run` / host scheduler).
- **Milestone 3 — Hygienic Token-Tree Macros (`Expander`)**:
  Finish `compiler/expand.rs` so macros written in KikkoScript transform
  `Spanned<TokenTree>` values hygienically at compile time.
- **Milestone 4 — Hindley-Milner Type Inference (`unify.rs`) & Vaporization**:
  Implement structural + effect-aware HM type inference, implicit-conversion
  traits, and last-use SSA annotations toward vaporization memory management.
