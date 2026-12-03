# ADR-0003: In-Language Algebraic Effect Handlers, Generative Effect Identity, and Cycle-Free Recursive Closures

- **Status**: Accepted
- **Date**: 2026-12-03

## Context

Our self-critique in [`docs/epics/0001-completing-passerines-core.md`](../epics/0001-completing-passerines-core.md)
identified two structural gaps left over from the initial bootstrap:

1. **Host-only effects**: Commit `ab3fc0e` connected `effect Name` to Rust host
   handlers (`Step::Effect`), but KikkoScript programs still could not install
   their own in-language effect handlers (`handle`), capture delimited
   continuations (`resume`), or prevent cross-module name collisions between
   unrelated `effect Read` declarations.
2. **Recursive-closure reference cycles**: Because hoisted closures capture a
   strong `Rc<RefCell<Option<Data>>>` cell and store themselves back inside that
   same cell, every recursive or mutually recursive function (`fib`, `even`/`odd`)
   formed a permanent reference cycle that leaked memory on drop. This also
   contradicted Isaac Clayton’s Vaporization FAQ requirement that closure
   captures move toward acyclical, immutable structures.

## Decisions

### 1. Generative Scoped Effect Identity (`EffectId`)

- Every `effect Name` declaration compiles to `Opcode::Effect`, which allocates
  a fresh monotonic `EffectId` (`AtomicU64`) at runtime and produces
  `Data::Effect(EffectId, String)`.
- Two separate `effect Read` declarations (in different modules or different
  calls to a parameterized module functor) receive distinct `EffectId`s and
  never collide when matched by `handle`.
- Rust host FFI (`#[derive(Effect)]` and `Effect::matches::<T>()`) continues to
  match by effect name (`T::NAME`), keeping host embedding ergonomic with zero
  breaking changes.

### 2. Deep One-Shot Delimited Effect Handlers (`handle` + `resume`)

- Syntax mirrors `match`:
  ```kikkoscript
  handle <expr> {
      | Ask ()     -> resume 42
      | Fail msg   -> "caught: " + msg
  }
  ```
- Compilation lowers `handle` into two closures evaluated by `Opcode::Handler`:
  1. `body_thunk = () -> <expr>` executed inside a child `Fiber`.
  2. `dispatch_fn = (raised_eff, payload, resume) -> ...` compiled using the
     existing fallible pattern-matching engine (`destructure_fallible`), matching
     both the nominal `EffectId` (supporting qualified paths like `m1.Read`) and
     fallible payload patterns (`| Ask 0 -> ... | Ask n -> ...`).
- **Automatic Forwarding**: When no arm of `dispatch_fn` matches, the compiled
  fallthrough emits `resume (raised_eff payload)`—re-raising the unhandled
  effect in the enclosing scope (an outer `handle` block or the Rust host) and
  forwarding its response back into the inner continuation. This handles
  arbitrary nesting with zero forwarding state machines.
- **One-Shot Delimited Continuations (`ContinuationHandle`)**: The `resume`
  value bound in every arm is a first-class callable `Data::Continuation` backed
  by an opaque `Rc<RefCell<Option<Box<dyn Any>>>>` (keeping `kikkoscript-common`
  `#![forbid(unsafe_code)]` with zero external dependencies and no circular
  crate dependency on `Fiber`).
  - Calling `resume v` consumes the one-shot continuation and resumes the
    suspended child `Fiber` under the same deep handler.
  - Calling `resume` in tail position reuses the current stack frame via `Fiber`’s
    existing TCO check, so tail-resumptive handlers run in `O(1)` stack space
    across tens of thousands of effects.
  - Ignoring `resume` aborts the handled computation cleanly and drops the child
    `Fiber` immediately.
  - Capturing `resume` inside a closure and returning it out of `handle` yields
    first-class generators and cooperative coroutines (realizing Isaac’s
    *"All You Need are Coroutines and Pattern Matching"*).
  - Calling the same one-shot continuation twice returns a clean runtime `Trace`
    error.

### 3. Breaking Recursive Closure Reference Cycles (Phase 4b)

- **Tier 1 (`Opcode::LoadSelf`)**: Direct self-recursive bindings (`f = pat -> ... f ...`)
  that are never mutated after definition compile self-references to
  `Opcode::LoadSelf`, pushing a clone of the currently executing closure without
  allocating a heap capture cell or creating any `Rc` cycle.
- **Tier 2 (`Weak` Upvalue Back-Edges for Mutual Recursion)**: Mutually
  recursive hoisted closure groups (`even`/`odd`) own their sibling closures in
  a shared `Rc` group while intra-group captures hold `Weak` references upgraded
  on call (always valid while any external handle or active `Fiber` keeps the
  group alive). Once the last external handle drops, the entire cycle frees
  deterministically with zero leaked bytes.

## Consequences

- `kikkoscript-common` and `kikkoscript` retain zero external runtime
  dependencies and `#![forbid(unsafe_code)]` on `kikkoscript-common`.
- `Fiber` gains full in-language algebraic effects, exceptions, state, logging,
  mocking, and first-class generators without any garbage collector.
- Verified with dedicated integration tests covering aborting, tail-resumptive
  (10,000+ effects), post-processing, nested forwarding to both outer `handle`
  and Rust host, cross-module `EffectId` isolation, generator coroutines, and
  double-resume error safety (Phase 4a), plus deterministic drop-leak tests for
  direct and mutual recursion (Phase 4b).
