# ADR-0005: Kebab-Cased Naming, Lisp-Grade Conditions System, and Rich Hickey Design Charter

- **Status**: Accepted
- **Date**: 2026-12-03

## Context

Prior to Phase 5 (persistent REPL, standard prelude, and Hindley-Milner + effect
row type inference), three foundational ecosystem ergonomics were established:

1. **Kebab-cased naming**: Supporting hyphenated names (`my-var`, `parse-entry`,
   `Not-Found`, `src/my-math.kk`) across identifiers, nominal labels, record
   fields, macros, and module filenames, matching Lisp/Clojure/Nix ergonomics.
2. **Lisp-grade Conditions System**: Elevating KikkoScript’s algebraic effects
   and one-shot delimited continuations into a first-class, Pitman-grade
   condition & restart system (`raise`, `warn`, `restart`, `handle`,
   `invoke-restart`, `has-restart`, `available-restarts`, `decline`) that serves
   as the path of least resistance for error handling across the ecosystem—and
   fulfills Isaac Clayton’s original `opcode.rs` intent that runtime errors like
   `Zero-Div` raise recoverable effects.
3. **Rich Hickey Design Charter**: Regularly consulting Rich Hickey’s
   data-oriented, immutable-by-default principles—preserving open structural
   records and open nominal labels, and moving toward immutable-by-default
   lexical bindings (with Value Restriction / explicit mutability or algebraic
   `State` effects) before static Hindley-Milner inference in Phase 5b.

## Decisions

### 1. Kebab-Cased Naming (`0ac9868`)

- Internal hyphens (`-`) continue an identifier or nominal label only when
  immediately followed by an alphanumeric character (`foo-bar`, `utf-8`,
  `Not-Found`).
- Infix subtraction (`a - b`), arrow (`x->y`), numeric subtraction (`1-2`),
  unary negation (`-x`), and trailing hyphens (`foo-`) remain operators.
- When `Hoister` encounters an undefined hyphenated identifier (such as `x-y`),
  it emits a dedicated `Note` hint reminding the user to put spaces around `-`
  for subtraction (`x - y`).
- Canonical ecosystem naming rules (universal `kebab-case`, `Title-Kebab`
  labels/effects/conditions, and Clojure-to-ML naming semantics) are codified in
  [`docs/style-guide.md`](../style-guide.md).

### 2. Lisp-Grade Conditions & Restarts Built on Algebraic Effects

Rather than bolting a separate exception unwinder onto the VM, KikkoScript
unifies Common Lisp’s three-role condition model directly onto algebraic effects
and one-shot delimited continuations:

- **Canonical Condition IDs**: `CONDITION_EFFECT_ID` (fatal if unhandled) and
  `WARNING_EFFECT_ID` (advisory; auto-resumes with `()` if unhandled) live in
  `kikkoscript-common::effect`. User generative `effect Name` allocations begin
  above the reserved range (`>= 100`).
- **Signaling (`raise` / `warn`)**:
  - `raise <value>` signals a serious condition without unwinding the stack.
    By convention, conditions are open nominal labels wrapping open records
    (e.g., `Malformed-Entry { raw: bad }`, `Not-Found { key: k }`).
  - `warn <value>` signals a non-fatal advisory condition that returns `()` if
    no handler intercepts it, or can be logged, collected, or escalated to
    `raise` by any enclosing handler.
- **Built-in Recoverable VM Conditions**:
  - Integer/float division and remainder by zero raise
    `Zero-Div { dividend, divisor, op, message }`.
  - Missing record field access raises
    `Missing-Field { field, record, message }`.
  - Non-exhaustive `match` raises `Match-Fail { value, message }`.
  - All three convert cleanly into descriptive runtime `Trace` errors when
    unhandled at the top level, preserving strict fail-fast defaults while
    making recovery effortless inside `handle`.
- **Named Restarts (`restart`)**:
  ```kikkoscript
  restart {
      ...
  } {
      | use-value v  -> Ok v
      | skip-entry _ -> Skipped
  }
  ```
  As a condition bubbles outward through active `restart` blocks, each block
  appends its offered restart names to `Effect::restarts` (innermost first)
  without unwinding the stack.
- **Unified `handle` Ergonomics**:
  Inside any `handle <expr> { ... }` block:
  - Unbound nominal labels (`| Zero-Div _ -> ...`, `| Malformed-Entry { raw: r } -> ...`)
    automatically match signaled conditions and warnings without `effect`
    boilerplate, `| Warning w -> ...` matches only advisory warnings (`warn`),
    `| Condition c -> ...` matches any condition or warning, and bound lexical
    effects (`| Ask () -> ...`, `| m1.Read () -> ...`) continue to match by
    generative `EffectId`.
  - Every handler arm receives five lexically scoped capabilities:
    - `resume`: direct value resumption (`resume 0`)
    - `invoke-restart`: invoke a live restart (`invoke-restart ("use-value", 0)`
      or zero-arg `invoke-restart "skip-entry"`)
    - `has-restart`: dynamic restart discovery (`has-restart "skip-entry"`)
    - `available-restarts`: list of currently active restart names (innermost first)
    - `decline`: pass the condition (with all active restarts intact) to the
      next enclosing handler without unwinding (`decline ()`)
  - Omitting `resume` / `invoke-restart` / `decline` aborts cleanly (`handler-case`).
  - Embedded Rust hosts also see `Effect::is_condition()`, `Effect::is_warning()`,
    and `Effect::restarts()`, and can drive recovery via
    `Fiber::resume_signal(Some(ResumeSignal::InvokeRestart(name, val)))`.

### 3. Immutable-by-Default Bindings & Rich Hickey Critic Charter

Every major design milestone is audited against Rich Hickey’s core principles
alongside Isaac Clayton’s mature Passerine vision (inductive values, algebraic
effects, and Functional-but-in-Place vaporization):

- **Open data over closed hierarchies**: Keep records and nominal labels open,
  structural, and pattern-matchable (conditions themselves are plain open
  labeled records).
- **Immutable values by default (`=`), explicit mutation (`mut` / `:=`)**:
  - Plain `pattern = expr` ALWAYS introduces a fresh immutable lexical binding
    in the current scope (shadowing earlier or outer bindings without ever
    silently mutating them; closures always capture lexical values, and `if` /
    `match` branch locals never leak outward).
  - Mutable bindings must be opted into visibly with `mut pattern = expr`, and
    mutated explicitly with `pattern := expr` (familiar from OCaml and Koka).
    Applying `:=` to an immutable or undeclared variable is a compile-time
    `Syntax` error recommending `mut` or an algebraic `State` effect.
  - This guarantees that every plain `=` binding is single-assignment and
    polymorphism-safe for Phase 5b’s Hindley-Milner type checker (`unify.rs`)
    while preserving universal cycle-free `LoadSelf` / `RecGroup` recursion.
