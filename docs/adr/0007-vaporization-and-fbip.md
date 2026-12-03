# ADR-0007: Static Last-Use Vaporization (`Opcode::Move`) and Functional-but-in-Place Updates

- **Status**: Accepted
- **Date**: 2026-12-03

## Context

In Phase 4.5 (ADR-0004), KikkoScript adopted Copy-on-Write `Arc<Vec<Data>>` lists
and `Arc<BTreeMap<String, Data>>` records (`Arc::make_mut`). However, in a
naively compiled stack VM, evaluating `acc + [x]` inside a tail-recursive loop
still clones `acc` on every iteration: `Opcode::Load` increments `Arc::strong_count`
from `1` to `2` (one reference in the operand stack, one still sitting in the
dead local frame slot), defeating `Arc::make_mut` and causing $O(N^2)$ copying.

This is the exact optimization opportunity Isaac Clayton described in
*Vaporization and Modern Memory Management* (and Koka’s Perceus / Functional-
but-in-Place paradigm): when a local variable is at its **static last use**,
the compiler can **move** ownership out of the frame slot so `Arc::strong_count`
remains `1`, allowing pure immutable operations to mutate backing storage
in-place invisibly.

## Decisions

### 1. Static Backward Liveness Analysis (`compiler/vaporize.rs`)
- For each lexical scope (`Lambda`, `Module`, `Handle`, `Restart`, root),
  `vaporize::analyze_scope_moves` performs an exact backward liveness pass
  mirroring `Compiler::walk`’s evaluation order:
  - A local variable read `Base::Symbol(sym)` is marked as a **move site**
    (`Opcode::Move`) iff:
    1. `sym` is local to the current scope (not a nonlocal capture).
    2. `sym` is not captured by any nested closure, module, handler, or restart.
    3. `sym` is not exported live at the end of a `mod { ... }` scope.
    4. `sym` is not live along any control-flow path following this read
       (with branch union across `if`/`match` and kill sets on `Assign`).
- A strict site-count assertion verifies that `vaporize` and `Compiler::walk`
  visit every `Base::Symbol` in identical order (fuzz-tested via `proptest`).

### 2. Safe `Opcode::Move` & Zero-Clone FbiP `Opcode::Add`
- `Opcode::Move <local_idx>` calls `Stack::move_local_data`, replacing a
  non-captured `Slot::Data(d)` with `Slot::NotInit` via `std::mem::replace`
  (zero `unsafe`, zero refcount bump).
- In `Fiber::add`, list concatenation (`[..acc, x]` / `acc + [x]`) uses
  `Arc::make_mut(&mut l)` combined with `Arc::try_unwrap(r)` so both the LHS
  buffer and RHS elements are reused in place in amortized $O(1)$ per element.
- String concatenation (`s + chunk`) likewise moves `s` in place without
  cloning when uniquely owned.

### 3. Functional Record Update `{ ..rec, field: val }` (`Opcode::RecordUpdate`)
- To pair Rich Hickey’s immutable-map ergonomics (Clojure’s `assoc`) with
  Isaac Clayton’s FbiP vaporization, KikkoScript adds symmetric record spread
  updates: `{ ..user, age: user.age + 1 }`.
- `Compiler::record_update` evaluates field values first and the base record
  expression last (when side-effect-safe, or in deterministic order matching
  `vaporize`), so `{ ..user, age: user.age + 1 }` reads `user.age` via
  `Opcode::Load`, then moves `user` via `Opcode::Move` directly into
  `Opcode::RecordUpdate` (`Arc::make_mut(&mut map)`), mutating the backing
  `BTreeMap` in place whenever uniquely owned while transparently cloning on
  write whenever aliased.
- `Unifier` types `{ ..rec, k: v }` with open Rémy record rows, preserving all
  untouched fields and row tails while updating or extending `k`.

### 4. Branch-Universal Tail Call Optimization (`Fiber::tail_return_locals`)
- Single-pass Vaporized accumulators like `map`, `filter`, `take`, `zip`, and
  `fold` recurse inside `match` arms and `if` `then`-branches, which compile
  an unconditional `Opcode::Jump` to the join point before `Opcode::Return`.
- `Fiber::tail_return_locals` follows chains of unconditional `Opcode::Jump`
  instructions to detect tail position across every `if` branch, every `match`
  arm, and nested control-flow combinations, ensuring all FbiP recursive loops
  execute in strict $O(1)$ call-stack space as well as amortized $O(N)$ time.

### 5. Soundness with Delimited Continuations
- Because KikkoScript’s algebraic effect and condition continuations are
  strictly **one-shot**, no suspended stack frame can ever be resumed twice.
  A local slot consumed by `Opcode::Move` before a `raise`/`warn`/effect call
  can therefore never be re-read by a second resumption, keeping static
  last-use Vaporization 100% sound across all effect handlers and restarts.
