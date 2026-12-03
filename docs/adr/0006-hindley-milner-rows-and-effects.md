# ADR-0006: Zero-Annotation Hindley-Milner, Open Rémy Rows, and Effect-Row Inference

- **Status**: Accepted
- **Date**: 2026-12-03

## Context

Phase 5b completes Isaac Clayton’s original type-system vision sketched in
`crates/kikkoscript-common/src/ty.rs` (`<arg> -> <body> / <effect>`) and the
empty `crates/kikkoscript/src/compiler/unify.rs` module, while upholding our
**Rich Hickey Critic Charter** (ADR-0005): static checking must **preserve open
structural data** (open records, open nominal labels, open condition rows) and
never force closed class hierarchies or mandatory type annotations.

## Decisions

### 1. Constrained-Variable Hindley-Milner (`Any < Addable < Numeric`)
- Principal type inference uses Rémy’s level-based generalization (`Scheme`)
  with occurs checks and automatic level adjustment.
- Overloaded arithmetic and concatenation operators use a lightweight two-step
  kind lattice (inspired by SML/Elm):
  - `Addable` (`+`): satisfied by `Int`, `Float`, `String`, and `[a]`.
  - `Numeric` (`-`, `*`, `/`, `%`, `**`, unary `-`, `<`, `<=`, `>`, `>=`):
    satisfied by `Int` and `Float` (`Numeric` refines `Addable`).
- Thus `add = (a, b) -> a + b` infers `forall a: Add. (a, a) -> a`, `sq = x -> x * x`
  infers `forall a: Num. a -> a`, and `1 + "hi"` fails statically with a clear
  unification diagnostic.

### 2. Open Rémy Structural Records & Nominal Variants
- **Records (`FieldRow`)**: Record literals construct closed rows
  `{ x: Int, y: Int }`, while field projections (`r.x`) and record patterns
  constrain open rows `{ x: a | r }`. Adding extra fields to data maps never
  breaks existing consumers (Rich Hickey open data).
- **Nominal Labels (`Variant(FieldRow)`)**: Labels (`Some x`, `None`, `Ok v`,
  `Malformed-Entry { raw: s }`) inhabit open polymorphic variant rows
  `[Some a, None () | r]`. Exhaustive `match` expressions without a wildcard
  close the expected variant row; `match` expressions with `_` or a variable
  catch-all keep the row open.
- **Polymorphic Module Exports**: Static `mod { ... }` exports retain their
  polymorphic `Scheme`s across `m.f` projections and `use m.{f}` imports so
  generic module functions (such as `m.id 1` and `m.id "hi"`) remain fully
  polymorphic.

### 3. Value Restriction & Monomorphic `mut` Soundness
- Building directly on Phase 4.7 (immutable-by-default `=` vs. explicit `mut` /
  `:=`), `Hoister::hoist_with_meta` passes `mutable_symbols` directly to
  `Unifier`.
- Immutable pure bindings generalize freely (`let`-polymorphism), while `mut`
  bindings and effectful expressions stay monomorphic (ML Value Restriction),
  preventing unsound polymorphic mutable references.

### 4. Koka-Style Effect Rows (`a -> b / <Eff | e>`)
- Every function type carries an extensible set-based `EffectRow`.
- User `effect Name` declarations allocate distinct static `EffectTag` IDs
  matching runtime generative `EffectId`s, so unrelated `m1.Read` and `m2.Read`
  effects never collide during static discharge.
- `raise` adds `Condition`, `warn` adds `Warning`, and `handle` statically
  discharges handled lexical effects, `Warning` (`| Warning w -> ...`), or
  both `Condition` and `Warning` (`| Condition c -> ...`), forwarding all
  remaining effects cleanly to the enclosing row.
- Unconstrained local effect variables on pure functions are elided in
  pretty-printed output (`Int -> Int` rather than `Int -> Int / e`), while
  higher-order effect polymorphism (`((a -> b / e), [a]) -> [b] / e`) is
  displayed explicitly.

### 5. Gradual / Ergonomic Integration (`kk check`, `:type`, `compile_checked`)
- Full static type & effect inference is exposed via `typecheck*`,
  `compile_checked*`, `Session::type_of`, `kk check <path>`, and `:type` / `:t`
  in the `kk` REPL, and statically verifies the entire pure-KikkoScript
  `prelude.kk` standard library.
- Raw `compile()` remains available for dynamic VM experimentation (such as
  interactive recovery from runtime `Missing-Field` and `Match-Fail`
  conditions).
