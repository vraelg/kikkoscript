# Wave 11 Pre-`v1.0` Frontier Opt-In Design & Tradeoff Dossier

**Date**: 2026-12-20
**Base Commit**: `fd9c20c` (clean `master`, post-Wave 8b)
**Scope**: Read-only codebase investigation by two independent `research` panelists (**Panelist 1 — PL Type-Theorist & Compiler Architect**; **Panelist 2 — Pragmatic Rustacean & KikkoScript Maintainer**) covering the three pre-`v1.0` candidates in `docs/roadmap-waves.md` (Section 7, Wave 11) and `TODO.md` (lines 98–110). No compiler, VM, or stdlib files were modified.

---

## 1. Executive Synthesis (Consensus & Divergence)

| Candidate | Panelist 1 (PL Theorist) | Panelist 2 (Pragmatic Maintainer) | Realistic Footprint (Prod / Total LOC) | New `.kkb` Opcodes | `Edition 2026` Freeze Urgency |
| :--- | :--- | :--- | :--- |---:| :--- |
| **A. Pattern `\|` Or-Patterns** | **OPT IN (Scoped)** | **OPT IN pre-`v1.0`** | ~550–930 / ~900–1,280 (stale backlog note: "~180 LOC") | 0 | **High** (governs `read.rs` / `split_arms_on_bar`, `::`, and `as` grammar rules) |
| **B. Pure-`.kk` Typed Sequence / `[Token-Tree]` / `Bytes` Combinators** | **DEFER POST-`v1.0`** | **DEFER POST-`v1.0`** | B1: ~410–560 / ~660–910; B2 (macro staging): ~710–1,060 / ~1,110–1,660 | 0 | **Zero** (purely additive stdlib or external `umibudo` package) |
| **C. Polymorphic Aborting Custom Effects (`-> Never`)** | **DEFER POST-`v1.0`** (3 soundness hazards + `.kkb`/FFI abort flag) | **CONDITIONAL OPT-IN** only with `effect Name :: Arg -> Never`, else defer to `v1.1` | ~220–330 / ~360–530 (plus `.kkb`/FFI runtime abort flag if made FFI-sound) | 0 (wire metadata bit if FFI-enforced) | **Zero** (`parse/decls.rs:1814` already rejects trailing signatures, so 100% additive post-freeze) |

---

## 2. Candidate A — Pattern `|` Or-Patterns (`| 1 | 2 -> ...`)

### 2.1 Codebase Demand & Why `Edition 2026` Freeze Matters
- Direct inspection of `examples/*.kk`, `prelude.kk`, and `std_*.kk` (~6.4k LOC) confirmed **10+ real duplicated match-arm sites** that would collapse cleanly with `|` or-patterns, including:
  - `examples/kikko-fleet-tui.kk:146-149, 164-166` (nested: `Ev-Key (Key-Down | Key-Char "j")`, `Ev-Key (Key-Char "q" | Key-Esc) | Ev-Eof -> None`)
  - `crates/kikkoscript/src/std_cli.kk:235-236` (nested in list pattern: `["-h" | "--help", .._]`)
  - `crates/kikkoscript/src/std_concurrency.kk:272-279` (4-way binding or-pattern sharing `k`)
  - `crates/kikkoscript/src/std_path.kk:37-38` (`["", ..rest] | [".", ..rest]`)
  - `crates/kikkoscript/src/std_stream.kk:48-49, 309-314` (`Continue value | Reduced value`)
  - `crates/kikkoscript/src/std_supervisor.kk:97-102` (tuple or-patterns)
  - `crates/kikkoscript/src/prelude.kk:116-148, 259-291, 999-1013` (4–5-way macro token matchers and intersection-typed `unwrap` / `unwrap-or`).
- Candidate A is the **only** candidate with genuine pre-freeze grammar-ambiguity pressure because locking down arm-bar splitting, `::` inside patterns, and `as` precedence before `Edition 2026` avoids breaking valid `1.0` programs later.

### 2.2 Exact Files, Realistic Scope & Concrete Technical Traps
The historical `~180 LOC` note predates Hybrid B Castagna narrowing, nominal records, struct-variant elaboration, Vaporization, and `inspect/`. `Pattern::` is matched across **22–26 files**:
- Core pipeline (~17 files): `construct/tree.rs`, `compiler/parse/{mod,control,decls}.rs`, `compiler/expand.rs`, `compiler/hoist.rs`, `compiler/separate.rs`, `compiler/unify/{infer,infer_effects,decls}.rs`, `compiler/unify/hybrid/narrow.rs`, `compiler/exhaust.rs`, `compiler/elaborate.rs`, `compiler/uncurry.rs`, `compiler/vaporize.rs`, `compiler/compile.rs`.
- Tooling & editors (~8 files): `format.rs`, `inspect/{hover,lint,symbols}.rs`, `session.rs`, `editors/tree-sitter-kikkoscript/grammar.js`, `editors/vscode/syntaxes/kikkoscript.tmLanguage.json`, `docs/`.

Seven concrete traps identified directly from source:
1. **`read.rs:502-521` newline erasure vs. `split_arms_on_bar` (`parse/control.rs:32-85`) & `expand.rs:1183-1260`**: Leading-`|` lines do not flush the current `line`, so `| 0 -> y :: Int | String\n| 1 | 2 -> z` flattens to one token slice where `| String | 1 | 2 -> z` is indistinguishable from a 3-way or-pattern unless `split_arms_on_bar` (and `expand_match_arm_line`) inspects `Span` newline boundaries or requires parenthesized `(y :: Int | String)` in single-line multi-arm matches.
2. **`::` inside patterns (`parse/mod.rs:92-99, 1860`)**: `Prec::Is < Prec::Union`, so `| x :: Int | String -> ...` parses as `x :: (Int | String)`. Separate typed alternatives require explicit parentheses: `| (x :: Int) | (x :: String) -> ...`.
3. **`as` vs. `|` precedence (`parse/mod.rs:95, 99`)**: `Prec::As > Prec::Union` matches Rust (requiring `(A | B) as x` rather than OCaml's `A | B as x`).
4. **Hybrid B zero-implicit-union-widening invariant**: Every alternative must bind the exact same variable set (mapping shared names to one `UniqueSymbol` in `hoist.rs:1193-1241`), and shared binder types across alternatives must combine via `join_effect_types` (identical base types + covariant effect rows), never implicitly synthesizing `Ty::Union` on unannotated arms.
5. **Maranget exhaustiveness (`exhaust.rs`) & Castagna narrowing (`narrow.rs`)**: Represent `Pat::Or(Vec<Pat>)` lazily in the usefulness matrix (avoiding `2^k` eager flattening; recursing into `complete_ctors`, `seen_ctors`, `ListAny`, `filter_matrix_for_member`, and `check_untagged_record_union_overlap_for_pat`). In `narrow.rs`, generalize `pattern_exact_ty` (Case 4), `pattern_domain_against` (Case 5), `filter_union_for_pattern` (Case 6), and intersection-arm dead-alternative skipping.
6. **Non-duplicating join-point lowering & FBIP (`compile.rs:1166, 2427`, `vaporize.rs:1072`)**: Never duplicate arm guards/bodies (which would break `SpanKey` tables and `sym_visit_count`). Emit `Copy` + `destructure_fallible` + per-alternative `emit_clear_locals` on failed alternatives + `Del`/`Jump` join point — **zero new `.kkb` Core opcodes**, preserving `Arc::strong_count == 1`. Disable `optimize_record_pat_in_place` lazy field hoisting in `elaborate.rs:2141` when a binding is shared across or-alternatives.
7. **LSP `rename` & Tree-sitter (`inspect/symbols.rs:1699-1799`, `grammar.js`)**: Ensure second-branch occurrences of a punned shared binder (`| Foo { x } | Bar { x } -> x`) remain `OccurrenceRole::PunnedFieldPat` (not `Reference`), deduplicate unused-variable warnings by `UniqueSymbol`, and resolve Tree-sitter LR(1) conflicts between `pattern` `|`, `match_arm` `|`, and `type_union` `|`.

### 2.3 Recommended Scoping (If Opted In)
- Allow top-level (`| 1 | 2 -> ...`) and nested (`| Some (1 | 2) -> ...`, `| ["-h" | "--help", .._] -> ...`) `Pattern::Or` in refutable positions (`match`, `handle`/`restart` payload patterns, and parenthesized function-equation arguments `f (1 | 2) = ...`).
- Same-line or parenthesized only (defer cross-line `| 1\n| 2 -> ...` continuations unless newline-aware bar splitting handles them cleanly).
- Forbid `Pattern::Or` in irrefutable positions (`=`, `mut`, `:=`, lambdas, `uncurry_sst`) and multi-effect `handle` heads (`| Eff1 x | Eff2 x -> ...`).

---

## 3. Candidate B — Pure-`.kk` Shen-`defcc`-Style Typed Sequence / `[Token-Tree]` / `Bytes` Parser Combinators

### 3.1 Two Concrete Compiler Gaps Blocking `[Token-Tree]` Macro Parsing
Both panelists independently uncovered the same two blockers in `crates/kikkoscript/src/`:
1. **Runtime token representation mismatch (`prelude.kk:65-78` vs. `compiler/expand.rs:1983-2083`)**: No runtime `lex`/`read` builtin produces `[Token-Tree]` values. Inside macro expansion, `encode_spanned_tree` encodes trees as structural `{ item = <Label>, span = <Int> }` records (and 3-field `{ item = Op s, span, spacing }` records for operators, never emitting `Op-Prefix`/`Op-Tight`/`Op-Postfix`), recursively wrapping children in `{ item, span }` records rather than `Block [[Token-Tree]]`.
2. **Macro evaluation lacks `prelude` and `std.*` (`compiler/expand.rs:1775`, `compiler/mod.rs:267, 614`)**: Macro definitions compile in isolation with zero `prelude.kk` or `std.*` bindings in scope. A new `std.parse` module would be completely unusable inside `macro` definitions unless `Expander` is redesigned for staged compile-time `std.*` linking (+300–500 prod LOC plus new macro budget/security audit surface).

### 3.2 Type-System & Packaging Assessment
- **Rank-2 CPS vs. Direct-Style Cursors**: True Shen-`defcc` / Church CPS (`forall r. s -> (a -> s -> r) -> (e -> r) -> r`) hits Hybrid B's rank-1 HM limit and the Syntactic Value Restriction (`is_non_expansive`, `unify/decls.rs:1957-2013`). Direct-style `(src, Int) -> Parse-Res a e` cursor combinators over O(1) `ListSlice` and O(1) 16-byte `KkBytes` are feasible (with manual eta-expansion on polymorphic combinators), while one-shot delimited continuations (`vm/fiber/effects.rs:1360-1368`) forbid multi-shot nondeterministic search.
- **Zero `Edition 2026` urgency & stability restraint**: `std.grammar` + `actions`, `std.ii`, `std.json`, `std.spec`, `std.stream`, and 18 `Bytes` builtins already cover 100% of current `examples/*.kk` workloads (0 blocked scripts). Adding a 19th `std.*` module + 2 frozen crate-root `STD_*_SOURCE`/`std_*_source` Rust exports without real downstream dogfooding contradicts `docs/stability.md` Section 3.
- **Unanimous Recommendation**: **DEFER POST-`v1.0`**. Prototype as an external `umibudo` package over `(src, Int)` cursors after `v1.0`, and align `expand.rs`'s token representation + staged macro imports only if macro-stream combinators prove necessary.

---

## 4. Candidate C — Polymorphic Aborting Custom Effects (`effect Parse-Error (String) -> Never`)

### 4.1 Current Codebase Baseline (`~70%` Internal Plumbing Already Present)
- Already present: `Ty::Never` / `TypeExpr::Never` / `PortableTypeExpr::Never`, `poly_effect_schemes` (`unify/mod.rs:399`, currently hardcoded for `std.par`'s `Par-Map`), rigid scoped Skolems in `handle`, `PortableEffectExport.is_poly` in `.kkb`/separate-compilation interfaces, and LIFO `defer`-unwinding abort continuations (`vm/fiber/effects.rs:323-366`).
- Missing: effect declaration signature parsing (`parse/decls.rs:1814` currently rejects signatures), optional boxed `Option<Box<EffectSig>>` on `Base::Effect` (to preserve `size_of::<SST>() <= 64`), two-pass declaration registration in `infer_block_inner` so effect signatures can reference types defined in the same block, and typing `std_io.kk`'s `effect Exit` (currently the lone unannotated export in `std_io.kk:63`, allowing `std.io.exit "oops"` to pass typecheck).

### 4.2 Three Soundness Hazards Identified by Panelist 1
If Candidate C is opted in (now or in `v1.1`), three soundness requirements are **mandatory**:
1. **Statically forbid `k.resume` on aborting arms (do not rely on `Never -> R` or Skolem `pe0 -> R`)**: Because `Base::Raise` (`infer.rs:277`) returns `fresh_ty_var(VarKind::Any)` and `HandleArmMatch::Raise` (`infer_effects.rs:332`) gives `k2.resume` an unconstrained `fresh_ty_var`, `k.resume (raise :inject ())` paired with an outer `| raise :inject () -> k2.resume 42` injects `Int` into `Never`/`pe0` and crashes `str-len`. Aborting effect handlers MUST omit `resume` from capability record `k` (or statically reject `k.resume`).
2. **Avoid raw `Ty::Never` in pure HM synthesis**: `join_effect_types_inner` (`subtype.rs:193-317`), `bind_ty_var` (`solve.rs:935-980`, `Numeric`/`Seq`/`Fractional`), and `unify` (`solve.rs:271`) do not absorb `Ty::Never`. Modeling aborting effects via `poly_effect_schemes` as `forall a. EffectHandle { arg: Arg, ret: a }` plus `is_aborting = true` keeps HM inference clean (`if bad then Parse-Error "e" else 42` and `(Parse-Error "e") + 1` work naturally).
3. **Host FFI & `EffectTrace` replay enforcement**: `verify_residual_host_effects` (`unify/mod.rs:1332`) skips `poly_effect_schemes`, and an unhandled aborting effect escaping to Rust `Host` or `EffectTrace` replay could receive `ResumeSignal::Value(Data::Unit)` into a `String`-typed call site unless `Data::Effect` / `.kkb` v2 carries an `is_aborting` bit enforced in `Fiber::resume_signal` and `Host::on_effect`.

### 4.3 Syntax & Timing Tradeoff (Constructive Divergence)
- **Syntax**: Both panelists reject Koka-style `effect Parse-Error (String) -> Never` as inconsistent with KikkoScript's universal `::` syntax. If implemented, use **`effect Parse-Error :: String -> Never`** (naturally extensible to general typed effects `effect Name :: Arg -> Ret`).
- **Timing**: Because `parse/decls.rs:1814` already forbids trailing signatures after `effect Name`, deferring Candidate C to `v1.1` imposes **zero `Edition 2026` compatibility cost**, and named conditions (`raise :parse/error msg`) already cover ~80% of aborting workflows today.
  - **Panelist 1** recommends **DEFER POST-`v1.0`** to design general typed/polymorphic `effect` declarations + runtime/FFI/`.kkb` `is_aborting` enforcement holistically (and avoid adding `.kkb` wire metadata right before freeze).
  - **Panelist 2** notes the modest ~220–330 prod LOC compiler footprint and the clean `std.io.exit` typing win, recommending **conditional opt-in only if you want `effect Name :: Arg -> Never` (with all three soundness fixes), otherwise defer to `v1.1`** (with an optional 1-line `Int` annotation on `std.io.exit` now).

---

## 5. Five Sharp Binary Decisions for Your `/grill-me` Session

1. **Candidate A (`|` Or-Patterns)**: Given the verified realistic cost of **~550–930 prod LOC (~900–1,280 with tests)** across 22–26 files (0 new `.kkb` opcodes), opt in pre-`Edition 2026` freeze or defer to `Edition 2027+`?
2. **Candidate A Grammar Rules (if opted in)**: Lock in (a) Rust-style `as` tighter than `|` (`(A | B) as x`), (b) parens required for typed alternatives (`(x :: Int) | (x :: String)`), (c) newline-aware `split_arms_on_bar` / `expand.rs` for `| 0 -> y :: Int | String\n| 1 | 2 -> z`, and (d) refutable positions only (`match`, `handle`/`restart` payloads, parenthesized fn-clauses — no `=`/`mut`/`:=` or multi-effect heads)?
3. **Candidate A Multi-Line Layout**: Scope v1 to same-line / parenthesized or-patterns (`| 1 | 2 -> ...`, `(Some 1 | None)`), or also support stacked cross-line `| 1\n| 2 -> ...` in `parse_match` and `format.rs`?
4. **Candidate B (Sequence / `[Token-Tree]` / `Bytes` Combinators)**: Confirm unanimous deferral out of `v1.0` into a post-`v1.0` `umibudo` package (revisiting macro `[Token-Tree]` only after aligning `expand.rs:1983` and staged macro imports)?
5. **Candidate C (Aborting `Never` Custom Effects)**: Defer to `v1.1` alongside general typed `effect Name :: Arg -> Ret` (optionally adding a 1-line `Int` annotation to `std.io.exit` pre-`v1.0`), or opt into `effect Name :: Arg -> Never` now including the mandatory no-`k.resume` + `forall a` + `.kkb`/FFI `is_aborting` enforcement?
