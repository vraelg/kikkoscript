# Wave 8 Diagnostic, Deferred SmartMatch, `kk lsp`, `kk doc` & Editor Audit Log

**Date**: 2026-12-18
**Scope**: Wave 8 (Circular Loop) — Diagnostics, deferred `BinOp::SmartMatch` (`~~`), `kk lsp`, `kk doc`, `kk fmt`, and editor grammar lockstep.

## 1. Empirical 35-Case Buggy-Script Diagnostic Pass

Thirty-five broken `.kk` and `.ii` programs spanning Hybrid B unions/intersections, traits (`Arith`, `Into`, `To-String`, `Accepts`), Raku `~` goal-matching grammars, `.ii` inert data, `where` contracts and `opaque` types, algebraic effect rows, multi-module `use`/`@pub` visibility, and Wave 1–6 surface syntax were run through `kk check`, `kk lsp`, `kk fmt --check`, `kk doc`, and `kk debug-grammar`.

### Diagnostic Defects Found & Fixed

| # | Category | Trigger Snippet | Before (Wave 7) | After (Wave 8) |
|---|---|---|---|---|
| 1 | Hybrid B `if` widening | `f = flag -> if flag then 42 else "nope"` | `Type mismatch: cannot unify Int with String` (no hint) | Same core error plus note: `` `if` branches must agree on one type (`Int` vs `String`); annotate with `Int \| String` to opt into a union `` |
| 2 | Hybrid B union narrowing | `take-int :: Int -> Int; f :: (Int \| String) -> Int; f = x -> take-int x` | `Type mismatch: cannot unify String with Int` (hid the union context) | `` Type mismatch: union `Int \| String` is not a subtype of `Int` (member `String` does not match) `` plus note `` narrow with `if is-int ...` or `match` first `` |
| 3 | Explicit signature missing trait bound | `show-twice :: a -> String; show-twice = x -> to-string x ~ to-string x` | **Soundness/UX bug**: silently widened explicit signature to `To-String a => a -> String` instead of rejecting | Rejected with `` Missing trait constraint `To-String` in explicit type annotation `` plus note `` add `To-String ... =>` before the type signature, or omit the annotation to infer constraints `` |
| 4 | Missing `Arith` / `To-String` impl | `sum ["a", "b"]`, `to-string (x -> x + 1)` | Raw `No impl of trait ...` without guidance | Actionable notes pointing to `Int`/`Rat`/`Float` or `impl Arith` and universal `inspect` for debug formatting |
| 5 | Incomplete / misspelled `impl` methods | `impl Arith for Box` missing `sub`, `mul`; `impl To-String` with `to-strng` | Reported only the first missing method; no typo hint on unknown method | Reports all missing methods at once (`` Missing implementation of methods `sub`, `mul` in `impl Arith` ``) and suggests Damerau-Levenshtein typos (`` note: did you mean `to-string`? ``) |
| 6 | Deferred `~~` `Accepts` mismatch | `zip-with (a b -> a ~~ b) ["foo"] [in-range 1 10]`, `zip-with (a b -> a ~~ b) [1] [/foo/]` | Eagerly fell back to `==` and failed with confusing record-vs-string equality mismatch | Reports `` Type mismatch in `~~`: `{ hi :: Int, lo :: Int }` accepts `Int`, not `String` `` (with hint) and regex LHS note `` regex smartmatch `~~` requires a `String` on the left-hand side `` |
| 7 | `where` contract in `can ()` fn | `make-port :: Int -> Port can (); make-port = n -> n` | `Effect mismatch: unhandled effect(s) <Condition>` (no explanation of why `Condition` arose) | Adds note `` `where` boundary contracts raise `:std/contract-failed` (`Condition`); add `can Condition` or handle `:std/contract-failed` `` |
| 8 | Effect signature syntax mistake | `effect Ask-Host :: () -> String` | Confusing parser error `Unexpected construct inside pattern` | Clear error `` Effect declarations do not take inline `::` type signatures; write `effect Ask-Host` `` with note explaining type inference and `effect Alias = (Eff1, Eff2)` |
| 9 | Private / missing `use` export | `use m.{ secret-fn }` and multi-file `use vault.{ secret-key }` | `Module m does not export secret-fn` with no export preview | Adds `` did you mean `...`? `` or lists `@pub` exports (`` exported by `m`: `public-fn` (if `secret-fn` is private, add it to `@pub { ... }`) ``) |
| 10 | Record / module member typo | `m.compute-totl 5` | Leaked synthetic `__*` fields in rendered record type and offered no typo hint | Strips synthetic `__*` fields and attaches `` note: did you mean `compute-total`? `` |
| 11 | Unbound variable typo | `xs = fliter (n -> n > 0) [1, -2, 3]` | Generic `1 variable(s) referenced before assignment` (did not name `fliter` or suggest `filter`) | Names the variable (`` Variable `fliter` referenced before assignment ``) and checks active scopes, `symbol_table`, `external_shapes` (prelude exports under separate compilation), and builtins to attach `` note: did you mean `filter`? `` |

### Verified Already-Clean Diagnostics

- Non-exhaustive union `match` (`Non-exhaustive match on union: unhandled type(s): Bool` + catch-all hint)
- Intersection arm failure pointing at both failing expression and required arm signature
- Ambiguous `Arith` (`sum []`), duplicate/overlapping `impl`, 2-arg `into` (`No impl of trait Into for (Int, String)`)
- Raku `~` goal-matching compile errors (`Goal operator ~ requires a closing goal atom after ~`), unclosed rule braces, and `kk debug-grammar --why --json` goal diagnostics (`Expected closing ')' (to match '(' at line 1:1)`)
- `.ii` parser and formatter errors (odd map entries, duplicate set elements, unclosed multi-quote heredocs) with exact line/column locations
- `opaque type` boundary isolation, local effect escape prevention, `True`/`False`, string `+` (`~`), sequence `+` (`++`), asymmetric operator spacing, immutable `:=`, and duplicate `#{...}` set literals

## 2. Deferred `BinOp::SmartMatch` (`~~`) Constraint Dispatch

Updated `crates/kikkoscript/src/compiler/unify/{mod,traits,infer,interface_bridge}.rs` so `BinOp::SmartMatch` (`a ~~ b`) with an unresolved `Ty::Var` RHS (or ambiguous compound `Accepts` target) defers dispatch onto a scoped, backtracking-safe `smartmatch_stack` (participating in `TrailMark` commit/rollback, `clamp_wanted_from`, and covariant closed-effect analysis):

- Concrete RHS resolution (`Regex`, `Set`, `Map`, functions, `Int-Range`, `Spec`, custom `impl Accepts`) dispatches through `Accepts` / native matchers as soon as the RHS unifies, matching `std.pred.matches` and propagating any effect row `e` (discharged cleanly by `handle`).
- Unannotated `let`-bound polymorphic definitions such as `zip-match = a b -> a ~~ b` generalize to `Accepts b a can e => a -> b -> Bool can e` when `Accepts` is in scope and both operand types are distinct locally generalized type variables, while outer-scoped or concrete-LHS deferrals clamp and bubble cleanly.
- When no `Accepts` implementation applies (for example `1 ~~ 1`, `"a" ~~ "a"`, or `Fractional` decimals), `~~` preserves its value-equality (`==`) fallback cleanly.
- Identical top-level finalization runs across whole-program checking, separate compilation (`check_with_external_deps`), and static inspection (`check_for_inspect`).

## 3. `kk lsp` & `kk doc` Upgrades

### `kk lsp` (`crates/kikkoscript/src/inspect/` & `crates/kikkoscript-cli/src/lsp.rs`)

- **Semantic Tokens (`textDocument/semanticTokens/full`)**: `#![no_std]` token classifier and UTF-16 delta encoder covering keywords, types, records, traits, effects, modules, functions, parameters, mutable bindings, macros, strings, numbers, regexes, operators, and comments.
- **Quick-Fix Code Actions (`textDocument/codeAction`)**: Emits `quickfix` edits for unused bindings (`_name` and `field = _`), `did you mean` typos (restricted safely to single-identifier spans and respecting `Unknown type` -> `Bool` and aliased `use`), string/sequence `+` (`~`/`++`), asymmetric operator spacing, immutable `:=` (`mut `), and `can ()` unhandled effects.
- **Scope-Aware & Workspace Rename (`textDocument/prepareRename`, `textDocument/rename`)**: Validates KikkoScript kebab-case / `Title-Kebab` identifier rules and rejects builtins/keywords/fields; expands record field punning (`{ age }` -> `{ age = new-name }`), preserves aliased `use mod.{ orig as alias }`, updates standalone `name :: Type` lines and `@pub { ... }` export lists, and propagates anchored symbol renames across open buffers and bounded non-symlink package/sibling `.kk` files (`<= 128` files, `<= 512 KiB` per file, non-recursive when no `Umibudo.toml` is present).
- **Expanded Cross-Module Go-to-Definition & Live Refresh**: Resolves `use` imports, `mod.member` and multi-hop `a.b.c` projections, `@pub` lists, `type`/`record`/`opaque`/`trait`/`impl` (including `impl` method names), ADT constructors, and cross-module macros across sibling files; refreshes diagnostics for open dependent modules on `didChange`.

### `kk doc` (`crates/kikkoscript/src/prelude.rs`, `docgen.rs`, `inspect/mod.rs`)

- Exact compiled-in source matching (`match_builtin_std_source`) authenticates unmodified `prelude.kk` and all 18 `std_*.kk` files so `kk doc` renders `prelude.kk` (including `trait Arith` and its methods), `std_ii.kk`, `std_spec.kk`, and `std_stream.kk` (including `to-sum` and `to-product`) with zero errors and without ever granting `builtin_std` privileges to untrusted files.
- Compact `mod { ... }` / `mod (N public exports)` summary formatting replaces flattened multi-kilobyte structural module types; trait method tables render attached `;;;` doc comments; synthetic `__*` compiler fields are filtered out.

## 4. Editor Grammar Lockstep

- `editors/tree-sitter-kikkoscript/grammar.js`: Removed stale `effect Name :: Type` branch from `effect_declaration`, added Raku grammar operators (`:::`, `::`, `%%`, `%`, `<<`, `>>`), added Hybrid B `type_negation` (`not T`), open record row syntax (`| r`), double-quoted string singleton types, and `${== ... ==}` / `${=== ... ===}` interpolation delimiters.
- `editors/vscode/syntaxes/kikkoscript.tmLanguage.json`: Added decimal-free scientific notation (`1e5`, `1E-3`) and `<<`/`>>` regex/grammar word-boundary operators.
- `editors/README.md` & `docs/reference.md`: Updated to document Wave 8 deferred `~~` dispatch and all new `kk lsp` capabilities.

## 5. Independent 4-Round Adversarial Audit Closure

An independent adversarial auditor (`research` subagent) audited the entire Wave 8 diff across four rounds until returning `VERDICT: PASS (0C/0H/0M/0L)`:

- **Round 1 -> Round 2 (19 findings: 2C/6H/7M/4L)**: Closed partial-generalization wanted-constraint escape (`ty_mentions_any_var_in_set`), Castagna intersection conflicting smartmatch dispatch detection, local-effect escape & residual host-effect verification for deferred `~~`, outer-scope var bubbling & fixpoint termination in `infer_assign`, `:=` reassignment occurrence roles, aliased `@pub` value anchors, ancestor-symlink / `O_NOFOLLOW | O_NONBLOCK` / bounded dir-entry workspace hardening, non-punned `{ age = age }` guard, token-aware quick-fix safety, `O(N)` `LineIndex` semantic tokens, `impl`-local smartmatch scoping, unbound-LHS multi-`Accepts` deferral, complete keyword/builtin rename guard, and `didClose` sibling diagnostic refresh.
- **Round 2 -> Round 3 (8 findings: 2C/1H/2M/3L)**: Closed intersection-arm deferral bypass (`split_off(sm_stack_start)` draining inside each arm's trail), speculative-trail rollback deletion in `check_no_escaping_local_effects` (non-destructive cloned `begin_trail`/`rollback_trail` probe when `trail_depth > 0`), aliased `@pub` type/record/trait/effect anchors with lexer-based `@pub` scanning, lexer-driven `find_handle_cap_range` and `find_use_list_item_ranges`, Tree-sitter GLR record row-tail precedence (`prec(2)` + `prec.dynamic(1)`) and `type_negation` / `type_application` grouping verified with `tree-sitter generate` + `tree-sitter parse`, lexical scope containment in `check_rename_collisions`, `ScopeFrame`-based lambda/arm shadowing in quick-fixes, and exhaustive `Option<i32>` Unix flag fallbacks.
- **Round 3 -> Round 4 (3 findings: 0C/0H/2M/1L)**: Fixed newtype ADT constructor anchoring (`find_word_subrange_after(&node.span, "=", &v.name)`), included `PunnedFieldPat` and `PunnedFieldVal` in `check_rename_collisions`, and switched quick-fix guard stopping to `"if" | "where"` plus function-equation parameter shadowing (`f x = do ... end`).
- **Round 4 Verdict**: `VERDICT: PASS (0C/0H/0M/0L)` — all 6 Section 2 gates green (`clippy -D warnings`, 477 workspace tests + 25/57 `#![no_std]` tests, `kk fmt --check`, grammar verification, zero `unsafe`, zero new external dependencies, zero natural-language exclamation marks).
