# KikkoScript Master Looping Wave Roadmap

> Authoritative wave-by-wave execution checklist, locked design decisions,
> standing invariants, and `/compact`-driven development loop protocol for
> KikkoScript (`kk`, `kikkoscript`, `kikkoscript-common`, `kikkoscript-derive`).
>
> **Status Snapshot (refreshed after Wave 10)**:
> - **Group A (Waves 1–6)**: **Complete** (`234c6a0`, `476ccf1`, `a26f63b`, `5fc908c`, `a6fafec`, `136306d`, plus follow-ups `4e4f897` and `4934868`).
> - **Group B (Waves 7–10)**: **Complete** (Wave 7 `059297e`: Real-World Downstream Dogfooding & FFI Friction; Wave 8 `058d61f`: 35-case buggy-script diagnostic pass, deferred `BinOp::SmartMatch` (`~~`), `kk lsp`, `kk doc`, editor grammar lockstep; Wave 9 `b44b882`: 10 fuzz targets with 92 refreshed seeds, 4 differential fuzzing oracles, 302.4M+ soak executions, and dual adversarial `PASS`; Wave 10: flamegraph- and `vm_bench.rs`-driven optimization delivering 1.13x–18.7x speedups across every benchmark, 5.00x faster `vm_tco_sum_50k`, 2.06x faster `vm_fib_24`, 18.7x faster `prelude_warm_compile`, 6.53x faster `prelude_warm_typecheck`, 1.45x–2.66x faster cold prelude startup, O(N^2) -> O(N) cross-construct & inter-procedural Vaporization across `match`/`RecordUpdate`/`on-raise`/`on-effect`/`on-restart`, 402x smaller self-contained `.kkb` + 7.3% smaller stripped `kk` binary via `lto = "fat"`, documented type-specialized opcode and HAMT/RRB evaluations, and Round 2 adversarial audit `VERDICT: PASS (0C/0H/0M/0L)`).
> - **Active Frontier**: **Group C** — opt-in gate on optional Wave 11 items, then **Wave 12 Release Engineering**.
> - **Workspace Baseline**: 4 zero-dep crates (`#![forbid(unsafe_code)]`, `#![no_std]` + `alloc` on `kikkoscript-common` and `kikkoscript`) plus standalone `examples/rust-adapter/` public-facade fixture, 0 Clippy warnings (`-D warnings`), 315 core integration + 65 core unit (57 `no_std`) + 24 CLI integration + 59 CLI unit + 27 common unit (25 `no_std`) + 7 derive tests passing, and `kk fmt --check` clean across all 19 stdlib files and 7 examples.

---

## 1. Standing Invariants & Non-Negotiables

Every wave and every audit loop must preserve all of the following:

1. **Zero external runtime dependencies** across all four workspace crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`).
2. **`#![forbid(unsafe_code)]`** across all four crates.
3. **`#![no_std]` + `alloc` compatibility** for `kikkoscript-common` and `kikkoscript` (`--no-default-features`).
4. **Zero natural-language exclamation marks** in docs, source comments, and commit messages (enforced by `doctests::invariant_no_exclamation_marks_in_docs_or_code_comments`; only syntax tokens inside code/backticks such as `!=`, `#!`, `#![no_std]` are permitted).
5. **Local commits only**: commit each completed wave with `--no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"` and **never** run `git push`.
6. **Preserved language strengths (no gratuitous "Clayton purifications")**:
   - Keep Raku-tier multi-quote dedenting strings (`"""..."""`, `""""...""""`, `'''...'''`, `''''...''''`, arbitrary `N >= 3`) and `${= ... =}` custom interpolation delimiters untouched.
   - Keep `if`/`then`/`else`, block phasers (`on-effect`, `on-raise`, `on-warn`, `on-restart`), multi-clause function equations, `/regex/` literals, `grammar Name do ... end`, `~~` (`Accepts`), and Clojure `#{a, b, c}` callable sets.
   - Only remove surface features when there is a concrete maintenance, coupling, or reliability payoff (such as deleting backticks `` `...` `` from `lex.rs`).
7. **Support & positioning honesty**: KikkoScript is a Passerine-derived functional scripting language blending Raku regexes/grammars, Clojure's value/data model, Common Lisp conditions/restarts, Koka algebraic effects, and strict Hybrid B static typing ("Works On My Machine" support expectations).

---

## 2. Per-Wave Loop Termination Contract

Every wave loops `Implement -> Test -> Adversarial Audit -> Fix` until **all 6 gates** pass simultaneously:

1. `RUSTFLAGS='-D warnings' cargo clippy --workspace --all-targets -- -D warnings`
2. `cargo test --workspace` (unit tests, integration tests, live doc examples, and `invariant_no_exclamation_marks_in_docs_or_code_comments`)
3. Pure `#![no_std]` unit tests:
   - `cargo test -p kikkoscript-common --no-default-features --lib`
   - `cargo test -p kikkoscript --no-default-features --lib`
4. `kk fmt --check` idempotency across `prelude.kk`, all `std_*.kk`, and fixture corpora
5. `docs/`, `editors/vscode/`, and `editors/tree-sitter-kikkoscript/` updated in lockstep
6. Adversarial review (self-audit or subagent panel) with **zero unresolved Critical or High findings**, followed by ticking checkboxes in this file and creating a clean local git commit

---

## 3. Group A — Core Feature, Syntax & Tooling Waves (Complete)

### Wave 1 — Surface Syntax, Operators, `true`/`false`, `To-String` & `inspect` Cohesion (`234c6a0`)
- [x] **Lowercase booleans (`True`/`False` -> `true`/`false`)**:
  - Move boolean literal matching from uppercase `Label` to lowercase `Iden` in `crates/kikkoscript/src/compiler/lex.rs`.
  - Keep `Bool` capitalized as the type name; lowercase `true`/`false` in `Data::Boolean` / `Lit::Boolean` display (`crates/kikkoscript-common/src/{data,lit}.rs`), singleton `LitBool` type formatting, `kk fmt`, `prelude.kk`, all `std_*.kk`, docs, editor grammars, and tests.
  - Emit a helpful compile-time migration hint if an unbound `True` or `False` label is referenced (*"Did you mean `true` / `false`?"*).
- [x] **Unify regex & grammar comments (`#` -> `;`)**:
  - Switch regex/grammar line comments from `#` to `;` in `crates/kikkoscript-common/src/regex/parser.rs` and `crates/kikkoscript/src/compiler/lex.rs`.
  - Preserve all Raku S05 operators (`|`, `||`, `::`, `:::`, `%`, `%%`, `<<`, `>>`, `<(...)>`, `<?before>`, `<!before>`, `$<name>=...`); literal `;` stays quoted (`';'`, `\;`, `<[;]>`).
- [x] **Delete backticks `` `...` ``**:
  - Remove ~360 LOC of backtick lexing and hardcoded `Exec-Proc`/`Proc-Req`/`bytes-empty` AST synthesis from `crates/kikkoscript/src/compiler/lex.rs`.
  - Ship ergonomic hygienic `cmd` and `cmd-in` macros in `crates/kikkoscript/src/std_os.kk` alongside `std.os.exec`.
- [x] **Clojure `#` data-family upgrades**:
  - Add compile-time duplicate-literal detection on `#{...}` sets (e.g., `#{:prod, :prod}`).
  - Add Clojure `#_` structural expression discard in `crates/kikkoscript/src/compiler/read.rs` (works in expressions, lists, maps, sets, and blocks).
  - Add `#:ns{ :k v, :_/opt-out v }` auto-namespaced map literals.
- [x] **Prelude `trait To-String` (`to-string`) + universal `inspect`**:
  - Hoist `trait To-String a = do to-string :: a -> String end` + core built-in impls (`()`, `Bool`, `Int`, `Float`, `Rat`, `String`, `Keyword`, `Bytes`, `[a]`, `Option a`, `Result a e`, `Set a`, `Map k v`, tuples) into `crates/kikkoscript/src/prelude.kk`, replacing Haskell-named `Show` in `crates/kikkoscript/src/std_fmt.kk` (re-exporting `To-String` and `to-string` from `std.fmt`).
  - Lower `"prefix ${expr} suffix"` string interpolation via `str-concat` + `to-string` (single pre-allocated pass, respects custom `impl To-String`, refuses `opaque` types without `impl To-String`).
  - Update `std.io` (`print`, `println`, `eprint`, `eprintln`) to `To-String a => a -> () can Write`.
  - Remove the leaky unconstrained dynamic `to-string :: a -> String` builtin from the public prelude and expose **`inspect :: a -> String`** as the bounded, DAG-safe universal diagnostic/debug formatter (quotes strings as `"hi"`, shows record fields, `<fn>` for closures; used by REPLs and `std.supervisor`).
- [x] **Strict, non-automagic operator roles**:
  - **`+` and `-`**: strictly numeric (`Numeric a => a -> a -> a`), deleting `VarKind::Addable` from `crates/kikkoscript/src/compiler/unify/` completely; add explicit diagnostic when `+` is used on `String` (*"use `~`"*) or `[a]`/`Bytes` (*"use `++`"*).
  - **Unary `+x` and `-x`**: pure static `Numeric a => a -> a` (`UnaryOp::Pos` identity and `UnaryOp::Neg` negation).
  - **`~`**: strictly binary `String -> String -> String` (no unary `~`, no automagic coercion), moving FBIP CoW in-place `push_str` into `Opcode::Concat`.
  - **`++`**: binary sequence concatenation (`[a] ++ [a] -> [a]` and `Bytes ++ Bytes -> Bytes`), preserving FBIP CoW in-place append optimization.
- [x] **Language-wide whitespace-sensitive operator lexing & tight unary precedence**:
  - Record operator spacing cleanly on lexed `Token::Op` so macro `quote do ... end` templates preserve exact spacing as well.
  - Dual-use unary/binary operators (`-`, `+`, `.`):
    - `a op b` (spaced both sides) or `a`+`op`+`b` (tight both sides; `foo-bar` remains a kebab-case identifier) -> binary infix (for `.`, `a . b` is a syntax error).
    - `f op`+`b` / `(op`+`b)` (whitespace or open delimiter before, tight after) -> unary prefix at **`Prec::Field`** (tighter than `Prec::Call`, so `add -5 +3` -> `(add (-5)) (+3)`, `map .name users` -> `(map (r -> r.name)) users`, `-2 ** 2` -> `(-2) ** 2 == 4`, `-(2 ** 2)` -> `-4`).
    - `a`+`op b` (tight before, space after) -> compile-time syntax error with fix-it hint.
  - Purely binary operators (`~`, `++`, `*`, `/`, `%`, `**`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `~~`, `|>`):
    - Accept `a op b` (including multiline `a ~\n    b`) or `a`+`op`+`b` (`foo~bar`, `1+2`, `xs++ys`).
    - Reject asymmetric spacing typos (`a ~b`, `a~ b`, `a ==b`, `a* b`) with explicit hints.
  - Structural tokens (`,`, `=`, `:=`, `::`, `->`) keep their natural rules (`a, b` and zero-arg thunk `-> expr`).
- [x] **Preserved untouched**: Raku-tier multi-quote dedenting strings (`"""..."""`, `'''...'''`, `N >= 3`) and `${= ... =}` custom delimiters.

### Wave 2 — `RaiseCondition`, `EffectTrace` & Rust FFI Adversarial Hardening (`476ccf1`)
- [x] Freeze `EffectEvent.response` via `freeze_replay_data` in `crates/kikkoscript/src/host/runtime.rs` (preventing `mut`-upvalue replay corruption).
- [x] Register `E::ty()` argument type validation in `Host::on_effect_signal` (`crates/kikkoscript/src/host/mod.rs`) and audit/document static `Condition` effect-row semantics for `ResumeSignal::RaiseCondition`.
- [x] Guard `rearm_declined_prompts()` ping-pong under unbudgeted `Host::new()`.
- [x] Add pathological regression tests for:
  - `PromptKind::OverApply` + `RaiseCondition` (resume, abort, and restart paths)
  - `RaiseCondition` inside `defer` cleanups (`FinishReturn`, `exit_with_defers`, `abort_with_defers`)
  - `Host::eval_str_async` + `RaiseCondition`
  - Generic `#[inject(nominal = "...")]` structs and enums across modules
- [x] Add crate-author convenience helpers on `RaisedEffect` (`crates/kikkoscript-common/src/effect.rs`), such as `condition_tag_and_payload()` for `(:ns/tag, payload)` matching.

### Wave 3 — Clojure Value/Data Standard Library, Prelude Macros & Data-Driven `std.spec` (`a26f63b`)
- [x] Zero-parser-cost `prelude.kk` macros: `if-let` / `when-match` (with `else` support), `comment`, `when-pipe` (`cond->>`), `|?>` / `some-pipe` (`some->>`), and `tap` (built on `warn :tap/value`).
- [x] Persistent data, sequence, map, and set helpers: `into`, `zip`, `zip-with`, `transpose`, `map-zip`, `frequencies`, `group-by`, `index-by`, `merge-with`, `update-keys`, `update-vals`, `partition` (`partition-all`), `dedupe`, `distinct`, `keep`, `some`, `select-keys`, `dissoc` (`dissoc-keys`), `rename-keys`, `deep-merge`, `get-in`, `assoc-in`, `update-in`, `set-union`, `set-inter` (`set-intersect`), `set-diff`, `set-is-subset` (canonical name per `docs/style-guide.md`, since `?` is an operator character).
- [x] Data-driven `std.spec` validation module reusing `~~` / `Accepts` predicates, qualified keywords, and structured explain-data error reports.

### Wave 4 — Bespoke Inert KK Data Format (`ii` / `.ii`) (`5fc908c`)
- [x] **Design Gate 4a (User Review)**: Finalized original, non-EDN-derivative format name **`ii`** and extension **`.ii`** (with the convention never to mix case: lowercase `ii` in prose/modules and uppercase `II` in type/variant prefixes).
- [x] **Implementation 4b**: Shipped `#![no_std]` inert, non-Turing-complete parser, canonical pretty-printer, and comment-preserving formatter (`std.ii` + Rust `kikkoscript::ii` + `Host::with_ii_tag`/`with_ii_tags` + `kk fmt` support):
  - `;` line comments, `true`/`false`, `()`, exact 64-bit ints (decimal/hex/octal/binary), exact `Rat` decimals (`0.1`, plus lossless `#rat "1/3"`), finite/canonical `Float` (`1.5e-3`, `#float "NaN"`/`"inf"`/`"-inf"`), single-quoted `'raw'` strings, Raku-tier `"""..."""` / `'''...'''` dedenting heredocs (`N >= 3`).
  - `:ns/kw` keywords, `[...]` lists, `{ :k v }` maps, `#{...}` sets, `#:ns{...}` namespaced maps, `#_` discard, nominal `Record { k = v }`, `Some`/`None`, and extensible tagged literals (`#inst`, `#uuid`, host-registered custom tags via `TagRegistry` / `Host`, and script-level `std.ii.{ parse-with, parse-strict, resolve-tags }`).

### Wave 5 — Umibudo Package Manager & `kk` CLI Cargo-Parity Wave (`a6fafec`)
- [x] Multi-binary packages: `src/bin/<name>.kk`, `src/bin/<name>/main.kk`, `[[bin]]` in `Umibudo.toml`, `--bin <name>` on `kk run` / `kk build`, plus `tests/` and `examples/` target discovery.
- [x] Workspaces (`[workspace]` members, shared `Umibudo.lock`, `-p <pkg>`) and isolated `[dev-dependencies]`.
- [x] Persistent on-disk incremental compile/typecheck cache (`.umibudo/cache/`) backed by `ModuleInterface` + `ModuleCache`.
- [x] CLI ergonomics: `--locked`, `--offline`, `kk init`, `kk add`, `kk update` (resolving git refs to pinned 40-hex SHAs), `kk tree`, `kk clean`, `kk test <filter>`.
- [x] Least-privilege capability-scoped `kk build` profiles (replacing ambient `with_shell()` in `crates/kikkoscript-cli/src/build.rs`) + optional `[host]` / `[effects]` manifest metadata for `.kk` shims paired with Rust crates.

### Wave 6 — Raku S05 Completeness & Zip-Family Audit Wave (`136306d`, `4e4f897`, `4934868`)
- [x] **Gate 6a — Audit Panel (Before Writing Any Metaoperator Code)**:
  - **Signed-off verdict: zero new surface syntax (keep zip strictly library-only).** Bare `Z` collides with `Token::Label` constructors and multi-clause function equations (`as_fn_clause_line`), `[Z]` collides with list literals, `Zop` collides with Wave 1 `OpSpacing`/`Title-Kebab`/tuples/ascriptions, and non-`Z` prefixes still fail structurally against the closed 15-op binary `ResOp` set, fixed-arity tuples, `|>` precedence, and prelude-less `compile_source`. Verified O(N) / O(R * C) Vaporized scaling for `zip`, `zip-with`, `transpose`, and `map-zip`; clarified positional `(left, right)` `|>` order in docs (`xs |> flip zip ys`); introduced prelude `trait Arith` (`zero`, `one`, `add`, `sub`, `mul` for `Int`, `Rat`, `Float`) backing polymorphic `sum`, `product`, `inc`, `dec`, and `std.stream.{ to-sum, to-product }`; and closed compound-pattern and forward-reference trait/HM generalization seams in `compiler/unify/infer.rs`.
  - **Explicitly shelved (do NOT implement)**: Value-level `[op]` / `[&fn]` single-list reductions (`[+] nums`, `[++] lists`, `[&fn] items`) remain shelved. *(Existing n-ary prefix type-level `[&]` / `[|]` remain untouched.)*
- [x] **Gate 6b — Raku S05 Implementation**:
  - Add `&` / `&&` regex conjunction.
  - Add `~` goal-matching (`'(' ~ ')' <expr>` for automatic expected-closer diagnostics).
  - Upgrade interactive stepping, conditional breakpoints, and `Goal`/`Conj`/`Cut` tracing in `kk debug-grammar`.
  - Apply Gate 6a library-only polish (`trait Arith` polymorphic `sum`/`product`/`inc`/`dec` + `std.stream.{ to-sum, to-product }` + `zip`/`zip-with` `|>` order docs + `Unifier::clamp_wanted_from` soundness hardening).

---

## 4. Group B — Repeating / Circular Quality Loops (Active Next)

Execute Waves 7–10 one wave per `/compact` batch; re-run targeted passes until dogfooding friction, diagnostics, fuzz budgets, adversarial audits, and benchmarks stabilize.

### Wave 7 (Circular Loop) — Real-World Downstream Dogfooding & FFI Friction
- [x] **Real consumer workloads**:
  - Built realistic `kikko` NixOS fleet policy & firewall evaluator ([`examples/kikko-nixos-policy.kk`](../examples/kikko-nixos-policy.kk)) exercising Wave 1–6 features (`std.ii`, `std.spec`, `~`/`&`/`&&` Raku grammars, `trait Arith`, `std.stream`, `std.os.cmd`).
  - Built a real multi-pane `std.term` fleet monitor TUI ([`examples/kikko-fleet-tui.kk`](../examples/kikko-fleet-tui.kk), Stage-3 Exp #2) verified headlessly via `with-mock-term` and Rust's `MockTermDriver` over `std.stream` + `std.concurrency`.
  - Built a standalone third-party Rust crate adapter fixture ([`examples/rust-adapter/`](../examples/rust-adapter/), Stage-3 Exp #4) depending strictly on public `kikkoscript-common` + `kikkoscript-derive` + `kikkoscript` facades (`#[derive(Inject)]`, `#[inject(nominal)]`, `HostModule`, `ResumeSignal::RaiseCondition`, `on_effect_signal`, `EffectTrace` replay, `HostBytecode`, `eval_str_async_as`).
  - Realized both Stage-3 Exp #12 ([`examples/streaming-csv-etl.kk`](../examples/streaming-csv-etl.kk): streaming RFC 4180 CSV ETL + exact `Rat` ledger) and Stage-3 Exp #15 ([`examples/kk-linter.kk`](../examples/kk-linter.kk): pure-`.kk` static style & security linter).
- [x] **Ergonomics & seam audit (including Gate 6a watchlist)**:
  - Logged and fixed all 9 root-cause ergonomic, typing, error-message, and FFI seams in [`docs/logs/2026-12-18-wave7-dogfooding-and-ffi-seams.md`](./logs/2026-12-18-wave7-dogfooding-and-ffi-seams.md) (`parse-rat`, `std.grammar` `*-map` reducers, compound-type trait `No impl` diagnostics, `Host` bytecode/call record & replay APIs + `!use_prelude` guards + upvalue freezing, covariant closed-effect preservation & effect-row LUB joins, contract-safe `#[inject(nominal)]` on transparent records, `std.spec` `@pub use pred.{ Accepts }`, `enumerate`/`enumerate-from`, and `kikkoscript-derive` docstring sync), verified by a 4-round independent adversarial audit (`PASS`, `0C/0H/0M/0L`).
  - Evaluated Gate 6a watchlist strictly from dogfooding evidence: added `enumerate` / `enumerate-from` to `prelude.kk`; rejected `zip3` (0 occurrences) and parenthesized operator sections `(-)` / `(+)` (0 occurrences; `trait Arith` covered every higher-order arithmetic case).

### Wave 8 (Circular Loop) — Diagnostics, `kk lsp`, `kk doc`, `kk fmt` & Editor UX
- [x] **20+ realistic buggy-script diagnostic pass**:
  - Executed a 35-case broken `.kk`/`.ii` corpus across `kk check`, `kk lsp`, `kk fmt`, `kk doc`, and `kk debug-grammar`, fixing 11 diagnostic seams logged in [`docs/logs/2026-12-18-wave8-diagnostics-lsp-doc-audit.md`](./logs/2026-12-18-wave8-diagnostics-lsp-doc-audit.md) (Hybrid B `if`/union hints, missing trait constraint rejection in explicit signatures, actionable `Arith`/`To-String`/`Accepts` notes, all-at-once missing `impl` methods + typo hints, `where`-contract `Condition` guidance, `effect Name :: ...` syntax hint, private `@pub` export hints, clean record member typos hiding `__*`, and prelude typo suggestions under separate compilation).
- [x] **Deferred `BinOp::SmartMatch` (`~~`) constraint dispatch**:
  - Implemented scoped, backtracking-safe `smartmatch_stack` deferral across `crates/kikkoscript/src/compiler/unify/` so unannotated higher-order uses like `zip-with (a b -> a ~~ b)` infer polymorphically across `Regex`, `Set`, `Map`, predicates, `Int-Range`, `Spec`, and custom `Accepts` impls (matching `std.pred.matches` with full effect-row propagation, intersection-arm conflict rejection, non-destructive speculative probing, and value-equality `==` fallback).
- [x] **`kk lsp` & `kk doc` upgrades**:
  - Shipped `#![no_std]` LSP `semanticTokens/full` (UTF-16 delta encoded with `O(N)` `LineIndex`), safe token-aware `codeAction` quick-fixes, `prepareRename` & cross-file workspace `rename` (aliased `@pub` / `use` preservation, punning expansion, lexical collision detection, symlink/TOCTOU/FIFO-safe bounded package scanning), expanded cross-module `definition`, and live sibling refresh on `didChange`/`didClose`.
  - Authenticated unmodified compiled-in stdlib sources (`match_builtin_std_source`) and refined `docgen` formatting so `kk doc` cleanly renders `prelude.kk` (`trait Arith`), `std_ii.kk`, `std_spec.kk`, `std_stream.kk` (`to-sum`/`to-product`), and multi-module packages with zero errors or synthetic `__*` leaks.
- [x] **Editor grammar lockstep**:
  - Synchronized `editors/tree-sitter-kikkoscript/grammar.js` (verified cleanly via `tree-sitter generate` and `tree-sitter parse`), `editors/vscode/syntaxes/kikkoscript.tmLanguage.json`, `editors/README.md`, and `docs/reference.md`, passing a 4-round independent adversarial audit (`PASS`, `0C/0H/0M/0L`).

### Wave 9 (Circular Loop) — Continuous Fuzzing, Differential Oracles & Adversarial Re-Audit
- [x] **Existing 6 `fuzz/fuzz_targets/` corpus refresh & soak**:
  - Refreshed seeds across `fuzz_lex_read`, `fuzz_parse_expand`, `fuzz_typecheck`, `fuzz_bytecode_verify_vm`, `fuzz_regex_grammar`, and `fuzz_format_idempotent` (92 total curated seeds across all 10 targets under `fuzz/corpus/<target>/`), verified 302.4M+ cumulative clean post-fix release soak executions (`> 1.64 × 10^8` in the single post-R1 pass) with exact counts and PR/nightly CI split logged in [`docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md`](./logs/2026-12-18-wave9-fuzzing-and-reaudit.md).
- [x] **Add and run 4 differential fuzzing oracles**:
  - Formatter semantic equivalence (`fuzz_diff_format_eval` + `oracle_1_*`: `eval(s) == eval(format(s))`)
  - Separate-compilation vs. whole-program equivalence (`fuzz_diff_separate_compile` + `oracle_2_*`: bidirectional `ModuleCache` vs. `compile_module_tree_checked`, catching & fixing `resolve_scheme_for_export`)
  - Wave 4 `.ii` inert data format round-trip and canonical-format fuzzing (`fuzz_diff_ii_roundtrip` + `oracle_3_*`: `parse` -> `stringify`/`format` -> `parse` + Rust/`std.ii` parity)
  - Malformed LSP JSON-RPC and untrusted `.kkb` v2 bytecode fuzzing (`fuzz_lsp_and_kkb` + `wave9_lsp_fuzz.rs` + `oracle_4b_*`), wired into `.github/workflows/ci.yml`
- [x] **Independent adversarial re-audit panels**:
  - Executed dual independent Security & Infrastructure (3 rounds: `1C/2H/5M/2L` -> `0C/0H/1M/1L` -> `PASS`) and Rust FOSS Critic (3 rounds: `6C/5H/6M/2L` -> `5C/1H/3M/0L` -> `PASS`) re-audit panels covering Waves 1–8 + Wave 9; both independently returned `VERDICT: PASS (0C/0H/0M/0L)` with all remediations and regressions logged in [`docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md`](./logs/2026-12-18-wave9-fuzzing-and-reaudit.md).

### Wave 10 (Circular Loop) — Profile-Guided VM, Compiler & Startup Optimization
- [x] **Strictly flamegraph- and `crates/kikkoscript/benches/vm_bench.rs`-driven** (full before/after tables, profiles, and audit record in [`docs/logs/2026-12-19-wave10-profile-guided-optimization.md`](./logs/2026-12-19-wave10-profile-guided-optimization.md)):
  - **Faster cold `PreludeSnapshot` startup & warm compilation**: Eliminated recursive `TokenTree::clone()` in `Expander`, flattened `Lambda::verify_single_frame` to dense `Vec` tables, cached immutable `HostBytecode` verification (`std_json_roundtrip_50x` 6.20x faster), added selective `ExternalDep.needed_value_names` + `build_record_ty = false` (`prelude_warm_typecheck` 6.53x faster, `prelude_warm_compile` 18.7x faster), pruned unused pure prelude deps (`hello.kkb` 115,576 B -> 287 B, 402x smaller), and split `PreludeSnapshot` into two-stage lazy interface vs. codegen (`prelude_cold_typecheck` 21.7 ms -> 8.17–15.0 ms).
  - **VM hot loop & optional type-specialized numeric opcodes**: Shipped `Suspend::closure: Option<Closure>`, 8-byte `StepStop`, static `CmpOp`, single-fetch `step_byte`, `return_frame_fast`, zero-pop in-place `TailCallSelf`/`TailCallSelfN`, flat-drop `ListSlice`/`SharedTuple`, Tier-1 self-recursive tuple-parameter worker-wrapper flattening, and `MoveAdd`/`MoveSub` superinstructions (`vm_tco_sum_50k` 5.00x faster, `vm_fib_24` 2.06x faster, `fbip_cow_list_push_5k_unique` 3.56x faster). Flamegraph-evaluated separate `AddInt`/`LessInt` opcodes and deliberately declined them because numeric ops are < 3% of `vm_fib_24` and untrusted `.kkb` v2 runtime tag checks already match the integer fast path.
  - **Cross-construct & inter-procedural `Opcode::Move` (`sink`) Vaporization**: Closed all three `O(N^2)` seams across failed `match`/`handle`/`restart` arm bindings (zero-opcode clearing of non-captured arm locals), dead-base `RecordUpdate` field reads (`TakeField`/`TakeFieldAt` + `RecordData::insert_str`), and strictly one-shot `ScopedHandle`/`ScopedRestart` body captures (zero-opcode by-move `partial_args` promotion), verified strictly O(N) across N = 5,000..20,000 and in `fbip_cross_construct_2k` (`1,714.6 us`).
  - **`kk build` release binary footprint audit**: Reduced `target/release/kk` from 7.15 MiB -> 6.63 MiB (-544 KB / -7.3% with `lto = "fat"`), `hello.kkb` 402x, `hello.rs` 231x (730,925 B -> 3,161 B), and `hello_emit` from 2.00 MiB -> 1.82 MiB (-9.4%, zero compiler code linked).
  - **HAMT / RRB-vector evaluation**: Measured `shared_map_10_branches_2k` (`1,578.6 us`) alongside unique-owner FBIP benchmarks and retained `Arc::make_mut` + `ListSlice` + `BTreeMap`/`BTreeSet` for deterministic ordering, O(1) slicing, and zero hash-DoS surface.
  - **Independent adversarial audit**: Remediated 1C/1H/1L from Round 1 (`ModuleCache` verification provenance + `Data::Closure` `contains_builtin_std_effect` traversal, `setup_scope_recursion` `pre_assigned` seeding for moved `mut` captures, and broken doc link) with dedicated regression tests, closing Round 2 at `VERDICT: PASS (0C/0H/0M/0L)`.

---

## 5. Group C — Frontier & Release Engineering

### Wave 11 — Frontier & Optional Experiments (Opt-In Gate Before Coding)
- [ ] Explicitly review with user before implementing any optional item from `TODO.md`:
  - Polymorphic aborting custom effects (`effect Parse-Error (String) -> Never`)
  - Arbitrary-precision `BigInt` numeric tower extension
  - Typed-AST macro introspection
  - Separate standalone minimal ~14k LOC Passerine fork (`Sparrow`, if ever pursued) gated by CI LOC/AST/opcode caps

### Wave 12 — Release Engineering (`v0.1.0-alpha` -> `v0.9.0` -> `v1.0.0-rc1` -> `v1.0.0`)
- [ ] `Edition 2026` grammar, prelude, and Rust FFI freeze (`docs/stability.md`).
- [ ] `cargo publish --dry-run` across all four workspace crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`).
- [ ] Cross-platform CI matrix + signed reproducible release binaries.
- [ ] 4-week RC soak and formal core specification after `v1.0` freeze.

---

## 6. `/compact`-Optimized Development Loop Protocol

Execute remaining waves in bounded single-wave batches separated by `/compact` so context stays sharp and every wave passes all 6 Section 2 gates independently:

1. **Completed (Group A)**:
   - [x] Batch 1: Wave 1 (`234c6a0`)
   - [x] Batch 2: Wave 2 (`476ccf1`) + Wave 3 (`a26f63b`)
   - [x] Batch 3: Gate 4a + Wave 4 (`5fc908c`) + Wave 5 (`a6fafec`)
   - [x] Batch 4: Gate 6a + Wave 6 Gate 6b (`136306d`, `4e4f897`, `4934868`)
2. **Completed — Group B (Batches 5–8: Waves 7–10)**:
   - [x] Batch 5: Wave 7 (`059297e` — Real-World Downstream Dogfooding & FFI Friction — 4 consumer workloads, standalone `examples/rust-adapter/`, 9 root-cause seams fixed, Gate 6a watchlist decided, 4-round adversarial audit `PASS`).
   - [x] Batch 6: Wave 8 (`058d61f` — 35-case buggy-script diagnostic pass, deferred `BinOp::SmartMatch` (`~~`), `kk lsp` semantic tokens / quick-fixes / workspace rename / cross-module definitions, `kk doc` stdlib rendering, editor grammar lockstep, 4-round adversarial audit `PASS`).
   - [x] Batch 7: Wave 9 (`b44b882` — 10 fuzz targets with 92 refreshed seeds, 4 differential oracles + CI mirrors, 302.4M+ clean post-fix release soak executions catching 9 real bugs, dual independent Security & Infrastructure + Rust FOSS Critic re-audit panels both closing at `VERDICT: PASS (0C/0H/0M/0L)`).
   - [x] Batch 8: Wave 10 (Flamegraph- & `vm_bench.rs`-driven optimization: 1.13x–18.7x speedups across all benchmarks, 5.00x `vm_tco_sum_50k`, 2.06x `vm_fib_24`, two-stage lazy `PreludeSnapshot`, cross-construct/inter-procedural Vaporization O(N^2)->O(N), 402x smaller self-contained `.kkb` + 7.3% smaller `kk`, documented numeric opcode & HAMT/RRB evaluations, Round 2 adversarial audit `VERDICT: PASS (0C/0H/0M/0L)`).
3. **Optional Repeat Pass**: If Wave 7–10 surfaces new seams or audit findings, `/compact` -> run a targeted second Group B pass until zero Critical/High findings and zero dogfooding friction remain.
4. **Next — Batch 9 (Wave 11 decision + Wave 12 Release)**: `/compact` -> quick opt-in/defer decision on Wave 11 items -> `/goal Wave 12` (Release Engineering).
