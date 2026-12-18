# KikkoScript Master Looping Wave Roadmap

> Authoritative wave-by-wave execution checklist, locked design decisions,
> standing invariants, and `/compact`-driven development loop protocol for
> KikkoScript (`kk`, `kikkoscript`, `kikkoscript-common`, `kikkoscript-derive`).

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

## 3. Group A — Core Feature, Syntax & Tooling Waves

### Wave 1 — Surface Syntax, Operators, `true`/`false`, `To-String` & `inspect` Cohesion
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

### Wave 2 — `RaiseCondition`, `EffectTrace` & Rust FFI Adversarial Hardening
- [x] Freeze `EffectEvent.response` via `freeze_replay_data` in `crates/kikkoscript/src/host/runtime.rs` (preventing `mut`-upvalue replay corruption).
- [x] Register `E::ty()` argument type validation in `Host::on_effect_signal` (`crates/kikkoscript/src/host/mod.rs`) and audit/document static `Condition` effect-row semantics for `ResumeSignal::RaiseCondition`.
- [x] Guard `rearm_declined_prompts()` ping-pong under unbudgeted `Host::new()`.
- [x] Add pathological regression tests for:
  - `PromptKind::OverApply` + `RaiseCondition` (resume, abort, and restart paths)
  - `RaiseCondition` inside `defer` cleanups (`FinishReturn`, `exit_with_defers`, `abort_with_defers`)
  - `Host::eval_str_async` + `RaiseCondition`
  - Generic `#[inject(nominal = "...")]` structs and enums across modules
- [x] Add crate-author convenience helpers on `RaisedEffect` (`crates/kikkoscript-common/src/effect.rs`), such as `condition_tag_and_payload()` for `(:ns/tag, payload)` matching.

### Wave 3 — Clojure Value/Data Standard Library, Prelude Macros & Data-Driven `std.spec`
- [x] Zero-parser-cost `prelude.kk` macros: `if-let` / `when-match` (with `else` support), `comment`, `when-pipe` (`cond->>`), `|?>` / `some-pipe` (`some->>`), and `tap` (built on `warn :tap/value`).
- [x] Persistent data, sequence, map, and set helpers: `into`, `zip`, `zip-with`, `transpose`, `map-zip`, `frequencies`, `group-by`, `index-by`, `merge-with`, `update-keys`, `update-vals`, `partition` (`partition-all`), `dedupe`, `distinct`, `keep`, `some`, `select-keys`, `dissoc` (`dissoc-keys`), `rename-keys`, `deep-merge`, `get-in`, `assoc-in`, `update-in`, `set-union`, `set-inter` (`set-intersect`), `set-diff`, `set-is-subset` (canonical name per `docs/style-guide.md`, since `?` is an operator character).
- [x] Data-driven `std.spec` validation module reusing `~~` / `Accepts` predicates, qualified keywords, and structured explain-data error reports.

### Wave 4 — Bespoke Inert KK Data Format (`ii` / `.ii`)
- [x] **Design Gate 4a (User Review)**: Finalized original, non-EDN-derivative format name **`ii`** and extension **`.ii`** (with the convention never to mix case: lowercase `ii` in prose/modules and uppercase `II` in type/variant prefixes).
- [x] **Implementation 4b**: Shipped `#![no_std]` inert, non-Turing-complete parser, canonical pretty-printer, and comment-preserving formatter (`std.ii` + Rust `kikkoscript::ii` + `Host::with_ii_tag`/`with_ii_tags` + `kk fmt` support):
  - `;` line comments, `true`/`false`, `()`, exact 64-bit ints (decimal/hex/octal/binary), exact `Rat` decimals (`0.1`, plus lossless `#rat "1/3"`), finite/canonical `Float` (`1.5e-3`, `#float "NaN"`/`"inf"`/`"-inf"`), single-quoted `'raw'` strings, Raku-tier `"""..."""` / `'''...'''` dedenting heredocs (`N >= 3`).
  - `:ns/kw` keywords, `[...]` lists, `{ :k v }` maps, `#{...}` sets, `#:ns{...}` namespaced maps, `#_` discard, nominal `Record { k = v }`, `Some`/`None`, and extensible tagged literals (`#inst`, `#uuid`, host-registered custom tags via `TagRegistry` / `Host`, and script-level `std.ii.{ parse-with, parse-strict, resolve-tags }`).

### Wave 5 — Umibudo Package Manager & `kk` CLI Cargo-Parity Wave
- [x] Multi-binary packages: `src/bin/<name>.kk`, `src/bin/<name>/main.kk`, `[[bin]]` in `Umibudo.toml`, `--bin <name>` on `kk run` / `kk build`, plus `tests/` and `examples/` target discovery.
- [x] Workspaces (`[workspace]` members, shared `Umibudo.lock`, `-p <pkg>`) and isolated `[dev-dependencies]`.
- [x] Persistent on-disk incremental compile/typecheck cache (`.umibudo/cache/`) backed by `ModuleInterface` + `ModuleCache`.
- [x] CLI ergonomics: `--locked`, `--offline`, `kk init`, `kk add`, `kk update` (resolving git refs to pinned 40-hex SHAs), `kk tree`, `kk clean`, `kk test <filter>`.
- [x] Least-privilege capability-scoped `kk build` profiles (replacing ambient `with_shell()` in `crates/kikkoscript-cli/src/build.rs`) + optional `[host]` / `[effects]` manifest metadata for `.kk` shims paired with Rust crates.

### Wave 6 — Raku S05 Completeness & Zip-Family Audit Wave
- [x] **Gate 6a — Audit Panel (Before Writing Any Metaoperator Code)**:
  - **Signed-off verdict: zero new surface syntax (keep zip strictly library-only).** Bare `Z` collides with `Token::Label` constructors and multi-clause function equations (`as_fn_clause_line`), `[Z]` collides with list literals, `Zop` collides with Wave 1 `OpSpacing`/`Title-Kebab`/tuples/ascriptions, and non-`Z` prefixes still fail structurally against the closed 15-op binary `ResOp` set, fixed-arity tuples, `|>` precedence, and prelude-less `compile_source`. Verified O(N) / O(R * C) Vaporized scaling for `zip`, `zip-with`, `transpose`, and `map-zip`; clarified positional `(left, right)` `|>` order in docs and introduced prelude `trait Arith` (`zero`, `one`, `add`, `sub`, `mul` for `Int`, `Rat`, `Float`) backing polymorphic `sum`, `product`, `inc`, `dec`, and `std.stream.{ to-sum, to-product }`.
  - **Explicitly shelved (do NOT implement)**: Value-level `[op]` / `[&fn]` single-list reductions (`[+] nums`, `[++] lists`, `[&fn] items`) remain shelved. *(Existing n-ary prefix type-level `[&]` / `[|]` remain untouched.)*
- [x] **Gate 6b — Raku S05 Implementation**:
  - Add `&` / `&&` regex conjunction.
  - Add `~` goal-matching (`'(' ~ ')' <expr>` for automatic expected-closer diagnostics).
  - Upgrade interactive stepping, conditional breakpoints, and `Goal`/`Conj`/`Cut` tracing in `kk debug-grammar`.
  - Apply Gate 6a library-only polish (`trait Arith` polymorphic `sum`/`product`/`inc`/`dec` + `std.stream.{ to-sum, to-product }` + `zip`/`zip-with` `|>` order docs).

---

## 4. Group B — Repeating / Circular Quality Loops

Re-run Waves 7–10 after every 2–3 feature waves until all dogfooding seams, diagnostics, fuzz budgets, audits, and benchmarks stabilize.

### Wave 7 (Circular Loop) — Real-World Downstream Dogfooding & FFI Friction
- [ ] Build/update real consumers: `kikko` NixOS policy scripts, a `std.term` TUI utility, a standalone third-party Rust crate adapter depending solely on `kikkoscript-common` + `kikkoscript-derive`, and Stage-3 experiments from `TODO.md`.
- [ ] Log every ergonomic, typing, error-message, and FFI seam encountered and resolve them before the next pass.

### Wave 8 (Circular Loop) — Diagnostics, `kk lsp`, `kk doc`, `kk fmt` & Editor UX
- [ ] Run 20+ realistic buggy scripts through `kk check`, `kk lsp`, `kk fmt`, and `kk doc`; tighten diagnostics and fix-it hints.
- [ ] Defer `BinOp::SmartMatch` (`~~`) constraint dispatch on unresolved `Ty::Var` RHS so unannotated higher-order uses like `zip-with (a b -> a ~~ b)` infer polymorphically across `Regex`, `Set`, `Map`, predicates, and custom `Accepts` impls (matching `std.pred.matches`).
- [ ] Improve LSP semantic tokens, code actions, rename, and cross-module go-to-def.
- [ ] Keep `editors/vscode/` and `editors/tree-sitter-kikkoscript/` in lockstep with every syntax change.

### Wave 9 (Circular Loop) — Continuous Fuzzing, Differential Oracles & Adversarial Re-Audit
- [ ] Run all 6 existing `fuzz/` targets (`fuzz_lex_read`, `fuzz_parse_expand`, `fuzz_typecheck`, `fuzz_bytecode_verify_vm`, `fuzz_regex_grammar`, `fuzz_format_idempotent`) to `>= 10^8` executions.
- [ ] Add and run 4 differential fuzzing oracles:
  - Formatter semantic equivalence (`eval(s) == eval(format(s))`)
  - Separate-compilation vs. whole-program equivalence (`ModuleCache` vs. `compile_module_tree`)
  - Wave 4 inert data format round-trip fuzzing
  - Malformed LSP JSON-RPC and untrusted `.kkb` v2 bytecode fuzzing
- [ ] Re-run independent Security & Infrastructure + Rust FOSS Critic audit panels after each major feature block; iterate until zero Critical/High findings remain.

### Wave 10 (Circular Loop) — Profile-Guided VM, Compiler & Startup Optimization
- [ ] Strictly flamegraph- and `crates/kikkoscript/benches/vm_bench.rs`-driven:
  - Faster cold `PreludeSnapshot` startup
  - Optional type-specialized numeric opcodes (`AddInt`, `LessInt`)
  - Inter-procedural `Opcode::Move` (`sink`) Vaporization
  - `kk build` release binary footprint audit
  - Evaluate HAMT / RRB-vectors only if multi-version shared-collection benchmarks prove `Arc::make_mut` insufficient

---

## 5. Group C — Frontier & Release Engineering

### Wave 11 — Frontier & Optional Experiments
- [ ] Optional/deferred items from `TODO.md`: polymorphic aborting custom effects (`effect Parse-Error (String) -> Never`), arbitrary-precision `BigInt`, typed-AST macro introspection, and (if ever pursued as a separate standalone repo) a minimal ~14k LOC Passerine fork (`Sparrow`) gated by CI LOC/AST/opcode caps.

### Wave 12 — Release Engineering (`v0.1.0-alpha` -> `v0.9.0` -> `v1.0.0-rc1` -> `v1.0.0`)
- [ ] `Edition 2026` grammar, prelude, and Rust FFI freeze (`docs/stability.md`).
- [ ] `cargo publish --dry-run` across all four workspace crates.
- [ ] Cross-platform CI matrix + signed reproducible release binaries.
- [ ] 4-week RC soak and formal core specification after `v1.0` freeze.

---

## 6. `/compact`-Optimized Development Loop Protocol

To prevent context bloat and instruction drift across long multi-wave runs, execute in bounded batches separated by `/compact`:

1. **Batch 1**: `/compact` -> `/goal` **Wave 1** (alone; it touches lexer, parser, unifier, VM, stdlib, docs, and tests). Tick checkboxes, commit locally, stop for review.
2. **Batch 2**: `/compact` -> `/goal` **Wave 2 + Wave 3** (plus a quick Wave 8/9 hygiene check). Tick checkboxes, commit per wave, stop for review.
3. **Batch 3**: `/compact` -> 2-minute Gate 4a naming decision -> `/goal` **Wave 4 + Wave 5**. Tick checkboxes, commit per wave, stop for review.
4. **Batch 4**: `/compact` -> `/boost` **Wave 6 Gate 6a** (Zip Audit Panel) -> confirm verdict -> `/goal` **Wave 6 Gate 6b**. Tick checkboxes, commit locally.
5. **Repeating Quality Cycles (Loop)**: `/compact` -> `/goal` (or `/teamwork-preview`) **Wave 7 -> Wave 8 -> Wave 9 -> Wave 10** -> `/compact` -> repeat until zero Critical/High audit findings, all fuzz budgets met, and dogfooding friction hits zero.
6. **Release Cycle**: `/compact` -> `/goal` **Wave 12** (plus any opted-in Wave 11 items).
