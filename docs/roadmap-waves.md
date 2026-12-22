# KikkoScript Master Looping Wave Roadmap

> Authoritative wave-by-wave execution checklist, locked design decisions,
> standing invariants, and `/compact`-driven development loop protocol for
> KikkoScript (`kk`, `kikkoscript`, `kikkoscript-common`, `kikkoscript-derive`).
>
> **Status Snapshot (refreshed after Group B — Cycle 2 completion: Waves 8b & 9b)**:
> - **Group A (Waves 1–6)**: **Complete** (`234c6a0`, `476ccf1`, `a26f63b`, `5fc908c`, `a6fafec`, `136306d`, plus follow-ups `4e4f897` and `4934868`).
> - **Group B — Cycle 1 (Waves 7–10)**: **Complete** (Wave 7 `059297e`: downstream dogfooding & FFI friction; Wave 8 `058d61f`: 35-case buggy-script diagnostic pass, deferred `BinOp::SmartMatch` (`~~`), `kk lsp`, `kk doc`, editor grammar lockstep; Wave 9 `b44b882`: 10 fuzz targets with 92 curated seeds, 4 differential oracles, 302.4M+ soak executions, dual adversarial `PASS`; Wave 10 `85c14dd`: flamegraph- and `vm_bench.rs`-driven optimization delivering 1.13x–18.7x speedups, cross-construct Vaporization O(N^2) -> O(N), 402x smaller self-contained `.kkb`, and Round 2 adversarial `PASS`).
> - **Post-Wave-10 Hardening & Ergonomics Milestones (10a–10c, 36 commits `6172387`..`8703483`)**: **Complete**
>   - **10a (`6172387`..`612fd98`)**: Helix grammar readiness (`CompiledGrammar`, `#![no_std]` `IncrementalHighlighter`, zero-alloc `HighlightSpan`, `SliceContext`, ratchet-aware O(1)-stack backtracking) and Raku S05 parity (named `($param)` rule headers, static positional capture slots / NQP backrefs, `regex-compile`/`regex-match-at`/`regex-match-from`, Unicode 17.0 `CaseFolding.txt` C+F, `regex-replace-with`, `std.fmt.transfer-case`).
>   - **10b (`c204abd`..`67b6d99`)**: Normative portable Core `.kkb` ISA separated from load-time VM superinstructions, typed heterogeneous `actions Name for Grammar` blocks + `..Base` grammar spread, Elixir-style grapheme-first strings + zero-dep Unicode 17.0 UAX #15 normalization & NFC-canonical regex defaults, struct-variant ADT braces + O(1) `FieldAt` patterns, and 4-tier `;` comment convention.
>   - **10c (`fdfeabb`, `bf7266e`..`8703483`)**: 5-batch Rustacean DWIM & Principle-of-Least-Surprise remediation sweep covering core evaluation/visibility (`bf7266e`), nominal `record` + unified `HasFields` (`dc54d7c`), syntax/macros/diagnostics (`14f89fc`), numerics/strings/stdlib/`std.par` (`6737302`), and O(1) `list-get`/`nth`, cached `is_flat_ascii` on 16B `KkStr`, zero-copy 16B `KkBytes`, multi-field `TakeField`, guarded `Opcode::TakeCap`, O(N) `std.path.normalize`, and irrefutable `Tuple`/`Record` `uncurry_sst` (`8703483`).
> - **Group B — Cycle 2 (Waves 8b & 9b)**: **Complete** (Wave 8b `fd9c20c`: post-DWIM lockstep across `editors/`, `kk lsp`, `kk doc`, `kk fmt --check` 26/26, and `docs/stability.md` / `ARCHITECTURE.md` / `docs/benchmarks.md`; Wave 11 design dossier `fadd684`; Wave 9b: 166 curated seeds across all 10 targets, `1,040,551,702` clean release soak executions with `0` crashes, `251` audit fixes + `6` soak fixes, and dual independent Round 24 `VERDICT: PASS (0C/0H/0M/0L)` logged in `docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`).
> - **Active Frontier**:
>   1. **Group C (Waves 11 & 12)**: Opt-in gate on pre-`v1.0` Wave 11 items (`|` or-patterns, typed sequence/token/byte parser combinators, polymorphic `Never` aborting effects, deferred `TupleIndexConstraint` for unannotated `.0`/`.0.1`, and the internal Hybrid LTM-DFA + PEG Grammar VM), then **Wave 12** (pre-`v1.0` Formal Core Specification, `docs/coming-from-rust.md`, Mechanical Token-Shape Collision & REPL DX Audit, `Edition 2026` freeze, and Release Engineering).
> - **Workspace Baseline (verified at Wave 9b completion)**: 4 zero-dep crates (`#![forbid(unsafe_code)]`, `#![no_std]` + `alloc` on `kikkoscript-common` and `kikkoscript`) plus standalone `examples/rust-adapter/` public-facade fixture, 0 Clippy warnings (`-D warnings`), `cargo check --workspace --benches` clean, 612 passing workspace tests (375 core integration + 70 core unit + 35 CLI integration + 59 CLI unit + 64 common unit + 7 derive + 2 doc-tests, plus 62 common `no_std` and 58 core `no_std` unit tests), and 26/26 `.kk` files (`prelude.kk`, 18 `std_*.kk`, 7 `examples/*.kk`) `kk fmt --check` clean.

---

## 1. Standing Invariants & Non-Negotiables

Every wave and every audit loop must preserve all of the following:

1. **Zero external runtime, build, or proc-macro dependencies** across all four workspace crates (`kikkoscript-common`, `kikkoscript-derive`, `kikkoscript`, `kikkoscript-cli`; `proptest` is dev-only).
2. **`#![forbid(unsafe_code)]`** across all four crates.
3. **`#![no_std]` + `alloc` compatibility** for `kikkoscript-common` and `kikkoscript` (`--no-default-features`).
4. **Zero natural-language exclamation marks** in docs, source comments, and commit messages (enforced by `doctests::invariant_no_exclamation_marks_in_docs_or_code_comments`; only syntax tokens inside code/backticks such as `!=`, `#!`, `#![no_std]` are permitted).
5. **Local commits only**: commit each completed wave with `--no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"` and **never** run `git push`.
6. **Preserved language strengths (no gratuitous "Clayton purifications")**:
   - Keep Raku-tier multi-quote dedenting strings (`"""..."""`, `""""...""""`, `'''...'''`, `''''...''''`, arbitrary `N >= 3`) and `${= ... =}` custom interpolation delimiters untouched.
   - Keep `if`/`then`/`else`, block phasers (`on-effect`, `on-raise`, `on-warn`, `on-restart`), multi-clause function equations, `/regex/` literals (Raku S05 semantics), `grammar Name do ... end`, `actions Name for Grammar do ... end`, `~~` (`Accepts`), and Clojure `#{a, b, c}` callable sets.
   - Keep `-2 ** 2 == 4` tight prefix unary precedence and 4-tier `;` comment conventions in `.kk` files.
   - Only remove surface features when there is a concrete maintenance, coupling, or reliability payoff (such as deleting backticks `` `...` `` from `lex.rs`).
7. **Support & positioning honesty**: KikkoScript is a Passerine-derived functional scripting language blending Raku regexes/grammars, Clojure's value/data model, Common Lisp conditions/restarts, Koka algebraic effects, and strict Hybrid B static typing ("Works On My Machine" support expectations).

---

## 2. Per-Wave Loop Termination Contract

Every wave loops `Implement -> Test -> Adversarial Audit -> Fix` until **all 6 gates** pass simultaneously (all Rust commands run via `nix develop --command ...`):

1. `RUSTFLAGS='-D warnings' cargo clippy --workspace --all-targets -- -D warnings` and `cargo check --benches -p kikkoscript`
2. `cargo test --workspace` (unit tests, integration tests, live doc examples, and `invariant_no_exclamation_marks_in_docs_or_code_comments`)
3. Pure `#![no_std]` unit tests:
   - `RUSTFLAGS='-D warnings' cargo test -p kikkoscript-common --no-default-features --lib`
   - `RUSTFLAGS='-D warnings' cargo test -p kikkoscript --no-default-features --lib`
4. `kk fmt --check` idempotency across `prelude.kk`, all `std_*.kk`, and `examples/*.kk`
5. `docs/`, `editors/vscode/`, and `editors/tree-sitter-kikkoscript/` updated in lockstep
6. Adversarial review (self-audit or subagent panel) with **zero unresolved Critical or High findings**, followed by ticking checkboxes in this file and creating a clean local git commit

---

## 3. Group A — Core Feature, Syntax & Tooling Waves (Complete)

### Wave 1 — Surface Syntax, Operators, `true`/`false`, `To-String` & `inspect` Cohesion (`234c6a0`)
- [x] **Lowercase booleans (`True`/`False` -> `true`/`false`)**: Lowercased boolean literals across lexer, display, types, formatter, stdlib, docs, editors, and tests, with migration hint on unbound `True`/`False`.
- [x] **Unify regex & grammar comments (`#` -> `;`)**: Switched regex/grammar line comments from `#` to `;` while preserving all Raku S05 operators.
- [x] **Delete backticks `` `...` ``**: Removed ~360 LOC of backtick lexing in favor of `std.os.exec` and hygienic `cmd` / `cmd-in` macros in `std_os.kk`.
- [x] **Clojure `#` data-family upgrades**: Compile-time duplicate-literal detection on `#{...}`, `#_` structural expression discard, and `#:ns{ :k v, :_/opt-out v }` auto-namespaced maps.
- [x] **Prelude `trait To-String` (`to-string`) + universal `inspect`**: Hoisted `To-String` into `prelude.kk`, lowered `"${expr}"` interpolation via `str-concat` + `to-string`, updated `std.io` to `To-String`, and exposed bounded DAG-safe `inspect :: a -> String`.
- [x] **Strict, non-automagic operator roles & whitespace-sensitive operator lexing**: `+`/`-` strictly `Numeric` (plus unary `+x`/`-x`), `~` strictly binary `String`, `++` for `[a]` and `Bytes`, tight prefix unary `-`/`+`/`.` at `Prec::Field`, and symmetric spacing validation on binary operators.

### Wave 2 — `RaiseCondition`, `EffectTrace` & Rust FFI Adversarial Hardening (`476ccf1`)
- [x] Froze `EffectEvent.response` via `freeze_replay_data`, registered `E::ty()` validation in `Host::on_effect_signal`, guarded `rearm_declined_prompts()` ping-pong, added `RaisedEffect::condition_tag_and_payload()`, and added regression suites for `OverApply` + `RaiseCondition`, `defer`, async, and generic `#[inject(nominal)]`.

### Wave 3 — Clojure Value/Data Standard Library, Prelude Macros & Data-Driven `std.spec` (`a26f63b`)
- [x] Added prelude macros (`if-let`, `when-match`, `comment`, `when-pipe`, `|?>` / `some-pipe`, `tap`), Clojure persistent data helpers (`into`, `zip`, `zip-with`, `transpose`, `map-zip`, `frequencies`, `group-by`, `index-by`, `merge-with`, `update-keys`, `update-vals`, `partition`, `partition-all`, `dedupe`, `distinct`, `keep`, `some`, `select-keys`, `dissoc`, `dissoc-keys`, `rename-keys`, `deep-merge`, `get-in`, `assoc-in`, `update-in`, `set-union`, `set-inter`, `set-diff`, `set-is-subset`), and lazy `std.spec`.

### Wave 4 — Bespoke Inert KK Data Format (`ii` / `.ii`) (`5fc908c`)
- [x] Finalized name `ii` / `.ii` (Gate 4a) and shipped `#![no_std]` inert parser, canonical pretty-printer, comment-preserving formatter (`std.ii`, `kikkoscript::ii`, `TagRegistry`, `kk fmt`), heredocs, exact `Rat` decimals, `#rat`/`#float`/`#inst`/`#uuid`, and extensible custom tags (Implementation 4b).

### Wave 5 — Umibudo Package Manager & `kk` CLI Cargo-Parity Wave (`a6fafec`)
- [x] Multi-binary packages (`src/bin/`, `[[bin]]`, `--bin`), `tests/` and `examples/` discovery, `[workspace]` & `[dev-dependencies]`, persistent `.umibudo/cache/`, `--locked`/`--offline`, `kk init`/`add`/`update`/`tree`/`clean`, `kk test <filter>`, least-privilege `kk build` profiles, and `[host]`/`[effects]` metadata.

### Wave 6 — Raku S05 Completeness & Zip-Family Audit Wave (`136306d`, `4e4f897`, `4934868`)
- [x] **Gate 6a (Audit Panel)**: Kept zip strictly library-only; shelved value-level `[op]` / `[&fn]` reductions; introduced prelude `trait Arith` backing polymorphic `sum`/`product`/`inc`/`dec` and `std.stream.{ to-sum, to-product }`.
- [x] **Gate 6b (Raku S05)**: Shipped `&`/`&&` regex conjunction, `~` goal-matching, interactive stepping/breakpoints in `kk debug-grammar`, and `Unifier::clamp_wanted_from` hardening.

---

## 4. Group B — Cycle 1 Quality Loops (Complete)

### Wave 7 — Real-World Downstream Dogfooding & FFI Friction (`059297e`)
- [x] Built 4 real consumer workloads (`examples/kikko-nixos-policy.kk`, `examples/kikko-fleet-tui.kk`, standalone `examples/rust-adapter/`, `examples/streaming-csv-etl.kk`, and `examples/kk-linter.kk`).
- [x] Logged and fixed all 9 ergonomic/typing/FFI seams in [`docs/logs/2026-12-18-wave7-dogfooding-and-ffi-seams.md`](./logs/2026-12-18-wave7-dogfooding-and-ffi-seams.md), evaluated Gate 6a watchlist (`enumerate`/`enumerate-from` added; `zip3` and `(-)`/`(+)` rejected on zero evidence), and passed 4-round adversarial audit (`PASS`, `0C/0H/0M/0L`).

### Wave 8 — Diagnostics, `kk lsp`, `kk doc`, `kk fmt` & Editor UX (`058d61f`)
- [x] Executed 35-case broken `.kk`/`.ii` diagnostic pass fixing 11 seams ([`docs/logs/2026-12-18-wave8-diagnostics-lsp-doc-audit.md`](./logs/2026-12-18-wave8-diagnostics-lsp-doc-audit.md)).
- [x] Implemented scoped, backtracking-safe deferred `BinOp::SmartMatch` (`~~`) constraint dispatch.
- [x] Upgraded `kk lsp` (`semanticTokens/full`, token-aware `codeAction`, `prepareRename` + cross-file `rename`, cross-module `definition`, live sibling refresh) and `kk doc` stdlib rendering; synchronized Tree-sitter & VS Code grammars; passed 4-round adversarial audit (`PASS`).

### Wave 9 — Continuous Fuzzing, Differential Oracles & Adversarial Re-Audit (`b44b882`)
- [x] Refreshed 92 curated seeds across 10 `fuzz/fuzz_targets/` (6 existing + 4 new differential oracles: `fuzz_diff_format_eval`, `fuzz_diff_separate_compile`, `fuzz_diff_ii_roundtrip`, `fuzz_lsp_and_kkb`), completed 302.4M+ clean post-fix release soak executions ([`docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md`](./logs/2026-12-18-wave9-fuzzing-and-reaudit.md)), and passed dual independent Security & Infrastructure and Rust FOSS Critic re-audit panels (`VERDICT: PASS (0C/0H/0M/0L)`).

### Wave 10 — Profile-Guided VM, Compiler & Startup Optimization (`85c14dd`)
- [x] Flamegraph- and `vm_bench.rs`-driven optimization ([`docs/logs/2026-12-19-wave10-profile-guided-optimization.md`](./logs/2026-12-19-wave10-profile-guided-optimization.md)): 1.13x–18.7x speedups across all benchmarks (`vm_tco_sum_50k` 5.00x, `vm_fib_24` 2.06x, `prelude_warm_compile` 18.7x, `prelude_warm_typecheck` 6.53x, two-stage lazy `PreludeSnapshot`), cross-construct & inter-procedural Vaporization (`match`/`RecordUpdate`/`TakeField`/`ScopedHandle`/`ScopedRestart`) O(N^2) -> O(N), 402x smaller self-contained `.kkb` + 7.3% smaller `kk` (`lto = "fat"`), documented numeric opcode and HAMT/RRB evaluations, and Round 2 adversarial audit `VERDICT: PASS (0C/0H/0M/0L)`.

---

## 5. Post-Wave-10 Hardening & Ergonomics Milestones (Complete)

### Milestone 10a — Helix Grammar Readiness, Incremental Highlighting & Raku S05 Parity (`6172387`..`612fd98`)
- [x] **Editor/Helix highlighting engine (`6172387`..`c31a247`)**:
  - Aligned `RxNode::AnyChar` with Raku S05 (`.` matches `\n`) and made `$$` CRLF-aware; persisted `RegexProgram::sym_literal` in `.kkb` v2 `TAG_REGEX` (flag bit 4) and `Data::Ord`/`PartialEq` constant-pool dedup.
  - Added ratchet-aware O(1)-stack backtracking analysis, `max_lookbehind_bytes` window cap, diagnostic-free matcher mode, `SliceContext` partial-span resynchronization, zero-allocation `Copy` `HighlightSpan` sink + deterministic flattener, `CompiledGrammar` (dense `RuleId`, `proto_map`, 128-bit ASCII `FirstSet`/`CharSet`), `#![no_std]` `IncrementalHighlighter` with per-line `LexerState` checkpoints and early convergence, `Host` grammar loaders, viewport/incremental highlighting benchmarks, and Helix live-editing integration suite.
- [x] **Raku S05 parity & budget hardening (`d13424e`..`612fd98`)**:
  - Documented prominent *Differences From Raku* reference section; added single-quoted raw `:sym('...')` variants, named `($param)` rule headers replacing `$0`/`$1`, `regex-compile`/`regex-match-at`/`regex-match-from` builtins + `CompiledGrammar`/`IncrementalHighlighter` differential fuzzing, pure effect-polymorphic `regex-replace-with` & `std.fmt.transfer-case`, static positional capture slots with `Option<String>` `Match.pos` and NQP contiguous-run backrefs, budgeted Unicode fold / lookbehind / `ProtoDispatch` allocations, and complete Unicode 17.0 `CaseFolding.txt` C+F tables with `:i` `FirstSet` ASCII closure.

### Milestone 10b — Portable Core `.kkb` ISA, Typed `actions`, Unicode 17.0 & Grapheme-First Strings (`c204abd`..`67b6d99`)
- [x] **Normative portable Core `.kkb` ISA (`c204abd`)**: Separated portable Core `.kkb` wire opcodes from all 16 interpreter-local peephole superinstructions (de-fused on encode, rejected on decode by `Lambda::verify_portable_core`, re-fused at load time via `Lambda::fuse_superinstructions`).
- [x] **Typed heterogeneous `actions` blocks & grammar spread (`d13530e`, `b25fbe3`, `e47381b`)**: Added statically typed `actions Name for Grammar do ... end` compiling to `Name.parse.<rule>` / `Name.reduce.<rule>`, replaced grammar `include` with `..Base` spread, supported unquoted `:sym` variants, and hardened `:sym` lookahead + `do`/`end` rule-name tracking.
- [x] **Unicode 17.0 UAX #15 & grapheme-first string defaults (`2cd1154`, `01abee6`)**: Adopted Elixir-style grapheme-first defaults (`str-len`, `str-slice`, `str-at`, `str-index-of`), relocated `unicode` module to `kikkoscript-common`, pruned 7 redundant builtins to prelude, hardened map/set key cost metering, and added zero-dep Unicode 17.0 NFC/NFD/NFKC/NFKD normalization (`str-nfc`/`nfd`/`nfkc`/`nfkd`/`is-nfc`/`canon-eq`/`canon-cmp`), §3.13 canonical caseless folding (`str-fold-case`), and Raku S05 grapheme-atomic / NFC-canonical default regex mode (with `:a` ASCII opt-in).
- [x] **Struct-variant ADTs & style codification (`7ec0154`, `67b6d99`)**: Added struct-variant ADT braces (`| Node { ... }`), O(1) `FieldAt` pattern compilation, lazy field projection, and codified the 4-tier `;` comment convention in `docs/style-guide.md`.

### Milestone 10c — Rustacean DWIM & Principle-of-Least-Surprise Remediation Sweep (`fdfeabb`, `bf7266e`..`8703483`)
- [x] **Batch 1 — Core Semantics & Visibility (`bf7266e`)**: Left-to-right curried call evaluation, lexical block-scoped `defer` (`Opcode::EnterDeferScope`/`ExitDeferScope`), closed-by-default nominal record patterns, compile-time error when `x = ...` shadows `mut x`, and uniform private-by-default inline `mod do ... end`.
- [x] **Batch 2 — Nominal `record` & Unified `HasFields` (`dc54d7c`)**: Nominal `record Name = { ... }` declarations/updates/patterns, unified `HasFields` structural record constraints (including writable `(t has .field :: T) => ...` syntax), and untagged-record union guard (`Opcode::IsRecord`).
- [x] **Batch 3 — Syntax, Parser, Macros & Diagnostics (`14f89fc`)**: Parenthesized nullary constructor patterns, `end`/`do` shorthand record punning, `[a, ..]` unnamed rest patterns, `t.0` / `.0` tuple projection, direct `:=` in branches/lambdas, `impl` method equations, `_` numeric digit separators, macro lexical shadowing & pipe-RHS expansion, private `<name>#mh` module macro helpers, and Rust/PCRE diagnostic hints.
- [x] **Batch 4 — Numerics, Strings, Stdlib & Parallelism (`6737302`)**: Truncating integer `%` satisfying `(a / b) * b + (a % b) == a` + `div-euclid`/`rem-euclid`, total-order `Float` `<`/`<=`/`>`/`>=` aligned with `cmp_f64_canonical` + `is-nan`/`is-inf`/`is-finite`, Raku-congruent decimal `Display` for `Rat`, pure `str-byte-slice-opt` + recoverable prelude `str-byte-slice` (`:std/invalid-utf8-boundary` + `:use-value`), `result-or` / data-last `ok-or` / `map-err`, data-last `record-merge override base`, and 3-way `ParSafetyCheck` with shallow primitive-container fast-skip & accurate `"Resource"` errors.
- [x] **Batch 5 — Performance Cliffs & FBIP Completeness (`8703483`)**: O(1) `list-get` + O(1) `nth`, cached `is_flat_ascii` metadata on 16-byte `KkStr` with O(1) string fast paths, zero-copy 16-byte `KkBytes` slicing with 4 KiB / 1/4 retention compaction, per-field `field_slots`-guarded multi-field `TakeField`, guarded core `Opcode::TakeCap` + `Upvalue::take_for_update` for pure `:=` updates on captured `mut` collections, O(N) `std.path.normalize`, and relaxed `uncurry_sst` supporting irrefutable `Tuple` and `Record` parameters (`TailCallSelfN`).

---

## 6. Group B — Cycle 2: Post-DWIM Lockstep & Verification Pass (Active Next)

Because 36 commits (`6172387..8703483`) landed major syntax, type-system, bytecode, Unicode, and runtime changes after Cycle 1, run a bounded Cycle 2 lockstep and verification pass before freezing `Edition 2026`.

### Wave 8b — Post-DWIM Editor Grammars, `kk lsp`, `kk doc`, `kk fmt` & Docs Lockstep
- [x] **Editor grammars (`editors/tree-sitter-kikkoscript/` & `editors/vscode/`)**:
  - Sync `grammar.js` (re-verified via `tree-sitter generate` + `tree-sitter parse` corpus) and `kikkoscript.tmLanguage.json` for everything landed since `b25fbe3`: `record` / `opaque record` / struct-variant ADT braces, `r has { field :: T }` constraint syntax, `t.0` / `.0` tuple projections, `1_000_000` numeric underscores, `[a, ..]` unnamed rest, `impl` equation syntax, `end`/`do` punning, and full prelude/builtin/condition vocabulary (`list-get`, `div-euclid`, `rem-euclid`, `is-nan`, `is-inf`, `is-finite`, `str-byte-slice-opt`, `result-or`, `ok-or`, `map-err`, `:std/invalid-utf8-boundary`, `:std/race-empty`, `:std/supervisor-intensity-exceeded`).
- [x] **`kk lsp`, `kk doc` & `kk fmt --check` verification**:
  - Verified LSP hover/completion/semantic-tokens/rename and `kk doc` on `HasFields`, nominal `record`s, struct-variant ADTs, `actions Name for Grammar`, tuple `.0` projections, `std.*` top-level effects, and private `<name>#mh` macro helpers (zero `<name>#mh` / sibling-private leaks, covered by 9 permanent tests in `crates/kikkoscript-cli/tests/integration/wave8b_lsp_doc_lockstep.rs`).
  - Formatted `crates/kikkoscript/src/std_grammar.kk` and verified `kk fmt --check` is 100% green across all 19 stdlib `.kk` files and all 7 `examples/*.kk` (26/26).
  - Refreshed `docs/stability.md`, `docs/reference.md`, `docs/embedding-rust.md`, `ARCHITECTURE.md`, and `docs/benchmarks.md` (with live measured `vm_bench` baselines) and passed independent adversarial verification (`VERDICT: PASS (0C/0H/0M/0L)`).

### Wave 9b — Post-DWIM Fuzz Corpus Refresh, Differential Soak & Adversarial Re-Audit
- [x] **Fuzz corpus refresh & differential soak across all 10 `fuzz/fuzz_targets/`**:
  - Refreshed curated seeds from `92` to `166` (`+74`) covering Milestones 10a–10c (Unicode 17.0 UAX #15 + `:i`/`CaseFolding`, `actions Name for Grammar`, nominal `record` + `HasFields` + untagged-record union guard, `EnterDeferScope`/`ExitDeferScope`, `IsRecord`, `TakeCap`, `KkBytes` slices, `KkStr` `is_flat_ascii` + `\r\n`, relaxed `uncurry_sst`, and private `<name>#mh` macro helpers), with `166/166` seeds replayed in offline PR CI.
  - Completed `1,040,551,702` cumulative clean native release soak executions across all 10 verbatim fuzz targets (`0` crashes, `3,688.83s`) and fixed all 6 post-Wave-10 soak bugs with permanent deterministic regression tests.
- [x] **Targeted Independent Security & Rust Critic Re-Audit of `6172387..HEAD`**:
  - Resolved `251` cumulative Wave 9b findings across Rounds 1–23 with permanent regression tests, verified all 6 Section 2 gates green (`612` workspace tests, `62` common `no_std`, `58` core `no_std`, `0` Clippy warnings, `26/26` `kk fmt --check`), and achieved independent dual Round 24 **`VERDICT: PASS (0C/0H/0M/0L)`** from both Security & Infrastructure and Rust FOSS Critic panels (`docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`).

---

## 7. Group C — Frontier Opt-In & Release Engineering

### Wave 11 — Frontier & Pre-`v1.0` Opt-In Gate (User Review Before Coding)
- [ ] **Pre-`v1.0` candidates (decide opt-in vs. defer via `/grill-me` before implementing)**:
  - **Pattern `|` or-patterns (`| 1 | 2 -> ...`)**: ~180 LOC across parser, hoister, Maranget exhaustiveness, and compiler (high DWIM value before `Edition 2026` grammar freeze).
  - **Deferred `TupleIndexConstraint` for unannotated `.0` / `.0.1` tuple accessor sections**: ~80–120 LOC in `unify/solve.rs` so `pairs |> map .0`, `nested |> map .0.1`, and `users |> map .coords.1` work unannotated identically to `.active` / `.name`.
  - **Hybrid LTM-DFA + PEG Grammar Bytecode VM (`kikkoscript-common/src/regex/`)**: Internal two-phase regex engine upgrade (Phase 1: LPeg-style flat backtracking VM eliminating `MAX_CPS_DEPTH = 256`, ~4–8x speedup; Phase 2: declarative-prefix LTM byte-transition DFA tables with state-explosion caps, ~8–15x speedup for Helix `IncrementalHighlighter`; zero `.kkb` v2 wire-format churn, existing matcher retained as differential fuzz oracle).
  - **Typed sequence / `[Token-Tree]` / `Bytes` parser combinators**: Pure-`.kk` Shen-`defcc`-style typed CPS combinator module complementing UTF-8-String-only Raku grammars for macro token streams, binary protocols, and structured `.ii`/JSON token streams.
  - **Polymorphic aborting custom effects**: `effect Parse-Error (String) -> Never`.
- [ ] **Explicitly post-`v1.0` deferrals (do not pull into `v1.0` unless explicitly unlocked)**:
  - Arbitrary-precision `BigInt` + `BigRat` numeric tower extension (must upgrade `Rat` from `i128/u128` alongside `BigInt`).
  - Rank-2 scoped effect lifetimes (first-class lexically scoped effect capabilities replacing dynamic escape-payload tracking).
  - Typed-AST macro introspection.
  - Mechanized soundness proof of the frozen formal core.
  - Optional remaining Stage-3 dogfooding experiments: XitDB slice (Exp #1), HTTP recipe scraper (Exp #7).
  - Optional separate standalone minimal ~14k LOC Passerine fork (`Sparrow`, gated by CI LOC/AST/opcode caps).

### Wave 12 — Pre-`v1.0` Formal Core Spec & Release Engineering (`v0.1.0-alpha` -> `v0.9.0` -> `v1.0.0-rc1` -> `v1.0.0`)
- [ ] **Wave 12a — Pre-`v1.0` Formal Core Specification, Mechanical DX Audit & Onboarding Guide**:
  - Author concise 10–15 page normative **Formal Core Specification** *ahead of* `Edition 2026` freeze (operational evaluation semantics, Gentzen-style Hybrid B + `HasFields` + Castagna + Koka effect-row typing judgments, and the normative portable Core `.kkb` ISA) so formalization catches any corner cases before locking `v1.0`.
  - Run a **Mechanical Token-Shape Collision & REPL DX Audit** (statically enumerating multi-role token shapes across `parse/` and `grammar.js`, sharpening standalone REPL forward-annotation hints, and running a short cold-read comprehension check) and write `docs/coming-from-rust.md` once semantics are frozen (covering `;` comments, exact `Rat` vs `Float`, Raku S05 regexes, `=` vs `:=`, `as` vs `@`, `|>` precedence, pure-by-default arrows, `mut` capture cells, ML juxtaposition type application `Box a` & `opaque type`, byte vs grapheme indices, macro parenthesization, and v1 pattern omissions).
- [ ] **Wave 12b — Freeze, Packaging & Release**:
  - Final `Edition 2026` grammar, prelude, `.kkb` v2, and Rust FFI freeze (`docs/stability.md`).
  - `cargo publish --dry-run` across all four workspace crates (`kikkoscript-derive`, `kikkoscript-common`, `kikkoscript`, `kikkoscript-cli`).
  - Cross-platform CI matrix (Linux `x86_64`/`aarch64`, macOS, Windows, Rust `1.82` MSRV, `wasm32-unknown-unknown --no-default-features`, `nix flake check`) + signed reproducible `kk` release binaries.
  - 4-week `v1.0.0-rc1` soak and `v1.0.0` GA cut.

---

## 8. Execution Protocols & Copy/Paste Prompts

Execute remaining waves either interactively in single-wave `/compact`-separated batches (Section 8.1) or unattended across a multi-hour AFK window via a thin `/goal` Orchestrator that isolates context into per-wave `self` workers and fresh read-only `research` oversight panels (Section 8.2):

1. **Completed — Group A (Batches 1–4, Waves 1–6)**:
   - [x] Batch 1: Wave 1 (`234c6a0`)
   - [x] Batch 2: Wave 2 (`476ccf1`) + Wave 3 (`a26f63b`)
   - [x] Batch 3: Gate 4a + Wave 4 (`5fc908c`) + Wave 5 (`a6fafec`)
   - [x] Batch 4: Gate 6a + Wave 6 Gate 6b (`136306d`, `4e4f897`, `4934868`)
2. **Completed — Group B Cycle 1 (Batches 5–8, Waves 7–10)**:
   - [x] Batch 5: Wave 7 (`059297e`)
   - [x] Batch 6: Wave 8 (`058d61f`)
   - [x] Batch 7: Wave 9 (`b44b882`)
   - [x] Batch 8: Wave 10 (`85c14dd`)
3. **Completed — Post-Wave-10 Milestones (Batches P1–P3, 36 commits `6172387`..`8703483`)**:
   - [x] Batch P1: Milestone 10a (`6172387`..`612fd98` — Helix grammar readiness, `IncrementalHighlighter`, Raku S05 parity)
   - [x] Batch P2: Milestone 10b (`c204abd`..`67b6d99` — Portable Core `.kkb` ISA, typed `actions`, Unicode 17.0 UAX #15, grapheme-first strings, struct-variant ADTs)
   - [x] Batch P3: Milestone 10c (`fdfeabb`, `bf7266e`..`8703483` — 5-batch Rustacean DWIM & Principle-of-Least-Surprise remediation sweep)
4. **Completed — Group B Cycle 2 (Batches 9–10, Waves 8b & 9b)**:
   - [x] Batch 9: Wave 8b (`fd9c20c` — Post-DWIM editor grammars, `kk lsp`, `kk doc`, `kk fmt --check`, and `docs/stability.md` / `ARCHITECTURE.md` / `docs/benchmarks.md` lockstep)
   - [x] Batch 10: Wave 9b (Post-DWIM 10-target fuzz corpus refresh, `1.04B` clean soak, `251` audit fixes, and dual Round 24 `VERDICT: PASS (0C/0H/0M/0L)`)
5. **Active — Group C (Batches 11–13, Waves 11 & 12)**:
   - [ ] Batch 11: Wave 11 `/grill-me` opt-in gate (and execution of any opted-in pre-`v1.0` items such as `|` or-patterns, `.0`/`.0.1` `TupleIndexConstraint`, and Hybrid LTM-DFA + PEG Grammar VM)
   - [ ] Batch 12: Wave 12a (Pre-`v1.0` Formal Core Specification + Mechanical DX Audit + `docs/coming-from-rust.md`)
   - [ ] Batch 13: Wave 12b (`Edition 2026` freeze, `cargo publish --dry-run`, CI matrix, signed reproducible binaries, RC soak)

### 8.1 Interactive Single-Wave Prompts (`/compact`-Separated)

Run `/compact` between batches, then paste the corresponding prompt directly:

#### Batch 9 — Wave 8b (Post-DWIM Editor, LSP, `kk fmt` & Docs Lockstep)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2, 5, and Wave 8b) and execute Wave 8b end to end: synchronize editors/tree-sitter-kikkoscript/ and editors/vscode/ to all Milestones 10a-10c syntax and stdlib additions (verified with tree-sitter generate/parse if installed), verify kk lsp / kk doc on HasFields, nominal records, struct-variant ADTs, actions blocks, tuple .0 projections, and private <name>#mh macro helpers, fix kk fmt --check on std_grammar.kk so all 19 stdlib and 7 example files pass, refresh docs/stability.md, docs/reference.md, docs/embedding-rust.md, ARCHITECTURE.md, and docs/benchmarks.md, pass all 6 Section 2 quality gates with an independent research audit panel returning VERDICT: PASS (0C/0H/0M/0L), tick Wave 8b in docs/roadmap-waves.md, and commit locally (never git push).
```

#### Batch 10 — Wave 9b (Post-DWIM Fuzz Corpus Refresh, Soak & Dual Adversarial Re-Audit)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2, 5, and Wave 9b) and execute Wave 9b end to end: add curated seeds across all 10 fuzz/fuzz_targets/ covering Milestones 10a-10c (Unicode 17.0 UAX #15, actions blocks, nominal records and HasFields, EnterDeferScope/ExitDeferScope, IsRecord, TakeCap, KkBytes slicing, KkStr is_flat_ascii, relaxed uncurry_sst, private macro helpers), run a bounded release soak across the fuzz targets and differential oracles following docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md, spawn fresh independent Security & Infrastructure and Rust FOSS Critic re-audit panels scoped to 6172387..HEAD until both return VERDICT: PASS (0C/0H/0M/0L), log results under docs/logs/, pass all 6 Section 2 quality gates, tick Wave 9b in docs/roadmap-waves.md, and commit locally (never git push).
```

#### Batch 11 — Wave 11 (Pre-`v1.0` Frontier Opt-In Gate)
```text
/grill-me Read docs/roadmap-waves.md (Section 7, Wave 11), TODO.md (lines 98-110), and any Wave 11 opt-in dossier under docs/logs/, then interview me concisely to lock in which pre-v1.0 candidates to implement vs. defer past v1.0 (pattern `|` or-patterns, pure-.kk Shen-defcc-style typed sequence/Token-Tree/Bytes parser combinators, and polymorphic aborting `Never` custom effects), including scope, syntax edge cases, and LOC/complexity tradeoffs. Do not edit code until we finalize the opt-in list.
```

#### Batch 12 — Wave 12a (Pre-`v1.0` Formal Core Specification & `docs/coming-from-rust.md`)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2, and Wave 12a), docs/stability.md, docs/bidirectional-types.md, and TODO.md, then execute Wave 12a end to end: author the concise 10-15 page normative Formal Core Specification (operational evaluation semantics, Gentzen-style Hybrid B + HasFields + Castagna + Koka effect-row typing judgments, and the normative portable Core .kkb ISA) to catch any pre-freeze corner cases, author docs/coming-from-rust.md with live verified doctests covering all items listed in TODO.md, verify every doctest and all 6 Section 2 quality gates pass with fresh independent Formal Methods and Rustacean Skeptic audit panels returning VERDICT: PASS (0C/0H/0M/0L), tick Wave 12a in docs/roadmap-waves.md, and commit locally (never git push).
```

#### Batch 13 — Wave 12b (`Edition 2026` Freeze & Release Engineering)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2, and Wave 12b) and docs/stability.md, then execute Wave 12b release engineering: audit and freeze Edition 2026 grammar, prelude, .kkb v2 wire format, and curated Rust crate facades, verify `cargo publish --dry-run` across kikkoscript-derive, kikkoscript-common, kikkoscript, and kikkoscript-cli, audit .github/workflows/ci.yml and flake.nix for the full cross-platform / MSRV 1.82 / wasm32 no_std / reproducible release binary matrix, pass all 6 Section 2 quality gates with an adversarial release-readiness audit PASS, tick Wave 12b in docs/roadmap-waves.md, and commit locally (never git push).
```

### 8.2 Unattended Multi-Wave AFK Runbook & Orchestrator Prompts (6–10h Windows)

Use a single `/goal` **Orchestrator** rather than staggered cron/timer jobs for sequential roadmap waves. Staggered cron jobs risk concurrent writes on the same git working tree if an earlier wave takes longer than expected; a single `/goal` Orchestrator preserves strict sequential commit order on `master` while avoiding context rot (without manual `/compact`) by delegating each wave to a fresh `self` subagent (`Workspace: "inherit"`) and each oversight review to fresh read-only `research` audit panel subagents.

#### Pre-AFK Checklist (Verify Before Stepping Away)
1. **Antigravity Settings**: Set project Tool Execution Policy so `nix develop`, `cargo`, `git`, and shell read/build checks proceed unattended; set Artifact Review Mode to `always-proceed`; enable App Settings **Keep computer awake** / **Run in background**.
2. **Clean Starting Tree**: Confirm `git status` is clean on `master` before pasting the prompt.
3. **Hard Autonomy Boundaries Built Into Both Prompts**:
   - **Orchestrator-owned gates and commits**: Workers never commit directly. After every worker handoff, the Orchestrator independently executes all 6 Section 2 CLI gates via `nix develop --command ...`, launches fresh read-only `research` audit panel(s) on `git diff` / `base_sha..HEAD`, loops fixes with bounded retries (max 4 rounds per stage), and only then ticks the completed wave and makes a local commit (`git commit --no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"`).
   - **Never cross human gates unattended**: Never run `git push`, never run live `cargo publish`, never implement Wave 11 opt-in features (`|` or-patterns, typed sequence combinators, `Never` effects) without user sign-off, and never declare `Edition 2026` frozen or cut an RC tag.
   - **Never weaken invariants**: Never suppress Clippy lints, delete failing tests, add external deps, add `unsafe`, break `#![no_std]`, or introduce natural-language exclamation marks to pass a gate. If any stage fails to reach `VERDICT: PASS (0C/0H/0M/0L)` within 4 audit rounds, halt cleanly, leave `master` at the last verified green commit, and record the exact blocker in the briefing log.

#### Prompt AFK-A (Recommended for 10h AFK) — Full Unattended Pre-Freeze Pipeline (`Wave 8b -> Wave 9b -> Wave 11 Prep Dossier -> Wave 12a -> Wave 12b-Preflight`)

Executes all safe, non-blocking pre-freeze waves sequentially (~6.5–9.5h total), stopping cleanly right before the human Wave 11 `/grill-me` opt-in and Wave 12b `Edition 2026` freeze sign-off. Note: if you later opt into `|` or-patterns in Wave 11, updating the drafted `docs/formal-core-spec.md` and `docs/coming-from-rust.md` is a small follow-up edit.

```text
/goal Act as a thin, strict Multi-Wave AFK Release Orchestrator for a 10-hour unattended run on KikkoScript. Read docs/roadmap-waves.md (Sections 1, 2, 5, 6, 7, and 8.2), TODO.md, and docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md.

OPERATING ARCHITECTURE (CONTEXT HYGIENE & INDEPENDENT OVERSIGHT):
- Stay lightweight as Orchestrator: do NOT do bulk coding inline. For each stage below, invoke a fresh `self` subagent (`Workspace: "inherit"`) as the Stage Worker with a crisp scope and explicit instruction NOT to run `git commit` or `git push`.
- After the Stage Worker finishes, YOU (Orchestrator) independently run all 6 Section 2 quality gates via `nix develop --command ...` (clippy -D warnings + cargo check --benches; cargo test --workspace including doctests::invariant_no_exclamation_marks_in_docs_or_code_comments; pure no_std lib tests on kikkoscript-common and kikkoscript; kk fmt --check across all 19 stdlib .kk files and all examples/*.kk).
- Once gates are green, spawn fresh, independent read-only `research` Audit Panel subagents (never reuse an earlier round's panel; give each panel the exact git diff/commit range and standing invariants). Require structured severity-tagged verdicts (`VERDICT: PASS (0C/0H/0M/0L)` or `VERDICT: FAIL (...)`).
- If ANY finding (Critical, High, Medium, or Low) is reported, send targeted fix instructions to the Stage Worker (or spawn a fresh Remediation `self` worker), re-run all 6 gates yourself, and spawn a fresh Round N+1 `research` panel. Cap at 4 audit-fix rounds per stage.
- Once ALL required panels return `VERDICT: PASS (0C/0H/0M/0L)` and all 6 gates pass simultaneously, YOU tick only the completed checkboxes in docs/roadmap-waves.md, re-verify `invariant_no_exclamation_marks_in_docs_or_code_comments`, and make one clean local commit with `git commit --no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"`.

HARD SAFETY GUARDRAILS:
- NEVER run `git push`, `cargo publish` (live), `git reset --hard` past committed work, or tag releases.
- NEVER weaken tests, suppress Clippy warnings, add external runtime/build/proc-macro deps, introduce `unsafe`, break `#![no_std]` + `alloc`, or write natural-language exclamation marks in docs, comments, logs, or commit messages.
- NEVER implement Wave 11 opt-in features or declare Edition 2026 frozen.
- CIRCUIT BREAKER: If any stage fails to achieve all 6 gates + dual/panel PASS within 4 rounds, STOP advancing, revert only broken uncommitted work (never discard prior green stage commits) or preserve exact diagnostics in `docs/logs/2026-12-20-afk-overnight-briefing.md`, and halt cleanly.

EXECUTE THESE 5 STAGES SEQUENTIALLY:

STAGE 1 — Wave 8b (Post-DWIM Editor Grammars, LSP, `kk doc`, `kk fmt` & Docs Lockstep):
- Worker scope: Complete every Wave 8b item in docs/roadmap-waves.md: sync editors/tree-sitter-kikkoscript/grammar.js (verify with `tree-sitter generate`/`parse` if installed, otherwise JS syntax + corpus audit) and editors/vscode/syntaxes/kikkoscript.tmLanguage.json for all Milestones 10a-10c syntax/stdlib additions; verify and add regression tests for `kk lsp` and `kk doc` on HasFields (`has .field`), nominal records, struct-variant ADTs, `actions Name for Grammar`, tuple `.0` projections, and zero `<name>#mh` macro helper leaks; format `crates/kikkoscript/src/std_grammar.kk` so all 19 stdlib and 7 example files pass `kk fmt --check`; refresh `docs/stability.md`, `docs/reference.md`, `docs/embedding-rust.md`, `ARCHITECTURE.md`, and `docs/benchmarks.md`.
- Oversight Panel (fresh `research`): Wave 8b Lockstep & Docs Accuracy Auditor (verify every doc claim, opcode count, struct size, grammar rule, LSP behavior, and zero-exclamation-mark compliance against actual source code).
- Commit Wave 8b locally and tick Wave 8b checkboxes.

STAGE 2 — Wave 9b (Post-DWIM Fuzz Corpus Refresh, Extended 10-Target Soak & Dual Adversarial Re-Audit):
- Worker scope: Complete every Wave 9b item in docs/roadmap-waves.md: add curated Milestones 10a-10c seeds across all 10 `fuzz/fuzz_targets/` corpora (Unicode 17.0 UAX #15 + `:i`/`CaseFolding`, `CompiledGrammar`/`IncrementalHighlighter`, `actions` blocks, nominal `record` + `HasFields` + untagged-record union guard, `EnterDeferScope`/`ExitDeferScope`, `IsRecord`, `TakeCap`, `KkBytes` slicing/compaction, `KkStr` `is_flat_ascii` + `\r\n`, relaxed `uncurry_sst`, private `<name>#mh` helpers); update offline CI mirror tests (`fuzz_smoke`, `wave9_differential_oracles`, `wave9_lsp_fuzz`); run a substantial multi-threaded native release soak (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, compiling verbatim `fuzz/fuzz_targets/*.rs` sources as in Wave 9) targeting >= 1.5e8 cumulative clean executions across all 10 targets (fixing every crash/panic/oracle mismatch with permanent regression tests); write `docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`.
- Oversight Panels (2 fresh independent `research` panels in parallel):
  1. Security & Infrastructure Re-Audit Panel scoped to `6172387..HEAD` (bytecode verifier for `TakeCap`/`EnterDeferScope`/`ExitDeferScope`/`IsRecord`/`TAG_REGEX`, `CompiledGrammar`/`IncrementalHighlighter` memory/step budgets & `no_std`, Unicode 17.0 UAX #15 / `CaseFolding` DoS & accounting, `KkBytes` retention/aliasing/identity, `TakeField`/`TakeCap` soundness, 3-way `ParSafetyCheck`, `kk lsp` & CLI confinement).
  2. Rust FOSS Critic & Language Soundness Re-Audit Panel scoped to `6172387..HEAD` (`HasFields` + nominal `record` + untagged-record union guard soundness, `uncurry_sst` + `TailCallSelfN` soundness, `no_std`/MSRV 1.82/zero-dep/facade hygiene, Wave 8b lockstep & test quality).
- Loop until BOTH panels independently return `VERDICT: PASS (0C/0H/0M/0L)`. Record full round history and final soak counts in the Wave 9b log, tick Wave 9b checkboxes, and commit locally.

STAGE 3 — Wave 11 Prep (Read-Only Design & Tradeoff Dossier — NO Feature Implementation):
- Do NOT edit compiler/stdlib code for Wave 11 and do NOT tick Wave 11 checkboxes.
- Spawn 2 fresh independent `research` panelists in parallel (1. PL Type-Theorist & Compiler Architect; 2. Pragmatic Rustacean & KikkoScript Maintainer) to inspect the exact codebase for the 3 pre-v1.0 Wave 11 candidates (`|` or-patterns, pure-.kk Shen-defcc-style typed sequence/`[Token-Tree]`/`Bytes` parser combinators, polymorphic aborting `Never` custom effects) and produce a concise, code-grounded decision dossier at `docs/logs/2026-12-20-wave11-opt-in-dossier.md` (exact files, estimated LOC, parser/hoist/unify/exhaust/compiler/Formal-Spec interactions, syntax edge cases, and clear opt-in vs. defer recommendations). Commit this dossier locally after verifying `invariant_no_exclamation_marks_in_docs_or_code_comments`.

STAGE 4 — Wave 12a (Pre-`v1.0` Formal Core Specification & `docs/coming-from-rust.md`):
- Worker scope: Author a concise 10-15 page normative Formal Core Specification (`docs/formal-core-spec.md`) grounded directly in the post-Wave-9b compiler and VM (operational evaluation semantics, Gentzen-style Hybrid B + `HasFields` + Castagna + Koka effect-row typing judgments, and the normative portable Core `.kkb` ISA) plus `docs/coming-from-rust.md` covering every item in TODO.md line 99 with live verified doctests wired into the doc test harness. If formalization uncovers an unambiguous soundness/spec bug, fix it with regression tests; if it uncovers an ambiguous design choice, document it clearly as an Open Pre-Freeze Question instead of guessing.
- Oversight Panels (2 fresh independent `research` panels in parallel):
  1. Formal Methods & Type-Soundness Verifier (cross-check every judgment, operational step, and `.kkb` Core opcode in `docs/formal-core-spec.md` against `crates/kikkoscript/src/` and `crates/kikkoscript-common/src/`).
  2. Rustacean Skeptic & Onboarding Auditor (audit `docs/coming-from-rust.md` for technical precision, misleading Rust analogies, missing caveats, and live doctest verification).
- Loop until BOTH panels return `VERDICT: PASS (0C/0H/0M/0L)` and all 6 gates pass. Tick Wave 12a checkboxes and commit locally.

STAGE 5 — Wave 12b-Preflight (Non-Freezing Release Engineering Dry-Run) & Morning Briefing:
- Do NOT declare `Edition 2026` frozen, do NOT tag an RC, and do NOT tick Wave 12b complete.
- Worker scope: Run packaging checks (`cargo package --list` and `cargo publish --dry-run`, noting `--no-verify` only where unpublished sibling workspace crates block crates.io lookup) across `kikkoscript-derive`, `kikkoscript-common`, `kikkoscript`, and `kikkoscript-cli`; fix any real manifest/README/license/include-list packaging blockers; audit `.github/workflows/ci.yml` and `flake.nix` against MSRV 1.82, `wasm32-unknown-unknown --no-default-features`, cross-platform CI matrix, and reproducible release binary flags (fixing clear CI/packaging omissions if safe and verified).
- Oversight Panel (fresh `research`): Release Engineering & Packaging Auditor verifying clean dry-run results, zero accidental freeze/version-bump changes, and all 6 gates.
- Commit any verified preflight fixes locally.
- FINAL DELIVERABLE: Write a concise `docs/logs/2026-12-20-afk-overnight-briefing.md` (and commit it locally) containing: exact commit list (`SHA` + title), final workspace test counts, Wave 9b fuzz soak table, summary of every audit panel verdict and remediated finding, Wave 12b preflight findings, and the short prioritized Decision Checklist awaiting my review (Wave 11 `/grill-me` opt-ins + Wave 12b `Edition 2026` freeze sign-off).
```

#### Prompt AFK-B (Conservative 4–6h AFK) — Group B Cycle 2 Lockstep, Deep Fuzz Soak & Wave 11 Dossier Only

Use this if you want Group C (`Wave 12a` Formal Core Spec & `docs/coming-from-rust.md`) to wait until after your interactive Wave 11 `/grill-me` decision, while using the extra AFK compute time for a deeper `>= 3e8` 10-target release fuzz soak.

```text
/goal Act as a thin, strict Multi-Wave AFK Release Orchestrator for a conservative Group B Cycle 2 unattended run on KikkoScript. Read docs/roadmap-waves.md (Sections 1, 2, 5, 6, 7, and 8.2), TODO.md, and docs/logs/2026-12-18-wave9-fuzzing-and-reaudit.md.

OPERATING ARCHITECTURE:
- Delegate each stage's edits to a fresh `self` subagent (`Workspace: "inherit"`) that must NOT commit or push.
- Independently verify all 6 Section 2 gates via `nix develop --command ...` yourself after every worker pass.
- Spawn fresh read-only `research` Audit Panel subagents (never reusing prior rounds) requiring `VERDICT: PASS (0C/0H/0M/0L)` (capped at 4 audit-fix rounds per stage; halt cleanly and log blockers if exceeded).
- Commit each verified stage locally with `git commit --no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"`. Never run `git push`, never implement Wave 11 features, never touch Wave 12a/12b, never weaken lints/tests/invariants, and never use natural-language exclamation marks.

EXECUTE THESE 3 STAGES SEQUENTIALLY:
1. STAGE 1 — Wave 8b (Post-DWIM Editor Grammars, `kk lsp`, `kk doc`, `kk fmt --check` on `std_grammar.kk`, and docs lockstep across `docs/stability.md`, `docs/reference.md`, `docs/embedding-rust.md`, `ARCHITECTURE.md`, and `docs/benchmarks.md`), audited by a fresh `research` Lockstep & Docs Accuracy Panel until `PASS`, then ticked and committed locally.
2. STAGE 2 — Wave 9b (Post-DWIM 10-target fuzz corpus refresh for Milestones 10a-10c, offline CI mirror updates, extended multi-threaded release soak targeting >= 3e8 cumulative clean executions across all 10 targets compiling verbatim `fuzz/fuzz_targets/*.rs` sources, and parallel fresh Security & Infrastructure + Rust FOSS Critic re-audit panels scoped to `6172387..HEAD` looped until both independently return `VERDICT: PASS (0C/0H/0M/0L)`), logged under `docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`, ticked, and committed locally.
3. STAGE 3 — Read-only Wave 11 Design & Tradeoff Dossier (2 independent `research` panelists: PL Type-Theorist + Pragmatic Maintainer) saved to `docs/logs/2026-12-20-wave11-opt-in-dossier.md` plus a concise Morning Briefing at `docs/logs/2026-12-20-afk-overnight-briefing.md` summarizing commits, fuzz counts, audit verdicts, and open `/grill-me` decisions, committed locally.
```
