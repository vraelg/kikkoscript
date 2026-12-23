# KikkoScript Master Looping Wave Roadmap

> Authoritative wave-by-wave execution checklist, locked design decisions,
> standing invariants, and `/compact`-driven development loop protocol for
> KikkoScript (`kk`, `kikkoscript`, `kikkoscript-common`, `kikkoscript-derive`).
>
> **Status Snapshot (refreshed after Wave 11a.1 completion)**:
> - **Group A (Waves 1–6)**: **Complete** (`234c6a0`, `476ccf1`, `a26f63b`, `5fc908c`, `a6fafec`, `136306d`, plus follow-ups `4e4f897` and `4934868`).
> - **Group B — Cycle 1 (Waves 7–10)**: **Complete** (Wave 7 `059297e`: downstream dogfooding & FFI friction; Wave 8 `058d61f`: 35-case buggy-script diagnostic pass, deferred `BinOp::SmartMatch` (`~~`), `kk lsp`, `kk doc`, editor grammar lockstep; Wave 9 `b44b882`: 10 fuzz targets with 92 curated seeds, 4 differential oracles, 302.4M+ soak executions, dual adversarial `PASS`; Wave 10 `85c14dd`: flamegraph- and `vm_bench.rs`-driven optimization delivering 1.13x–18.7x speedups, cross-construct Vaporization O(N^2) -> O(N), 402x smaller self-contained `.kkb`, and Round 2 adversarial `PASS`).
> - **Post-Wave-10 Hardening & Ergonomics Milestones (10a–10c, 36 commits `6172387`..`8703483`)**: **Complete**
>   - **10a (`6172387`..`612fd98`)**: Helix grammar readiness (`CompiledGrammar`, `#![no_std]` `IncrementalHighlighter`, zero-alloc `HighlightSpan`, `SliceContext`, ratchet-aware O(1)-stack backtracking) and Raku S05 parity (named `($param)` rule headers, static positional capture slots / NQP backrefs, `regex-compile`/`regex-match-at`/`regex-match-from`, Unicode 17.0 `CaseFolding.txt` C+F, `regex-replace-with`, `std.fmt.transfer-case`).
>   - **10b (`c204abd`..`67b6d99`)**: Normative portable Core `.kkb` ISA separated from load-time VM superinstructions, typed heterogeneous `actions Name for Grammar` blocks + `..Base` grammar spread, Elixir-style grapheme-first strings + zero-dep Unicode 17.0 UAX #15 normalization & NFC-canonical regex defaults, struct-variant ADT braces + O(1) `FieldAt` patterns, and 4-tier `;` comment convention.
>   - **10c (`fdfeabb`, `bf7266e`..`8703483`)**: 5-batch Rustacean DWIM & Principle-of-Least-Surprise remediation sweep covering core evaluation/visibility (`bf7266e`), nominal `record` + unified `HasFields` (`dc54d7c`), syntax/macros/diagnostics (`14f89fc`), numerics/strings/stdlib/`std.par` (`6737302`), and O(1) `list-get`/`nth`, cached `is_flat_ascii` on 16B `KkStr`, zero-copy 16B `KkBytes`, multi-field `TakeField`, guarded `Opcode::TakeCap`, O(N) `std.path.normalize`, and irrefutable `Tuple`/`Record` `uncurry_sst` (`8703483`).
> - **Group B — Cycle 2 (Waves 8b & 9b)**: **Complete** (Wave 8b `fd9c20c`: post-DWIM lockstep across `editors/`, `kk lsp`, `kk doc`, `kk fmt --check` 26/26, and `docs/stability.md` / `ARCHITECTURE.md` / `docs/benchmarks.md`; Wave 11 design dossier `fadd684`; Wave 9b: 166 curated seeds across all 10 targets, `1,040,551,702` clean release soak executions with `0` crashes, `251` audit fixes + `6` soak fixes, and dual independent Round 24 `VERDICT: PASS (0C/0H/0M/0L)` logged in `docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`).
> - **Active Frontier — Group C (Gate 11a-0, Wave 11a & Wave 11a.1 Complete; Active Next: Wave 11b, Wave 12)**:
>   1. **Gate 11a-0 — Read-Only Generic Type Syntax Panel, Congruency Dossier, Holm-Tarver-Wall Panel & Core Bloat Audit**: **Complete & Signed Off** (`6cae98d`, `docs/logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md`): locked **`(C2) Box[a]` + `List[a]`** with **mandatory `for`** in `impl` (`impl Into for [List[a], Set[a]]`), **Full Holm** minimalism (keeping inline `:: Type` and `_` wildcards 100% allowed; skipping `?.`, `xs.[i]`, and `parse@[T]` while keeping their slots reserved), **Option I** pure `do ... [else ...] end` for `if`/`if-let`/`when-match` (retiring `then`), **Option A** retiring all constructorless `opaque type` aliases & contracts (zero migration hints), and the `-7.6k..-9.8k` prod LOC targeted cleanup plan across Waves 11a + 11b.
>   2. **Wave 11a — `unify/` Prep Hygiene, `(C2)` & `do...end` Syntax Overhaul, Full Holm & Pre-Freeze Language Polish**: **Complete** (`2879c7e`..`8f77e2d`; zero `.kkb` opcode changes): Pass 1 prep hygiene (`2879c7e`, `-2,884` prod LOC across `unify/walk.rs`, `unify/cost.rs`, 3 intra-file twins, and deletion of all 8 legacy migration shims); Pass 2 clean-break overhaul (`5eb24b1` Option A `-1,423` prod LOC, `db92b1b` `(C2) Box[a]` + `List[a]` + mandatory `for`, `3c5763e` Option I `do ... [else ...] end` retiring `then`, `3fec795` Full Holm `list-get` congruency + 7 parser / 4 Tree-sitter collision audit fixes + REPL `f :: T` buffering + LSP `"typeParameter"` + `std.io.exit` `Int` + R22–R23 polish notes, `6f8afc3` deferred `TupleIndexConstraint` + Option 2 Pattern `|` or-patterns with 0 new `.kkb` opcodes); 18-round delta-scoped Security & Rust Critic audit culminating in dual independent Round 18 **`VERDICT: PASS (0C/0H)`** (`Panel A: PASS 0C/0H/1M/1L`, `Panel B: PASS 0C/0H/0M/0L` at `9eef0a2`); and Pass 3 read-only 8-panelist Full-Holm review (`8f77e2d`, `docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`) signing off 8/8 on surface-syntax congruency.
>   3. **Wave 11a.1 — Pre-Freeze Full-Holm Formatter, Stdlib, Style & Macro Polish**: **Complete** (`b2e668d`..`bac2929`; zero surface syntax or `.kkb` opcode changes): fixed `format.rs::should_continuation_indent` nested-ADT `|` dedent & binary infix continuation alignment + `session.rs::is_balanced_input` `do`/`end` punning alignment (`T1.1`); upgraded `ListSlice` to a 16-byte dual-ended representation with retention compaction and pre-charged budgets, added O(1) `list-slice` / FBIP `list-set` / `list-last` / `list-get-or` / `list-update`, and retired duplicate `prelude.kk::map-map` (`T1.2`); widened `std.json.get-in` to tail-recursive `List[String | Int] -> Json -> Option[Json]` (`T1.3`); dogfooded `|?>`/`.0`/`.1`/`|` across all 26 `.kk` files + `examples/rust-adapter`, annotated remaining public exports in `std_supervisor`/`std_stream`/`std_grammar`/`std_map`/`std_concurrency`, codified canonical idioms in `docs/style-guide.md`, and fixed stale `{ ... | r }` / redundant list docstrings (`T1.4`); aligned `Spanned-Token`/`Token-Node` with zero-clone `expand.rs::SpanTableEntry` & private `__*` open-unit macro helpers deduplicating `prelude.kk::{if-let, when-match, when-pipe, some-pipe}` (`T1.5`); retired 11 `std_path.kk` twins, 13 `std_grammar.kk` twins, and 3 prelude compat shims in lockstep (`T1.6`); closed Wave 11a `R18-A-M1`/`R18-A-L1` in `narrow.rs`; passed Phase B reflection/optimization (`3f860fd`) and dual independent Round 2 **`VERDICT: PASS (0C/0H/0M/0L)`** (`bac2929`).
>   4. **Wave 11b (Primary Active Next) — Hybrid LTM-DFA + PEG Grammar Bytecode VM (`kikkoscript-common/src/regex/`)**: Two-stage internal regex/grammar VM cutover following the Rakudo/NQP strategy from `kikkoscript-helix-work` (Phase 1: flat arena IR + ~25-opcode LPeg-style heap-stack VM eliminating `MAX_CPS_DEPTH = 256` with zero-overhead `const TRACE: bool` for `kk debug-grammar`, ~4–8x speedup; Phase 2: declarative-prefix LTM byte-transition DFA tables with strict state/byte caps, ~8–15x speedup for Helix `IncrementalHighlighter`), differentially verified against the old recursive `Matcher` across a >= 5e7 soak, then retiring the old ~8.1k LOC `matcher/` (`-4.2k..-5.7k` net prod LOC) and keeping DFA-on vs. DFA-off as the permanent fuzz oracle (zero `.kkb` v2 wire-format changes).
>   5. **Wave 12 — `Edition 2026` Freeze & Release Engineering**: Grammar/prelude/`.kkb` v2/FFI freeze, `cargo publish --dry-run`, cross-platform/MSRV/WASM CI matrix, signed reproducible binaries, RC soak, and `v1.0.0` GA. *(Formal Core Specification and `docs/coming-from-rust.md` are deferred out of near-term waves; Candidate B and Candidate C remain deferred post-`v1.0` / `v1.1`.)*
> - **Workspace Baseline (verified at Wave 11a.1 completion `bac2929`)**: 4 zero-dep crates (`#![forbid(unsafe_code)]`, `#![no_std]` + `alloc` on `kikkoscript-common` and `kikkoscript`) plus standalone `examples/rust-adapter/` public-facade fixture (`2` tests), 0 Clippy warnings (`-D warnings`), `cargo check --benches -p kikkoscript` clean, 723 passing workspace tests (434 core integration + 112 core unit + 36 CLI integration + 62 CLI unit + 70 common unit + 7 derive + 2 doc-tests, plus 68 common `no_std` and 100 core `no_std` unit tests), 179 curated fuzz seeds across 10 targets, 26/26 `.kk` files (`prelude.kk`, 18 `std_*.kk`, 7 `examples/*.kk`) `kk fmt --check` clean, and 37/37 `.kk` files (26 repo + 5 Wave 11a + 6 Wave 11a.1 fuzz seeds) `tree-sitter parse -q` clean.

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
   - Keep Elixir-style `if`/`do`/`else`/`end` (and `if-let`/`when-match` `do ... [else ...] end`), block phasers (`on-effect`, `on-raise`, `on-warn`, `on-restart`), multi-clause function equations, `/regex/` literals (Raku S05 semantics), `grammar Name do ... end`, `actions Name for Grammar do ... end`, `~~` (`Accepts`), and Clojure `#{a, b, c}` callable sets.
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

### Convergent Audit Contract (Lessons Learned From Wave 9b)
Wave 9b converged cleanly to dual `VERDICT: PASS (0C/0H/0M/0L)` (`251` fixes, `1.04B` clean soak executions), but took 24 rounds because early rounds lacked a delta fence and used brittle line-number citations in a living log. Every future wave loops until clean while obeying four convergence rules:
1. **Strict Delta Scoping (`base_sha..HEAD`)**: Audit panels after Round 1 inspect ONLY the wave's diff (`git diff <wave_base>`) and its direct interactions. Pre-existing issues discovered outside the wave's diff are recorded under `TODO.md`, never allowed to expand the wave's termination surface.
2. **Loop Until Clean `0C / 0H` (No Arbitrary Round Cap)**: Keep iterating as long as `Critical` or `High` findings converge; only pause for human architectural input on genuine **oscillation** (where fix A breaks invariant B and fix B re-introduces A).
3. **Soft Local Checkpoint Every 3 Rounds (and Between Phases)**: Create a verified local checkpoint commit every 3 audit-fix rounds and between multi-phase stages (e.g., Wave 11b Phase 1 LPeg VM -> Phase 2 LTM-DFA), then continue automatically so progress never sits uncommitted.
4. **`0C / 0H` Merge Gate + Symbol-Based Log Citations**: `Critical` and `High` defects inside the wave diff always block completion; trivial `Medium` items are fixed in-pass while architectural/minor `Medium`/`Low` deferrals go to `TODO.md`. Audit logs cite **module + symbol names** (never brittle line numbers across historical sections) so documentation drift cannot trigger fresh audit rounds.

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

## 6. Group B — Cycle 2: Post-DWIM Lockstep & Verification Pass (Complete)

Because 36 commits (`6172387..8703483`) landed major syntax, type-system, bytecode, Unicode, and runtime changes after Cycle 1, Cycle 2 completed a full lockstep and verification pass ahead of `Edition 2026`.

### Wave 8b — Post-DWIM Editor Grammars, `kk lsp`, `kk doc`, `kk fmt` & Docs Lockstep (`fd9c20c`)
- [x] **Editor grammars (`editors/tree-sitter-kikkoscript/` & `editors/vscode/`)**:
  - Sync `grammar.js` (re-verified via `tree-sitter generate` + `tree-sitter parse` corpus) and `kikkoscript.tmLanguage.json` for everything landed since `b25fbe3`: `record` / `opaque record` / struct-variant ADT braces, `r has { field :: T }` constraint syntax, `t.0` / `.0` tuple projections, `1_000_000` numeric underscores, `[a, ..]` unnamed rest, `impl` equation syntax, `end`/`do` punning, and full prelude/builtin/condition vocabulary (`list-get`, `div-euclid`, `rem-euclid`, `is-nan`, `is-inf`, `is-finite`, `str-byte-slice-opt`, `result-or`, `ok-or`, `map-err`, `:std/invalid-utf8-boundary`, `:std/race-empty`, `:std/supervisor-intensity-exceeded`).
- [x] **`kk lsp`, `kk doc` & `kk fmt --check` verification**:
  - Verified LSP hover/completion/semantic-tokens/rename and `kk doc` on `HasFields`, nominal `record`s, struct-variant ADTs, `actions Name for Grammar`, tuple `.0` projections, `std.*` top-level effects, and private `<name>#mh` macro helpers (zero `<name>#mh` / sibling-private leaks, covered by 9 permanent tests in `crates/kikkoscript-cli/tests/integration/wave8b_lsp_doc_lockstep.rs`).
  - Formatted `crates/kikkoscript/src/std_grammar.kk` and verified `kk fmt --check` is 100% green across all 19 stdlib `.kk` files and all 7 `examples/*.kk` (26/26).
  - Refreshed `docs/stability.md`, `docs/reference.md`, `docs/embedding-rust.md`, `ARCHITECTURE.md`, and `docs/benchmarks.md` (with live measured `vm_bench` baselines) and passed independent adversarial verification (`VERDICT: PASS (0C/0H/0M/0L)`).

### Wave 9b — Post-DWIM Fuzz Corpus Refresh, Differential Soak & Adversarial Re-Audit (`074d9d4`, `32a357d`, `1414365`)
- [x] **Fuzz corpus refresh & differential soak across all 10 `fuzz/fuzz_targets/`**:
  - Refreshed curated seeds from `92` to `166` (`+74`) covering Milestones 10a–10c (Unicode 17.0 UAX #15 + `:i`/`CaseFolding`, `actions Name for Grammar`, nominal `record` + `HasFields` + untagged-record union guard, `EnterDeferScope`/`ExitDeferScope`, `IsRecord`, `TakeCap`, `KkBytes` slices, `KkStr` `is_flat_ascii` + `\r\n`, relaxed `uncurry_sst`, and private `<name>#mh` macro helpers), with `166/166` seeds replayed in offline PR CI.
  - Completed `1,040,551,702` cumulative clean native release soak executions across all 10 verbatim fuzz targets (`0` crashes, `3,688.83s`) and fixed all 6 post-Wave-10 soak bugs with permanent deterministic regression tests.
- [x] **Targeted Independent Security & Rust Critic Re-Audit of `6172387..HEAD`**:
  - Resolved `251` cumulative Wave 9b findings across Rounds 1–23 with permanent regression tests, verified all 6 Section 2 gates green (`612` workspace tests, `62` common `no_std`, `58` core `no_std`, `0` Clippy warnings, `26/26` `kk fmt --check`), and achieved independent dual Round 24 **`VERDICT: PASS (0C/0H/0M/0L)`** from both Security & Infrastructure and Rust FOSS Critic panels (`docs/logs/2026-12-20-wave9b-post-dwim-fuzz-and-reaudit.md`).

---

## 7. Group C — Dark-Corner Polish, Hybrid Grammar VM & Release Engineering (Active Next)

### Gate 11a-0 — Read-Only Generic Type Syntax Panel, Congruency Dossier, Holm-Tarver-Wall Panel & Core Bloat Audit (`6cae98d`, Signed Off)
- [x] **Syntax Congruency, Multi-Tradition Panel, Holm-Tarver-Wall Panel & Core Bloat Audit** ([`docs/logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md`](./logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md)):
  - Completed exact 18-surface lexer/reader/parser/formatter/Tree-sitter collision matrix and parlay analysis across `Box a`, `Box<a>`, and `Box[a]`, plus 9-designer panel and followup 8-panelist Holm-Tarver-Wall & 60s–70s Legends panel: signed off on **`(C2) Box[a]` + `List[a]`** with **mandatory `for`** in `impl`, **Full Holm** minimalism (inline `:: Type` and `_` wildcards preserved; `?.`, `xs.[i]`, and `parse@[T]` skipped with reserved slots intact), **Option I** pure `do ... [else ...] end` for `if`/`if-let`/`when-match` (retiring `then`), and **Option A** retiring all constructorless `opaque type` aliases & contracts (zero migration hints).
  - Completed empirical Core Bloat Audit (`184,961` prod `.rs` LOC; VM/parser/formatter/inspect lean; `compiler/unify/` grew `+23,276` LOC in Wave 9b to `47,814` LOC), approving `-7,564 to -9,814` prod LOC recovery across Wave 11a Pass 1 Prep Hygiene + Wave 11b `matcher/` retirement without a standalone simplification wave.

### Wave 11a — `unify/` Prep Hygiene, `(C2)` & `do...end` Syntax Overhaul, Full Holm & Pre-Freeze Language Polish (`2879c7e`..`8f77e2d`, Complete)
- [x] **Pass 1 — Prep Hygiene Commit (`compiler/unify/` Deduplication & Legacy Shim Deletion, `2879c7e`, `-2,884` prod LOC)**:
  - Unify 13 copy-pasted `Ty` DAG predicate walkers across `traits.rs`, `unify/mod.rs`, `hybrid/`, and `infer.rs` into `compiler/unify/walk.rs` (`-1,000 to -1,200` LOC).
  - Merge 3 intra-file `unify/` twins (`resolve_ty_bounded_inner`/`resolve_ty_export_inner`, `validate_nominal_type_expr_closed`/`validate_nominal_portable_type_expr_closed` + delete dead `bound_local`, `occurs_and_adjust_ty_inner`/`occurs_row_in_ty_inner`) (`-850 to -900` LOC).
  - Unify 5 duplicated cost/budget surfaces (`ty_instantiate_cost_capped`, `ty_export_cost_capped`, `decls.rs` vs. `interface_bridge.rs` portable cost twins, 3 `str` cost helpers) into `compiler/unify/cost.rs` (`-550 to -650` LOC).
  - Delete all 8 legacy migration-hint error shims (`True`/`False` x5, backticks, legacy `/` effect rows, legacy `can {}`; `-64` LOC — KK has no external users).
- [x] **Pass 2 — Core Syntax Overhaul (`(C2) Box[a]` + `List[a]`, `do...else...end`, Explicit `opaque type`) & Full Holm Congruency (`5eb24b1`, `db92b1b`, `3c5763e`, `3fec795`)**:
  - **Adopt `(C2) Box[a]` + `List[a]` with mandatory `for` in `impl`** (clean break, zero migration hints):
    - Switch all generic declarations, type applications, trait headers, and bounds to `[...]` (`Option[a]`, `Result[a, e]`, `List[a]`, `Set[a]`, `Map[k, v]`, `record Scope-Handle[sp, ...]`, `trait Into[target, source]`, `Accepts[pat, val] => ...`, `Num[a]`, `Seq[a]`, `Frac[a]`, `Mergeable[a]`).
    - Require `for` in every `impl`: `impl To-String for List[a] where To-String[a] do ... end`, `impl To-String for (a, b) ...`, `impl Into for [List[a], Set[a]] do ... end`, `impl Accepts for [a -> Bool can e, a] can e do ... end` (eliminating tuple-packing and optional-missing-`for`, removing the Tree-sitter `[$.impl_declaration, $.type_primary]` GLR conflict).
    - Update `parse/{mod,decls}.rs`, `construct/tree.rs`, `common/ty.rs`, `unify/hybrid/narrow.rs::fmt_portable`, `format.rs` (`Label [` context handling distinguishing `impl`-`where` from `type`/`record`-`where`), `inspect/` (adding `"List"` to `is_builtin_type_label` while preserving `Token-Tree::List` as `TOK_ENUM_MEMBER`), `docgen.rs`, `editors/` (`grammar.js`, `tmLanguage.json`), all 26 `.kk` files, `examples/rust-adapter`, living docs, tests, and fuzz seeds.
  - **Option I — Pure Elixir `do ... [else ...] end` for `if`, `if-let`, and `when-match` (retire `then`)**:
    - Unify `if`, `if-let`, and `when-match` onto `Delim::DoEnd`: `if cond do ... [else if cond2 do ...] [else ...] end`, `if-let pat = expr do ... [else ...] end`, `when-match pat [if guard] = expr do ... [else ...] end`, eliminating `then`, `then do ... end else do ... end`, and any whitespace-sensitive visual illusion across compiler, prelude macros, formatter, LSP, editors, stdlib, examples, docs, tests, and fuzz seeds.
  - **Option A — Retire all constructorless `opaque type` declarations** (clean break, zero migration hints): retire both `opaque type T = Base` and constructorless `opaque type T = Base where pred`, requiring explicit private constructors (`opaque type Box[a] = | Box a` or `opaque record Port = { value :: Int } where ...`, while keeping transparent `type T = Base [where ...]`), deleting `~900–1,300` prod LOC of transparent-inside unsealing & shadow-rep paths (`-1,423` net Rust prod LOC realized).
  - **Full Holm Minimalism & Stdlib Indexing Congruency Fix**: keep inline `:: Type` (`expr :: T`, `Result[Int, _]`, `x :: T = ...`, `(x :: T) -> ...`) 100% intact; do NOT add `?.`, `xs.[i]`, or `parse@[T]` (keeping their lexer/parser slots cleanly reserved); fix the `nth` / `list-get` / private `nth-opt` congruency wart by eliminating private `nth-opt` / `list-nth-opt` duplicates across `std_cli.kk`, `std_json.kk`, `std_ii.kk`, `std_supervisor.kk` in favor of pure total `Option`-returning `list-get` (and aligning `prelude.kk` `nth` cleanly).
- [x] **Pass 2 (cont.) — Dark Corners, Pattern `|` Or-Patterns & Non-Blocking Hardening (`3fec795`, `6f8afc3`, Audit Rounds 1–18 `e58c0a5`..`9eef0a2`)**:
  - Run a static **Token-Shape Collision Audit** across `crates/kikkoscript/src/compiler/parse/` and `editors/tree-sitter-kikkoscript/grammar.js`, fix standalone REPL `f :: T` line buffering in `crates/kikkoscript-cli/src/repl.rs`, and add `"typeParameter"` to `SEMANTIC_TOKEN_TYPES` in `crates/kikkoscript/src/inspect/semantic.rs`.
  - **Deferred `TupleIndexConstraint`** (~80–120 LOC in `compiler/unify/{solve.rs, infer.rs}`): enable unannotated `pairs |> map .0`, `nested |> map .0.1`, and `users |> map .coords.1` identically to `.active` / `.name`.
  - **Pattern `|` Or-Patterns (Option 2 — Same-Line, Nested & Stacked Cross-Line)**: support `| 1 | 2 -> ...`, nested `| Ev-Key (Key-Down | Key-Char "j") -> ...`, `["-h" | "--help", .._]`, and stacked cross-line `| A\n| B -> ...` in refutable positions (`match`, `handle`/`restart` payloads, parenthesized fn-clauses; forbid in `=`/`mut`/`:=`/lambdas/multi-effect heads; Rust-style `(A | B) as x`; parens required for `(x :: Int) | (x :: String)`; 0 new `.kkb` opcodes).
  - **1-line `Int` parameter annotation on `std.io.exit`** in `crates/kikkoscript/src/std_io.kk` (`exit = (code :: Int) -> Exit code`).
  - **Close the 3 non-blocking Wave 9b R22–R23 polish notes**: cap rendered hover string / total `analysis.hovers` byte budget in `inspect/hover.rs`, charge `charge_ty_str_unify_steps` on shared field labels in `hybrid/subtype.rs::{check_subtype_record_record, check_subtype_variant_variant}`, and meter `solve.rs::add_effect_tag`.
  - Leave hardened Wave 9b local-effect escape checks untouched (no expansion, no removal); completed 18-round delta-scoped Security & Rust Critic audit culminating in dual independent Round 18 `VERDICT: PASS (0C/0H)` (`Panel A: PASS 0C/0H/1M/1L`, `Panel B: PASS 0C/0H/0M/0L` at `9eef0a2`).
- [x] **Pass 3 — Followup Read-Only 8-Panelist Full-Holm Congruency & Constructive Review (`8f77e2d`)**:
  - Reconvened the exact 8 panelists (`Larry Wall`, `Nils M Holm`, `Mark Tarver`, `John McCarthy`, `Robin Milner`, `Ken Iverson`, `Niklaus Wirth`, `Guy Steele`) against the completed Wave 11a codebase (`(C2)` + `do...else...end` + Full Holm + unified stdlib lookup); 8/8 signed off on core surface syntax congruency heading into Wave 11b and `Edition 2026`, logging constructive Tier 1/Tier 2 recommendations in [`docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`](./logs/2026-12-22-wave11a-full-holm-followup-panel.md).

### Wave 11a.1 — Pre-Freeze Full-Holm Formatter, Stdlib, Style & Macro Polish (`b2e668d`..`bac2929`, Complete)
Small, strictly zero-syntax, zero-opcode pre-freeze polish bundle recommended 8/8 in [`docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`](./logs/2026-12-22-wave11a-full-holm-followup-panel.md), verified with Phase B reflection/optimization (`3f860fd`) and dual independent Round 2 **`VERDICT: PASS (0C/0H/0M/0L)`** (`bac2929`):
- [x] **T1.1 Nested-ADT Formatter Fix, Binary Continuation Alignment & REPL Punning (`format.rs`, `session.rs`)**: Gated ADT `|` continuation indentation on `TypeMode::TypeDeclBody`, added `is_continuation_lead_op` fixing `std_spec.kk::explain-str` `~` alignment, dropped redundant parens on `std_supervisor.kk::Child-Slot`, aligned `session.rs::is_balanced_input` `do`/`end` punning exemptions with `Reader`, and added permanent formatter + session unit tests and fuzz seed `22_wave11a1_nested_adts_and_binary_cont.kk`.
- [x] **T1.2 Orthogonal `List` Verbs & `prelude.kk::map-map` Retirement**: Upgraded `ListSlice` to a 16-byte dual-ended representation (`Owned` / `SliceSmall` / `SliceLarge`) with retention compaction (`>= 128` backing, `<= 1/4` ratio), iterative `Drop`, `RecGroup` backing-slice detachment, `LargeListSlice` cycle-reclamation (`ContainerKey(8, ...)`), and pre-charged budgets (`slice_alloc_cost`, `slice_from_alloc_cost`); added O(1) `list-slice`, FBIP `list-set`, and prelude `list-last`, `list-get-or`, and effect-polymorphic FBIP `list-update` (retiring O(N) `reverse` hacks in `std_cli.kk::get-opt` / `examples/kikko-fleet-tui.kk::run-headless-demo` and hand-rolled `std_supervisor.kk::list-set-at`); retired duplicate `prelude.kk::map-map` cleanly in favor of `update-vals`; added 7 curated `wave11a1` fuzz seeds.
- [x] **T1.3 Union-Typed `std.json.get-in`**: Widened `std_json.kk::get-in` to tail-recursive `List[String | Int] -> Json -> Option[Json]` handling both JSON objects and arrays with permanent integration tests.
- [x] **T1.4 Idiomatic Dogfooding, Stdlib Signatures, Style Guide & Doc Hygiene Sweep**: Adopted `|?>`, `.0`/`.1`, and `|` or-patterns across `prelude.kk`, `std_*.kk`, `examples/*.kk`, and `examples/rust-adapter/src/lib.rs`; added standalone `::` signatures across `std_supervisor.kk`, `std_stream.kk`, `std_grammar.kk`, `std_map.kk` (annotated selectors + `deep-merge`, keeping the 6 compiler-peeled path wrappers unannotated matching `prelude.kk`), and `std_concurrency.kk` (using private `Coop-Scope`); codified canonical idioms in `docs/style-guide.md`; fixed stale `{ ... | r }` docstrings and redundant `` `List[...]` list `` phrasing.
- [x] **T1.5 Macro Helper Deduplication & `Token-Tree` Contract Alignment**: Filtered private `__*` open-unit helper macros and submodules from `Expander::finish_scoped_block` and `inspect::symbols::extract_raw_macro_symbols`; reconciled `expand.rs::encode_spanned_tree` via zero-clone `SpanTableEntry<'a>` + `Data::record_from_pairs` emitting exact 2-field `{ item, span }` records and spacing-sensitive `Op*` variants; declared `Spanned-Token` / `Token-Node` in `prelude.kk` and deduplicated `if-let`/`when-match`/`when-pipe`/`some-pipe` (`-103` net LOC in `prelude.kk`, matching all four `Op*` variants).
- [x] **T1.6 Pre-Freeze Single-Canonical-Vocabulary Alias Retirement & R18 Cleanup**: Retired 11 `std_path.kk` `path-*` twins, 13 `std_grammar.kk` long twins, and 3 prelude compat shims (`map-select-keys`, `str-grapheme-len`, `str-grapheme-slice`) across code, `docs/`, `editors/`, and tests in lockstep; closed Wave 11a Round 18 residual items `R18-A-M1` (plus `R1-A-M1` iterative metered `has_unconditional_wildcard_metered`) and `R18-A-L1` in `compiler/unify/hybrid/narrow.rs`.

- [ ] **Explicitly Deferred Out of Near-Term Waves / Post-`v1.0` (do not pull in unless explicitly unlocked)**:
  - Formal Core Language Specification (`docs/formal-core-spec.md`) and mechanized soundness proof.
  - Rustacean Onboarding Guide (`docs/coming-from-rust.md`).
  - Candidate B: Pure-`.kk` `[Token-Tree]` / `Bytes` parser combinators (external `umibudo` package post-`v1.0`).
  - Candidate C: Aborting / typed custom effects (`effect Name :: Arg -> Never` / `Arg -> Ret`, `v1.1`).
  - Arbitrary-precision `BigInt` + `BigRat` numeric tower extension (must upgrade `Rat` from `i128/u128` alongside `BigInt`).
  - Rank-2 scoped effect lifetimes (first-class lexically scoped effect capabilities).
  - Typed-AST macro introspection.
  - Optional remaining Stage-3 dogfooding experiments: XitDB slice (Exp #1), HTTP recipe scraper (Exp #7).
  - Optional separate standalone minimal ~14k LOC Passerine fork (`Sparrow`, gated by CI LOC/AST/opcode caps).

### Wave 11b — Hybrid LTM-DFA + PEG Grammar Bytecode VM (`kikkoscript-common/src/regex/`) (Locked via `/grill-me`: Two-Stage Cutover)
Internal two-stage replacement of the ~8.1k LOC recursive Rust-closure CPS matcher (`kikkoscript-common/src/regex/matcher/`) following the Rakudo/NQP strategy from `kikkoscript-helix-work`. Zero `.kkb` v2 wire-format changes (continue serializing `RxNode` and compile to flat bytecode + LTM-DFA inside `CompiledGrammar` / `RegexProgram`), `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, MSRV `1.82`:

| Phase | Architecture | Target Footprint | Expected Speedup (vs current `CompiledGrammar`) |
| :--- | :--- | :--- | :--- |
| **Phase 1: LPeg-Style Backtracking VM** | Flat arena IR (`Vec<IrNode>` + literal pool + `RuleId`) compiled to ~25 flat opcodes (`Literal`, `Bitset128`, `Choice`, `Commit`, `BackCommit`, `Call(RuleId)`, `Return`, `Dispatch128`, `LtmProbe`, `CutAlt`, `CutRule`, `GoalEnter`, `GoalFail`, `MatchParam`). Explicit heap backtrack stack replaces `&mut dyn FnMut` CPS and **eliminates `MAX_CPS_DEPTH = 256` forever**; zero-overhead `const TRACE: bool` monomorphization serves `kk debug-grammar` `TraceEvent` stepping. | ~1,500–2,500 LOC | ~4–8x |
| **Phase 2: Hybrid LTM-DFA Prefix Compiler & Cleanup** | Compile the declarative prefix of every `\|` and `<*>` into bounded byte-transition DFA tables (`state = table[state][byte]`), winning LTM in one linear pass with zero probing, then jumping into Phase 1's VM for procedural tails (strict `MAX_DFA_STATES` / `MAX_DFA_BYTES` caps with fail-closed fallback to Phase 1 VM; bypassed only when `TRACE == true`). After >= 5e7 cumulative differential soak parity against the old `Matcher`, delete the old ~8.1k LOC `matcher/` and keep **DFA-enabled vs. DFA-disabled (Phase 1 VM)** as the permanent fuzz oracle. | +~1,000–1,500 LOC (net **~-5,000 LOC** after retiring old `matcher/`) | ~8–15x |

- [ ] **Phase 1 — Flat Arena IR, LPeg-Style Heap-Stack VM & `const TRACE: bool` Cutover**:
  - Implement flat bytecode compiler + non-recursive explicit-stack VM supporting every Raku S05 construct (`|`, `||`, `<*>`, `:sym<...>`, `($param)`, `::`, `:::`, `~`, `&`, `&&`, `$0`, lookbehind/lookahead, NFC grapheme-atomic vs `:a`, `:i` `CaseFolding.txt` C+F, `SliceContext`, `IncrementalHighlighter`, step & memory budgets) plus `const TRACE: bool` `TraceEvent` emission for `kk debug-grammar`.
  - Cut over all production paths (`CompiledGrammar`, `IncrementalHighlighter`, `grammar.rs`, standalone `RegexProgram`, and `kk debug-grammar`) while retaining the old recursive `Matcher` intact as the differential oracle.
  - Verify 100% differential parity against the old `Matcher` across all unit/integration tests, `171/171` curated seeds, and a >= 2e7 `fuzz_regex_grammar` differential release soak; pass delta-scoped audit (`0C/0H`) and commit local Phase 1 checkpoint.
- [ ] **Phase 2 — Hybrid LTM-DFA Declarative-Prefix Compiler, Benchmarks & Old `matcher/` Retirement**:
  - Compile declarative prefixes of `AltLongest` (`|`) and `ProtoDispatch` (`<*>`) into capped byte-transition DFA tables (`MAX_DFA_STATES` / `MAX_DFA_BYTES` fail-closed fallback to Phase 1 VM) preserving exact Raku S05 LTM tie-breaking (longest match -> literal specificity -> declaration order -> procedural barrier cutoff).
  - Verify 100% differential parity against the old recursive `Matcher` across all tests, `171/171` seeds, and a >= 5e7 cumulative differential release soak on `fuzz_regex_grammar`; benchmark real multi-KB grammar & `IncrementalHighlighter` throughput and update `docs/benchmarks.md` and `ARCHITECTURE.md`.
  - Retire and delete the old ~8.1k LOC `matcher/` directory in the final Phase 2 cleanup commit, updating `fuzz_regex_grammar` to permanently cross-check **DFA-enabled (Phase 2) vs. DFA-disabled (Phase 1 VM)**; pass delta-scoped audit (`0C/0H`) and all 6 Section 2 gates.

### Wave 12 — `Edition 2026` Freeze & Release Engineering (`v0.1.0-alpha` -> `v0.9.0` -> `v1.0.0-rc1` -> `v1.0.0`)
- [ ] Final `Edition 2026` grammar, prelude, `.kkb` v2, and curated Rust crate facade freeze (`docs/stability.md`).
- [ ] `cargo publish --dry-run` across all four workspace crates (`kikkoscript-derive`, `kikkoscript-common`, `kikkoscript`, `kikkoscript-cli`).
- [ ] Cross-platform CI matrix (Linux `x86_64`/`aarch64`, macOS, Windows, Rust `1.82` MSRV, `wasm32-unknown-unknown --no-default-features`, `nix flake check`) + signed reproducible `kk` release binaries.
- [ ] 4-week `v1.0.0-rc1` soak and `v1.0.0` GA cut.

---

## 8. Execution Protocols & Copy/Paste Prompts

Execute remaining waves either interactively in single-wave `/compact`-separated batches (Section 8.1) or unattended across a multi-hour AFK window via a thin `/goal` Orchestrator obeying the Section 2 Convergent Audit Contract (loop until clean `0C/0H`, strict `base_sha..HEAD` delta fencing, symbol-based log citations, soft local checkpoint commits every 3 rounds and between phases, pausing only on genuine oscillation; Section 8.2):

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
   - [x] Batch 9: Wave 8b (`fd9c20c`, dossier `fadd684` — Post-DWIM editor grammars, `kk lsp`, `kk doc`, `kk fmt --check`, and docs lockstep)
   - [x] Batch 10: Wave 9b (`074d9d4`, `32a357d`, `1414365` — Post-DWIM 10-target fuzz corpus refresh, `1.04B` clean soak, `251` audit fixes, and dual Round 24 `VERDICT: PASS (0C/0H/0M/0L)`)
5. **Active — Group C (Gate 11a-0, Wave 11a & Wave 11a.1 Complete; Remaining: Batches 11b, 12)**:
   - [x] Batch 11a-0: Read-only **Gate 11a-0** Generic Type Syntax Panel, Congruency Dossier, Holm-Tarver-Wall Panel & Core Bloat Audit (`6cae98d`, `docs/logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md`)
   - [x] Batch 11a: **Wave 11a** `unify/` Prep Hygiene (`2879c7e`, `-2,884` prod LOC), `(C2) Box[a]` + `List[a]` + mandatory `for` (`db92b1b`), `if`/`if-let`/`when-match` pure `do ... [else ...] end` retiring `then` (`3c5763e`), retire all constructorless `opaque type` aliases & contracts (`5eb24b1`, `-1,423` prod LOC, zero migration hints), Full Holm stdlib indexing congruency + Token-Shape Collision Audit + REPL `f :: T` + LSP `"typeParameter"` + `std.io.exit` `Int` + R22–R23 polish (`3fec795`), `.0`/`.0.1` `TupleIndexConstraint` + Option 2 Pattern `|` or-patterns (`6f8afc3`), 18-round dual `PASS (0C/0H)` audit (`e58c0a5`..`9eef0a2`), and Pass 3 followup 8-panelist Full-Holm review (`8f77e2d`, `docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md`)
   - [x] Batch 11a.1: **Wave 11a.1** Pre-Freeze Full-Holm Formatter, Stdlib, Style & Macro Polish (`b2e668d`..`bac2929` — T1.1–T1.6 + Wave 11a `R18-A-M1`/`R18-A-L1`, Phase B reflection/optimization `3f860fd`, and dual independent Round 2 `VERDICT: PASS (0C/0H/0M/0L)`)
   - [ ] Batch 11b **(Recommended Next)**: **Wave 11b** Hybrid LTM-DFA + PEG Grammar Bytecode VM (`kikkoscript-common/src/regex/`, Two-Stage Cutover: Phase 1 LPeg VM + `const TRACE: bool` -> Phase 2 LTM-DFA prefix compiler, >= 5e7 differential parity soak, retire old ~8.1k LOC `matcher/` for `-4.2k..-5.7k` net prod LOC, keep DFA-on vs. DFA-off permanent fuzz oracle)
   - [ ] Batch 12: **Wave 12** `Edition 2026` Freeze & Release Engineering (`cargo publish --dry-run`, CI matrix, signed reproducible binaries, RC soak)

### 8.1 Interactive Single-Wave Prompts (`/compact`-Separated)

Run `/compact` between batches, then paste the corresponding prompt directly:

#### Batch 11b (Recommended Next) — Wave 11b Hybrid LTM-DFA + PEG Grammar Bytecode VM (Two-Stage Cutover)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2 Convergent Audit Contract, and Wave 11b) and inspect crates/kikkoscript-common/src/regex/ (mod.rs, ast.rs, program.rs, compiled.rs, highlight.rs, grammar.rs, matcher/) and fuzz/fuzz_targets/fuzz_regex_grammar.rs. Act as a thin Orchestrator executing Wave 11b in two checkpointed stages (delegating edits to fresh `self` workers, running all 6 Section 2 gates yourself via `nix develop --command ...`, and enforcing the Section 2 Convergent Audit Contract: loop until clean `0C/0H` on `base_sha..HEAD`, symbol-based citations, soft local checkpoint commit every 3 rounds, pause only on genuine oscillation):

PHASE 1 — Flat Arena IR, LPeg-Style Heap-Stack VM & `const TRACE: bool` Cutover:
- Lower RxNode into a flat contiguous arena IR + ~25-opcode bytecode VM inside `crates/kikkoscript-common/src/regex/` (Literal, Bitset128, Choice, Commit, BackCommit, Call(RuleId), Return, Dispatch128, LtmProbe, CutAlt, CutRule, GoalEnter, GoalFail, MatchParam) with an explicit heap backtrack stack eliminating `MAX_CPS_DEPTH = 256` forever and zero-overhead `const TRACE: bool` monomorphization for `kk debug-grammar` `TraceEvent` emission, preserving `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, MSRV 1.82, zero external deps, zero `.kkb` v2 wire-format changes, and exact Raku S05 / Unicode 17.0 NFC / CaseFolding / SliceContext / IncrementalHighlighter semantics and step/memory budgets.
- Cut over all production paths (`CompiledGrammar`, `IncrementalHighlighter`, `grammar.rs`, standalone `RegexProgram`, and `kk debug-grammar`) while retaining the existing recursive `Matcher` intact as the differential oracle.
- Verify 100% differential parity against the old `Matcher` across all tests, 179/179 curated seeds, and a >= 2e7 differential release soak on `fuzz_regex_grammar`. Pass delta-scoped Security & Rust Critic audit (`0C/0H`) and commit a clean local Phase 1 checkpoint.

PHASE 2 — Hybrid LTM-DFA Declarative-Prefix Compiler, Benchmarks & Old `matcher/` Retirement:
- Compile declarative prefixes of every `|` (AltLongest) and `<*>` (ProtoDispatch) into bounded byte-transition DFA tables (`state = table[state][byte]`, enforcing strict MAX_DFA_STATES / MAX_DFA_BYTES caps with fail-closed fallback to Phase 1 VM; bypassed only when `TRACE == true`) preserving exact Raku S05 LTM tie-breaking (longest match, literal specificity, declaration order, procedural barrier).
- Verify 100% differential parity against the old recursive `Matcher` across all tests, 179/179 seeds, and a >= 5e7 cumulative differential release soak on `fuzz_regex_grammar`; measure before/after speedups on real grammar and `IncrementalHighlighter` benchmarks and update `docs/benchmarks.md` and `ARCHITECTURE.md`.
- Retire and delete the old ~8.1k LOC `matcher/` directory in the final Phase 2 cleanup commit, updating `fuzz_regex_grammar` to permanently cross-check DFA-enabled (Phase 2) vs. DFA-disabled (Phase 1 VM). Pass delta-scoped Security & Rust Critic audit (`0C/0H`), verify all 6 Section 2 gates, tick Wave 11b in docs/roadmap-waves.md, and commit locally (never git push).
```

#### Batch 11a.1 — Wave 11a.1 Pre-Freeze Full-Holm Formatter, Stdlib & Macro Polish (Pass 3 Tier 1 Bundle)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2 Convergent Audit Contract, and Wave 11a.1) and docs/logs/2026-12-22-wave11a-full-holm-followup-panel.md (Section 4 Tier 1), then act as a thin Orchestrator executing Wave 11a.1 (strictly zero new surface syntax and zero new .kkb opcodes; delegate edits to fresh `self` workers, run all 6 Section 2 gates yourself via `nix develop --command ...`, enforce delta-scoped Security & Rust Critic audit to `0C/0H` on `base_sha..HEAD`, tick Wave 11a.1 in docs/roadmap-waves.md and TODO.md, and commit locally without git push):
1. T1.1: Fix `crates/kikkoscript/src/format.rs::should_continuation_indent` nested-ADT `|` dedent bug (`TypeMode::TypeDeclBody`), verify `std_spec.kk::explain-str` `~` alignment, drop redundant parens in `std_supervisor.kk::Child-Slot`, and add regression tests + `kk fmt --check` across all 26 `.kk` files.
2. T1.2: Add O(1) `list-last`, `list-get-or`, O(1) `ListSlice`-backed `list-slice`, and FBIP `list-set` / `list-update` (retiring O(N) `reverse` in `std_cli.kk::get-opt` and `examples/kikko-fleet-tui.kk::run-headless-demo`, plus hand-rolled `std_supervisor.kk::list-set-at`), and fix `prelude.kk::map-map` docstring/body mismatch (or retire cleanly in favor of `update-vals`).
3. T1.3: Widen `crates/kikkoscript/src/std_json.kk::get-in` to `List[String | Int] -> Json -> Option[Json]` with object+array tests.
4. T1.4: Dogfood `|?>`, `.0`/`.1`, and `|` or-patterns across `prelude.kk`, `std_*.kk`, and `examples/*.kk`; fix stale `{ ... | r }` docstrings in `std_ord.kk`, `std_stream.kk`, and `docs/api.md`, plus redundant `` `List[...]` list `` phrasing.
5. T1.5: Deduplicate ~80 lines of token-tree helpers across `prelude.kk::{if-let, when-match, when-pipe, some-pipe}` and align `prelude.kk::Token-Tree` with `compiler/expand.rs::encode_spanned_tree`.
6. T1.6: Execute the pre-freeze single-canonical-vocabulary alias audit across `std_path.kk`, `std_grammar.kk`, and prelude compat shims (`map-select-keys`, `str-grapheme-len`, `str-grapheme-slice`), updating `docs/api.md`, `editors/`, and tests in lockstep.
```

#### Batch 12 — Wave 12 (`Edition 2026` Freeze & Release Engineering)
```text
/goal Read docs/roadmap-waves.md (Sections 1, 2 Convergent Audit Contract, and Wave 12) and docs/stability.md, then execute Wave 12 release engineering: audit and freeze Edition 2026 grammar, prelude, .kkb v2 wire format, and curated Rust crate facades, verify `cargo publish --dry-run` across kikkoscript-derive, kikkoscript-common, kikkoscript, and kikkoscript-cli, audit .github/workflows/ci.yml and flake.nix for the full cross-platform / MSRV 1.82 / wasm32 no_std / reproducible release binary matrix, pass all 6 Section 2 quality gates with a delta-scoped release-readiness audit (`0C/0H`, Convergent Audit Contract), tick Wave 12 in docs/roadmap-waves.md, and commit locally (never git push).
```

### 8.2 Unattended Multi-Wave AFK Runbook & Orchestrator Prompt (Convergent Audit Contract)

Because **Wave 11b** (Hybrid LTM-DFA + PEG Grammar VM) is strictly internal to `kikkoscript-common/src/regex/` with zero surface-syntax or `.kkb` wire-format changes, it is ideal for an unattended AFK run now that Wave 11a's syntax overhaul is complete. Every unattended prompt obeys the Section 2 Convergent Audit Contract:
- **Loop until clean `0C / 0H`** on strict `base_sha..HEAD` delta scoping (never stopping prematurely during monotonic convergence; pause only on genuine oscillation).
- **Soft local checkpoint commit every 3 audit-fix rounds** and after every completed phase/stage.
- **Symbol-based log citations** (zero brittle historical line-number churn; non-blocking `M`/`L` deferrals logged in `TODO.md`).
- **Never run `git push`, `cargo publish` (live), or `Edition 2026` freeze unattended**.

#### Prompt AFK-C (Recommended Unattended Run) — Wave 11b (Phase 1 -> Phase 2 + Old `matcher/` Retirement) + Wave 12-Preflight Dry-Run
```text
/goal Act as a thin, strict Multi-Wave AFK Orchestrator executing Wave 11b (Hybrid LTM-DFA + PEG Grammar VM, Two-Stage Cutover) and a non-freezing Wave 12 packaging preflight on KikkoScript. Read docs/roadmap-waves.md (Sections 1, 2 Convergent Audit Contract, Wave 11b, and 8.2) and TODO.md.

OPERATING ARCHITECTURE:
- Delegate implementation work to fresh `self` workers (`Workspace: "inherit"`) forbidden from committing or pushing.
- Independently verify all 6 Section 2 gates via `nix develop --command ...` after every worker pass.
- Spawn fresh read-only `research` delta-scoped Security & Rust Critic audit panels on `base_sha..HEAD` looping until clean `0C/0H` (symbol-based citations only; soft local checkpoint commit every 3 rounds; non-blocking M/L deferrals logged in TODO.md; pause cleanly only on genuine oscillation).
- Commit each verified stage/checkpoint locally with `git commit --no-gpg-sign --author="Gavriel Aela <aela@tuta.com>"`. Never run `git push`, never widen surface syntax inside this run, never declare Edition 2026 frozen, never write a Formal Core Spec or `docs/coming-from-rust.md`, never weaken invariants, and never use natural-language exclamation marks.

EXECUTE SEQUENTIALLY:
1. STAGE 1 — Wave 11b Phase 1 (Flat Arena IR, LPeg-Style Heap-Stack VM & `const TRACE: bool` Cutover in `kikkoscript-common/src/regex/`, eliminating `MAX_CPS_DEPTH = 256`, 100% differential parity against the old `Matcher` across all tests, 179/179 seeds, and >= 2e7 `fuzz_regex_grammar` differential release soak). Loop delta audit until clean `0C/0H` (soft checkpoint every 3 rounds) and commit local Phase 1 checkpoint.
2. STAGE 2 — Wave 11b Phase 2 (Hybrid LTM-DFA Declarative-Prefix Compiler with strict MAX_DFA_STATES / MAX_DFA_BYTES caps and fail-closed VM fallback, 100% parity against the old `Matcher` across >= 5e7 cumulative `fuzz_regex_grammar` soak, measured grammar & `IncrementalHighlighter` speedups in `docs/benchmarks.md` and `ARCHITECTURE.md`, followed by deleting the old ~8.1k LOC `matcher/` and switching `fuzz_regex_grammar` permanently to DFA-on vs. DFA-off). Loop delta audit until clean `0C/0H`, verify all 6 Section 2 gates, tick Wave 11b in docs/roadmap-waves.md, and commit locally.
3. STAGE 3 — Wave 12-Preflight (Non-freezing `cargo package --list` / `cargo publish --dry-run` across all 4 crates + CI matrix / MSRV 1.82 / `wasm32-unknown-unknown --no-default-features` audit) + concise Morning Briefing under `docs/logs/`, committed locally.
```
