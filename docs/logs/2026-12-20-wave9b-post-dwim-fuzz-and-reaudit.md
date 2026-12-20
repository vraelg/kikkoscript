# Wave 9b Post-DWIM Fuzz Corpus Refresh, Extended `>= 3e8` 10-Target Release Soak & Adversarial Re-Audit Log

**Date**: 2026-12-20
**Base Commit**: `fd9c20c` (post-Wave 8b, covering Milestones 10a–10c & Wave 8b `6172387..fd9c20c`)
**Scope**: Wave 9b (Group B — Cycle 2) — Curated Milestone 10a–10c & Wave 8b seed corpus refresh across all 10 `fuzz/fuzz_targets/`, target & offline CI mirror upgrades, extended 12-thread native release soak targeting `>= 3e8` (`300,000,000+`) cumulative post-fix clean executions across all 10 targets, root-cause fixes + permanent regression tests for every soak finding, and dual independent re-audit panels (**Security & Infrastructure** and **Rust FOSS Critic & Language Soundness**) scoped to `6172387..HEAD`.

---

## 1. Curated Seed Corpus Refresh (`92 -> 166`, `+74` Seeds Across All 10 Targets)

All 10 `fuzz/corpus/<target>/` directories were refreshed from 92 Wave 1–8 seeds to **166 curated seeds** covering every surface landed across Milestones 10a–10c and Wave 8b:

- **Unicode 17.0 & Grapheme-First Strings (10a–10b)**: UAX #15 normalization (`str-nfc`, `str-nfd`, `str-nfkc`, `str-nfkd`, `str-is-nfc`, `str-canon-eq`, `str-canon-cmp`, `std.ord.compare-str-nfc`), §3.13 canonical caseless folding (`str-fold-case`), `:i` `CaseFolding.txt` C+F (`Straße`/`STRASSE`, Greek `U+0390`/`U+1F80`), Hangul Jamo composition, multi-CCC combining sequences, grapheme-atomic NFC-canonical default regexes vs `:a`, and 16-byte `KkStr` `is_flat_ascii` metadata across `\r\n` clusters.
- **Helix Grammar Engine, Raku S05 & Typed `actions` (10a–10b)**: `CompiledGrammar`, `#![no_std]` `IncrementalHighlighter`, partial-window `SliceContext`, `:sym<...>`, single-quoted raw `:sym('...')`, unquoted `:sym` variants, named `($param)` rule headers, static positional capture slots & NQP contiguous-run backrefs, `regex-compile`/`regex-match-at`/`regex-match-from`/`regex-replace-with`/`std.fmt.transfer-case`, `..Base` grammar spread, and statically typed heterogeneous `actions Name for Grammar do ... end`.
- **Nominal Records, Struct-Variant ADTs, `HasFields` & Syntax Polish (10b–10c)**: Nominal `record` / `opaque record`, struct-variant ADT braces (`| Circle { radius :: Float }`) + O(1) `FieldAt` patterns, unified `HasFields` (`r has { start :: Int } => ...`), untagged-record union guard (`Opcode::IsRecord` via `Rec { .. }`), `t.0`/`.0` chained tuple projections, `end`/`do` shorthand record punning, `[a, ..]` unnamed rest patterns, parenthesized nullary ctor patterns `(None)`, `impl` multi-clause equations, `_` numeric digit separators, and direct `:=` in branches and lambdas.
- **Core Semantics, Numerics, FBIP & Module Isolation (10c & Wave 8b)**: Lexical block-scoped `defer` (`Opcode::EnterDeferScope`/`ExitDeferScope`), truncating `%` + `div-euclid`/`rem-euclid`, total-order `Float` + `is-nan`/`is-inf`/`is-finite`, Raku-congruent decimal `Display for Rat`, pure `str-byte-slice-opt` + recoverable `str-byte-slice` (`:std/invalid-utf8-boundary` + `:use-value`), `result-or`/`ok-or`/`map-err`/`record-merge`, O(1) `list-get`/`nth`, 4-way `ParSafetyCheck`, zero-copy 16-byte `KkBytes` slicing + 4 KiB / 1/4 retention compaction, multi-field `TakeField`/`TakeFieldAt`, guarded core `Opcode::TakeCap`, relaxed `uncurry_sst` (`Tuple`/`Record` params emitting `TailCallSelfN`), private `<name>#mh` module macro helpers, and sibling nested submodule isolation.
- **Portable Core `.kkb` v2 & Wave 8b LSP**: Valid and crafted/forged `.kkb` v2 payloads exercising `TakeCap`, `EnterDeferScope`/`ExitDeferScope`, `IsRecord`, `TAG_REGEX` bits 4 (`sym_literal`) & 5 (`params`), load-time rejection of all 16 interpreter-local VM superinstructions, and multi-document Wave 8b LSP JSON-RPC sessions asserting zero `#mh` macro helper leaks.

---

## 2. Fuzz Target Strengthening & Extended `>= 3e8` 10-Target Release Soak

### Target & Offline CI Mirror Upgrades

- `fuzz/fuzz_targets/fuzz_parse_expand.rs`: Added portable Core `.kkb` v2 `encode_lambda -> decode_lambda -> verify_detailed` round-trip verification on every compiled program.
- `fuzz/fuzz_targets/fuzz_bytecode_verify_vm.rs`: Added `KkBytes` zero-copy slicing & CoW isolation checks; added non-flat CRLF `KkStr`, sliced `KkBytes`, `TAG_REGEX` bits 4 & 5 (`sym_literal` + `params`), zero-cap `Defer` thunk, and header-gated 1-capture `TakeCap`/`SaveCap` child lambda constants; enforced `verify_portable_core().is_ok() == !has_vm_superinstructions()`, `fuse_superinstructions()` verifier preservation, and byte-for-byte deterministic `.kkb` v2 re-encoding.
- `fuzz/fuzz_targets/fuzz_regex_grammar.rs`: Added budgeted Unicode 17.0 UAX #15 (`NFC`/`NFD`/`NFKC`/`NFKD`/`is_nfc`/`canon_eq`/`canon_cmp`), §3.13 `canonical_casefold_budgeted` canonical invariance/idempotency, `KkStr::is_flat_ascii` soundness (construction, zero-copy slice, `push_str`), `:a` vs default NFC mode parity, `:sym`/`($param)` rule compilation into `CompiledGrammar`, and partial-window `SliceContext` highlight parity.
- `fuzz/fuzz_targets/fuzz_diff_separate_compile.rs`: Added `.kkb` v2 `to_bytes -> HostBytecode::from_bytes` round-trip verification on separately compiled Mode A bytecode.
- `fuzz/fuzz_targets/fuzz_diff_ii_roundtrip.rs`: Added `ii::try_stringify` and `ii::try_stringify_pretty` parity assertions on every parsed `IIValue`.
- `fuzz/fuzz_targets/fuzz_lsp_and_kkb.rs`: Added Wave 8b zero `#mh` leak invariant on LSP responses, deterministic `redecoded.code == lam.code` load-time fusion parity, and untrusted re-decode verification on non-`std.*` `.kkb` payloads.
- **Offline PR CI Mirrors**:
  - `crates/kikkoscript/tests/integration/fuzz_smoke.rs`: Upgraded proptest strategies (`kk_token_strategy`, bytecode verifier `verify_portable_core` + `fuse_superinstructions`, `Opcode::IsRecord` matrix) and added `fuzz_smoke_replays_all_curated_fuzz_corpus_seeds` deterministically replaying all 150 seeds across targets 1–9 on every `cargo test --workspace`.
  - `crates/kikkoscript/tests/integration/wave9_differential_oracles.rs`: Upgraded Oracle 1 (`valid_kk_program_strategy`), Oracle 2 (`oracle_2_separate_compilation_matches_whole_program_across_dag_matrix`), and added `wave9b_oracle_4b_kkb_v2_core_isa_takecap_defer_isrecord_tag_regex`, `wave9b_unicode_17_uax15_casefold_kkstr_kkbytes_and_par_oracles`, and permanent regressions for all 5 soak-discovered bugs.
  - `crates/kikkoscript-cli/tests/integration/wave9_lsp_fuzz.rs`: Added `wave9b_lsp_replays_all_curated_fuzz_lsp_and_kkb_seeds` (replaying all 16 `fuzz_lsp_and_kkb` seeds, bringing offline CI replay to 166/166 seeds) and `wave9b_lsp_post_dwim_mutation_fuzz_and_zero_mh_leaks`.

### Post-Final-Fix Native Release Soak Results (`314,400,142` Clean Executions)

Executed with an external scratch harness (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, 12 CPU threads) compiling all 10 verbatim `fuzz/fuzz_targets/*.rs` sources with seed-backed havoc mutation, splice/crossover, Milestone 10a–10c token/dictionary injection, syntax-preserving whitespace/comment/numeric-separator mutations, valid-stack bytecode gadget mutations (`TakeCap`, `EnterDeferScope`/`ExitDeferScope`, `IsRecord`, `TakeField`/`TakeFieldAt`, fusable windows), and SHA-256-re-signed `.kkb` v2 container mutations. All counts below were recorded strictly **after** all 5 bug fixes landed:

| Fuzz Target | Category | Curated Seeds (Before -> After) | Post-Fix Clean Executions | Wall Time (s) | Throughput (exec/s) | Crashes (Post-Fix) |
|---|---|---:|---:|---:|---:|---:|
| `fuzz_lex_read` | Core 6 | 12 -> 20 (+8) | 45,000,020 | 91.24 | 493,202 | 0 |
| `fuzz_parse_expand` | Core 6 | 12 -> 20 (+8) | 15,000,020 | 62.72 | 239,150 | 0 |
| `fuzz_typecheck` | Core 6 | 12 -> 20 (+8) | 1,000,016 | 28.76 | 34,769 | 0 |
| `fuzz_bytecode_verify_vm` | Core 6 | 5 -> 12 (+7) | 90,000,012 | 53.43 | 1,684,500 | 0 |
| `fuzz_regex_grammar` | Core 6 | 8 -> 16 (+8) | 65,000,008 | 70.88 | 917,092 | 0 |
| `fuzz_format_idempotent` | Core 6 | 12 -> 20 (+8) | 15,000,020 | 148.33 | 101,128 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 12 -> 20 (+8) | 1,200,020 | 140.22 | 8,558 | 0 |
| `fuzz_diff_separate_compile` | Oracle 2 | 6 -> 12 (+6) | 1,200,012 | 126.67 | 9,474 | 0 |
| `fuzz_diff_ii_roundtrip` | Oracle 3 | 6 -> 10 (+4) | 80,000,002 | 19.20 | 4,166,473 | 0 |
| `fuzz_lsp_and_kkb` | Oracle 4 | 7 -> 16 (+9) | 1,000,012 | 44.47 | 22,488 | 0 |
| **Total (Initial Soak)** | **10 targets** | **92 -> 166 (+74)** | **314,400,142** | **785.92** | **400,041** | **0** |

### Post-Round-1-Remediation Clean Native Release Soak (`54,000,072` Additional Clean Executions)

After resolving all 20 deduplicated Round 1 findings from Panels A and B (including tightening `fuzz_regex_grammar` differential assertions to require exact `ParseErrorKind` and `truncated_by` equality), a clean post-R1 release soak was run across the 6 modified/strengthened targets (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, 12 threads). The tightened `truncated_by` oracle immediately caught a 6th `CompiledGrammar` bug (parameterized non-grammar subrules `<alpha("'")>` and `<sym('x')>`); after fixing it at root cause and locking it down with a permanent regression test, the full 6-target post-R1 soak completed cleanly with **0 crashes** (`368,400,214` cumulative Wave 9b clean release soak executions):

| Fuzz Target | Category | Post-R1 Clean Executions | Wall Time (s) | Throughput (exec/s) | Crashes (Post-R1) |
|---|---|---:|---:|---:|---:|
| `fuzz_bytecode_verify_vm` | Core 6 | 25,000,008 | 12.80 | 1,952,540 | 0 |
| `fuzz_regex_grammar` | Core 6 | 25,000,012 | 25.04 | 998,290 | 0 |
| `fuzz_typecheck` | Core 6 | 1,500,020 | 45.14 | 33,232 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 1,000,016 | 110.21 | 9,074 | 0 |
| `fuzz_diff_separate_compile` | Oracle 2 | 500,004 | 49.94 | 10,013 | 0 |
| `fuzz_lsp_and_kkb` | Oracle 4 | 1,000,012 | 44.11 | 22,670 | 0 |
| **Post-R1 Subtotal** | **6 targets** | **54,000,072** | **287.24** | **188,000** | **0** |
| **Cumulative (Initial + Post-R1)** | **10 targets** | **368,400,214** | **1,073.16** | **343,285** | **0** |

### Post-Round-2-Remediation Clean Native Release Soak (`32,000,064` Additional Clean Executions)

After resolving all 16 deduplicated Round 2 findings (`3C / 6H / 4M / 3L`) from fresh adversarial re-audit Panels A and B, a clean post-R2 release soak was run across the 5 affected targets (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, 12 threads) after verifying all 166/166 curated seeds, completing with **0 crashes** (`400,400,278` cumulative Wave 9b clean release soak executions):

| Fuzz Target | Category | Post-R2 Clean Executions | Wall Time (s) | Throughput (exec/s) | Crashes (Post-R2) |
|---|---|---:|---:|---:|---:|
| `fuzz_bytecode_verify_vm` | Core 6 | 15,000,012 | 8.03 | 1,868,039 | 0 |
| `fuzz_regex_grammar` | Core 6 | 15,000,016 | 13.86 | 1,082,596 | 0 |
| `fuzz_typecheck` | Core 6 | 1,000,016 | 29.17 | 34,287 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 500,012 | 62.44 | 8,008 | 0 |
| `fuzz_lsp_and_kkb` | Oracle 4 | 500,008 | 21.18 | 23,607 | 0 |
| **Post-R2 Subtotal** | **5 targets** | **32,000,064** | **134.68** | **237,601** | **0** |
| **Cumulative (Initial + R1 + R2)** | **10 targets** | **400,400,278** | **1,207.84** | **331,501** | **0** |

### Post-Round-3-Remediation Clean Native Release Soak (`21,500,048` Additional Clean Executions)

After resolving all 14 deduplicated Round 3 findings (`2C / 5H / 3M / 4L`) from fresh adversarial re-audit Panels A and B, a clean post-R3 release soak was run across the 4 modified targets (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, 12 threads) after verifying all 166/166 curated seeds, completing with **0 crashes** (`421,900,326` cumulative Wave 9b clean release soak executions):

| Fuzz Target | Category | Post-R3 Clean Executions | Wall Time (s) | Throughput (exec/s) | Crashes (Post-R3) |
|---|---|---:|---:|---:|---:|
| `fuzz_bytecode_verify_vm` | Core 6 | 10,000,008 | 4.86 | 2,057,543 | 0 |
| `fuzz_regex_grammar` | Core 6 | 10,000,012 | 8.34 | 1,199,732 | 0 |
| `fuzz_typecheck` | Core 6 | 1,000,016 | 25.12 | 39,812 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 500,012 | 52.51 | 9,522 | 0 |
| **Post-R3 Subtotal** | **4 targets** | **21,500,048** | **90.83** | **236,706** | **0** |
| **Cumulative (Initial + R1 + R2 + R3)** | **10 targets** | **421,900,326** | **1,298.67** | **324,871** | **0** |

### Post-Round-4-Remediation Clean Native Release Soak (`21,500,048` Additional Clean Executions)

After resolving all 13 deduplicated Round 4 findings (`4C / 3H / 4M / 2L`) from fresh adversarial re-audit Panels A and B, a clean post-R4 release soak was run across the 4 modified targets (`opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, 12 threads) after verifying all 166/166 curated seeds, completing with **0 crashes** (`443,400,374` cumulative Wave 9b clean release soak executions):

| Fuzz Target | Category | Post-R4 Clean Executions | Wall Time (s) | Throughput (exec/s) | Crashes (Post-R4) |
|---|---|---:|---:|---:|---:|
| `fuzz_bytecode_verify_vm` | Core 6 | 10,000,008 | 4.86 | 2,055,727 | 0 |
| `fuzz_regex_grammar` | Core 6 | 10,000,012 | 8.36 | 1,196,871 | 0 |
| `fuzz_typecheck` | Core 6 | 1,000,016 | 26.03 | 38,425 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 500,012 | 54.43 | 9,186 | 0 |
| **Post-R4 Subtotal** | **4 targets** | **21,500,048** | **93.68** | **229,505** | **0** |
| **Wave 9b Cumulative Total** | **10 targets** | **443,400,374** | **1,392.35** | **318,455** | **0** |

---

## 3. Six Real Post-Wave-10 Bugs Caught & Fixed by the Wave 9b Soaks

Every defect discovered during the Wave 9b soaks originated in Milestones 10a–10c (`6172387..fd9c20c`) and is now locked down with a permanent deterministic regression test:

1. **Formatter `.` spacing before non-tuple-index numeric literals (`crates/kikkoscript/src/format.rs:876-889`)** — *Caught by `fuzz_format_idempotent`*:
   - **Root cause**: Milestone 10c introduced `is_after_field_dot()` tuple-index lexing (`lex.rs:1557`, `lex.rs:1921`), which lexes ASCII digits tightly attached after `.` as pure decimal integer tuple indices. `format.rs::needs_space_between` still stripped whitespace after `.` before `Float`, `Decimal`, radix integers (`0xFF`, `0b10`, `0o77`), and underscore-separated integers (`1_000`), rewriting `-1.0e308 . 10.0e0` into `-1.0e308 .10.0e0` on pass 1 and re-lexing it as `.10.0 e0` on pass 2 (violating idempotency and token preservation).
   - **Fix**: Preserved space after `.` before `Lit::Float`, `Lit::Decimal`, and any `Lit::Integer` whose raw source text is not exclusively ASCII digits, while keeping legitimate tuple projections (`pair.0`, `nested.0.1`, `.0`) tight.
   - **Regression test**: `wave9_differential_oracles::wave9b_fuzz_regression_formatter_dot_before_non_tuple_number`.

2. **`CompiledGrammar` `FirstSet` pruning bypassed zero-offset `:::` / `::` / frugal-quantifier LTM barriers (`crates/kikkoscript-common/src/regex/compiled.rs:928-980`, `1161-1570`)** — *Caught by `fuzz_regex_grammar` (`CompiledGrammar::scan_highlights` vs uncompiled)*:
   - **Root cause**: `compute_node_first_set` modeled `RxNode::Commit` (`::`), `RxNode::CommitRule` (`:::`), `QuantMode::Lazy` (`+?`/`*?`), unset `Backref`, and nullable-opener `Goal` as ordinary nullable nodes whose `Seq` continued to the next atom and cleared `nullable`. On `<?after <alpha>+> '=' [::: <digit>+ | <alpha>+]*` against `"foo=123abc bar=99"`, `CompiledGrammar` pruned `::: <digit>+` on `' '` instead of entering `:::` and aborting the rule via `MatchSignal::CutRule`.
   - **Fix**: Introduced `FirstInfo { set, barrier_at_zero, may_error_at_zero }` in the fixed-point analysis so any branch or sequence reaching a cut, frugal quantifier, unset backref, or nullable-opener goal at offset 0 stops `Seq` narrowing and stays `nullable = true`.
   - **Regression test**: `wave9_differential_oracles::wave9b_fuzz_regression_compiled_grammar_firstset_barriers_and_missing_rules`.

3. **`CompiledGrammar` `FirstSet` pruning suppressed `MissingRule` errors (`crates/kikkoscript-common/src/regex/compiled.rs:986-1158`, `1524-1560`)** — *Caught by `fuzz_regex_grammar` (`CompiledGrammar::parse_spans` vs uncompiled)*:
   - **Root cause**: Unknown subrules under zero-width/negated assertions (`<?beforepha> 'ΐ' | <word>+`), normal missing subrules at EOF (`<no_such_rule> | 'x'`), and missing subrules inside `Lookahead`/`Lookbehind` were assigned non-nullable or prunable `FirstSet`s, allowing `CompiledGrammar` to skip them and succeed on another branch instead of returning `RegexRuntimeError::MissingRule`.
   - **Fix**: Added transitive fixed-point `scan_node_side_effects` (`rule_has_missing`, `rule_has_cut`) so any reachable unknown subrule forces `FirstInfo::missing_rule()` (unprunable) across `Subrule`, `Lookahead`, `Lookbehind`, and `Seq`.
   - **Regression test**: `wave9_differential_oracles::wave9b_fuzz_regression_compiled_grammar_firstset_barriers_and_missing_rules`.

4. **`CompiledGrammar` `FirstSet` conjunction (`&`/`&&`) intersection suppressed post-prefix `MissingRule` and cut side effects (`crates/kikkoscript-common/src/regex/compiled.rs:1330-1415`)** — *Caught by `fuzz_regex_grammar` (`CompiledGrammar::parse_spans` vs uncompiled)*:
   - **Root cause**: `RxNode::ConjLongest` and `RxNode::ConjOrdered` intersected branch `FirstSet`s (`mask &= info.set.ascii_mask`) unconditionally. On `(<alpha>+)? | ':' (<figit>+) '-' & '1'` against `":42-42 ab:99-99"`, `{':'} & {'1'}` yielded an empty `FirstSet`, pruning branch 1 even though the uncompiled matcher evaluated `':' (<figit>+) '-'` first on `':'` and raised `MissingRule("figit")` (and identically for `':' ::: 'x' & '1'` raising `CutRule`).
   - **Fix**: Guarded `ConjOrdered`/`ConjLongest` `FirstSet` intersection on `!any_side_effect` (using `scan_node_side_effects`), falling back to conservative branch union whenever any conjunct contains a transitive `MissingRule` or `Commit`/`CommitRule`.
   - **Regression test**: `wave9_differential_oracles::wave9b_fuzz_regression_compiled_grammar_firstset_barriers_and_missing_rules`.

5. **Unicode grapheme-atomic `FirstSet` omitted 2-scalar `\r\n` clusters and subtracted composite-class clusters (`crates/kikkoscript-common/src/regex/compiled.rs:778-839`, `crates/kikkoscript-common/src/regex/matcher/mod.rs:1084-1109`)** — *Caught by `fuzz_regex_grammar` at 44.27M executions*:
   - **Root cause**: Under Milestone 10b Unicode grapheme-atomic default mode, `\r\n` is a single 2-scalar UAX #29 extended grapheme cluster that matches negated classes such as `^^ <-[\\\r\nn]>+ $$` on `"\r\nfourth"` (and `<+space - [\r]>` on `"\r\n"`, plus `<+xdigit - [a]>` on `"a\u{0301}"`). Because `charset_first_set`, `composite_class_first_set`, and `Matcher::first_set_may_match_at` only checked `nb >= 128` for ASCII lead bytes and cleared bit `b'\r'` in negated classes, `CompiledGrammar` pruned branch 0 at `"\r\n"` and matched branch 1 (`.`, end `2`) instead of branch 0 (end `8`).
   - **Fix**: Included `1u128 << b'\r'` in `charset_first_set` for Unicode negated classes and in `composite_class_first_set` whenever `cc.matches_grapheme("\r\n", ...)`, marked `matches_non_ascii = true` for Unicode composite classes with subtracted terms, and updated `Matcher::first_set_may_match_at` and public `FirstSet::may_match_at` to check `nb >= 128 || (b == b'\r' && nb == b'\n')` whenever `fs.matches_non_ascii` is set (preserving soundness across nested `WithFlags` blocks).
   - **Regression test**: `wave9_differential_oracles::wave9b_fuzz_regression_compiled_grammar_firstset_barriers_and_missing_rules`.

6. **`CompiledGrammar` fell back to `BuiltinClass` / `sym_literal` on parameterized non-grammar subrules (`crates/kikkoscript-common/src/regex/compiled.rs:1018-1026`, `1524-1560`)** — *Caught during Post-R1 soak by tightened M5 `truncated_by` equality oracle on `<alpha("'")> | <sub_r>`*:
   - **Root cause**: At runtime, `Matcher::match_subrule` and `probe_declarative_prefix` only fall back to `BuiltinClass::from_name` when `args.is_empty()` and never expand `RxNode::Subrule { name: "sym", .. }` via `sym_literal` (valid zero-arg `<sym>` is already desugared by the parser). `CompiledGrammar` omitted the `args.is_empty()` check and special-cased `name == "sym"`, pruning branch 0 on `<alpha("'")> | <sub_r>` at `' '` and reporting `MissingRule("sub_r")` instead of `MissingRule("alpha")`.
   - **Fix**: Gated `BuiltinClass::from_name` fallback in both `scan_node_side_effects` and `compute_node_first_set` on `args.is_empty()`, and removed the redundant `name == "sym"` branch so `RxNode::Subrule` matches runtime lookup semantics identically.
   - **Regression test**: `wave9_differential_oracles::wave9b_r1_h4_h5_h6_h7_h8_regex_and_compiled_grammar_regressions`.

---

## 4. Workspace Verification Gates

All post-Round-4-remediation verification gates ran cleanly via `nix develop --command ...`:

- `RUSTFLAGS='-D warnings' cargo clippy --workspace --all-targets -- -D warnings`: pass (0 warnings).
- `cargo check --benches -p kikkoscript`: pass.
- `RUSTFLAGS='-D warnings' cargo test -p kikkoscript-common --no-default-features --lib`: pass (57 passed, 0 failed).
- `RUSTFLAGS='-D warnings' cargo test -p kikkoscript --no-default-features --lib`: pass (56 passed, 0 failed).
- `cargo test --workspace`: pass (582 passed, 0 failed across unit, integration, derive, and doc tests, including deterministic offline CI replay of all 166 curated fuzz seeds and `doctests::invariant_no_exclamation_marks_in_docs_or_code_comments` with dynamic `docs/logs/*.md` scanning).
- `kk fmt --check` across `crates/kikkoscript/src/*.kk` and `examples/*.kk`: pass (26/26 files formatted cleanly).

---

## 5. Dual Independent Adversarial Re-Audit Panels (`6172387..HEAD`) & Round 1 Remediation

Dual independent read-only re-audit panels (**Panel A — Security & Infrastructure** and **Panel B — Rust FOSS Critic & Language Soundness**) inspected `6172387..HEAD` and produced **20 deduplicated findings** (`3C / 8H / 6M / 3L`). All 20 findings were fixed at root cause in Round 1 and locked down with permanent deterministic regression tests:

- **Critical (`3/3` resolved)**:
  - **C1**: Nested nominal record union guards (`bind_pattern` invokes `check_untagged_record_union_overlap_for_pat` recursively through tuples/lists/labels/records) and nominal-aware `Ctor::Record { nominal, keys }` exhaustiveness in `exhaust.rs`.
  - **C2**: Unqualified record patterns (`Pattern::Record { name: None }`) reject sealed `opaque record`s and opaque aliases/contracts backed by records; `ty_pred_outcome` / `partition_union_by_pred` inspect underlying alias/contract representations across sealed opaque types using conservative `(may_match, may_fail)` narrowing.
  - **C3**: `Opcode::TakeCap` restricted to typechecked compilation (`allow_take_cap` off in untyped `compile`), and `is_pure_non_reentrant_expr` restricted to total, condition-free, error-free, non-reentrant expressions.
- **High (`8/8` resolved)**:
  - **H1**: `scrub_ansi` UTF-8 boundary fix (printable ASCII `0x20..=0x7E` 2-byte ESC rule + early non-ESC fast path) and `str-display-width` byte-budget charge when ESC bytes are present.
  - **H2**: Deferred root frame `decls` into budgeted `drive_loop`, added high-water-mark `charge_frame_decls` before frame allocation across closure/self/tail-call entry points, and pre-charged `InitRecGroup` work steps + heap bytes before allocation.
  - **H3**: Iterative, work-budgeted, pointer-deduplicated `Lambda`/`Closure` constant/capture/partial-arg traversal in `Data::cmp_bounded_with_work`.
  - **H4**: O(1) UAX #29 guaranteed-break fast stop (`is_guaranteed_grapheme_break`) and 64-byte step-budget ticking in Unicode anchors/lookbehinds, `max_lookbehind_bytes` cap on backward resync, and pre-push `charge_alloc` in `match_lookbehind`.
  - **H5**: `partition_point` binary-search `proto_candidates` scan, budgeted `scan_node_side_effects`, and fail-closed fallback on fixed-point non-convergence in `CompiledGrammar::compile_bounded`.
  - **H6**: Budgeted single-pass named-capture expansion in `append_expanded_replacement`.
  - **H7**: Sound `ConjOrdered`/`ConjLongest` `FirstSet` intersection across mixed `:a` ASCII and Unicode NFC/grapheme branches.
  - **H8**: Zero-width/negated subrules consult `rule_has_missing` instead of `may_error_at_zero` in `CompiledGrammar`.
- **Medium (`6/6` resolved)**:
  - **M1**: `IncrementalHighlighter` checked `get_rule`, transition-cached `Arc<[String]>` params, 4 KiB UTF-8-safe `PushCaptureParam` cap, top-level span/skip alloc charging, and early loop break preserving `dirty: true` on truncated checkpoints.
  - **M2**: Linear `str::find` + dual monotonic `GraphemeIndices` cursors with `grapheme_index_of_budgeted` in `str-index-of`.
  - **M3**: `check_par_safety` deduplicates shared 2-level compound containers, meters scan work against `step_budget`, and returns non-zero step debits on failure exits.
  - **M4**: Public `FirstSet::may_match_at` aligned with `Matcher::first_set_may_match_at` (`\r\n` and combining-mark checks).
  - **M5**: Tightened `fuzz_regex_grammar` and offline CI differential assertions to require exact `ParseErrorKind` and `truncated_by` parity.
  - **M6**: Aligned `Float` `min`/`max`/`clamp` with `cmp_f64_canonical` and switched `Float`/`Rat` `%` to truncating remainder (`Rat::checked_rem`).
- **Low (`3/3` resolved)**:
  - **L1**: Dynamic `docs/logs/*.md` scanning in `doctests.rs` and `NormError::StepBudgetExceeded` mapped to `"Budget"`.
  - **L2**: Corrected `docs/reference.md` for `Display for Rat`, truncating `%`, and total-order `Float` `min`/`max`/`clamp`.
  - **L3**: Refreshed Section 3 line citations, recorded the `54,000,072`-execution clean post-R1 release soak, and re-verified all 6 workspace gates.

---

## 6. Round 2 Independent Adversarial Re-Audit & Remediation (`16/16` Findings Resolved)

Fresh Round 2 independent read-only re-audit panels (**Panel A — Security & Infrastructure** and **Panel B — Rust FOSS Critic & Language Soundness**) produced **16 deduplicated findings** (`3C / 6H / 4M / 3L`). Every finding was fixed at root cause and locked down with permanent deterministic unit and integration regression tests:

- **Critical (`3/3` resolved)**:
  - **R2-C1**: `filter_union_for_pattern`, `pat_can_match_ty_conservative`, and `pattern_domain_against` resolve underlying representations of `TypeDef::Alias` and `TypeDef::Contract` (including sealed `opaque` ones with full recursive type-argument substitution) across `List`, `Tuple`, `Label`, struct-variant `Record`, untagged `Record`, and exact literal singletons without raw syntactic `Ty::intersection` on opaque `Ty::Named`; `synthesize_pattern_target_ty` only synthesizes a structural target when every member in `matched` is transparently projected, otherwise returning `Ty::union(matched)` so `bind_pattern` cleanly rejects unsound destructuring. Locked down across all 5 Panel B counterexamples (`[Int] | Secret-List`, `(Int, Int) | Secret-Pair`, `(Int, A) | (Secret-Int, B)` with `(1, A { x })`, `Option Int | Secret-Opt`, and `Shape Int | Secret-Shape` with `Box { val }`).
  - **R2-C2**: Castagna intersection-arm `if is-*` narrowing in `infer_if_hybrid` delegates to `narrow_set_by_pred`, and equality/literal/tuple narrowing across `infer_if_hybrid` and `infer_set_match_hybrid` Cases 2, 4, and 5 uses unifier-aware `narrow_ty_by_exact_lit` / `ty_exact_lit_outcome` and `Unifier::pattern_domain_against` so sealed `opaque` aliases are never falsely treated as disjoint (`Ty::Never`). Locked down across both Panel B intersection-arm counterexamples plus equality and tuple intersection cases.
  - **R2-C3**: `vaporize.rs` threads `scope` and per-assign `def_init` (definitely-initialized locals prior to each nonlocal-targeting `Base::Assign`) into `find_take_cap_node` and `is_pure_non_reentrant_expr`, restricting `Base::Symbol(sym)` strictly to `*sym != target_sym && scope.local_index(*sym).is_some() && def_init.contains(sym)`, forbidding nonlocal captures (`LoadCap`) and non-definitely-initialized locals between `TakeCap` and `SaveCap` while keeping `xs := xs ++ [elem]` optimized for parameters and initialized locals.
- **High (`6/6` resolved)**:
  - **R2-H1**: `Fiber::drive_loop` clears `root_decls_pending` strictly after `charge_frame_decls` succeeds and `self.stack.declare(decls)` completes; `Fiber::eval_shared_budget` performs the identical budgeted `root_decls_pending` check and declaration after claiming its first shared quantum; `dispatch_yield` pre-computes `seg_slots_len` and `seg_bytes` via `Stack::segment_sizes` and charges `charge_work_steps` + `charge_bytes` before splitting, and `splice_segment` charges `charge_work_steps(seg.slots.len())`.
  - **R2-H2**: Removed unticked full-prefix `is_flat_ascii(prefix)` scans in `Matcher::match_lookbehind`: the literal fast path checks `max_lookbehind_bytes` and `prefix.ends_with(lit)` first (ticking `lit.len() / 64`) and verifies `is_guaranteed_grapheme_break` on the single preceding scalar in Unicode mode; the general branch restricts its ASCII fast check to `&prefix[win_start..pos]` when `pos - min_start <= 256` with 64-byte step ticking.
  - **R2-H3**: Added `next_grapheme_end_up_to_budgeted` and `next_grapheme_end_budgeted` in `unicode/grapheme.rs` charging `fwd_bytes / 64` steps even inside a single huge Zalgo cluster and early-stopping in O(1) once a cluster crosses `end` in `is_grapheme_boundary_after`, applied across `is_grapheme_boundary_after`, `unit_base_before`, and `match_lookbehind`.
  - **R2-H4**: Replaced repeated `hay[search_from..].find(needle)` restarts in `grapheme_index_of_inner` with a persistent O(1)-extra-space Crochemore-Perrin Two-Way overlapping matcher plus budgeted monotonic cluster stepping (guaranteeing O(hay.len() + needle.len()) comparisons on Zalgo, periodic combining, and Regional Indicator inputs), fixed cluster advancement on rejection, and updated `Builtin::StrIndexOf` to pass a step budget only when `self.remaining_step_budget()` is `Some(_)`.
  - **R2-H5**: Moved `scan_ops` increment and `max_scan_ops` check to the very top of `is_shallow_primitive_only` (before `is_primitive_scalar`) and enforced both `scan_ops > max_scan_ops` and `work.len() >= MAX_VISITS` prior to every `work.push` in `check_par_safety`.
  - **R2-H6**: Updated `compute_node_first_set` for `RxNode::Quant` to union `trailing_sep` (`%%`) `FirstSet`, `barrier_at_zero`, and `may_error_at_zero` whenever `body` is nullable and `max != Some(0)` for `min <= 1`.
- **Medium (`4/4` resolved)**:
  - **R2-M1**: Unconditionally aligned both `resync_floor` and `scan` to valid UTF-8 char boundaries in `Matcher::match_lookbehind`.
  - **R2-M2**: Charged `tick_bytes` for expanded capture copies in `push_checked` and `1 + k.len().min(name.len())` per `cap_trail` lookup in `append_expanded_replacement`.
  - **R2-M3**: Marked `checkpoints[line_idx + 1].dirty = true` on state change inside `IncrementalHighlighter::highlight_viewport` before breaking on `*step_budget == 0`.
  - **R2-M4**: Added `PortableRepArg` / `resolve_portable_rep_args` type-argument substitution across nested `PortableTypeExpr::Named` lookups in `portable_ty_pred_outcome_rep`, `portable_has_sealed_opaque_record_rep`, `ty_overlaps_untagged_record_pattern`, `portable_ty_overlaps_record_pattern`, `portable_ty_exact_lit_outcome`, and `portable_pat_can_match`.
- **Low (`3/3` resolved)**:
  - **R2-L1**: Added `tick_budget(step_budget)?` inside the `RxNode::ProtoDispatch` candidate loop in `compute_node_first_set`.
  - **R2-L2**: Updated `docs/embedding-rust.md` and `docs/reference.md` to document the 4-way `ParSafetyCheck` (`Clean`, `SharedMutOrCont`, `InputTooDeep`, `BudgetExceeded`).
  - **R2-L3**: Mirrored exact non-limit `ParseErrorKind` and `truncated_by` parity checks in `fuzz_smoke_5_regex_and_grammar_never_panic_or_hang`, completed a `32,000,064`-execution clean post-R2 release soak (`400,400,278` cumulative clean Wave 9b executions, 0 crashes), updated this log, and re-verified all 6 workspace gates.

---

## 7. Round 3 Independent Adversarial Re-Audit & Remediation (`14/14` Findings Resolved)

Fresh Round 3 independent read-only re-audit panels (**Panel A — Security & Infrastructure** and **Panel B — Rust FOSS Critic & Language Soundness**) produced **14 deduplicated findings** (`2C / 5H / 3M / 4L`). Every finding was fixed at root cause and locked down with permanent deterministic unit and integration regression tests:

- **Critical (`2/2` resolved)**:
  - **R3-C1**: Added budgeted, cycle-safe `Unifier::types_may_overlap` inspecting underlying `TypeDef::Alias`, `TypeDef::Contract`, and `TypeDef::Record` representations (including sealed `opaque` defs via `PortableRepArg` and `RepWalkCtx`), switched `lhs <: not inner` in `subtype.rs` to `!self.types_may_overlap(&res_lhs, &res_inner)`, guarded all raw `Ty::subtract` / `Ty::intersection` emptiness checks in `subtype.rs`, `check.rs`, and `narrow.rs` (`apply_intersection_arrows`, `refine_expr_ty_shallow`, and `infer_set_match_hybrid`) so `Ty::Named` is never treated as disjoint from its own runtime representation, and switched `apply_guard_narrowing_for_arm` in `narrow.rs` to `self.narrow_ty_by_exact_lit`. Locked down across all 4 Panel B counterexamples plus non-overlapping positive controls.
  - **R3-C2**: Handled `Ty::Neg(_)` / `PortableTypeExpr::Neg(_)` conservatively as potentially overlapping records and potentially inhabiting sealed opaque records across `ty_overlaps_untagged_record_pattern`, `portable_ty_overlaps_record_pattern`, `ty_has_sealed_opaque_record_rep`, `portable_has_sealed_opaque_record_rep`, and `filter_union_for_pattern` (unless the negated inner type provably covers all records), and switched `Ty::Intersection` / `PortableTypeExpr::Intersection` in record-overlap helpers from `.any(...)` to `.all(...)` (empty intersection conservatively `true`). Locked down across all 3 Panel B counterexamples plus `A | (not Int & not String)` and positive control `A | (Int & not 0)`.
- **High (`5/5` resolved)**:
  - **R3-H1**: Updated `Unifier::flatten_field_row` (and `flatten_effect_row`) to use `self.arena.row_vars.get(id.0)` preserving `tail = Some(id)` when absent, and eliminated all out-of-arena `RowVarId(usize::MAX)` fabrication in `portable_to_ty_with_rep_args` and `check_untagged_record_union_overlap_inner` by keeping open portable records as `PortableRepArg::Portable`.
  - **R3-H2**: Added linear-time alias/contract cycle validation (`portable_alias_has_cycle`) in `validate_type_decl` rejecting direct, mutual, and exponentially expanding `opaque type` aliases/contracts while preserving valid recursive `opaque type` ADTs, and threaded shared `RepWalkCtx` (`budget = 512` and active-alias `visited` cycle guard) across all representation walkers (`resolve_portable_rep_args`, `portable_to_ty_with_rep_args`, `portable_ty_pred_outcome_rep`, `portable_ty_exact_lit_outcome`, `portable_pat_can_match`, `portable_ty_overlaps_record_pattern`, and `types_may_overlap`).
  - **R3-H3**: Fixed `RxNode::Quant` zero-progress separator shortcuts and post-loop `trailing_sep` probing in both `probe_declarative_prefix` and `probe_seq_declarative` in `ltm.rs`, restoring exact LTM longest-token selection and `CompiledGrammar` vs uncompiled parity across all 3 Panel B counterexamples (`["a"?] ** 2 % "b" <missing> | "x"`, `["a"?] ** 2 % "bb" | "b"`, and `["a"?]+ %% "bb" | "b"`).
  - **R3-H4**: Replaced unbudgeted `next_unit_end`, `next_grapheme_end`, and `is_nfc_quick` calls across `matcher/mod.rs`, `matcher/engine.rs`, and `program.rs` with `next_unit_end_budgeted`, `next_grapheme_end_budgeted`, and `is_nfc_quick_budgeted`, ensuring huge single Zalgo clusters fail promptly with `RegexRuntimeError::StepBudgetExceeded`.
  - **R3-H5**: Added budgeted, pointer-deduplicated `Lambda::mutated_captures_budgeted` in `kikkoscript-common/src/lambda.rs` and cached per-`Arc<Lambda>` capture-mutation results (`visited_lambdas`) and constant-pool scans (`scanned_lambda_consts`) in `check_par_safety` (`host/par.rs`).
- **Medium (`3/3` resolved)**:
  - **R3-M1**: Bound `Pattern::As` aliases and validated `Pattern::Typed` annotations via `self.bind_pattern` in `infer_set_match_hybrid` Case 4, preserving Castagna literal exhaustiveness while fixing `| 0 as z -> z + 1` and rejecting `| (0 :: String) -> 1`.
  - **R3-M2**: Updated `Builtin::StrIndexOf` (`builtins/strings.rs`) to lease and commit op step budgets via `take_op_step_budget` / `commit_op_step_budget` whenever a step budget is active (matching `StrFoldCase`/`StrNfc` under `std.par`), preserving unbounded `grapheme_index_of` when no budget is configured.
  - **R3-M3**: Added 64-byte chunked `is_flat_ascii_budgeted` in `unicode/grapheme.rs` so `grapheme_index_of_budgeted` enforces `step_budget` before `hay.find(needle)` on flat-ASCII inputs.
- **Low (`4/4` resolved)**:
  - **R3-L1**: Replaced the unticked `lhs.is_ascii() && rhs.is_ascii()` pre-scan in `eq_param_strings_budgeted` (`matcher/mod.rs`) with a single budgeted byte-pair loop.
  - **R3-L2**: Unconditionally recorded `conflicts.insert(*span_key)` in the `None` arm of `Unifier::collect_field_slots` (`compiler/unify/mod.rs`), preventing open-row-before-closed-record intersections from emitting fixed slot indices.
  - **R3-L3**: Added `%` to the pattern alphabet and mirrored the partial-window `SliceContext` parity check in `fuzz_smoke_5_regex_and_grammar_never_panic_or_hang`.
  - **R3-L4**: Fixed `FloatArray` -> `F64Array` in `docs/reference.md`, updated `3-way` -> `4-way ParSafetyCheck` and refreshed shifted `compiled.rs` / `matcher/mod.rs` line citations in this log, completed a `21,500,048`-execution clean post-R3 release soak (`421,900,326` cumulative Wave 9b clean executions, 0 crashes), and re-verified all 6 workspace gates.

---

## 8. Round 4 Independent Adversarial Re-Audit & Final Remediation (`13/13` Findings Resolved)

Fresh Round 4 independent read-only re-audit panels (**Panel A — Security & Infrastructure** and **Panel B — Rust FOSS Critic & Language Soundness**) produced **13 deduplicated findings** (`4C / 3H / 4M / 2L`). Every finding was fixed at root cause and locked down with permanent deterministic unit and integration regression tests:

- **Critical (`4/4` resolved)**:
  - **R4-C1**: Added iterative AST node-counting budget helpers (`charge_ty_nodes` / `charge_ty_nodes_budget` in `unify/decls.rs` and `charge_ty_rep_nodes` / `charge_portable_rep_nodes` / `rep_args_from_tys` in `unify/hybrid/subtype.rs`) charged before every type-argument substitution clone in `resolve_type_expr`, `resolve_portable_type_expr_inner`, `portable_to_ty_with_rep_args`, `subst_portable_with_rep_args`, `resolve_portable_rep_arg`, and all rep-walk `Ty` argument conversions, plus DAG memoization in `portable_ty_contains_non_opaque_contract` and `is_unsealed_bidirectional_opaque`. Locked down against opaque `8^8` tuple, opaque `4^14` tuple, opaque `8^8` open-record, and transparent `8^8` alias DAGs.
  - **R4-C2**: Updated `concrete_types_disjoint` (`kikkoscript-common/src/ty.rs`) to return `false` whenever either operand is `Ty::Named(_, _)` so `Ty::intersection` and `Ty::subtract` never collapse `(() -> Secret) & (() -> Int)` or `(() -> S1) & (() -> S2)` to `Never` or drop `not` in `Secret & not Int` / `Int & not Secret`.
  - **R4-C3**: Updated `ty_covers_all_records` and `portable_ty_covers_all_records` (`unify/hybrid/narrow.rs`) to return `false` for `Ty::Record(_)` and `PortableTypeExpr::Record { .. }` so open record rows `{ .. }` with instantiable row variables never silence untagged or sealed opaque record overlap checks (locked down across `impl Probe { .. }` on `A | not a`, sealed `opaque type Secret-Alias = Hidden`, and unqualified `do x end`).
  - **R4-C4**: Treated callable subtypes (`Set`, `Keyword`, `:kw`, `Regex`, `EffectHandle`, bare-label `Variant`) as potentially overlapping `Ty::Function` across `ty_pred_outcome_inner`, `portable_ty_pred_outcome_rep`, `ty_exact_lit_outcome_inner`, `portable_ty_exact_lit_outcome`, `rep_view_may_overlap` (`unify/hybrid/subtype.rs`), and `concrete_types_disjoint` (`kikkoscript-common/src/ty.rs`). Locked down across all 5 Panel B callable counterexamples.
- **High (`3/3` resolved)**:
  - **R4-H1**: Replaced unticked O(N) ASCII pre-scans in `Matcher::match_literal` (`regex/matcher/mod.rs`) with 64-byte-chunked `bytes_is_ascii_budgeted` and a single-pass budgeted `:i` byte-pair loop, and enforced `self.tick()?`, `max_lookbehind_bytes`, `lit.len() <= pos`, and 64-byte-chunked flat-ASCII + suffix scanning in `Matcher::match_lookbehind` (`regex/matcher/engine.rs`).
  - **R4-H2**: Removed the `Pattern::As | Pattern::Typed` guard in `infer_set_match_hybrid` Case 4 (`unify/hybrid/narrow.rs`) so `bind_pattern` runs unconditionally for bare `Pattern::Lit` arms, rejecting `Secret | 1` and `(Secret -> Int) & (Int -> Int)` literal piercing outside the defining module while preserving valid `0 | 1`, `not 0`, and `not Secret` matches.
  - **R4-H3**: Updated `RxNode::Quant` `sep_score.terminated` handling in both `probe_declarative_prefix` and `probe_seq_declarative` (`regex/matcher/ltm.rs`) to credit `(after_sep, sep_score)` directly only when `*trailing_sep && count >= *min`, otherwise probing `body` at `after_sep` and crediting `(after_body, body_score)` only if `body` matches with `count + 1 >= *min`. Verified compiled == uncompiled parity across both Panel B counterexamples on `"abbb"` and `"abbba"`.
- **Medium (`4/4` resolved)**:
  - **R4-M1**: Added per-frame `applied_children: BTreeSet<usize>`, zero-clone cache-hit borrowing, `(child.captures.len() / 8).max(1)` capture-iteration charging, `Data::heap_identity()` compound deduplication (`seen_consts`), and pre-push budget + `MAX_CONST_STACK` (`65_536`) caps in `Lambda::mutated_captures_bounded_budgeted` (`kikkoscript-common/src/lambda.rs`).
  - **R4-M2**: Replaced unticked `s.is_ascii()` and `a == b` pre-scans in `unicode/norm.rs` with 64-byte-chunked `is_ascii_budgeted` and `bytes_eq_budgeted` and eliminated duplicate ASCII scanning in `normalize_core_budgeted` -> `is_nfc_quick_chars_budgeted`.
  - **R4-M3**: Added `visited_full_groups: HashSet<usize>` deduplication and under-lock pre-clone `scan_ops` / `MAX_VISITS` enforcement in `check_par_safety` (`host/par.rs`).
  - **R4-M4**: Updated `infer_set_match_hybrid` Case 6 (`unify/hybrid/narrow.rs`) to drop every union member covered irrefutably by `arm.pattern.item` when raw `Ty::subtract` is skipped, eliminating false non-exhaustive rejections on `(((Int, A) | (String, A)) -> Int) & ((Bool, A) -> Int)`.
- **Low (`2/2` resolved)**:
  - **R4-L1**: Moved `debit_grapheme_bytes(..., needle.len().saturating_mul(2), ...)` immediately above `TwoWaySearcher::new(needle.as_bytes())` in `unicode/grapheme.rs`.
  - **R4-L2**: Fixed `check_alias_cycle_in_portable` -> `portable_alias_has_cycle` in this log, verified all code line citations, completed a `21,500,048`-execution clean post-R4 release soak (`443,400,374` cumulative Wave 9b clean executions, 0 crashes), and re-verified all 6 workspace gates.

---

## 9. Round 5 Verification Verdict & 4-Round Circuit-Breaker Halt (`6` Remaining Deduplicated Findings)

Per the AFK Multi-Wave Orchestrator circuit breaker (capped at 4 audit-fix rounds per stage), fresh Round 5 independent verification panels (**Panel A — Security & Infrastructure R5** and **Panel B — Rust FOSS Critic & Language Soundness R5**) audited all Round 4 remediations:

- **Panel A (Security & Infrastructure R5)**: `VERDICT: FAIL (2C/0H/0M/0L)` — all regex/lambda/unicode/par/grapheme Round 4 remediations passed with zero High, Medium, or Low defects; 2 Critical compile-time type-resolution OOM siblings of R4-C1 remained.
- **Panel B (Rust FOSS Critic & Language Soundness R5)**: `VERDICT: FAIL (2C/3H/0M/0L)` — `R4-C2`, `R4-C3`, `R4-M4`, `R4-L2`, and all standing invariants passed with zero Medium or Low defects; 5 soundness/complexity/LTM defects remained (1 overlapping with Panel A).

### Remaining 6 Deduplicated Blockers (Preserved on Local Branch `wave9b-r1-r4-checkpoint`, Wave 9b Not Ticked Complete)

1. **`[Critical]` R5-C1 (Panel A #1) — Unmetered AST-node distribution cloning in `Ty::intersection` and `Ty::subtract`**:
   - **Locations**: `crates/kikkoscript-common/src/ty.rs:346-355, 396-409, 461-515, 664-754`, `crates/kikkoscript/src/compiler/unify/decls.rs:45, 295-301, 480, 744-752`, `crates/kikkoscript/src/compiler/unify/hybrid/subtype.rs:756-772`.
   - **Defect**: `intersection_depth` decrements `budget` by branch count rather than cloned AST node count (`flat.iter().cloned()`), so 3 nested 7-way union-intersection layers amplify a 310-byte annotation by `128^3` into `> 512 MiB` OOM in `3.69s` on `kk repl --sandbox`.
   - **Required Fix**: Convert `intersection_depth` and `subtract_depth` budgets to cumulative cloned-node budgets via bounded iterative `ty_node_count_capped`, and charge materialized `Ty::intersection`/`Ty::neg` outputs against `resolve_type_budget` (`decls.rs`) and `RepWalkCtx` (`subtype.rs`).

2. **`[Critical]` R5-C2 (Panel A #2 + Panel B #3) — Unbudgeted `Unifier::resolve_portable_ty_pure` and 4 trait-resolution callers**:
   - **Locations**: `crates/kikkoscript/src/compiler/unify/traits.rs:2756-2875, 2949-2972, 3247-3270, 3349-3372, 4071-4094`.
   - **Defect**: `resolve_portable_ty_pure` clones `param_tys` and expands transparent aliases / nested nominal record fields without a shared node budget or `visited` cycle guard, allowing single-hop `4096 * 4096` or multi-hop `8^8` (`16.7M+` `Ty` nodes) OOM in ~1.2s inside `impl_targets_overlap_with` / `match_impl_target` / `tys_compat_approx` / `compat_with_vars`.
   - **Required Fix**: Thread a shared `RepWalkCtx` (cumulative node budget + `visited` cycle guard) across all 4 trait-resolution entrypoints and into `resolve_portable_ty_pure`, charging `charge_ty_rep_nodes` before `Var` clones and on `Intersection`/`Neg` outputs, failing closed on exhaustion.

3. **`[Critical]` R5-C3 (Panel B #1) — Callable ADT / struct-variant constructors (`Data::Label(tag, Unit)` statically `Ty::Function`) missed in pattern overlap & `rep_view_may_overlap`**:
   - **Locations**: `crates/kikkoscript/src/compiler/unify/hybrid/narrow.rs:1231-1382, 1499-1689`, `crates/kikkoscript/src/compiler/unify/hybrid/subtype.rs:2458-2467`.
   - **Defect**: Unapplied payload-taking constructors (`Some`, `Box`) have runtime value `Data::Label(tag, Data::Unit)` and static type `Ty::Function`; `pat_can_match_ty_conservative_inner` / `portable_pat_can_match` return `false` for `Function` on `Pattern::Label` and struct-variant `Pattern::Record`, and `rep_view_may_overlap` omits `Concrete::AdtDef(_) | Concrete::BuiltinAdt(_)` against `Concrete::Function`, allowing live Runtime Type/Field Errors on `(Int -> Option Int) | Option Int` (`f Some`), `({ val :: Int } -> Shape) | Shape` (`f Box`), and `not (Option Int)` (`f Some`).
   - **Required Fix**: Return `true` for `Function` in `pat_can_match_ty_conservative_inner` and `portable_pat_can_match` on `Pattern::Label` and struct-variant `Pattern::Record`, and add `Concrete::AdtDef(_) | Concrete::BuiltinAdt(_)` to `(Concrete::Function, other)` in `rep_view_may_overlap`.

4. **`[Critical]` R5-C4 (Panel B #2) — Transparent open-record parametric alias DAG bypasses `charge_ty_nodes_budget` and hangs unmemoized `ty_contains_eff_rv`**:
   - **Locations**: `crates/kikkoscript/src/compiler/unify/decls.rs:80-81, 356-423, 519-520`, `crates/kikkoscript/src/compiler/unify/infer.rs:3544-3589, 3697-3713`.
   - **Defect**: Open records lower to a 1-node `Ty::Var(id)` referencing `RecordConstraint` in `self.arena.ty_vars`, so an 8-layer open-record alias DAG (`R1..R8`) bypasses `charge_ty_nodes_budget` and hangs `close_covariant_closed_effect_candidates::ty_contains_eff_rv` exponentially (>4s timeout at 100% CPU).
   - **Required Fix**: Thread `visited: &mut HashSet<TyVarId>` into `ty_contains_eff_rv` (linear in `ty_vars.len()`), and pass `&self.arena.ty_vars` into `charge_ty_nodes` / `charge_ty_nodes_budget` so `RecordConstraint` fields/homogeneous types for `Ty::Var(id)` are charged against `resolve_type_budget`.

5. **`[High]` R5-H1 (Panel B #4) — `bind_pattern` for `Pattern::Lit` on `Ty::Intersection` pierces sealed `opaque type`**:
   - **Location**: `crates/kikkoscript/src/compiler/unify/infer_effects.rs:633-647`.
   - **Defect**: `bind_pattern` accepts `Pattern::Lit` against `Ty::Intersection` via `ty_exact_lit_outcome` (which peeks through sealed opaque aliases), letting `f :: (Secret & not "x") -> Int` match `| 0 -> 99` on sealed `opaque type Secret = Int` outside its defining module.
   - **Required Fix**: Require `ex` to satisfy every positive conjunct without peeking through sealed opaque types (via speculative `check_subtype(&ex, &res_exp, span)` or transparent positive-conjunct checking) so `Int & not 0` succeeds while `Secret & not "x"` is rejected.

6. **`[High]` R5-H2 (Panel B #5) — `ltm.rs` `RxNode::Quant` probes `body` past procedural barriers in `sep` and drops shorter declarative `AltLongest` separator branches**:
   - **Locations**: `crates/kikkoscript-common/src/regex/matcher/ltm.rs:440-477, 738-776`.
   - **Defect**: Clearing `terminated = false` on `sep_score` probes past true procedural barriers (`::`, `:::`, lazy quantifiers) inside `sep` (mis-selecting `"a"+ % ["b" "x"*? "c"] | "ab"` and `"a"+ % ["b" :: "c"] | "ab"` on `"aba"`), and taking only the longest branch of declarative `AltLongest` separators drops `"b"` in `"a"+ % ["b" | "ba"] | "ab"` on `"aba"`.
   - **Required Fix**: Separate procedural barriers (`terminated: bool`) from multi-match declarative ambiguity (`ambiguous: bool`) in `LtmScore`; never probe `body` past a procedural barrier inside `sep`; for purely declarative `ambiguous` separators (`!terminated`), probe `body` across matching declarative separator branches (bounded by `cps_depth` / `tick`).

### Disposition

All 63 Round 1–4 fixes, 166 curated seeds, `443,400,374` clean soak executions, and 582 passing workspace tests (all 6 Section 2 gates green) are preserved cleanly on local branch `wave9b-r1-r4-checkpoint`. `master` remains at the last fully verified dual-`PASS` commit (`fd9c20c`, Wave 8b) plus the read-only Stage 3 Wave 11 Dossier and Morning Briefing. Wave 9b checkboxes in `docs/roadmap-waves.md` remain unchecked until a targeted follow-up pass resolves these 6 Round 5 findings and obtains dual `VERDICT: PASS (0C/0H/0M/0L)`.
