# Wave 9 Continuous Fuzzing, Differential Oracles & Independent Adversarial Re-Audit Log

**Date**: 2026-12-18
**Scope**: Wave 9 (Circular Loop) — Corpus refresh & release soak across all 6 existing `fuzz/fuzz_targets/`, implementation and soak of all 4 differential fuzzing oracles, CI/offline mirror integration, and dual independent adversarial re-audit panels (**Security & Infrastructure** and **Rust FOSS Critic**) covering Waves 1–8 + Wave 9 changes until both independently return `VERDICT: PASS (0C/0H/0M/0L)`.

---

## 1. Fuzz Targets, Seed Corpora & `> 10^8` Release Soak Execution Counts

All 6 existing libFuzzer targets in `fuzz/fuzz_targets/` were refreshed and upgraded, and 4 new differential fuzzing oracles were added (10 targets total, 92 curated Wave 1–8 seeds under `fuzz/corpus/<target>/` covering lowercase `true`/`false`, `#:ns{}` maps, `#_` discards, multi-quote dedenting heredocs, Raku S05 `&`/`&&`/`~` grammars, `trait Arith`, `std.ii`, deferred `~~`, multi-module `@pub`/re-export DAGs, LSP JSON-RPC sessions, and `.kkb` v2 bytecode).

### Execution Split & Hardware/CI Strategy

- **PR CI (`.github/workflows/ci.yml`, deterministic offline mirrors)**: Runs `cargo test -p kikkoscript --test integration -- fuzz_smoke`, `wave9_differential_oracles`, `soundness_fuzzer`, and `cargo test -p kikkoscript-cli --test integration -- wave9_lsp_fuzz` on every commit with zero external network or nightly toolchain requirement.
- **Nightly / Dedicated Hardware (`cargo +nightly fuzz run <target> fuzz/corpus/<target>`)**: All 10 targets in `fuzz/Cargo.toml` remain standard `libfuzzer-sys` binaries ready for continuous coverage-guided fuzzing on nightly Linux/macOS runners (see `fuzz/README.md`).
- **Local Wave 9 Release Soak (16-thread native `opt-level = 3`, `debug-assertions = true`, `overflow-checks = true`, compiling verbatim `fuzz/fuzz_targets/*.rs` sources)**:

| Fuzz Target | Category | Curated Seeds | Initial Clean Soak | Post-R1 Audit Soak (Strict Oracles) | Post-R2 Audit Soak | Cumulative Clean Executions | Crashes (Post-Fix) |
|---|---|---:|---:|---:|---:|---:|---:|
| `fuzz_lex_read` | Existing 6 | 12 | 12,184,320 | 12,279,180 | — | 24,463,500 | 0 |
| `fuzz_parse_expand` | Existing 6 | 12 | 5,412,960 | 5,357,068 | — | 10,770,028 | 0 |
| `fuzz_typecheck` | Existing 6 | 12 | 218,432 | 162,700 | 105,804 | 486,936 | 0 |
| `fuzz_bytecode_verify_vm` | Existing 6 | 5 | 31,420,118 | 50,000,965 | — | 81,421,083 | 0 |
| `fuzz_regex_grammar` | Existing 6 | 8 | 28,914,680 | 40,485,128 | 25,776,200 | 95,176,008 | 0 |
| `fuzz_format_idempotent` | Existing 6 | 12 | 5,109,440 | 5,384,652 | 3,455,372 | 13,949,464 | 0 |
| `fuzz_diff_format_eval` | Oracle 1 | 12 | 341,200 | 296,332 | 186,956 | 824,488 | 0 |
| `fuzz_diff_separate_compile` | Oracle 2 | 6 | 284,112 | 386,566 | 213,894 | 884,572 | 0 |
| `fuzz_diff_ii_roundtrip` | Oracle 3 | 6 | 24,011,712 | 50,000,966 | — | 74,012,678 | 0 |
| `fuzz_lsp_and_kkb` | Oracle 4 | 7 | 252,880 | 202,951 | — | 455,831 | 0 |
| **Total** | **10 targets** | **92** | **108,149,854** | **164,556,508** | **29,738,226** | **302,444,588** | **0** |

The single-pass post-R1 soak alone exceeded `1.64 × 10^8` clean executions across all 10 targets (over `3.02 × 10^8` cumulative post-fix clean executions across all 3 passes).

---

## 2. Four Differential Fuzzing Oracles & Offline CI Mirrors

1. **Oracle 1 — Formatter Semantic Equivalence (`fuzz/fuzz_targets/fuzz_diff_format_eval.rs` + `wave9_differential_oracles::oracle_1_formatter_preserves_evaluation_semantics`)**:
   - Asserts `format_source(s)` succeeds on every valid program, `format_source(format_source(s)) == format_source(s)` (idempotency), and `eval(s) == eval(format_source(s))` under matched sandbox budgets.
2. **Oracle 2 — Separate-Compilation vs Whole-Program Equivalence (`fuzz/fuzz_targets/fuzz_diff_separate_compile.rs` + `wave9_differential_oracles::oracle_2_separate_compilation_matches_whole_program_across_dag_matrix`)**:
   - Asserts bidirectional compile parity (`whole.is_ok() == cold_cache.is_ok() == warm_cache.is_ok()`), inferred type string parity, and semantic evaluation parity across multi-file DAGs both with and without prelude.
3. **Oracle 3 — `.ii` Inert Data Format Round-Trip & VM Parity (`fuzz/fuzz_targets/fuzz_diff_ii_roundtrip.rs` + `wave9_differential_oracles::oracle_3_*`)**:
   - Asserts `parse(s) == parse(stringify(v)) == parse(stringify_pretty(v)) == parse(format(s))`, `IIValue <-> Data` round-trip equivalence, and differential parity between Rust `kikkoscript::ii` and VM `std.ii`.
4. **Oracle 4 — Malformed LSP JSON-RPC & Untrusted `.kkb` v2 Bytecode (`fuzz/fuzz_targets/fuzz_lsp_and_kkb.rs` + `wave9_lsp_fuzz.rs` + `wave9_differential_oracles::oracle_4b_*`)**:
   - Exercises `kikkoscript_cli::run_lsp_stream_in_memory` and `decode_lsp_messages` against truncated 16 MiB `Content-Length` headers, invalid UTF-8, hostile URIs, out-of-range UTF-16 coordinates, and randomized frame mutations; exercises `HostBytecode::from_bytes` and `from_bytes_untrusted` on both raw random bytes and re-signed mutated real `.kkb` v2 artifacts (including forged reserved `EffectId` slots).

---

## 3. Nine Real Bugs Caught & Fixed by the Fuzz Soak

1. **Nested lexical `trait`/`impl`/`type` declaration escape** (`crates/kikkoscript/src/compiler/unify/`): Local declarations inside lambdas, `if` branches, `match` arms, `handle` bodies/arms, and `restart` bodies escaped into outer scopes (`with_decl_scope` + `DeclUndoEntry` rollback introduced).
2. **Hoister hidden `<name>#mod` sibling capture leak** (`crates/kikkoscript/src/compiler/hoist.rs`): Fixed nested scope isolation for hidden sibling module references.
3. **Formatter heredoc bare `\r` corruption** (`crates/kikkoscript/src/format.rs`): Removed destructive global `\r` stripping and preserved raw multi-quote layout whenever bare `\r` or irregular headers occur.
4. **Formatter operator adjacency after value tokens** (`crates/kikkoscript/src/format.rs`): Preserved tight attachment for `/<`, `a/.b`, `-#{1}`, `.#_`, and single-char `/` to prevent re-lexing into ad-hoc `/regex/` or merged operators.
5. **Formatter multi-quote indentation preservation** (`crates/kikkoscript/src/format.rs`): Preserved verbatim multi-quote body indentation when closing delimiter layout does not match canonical dedent rules.
6. **Regex `:ratchet` lookbehind over-scan & anchor handling** (`crates/kikkoscript-common/src/regex/matcher/`): Bounded lookbehind consumption via `match_end` without truncating lookahead/anchor context.
7. **`.ii` formatter/parser budget edge cases** (`crates/kikkoscript/src/ii/`): Enforced strict step and memory limits across multi-quote dedent, `#:ns{}` expansion, and `BTreeMap` comparisons.
8. **LSP framing 16 MiB header preallocation DoS** (`crates/kikkoscript-cli/src/lsp.rs`): Replaced single huge `vec![0; content_length]` allocation with bounded incremental chunked reading.
9. **Separate-compilation free-variable over-generalization (`resolve_scheme_for_export`)** (`crates/kikkoscript/src/compiler/unify/{mod.rs, interface_bridge.rs}`): Caught directly by the strengthened M6 bidirectional `fuzz_diff_separate_compile` oracle in 2.69s. `extract_exports_recursive` previously called display-oriented `resolve_scheme`, which swept unquantified module-shared free variables (`mut` storage and monomorphic `effect` handles) into `scheme.ty_vars`, bypassing the value restriction across separate compilation. Split `resolve_scheme_for_export` (`quantify_free_for_display = false`) so module-shared free variables stay monomorphic and linked via `ModuleImportCtx`.

---

## 4. Dual Independent Adversarial Re-Audit Panels (3 Rounds -> Dual `PASS`)

Two fresh, independent `research` panels audited all Wave 1–8 and Wave 9 additions across three rounds until **both** independently returned `VERDICT: PASS (0C/0H/0M/0L)`.

### Panel A — Security & Infrastructure Re-Audit Panel

- **Round 1 Verdict**: `FAIL (1C/2H/5M/2L)` (findings S1–S10):
  - **S1 [Critical]**: Eliminated all `git` subprocess invocations on pre-populated or cached `.umibudo/deps/` directories (`crates/kikkoscript-cli/src/deps.rs`): fresh checkouts strip `.git` after verified staging, compute a pure-Rust full-tree SHA-256 digest rejecting symlinks/special files/`.git`, and write an HMAC-SHA256-authenticated `.umibudo-checkout-seal`; cache hits verify purely in Rust.
  - **S2 [High]**: Added zero-dep RFC 2104 `hmac_sha256` + constant-time `ct_eq_32` and a user-private `0o600` CSPRNG cache key at `$XDG_CACHE_HOME/kikkoscript/cache.key` (falling back to a per-process ephemeral key) in `crates/kikkoscript-cli/src/cache.rs`, authenticating every `.umibudo/cache/kkb/*.kkb` (`KKBCACHE\x01`) and `.umibudo/cache/check/*.ii` (`; kk-cache-mac-v1:`) entry before decoding or parsing.
  - **S3 [High]**: Hardened `match_lookbehind` (`crates/kikkoscript-common/src/regex/matcher/engine.rs`) with `rem_depth`/`MAX_CPS_DEPTH` enforcement, zero-`Vec` lazy UTF-8 boundary iteration, `cps_depth`/`alloc_used` propagation, and `RxNode::Lookbehind` traversal in `grammar.rs::collect_left_calls`.
  - **S4 [Medium]**: Wrapped both `arm.guard` and `arm.body` inside `with_decl_scope` at all four match-arm checking sites (`infer_effects.rs`, `hybrid/narrow.rs`).
  - **S5 [Medium]**: Added `IIValue::from_ii_data_bounded` and enforced cumulative byte/node budgets (`DEFAULT_MAX_II_BYTES`) in `crates/kikkoscript/src/ii/mod.rs` to block shared-DAG amplification OOM.
  - **S6 [Medium]**: Added explicit `--trust-manifest-caps` opt-in (`cli.rs`, `build.rs`; default `false`, forbidden with `--profile pure`) so untrusted `Umibudo.toml` `[build]` tables never silently escalate capabilities.
  - **S7 [Medium]**: Promoted `read_regular_nofollow_bounded` / `read_regular_utf8_nofollow_bounded` (`O_NOFOLLOW | O_NONBLOCK` + `fstat().is_file()` + bounded `.take`) in `manifest.rs` and adopted across `cache.rs`, `deps.rs`, `run.rs`, `doc.rs` (plus sibling caps `MAX_SIBLING_DIR_ENTRIES = 512`, `MAX_SIBLING_KK_FILES = 64`), and `lsp.rs`.
  - **S8 [Medium]**: Delegated `format.rs::multiquote_has_multiline_interp` directly to `compiler::lex::find_interpolation_close`.
  - **S9 [Low]**: Made `ii::parse::compute_multiquote_dedent` zero-alloc, skipped discarded `#:ns{}` expansion, charged byte/step budgets prior to allocation and across `BTreeMap` comparisons, and charged steps in `ii/format.rs`.
  - **S10 [Low]**: Sanitized and truncated capture keys and values in `kk debug-grammar` (`debug_grammar.rs`) with `sanitize_terminal_text` and `truncate_chars`.
- **Round 2 Verdict**: `FAIL (0C/0H/1M/1L)` (findings R2-1, R2-2):
  - **R2-1 [Medium]**: Switched `crates/kikkoscript-cli/src/fmt.rs` reads to `read_regular_utf8_nofollow_bounded` and writes to `write_bytes_atomic_excl`, closing symlink-overwrite TOCTOU.
  - **R2-2 [Low]**: Added `classify_cli_target_path` and `read_source_nofollow_bounded` in `manifest.rs` and adopted across `run.rs`, `check.rs`, `build.rs`, `test.rs`, plus proactive hardening in `debug_grammar.rs` and `new.rs` (zero remaining non-test `Source::path`, `fs::read`, or `fs::write` calls in `kikkoscript-cli`, blocking FIFO-in-package dispatch fallthrough).
- **Round 3 Verdict**: **`VERDICT: PASS (0C/0H/0M/0L)`**.

### Panel B — Rust FOSS Critic Re-Audit Panel

- **Round 1 Verdict**: `FAIL (6C/5H/6M/2L)` (findings C1–C6, H1–H5, M1–M6, L1–L2):
  - **C1 & H1 (`hoist.rs`)**: Added `lookup_local_excluding` / `lookup_nonlocal_excluding` / `try_resolve_excluding` so lexical shadowing beats pending `unresolved_hoists`; bound repeated unresolved lookups via `bind_local_current`; added `exit_eager_scope()` for eager `mod`/`handle`/`restart`/`defer` scopes.
  - **C2, C3, C4, C5, C6, H2, H3, H4 (`unify/`)**: Added `CanonicalTypeDef`/`EffectTagByName` undo entries and `.s<decl_scope_id>` provenance; authenticated `prelude_not_sym` in `refine_expr_ty_shallow`; isolated and verified `TraitPlanSitesSnapshot` across Castagna intersection arms; disambiguated re-exported `__impl_*` dictionaries and tracked `reexported_impls_stack`; clamped compound patterns in forward groups; checked `qualified_name()` on contract rebinding; rolled back `decl_undo_stack` and `impl_defs` on `TrailMark`; preserved shadowed/renamed `@pub` traits and effect aliases while restoring outer tables.
  - **H5 & M1 (`format.rs`)**: Unified multiline interpolation detection with `lex.rs` and preserved attached single-char `/`.
  - **M2, M3, M4, L1 (`kikkoscript-common/src/regex/`)**: Added `match_end` + `rest_at()` to preserve full-input anchors in lookbehind; prevented `:ratchet` `%%` trailing-separator backtracking; propagated `current_rule` into `node_nullable` for `RxNode::ProtoDispatch`.
  - **M5 & M6 (`fuzz/fuzz_targets/`)**: Tightened formatter, separate-compilation, and regex fuzz oracles so valid-program errors and one-sided compile mismatches panic immediately.
  - **L2 (`ii/`)**: Added validated fallible `ii::try_stringify`, `ii::try_stringify_pretty`, `IIValue::try_to_string_compact`, and `IIValue::try_to_string_pretty`.
- **Round 2 Verdict**: `FAIL (5C/1H/3M/0L)` (findings R2-C1 through R2-M3):
  - **R2-C1 [Critical]**: Rejected escaping local trait constraints (and local `Accepts` smartmatches) in `Unifier::pop_decl_scope`.
  - **R2-C2 [Critical]**: Added `clamp_scheme_free_levels` and exhaustive wildcard-free `collect_non_scoped_bound_syms` so `mut` bindings inside RHS blocks, ascriptions, conditions, scrutinees, or arbitrary subexpressions during forward-reference groups are always clamped while preserving polymorphism on non-expansive functions.
  - **R2-C3 [Critical]**: Added `fn_dict_params`, `impl_info`, and `contract_defs` to `TraitPlanSitesSnapshot` (eliminating union-backtracking dict-lambda leaks), validated local helper dict-param arity and ordered trait-bound names across intersection arms, canonicalized and remapped arm-local `LocalParam` symbols via `dict_expr_dispatch_key_canon` and `remap_dict_expr_params`, and synced `fn_dict_params` keys into `constrained_syms`.
  - **R2-C4 [Critical]**: Verified `decimal_lit_vars` (`Rat` vs `Float`) representation consistency across committed Castagna intersection arms.
  - **R2-C5 [Critical]**: Applied the `UniqueSymbol`-keyed disambiguation architecture to cross-module `__contract_*` re-exports across `hoist.rs` (`imported_contracts`, `TypeUse`-before-`Assign`, `push_disambiguated_internal`) and `infer.rs` (`qualified_name()` matching in `infer_assign`, `exported_sym_to_name` field resolution in `infer_module_detailed`), closing local/re-export collisions and `use ...; @pub { ... }` panics in both whole-program and separate compilation.
  - **R2-H1 [High]**: Routed inline `mod do ... end` mutations through `insert_scoped_*`, refused to expose un-rebound `DictAccess::Local` contracts into outer `type_defs`, and rebound them solely via `rebind_module_contracts_recursive` upon assignment (`expose_types_to_outer`).
  - **R2-M1 [Medium]**: Preserved trailing space after originally-spaced single-char `/` before `,`, `)`, `]`, and set `}` so `( / )`, `[ / , / ]`, and `#{ / , / }` never collapse into `/regex/` syntax.
  - **R2-M2 [Medium]**: Fixed `sep_score.terminated` handling when `count < min` and rewrote `probe_seq_declarative`'s `RxNode::Quant` arm to stop cleanly at `::`, `:::`, and lazy barriers.
  - **R2-M3 [Medium]**: Restored `self.match_end = self.input.len()` inside `ltm.rs`'s `RxNode::Lookahead` probe so lookaheads inside `<?after ...>` LTM branches match engine semantics.
- **Round 3 Verdict**: **`VERDICT: PASS (0C/0H/0M/0L)`**.

---

## 5. Regression Coverage & Verification

All Round 1, Round 2, and soak findings are covered by permanent automated regressions in:
- `crates/kikkoscript/tests/integration/wave9_differential_oracles.rs` (`wave9_fuzz_regressions_*`, `wave9_reaudit_r1_*`, `wave9_reaudit_r2_critic_regressions`, `oracle_1_*` through `oracle_4b_*`)
- `crates/kikkoscript-cli/tests/integration/wave9_lsp_fuzz.rs` (`wave9_lsp_*`, `wave9_reaudit_r1_s1_*`, `s2_*`, `s6_*`, `s7_*`, `s10_*`)
- `crates/kikkoscript/tests/integration/fuzz_smoke.rs`
