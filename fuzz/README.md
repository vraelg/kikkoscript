# KikkoScript Continuous Fuzzing Suite (`fuzz/`)

Standalone `cargo-fuzz` workspace targeting 10 security-critical and
differential attack surfaces across the compiler, VM, regex/grammar engine,
formatter, `.ii` data format, `kk lsp` JSON-RPC protocol, and `.kkb` v2
bytecode decoder.

## Core Targets (6)

1. `fuzz_lex_read` — Lexer + delimiter Reader + token-stream formatter panic/hang freedom.
2. `fuzz_parse_expand` — Macro Expander + Pratt Parser + Desugarer + Hoister + bytecode verification.
3. `fuzz_typecheck` — Hybrid B + Castagna type checker + sandboxed `Host::eval_source` (both with and without bounded macros).
4. `fuzz_bytecode_verify_vm` — Differential bytecode verifier + bounded `Fiber::eval` + `.kkb` v2 round-trip (any bytecode accepted by `Lambda::verify_detailed` must execute without panicking).
5. `fuzz_regex_grammar` — Raku S05 regex compiler (`&`, `&&`, `~` goal-matching, flags), backtracking matcher, bounded replacer, left-recursion checker, and traced vs untraced `parse_grammar` equivalence.
6. `fuzz_format_idempotent` — Formatter crash freedom, syntax preservation, and strict idempotency (`fmt(fmt(x)) == fmt(x)`).

## Differential & Protocol Oracles (4)

7. `fuzz_diff_format_eval` — Formatter semantic equivalence (`eval(s) == eval(format(s))`).
8. `fuzz_diff_separate_compile` — Separate-compilation (`ModuleCache`) vs whole-program (`compile_module_tree_checked`) and cached vs uncached prelude module equivalence.
9. `fuzz_diff_ii_roundtrip` — Wave 4 `.ii` inert data format `parse -> stringify / stringify_pretty / format -> parse` round-trip, canonicalization, budget caps, and `IIValue <-> Data` parity.
10. `fuzz_lsp_and_kkb` — Malformed LSP JSON-RPC stream fuzzing (`run_lsp_stream_in_memory` + valid emitted framing) and raw + SHA-256-re-signed untrusted `.kkb` v2 bytecode decoding/verification.

## Curated Seed Corpora (`fuzz/corpus/`)

Each target ships Wave 1–8 refreshed seed inputs under `fuzz/corpus/<target>/`
covering lowercase booleans (`true`/`false`), `#:ns{}` namespaced maps, `#_`
discards, dedenting heredocs (`"""..."""` / `'''...'''`), `${= ... =}` custom
delimiters, Raku S05 `&`/`&&`/`~` grammars, `trait Arith`, `std.ii`, `std.spec`,
deferred `~~` (`Accepts`), multi-module `@pub`/`use` diamonds, LSP JSON-RPC
sequences, and `.kkb` v2 payloads.

## Running with `cargo-fuzz` (nightly Rust, `>= 10^8` CI/Soak Split)

```bash
# Quick local sanity pass (300s per target)
for t in fuzz_lex_read fuzz_parse_expand fuzz_typecheck \
         fuzz_bytecode_verify_vm fuzz_regex_grammar fuzz_format_idempotent \
         fuzz_diff_format_eval fuzz_diff_separate_compile \
         fuzz_diff_ii_roundtrip fuzz_lsp_and_kkb; do
  cargo +nightly fuzz run "$t" "fuzz/corpus/$t" -- -max_total_time=300
done

# Full >= 10^8 execution soak (distributed across 10 nightly/CI workers, ~10^7+ runs each)
cargo +nightly fuzz run fuzz_lex_read fuzz/corpus/fuzz_lex_read -- -runs=25000000 -jobs=4
cargo +nightly fuzz run fuzz_bytecode_verify_vm fuzz/corpus/fuzz_bytecode_verify_vm -- -runs=25000000 -jobs=4
cargo +nightly fuzz run fuzz_regex_grammar fuzz/corpus/fuzz_regex_grammar -- -runs=20000000 -jobs=4
cargo +nightly fuzz run fuzz_diff_ii_roundtrip fuzz/corpus/fuzz_diff_ii_roundtrip -- -runs=20000000 -jobs=4
cargo +nightly fuzz run fuzz_lsp_and_kkb fuzz/corpus/fuzz_lsp_and_kkb -- -runs=10000000 -jobs=4
```

## Offline CI Smoke Mirror

Every `cargo test --workspace` and `nix flake check` runs:
- `crates/kikkoscript/tests/integration/fuzz_smoke.rs` (the 6 core targets)
- `crates/kikkoscript/tests/integration/wave9_differential_oracles.rs` (differential oracles 1–3 + `.kkb` v2 oracle 4b)
- `crates/kikkoscript-cli/tests/integration/wave9_lsp_fuzz.rs` (malformed LSP JSON-RPC oracle 4a)
- `crates/kikkoscript/tests/integration/soundness_fuzzer.rs` (Hybrid B progress & preservation fuzzer)
