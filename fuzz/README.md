# KikkoScript Continuous Fuzzing Suite (`fuzz/`)

Standalone `cargo-fuzz` workspace targeting the 6 security-critical attack
surfaces identified in the December 2026 security audit:

1. `fuzz_lex_read` — Lexer + delimiter Reader panic/hang freedom.
2. `fuzz_parse_expand` — Macro Expander + Pratt Parser + Desugarer + Hoister panic/hang freedom.
3. `fuzz_typecheck` — Hybrid B + Castagna type checker + sandboxed `Host::eval_source`.
4. `fuzz_bytecode_verify_vm` — Differential bytecode verifier + bounded `Fiber::eval` (any bytecode accepted by `Lambda::verify_detailed` must execute without panicking).
5. `fuzz_regex_grammar` — Raku S05 regex compiler, backtracking matcher, bounded replacer, and grammar tracer.
6. `fuzz_format_idempotent` — Formatter crash freedom and strict idempotency (`fmt(fmt(x)) == fmt(x)`).

## Running with `cargo-fuzz` (nightly Rust)

```bash
cargo +nightly fuzz run fuzz_bytecode_verify_vm -- -max_total_time=300
cargo +nightly fuzz run fuzz_regex_grammar -- -max_total_time=300
cargo +nightly fuzz run fuzz_typecheck -- -max_total_time=300
```

## Offline CI Smoke Mirror

Every `cargo test --workspace` and `nix flake check` runs
`crates/kikkoscript/tests/fuzz_smoke.rs`, exercising the exact same 6 invariants
deterministically offline via `proptest`.
