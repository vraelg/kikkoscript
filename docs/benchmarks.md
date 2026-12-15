# KikkoScript Performance Benchmarks

KikkoScript ships a zero-dependency benchmark harness in [`crates/kikkoscript/benches/vm_bench.rs`](../crates/kikkoscript/benches/vm_bench.rs) covering compiler startup, bytecode VM throughput, Perceus FBIP copy-on-write container reuse, `#![no_std]` RFC 8259 `std.json`, Raku S05 record grammars, zero-copy `Span-Node` Nix parsing, and cooperative `std.concurrency` queues.

## Running Benchmarks

```bash
cargo bench -p kikkoscript --bench vm_bench
```

Inside the Nix development shell:

```bash
nix develop --command cargo bench -p kikkoscript --bench vm_bench
```

## Memory Layout & Footprint Invariants

Checked statically at compile time and runtime in every benchmark invocation and test suite:

| Metric | Measured Value | Budget / Invariant |
| --- | --- | --- |
| `size_of::<kikkoscript_common::Data>()` | `24 bytes` | `<= 24 bytes` |
| `size_of::<kikkoscript::vm::slot::Slot>()` | `24 bytes` | `<= 32 bytes` |
| `target/release/kk` binary size (Linux `aarch64`, unstripped) | `5.1 MiB` | Zero external runtime crates across all 4 crates |

## Release Measurements (Waves 4–7 vs. v2.1 Baseline)

Measured on Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized release profile, commit `21cf70e` + Wave 8 `lex.rs` composite char-class fix):

| Benchmark | Iterations | v2.1 Baseline | Waves 4–7 | Speedup | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `4,836.3 us` | `4,425.5 us` | `1.09x` | `226.0 / s` | First-touch `prelude.kk` baseline initialization |
| `prelude_warm_typecheck` | 100 | `201.0 us` | `158.4 us` | `1.27x` | `6,315.0 / s` | Cached post-prelude `Hoister` + `Unifier` clone (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `1,884.0 us` | `747.2 us` | `2.52x` | `1,338.3 / s` | Cached prelude AST + full compilation to `Closure` |
| `vm_fib_24` | 10 | `24,554.4 us` | `16,781.9 us` | `1.46x` | `59.6 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls; `Opcode::CallSelf`) |
| `vm_tco_sum_50k` | 20 | `10,927.4 us` | `7,760.9 us` | `1.41x` | `128.9 / s` | 50,000 tail-recursive calls (`~155 ns` / iter; `Opcode::TailCallSelf`) |
| `fbip_cow_list_push_5k_unique` | 30 | `2,939.0 us` | `1,269.6 us` | `2.31x` | `787.7 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~254 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `1,420.7 us` | `1,112.9 us` | `1.28x` | `898.5 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops (`~556 ns` / op) |
| `std_json_roundtrip_50x` | 10 | `11,362.8 us` | `568.2 us` | `20.00x` | `1,759.9 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~11.4 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `1,987.1 us` | `1,428.1 us` | `1.39x` | `700.3 / s` | 200x multi-rule Raku S05 grammar matches (`~7.1 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | — | `2,028.2 us` | — | `493.0 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (`~8.1 us` / attr) |
| `std_concurrency_queue_200_msgs` | 20 | `3,548.1 us` | `1,756.6 us` | `2.02x` | `569.3 / s` | Producer/consumer cooperative tasks over bounded `make-queue 16` (`~8.8 us` / msg) |

## Interpreting Performance Characteristics

- **Self-call specialization (`Opcode::CallSelf` / `Opcode::TailCallSelf`)**: Direct self-recursive functions and tail loops avoid redundant closure dispatch and frame setup, cutting `vm_fib_24` and `vm_tco_sum_50k` by ~30–46% with zero `unsafe` code.
- **Native `#![no_std]` RFC 8259 JSON**: Moving JSON parsing and deterministic key-sorted serialization into `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-stringify`, `json-stringify-pretty`) accelerated `std_json_roundtrip_50x` by **20x** while adding full UTF-16 surrogate-pair decoding and lossless 64-bit integer support.
- **Compiler latency**: Caching the post-prelude `Hoister` + `Unifier` baseline keeps interactive type-checking (`kk lsp`, `kk test`, REPL `:type`) around `0.16 ms` per snippet, and `.kkb` verified bytecode (`kk build --bytecode`) eliminates compilation entirely on repeat runs.
- **FBIP copy-on-write**: Backward last-use liveness (`MovePlan` / `Opcode::Move`) drops reference counts to `1` before builtin mutations so purely functional `xs + [n]` and `map-assoc k v m` loops execute in linear `O(N)` time instead of quadratic cloning.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime crates across all four workspace crates.
