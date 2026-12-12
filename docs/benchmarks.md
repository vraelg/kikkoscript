# KikkoScript Performance Benchmarks

KikkoScript ships a zero-dependency benchmark harness in [`crates/kikkoscript/benches/vm_bench.rs`](../crates/kikkoscript/benches/vm_bench.rs) covering compiler startup, bytecode VM throughput, Perceus FBIP copy-on-write container reuse, pure-KikkoScript `std.json`, Raku S05 record grammars, and cooperative `std.concurrency` queues.

## Running Benchmarks

```bash
cargo bench -p kikkoscript --bench vm_bench
```

Inside the Nix development shell:

```bash
nix develop --command cargo bench -p kikkoscript --bench vm_bench
```

## Memory Layout Invariants

Checked statically at runtime in every benchmark invocation and test suite:

| Type | Measured Size | Budget |
| --- | --- | --- |
| `kikkoscript_common::Data` | `24 bytes` | `<= 24 bytes` |
| `kikkoscript::vm::slot::Slot` | `24 bytes` | `<= 32 bytes` |

## Baseline Measurements (Release Profile)

Measured on Linux aarch64 via `cargo bench -p kikkoscript --bench vm_bench` (optimized release profile):

| Benchmark | Iterations | Time / Iter | Throughput | Notes |
| --- | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `4,836.3 us` | `206.8 / s` | First-touch `prelude.kk` baseline initialization |
| `prelude_warm_typecheck` | 100 | `201.0 us` | `4,974.3 / s` | Cached post-prelude `Hoister` + `Unifier` clone (used by `kk lsp` and `kk test`) |
| `prelude_warm_compile` | 100 | `1,884.0 us` | `530.8 / s` | Cached prelude AST + full compilation to `Closure` |
| `vm_fib_24` | 10 | `24,554.4 us` | `40.7 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls) |
| `vm_tco_sum_50k` | 20 | `10,927.4 us` | `91.5 / s` | 50,000 tail-recursive calls (`~219 ns` / iteration) |
| `fbip_cow_list_push_5k_unique` | 30 | `2,939.0 us` | `340.3 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~588 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `1,420.7 us` | `703.9 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops (`~710 ns` / op) |
| `std_json_roundtrip_50x` | 10 | `11,362.8 us` | `88.0 / s` | 50x pure-`.kk` RFC 8259 parse + compact stringify (`~227 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `1,987.1 us` | `503.3 / s` | 200x multi-rule Raku S05 grammar matches (`~9.9 us` / match) |
| `std_concurrency_queue_200_msgs` | 20 | `3,548.1 us` | `281.8 / s` | Producer/consumer cooperative tasks over bounded `make-queue 16` (`~17.7 us` / msg) |

## Interpreting Performance Characteristics

- **Compiler latency**: Caching the post-prelude `Hoister` + `Unifier` baseline keeps interactive type-checking (`kk lsp`, `kk test`, REPL `:type`) around `0.2 ms` per snippet.
- **FBIP copy-on-write**: Backward last-use liveness (`MovePlan` / `Opcode::Move`) drops reference counts to `1` before builtin mutations so purely functional `xs + [n]` and `map-assoc k v m` loops execute in linear `O(N)` time instead of quadratic cloning.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime crates.
