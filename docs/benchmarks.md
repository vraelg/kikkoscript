# KikkoScript Performance Benchmarks

KikkoScript ships a zero-dependency benchmark harness in [`crates/kikkoscript/benches/vm_bench.rs`](../crates/kikkoscript/benches/vm_bench.rs) reporting per-iteration `min`, `median`, `p95`, and throughput (`iters / sec`) across compiler startup, frontend lex/read/expand/parse, Hybrid-B unification, diagnostic rendering, bytecode VM execution, Perceus FBIP copy-on-write container reuse, `#![no_std]` RFC 8259 `std.json`, Raku S05 record grammars, zero-copy `Span-Node` Nix parsing, and cooperative `std.concurrency` queues.

## Running Benchmarks

```bash
cargo bench -p kikkoscript --bench vm_bench
```

Inside the Nix development shell:

```bash
nix develop --command cargo bench -p kikkoscript --bench vm_bench
```

## Memory Layout & Footprint Invariants

Checked statically at compile time via `const _: () = assert!(...)` across the workspace:

| Metric | Measured Value | Budget / Invariant |
| --- | --- | --- |
| `size_of::<kikkoscript_common::KkStr>()` | `16 bytes` | `== 16 bytes` (14-byte inline SSO + sliced `Arc<String>`) |
| `size_of::<kikkoscript_common::Data>()` | `24 bytes` | `<= 24 bytes` |
| `size_of::<kikkoscript::vm::slot::Slot>()` | `24 bytes` | `<= 32 bytes` (`kikkoscript::VM_SLOT_SIZE`) |
| `size_of::<kikkoscript::construct::tree::SST>()` | `<= 64 bytes` | `<= 64 bytes` |
| Thin boxed errors (`Syntax`, `Trace`, `BytecodeError`, `VerifyError`, `EditionError`, `KernelError`, `TermError`, ...) | `8 bytes` (`16 bytes` for `HostError`/`SessionError`/`JsonError`) | `<= 8 bytes` / `<= 16 bytes` |
| Runtime & proc-macro external dependencies | `0` crates | Zero third-party normal/build/proc-macro crates across all 4 workspace crates |

## Release Measurements (v2.2 Core Overhaul vs. v2.1 Baseline)

Measured on Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile, commit `82f56f1`):

| Benchmark | Iters | v2.1 Baseline | v2.2 Min | v2.2 Median | v2.2 p95 | Speedup vs. v2.1 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `4,836.3 us` | `5,982.9 us` | `5,982.9 us` | `5,982.9 us` | `0.81x` | `167.1 / s` | First-touch `PreludeSnapshot` separate-compilation init (one-time process startup) |
| `frontend_lex_read_parse_1k_lines` | 30 | — | `1,602.4 us` | `1,689.5 us` | `1,969.4 us` | — | `591.9 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | — | `214.3 us` | `221.8 us` | `245.2 us` | — | `4,507.9 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | — | `0.3 us` | `0.3 us` | `0.4 us` | — | `3,003,003.0 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `201.0 us` | `112.5 us` | `115.5 us` | `122.4 us` | `1.74x` | `8,657.9 / s` | Cached `PreludeSnapshot` separate-compilation typecheck (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `1,884.0 us` | `6.0 us` | `6.2 us` | `6.7 us` | `303.9x` | `160,000.0 / s` | Separate compilation against cached pre-compiled `PreludeSnapshot` |
| `vm_fib_24` | 10 | `24,554.4 us` | `13,902.0 us` | `14,213.4 us` | `14,470.1 us` | `1.73x` | `70.4 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls; `Opcode::CallSelf`) |
| `vm_tco_sum_50k` | 20 | `10,927.4 us` | `5,652.6 us` | `5,994.9 us` | `6,182.6 us` | `1.82x` | `166.8 / s` | 50,000 tail-recursive calls (`~120 ns` / iter; `Opcode::TailCallSelfN`) |
| `fbip_cow_list_push_5k_unique` | 30 | `2,939.0 us` | `1,227.1 us` | `1,335.6 us` | `1,389.6 us` | `2.20x` | `748.7 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~267 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `1,420.7 us` | `568.5 us` | `597.8 us` | `692.0 us` | `2.38x` | `1,672.8 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops (`~299 ns` / op) |
| `std_json_roundtrip_50x` | 10 | `11,362.8 us` | `519.3 us` | `567.6 us` | `646.4 us` | `20.02x` | `1,761.7 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~11.4 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `1,987.1 us` | `760.8 us` | `859.3 us` | `887.8 us` | `2.31x` | `1,163.7 / s` | 200x multi-rule Raku S05 grammar matches (`~4.3 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | — | `1,798.7 us` | `1,847.6 us` | `1,967.8 us` | — | `541.2 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (`~7.4 us` / attr) |
| `std_concurrency_queue_200_msgs` | 20 | `3,548.1 us` | `1,795.1 us` | `1,823.2 us` | `1,906.8 us` | `1.95x` | `548.5 / s` | Producer/consumer cooperative tasks over bounded `make-queue 16` (`~9.1 us` / msg) |

## Interpreting Performance Characteristics

- **Separate compilation & cached `PreludeSnapshot` (`303.9x` warm compile speedup)**: Compiling the prelude once into a `CompiledModule` + `ModuleInterface` snapshot and linking user code against it eliminates re-desugaring, re-hoisting, and re-emitting prelude bytecode on every snippet, cutting `prelude_warm_compile` from `1.88 ms` to `6.2 us` (`160,000` compiles/sec) and `prelude_warm_typecheck` to `115.5 us`.
- **Fixed-width `.kkb` v2 bytecode, uncurrying, and guarded field slots**: Post-elaboration multi-arg uncurrying (`CallN` / `TailCallN` / `CallSelfN` / `TailCallSelfN`), fixed-width operand encoding, and guarded `FieldAt(u16, u16)` dispatch drive `vm_tco_sum_50k` down to `~120 ns`/iter and `fbip_cow_map_assoc_2k_unique` to `2.38x` over the v2.1 baseline.
- **16-byte `KkStr` inline SSO & zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and larger slices share `Arc<String>` backing storage with an automatic retention-bomb compaction guard.
- **Native `#![no_std]` RFC 8259 JSON**: Moving JSON parsing and lazy-cursor key-sorted serialization into `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-stringify`, `json-stringify-pretty`, also exposed as `kikkoscript::json`) sustains a **20x** speedup over pure-`.kk` parsing while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
