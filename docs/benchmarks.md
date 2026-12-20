# KikkoScript Performance Benchmarks

KikkoScript ships a zero-dependency benchmark harness in [`crates/kikkoscript/benches/vm_bench.rs`](../crates/kikkoscript/benches/vm_bench.rs) reporting per-iteration `min`, `median`, `p95`, and throughput (`iters / sec`) across compiler startup, frontend lex/read/expand/parse, Hybrid-B unification, diagnostic rendering, bytecode VM execution, Perceus FBIP copy-on-write container reuse and cross-construct move optimization, `#![no_std]` RFC 8259 `std.json`, Raku S05 record grammars, zero-copy `Span-Node` Nix parsing, Helix-grade `CompiledGrammar` + `IncrementalHighlighter` viewport/edit highlighting, and cooperative `std.concurrency` queues.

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
| `size_of::<kikkoscript_common::KkStr>()` | `16 bytes` | `== 16 bytes` (14-byte inline SSO + `is_flat_ascii` flag + sliced `Arc<String>` with 4 KiB / 1/4 compaction) |
| `size_of::<kikkoscript_common::KkBytes>()` | `16 bytes` | `== 16 bytes` (`Owned` / `SliceSmall` / `SliceLarge` with 4 KiB / 1/4 compaction) |
| `size_of::<kikkoscript_common::Data>()` | `24 bytes` | `<= 24 bytes` |
| `size_of::<kikkoscript::vm::slot::Slot>()` | `24 bytes` | `<= 32 bytes` (`kikkoscript::VM_SLOT_SIZE`) |
| `size_of::<kikkoscript::construct::tree::SST>()` | `<= 64 bytes` | `<= 64 bytes` |
| Thin boxed errors (`Syntax`, `Trace`, `BytecodeError`, `VerifyError`, `EditionError`, `KernelError`, `TermError`, ...) | `8 bytes` (`16 bytes` for `HostError`/`SessionError`/`JsonError`) | `<= 8 bytes` / `<= 16 bytes` |
| Runtime & proc-macro external dependencies | `0` crates | Zero third-party normal/build/proc-macro crates across all 4 workspace crates |

## Release Measurements (Post-Milestone-10c vs. v2.2 Baseline)

Measured on Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile, base `2c99f64`):

| Benchmark | Iters | v2.2 Median | Min | Median | p95 | vs. v2.2 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `5,982.9 us` | `11,781.4 us` | `11,781.4 us` | `11,781.4 us` | `0.51x` | `84.9 / s` | First-touch `PreludeSnapshot` init (one-time process startup) |
| `frontend_lex_read_parse_1k_lines` | 30 | `1,689.5 us` | `1,601.3 us` | `1,676.9 us` | `1,951.9 us` | `1.01x` | `596.3 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | `221.8 us` | `185.2 us` | `195.6 us` | `285.0 us` | `1.13x` | `5,111.8 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | `0.3 us` | `0.3 us` | `0.3 us` | `0.4 us` | `1.00x` | `3,003,003.0 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `115.5 us` | `71.1 us` | `73.0 us` | `90.1 us` | `1.58x` | `13,698.6 / s` | Cached `PreludeSnapshot` separate-compilation typecheck (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `6.2 us` | `40.3 us` | `41.4 us` | `53.2 us` | `0.15x` | `24,157.2 / s` | Separate compile + load-time superinstruction fusion vs. cached `PreludeSnapshot` (`45.5x` vs. v2.1 `1,884 us`) |
| `vm_fib_24` | 10 | `14,213.4 us` | `5,844.9 us` | `5,874.4 us` | `5,998.6 us` | `2.42x` | `170.2 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls; `4.18x` vs. v2.1) |
| `vm_tco_sum_50k` | 20 | `5,994.9 us` | `1,149.9 us` | `1,246.9 us` | `1,266.2 us` | `4.81x` | `802.0 / s` | 50,000 tail-recursive calls (`~25 ns` / iter; `8.76x` vs. v2.1) |
| `fbip_cow_list_push_5k_unique` | 30 | `1,335.6 us` | `392.6 us` | `399.8 us` | `486.9 us` | `3.34x` | `2,501.4 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~80 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `597.8 us` | `400.6 us` | `410.8 us` | `495.1 us` | `1.46x` | `2,434.4 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops (`~205 ns` / op) |
| `fbip_cross_construct_2k` | 20 | — | `1,632.1 us` | `1,645.6 us` | `1,735.3 us` | — | `607.7 / s` | 2,000 cross-construct FBIP record/tuple/closure-capture updates (`TakeField`/`TakeFieldAt`/`TakeCap`) |
| `shared_map_10_branches_2k` | 15 | — | `1,619.4 us` | `1,634.0 us` | `1,719.6 us` | — | `612.0 / s` | 10-branch persistent `Map` sharing workload (2,000 entries, CoW structural sharing) |
| `std_json_roundtrip_50x` | 10 | `567.6 us` | `159.6 us` | `166.3 us` | `252.9 us` | `3.41x` | `6,012.8 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~3.3 us` / roundtrip; `68.3x` vs. v2.1) |
| `raku_grammar_parse_200x` | 20 | `859.3 us` | `889.7 us` | `986.6 us` | `992.7 us` | `0.87x` | `1,013.5 / s` | 200x multi-rule Raku S05 grammar matches with Unicode 17.0 NFC/grapheme defaults (`~4.9 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | `1,847.6 us` | `1,500.1 us` | `1,592.4 us` | `1,674.5 us` | `1.16x` | `628.0 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (`~6.4 us` / attr) |
| `uncompiled_grammar_viewport_60l` | 30 | — | `2,358.0 us` | `2,449.7 us` | `2,481.3 us` | — | `408.2 / s` | 20-rule `proto`/`multi` flat highlight scan of 60-line viewport (uncompiled `Matcher` baseline) |
| `compiled_grammar_viewport_60l` | 30 | — | `404.0 us` | `409.1 us` | `501.5 us` | — | `2,444.4 / s` | Same 60-line viewport via `CompiledGrammar` + `FirstSet` pruning (`5.99x` over uncompiled) |
| `incremental_1line_edit_5k_file` | 200 | — | `6.6 us` | `6.8 us` | `6.9 us` | — | `148,148.1 / s` | Single-line edit + early convergence + `flatten_non_overlapping` on 5,000-line file (`~6.8 us` / edit) |
| `std_concurrency_queue_200_msgs` | 20 | `1,823.2 us` | `755.8 us` | `841.9 us` | `861.9 us` | `2.17x` | `1,187.8 / s` | Producer/consumer cooperative tasks over bounded `make-queue 16` (`~4.2 us` / msg) |

## Interpreting Performance Characteristics

- **Portable Core `.kkb` v2 bytecode, load-time superinstruction fusion, and relaxed uncurrying**: Emitting the 71 portable Core opcodes on the wire and fusing the 16 interpreter-local superinstructions at load time — combined with relaxed `uncurry_sst` and fixed-width operand encoding — cuts `vm_tco_sum_50k` to `1.25 ms` (`~25 ns`/iter, `4.81x` faster than v2.2), `vm_fib_24` to `5.87 ms` (`2.42x` vs. v2.2), and `std_concurrency_queue_200_msgs` to `842 us` (`2.17x` vs. v2.2).
- **Perceus FBIP across lists, maps, records, tuples, and closure captures**: Last-use `MovePlan` analysis coupled with `TakeField`, `TakeFieldAt`, and `TakeCap` transfers unique ownership across record updates, tuple projections, and one-shot closure captures, driving `fbip_cow_list_push_5k_unique` to `400 us` (`~80 ns`/op, `3.34x` vs. v2.2) and sustaining `608 iters/sec` on `fbip_cross_construct_2k`.
- **16-byte `KkStr` (with `is_flat_ascii`) and `KkBytes` zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and `KkStr` packs a 1-bit `is_flat_ascii` flag enabling O(1) grapheme/scalar indexing on pure ASCII strings (without breaking UAX #29 CRLF handling). Both `KkStr` and `KkBytes` share `Arc`-backed slices with an automatic 4 KiB / 1/4 retention-bomb compaction guard.
- **Helix-grade `CompiledGrammar` and `#![no_std]` `IncrementalHighlighter`**: Pre-indexing Raku S05 grammars into dense `RuleId` arrays, precomputed `proto_map` tables, and 128-bit ASCII `FirstSet` / `CharSet` masks accelerates 60-line viewport highlighting by **`5.99x`** (`2,449.7 us` -> `409.1 us`), while per-line `LexerState` checkpointing with early convergence handles single-line edits in a 5,000-line file in **`6.8 us`** (`148,148` edits/sec).
- **Separate compilation & cached `PreludeSnapshot`**: Compiling the prelude once into a `CompiledModule` + `ModuleInterface` snapshot keeps `prelude_warm_typecheck` at `73.0 us` (`13,699` typechecks/sec, `1.58x` faster than v2.2) and `prelude_warm_compile` at `41.4 us` (`24,157` compiles/sec).
- **Native `#![no_std]` RFC 8259 JSON**: Native `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-stringify`, `json-stringify-pretty`, also exposed as `kikkoscript::json`) run `std_json_roundtrip_50x` in `166.3 us` (`~3.3 us`/roundtrip, `3.41x` faster than v2.2 and `68.3x` faster than v2.1) while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
