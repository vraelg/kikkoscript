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
| Regex VM bytecode & highlight structs (`Op`, `Frame`, `ProbeFrame`, `HighlightSpan`, `BranchMeta`) | `Op <= 16B`, `Frame/ProbeFrame <= 64B`, `HighlightSpan <= 24B`, `BranchMeta <= 8B` | Compile-time layout assertions in `kikkoscript-common::regex::{types, vm}` |
| Thin boxed errors (`Syntax`, `Trace`, `BytecodeError`, `VerifyError`, `EditionError`, `KernelError`, `TermError`, ...) | `8 bytes` (`16 bytes` for `HostError`/`SessionError`/`JsonError`) | `<= 8 bytes` / `<= 16 bytes` |
| Runtime & proc-macro external dependencies | `0` crates | Zero third-party normal/build/proc-macro crates across all 4 workspace crates |

## Release Measurements (Current vs. v2.2 Baseline)

Measured on Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile):

| Benchmark | Iters | v2.2 Median | Min | Median | p95 | vs. v2.2 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `5,982.9 us` | `25,242.8 us` | `25,242.8 us` | `25,242.8 us` | `0.24x` | `39.6 / s` | First-touch `PreludeSnapshot` init (one-time process startup) |
| `frontend_lex_read_parse_1k_lines` | 30 | `1,689.5 us` | `2,087.0 us` | `2,192.2 us` | `3,059.6 us` | `0.77x` | `456.2 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | `221.8 us` | `197.6 us` | `205.0 us` | `297.2 us` | `1.08x` | `4,877.0 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | `0.3 us` | `0.3 us` | `0.3 us` | `0.5 us` | `1.00x` | `2,994,012.0 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `115.5 us` | `84.8 us` | `86.8 us` | `175.2 us` | `1.33x` | `11,527.2 / s` | Cached `PreludeSnapshot` separate-compilation typecheck (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `6.2 us` | `51.4 us` | `52.3 us` | `59.5 us` | `0.12x` | `19,115.7 / s` | Separate compile + load-time superinstruction fusion vs. cached `PreludeSnapshot` (`36.0x` vs. v2.1 `1,884 us`) |
| `vm_fib_24` | 10 | `14,213.4 us` | `6,418.3 us` | `6,485.7 us` | `6,528.9 us` | `2.19x` | `154.2 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls) |
| `vm_tco_sum_50k` | 20 | `5,994.9 us` | `1,229.5 us` | `1,319.1 us` | `1,332.9 us` | `4.54x` | `758.1 / s` | 50,000 tail-recursive calls (`~26 ns` / iter) |
| `fbip_cow_list_push_5k_unique` | 30 | `1,335.6 us` | `429.3 us` | `436.9 us` | `535.0 us` | `3.06x` | `2,288.8 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~87 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `597.8 us` | `406.7 us` | `414.2 us` | `500.2 us` | `1.44x` | `2,414.1 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops (`~207 ns` / op) |
| `fbip_cross_construct_2k` | 20 | — | `1,642.3 us` | `1,718.8 us` | `1,797.0 us` | — | `581.8 / s` | 2,000 cross-construct FBIP record/tuple/closure-capture updates (`TakeField`/`TakeFieldAt`/`TakeCap`) |
| `shared_map_10_branches_2k` | 15 | — | `1,534.0 us` | `1,627.2 us` | `1,719.0 us` | — | `614.5 / s` | 10-branch persistent `Map` sharing workload (2,000 entries, CoW structural sharing) |
| `std_json_roundtrip_50x` | 10 | `567.6 us` | `163.1 us` | `166.8 us` | `174.2 us` | `3.40x` | `5,995.5 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~3.3 us` / roundtrip; `68.1x` vs. v2.1) |
| `raku_grammar_parse_200x` | 20 | `859.3 us` | `658.5 us` | `667.1 us` | `755.9 us` | `1.29x` | `1,498.9 / s` | 200x multi-rule Raku S05 grammar matches with Unicode 17.0 NFC/grapheme defaults (`~3.3 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | `1,847.6 us` | `1,069.6 us` | `1,159.1 us` | `1,179.4 us` | `1.59x` | `862.7 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (`~4.6 us` / attr) |
| `uncompiled_grammar_viewport_60l` | 30 | — | `1,903.0 us` | `1,928.5 us` | `2,017.9 us` | — | `518.5 / s` | 20-rule `proto`/`multi` flat highlight scan of 60-line viewport (uncompiled bytecode VM baseline) |
| `compiled_grammar_viewport_60l` | 30 | — | `50.5 us` | `50.9 us` | `57.7 us` | — | `19,647.7 / s` | Same 60-line viewport via `CompiledGrammar` + Hybrid LTM-DFA (`37.9x` over uncompiled) |
| `incremental_1line_edit_5k_file` | 200 | — | `1.1 us` | `1.2 us` | `1.4 us` | — | `856,898.0 / s` | Single-line edit + early convergence + 3-tier O(N) `flatten_non_overlapping` on 5,000-line file (`~1.2 us` / edit) |
| `std_concurrency_queue_200_msgs` | 20 | `1,823.2 us` | `2,175.6 us` | `2,221.3 us` | `2,280.0 us` | `0.82x` | `450.2 / s` | Producer/consumer cooperative tasks over bounded `make-queue 16` (`~11.1 us` / msg) |

## Interpreting Performance Characteristics

- **Portable Core `.kkb` v2 bytecode, load-time superinstruction fusion, and relaxed uncurrying**: Emitting the 71 portable Core opcodes on the wire and fusing the 16 interpreter-local superinstructions at load time — combined with relaxed `uncurry_sst` and fixed-width operand encoding — cuts `vm_tco_sum_50k` to `1.32 ms` (`~26 ns`/iter, `4.54x` faster than v2.2) and `vm_fib_24` to `6.49 ms` (`2.19x` vs. v2.2).
- **Perceus FBIP across lists, maps, records, tuples, and closure captures**: Last-use `MovePlan` analysis coupled with `TakeField`, `TakeFieldAt`, and `TakeCap` transfers unique ownership across record updates, tuple projections, and one-shot closure captures, driving `fbip_cow_list_push_5k_unique` to `437 us` (`~87 ns`/op, `3.06x` vs. v2.2) and sustaining `582 iters/sec` on `fbip_cross_construct_2k`.
- **16-byte `KkStr` (with `is_flat_ascii`) and `KkBytes` zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and `KkStr` packs a 1-bit `is_flat_ascii` flag enabling O(1) grapheme/scalar indexing on pure ASCII strings (without breaking UAX #29 CRLF handling). Both `KkStr` and `KkBytes` share `Arc`-backed slices with an automatic 4 KiB / 1/4 retention-bomb compaction guard.
- **Hybrid LTM-DFA, LPeg-style flat bytecode VM, and 3-tier O(N) `flatten_non_overlapping`**: Compiling Raku S05 grammars into a flat `BytecodeModule` executed on an explicit heap-stack VM (`const TRACE / FLAT / DIAG` monomorphization, bounded reusable `VmScratch`) together with equivalence-class compressed, pre-multiplied `u16` byte-transition LTM-DFAs (`BranchMeta` pure-terminal and single-rule-span shortcuts, trailing zero-width `DfaAccept::guard` post-conditions) and 3-tier O(N) `flatten_non_overlapping` drives 60-line viewport highlighting down to **`50.9 us`** (`19,648` viewports/sec — **`37.9x`** faster than uncompiled scan and **`8.0x`** faster than the prior `409.1 us` `CompiledGrammar` baseline), while per-line `LexerState` checkpointing with early convergence handles single-line edits in a 5,000-line file in **`1.2 us`** (`856,898` edits/sec — **`5.7x`** faster than the prior `6.8 us` baseline). Zero-copy `Span-Node` Nix parsing (`kikko_nix_spans_250_attrs`) reaches `1,159.1 us` (`~4.6 us`/attr, `1.59x` faster than v2.2) and `raku_grammar_parse_200x` reaches `667.1 us` (`~3.3 us`/match, `1.29x` faster than v2.2).
- **Separate compilation & cached `PreludeSnapshot`**: Compiling the prelude once into a `CompiledModule` + `ModuleInterface` snapshot keeps `prelude_warm_typecheck` at `86.8 us` (`11,527` typechecks/sec, `1.33x` faster than v2.2) and `prelude_warm_compile` at `52.3 us` (`19,116` compiles/sec).
- **Native `#![no_std]` RFC 8259 JSON**: Native `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-stringify`, `json-stringify-pretty`, also exposed as `kikkoscript::json`) run `std_json_roundtrip_50x` in `166.8 us` (`~3.3 us`/roundtrip, `3.40x` faster than v2.2 and `68.1x` faster than v2.1) while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
