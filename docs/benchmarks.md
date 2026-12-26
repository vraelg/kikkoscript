# KikkoScript Performance Benchmarks

KikkoScript ships a zero-dependency benchmark harness in [`crates/kikkoscript/benches/vm_bench.rs`](../crates/kikkoscript/benches/vm_bench.rs) covering 22 workloads and reporting per-iteration `min`, `median`, `p95`, and throughput (`iters / sec`) across compiler startup, frontend lex/read/expand/parse, Hybrid-B unification, diagnostic rendering, bytecode VM execution, Perceus FBIP copy-on-write container reuse and cross-construct move optimization, `#![no_std]` RFC 8259 `std.json`, Raku S05 record grammars, zero-copy `Span-Node` Nix parsing, direct `FlatCst` `actions` reduction, `CompiledGrammar` + `IncrementalHighlighter` viewport/edit/clipped-minified/KK-in-KK highlighting, and cooperative `std.concurrency` queues.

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
| `size_of::<kikkoscript_common::Data>()` | `24 bytes` | `<= 24 bytes` (with 8-byte `Arc`-backed `LabelBox` and canonical empty/`None` singletons) |
| `size_of::<kikkoscript::vm::slot::Slot>()` | `24 bytes` | `<= 32 bytes` (`kikkoscript::VM_SLOT_SIZE`) |
| `size_of::<kikkoscript::construct::tree::SST>()` | `<= 64 bytes` | `<= 64 bytes` |
| Regex VM bytecode, `FlatCst`, & highlight structs (`Op`, `Frame`, `ProbeFrame`, `FlatCstNode`, `FlatCap`, `HighlightSpan`, `BranchMeta`) | `Op <= 16B`, `Frame/ProbeFrame <= 64B`, `FlatCstNode == 32B`, `FlatCap == 12B`, `HighlightSpan <= 24B`, `BranchMeta <= 8B` | Compile-time layout assertions in `kikkoscript-common::regex::{types, vm}` |
| Thin boxed errors (`Syntax`, `Trace`, `BytecodeError`, `VerifyError`, `EditionError`, `KernelError`, `TermError`, ...) | `8 bytes` (`16 bytes` for `HostError`/`SessionError`/`JsonError`) | `<= 8 bytes` / `<= 16 bytes` |
| Runtime & proc-macro external dependencies | `0` crates | Zero third-party normal/build/proc-macro crates across all 4 workspace crates |

## Release Measurements (Current vs. v2.2 Baseline)

Measured on unloaded Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile, 22 benchmarks):

| Benchmark | Iters | v2.2 Median | Current Median | vs. v2.2 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `5,982.9 us` | `8,999.0 us` | `0.66x` | `111.1 / s` | First-touch `PreludeSnapshot` baseline init (`~9.0 ms` one-time process startup) |
| `frontend_lex_read_parse_1k_lines` | 30 | `1,689.5 us` | `2,388.4 us` | `0.71x` | `418.7 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | `221.8 us` | `147.7 us` | `1.50x` | `6,772.0 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | `0.3 us` | `0.3 us` | `1.00x` | `3,003,003 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `115.5 us` | `42.0 us` | `2.75x` | `23,821.4 / s` | Cached post-prelude `Hoister` + `Unifier` clone (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `6.2 us` | `7.4 us` | `0.84x` | `135,593.2 / s` | Cached prelude AST + separate compile to `Closure` (`254.6x` vs. v2.1 `1,884 us`) |
| `vm_fib_24` | 10 | `14,213.4 us` | `6,343.7 us` | `2.24x` | `157.6 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls) |
| `vm_tco_sum_50k` | 20 | `5,994.9 us` | `1,339.8 us` | `4.47x` | `746.4 / s` | 50,000 tail-recursive calls (`~27 ns` / iter) |
| `fbip_cow_list_push_5k_unique` | 30 | `1,335.6 us` | `441.0 us` | `3.03x` | `2,267.6 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~88 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `597.8 us` | `445.7 us` | `1.34x` | `2,243.8 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops via `MovePlan` (`~223 ns` / op) |
| `fbip_cross_construct_2k` | 20 | — | `1,692.3 us` | — | `590.9 / s` | 2,000 cross-construct O(N) Vaporization updates across `on-raise`, `TakeFieldAt`, `match`, and helper |
| `shared_map_10_branches_2k` | 15 | — | `1,708.0 us` | — | `585.5 / s` | 10 forked 200-update branches over shared 2,000-entry `Map` (CoW structural sharing) |
| `std_json_roundtrip_50x` | 10 | `567.6 us` | `168.1 us` | `3.38x` | `5,948.0 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~118B` object, `~3.4 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `859.3 us` | `605.7 us` | `1.42x` | `1,651.1 / s` | 200x multi-rule Raku S05 grammar matches with Unicode 17.0 NFC/grapheme defaults (`~3.0 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | `1,847.6 us` | `937.2 us` | `1.97x` | `1,067.0 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (custom `ws` + `rule:a`, `~3.7 us` / attr) |
| `uncompiled_grammar_viewport_60l` | 30 | — | `2,019.0 us` | — | `495.3 / s` | 20-rule `proto`/`multi` flat highlight scan of 60-line viewport (uncompiled bytecode VM baseline) |
| `compiled_grammar_viewport_60l` | 30 | — | `50.7 us` | — | `19,728.7 / s` | Same 60-line viewport via `CompiledGrammar` + Hybrid LTM-DFA (`39.8x` over uncompiled) |
| `incremental_1line_edit_5k_file` | 200 | — | `1.4 us` | — | `706,214.7 / s` | 1-line edit + early convergence + 3-tier O(N) `flatten_non_overlapping` on 5,000-line file (`~1.4 us` / edit) |
| `std_concurrency_queue_200_msgs` | 20 | `1,823.2 us` | `2,196.1 us` | `0.83x` | `455.3 / s` | Producer/consumer cooperative green tasks over bounded `make-queue 16` (`~11.0 us` / msg) |
| `kikko_nix_actions_flat_250_attrs` | 20 | — | `1,528.6 us` | — | `654.2 / s` | Direct `FlatCst` `actions` reduction over 250-attr Nix file (`Nix-Count.parse.top`, `~6.1 us` / attr) |
| `kk_highlight_grammar_viewport_60l` | 50 | — | `178.9 us` | — | `5,591.2 / s` | Canonical KK-in-KK highlight grammar 60-line viewport scan (`lines 200..260`) |
| `minified_10mb_clipped_viewport` | 200 | — | `58.0 us` | — | `17,253.9 / s` | 120B horizontal clipped viewport at 5 MB offset in 10 MiB minified single line |

## Interpreting Performance Characteristics

- **Startup & separate-compilation latency**: Caching built-in source text via `OnceLock<Arc<Source>>`, flattening prelude macros, lazily compiling built-in `std.*` macros only when referenced, and applying budgeted trait-head prefiltering keeps one-time `prelude_cold_typecheck` at `~9.0 ms` (`8,999.0 us`, `111.1 / s`). For warm incremental compiles and IDE/test loops, `PreludeSnapshot` sharing combined with whole-dependency `ElabNamesView` elision and lazy `PortableModuleShape` binding drives `prelude_warm_compile` to **`7.4 us`** (`135,593` compiles/sec) and `prelude_warm_typecheck` to **`42.0 us`** (`23,821` typechecks/sec, `2.75x` faster than v2.2), while `unifier_complex_typed_module` completes in `147.7 us` (`1.50x` vs. v2.2).
- **Portable Core `.kkb` v2 bytecode, load-time superinstruction fusion, and relaxed uncurrying**: Emitting the 71 portable Core opcodes on the wire and fusing the 16 interpreter-local superinstructions at load time — combined with relaxed `uncurry_sst` and fixed-width operand encoding — holds `vm_tco_sum_50k` at `1.34 ms` (`~27 ns`/iter, `4.47x` faster than v2.2) and `vm_fib_24` at `6.34 ms` (`2.24x` vs. v2.2).
- **Perceus FBIP across lists, maps, records, tuples, and closure captures**: Last-use `MovePlan` analysis coupled with `TakeField`, `TakeFieldAt`, and `TakeCap` transfers unique ownership across record updates, tuple projections, and one-shot closure captures, driving `fbip_cow_list_push_5k_unique` to `441.0 us` (`~88 ns`/op, `3.03x` vs. v2.2), `fbip_cow_map_assoc_2k_unique` to `445.7 us` (`1.34x` vs. v2.2), and sustaining `591 iters/sec` on `fbip_cross_construct_2k`.
- **16-byte `KkStr` (with `is_flat_ascii`) and `KkBytes` zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and `KkStr` packs a 1-bit `is_flat_ascii` flag enabling O(1) grapheme/scalar indexing on pure ASCII strings (without breaking UAX #29 CRLF handling). Both `KkStr` and `KkBytes` share `Arc`-backed slices with an automatic 4 KiB / 1/4 retention-bomb compaction guard.
- **Grammar & highlight engine throughput**: Compiling Raku S05 grammars into a flat `BytecodeModule` executed on an explicit heap-stack VM (`const TRACE / FLAT / DIAG` monomorphization, bounded reusable `VmScratch`) paired with barrier-compositional Unicode/CRLF `LtmDfa` tables (UTF-8 byte-range DFAs for non-combining scalars, explicit `\r\n` and combining-mark checks, `BranchMeta` shortcuts, trailing `DfaAccept::guard` post-conditions, and `Dispatch64` bitmask pruning for cut-free `||`) and 3-tier O(N) `flatten_non_overlapping` drives `compiled_grammar_viewport_60l` to **`50.7 us`** (`19,729` viewports/sec — **`39.8x`** faster than uncompiled scan) and `incremental_1line_edit_5k_file` to **`1.4 us`** (`706,215` edits/sec). On real-world structured grammars, weak-keyed `HostGrammarCache`, `Data::record_from_sorted_small`, and canonical empty/`None` singletons bring `kikko_nix_spans_250_attrs` down to **`937.2 us`** (`~3.7 us`/attr, `1.97x` faster than v2.2) and `raku_grammar_parse_200x` to `605.7 us` (`~3.0 us`/match, `1.42x` vs. v2.2); lowering `actions Name for Grammar` directly over the 32-byte `Copy` `FlatCst` arena via `GrammarReduceFlat` / `GrammarReduceFlatOpts` completes `kikko_nix_actions_flat_250_attrs` in **`1,528.6 us`** (`~6.1 us`/attr). The canonical KK-in-KK highlight grammar scans a 60-line viewport (`kk_highlight_grammar_viewport_60l`) in **`178.9 us`** (`5,591` viewports/sec), while 4 KiB sub-line checkpoints (`SUBLINE_CHECKPOINT_STRIDE`) and horizontal viewport clipping (`highlight_viewport_clipped`) render a 120-byte window 5 MB into a 10 MiB minified single line (`minified_10mb_clipped_viewport`) in **`58.0 us`** (`17,254` viewports/sec).
- **Native `#![no_std]` RFC 8259 JSON**: Native `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-parse-strict`, `json-parse-exact-strict`, `json-stringify`, `json-stringify-pretty`, `json-stringify-strict`, also exposed as `kikkoscript::json`) run `std_json_roundtrip_50x` in `168.1 us` (`~3.4 us`/roundtrip, `3.38x` faster than v2.2) while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
