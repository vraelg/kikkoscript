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

Measured on unloaded Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile, 22 benchmarks, steady-state median of 3 runs):

| Benchmark | Iters | v2.2 Median | Current Median | vs. v2.2 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `5,982.9 us` | `6,410.8 us` | `0.93x` | `156.0 / s` | First-touch `PreludeSnapshot` baseline init (`~6.4 ms` one-time process startup; 3-run range `6,342.6–6,701.1 us`) |
| `frontend_lex_read_parse_1k_lines` | 30 | `1,689.5 us` | `1,829.6 us` | `0.92x` | `546.6 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | `221.8 us` | `139.2 us` | `1.59x` | `7,185.6 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | `0.3 us` | `0.3 us` | `1.00x` | `3,003,003 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `115.5 us` | `46.2 us` | `2.50x` | `21,660.5 / s` | Cached post-prelude `Hoister` + `Unifier` clone (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `6.2 us` | `6.4 us` | `0.97x` | `156,862.7 / s` | Cached prelude AST + separate compile to `Closure` (`294.4x` vs. v2.1 `1,884 us`) |
| `vm_fib_24` | 10 | `14,213.4 us` | `6,484.1 us` | `2.19x` | `154.2 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls) |
| `vm_tco_sum_50k` | 20 | `5,994.9 us` | `1,361.4 us` | `4.40x` | `734.5 / s` | 50,000 tail-recursive calls (`~27 ns` / iter) |
| `fbip_cow_list_push_5k_unique` | 30 | `1,335.6 us` | `439.7 us` | `3.04x` | `2,274.3 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~88 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `597.8 us` | `437.7 us` | `1.37x` | `2,284.6 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops via `MovePlan` (`~219 ns` / op) |
| `fbip_cross_construct_2k` | 20 | — | `1,736.2 us` | — | `576.0 / s` | 2,000 cross-construct O(N) Vaporization updates across `on-raise`, `TakeFieldAt`, `match`, and helper |
| `shared_map_10_branches_2k` | 15 | — | `1,706.3 us` | — | `586.1 / s` | 10 forked 200-update branches over shared 2,000-entry `Map` (CoW structural sharing) |
| `std_json_roundtrip_50x` | 10 | `567.6 us` | `177.0 us` | `3.21x` | `5,649.7 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~118B` object, `~3.5 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `859.3 us` | `614.6 us` | `1.40x` | `1,626.9 / s` | 200x multi-rule Raku S05 grammar matches with Unicode 17.0 NFC/grapheme defaults (`~3.1 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | `1,847.6 us` | `939.0 us` | `1.97x` | `1,065.0 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (custom `ws` + `flags #{:a}`, `~3.8 us` / attr) |
| `uncompiled_grammar_viewport_60l` | 30 | — | `2,044.0 us` | — | `489.2 / s` | 20-rule `proto`/`multi` flat highlight scan of 60-line viewport (uncompiled bytecode VM baseline) |
| `compiled_grammar_viewport_60l` | 30 | — | `50.4 us` | — | `19,834.8 / s` | Same 60-line viewport via `CompiledGrammar` + Hybrid LTM-DFA (`40.6x` over uncompiled) |
| `incremental_1line_edit_5k_file` | 200 | — | `1.4 us` | — | `727,272.7 / s` | 1-line edit + early convergence + 3-tier O(N) `flatten_non_overlapping` on 5,000-line file (`~1.4 us` / edit) |
| `std_concurrency_queue_200_msgs` | 20 | `1,823.2 us` | `2,100.7 us` | `0.87x` | `476.0 / s` | Producer/consumer cooperative green tasks over bounded `make-queue 16` (`~10.5 us` / msg) |
| `kikko_nix_actions_flat_250_attrs` | 20 | — | `1,532.4 us` | — | `652.6 / s` | Direct `FlatCst` `actions` reduction over 250-attr Nix file (`Nix-Count.parse.top`, `~6.1 us` / attr) |
| `kk_highlight_grammar_viewport_60l` | 50 | — | `179.3 us` | — | `5,577.5 / s` | Canonical KK-in-KK highlight grammar 60-line viewport scan (`lines 200..260`) |
| `minified_10mb_clipped_viewport` | 200 | — | `59.2 us` | — | `16,895.5 / s` | 120B horizontal clipped viewport at 5 MB offset in 10 MiB minified single line |

## Interpreting Performance Characteristics

- **Frontend throughput, startup & separate-compilation latency**: Combining zero-allocation single-pass `Spanned::build`, ASCII byte fast paths, and the `slice_may_contain_grammar_or_actions` non-grammar fast path in `Lexer` (skipping per-token grammar/actions delimiter, discard, and header tracking on modules without `grammar ... do` or `actions ... do` blocks) with cached `OnceLock<Arc<Source>>` built-in sources, macro-free prelude assertions, conservative `O(N)` `has_inline_macro_candidate` lambda skipping, the `has_active_schemas` parser fast path, inline `SymStack` + dense `shared_names` hoisting, lazy built-in `std.*` macro compilation, and budgeted trait-head prefiltering keeps one-time `prelude_cold_typecheck` at `~6.4 ms` (`6,410.8 us`, `156.0 / s`) and holds `frontend_lex_read_parse_1k_lines` at `1,829.6 us` (`546.6 / s`, `0.92x` vs. v2.2). For warm incremental compiles and IDE/test loops, `PreludeSnapshot` sharing combined with whole-dependency `ElabNamesView` elision and lazy `PortableModuleShape` binding drives `prelude_warm_compile` to **`6.4 us`** (`156,863` compiles/sec, `294.4x` faster than v2.1) and `prelude_warm_typecheck` to **`46.2 us`** (`21,661` typechecks/sec, `2.50x` faster than v2.2), while `unifier_complex_typed_module` completes in `139.2 us` (`1.59x` vs. v2.2).
- **Portable Core `.kkb` v2 bytecode, load-time superinstruction fusion, and relaxed uncurrying**: Emitting the 71 portable Core opcodes on the wire and fusing the 16 interpreter-local superinstructions at load time — combined with relaxed `uncurry_sst` and fixed-width operand encoding — holds `vm_tco_sum_50k` at `1.36 ms` (`~27 ns`/iter, `4.40x` faster than v2.2) and `vm_fib_24` at `6.48 ms` (`2.19x` vs. v2.2).
- **Perceus FBIP across lists, maps, records, tuples, and closure captures**: Last-use `MovePlan` analysis coupled with `TakeField`, `TakeFieldAt`, and `TakeCap` transfers unique ownership across record updates, tuple projections, and one-shot closure captures, driving `fbip_cow_list_push_5k_unique` to `439.7 us` (`~88 ns`/op, `3.04x` vs. v2.2), `fbip_cow_map_assoc_2k_unique` to `437.7 us` (`~219 ns`/op, `1.37x` vs. v2.2), and sustaining `576 iters/sec` on `fbip_cross_construct_2k`.
- **16-byte `KkStr` (with `is_flat_ascii`) and `KkBytes` zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and `KkStr` packs a 1-bit `is_flat_ascii` flag enabling O(1) grapheme/scalar indexing on pure ASCII strings (without breaking UAX #29 CRLF handling). Both `KkStr` and `KkBytes` share `Arc`-backed slices with an automatic 4 KiB / 1/4 retention-bomb compaction guard.
- **Grammar & highlight engine throughput**: Compiling Raku S05 grammars into a flat `BytecodeModule` executed on an explicit heap-stack VM (`const TRACE / FLAT / DIAG` monomorphization, bounded reusable `VmScratch`) paired with barrier-compositional Unicode/CRLF `LtmDfa` tables (UTF-8 byte-range DFAs for non-combining scalars, explicit `\r\n` and combining-mark checks, `BranchMeta` shortcuts, trailing `DfaAccept::guard` post-conditions, and `Dispatch64` bitmask pruning for cut-free `||`) and 3-tier O(N) `flatten_non_overlapping` drives `compiled_grammar_viewport_60l` to **`50.4 us`** (`19,835` viewports/sec — **`40.6x`** faster than uncompiled scan) and `incremental_1line_edit_5k_file` to **`1.4 us`** (`727,273` edits/sec). On real-world structured grammars, weak-keyed `HostGrammarCache`, `Data::record_from_sorted_small`, and canonical empty/`None` singletons bring `kikko_nix_spans_250_attrs` down to **`939.0 us`** (`~3.8 us`/attr, `1.97x` faster than v2.2) and `raku_grammar_parse_200x` to `614.6 us` (`~3.1 us`/match, `1.40x` vs. v2.2); lowering `actions Name for Grammar` directly over the 32-byte `Copy` `FlatCst` arena via `GrammarReduceFlat` / `GrammarReduceFlatOpts` completes `kikko_nix_actions_flat_250_attrs` in **`1,532.4 us`** (`~6.1 us`/attr). The canonical KK-in-KK highlight grammar scans a 60-line viewport (`kk_highlight_grammar_viewport_60l`) in **`179.3 us`** (`5,578` viewports/sec), while 4 KiB sub-line checkpoints (`SUBLINE_CHECKPOINT_STRIDE`) and horizontal viewport clipping (`highlight_viewport_clipped`) render a 120-byte window 5 MB into a 10 MiB minified single line (`minified_10mb_clipped_viewport`) in **`59.2 us`** (`16,896` viewports/sec).
- **Native `#![no_std]` RFC 8259 JSON**: Native `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-parse-strict`, `json-parse-exact-strict`, `json-stringify`, `json-stringify-pretty`, `json-stringify-strict`, `json-stringify-pretty-strict`, also exposed as `kikkoscript::json`) run `std_json_roundtrip_50x` in `177.0 us` (`~3.5 us`/roundtrip, `3.21x` faster than v2.2) while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
