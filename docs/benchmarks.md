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

Measured on Linux `aarch64` via `cargo bench -p kikkoscript --bench vm_bench` (optimized `--release` profile, 22 benchmarks):

| Benchmark | Iters | v2.2 Median | Min | Median | p95 | vs. v2.2 | Throughput | Notes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `prelude_cold_typecheck` | 1 | `5,982.9 us` | `7,764.1 us` | `7,764.1 us` | `7,764.1 us` | `0.77x` | `128.8 / s` | First-touch `PreludeSnapshot` baseline init (one-time process startup) |
| `frontend_lex_read_parse_1k_lines` | 30 | `1,689.5 us` | `2,095.0 us` | `2,293.3 us` | `2,580.4 us` | `0.74x` | `436.1 / s` | Full `lex -> read -> expand -> parse` on 1,000-line module |
| `unifier_complex_typed_module` | 50 | `221.8 us` | `143.6 us` | `151.0 us` | `241.0 us` | `1.47x` | `6,624.3 / s` | Hybrid-B `Unifier` on ADT + nominal record + trait + union + effect module |
| `span_format_syntax_diagnostic` | 500 | `0.3 us` | `0.3 us` | `0.3 us` | `0.5 us` | `1.00x` | `3,003,003.0 / s` | `Syntax` `Display` + multibyte UTF-8 line/caret `Span` rendering |
| `prelude_warm_typecheck` | 100 | `115.5 us` | `41.9 us` | `42.6 us` | `50.0 us` | `2.71x` | `23,471.7 / s` | Cached post-prelude `Hoister` + `Unifier` clone (`kk lsp`, `kk test`) |
| `prelude_warm_compile` | 100 | `6.2 us` | `7.3 us` | `7.5 us` | `13.5 us` | `0.83x` | `133,333.3 / s` | Cached prelude AST + separate compile to `Closure` (`251.2x` vs. v2.1 `1,884 us`) |
| `vm_fib_24` | 10 | `14,213.4 us` | `6,312.5 us` | `6,369.4 us` | `6,477.2 us` | `2.23x` | `157.0 / s` | Unmemoized recursive `fib 24 = 46368` (150,049 calls) |
| `vm_tco_sum_50k` | 20 | `5,994.9 us` | `1,233.8 us` | `1,320.9 us` | `1,375.8 us` | `4.54x` | `757.1 / s` | 50,000 tail-recursive calls (`~26 ns` / iter) |
| `fbip_cow_list_push_5k_unique` | 30 | `1,335.6 us` | `423.0 us` | `434.7 us` | `520.8 us` | `3.07x` | `2,300.4 / s` | 5,000 unique-owner in-place `List::append` ops via `MovePlan` (`~87 ns` / op) |
| `fbip_cow_map_assoc_2k_unique` | 20 | `597.8 us` | `438.3 us` | `447.0 us` | `554.5 us` | `1.34x` | `2,237.2 / s` | 2,000 unique-owner in-place `BTreeMap::insert` ops via `MovePlan` (`~224 ns` / op) |
| `fbip_cross_construct_2k` | 20 | — | `1,681.0 us` | `1,699.6 us` | `1,816.0 us` | — | `588.4 / s` | 2,000 cross-construct O(N) Vaporization updates across `on-raise`, `TakeFieldAt`, `match`, and helper |
| `shared_map_10_branches_2k` | 15 | — | `1,673.8 us` | `1,703.2 us` | `1,830.3 us` | — | `587.1 / s` | 10 forked 200-update branches over shared 2,000-entry `Map` (CoW structural sharing) |
| `std_json_roundtrip_50x` | 10 | `567.6 us` | `165.3 us` | `167.5 us` | `255.3 us` | `3.39x` | `5,968.6 / s` | 50x `#![no_std]` native RFC 8259 parse + compact stringify (`~118B` object, `~3.4 us` / roundtrip) |
| `raku_grammar_parse_200x` | 20 | `859.3 us` | `582.7 us` | `598.5 us` | `682.6 us` | `1.44x` | `1,670.8 / s` | 200x multi-rule Raku S05 grammar matches with Unicode 17.0 NFC/grapheme defaults (`~3.0 us` / match) |
| `kikko_nix_spans_250_attrs` | 20 | `1,847.6 us` | `820.3 us` | `909.0 us` | `953.6 us` | `2.03x` | `1,100.1 / s` | Zero-copy `Span-Node` parse of 250-attr Nix file (custom `ws` + `rule:a`, `~3.6 us` / attr) |
| `uncompiled_grammar_viewport_60l` | 30 | — | `1,946.2 us` | `1,992.0 us` | `2,075.2 us` | — | `502.0 / s` | 20-rule `proto`/`multi` flat highlight scan of 60-line viewport (uncompiled bytecode VM baseline) |
| `compiled_grammar_viewport_60l` | 30 | — | `49.9 us` | `50.4 us` | `59.1 us` | — | `19,850.7 / s` | Same 60-line viewport via `CompiledGrammar` + Hybrid LTM-DFA (`39.5x` over uncompiled) |
| `incremental_1line_edit_5k_file` | 200 | — | `1.4 us` | `1.4 us` | `1.8 us` | — | `705,716.3 / s` | 1-line edit + early convergence + 3-tier O(N) `flatten_non_overlapping` on 5,000-line file (`~1.4 us` / edit) |
| `std_concurrency_queue_200_msgs` | 20 | `1,823.2 us` | `1,997.5 us` | `2,077.0 us` | `2,171.6 us` | `0.88x` | `481.5 / s` | Producer/consumer cooperative green tasks over bounded `make-queue 16` (`~10.4 us` / msg) |
| `kikko_nix_actions_flat_250_attrs` | 20 | — | `1,481.1 us` | `1,501.2 us` | `1,543.9 us` | — | `666.1 / s` | Direct `FlatCst` `actions` reduction over 250-attr Nix file (`Nix-Count.parse.top`, `~6.0 us` / attr) |
| `kk_highlight_grammar_viewport_60l` | 50 | — | `177.5 us` | `179.9 us` | `265.1 us` | — | `5,559.4 / s` | Canonical KK-in-KK highlight grammar 60-line viewport scan (`lines 200..260`) |
| `minified_10mb_clipped_viewport` | 200 | — | `57.8 us` | `59.0 us` | `67.5 us` | — | `16,960.7 / s` | 120B horizontal clipped viewport at 5 MB offset in 10 MiB minified single line |

## Interpreting Performance Characteristics

- **Startup & separate-compilation latency**: Caching built-in source text via `OnceLock<Arc<Source>>`, flattening prelude macros, lazily compiling built-in `std.*` macros only when referenced, and applying budgeted trait-head prefiltering keeps one-time `prelude_cold_typecheck` at `7.76 ms` (`128.8 / s`). For warm incremental compiles and IDE/test loops, `PreludeSnapshot` sharing combined with whole-dependency `ElabNamesView` elision and lazy `PortableModuleShape` binding drives `prelude_warm_compile` to **`7.5 us`** (`133,333` compiles/sec) and `prelude_warm_typecheck` to **`42.6 us`** (`23,472` typechecks/sec, `2.71x` faster than v2.2), while `unifier_complex_typed_module` completes in `151.0 us` (`1.47x` vs. v2.2).
- **Portable Core `.kkb` v2 bytecode, load-time superinstruction fusion, and relaxed uncurrying**: Emitting the 71 portable Core opcodes on the wire and fusing the 16 interpreter-local superinstructions at load time — combined with relaxed `uncurry_sst` and fixed-width operand encoding — holds `vm_tco_sum_50k` at `1.32 ms` (`~26 ns`/iter, `4.54x` faster than v2.2) and `vm_fib_24` at `6.37 ms` (`2.23x` vs. v2.2).
- **Perceus FBIP across lists, maps, records, tuples, and closure captures**: Last-use `MovePlan` analysis coupled with `TakeField`, `TakeFieldAt`, and `TakeCap` transfers unique ownership across record updates, tuple projections, and one-shot closure captures, driving `fbip_cow_list_push_5k_unique` to `434.7 us` (`~87 ns`/op, `3.07x` vs. v2.2), `fbip_cow_map_assoc_2k_unique` to `447.0 us` (`1.34x` vs. v2.2), and sustaining `588 iters/sec` on `fbip_cross_construct_2k`.
- **16-byte `KkStr` (with `is_flat_ascii`) and `KkBytes` zero-copy slicing**: Strings `<= 14` bytes live inline with zero heap allocation, and `KkStr` packs a 1-bit `is_flat_ascii` flag enabling O(1) grapheme/scalar indexing on pure ASCII strings (without breaking UAX #29 CRLF handling). Both `KkStr` and `KkBytes` share `Arc`-backed slices with an automatic 4 KiB / 1/4 retention-bomb compaction guard.
- **Grammar & highlight engine throughput**: Compiling Raku S05 grammars into a flat `BytecodeModule` executed on an explicit heap-stack VM (`const TRACE / FLAT / DIAG` monomorphization, bounded reusable `VmScratch`) paired with barrier-compositional Unicode/CRLF `LtmDfa` tables (UTF-8 byte-range DFAs for non-combining scalars, explicit `\r\n` and combining-mark checks, `BranchMeta` shortcuts, trailing `DfaAccept::guard` post-conditions, and `Dispatch64` bitmask pruning for cut-free `||`) and 3-tier O(N) `flatten_non_overlapping` drives `compiled_grammar_viewport_60l` to **`50.4 us`** (`19,851` viewports/sec — **`39.5x`** faster than uncompiled scan) and `incremental_1line_edit_5k_file` to **`1.4 us`** (`705,716` edits/sec). On real-world structured grammars, weak-keyed `HostGrammarCache`, `Data::record_from_sorted_small`, and canonical empty/`None` singletons bring `kikko_nix_spans_250_attrs` down to **`909.0 us`** (`~3.6 us`/attr, `2.03x` faster than v2.2) and `raku_grammar_parse_200x` to `598.5 us` (`~3.0 us`/match, `1.44x` vs. v2.2); lowering `actions Name for Grammar` directly over the 32-byte `Copy` `FlatCst` arena via `GrammarReduceFlat` completes `kikko_nix_actions_flat_250_attrs` in **`1,501.2 us`** (`~6.0 us`/attr). The canonical KK-in-KK highlight grammar scans a 60-line viewport (`kk_highlight_grammar_viewport_60l`) in **`179.9 us`** (`5,559` viewports/sec), while 4 KiB sub-line checkpoints (`SUBLINE_CHECKPOINT_STRIDE`) and horizontal viewport clipping (`highlight_viewport_clipped`) render a 120-byte window 5 MB into a 10 MiB minified single line (`minified_10mb_clipped_viewport`) in **`59.0 us`** (`16,961` viewports/sec).
- **Native `#![no_std]` RFC 8259 JSON**: Native `#![no_std]` VM builtins (`json-parse`, `json-parse-exact`, `json-stringify`, `json-stringify-pretty`, also exposed as `kikkoscript::json`) run `std_json_roundtrip_50x` in `167.5 us` (`~3.4 us`/roundtrip, `3.39x` faster than v2.2) while enforcing strict in-flight step and memory budgets.
- **Pure-Rust `#![forbid(unsafe_code)]` bytecode VM**: All measurements are achieved with zero `unsafe`, zero JIT, and zero external runtime or proc-macro crates across all four workspace crates.
