# KikkoScript v2.2 Security & Infrastructure Re-Audit Report

This document records the independent adversarial Security & Infrastructure Re-Audit conducted after the v2.2 core overhaul (Waves A–F) and the subsequent Rust FOSS Critic hardening (Waves H1–H5), following the Trail of Bits (VM/bytecode/sandbox security), Colin Percival (cryptography, minimal attack surface, resource DoS, supply-chain rigor), and Thomas Ptacek (`tptacek`, practical exploitation, capability escapes, CLI/LSP/deserialization pitfalls) review methodology.

## 1. Executive Summary

| Phase | Commit | Critical | High | Medium | Low | Verdict |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Initial Post-Overhaul Re-Audit (Wave G input) | `f89fd0e` | `2` | `10` | `5` | `3` | `FAIL` |
| Wave G Remediation (`SEC-01`–`SEC-20`) | `6d5fd4f` | `0` | `0` | `0` | `0` | Remediated |
| Post-Wave H Independent Re-Audit R1 | `075b221` | `0` | `1` (`H-01`) | `5` (`M-01`–`M-05`) | `5` (`L-01`–`L-05`) | `FAIL` |
| Wave H4 Remediation (`H-01`, `M-01`–`M-05`, `L-01`–`L-05`) + Re-Audit R2 | `f2426fb` | `0` | `0` | `0` | `3` (`LOW-01`–`LOW-03`) | **`PASS`** |
| Wave H5 Final Low Closure | `82f56f1` | `0` | `0` | `0` | `0` | **`PASS`** |

All 20 Wave G findings (`SEC-01`–`SEC-20`), the Wave H R1 `High` finding (`H-01`), all 5 R1 `Medium` findings (`M-01`–`M-05`), all 5 R1 `Low` findings (`L-01`–`L-05`), and all 3 R2 `Low` findings (`LOW-01`–`LOW-03`) are closed with dedicated regression tests in [`crates/kikkoscript/tests/integration/wave_g_security_reaudit.rs`](../../crates/kikkoscript/tests/integration/wave_g_security_reaudit.rs) and [`crates/kikkoscript-cli/src/lsp.rs`](../../crates/kikkoscript-cli/src/lsp.rs).

---

## 2. Wave G Findings Ledger (`SEC-01`–`SEC-20`, Closed in `6d5fd4f` & Hardened Through `82f56f1`)

| ID | Original Severity | Summary | Remediation & Verification |
| --- | --- | --- | --- |
| `SEC-01` | Critical | Over-applied `InvokeRestart` / `TryRestart` / `RestartInvoker` tail-resumptive prompt corruption | Pushes `PromptKind::OverApply`, bypasses `tail_resumptive_locals()`, rejects bare `Data::Builtin(InvokeRestart \| TryRestart)` (`vm/fiber/effects.rs`). |
| `SEC-02` | Critical | Unchecked unary closure arity in `restart()`, `handler()`, `register_defer()`, and `enter_closure()` | `validate_unary_closure` enforces `arity > 0 && arity == 1 + partial_args.len()` eagerly at registration and entry (`vm/fiber/effects.rs`). |
| `SEC-03` | High | `Data` structural equality/order O(N) fan-out & shared-DAG map key DoS | Lazy slice/iterator `CmpTask` with `MAX_SEEN_PAIRS = 65_536`, `charge_collection_key`, and `key_structural_cost_bounded` (`<= 256` compound nodes) (`kikkoscript-common/src/data.rs`, `vm/fiber/builtins/collections.rs`). |
| `SEC-04` | High | Forged reserved `std.*` `EffectId` in untrusted `.kkb` v2 bytecode | Private `EffectId(u64)` with `from_user_raw()`; `decode_host_bytecode_untrusted` rejects reserved IDs `< 100`, verifies exact `Condition`/`Warning` names, remaps user IDs `>= 100` to `EffectId::fresh()`; `kk run --sandbox` loads untrusted bytecode via `from_bytes_untrusted` (`kikkoscript-common/src/{bytecode.rs,effect.rs,lambda.rs}`, `host/runtime.rs`, `cli/src/run.rs`). |
| `SEC-05` | High | Name-spoofed privileged host effects & ambient `Exit` | All privileged `std.*` effects authenticate strictly by reserved `EffectId` (`on_builtin_effect`); `Exit` requires explicit `Host::with_exit()` (`host/{exec,dir,net,streams,mod,runtime}.rs`). |
| `SEC-06` | High | `RecGroup` escaped-container cycle reclamation on `Fiber::drop` | Unified `ContainerKey(7, grp_ptr)` graph walk with exact `rec_pending_clones` accounting and two-pass non-nested lock acquisition (`vm/fiber/mod.rs`, `kikkoscript-common/src/closure.rs`). |
| `SEC-07` | High | Bytecode verifier missing `LoadSelf` / `CallSelf*` / `TailCallSelf*` root and arity validation | Verifier rejects `LoadSelf` when `is_root \|\| arity == 0` and validates all self-call arities (`kikkoscript-common/src/lambda.rs`). |
| `SEC-08` | High | Unhandled advisory `Warning` in `std.par` failing to re-arm declined prompts / drain `OverApply` | `eval_shared_budget` runs `rearm_declined_prompts()` + `deliver_resume_value(Data::Unit)` in a loop (`vm/fiber/mod.rs`). |
| `SEC-09` | High | Shadowed local `opaque type` leaking unsealed constructors or clobbering outer definitions | `local_declared_types_stack` seals all local types regardless of shadowing and restores outer `type_defs`/`ctor_to_adt` on block exit (`compiler/unify/{decls,infer}.rs`). |
| `SEC-10` | High | Reserved compiler identifier namespace (`__kikko_*`, `__repl_env`) & cross-module contract/trait bridge gaps | `has_synthetic_outer_lambda`, `has_traits_or_contracts`, host-global rejection, and unified `Parser::intern_user_symbol` + `UseItems::Wildcard` filter blocking reserved prefixes across all surface forms (fully closed in `82f56f1`). |
| `SEC-11` | High | Incomplete replay validation/freezing across `partial_args`, `rec_groups`, `Map`, `Set` and unbounded fallback recursion | Full container traversal failing closed past 100k visits, shared `&mut visits` budget, iterative scalar set/map equality, and compound-key fallback depth cap of `16` (`host/replay.rs`). |
| `SEC-12` | High | Default subprocess env exposure, missing `Exec-Interactive` timeout, and `with_shell()` -> `with_exec_allowlist()` downgrade gap | Default `ExecEnvPolicy::Clear`, expanded `is_forbidden_exec_env_key`, `policy.timeout` enforcement in `exec_interactive_with_policy`, and full revocation of both `Exec-Shell` and `Exec-Interactive` (handler + signature) in `with_exec_allowlist_set` (`host/exec.rs`). |
| `SEC-13` | Medium | Jailed filesystem symlink escapes, `os_which` path oracle, `mkdir-all` depth, and `mktemp` TOCTOU | Per-entry `remove_all_jailed` checks, `/` and `\` rejection in `os_which`, `mkdir_all_jailed` depth cap `64`, pinned `create_mktemp_dir_pinned` + `O_NOFOLLOW` `fchmod`, and outright `Component::ParentDir` (`..`) rejection in `symlink_jailed` blocking chained-symlink and `dir-rename` escapes (`host_os.rs`). |
| `SEC-14` | Medium | Unbounded terminal channel, negative/huge `Term-Read-Event` timeouts, `stty` PATH search, and unbounded DNS thread spawning | Bounded `sync_channel(4096)`, `0..=60_000` timeout validation, `Term-Write` size cap, fixed-path `stty` with `env_clear()`, and `MAX_IN_FLIGHT_DNS = 16` atomic CAS + RAII `DnsSlotGuard` (`host_term.rs`, `host/net.rs`). |
| `SEC-15` | Medium | Builtin work-step/memory charging gaps, `KkStr` slice retention bombs, and boot budget debit | Upfront builtin step/byte charging, `KkStr` automatic small-slice compaction, iterative `write_iterative` caps, and `build_fiber` boot-budget debit (`kikkoscript-common/src/data.rs`, `vm/fiber/builtins/`, `host/runtime.rs`). |
| `SEC-16` | Medium | Nested forbidden `impl` targets, cross-module coherence, and `Ty::Variant`/`Ty::EffectHandle` shifting | Deep overlap checking and complete `shift_vars`/`occurs` handling across all `Ty` variants (`compiler/unify/traits.rs`). |
| `SEC-17` | Medium | Unchecked dependency lookup / `u16` overflow and `is_builtin_std` missing from `ModuleId` hash | Fallible `Err(Syntax)` checks on missing deps and `u16` overflow; `is_builtin_std` hashed into `ModuleId::compute` (`compiler/{separate,interface}.rs`). |
| `SEC-18` | Low | `PartialBuiltin` arity validation in `.kkb` decode, verifier, and VM | Enforces `0 < args.len() < builtin.arity()` in bytecode deserializer, verifier, and VM dispatch (`bytecode.rs`, `lambda.rs`, `vm/fiber/effects.rs`). |
| `SEC-19` | Low | Recursive `#!` shebang stripping in formatter | Non-recursive single-shebang strip and full output re-lex verification (`format.rs`). |
| `SEC-20` | Low | `kernel::handle_shell` hardening, `chmod_jailed` cleanup, `is_pure_init` propagation, duplicate `Sha256` removal | Reserved-ID check, `env_clear()`, symlink/NUL cwd check, 30s timeout, failed-dir cleanup, `is_pure_init` propagation, and shared `kikkoscript_common::sha256::Sha256` (`kernel/mod.rs`, `host_os.rs`, `compiler/interface.rs`). |

---

## 3. Post-Wave H Re-Audit Findings (`075b221` -> `f2426fb` -> `82f56f1`)

Auditing all Wave H additions (zero-dep `kikkoscript-derive`, shared `#![no_std]` `kikkoscript::json` + `lsp.rs`, `debug_grammar.rs`, cursor-indexed `vaporize.rs`, `Unifier`/`Host`/`Fiber` refactors, `flake.nix`, and CI) uncovered **1 High**, **5 Medium**, and **5 Low** findings at `075b221`, all of which were remediated and independently verified:

| ID | Severity | Finding | Fix & Verification Commit |
| --- | --- | --- | --- |
| `H-01` | High | `std.grammar.grammar-trace` omitted capture string payload bytes from `charge_alloc`, materialized capture `String`s before charging, bypassed `push_trace` on root events, and converted all `Vec<TraceEvent>` before memory checking | Replaced `current_trace_captures` with upfront-charged `push_trace_from_trail` and `push_trace_from_map`, routed root `Enter`/`Match`/`Fail` through `push_trace*`, and added incremental `trace_events_to_data` bounds in `regex_grammar.rs` (`f2426fb`, verified `CLOSED` in R2). |
| `M-01` | Medium | `SEC-10` parser bypass of `__kikko_*` / `__repl_env` via record punning, `use`, multi-clause `fn`, `with`, `trait`, `impl`, `@pub`, and `UseItems::Wildcard` | Unified `Parser::intern_user_symbol` across all user identifier positions plus `UseItems::Wildcard` reserved-prefix skip (`f2426fb` + `82f56f1`). |
| `M-02` | Medium | `Host::with_exec_allowlist` left prior `with_shell()` `Exec-Interactive` handler active | Explicitly removes `"Exec-Interactive"` from both `handlers.named` and `effect_sigs` in `with_exec_allowlist_set` (`f2426fb` + `82f56f1`, verified `CLOSED` in R2). |
| `M-03` | Medium | `symlink_jailed` lexical depth counter bypassable via chained symlinks (`d0 -> "."`, `d1 -> "d0/.."`) and `dir-rename` depth promotion | Rejects `Component::ParentDir` (`..`), `RootDir`, and `Prefix` outright in `symlink_jailed` (`f2426fb`, verified `CLOSED` in R2). |
| `M-04` | Medium | `stringify_json` lacked in-flight step budgets and eagerly allocated `entries: Vec<_>` / `2N` stack frames | Rewrote `stringify_json` and `stringify_value_inner` with `O(depth)` lazy slice/`BTreeMap::Iter` cursor frames, `max_stack_frames` caps, in-flight `max_steps` checks (including `push_indent` spaces), and full parallel `commit_op_step_budget` refunds on every exit arm (`f2426fb` + `82f56f1`). |
| `M-05` | Medium | `kk lsp` header reader lacked line-length and header-count bounds and overwrote duplicate `Content-Length` | Added `MAX_LSP_HEADER_LINE_BYTES = 8192` via `reader.take`, `MAX_LSP_HEADERS = 64`, and fail-closed duplicate `Content-Length` rejection (`f2426fb`, verified `CLOSED` in R2). |
| `L-01`–`L-05` | Low | `parse_value_with_limits` unbounded `max_depth`, pretty-print array indentation order, CI `permissions` / `@main`, `Ty::Variant`/`Ty::EffectHandle` in `traits.rs`, `"Exit"` in `registered_effect_names`, unbounded reads in `debug_grammar.rs`, `->` tracking in `kikkoscript-derive/src/parse.rs` | Clamped `MAX_SAFE_JSON_DEPTH = 256` + iterative `data_to_json_value`, fixed lazy pretty-print array framing, set top-level `permissions: { contents: read }` + `@v19` in `.github/workflows/ci.yml`, added `Variant`/`EffectHandle` arms, gated `"Exit"` solely on `self.caps.exit`, bounded `debug_grammar.rs` reads to `16 MiB`, and tracked joint `->` arrows in `parse.rs` (`f2426fb` + `82f56f1`). |

---

## 4. Supply-Chain & Architectural Security Invariants Verified

- `#![forbid(unsafe_code)]` enforced at both `[workspace.lints.rust]` and every crate root (`0` `unsafe` blocks across the entire repository).
- Zero external normal, build, or proc-macro dependencies across all four crates (`proptest` is dev-only).
- Offline, reproducible Nix flake (`flake.nix`) running full workspace debug tests, `cargo clippy --offline --workspace --all-targets -- -D warnings`, pure `#![no_std]` unit tests on both `kikkoscript-common` and `kikkoscript`, and benchmark compilation checks.
- **Final Independent Verification Verdict**: **`VERDICT: PASS`** (`0 Critical`, `0 High`, `0 Medium`, `0 Low` remaining at `82f56f1`).
