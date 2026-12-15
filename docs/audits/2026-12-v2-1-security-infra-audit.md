# KikkoScript v2.1–v2.2 Security & Infrastructure Audit Report

> **Date:** December 2026  
> **Simulated Review Panel:** Trail of Bits (language/VM/parser security), Colin Percival (cryptographic hygiene, resource accounting, minimal attack surface), and Thomas Ptacek (`tptacek` — practical systems security, sandboxing, SSRF, subprocess & supply-chain hardening).  
> **Scope:** Full audit of `kikkoscript-common`, `kikkoscript`, `kikkoscript-derive`, `kikkoscript-cli` (including Umibudo package manager, host OS/Net/Exec/Term capabilities, concurrency/parallelism, Rust FFI, `mut` semantics, and `.kkb` v1 bytecode serialization), verified across commits `f90e449`..`21cf70e`.

---

## Executive Summary

KikkoScript maintains an unusually strong security baseline for an embeddable scripting runtime: `#![forbid(unsafe_code)]` across all four workspace crates, zero external runtime dependencies across all four crates (including the `kk` CLI), `#![no_std]` + `alloc` core crates, default-deny algebraic capability effects, and a full CFG abstract-interpreting bytecode verifier.

This audit identified **6 Critical**, **10 High**, **8 Medium**, and **4 Low** security and soundness findings across the compiler, VM, concurrency/parallelism runtime, Rust FFI boundary, Umibudo dependency fetcher, host OS/network/subprocess drivers, and CLI confinement flags. **All 28 findings have been remediated and locked down with automated regression tests across Waves 1–7.**

---

## Findings Ledger

### Critical Findings

| ID | Component | Issue & Root Cause | Fix & Verification |
| --- | --- | --- | --- |
| **CRIT-1** | Umibudo (`deps.rs`) | Git CLI invocations lacked `--` option terminators and URL scheme validation, enabling argument injection (`--upload-pack=...`) or unsafe schemes (`ext::`, `file://` outside explicit paths) via malicious `Umibudo.toml` manifests. | Added strict URL allowlist (`https://`, `http://`, `ssh://`, `git://`, `git@...`, and canonical local repos), `--` separators, `GIT_TERMINAL_PROMPT=0`, and `-c protocol.ext.allow=never` in Wave 3 (`7f5dc6a`); tested in `deps::tests::umibudo_wave_3_supply_chain_hardening_regressions`. |
| **CRIT-2** | Umibudo (`deps.rs`) | Package dependency trees did not reject symlinks or path traversal outside `.umibudo/deps/<name>`, nor verify full directory content hashes against `Umibudo.lock`. | Added deterministic FIPS 180-4 SHA-256 content-tree hashing (`sha256` in `Umibudo.lock`), symlink/escape rejection on fetch and load, and offline tamper detection in Wave 3 (`7f5dc6a`). |
| **CRIT-3** | Host Subprocess (`host.rs`) | `Exec-Proc` allowed arbitrary script `cwd` (including symlinked dirs) and dangerous environment variables (`LD_PRELOAD`, `LD_LIBRARY_PATH`, `BASH_ENV`, `IFS`, `GIT_SSH_COMMAND`, etc.). | Added `Host::with_exec_cwd_roots`, `symlink_metadata` check rejecting symlink `cwd`, and `is_forbidden_exec_env_key` deny-list across `Exec-Proc` and `Exec-Interactive` in Waves 3 (`7f5dc6a`) and 6 (`d6f977c`); tested in `security_audit_regressions.rs` and `cli_security_audit.rs`. |
| **CRIT-4** | Effect Dispatch (`effect.rs`, `compile.rs`, `host.rs`) | Built-in privileged `std.*` effects matched by string name allowed an untrusted script declaring `effect Dir-Read-File` or `effect Par-Map` to forge privileged host calls or violate return-type soundness. | Reserved authenticated `EffectId` constants `10..=53` minted exclusively for `Source::builtin_std` sources; gated all privileged host handlers via `Host::on_builtin_effect` (`matches_builtin`) in Waves 1 (`f90e449`) and 6 (`d6f977c`); verified in `security_audit_regressions.rs`. |
| **CRIT-5** | Type Soundness (`unify/infer.rs`) | Generalizing `mut` bindings inside `do`/`mod` blocks bypassed the ML value restriction, allowing a single mutable cell to be written at one type and read at another. | Enforced strict ML value restriction (`non-generalizable`) on every `mut` binding in `do` and `mod` scopes in Wave 1 (`f90e449`); regression-tested in `security_audit_regressions.rs`. |
| **CRIT-6** | Contract Soundness (`elaborate.rs`) | Chained `where` boundary contracts (`type B = A where p2`) did not re-verify ancestor contract predicates (`A`'s `p1`) when a `:use-value` restart supplied a replacement value. | Re-verified the full contract prefix `checks[..=idx]` on `:use-value` restart replacement in Wave 1 (`f90e449`) and Wave 5 (`9129e6a`). |

### High Findings

| ID | Component | Issue & Root Cause | Fix & Verification |
| --- | --- | --- | --- |
| **HIGH-1** | Host TCP (`host.rs`) | DNS-rebinding SSRF: allowlisted hostnames could resolve to non-global IPs (loopback, RFC 1918, link-local `169.254.169.254`, CGNAT `100.64/10`, IPv4-mapped IPv6, NAT64 `64:ff9b::/96`, 6to4, Teredo). | Added `tcp_resolved_ip_permitted` + `is_non_global_ip` blocking all non-global IPv4/IPv6 ranges unless explicitly allowlisted as a literal IP, plus bounded DNS/connect timeouts and RAII socket slot caps in Wave 3 (`7f5dc6a`); tested in `host::tcp_ssrf_tests`. |
| **HIGH-2** | Host FS (`host_os.rs`) | Jailed `Dir-Cap` operations could be raced via root directory swaps (`mv root evil`) or symlink replacement between path validation and `open`/`mkdir`/`chmod`/`remove`. | Pinned `(dev, ino)` on `JailedDirCap` construction (`pin_root_dev_ino`), validated on every operation, enforced `O_NOFOLLOW | O_NONBLOCK`, fd-level `fchmod`, and non-following iterative `remove_all_jailed` (capped at 65,536 entries, depth 64) in Waves 3 (`7f5dc6a`) and 6 (`d6f977c`). |
| **HIGH-3** | CLI `--forbid-root` (`host_os.rs`, `run.rs`) | Checking only real/effective UID could miss saved set-UID (`suid`) or filesystem UID (`fsuid`) `0` on Linux, or fail open if `/proc/self/status` was unreadable. | Implemented `current_os_all_uids` reading `[ruid, euid, suid, fsuid]` with strict fail-closed rejection in `enforce_forbid_root` in Wave 3 (`7f5dc6a`); tested in `run::tests::forbid_root_rejects_uid0_euid0_suid0_fsuid0_and_uid_lookup_errors`. |
| **HIGH-4** | `std.concurrency` (`std_concurrency.kk`) | Losing branch of `race` did not recursively cancel spawned child tasks or preserve queue waiter wakeups under concurrent cancellation. | Isolated child task trees per `race` branch with deterministic LIFO `defer` unwind and queue waiter re-signaling in Wave 4 (`12300ef`); tested in `wave_4_vm_perf_json_concurrency_par_and_supervisor_regressions`. |
| **HIGH-5** | `std.par` (`host.rs`) | Simultaneous panics across multiple worker threads inside `std::thread::scope` could abort or drop error details; impure host callbacks could execute across threads. | Added `with_impure_fn`/`with_impure_raw_fn` runtime purity flags, panic capture across all workers, and deterministic error aggregation in Wave 4 (`12300ef`). |
| **HIGH-6** | Bytecode Verifier (`lambda.rs`, `host.rs`) | `Host::call_fn` did not re-verify crafted `Closure`/`Lambda` bytecode before execution, and `InitRecGroup` / `TailCall` / `TailCallSelf` edge cases needed strict CFG validation. | Enforced `verify_callable_detailed` in `Host::call_fn`, verified all 59 opcodes in `verify_single_frame`, and rejected `TailCall`/`TailCallSelf` in root frames in Waves 1 (`f90e449`) and 4 (`12300ef`). |
| **HIGH-7** | CLI Capabilities (`run.rs`) | `validate_cli_dir` checked `fs::metadata` (following symlinks), allowing `--ro-dir` / `--rw-dir` / `--allow-mktemp` to accept symlinked paths or symlink ancestors. | Hardened `validate_cli_dir` to verify `fs::symlink_metadata` on both the target directory and every ancestor path component in Wave 6 (`d6f977c`); tested in `run::tests::cli_run_supports_wave6_flags_args_exit_code_and_symlink_dir_rejection`. |
| **HIGH-8** | Host Stdin (`host.rs`) | Unbounded `BufRead::read_line` allows a malicious or noisy stream without newlines to exhaust host memory. | Implemented chunked `read_bounded_line` enforcing `stdin_max_bytes` (default `SANDBOX_MAX_READ_BYTES = 4 MiB`) and `Read::take(limit + 1)` caps on `Read-Stdin` / `Read-Stdin-Bytes` in Wave 6 (`d6f977c`); tested in `wave6_cli_tui_os.rs`. |
| **HIGH-9** | VM Budgets (`vm/fiber/ops.rs`, `host.rs`) | Deep structural equality (`==`) on large DAG values and inline `HostFn` calls did not debit VM step budgets, enabling CPU amplification within tight `Host::sandbox` budgets. | Charged step budgets inside `Fiber::eq_bounded`, `Host::call_fn` bare-label/HostFn fast paths, and `str-repeat` O(N) memory-budget accounting in Waves 1 (`f90e449`) and 5 (`9129e6a`). |
| **HIGH-10** | `.kkb` Bytecode Codec (`bytecode.rs`) | Deserializing binary bytecode introduces untrusted-input risks: bit-flip tampering, OOM preallocation bombs (`Vec::with_capacity(u32::MAX)`), forged reserved `EffectId`s, and unverified jumps. | Implemented constant-time FIPS 180-4 SHA-256 verification before parsing, capped preallocations (`MAX_PREALLOC = 1024`), enforced depth/size bounds, decoded all `Source` entries with `User` provenance only, cross-checked reserved `EffectId`s `< 100`, and mandated `Lambda::verify_detailed()` before returning `Ok` in Wave 7 (`21cf70e`). |

### Medium Findings

| ID | Component | Issue & Remediation |
| --- | --- | --- |
| **MED-1** | `std.par` (`host.rs`) | Spawning parallel worker threads under tiny step budgets was uncharged. Added per-spawn step budget charge in Wave 4 (`12300ef`). |
| **MED-2** | `std.par` + Regex (`vm/fiber/mod.rs`) | `T` parallel regex workers could each spend up to the remaining parent budget (`T`-fold overspend). Implemented atomic shared-budget leasing (`take_op_step_budget` / `commit_op_step_budget`) in Wave 4 (`12300ef`). |
| **MED-3** | Subprocess Output (`kernel/mod.rs`) | Killed subprocesses whose grandchildren kept stdout/stderr pipes open could stall pipe drain threads indefinitely. Added bounded `DRAIN_GRACE` timeouts and RAII `ChildGuard` cleanup in Wave 3 (`7f5dc6a`). |
| **MED-4** | `EffectTrace` Replay (`host.rs`) | Mutable `Upvalue::Strong` closures embedded in recorded effect payloads could mutate after recording, corrupting replay fidelity. Added `freeze_replay_data` snapshotting and structural `replay_data_eq` in Wave 1 (`f90e449`). |
| **MED-5** | `Session` Sandbox (`session.rs`) | `Session::reset_with_prelude` needed to preserve `step_budget`, `max_frames`, `memory_budget`, and `allow_user_macros` across resets. Fixed and regression-tested in Wave 2 (`c588d1a`). |
| **MED-6** | Regex/Grammar DoS (`regex.rs`) | Very large inputs to `parse_grammar` lacked an upfront byte-size cap, and repeated grammar calls re-ran left-recursion graph analysis on every call. Added `InputTooLarge` check and per-fiber `Weak<RecordData>` LR cache in Wave 5 (`9129e6a`). |
| **MED-7** | `Host::with_clock_sleep` (`host.rs`) | Unbounded guest sleep could stall a host thread indefinitely. Capped `Clock-Sleep` at 60,000 ms by default (configurable via `with_clock_sleep_max_ms`) and gated behind `CLOCK_SLEEP_EFFECT_ID` in Wave 6 (`d6f977c`). |
| **MED-8** | `Proc-Req.timeout-ms` (`host.rs`) | Guest per-call timeout must never weaken a tighter host `with_exec_timeout` policy, and non-positive values must fail closed. Implemented `min(host_timeout, guest_timeout)` capped at 600,000 ms and `Proc-Denied` on `<= 0` in Wave 6 (`d6f977c`). |

### Low & Informational Findings

| ID | Component | Issue & Remediation |
| --- | --- | --- |
| **LOW-1** | `kk run` Exit Codes (`host.rs`, `run.rs`) | Clamping negative or `> 255` exit codes via `code.clamp(0, 255)` or `code & 0xff` can turn non-zero failure codes (`-1`, `256`) into `0` (false success). Normalized via `normalize_exit_code`: `0 -> 0`, `1..=255 -> code`, all other values -> `1` (Wave 6, `d6f977c`). |
| **LOW-2** | Terminal Restoration (`host_term.rs`, `std_term.kk`) | Abnormal exits or `std.io.exit` inside raw/alt-screen mode can leave user terminals unusable. Combined lexical `defer` LIFO unwinding (`Fiber::exit_with_defers`) with `PosixTermDriver`'s Rust RAII `Drop` restoration (Wave 6, `d6f977c`). |
| **LOW-3** | ANSI Injection (`vm/fiber/grapheme.rs`) | Untrusted strings rendered in CLI/TUI outputs can embed forged ANSI escape sequences. Added built-in `str-scrub-ansi` stripping CSI/OSC/ESC sequences cleanly (Wave 5, `9129e6a`). |
| **LOW-4** | `Host::with_fn` Trust Boundary (`host.rs`) | Native Rust callbacks execute inline outside static effect rows and `EffectTrace`. Documented explicit determinism/replay contract and added `with_impure_fn` / `with_impure_raw_fn` opt-outs for parallel safety (Waves 1 & 4). |

---

## Cryptographic & Supply-Chain Hygiene Checklist (Colin Percival)

- **SHA-256 (`kikkoscript-common/src/sha256.rs`)**: Pure safe-Rust `#![no_std]` FIPS 180-4 implementation verified against NIST test vectors; shared by `sha256-bytes`/`sha256-hex`, Umibudo lockfile hashing, `.kkb` integrity trailers, and `KKBEXEC1` standalone binary footers.
- **Constant-Time Digest Comparison**: `.kkb` trailer verification uses constant-time XOR accumulation (`ct_eq_32`).
- **CSPRNG vs. Deterministic PRNG**: Cryptographic randomness (`Csprng-Bytes`, reading verified character device `/dev/urandom`, capped at 64 KiB/call) is strictly isolated from SplitMix64 (`Host::with_seed` / `Random`).
- **Zero External Runtime Dependencies**: Zero crates.io runtime dependencies across all 4 crates (`kikkoscript-common`, `kikkoscript`, `kikkoscript-derive` aside from proc-macro build tooling, and `kikkoscript-cli`), minimizing supply-chain attack surface to Rust stdlib alone.

---

## Verification Matrix

All security and soundness invariants are verified continuously by:
- `crates/kikkoscript/tests/security_audit_regressions.rs`
- `crates/kikkoscript/tests/kikko_security_capabilities.rs`
- `crates/kikkoscript/tests/soundness_fuzzer.rs` (Proptest type & effect soundness)
- `crates/kikkoscript/tests/wave5_raku_completeness.rs`
- `crates/kikkoscript/tests/wave6_cli_tui_os.rs`
- `crates/kikkoscript-cli/tests/cli_security_audit.rs`
- `crates/kikkoscript-cli/tests/build_standalone.rs`
- `crates/kikkoscript-common/src/bytecode.rs` unit tests
- `timeout 300 nix flake check --max-jobs 1 --cores 2`
