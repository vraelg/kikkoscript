# Joint and Several Language-Wide Security Audit (December 2026)

> **Scope**: Full-workspace adversarial review across `kikkoscript-common`,
> `kikkoscript-derive`, `kikkoscript`, and `kikkoscript-cli` (baseline commit
> `ff0b7ef`), covering memory safety, stack safety, algorithmic complexity DoS,
> compiler/macro sandboxing, bytecode verification, regex/grammar execution,
> capability confinement (`Host::sandbox`, filesystem, TCP, subprocesses), and
> CLI workflows.
>
> **Reviewers (Simulated Joint and Several Panel)**:
> - **Trail of Bits et al.** — VM/bytecode verification, compiler/type-checker
>   DoS, parser/regex state-machine bounds, fuzzing posture, and release gates.
> - **Colin Percival** — Unix systems semantics (`open(2)`/`O_NOFOLLOW`, POSIX
>   pipes, symlinks, DNS/SSRF), PRNG misuse hazards, and minimal-trust design.
> - **Thomas Ptacek (`tptacek` on HN)** — Multi-tenant host attacker model,
>   practical exploitability of DoS/SSRF/leaks in embedded scripting engines,
>   and sharp-edge API ergonomics.

---

## Executive Summary

KikkoScript starts from an unusually strong baseline for an embedded scripting
language: `#![forbid(unsafe_code)]` across all four crates, zero external
runtime dependencies in the core VM/compiler, a 24-byte `Data` representation,
CFG stack-height bytecode verification, capability-based algebraic effects with
zero ambient I/O on `Host::sandbox()`, and explicit step/frame/memory budgets.

However, an embedded language marketed for untrusted or semi-trusted multi-tenant
scripts fails its security contract if a tiny script can **hang a host thread**,
**abort the host process via OOM or native stack overflow**, **leak memory across
runs on a long-lived server**, or **bypass host capability boundaries** via DNS
rebinding, FIFOs, or pipe deadlocks.

This audit verified **6 Critical**, **6 High**, and **5 Medium** concrete
findings directly in the source code. **All 6 Critical findings and 5 of 6 High
findings were remediated immediately** (commits `f16c1d9` and the companion
host/CLI hardening commit with regression tests in
`crates/kikkoscript/tests/security_audit_regressions.rs`); the remaining
architectural hardening items are tracked explicitly in the v1.0 release
checklist below.

---

## Part I — Joint Findings Catalog and Remediation Status

### Critical Findings

| ID | Component | Vulnerability | Status |
|---|---|---|---|
| **C1** | `kikkoscript-common/src/data.rs` (`Data::cmp_bounded`, `Ord`) | **Exponential DAG comparison hang**: `Data::Ord` / `Map` / `Set` compared two independently constructed depth-35 tuple DAGs (distinct `Arc` pointers, identical shape) in `O(2^N)` time, locking a host CPU core indefinitely inside a single `map-assoc` or `set-conj` step. | **Fixed (`f16c1d9`)**: Added lazy `(rank, ptr_a, ptr_b, extra)` visited-pair memoization in `Data::cmp_bounded` (activated past 64 visits) for `Label`, `Tuple`, `List`, `Record`, `Map`, `Set`, and `PartialBuiltin`. Exact `Ord` semantics preserved. |
| **C2** | `kikkoscript-common/src/regex.rs`, `vm/fiber/builtins.rs` | **Pre-budget `regex-replace` OOM, unbudgeted `<ws>`/`<ident>` scans, recursive left-recursion checker**: `replace_all` allocated the entire replacement output string (e.g., empty-match amplification `Qr{""}` with a large replacement) before `charge_bytes` ran; `<ws>`/`<ident>` looped without ticking the step budget; `check_grammar_left_recursion` walked rule graphs recursively. | **Fixed (`f16c1d9`)**: Added `RegexProgram::replace_all_bounded` + `RegexRuntimeError::OutputLimitExceeded` enforcing remaining `memory_budget` before buffer growth; charged `tick()` every 64 chars in `Ws`/`Ident`; rewrote `check_grammar_left_recursion` iteratively. |
| **C3** | `compiler/unify/{mod,decls}.rs`, `kikkoscript-common/src/ty.rs` | **Compile-time type-checker OOM/CPU bombs**: (1) `resolve_type_expr` capped alias depth at 32 with no total node budget, allowing 18-line `4^18` tuple alias DAGs to OOM the compiler; (2) `Ty::intersection_depth` reset its 64-term cap per recursive call, permitting `64^5` DNF blowup; (3) `Unifier::clamp_levels` walked shared HM type DAGs without a visited set or node cap. | **Fixed (`f16c1d9`)**: Added cumulative `resolve_type_budget` (`MAX_TYPE_EXPR_NODES = 50_000`) in `resolve_type_expr`; threaded a shared cumulative term budget through `Ty::intersection_depth` and `Ty::subtract_depth`; memoized visited type/row vars with a node budget in `clamp_levels`. |
| **C4** | `kikkoscript-common/src/data.rs`, `regex.rs` | **Native OS stack overflows**: (1) `drain_drop_stack` dropped `Data::Closure` recursively through `Upvalue::Strong` / `RecGroup`, overflowing the native thread stack on deep closure chains; (2) `parse_named_capture` (`$<x>=`) recursed without checking `MAX_RX_PARSE_DEPTH`. | **Fixed (`f16c1d9`)**: Extended `drain_drop_stack` to iteratively extract unique `Closure` strong upvalues and `RecGroup` slots before dropping; enforced `MAX_RX_PARSE_DEPTH` in `parse_named_capture`. |
| **C5** | `data.rs`, `effect.rs`, `expand.rs`, `builtins.rs`, `host.rs`, `kernel/mod.rs` | **Unbounded `Display`/`Debug` DAG OOM**: Formatting a depth-40 DAG (~1 KiB heap, `2^40` leaves) via `Debug for Data`, `Effect::format_unhandled`, macro errors, `builtins.rs` type errors, `HostError::TypeMismatch`, or `kernel::handle_io` (`Show`/`Write`) bypassed `format_bounded` and aborted the host process with OOM. | **Fixed (`f16c1d9` + Host commit)**: Capped `Debug for Data` at 4,096 nodes; switched `Effect::format_unhandled`, `expand.rs`, `builtins.rs`, and `HostError::TypeMismatch` to `format_preview(256)`; bounded `kernel::handle_io` `Show`/`Write` to `MAX_EXEC_OUTPUT_BYTES` via `format_bounded`. |
| **C6** | `compiler/lex.rs`, `compiler/expand.rs` | **Lexer exponential backtracking and uncapped cumulative macro AST decoding**: `find_interpolation_close_inner` retried failed nested `QQ(` scans in `O(M^15)` time on unclosed nested quotes; `MAX_DECODED_NODES` reset per macro invocation rather than cumulatively across an entire compilation. | **Fixed (`f16c1d9`)**: Propagated unclosed inner quote failure immediately in `find_interpolation_close_inner`; added cumulative `MAX_TOTAL_DECODED_NODES = 250_000` on `Expander`. |

### High Findings

| ID | Component | Vulnerability | Status |
|---|---|---|---|
| **H1** | `kikkoscript-common/src/closure.rs`, `compiler/hoist.rs` | **Mutual-recursion `RecGroup` panic and cross-run `mut` closure `Arc` cycle leak**: (a) `strip_rec_group`/`retain_rec_group_in_data` skipped `Map`/`Set`/`PartialBuiltin` and `Upvalue::load`/`store` called `.expect(...)` on `Weak::upgrade()`, risking panics if mutually recursive closures escaped inside maps/sets; (b) mutable (`mut`) captured closures that assign themselves into their own captured cell still form a classic `Arc` reference cycle that leaks heap memory until process exit. | **Partially fixed (`f16c1d9`) / Cycle arena tracked for v1.0**: Extended `strip_rec_group`/`retain_rec_group_in_data` to `Map`/`Set`/`PartialBuiltin` with a 16,384-node cap and removed `.expect(...)` panics in `Upvalue::load`/`store`. Fiber-owned slab/arena storage for `Upvalue::Strong` cells (breaking `mut` self-reference cycles deterministically on `Fiber::drop`) is scheduled for v1.0. |
| **H2** | `vm/fiber/mod.rs`, `builtins.rs` | **Fail-open `charge_host_value` truncation and O(N) single-step builtins**: `charge_host_value` silently executed `break` and returned `Ok(())` past 65,536 nodes, allowing oversized host-returned graphs to evade `memory_budget`; several linear/log-linear builtins (`str-replace`, `map-merge`, `list-reverse`) still charge only 1 VM step regardless of element count. | **Fixed for host accounting (`f16c1d9`) / Proportional step charging tracked**: `charge_host_value` now deduplicates shared `Arc` DAG identities and fails closed with a `Resource` error past 250,000 nodes (and aborts early as soon as `bytes > limit`). Proportional step charges for large collection/string builtins are tracked for v1.0. |
| **H3** | `crates/kikkoscript/src/host.rs` (`with_tcp_allowlist`) | **DNS-rebinding SSRF to loopback/private/cloud-metadata IPs and `.trim()` mismatch**: Allowlisted hostnames were checked only before DNS resolution, allowing a compromised or rebinding domain to connect to `169.254.169.254`, `127.0.0.1`, RFC1918, CGNAT, ULA, or `::ffff:127.0.0.1`; allowlist entries were not trimmed on registration. | **Fixed (Host commit)**: Added `.trim()` normalization on allowlist registration and post-resolution `tcp_resolved_ip_permitted` validation rejecting loopback, RFC1918, link-local/IMDS, CGNAT, ULA, unspecified, multicast, NAT64, and IPv4-mapped private IPs unless explicitly allowlisted as literal IPs (or `localhost` for loopback). Note: `to_socket_addrs()` remains synchronous on `std::net`; async-host callers should run DNS on a blocking pool. |
| **H4** | `crates/kikkoscript/src/host.rs` (`with_read_root_max_bytes`) | **FIFO open deadlock before `is_file()` check**: Calling `fs::File::open(&canonical_target)` before checking `symlink_metadata().file_type().is_file()` allowed an attacker-placed FIFO (named pipe) inside a read root to block the host thread indefinitely in `open(2)`. | **Fixed (Host commit)**: Added pre-open `fs::symlink_metadata` check requiring `file_type().is_file()` before `File::open`, retaining post-open `fstat` and `(dev, ino)` verification. Note: `#![forbid(unsafe_code)]` precludes raw `openat2`/`O_NOFOLLOW` syscalls without an OS-level wrapper; hosts with untrusted local writers inside the read root should mount read-only or use an OS jail. |
| **H5** | `crates/kikkoscript/src/kernel/mod.rs` (`run_command_bounded`) | **POSIX 64 KiB pipe deadlock on stderr-heavy commands**: Draining `stdout` to EOF before starting to read `stderr` deadlocked whenever a child process wrote more than the OS pipe buffer (~64 KiB on Linux) to `stderr` before closing `stdout`. | **Fixed (Host commit)**: Drains `stderr` concurrently in a `std::thread::scope` worker thread while draining `stdout` on the calling thread, killing the child promptly on truncation. Subprocess wall-clock timeout and clean environment options (`env_clear`) remain tracked for v1.0. |
| **H6** | `kikkoscript-common/src/lambda.rs`, `host.rs`, `vm/fiber/mod.rs`, `compiler/mod.rs` | **Release-mode unverified bytecode, `Opcode::NotInit` panic, recursive Pass 3, uncapped `decls`, unbudgeted `build_fiber` bootstrap, `compiler::gen` panic**: `verify_detailed` only ran in `debug_assert`; `Opcode::NotInit` reached `unreachable!` in `vm/slot.rs`; `self.decls` was uncapped; `build_fiber` ran bootstrap `Fiber::init(closure).eval()` without budgets; `compiler::gen` panicked on `trait`/`impl`. | **Fixed (`f16c1d9` + Host commit)**: `Host::build_fiber` and `Host::par_call` now invoke `Lambda::verify_detailed()` in release builds and apply all sandbox budgets to the bootstrap fiber; `verify_detailed` rejects `Opcode::NotInit`, caps `decls <= 65_536`, and runs Pass 3 iteratively; `Fiber::not_init` returns a `Bytecode` error; `compiler::gen` routes through `compile_cst`. |

### Medium and Low Findings

| ID | Component | Vulnerability | Status |
|---|---|---|---|
| **M1** | `compiler/lex.rs`, `docs/` (`QQx{...}`) | **Shell-injection footgun in `QQx{...}`**: Interpolating untrusted variables into `QQx{ls #{dir}}` passes unquoted text to `/bin/sh -c`. | **Mitigated by design / Docs**: `Exec-Shell` is disabled on `Host::new()` and `Host::sandbox()`. Prefer structured `Exec ["ls", "--", dir]` (`with_exec_allowlist`). Add shell-quoting lint/warning in future CLI linter. |
| **M2** | `module.rs`, `kikkoscript-cli/src/{fmt,test}.rs` | **Symlink traversal loops and external file overwrite**: `Module::new_from_dir` had no cumulative directory cap (allowing symlink diamonds); `kk fmt` and `kk test` followed directory and file symlinks recursively. | **Fixed (`f16c1d9` + CLI commit)**: Capped `Module::new_from_dir` at 4,096 directories; `kk fmt` and `kk test` now inspect `symlink_metadata`, skip symlinks during directory recursion (and refuse direct symlink formatting in `kk fmt`), and cap recursion depth at 64. |
| **M3** | `host.rs` (`with_seed`), `kernel/mod.rs` (`Random`) | **Non-CSPRNG misuse hazard**: `Host::with_seed` uses SplitMix64 (invertible from a single output). | **Documented (Host commit)**: Added explicit non-cryptographic security warnings on `Host::with_seed` and `kernel::Random`. Dedicated `Crypto-Random` OS-CSPRNG capability is tracked for v1.0. |
| **M4** | `vm/fiber/builtins.rs` | **32-bit / `wasm32` `i64 as usize` truncation**: Positive `i64` lengths/offsets cast directly with `as usize` could wrap modulo `2^32` on `wasm32`, bypassing bounds checks or allocating unexpected sizes. | **Fixed (`f16c1d9`)**: Replaced raw `i64 as usize` casts in `Bytes*`, `F64*`, and `StrSlice` with `usize::try_from`, plus a hard `MAX_F64_ZEROS` cap and `Vec::try_reserve_exact` on `f64-zeros`. |
| **M5** | `kikkoscript-cli/src/debug_grammar.rs`, `run.rs` | **Terminal escape injection and `ev.depth` OOM in `debug-grammar`; CLI ambient shell default**: Unescaped `input`/`rule`/`detail` strings could emit ANSI/OSC sequences; huge `ev.depth` could allocate gigabytes of spaces; `kk run` enables `handle_shell` by default for local scripts. | **Fixed for `debug_grammar` (CLI commit) / Flag tracked**: Capped `ev.depth.min(64)` and added `sanitize_terminal_text` escaping C0/C1 control characters in `debug_grammar.rs`. Adding an explicit `--sandbox` / `--allow-shell` CLI policy flag is tracked for v0.1/v1.0. |
| **L1–L4** | `format.rs:509`, `compiler/`, `fuzz/` | Minor slice-ordering guard in `count_leading_closes` (**Fixed in `f16c1d9`**); O(N^4) worst-case `analyze_scope_cycles` in `hoist.rs`, flat-chain AST/CST depth accounting, and lack of continuous `cargo-fuzz` / LibFuzzer harnesses (**Tracked for v1.0**). | **Partially fixed / Tracked for v1.0**. |

---

## Part II — Several Reviewer Perspectives

### 1. Trail of Bits et al. — Formal Invariants, Verifier, and Fuzzing Posture

- **What holds up well**: The decision to eliminate dynamic mutable protocols in
  favor of compile-time static traits, enforce `#![forbid(unsafe_code)]`, and
  back the VM with a CFG abstract-interpreting stack-height verifier puts
  KikkoScript ahead of most early-stage scripting VMs.
- **Where the deepest risk lived**: Every language with structural sharing
  (immutable `Arc` values, Hindley-Milner type variables, transparent type
  aliases) has a recurring class of **DAG-amplification vulnerabilities** where
  a linear-size input encodes an exponential tree (`2^N` or `4^N`). C1 (`Ord`),
  C3 (`resolve_type_expr`, `clamp_levels`, `Ty::intersection`), and C5
  (`Debug`/`Display` error paths) were all instances of that single root cause.
  The fixes in `f16c1d9` systematically close those DAG amplification paths by
  pairing pointer/variable memoization with cumulative budgets.
- **Required before v1.0**:
  1. Ship a dedicated `fuzz/` workspace with 6 continuous `cargo-fuzz` targets
     (lexer/reader, parser/expander, type-checker, bytecode verifier + VM,
     regex/grammar compiler+matcher, formatter idempotency) run for at least
     `10^8` executions each with AddressSanitizer/UBSan-equivalent panic &
     timeout budgets.
  2. Add a compile-time wall-clock / step cap option on `Host` (including
     `Host::with_macros(false)` for untrusted-config deployments that do not
     need user-defined `macro` definitions).
  3. Re-verify `hoist.rs` `analyze_scope_cycles` (replace `O(N^4)` reachability
     with Tarjan's `O(V + E)` SCC algorithm) and enforce iterative/bounded depth
     on flat-chained AST expressions.

### 2. Colin Percival — Unix Systems Semantics and Defense in Depth

- **Filesystem and subprocess primitives**: In Unix, checking `fstat` *after*
  `open(2)` is necessary against TOCTOU, but checking `lstat` *before* `open(2)`
  is equally necessary because `open(2)` on a FIFO blocks indefinitely waiting
  for a writer (H4). Similarly, reading a child's `stdout` to EOF before reading
  `stderr` is a textbook POSIX pipe deadlock (H5). Both are now fixed.
- **Network allowlists and DNS**: A hostname allowlist checked before
  `getaddrinfo` provides zero protection against DNS rebinding to `127.0.0.1`
  or `169.254.169.254` (H3). Validating every resolved `IpAddr` against
  non-global ranges (including IPv4-mapped IPv6 `::ffff:0:0/96` and NAT64
  `64:ff9b::/96`) closes the primary SSRF channel. For high-security multi-tenant
  hosts, note two remaining OS-level boundaries: `std::net::ToSocketAddrs` is
  blocking, and pure safe Rust cannot pass Linux `RESOLVE_BENEATH` (`openat2`)
  directly; document explicitly that multi-tenant hostile-local-writer workloads
  still belong behind OS namespaces/containers/seccomp.
- **PRNG hygiene**: SplitMix64 is fine for reproducible fuzzing and game loops,
  and catastrophic for tokens or nonces (M3). Keep `with_seed` clearly labeled
  non-cryptographic and expose a separate OS-backed CSPRNG capability (`getrandom`
  or host-supplied) if scripts ever generate identifiers or tokens.

### 3. Thomas Ptacek (`tptacek` on HN) — Practical Multi-Tenant Attacker Model

- **The real threat model for embedded scripting engines**: Memory safety in Rust
  eliminates RCE via buffer overflows, which means attackers immediately pivot
  to **availability (CPU/OOM/stack-kill DoS), SSRF, and cross-tenant resource
  exhaustion**. Before this audit, a 15-line script could lock up a host core
  via two depth-35 DAGs in a `Map` (C1), crash the server via `regex-replace`
  amplification (C2) or an unhandled DAG condition (C5), or deadlock a worker
  thread via a FIFO (H4) or stderr-heavy command (H5). Every one of those is now
  blocked and regression-tested.
- **Two structural items to fix before pitching multi-tenant untrusted execution**:
  1. **Cross-run `mut` closure `Arc` cycles (H1)**: In a long-lived Rust web
     service running untrusted scripts on every request, a 3-line script that
     stores a closure inside its own `mut` capture cell leaks memory permanently
     after the `Fiber` drops. Replacing `Upvalue::Strong(Arc<Lock<Data>>)` with
     a fiber-owned upvalue arena (or clearing captured `mut` cells owned by a
     fiber on fiber teardown) turns an unbounded slow-drip OOM leak into strict
     zero-leak reclamation.
  2. **Explicit threat-model documentation (`SECURITY.md`)**: Publish a blunt,
     one-page threat model stating clearly what `Host::sandbox()` guarantees
     (bounded CPU/heap/frames, zero ambient I/O, no unsafe code, SSRF IP
     filtering) and what it does *not* guarantee (side-channel/timing isolation,
     `mut` cycle reclamation until arena upvalues ship, protection against host
     callbacks that do unbounded work). Honest threat models earn trust; hand-wavy
     "100% sandboxed" claims get shredded on Hacker News in twenty minutes.

---

## Part III — Post-Audit Action Checklist for v1.0

- [x] **C1–C6**: DAG `Ord` memoization, bounded `regex-replace` + `<ws>`/`<ident>` budget + iterative left-recursion, bounded `resolve_type_expr` / `Ty::intersection` / `clamp_levels`, iterative `Closure` drop + regex capture depth cap, bounded `Debug`/errors/`handle_io`, lexer interpolation short-circuit + cumulative macro decode cap (`f16c1d9`).
- [x] **H1 (panic/Map/Set), H2 (fail-closed host accounting), H3 (TCP SSRF IP filter), H4 (FIFO pre-check), H5 (concurrent stderr drain), H6 (release-mode bytecode verification & `NotInit` rejection), M2–M5, L4**: Landed with 13 dedicated regression tests in `crates/kikkoscript/tests/security_audit_regressions.rs`.
- [ ] **Fiber-owned upvalue arena (H1 remainder)**: Reclaim `mut` closure cycles deterministically on `Fiber` drop.
- [ ] **Continuous `cargo-fuzz` suite**: 6 fuzz targets (lexer, parser/expander, type-checker, bytecode verifier+VM, regex/grammar, formatter) in CI.
- [ ] **Compile-time sandbox controls**: `Host::with_macros(bool)` and cumulative compilation step/time cap; replace `O(N^4)` `analyze_scope_cycles` with Tarjan SCC.
- [ ] **Subprocess hardening**: Wall-clock timeout and explicit environment allowlisting (`env_clear`) on `Host::with_exec_allowlist` / `with_shell`; CLI `--sandbox` / `--allow-shell` flags.
- [ ] **Proportional step charges**: Charge VM step budget proportionally to element/byte count in `O(N)`/`O(N log N)` builtins (`str-replace`, `map-merge`, `list-reverse`, `f64-*`).
- [ ] **Publish `SECURITY.md`**: Formal threat model, supported versions, and vulnerability disclosure policy before public v0.1/v1.0 announcement.
