# KikkoScript Security Model and Vulnerability Policy

This document states clearly what KikkoScript's sandbox guarantees, what it does
**not** guarantee, and how to report security issues.

---

## 1. Threat Model for Embedded Hosts (`Host::sandbox`)

KikkoScript is designed to safely embed untrusted or semi-trusted user scripts,
rules, plugins, and configuration expressions inside Rust host applications
(including long-lived multi-tenant servers and `#![no_std]` / WebAssembly
runtimes).

### Guarantees Provided by `Host::sandbox(step_budget)`

1. **Memory Safety (`#![forbid(unsafe_code)]`)**:
   - All four workspace crates (`kikkoscript-common`, `kikkoscript-derive`,
     `kikkoscript`, `kikkoscript-cli`) enforce `#![forbid(unsafe_code)]`.
   - Core crates (`kikkoscript-common`, `kikkoscript`) have zero external
     runtime dependencies and compile under `#![no_std] + alloc`.
2. **Zero Ambient I/O Capabilities**:
   - Neither `Host::new()` nor `Host::sandbox()` grants filesystem, network,
     subprocess, clock, randomness, or environment-variable access.
   - Every host capability must be explicitly opted into via typed capability
     builders (`with_stdout`, `with_env_map`, `with_read_root`, `with_tcp_allowlist`,
     `with_exec_allowlist`, `with_shell`, `with_seed`, `with_clock`, `on_effect`).
   - The CLI (`kk run`, `kk repl`) disables `Exec-Shell` and `Exec` by default
     unless `--allow-shell` is explicitly passed, offers `--sandbox` for
     resource-bounded, macro-disabled execution, requires explicit
     `--trust-manifest-caps` before `kk build` honors capability escalations
     from `Umibudo.toml` `[build]`, authenticates `.umibudo/cache/` entries
     with HMAC-SHA256 before decoding/parsing, strips `.git` and verifies
     cached `.umibudo/deps/` checkouts purely in Rust via HMAC-sealed full-tree
     SHA-256 digests, and opens CLI targets with `O_NOFOLLOW | O_NONBLOCK`
     bounded regular-file checks.
3. **Bounded CPU, Stack, and Heap Execution**:
   - **Instruction steps**: `with_step_budget` caps VM steps, regex/grammar
     backtracking steps, and proportional `O(N)` collection/string builtin work.
   - **Call depth**: `with_max_frames` caps VM call frames (`SANDBOX_MAX_FRAMES = 256`).
   - **Heap growth**: `with_memory_budget` (`SANDBOX_MEMORY_BUDGET = 16 MiB`)
     accounts for allocations, regex replacement output, `to-string` output, and
     fail-closed host-returned values.
   - **Native stack safety**: `Data`, `Closure`, `PartialBuiltin`, `Fiber`
     unwinding, `Ord`/`Eq`/`Display`/`Debug`, bytecode verification, and
     grammar left-recursion checking use iterative algorithms or hard depth
     caps so guest values cannot trigger native OS stack overflows.
   - **DAG-amplification resistance**: `Data::cmp_bounded` (`Ord`/`Map`/`Set`),
     `Debug`, `format_preview`, `Unifier::resolve_type_expr`, `clamp_levels`,
     and `Ty::intersection`/`subtract` use pointer/variable memoization and
     cumulative node budgets.
   - **Cycle reclamation**: Immutable mutual recursion uses weak `RecGroup`
     back-edges; `mut` captured closure cycles are tracked per `Fiber` and
     reclaimed deterministically on `Fiber::drop` without affecting closures
     that escaped to the host.
4. **Bytecode Integrity Verification**:
   - `Host::build_fiber` and `Host::par_call` run CFG stack-height verification
     (`Lambda::verify_detailed` / `verify_callable_detailed`) in release builds
     before executing any bytecode, rejecting crafted opcodes (`Opcode::NotInit`),
     invalid jumps, capture out-of-bounds, and stack underflows cleanly.
5. **Compile-Time Sandboxing**:
   - `Host::with_macros(false)` disables user-defined compile-time `macro`
     declarations entirely for untrusted configuration/rule workloads.
   - When user macros are enabled, expansion runs in a pure, zero-I/O `Fiber`
     capped by `MAX_EXPANSION_DEPTH`, `MAX_TOTAL_EXPANSIONS`,
     `MAX_TOTAL_MACRO_STEPS`, `MAX_TOTAL_DECODED_NODES`, and
     `MAX_MACRO_MEMORY_BYTES`.
6. **Hardened Optional Capability Builders**:
   - `Host::with_read_root`: canonicalizes paths inside the root, pre-checks
     `symlink_metadata().is_file()` before `File::open` (preventing FIFO
     `open(2)` hangs), re-verifies `(dev, ino)` and canonical root post-open,
     and caps reads at `SANDBOX_MAX_READ_BYTES` (4 MiB).
   - `Host::with_tcp_allowlist`: enforces per-`Fiber` RAII socket closure,
     atomic concurrent socket caps, non-blocking reads, and post-resolution IP
     filtering rejecting loopback, RFC1918, cloud metadata (`169.254.0.0/16`),
     CGNAT, ULA, NAT64, and IPv4-mapped private IPs unless explicitly
     allowlisted as literals or `localhost`.
   - `Host::with_exec_allowlist` / `with_shell`: drains stdout and stderr
     concurrently (preventing 64 KiB POSIX pipe deadlocks), enforces output
     byte caps, and supports wall-clock timeouts (`with_exec_timeout`) and
     environment isolation (`with_exec_env_allowlist`, `with_exec_env_map`).

### Explicit Non-Goals and Host Responsibilities

1. **No Timing or Side-Channel Isolation**: KikkoScript is a bytecode VM, not a
   constant-time cryptographic enclave. Do not run untrusted code in the same
   address space as raw cryptographic secret keys if speculative execution or
   cache-timing side channels are in your threat model.
2. **Non-Cryptographic `Host::with_seed`**: `Host::with_seed` / `kernel::Random`
   uses deterministic SplitMix64 for reproducible tests and simulations. Never
   use it for tokens, nonces, passwords, or keys.
3. **Synchronous DNS in `with_tcp_allowlist`**: `std::net::ToSocketAddrs` is
   blocking. Async host runtimes (Tokio, smol) should execute TCP open effects
   on a dedicated blocking thread pool or provide an async `on_effect` handler.
4. **Hostile Local Writers Inside a `with_read_root` Directory**: Pure safe
   Rust (`#![forbid(unsafe_code)]`) cannot invoke Linux `openat2(..., RESOLVE_BENEATH)`
   directly. If untrusted local OS processes have write access to the read root,
   mount the root read-only or enforce OS-level containment (containers,
   Landlock, seccomp, or OpenBSD `unveil`/`pledge`).
5. **Host Callbacks (`with_fn` / `with_raw_fn` / `on_effect`)**: The VM cannot
   preempt unbounded CPU or heap work performed inside Rust callbacks you
   register. Keep host callbacks bounded and avoid panics.
6. **Legacy Shell Execution (`std.os.exec-shell` / `Exec-Shell`)**: `Exec-Shell` passes
   strings to `/bin/sh -c`. Never enable `with_shell()` for untrusted scripts;
   prefer shell-free `std.os.cmd` (`cmd ["prog", arg]`) and structured `argv`
   `std.os.exec-proc` (`Exec-Proc`) with `with_exec_proc_allowlist` plus
   `with_exec_timeout` and `with_exec_env_allowlist`.

---

## 2. Per-Package Effect Isolation (`allow-effects = []`) and Confused Deputy Limits

Every `[dependencies]` and `[dev-dependencies]` edge in `Umibudo.toml` defaults to
`allow-effects = []` and `allow-macros = false`.

### What `allow-effects = []` Guarantees

Polarity-aware static effect analysis (`kikkoscript::analyze_package_effects`)
verifies that an isolated dependency cannot:
- perform any unlisted concrete host capability effect during module initialization;
- originate, mint, or return an unlisted host capability effect in positive
  (covariant) position inside exported functions, closures, records, ADTs,
  `where` contracts, or trait `impl`s;
- smuggle unlisted effects through re-exported or shadowed effect handles or
  through module-level mutable state (`Module-Mut`); or
- inject compile-time code into importing callers via exported macros unless the
  edge explicitly sets `allow-macros = true`.

### Confused Deputy Limits (What `allow-effects = []` Does Not Eliminate)

Static capability isolation prevents an untrusted dependency from forging host
effects on its own, yet it does **not** magically eliminate Confused Deputy
attacks when a privileged caller hands effectful callbacks or thunks into that
dependency:

1. **Polymorphic callback amplification** (`helper :: (String -> Int can e) -> Int can e`):
   A pure dependency that accepts an effect-polymorphic callback cannot mint
   concrete effects, yet it fully controls the arguments passed to the callback,
   the ordering of calls, whether the callback is suppressed, and how many times
   it is invoked. Passing a raw privileged closure (such as writing files,
   spawning subprocesses, or issuing network requests) lets the pure dependency
   amplify, reorder, or redirect those calls within the caller's privileges.
2. **Negative-polarity (contravariant) effect parameters** (`with-hook :: (() -> a can Read-Env) -> a`):
   A pure dependency cannot synthesize `Read-Env` itself, yet if a privileged
   caller supplies a thunk carrying `Read-Env`, the dependency controls whether,
   when, and how many times that thunk executes and can wrap it in `on-effect`
   to intercept, suppress, or spoof `Read-Env` responses.

### Recommended Safeguards and Workarounds

- **Pass pure callbacks or tightly attenuated single-purpose closures**:
  Before handing any callback to an untrusted dependency, attenuate directory
  capabilities with `std.os.dir-downgrade-ro` and `std.os.dir-open-sub`, and
  wrap effectful closures with explicit argument allowlists, invocation caps or
  rate limits, and idempotency checks.
- **Keep raw privileged effects outside untrusted higher-order combinators**:
  Never pass raw `Exec-Proc`, `Dir-Write-Bytes`, `Tcp-*`, or `Read-Env`
  capabilities directly into untrusted higher-order functions. Instead, have the
  pure dependency compute and return plain data, validate that data in trusted
  caller code, and perform the effect afterward.
- **Audit capability diffs and enforce runtime ceilings**:
  Review `Umibudo.lock` effect and macro-export diffs (`--accept-effect-changes`)
  before upgrading dependencies, and pair static isolation with runtime `Host`
  or CLI `--sandbox`, `--step-budget`, `--memory-budget`, and `--max-io-bytes`
  ceilings.

---

## 3. Continuous Verification and Auditing

- Repository audit record:
  [`docs/audits/2026-12-security-audit-tob-percival-tptacek.md`](docs/audits/2026-12-security-audit-tob-percival-tptacek.md)
- Continuous fuzz targets: `fuzz/` workspace (6 `libfuzzer-sys` targets covering
  lexing/reading, parsing/expansion, type-checking, bytecode verification + VM,
  regex/grammars, and formatter idempotency), mirrored offline by
  `crates/kikkoscript/tests/fuzz_smoke.rs`.

---

## 4. Reporting a Vulnerability

Please do not open public GitHub issues for unpatched security vulnerabilities
affecting sandbox escapes, host crashes/OOM/stack-overflows, SSRF, or bytecode
verifier bypasses.

Send a minimal reproduction (KikkoScript snippet or bytecode vector, target OS,
and commit SHA) privately to the repository maintainer (`aela@tuta.com`). Include:
- Affected component (`compiler`, `vm`, `host`, `regex`, `cli`).
- Expected guardrail vs. observed behavior.
- Any suggested mitigation or regression test case.
