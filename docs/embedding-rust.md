# Embedding KikkoScript in Rust

KikkoScript is designed as a `#![forbid(unsafe_code)]`, `#![no_std] + alloc` scripting engine (MSRV Rust `1.82`) with zero external normal, build, or proc-macro dependencies. Every host interaction passes through typed Rust traits (`Inject`, `Effect`), thin boxed `Send + Sync` error types (`<= 8` / `<= 16` bytes), and capability builders on [`Host`](../crates/kikkoscript/src/host/mod.rs).

## 1. Quick Start: Default-Deny Sandbox

`Host::sandbox(step_budget)` starts with zero ambient OS capabilities (no filesystem, no network, no subprocesses, no `Exit`, no environment variables, no wall clock, and user compile-time macros disabled), plus hard instruction, call-frame, and heap-memory budgets:

```rust
use kikkoscript::{Host, HostError};

fn run_untrusted(script: &str) -> Result<i64, HostError> {
    let mut host = Host::sandbox(200_000);
    host.eval_str_as::<i64>(script)
}
```

Customize budgets and compiler gates explicitly (or share reusable `Send + Sync` `CompileConfig` and `SandboxConfig` structs across per-request hosts via `Host::with_compile_config` and `Host::with_sandbox_config`):
- `Host::with_typecheck(true)` (default `true`): run static Hindley-Milner + Castagna + `HasFields` + effect-row checking before bytecode execution.
- `Host::with_macros(false)`: disable user `macro` declarations while keeping prelude macros (`when`, `unless`, `if-not`, `if-let`, `when-match`, `when-pipe`, `some-pipe`, `comment`) active.
- `Host::with_step_budget(n)`, `Host::with_max_frames(n)`, `Host::with_memory_budget(bytes)`: enforce deterministic resource bounds.

## 2. Typed Rust/KikkoScript Values (`#[derive(Inject)]`)

`Inject` maps between Rust types and KikkoScript `Data` (24-byte runtime values carrying 16-byte `KkStr` strings with 14-byte inline SSO + cached `is_flat_ascii` metadata and 16-byte zero-copy `KkBytes` byte buffers with 4 KiB / 1/4 retention compaction) with automatic static type signatures for the type-checker, including 1-element tuples `(A,)` through 4-tuples (`Inject` and `HostReturn`). The zero-dependency hygienic `kikkoscript-derive` proc-macro crate is enabled by default via the optional `derive` Cargo feature (disable it with `default-features = false, features = ["std"]` if you only need manual `Inject` impls). Rust `struct` fields are automatically kebab-cased to match declared KikkoScript `record`s (e.g., `record Service-Config = { host :: String, port :: Int, tls :: Bool }`), Rust enums with named fields correspond cleanly to struct-variant ADT braces (`| Deny { code :: Int, reason :: String }`), and Rust maps (`BTreeMap`) correspond to persistent KikkoScript `{ ... }` maps:

```rust
use kikkoscript::{Host, Inject};

#[derive(Debug, Clone, PartialEq, Inject)]
struct ServiceConfig {
    host: String,
    port: i64,
    tls: bool,
}

#[derive(Debug, Clone, PartialEq, Inject)]
enum RouteAction {
    Allow,
    Redirect(String),
    Deny { code: i64, reason: String },
}
```

Use `eval_str_as::<T>`, `eval_file_as::<T>`, `call_fn_as::<A, R>`, and `call_method_as::<A, R>` to decode KikkoScript results directly into typed Rust structs and enums. Note that trait-constrained polymorphic `.kk` functions carry a hidden static dictionary parameter; export a monomorphic wrapper (e.g. `f = (x :: Int) -> ...`) when calling from Rust via `call_fn` / `call_method` (otherwise `HostError::TypeMismatch` notes the closure dictionary mismatch). See [`examples/rust-adapter/`](../examples/rust-adapter/) for a complete standalone third-party crate built strictly on the public `kikkoscript-common`, `kikkoscript-derive`, and `kikkoscript` facades.

## 3. Exposing Rust Functions and Modules (`HostModule`)

Register typed Rust functions, values, opaque `UserData` handles, or namespaced modules before compiling scripts. `Host::with_fn`, `Host::with_impure_fn`, `HostModule::with_fn`, and `HostModule::with_impure_fn` accept any 0-to-6-argument Rust closure via [`IntoHostFn`] — automatically registering curried KikkoScript arrow types (`A -> B -> R`) that support partial application and pipeline composition — and accept either infallible return values (`R: HostReturn`, including all built-in `Inject` types and `#[derive(Inject)]` types) or fallible `Result<R, String>`:

```rust
use kikkoscript::{Host, HostModule};

let crypto = HostModule::new("crypto")
    .with_fn("xor-checksum", |s: String| -> i64 {
        s.bytes().fold(0i64, |acc, b| acc ^ (b as i64))
    })
    .with_fn("xor-tag", |seed: i64, s: String| -> Result<i64, String> {
        if s.is_empty() {
            return Err("empty input".to_string());
        }
        Ok(s.bytes().fold(seed, |acc, b| acc ^ (b as i64)))
    })
    .with_value("version", 1i64);

let mut host = Host::sandbox(100_000).with_module(crypto);
let sum: i64 = host.eval_str_as("crypto.xor-checksum \"kikko\"").unwrap();
let tagged: Vec<i64> = host
    .eval_str_as("[\"a\", \"b\"] |> map (crypto.xor-tag 7)")
    .unwrap();
```

For polymorphic or low-level host primitives, use `with_raw_fn` (accepts and returns `Data`). For opaque Rust handles that scripts can pass around without inspecting internals, use `with_user_data` (`Arc<T>` wrapped in `Data::UserData`).

> **Determinism, Parallel Safety & Replay (`with_fn` vs. `with_impure_fn`)**:
> Treat `Host::with_fn`, `Host::with_raw_fn`, `HostModule::with_fn`, and `HostModule::with_raw_fn` with the same discipline as Rust's `unsafe` boundary for determinism. Native closures registered via `with_fn` / `with_raw_fn` are treated as **referentially transparent**: they execute inline without yielding an algebraic effect, stay invisible to static `can ...` rows and `EffectTrace`, and are permitted inside `par_call` and `std.par` worker threads. When a native callback mutates host state or performs non-deterministic work that cannot yet be modeled as an effect, register it explicitly via `with_impure_fn` / `with_impure_raw_fn`, which refuses execution inside `par_call` / `std.par` worker threads. For replayable stateful or nondeterministic capabilities, prefer `Host::on_effect`.

## 4. Capability-Gated Effects (`#[derive(Effect)]`)

Instead of ambient globals, define typed algebraic effects in Rust and handle them on `Host`:

```rust
use kikkoscript::{Effect, Host};

#[derive(Debug, Effect)]
#[effect(name = "Pledge")]
struct Pledge(Vec<String>);

let mut applied: Vec<Vec<String>> = Vec::new();
let mut host = Host::sandbox(100_000).on_effect::<Pledge, bool, _>(|Pledge(promises)| {
    applied.push(promises);
    Ok(true)
});

let ok: bool = host
    .eval_str_as("effect Pledge\nPledge [\"stdio\", \"rpath\"]")
    .unwrap();
```

Use `on_effect_signal(|req, restarts| ...)` when a Rust host handler needs to inspect active restarts (`&[String]`), invoke a script restart via `ResumeSignal::invoke_restart(name, arg)`, or signal a recoverable KikkoScript condition directly via `ResumeSignal::raise_condition(tag, payload)`. `on_effect_signal` statically validates effect arguments against `E::ty()` while keeping the return type polymorphic; `RaiseCondition` injects a dynamic `Condition` at the suspended effect call site (without modifying `E`'s static `can ...` row, so pure functions cannot trigger `on_effect_signal` or its `RaiseCondition`) and is guarded against unbounded condition/decline ping-pong loops up to `MAX_CONSECUTIVE_HOST_RAISES` even under unbudgeted `Host::new()`. Use `on_condition` and `on_warning` (with `RaisedEffect::condition_tag_and_payload`, `condition_tag`, `condition_payload_as`, `has_restart`, and `is_serious_condition`) for global condition/warning observers, and `#[inject(nominal = "Type-Name")]` when a plain or generic Rust struct or enum must bind to a KikkoScript `record`, `opaque record`, or `type` ADT across modules (declared `record`s are strictly nominal and never unify with differently named records or raw field rows, while non-opaque records satisfy read-only `HasFields` constraints such as `r has { field :: T } => ...`, `{ field :: T, .. }`, and `.field`; use `opaque record` or `type` ADT for strict anti-forgery sealing across module boundaries, and note that non-opaque `record ... where ...` / `type ... where ...` contracts never unseal structurally).

## 5. Built-In Capability Builders

Every built-in kernel capability is opt-in and scoped:

| Builder | Granted Effect(s) | Safety Boundary |
| --- | --- | --- |
| `with_stdout(&mut writer)` | `Write`, `Flush`, `Show`, `Choice` | Redirects script stdout to any `std::io::Write` sink (does not grant `Exit`; opt into `Exit` explicitly via `with_exit()`) |
| `with_stderr(&mut writer)` | `Write-Err`, `Flush` | Redirects script stderr to any `std::io::Write` sink |
| `with_stdin(&mut reader)` / `with_stdin_max_bytes(reader, cap)` | `Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes` | Bounded UTF-8/binary stdin reader strictly scoped to the provided `BufRead` and capped against unbounded allocations; does not implicitly wire OS TTY `Read-Password` (opt in explicitly via `with_posix_read_password*` or `with_read_password`) |
| `with_read_password(f)` / `with_posix_read_password()` / `with_posix_read_password_max_bytes(cap)` | `Read-Password` | Opt-in echo-off passphrase prompting (`std.io.read-password`): custom callback (`Fn(&str) -> Result<Option<String>, String>`) works in both `std` and `#![no_std]` hosts, while the POSIX builders disable terminal echo via `stty -echo`, write prompts to stderr, restore settings on drop, and fail closed when stdin is not a TTY (explicitly wired by `kk run --allow-stdin` outside `--sandbox` and non-`Pure` `kk build` binaries) |
| `with_read_password_secret(f)` / `with_posix_read_password_secret()` / `with_posix_read_password_secret_max_bytes(cap)` | `Read-Password-Secret` | Zeroize-on-drop echo-off passphrase prompting (`std.io.read-password-secret`) returning `Result[Option[Secret-Bytes], String]` without materializing plaintext `String` buffers |
| `with_exit()` | `Exit` | Explicitly grants `Exit`, cleanly unwinding every active `defer` frame in LIFO order and returning `Err(HostError::Exit(code))` |
| `with_args(iter)` | `Os-Args` | Supplies explicit script argv to `std.os.args` and `std.cli.parse-os-args` |
| `with_is_tty(in, out, err)` / `with_real_tty()` | `Is-Tty` | Synthetic or real TTY stream inspection (`std::io::IsTerminal`) |
| `with_term_driver(Box<dyn TermDriver>)` / `with_posix_term()` | `std.term` `Term-*` | Zero-`unsafe` POSIX terminal/TUI driver (or deterministic `MockTermDriver` for headless tests) |
| `with_seed(u64)` | `Random` | Deterministic SplitMix64 PRNG per host (not cryptographic) |
| `with_csprng()` | `Csprng-Bytes` | Verified char-device `/dev/urandom` CSPRNG (capped at 64 KiB per call) |
| `with_clock()` / `with_clock_sleep()` / `with_clock_sleep_max_ms(ms)` | `Clock-Now`, `Clock-Monotonic`, `Clock-Sleep` | Wall-clock UTC epoch ms, monotonic ms, and bounded sleep |
| `with_fixed_clock(epoch_ms, mono_ms)` | `Clock-Now`, `Clock-Monotonic` | Deterministic offline clock for tests and replay |
| `with_os_uid()` / `with_os_umask(f)` / `with_fixed_uid(uid, euid, umask)` | `Os-Uid`, `Os-Umask` | Fork-free Linux `/proc/self/status` identity/umask inspection (direct `/usr/bin/id` + shell-free `ps` / `procstat` on BSD/macOS without procfs; `with_os_umask` enables custom umask reporting on non-Linux Unix and `#![no_std]` hosts) |
| `with_os_pid()` / `with_os_cwd()` / `with_os_which()` | `Os-Pid`, `Os-Cwd`, `Os-Which` | Opt-in process ID, current working directory, and absolute-`PATH`-only executable lookup |
| `with_env_map(BTreeMap)` | `Read-Env` | Explicit synthetic environment map (never reads process env) |
| `with_read_root(dir)` / `with_read_root_max_bytes(dir, cap)` | `Read-File`, `Read-Bytes`, `Fs-Lstat` | Jailed root rejecting `..`, absolute paths, ancestor/final symlinks (`O_NOFOLLOW`), FIFOs (`O_NONBLOCK`), and oversized reads |
| `with_dir_cap_handle(name, handle)` / `with_dir_cap_handlers()` | `Dir-Lookup`, `Dir-Caps`, and `Dir-*` | Registers an existing `UserDataHandle` (`JailedDirCap`) under `name` for typed `std.os.dir-cap` / `std.os.dir-caps` lookup without ambient lexical globals (or installs empty-registry `Dir-*` handlers via `with_dir_cap_handlers()`) |
| `with_ro_dir(name, dir)` / `with_ro_dir_max_bytes(name, dir, cap)` | `Dir-Lookup`, `Dir-Caps`, `Dir-Open-Sub`, `Dir-Downgrade-Ro`, `Dir-Path-Query`, `Dir-Read-File`, `Dir-Read-Bytes`, `Dir-Sha256-Hex`, `Dir-Sha256-Bytes`, `Dir-Lstat`, `Dir-Stat`, `Dir-List`, `Dir-Walk-Entries`, `Dir-Readlink` | Registers a read-only jailed `Dir-Cap` under `name` for typed acquisition via `std.os.dir-cap` (no ambient lexical globals), supporting subdirectory attenuation (`dir-open-sub`), idempotent `dir-downgrade-ro`, streaming 64 KiB `dir-sha256-hex` / `dir-sha256-bytes`, jailed symlink-following `dir-stat`, extended `Fs-Stat` (`nlink`, `dev`, `ino`, `mtime-ms`), and bounded non-following `dir-walk` / `dir-walk-entries` (both via `Dir-Walk-Entries`); all mutating `Dir-*` effects fail closed |
| `with_rw_dir(name, dir)` / `with_rw_dir_max_bytes(name, dir, rcap, wcap)` | All `std.os` `Dir-*` effects (including `Dir-Lookup`, `Dir-Caps`, `Dir-Open-Sub`, `Dir-Downgrade-Ro`, `Dir-Stat`, `Dir-Walk-Entries`, `Dir-Sha256-Hex`, `Dir-Sha256-Bytes`, `Dir-Write-Bytes-Sync`, `Dir-Remove-Temp`) | Registers a read-write jailed `Dir-Cap` under `name` with fail-closed pinned root `(dev, ino)` verification, attenuation (`dir-open-sub`, `dir-downgrade-ro`), streaming `dir-sha256-hex` / `dir-sha256-bytes`, sibling `create_new` + `O_NOFOLLOW \| O_NONBLOCK` + fd-level `fchmod` atomic `Dir-Write-Bytes` / `Dir-Write-Bytes-Sync` driven by `Write-Opts` (including zeroize-on-drop `dir-write-secret` / `dir-write-secret-opts`, `0o600` default or explicit `0..=0o777`, setuid/setgid/sticky forbidden, optional file + parent-directory `fsync`), `Dir-Mkdir`, `Dir-Mkdir-All`, symlink-safe `Dir-Chmod` (supporting `0o000`..`0o300`), `Dir-Remove`, `Dir-Remove-All`, `Dir-Remove-Temp`, `Dir-Symlink`, `Dir-Readlink`, `Dir-Stat`, `Dir-Walk-Entries` (backing both `dir-walk` and `dir-walk-entries`), and `Dir-Rename` |
| `with_mktemp_dir(base_dir)` / `with_mktemp_dir_max_bytes(base_dir, cap)` | `Fs-Mktemp-Dir` + `Dir-*` | Atomically creates a `0o700` staging directory with 128-bit CSPRNG suffix under `base_dir`, returning `Mktemp-Dir { path, dir }` |
| `with_tcp_allowlist(["host"])` / `with_tcp_host_port_allowlist(["host:port"])` | `std.net` `Tcp-Open`, `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close` | Allowlisted hosts or `(host, port)` endpoints with DNS-rebinding SSRF checks and non-blocking cooperative polling (`std.net`: `Tcp-Target`, `Tcp-Write-Data` [`Tcp-Bytes \| Tcp-Secret`], `Tcp-Write-Req`, `Tcp-Read-Req`, `Tcp-Read`) |
| `forbid_net()` | Denies `Tcp-*` | Explicit fail-closed override blocking all TCP effects |
| `with_exec_allowlist(["git"])` | `std.os` `Exec`, `Exec-Proc` | Shell-free direct `argv` execution backing `std.os.exec-proc` and hygienic `std.os.cmd ["git", "status"]` / `std.os.cmd-in` macros (`Proc-Req -> Result[Proc-Output, Proc-Error]` with unified `cwd :: Option[Proc-Cwd]` accepting `Cwd-Path` or capability-bearing `Cwd-Dir`, `stdin :: Proc-Stdin` accepting `Stdin-Bytes` or zeroize-on-drop `Stdin-Secret`, binary stdout/stderr, clean `env_clear()` by default, absolute-`PATH`-only resolution with zero `execvp` fallback, per-call `timeout-ms`, non-zero exit codes as `Ok Proc-Output`); revokes both `Exec-Shell` and any prior `Exec-Interactive` handler |
| `with_exec_interactive_allowlist(["vim"])` | `std.os` `Exec-Interactive` | Explicit opt-in for stdio-inheriting `std.os.exec-interactive` restricted to allowlisted executables, supporting unified `cwd :: Option[Proc-Cwd]` (`Cwd-Path` and capability-bearing `Cwd-Dir`) and honoring host `exec_policy` (`timeout`, `env`, and CWD confinement) |
| `with_exec_cwd_roots([dir])` / `forbid_exec_explicit_cwd()` | Subprocess `cwd` jail | `with_exec_cwd_roots` confines both explicit `cwd = Some (Cwd-Path ...)` and ambient `cwd = None` (including intermediate symlink checks) to allowlisted canonical roots while `Some (Cwd-Dir (cap, rel))` is authorized by the pinned `Dir-Cap`; `forbid_exec_explicit_cwd` permits ambient `cwd = None` while rejecting explicit `cwd = Some (Cwd-Path ...)` overrides |
| `with_exec_max_output_bytes(cap)` | Subprocess output cap | Sets the maximum captured stdout/stderr byte limit per subprocess invocation (defaults to `SANDBOX_MAX_READ_BYTES` = 4 MiB) |
| `with_shell()` | `std.os` `Exec-Shell`, `Exec`, `Exec-Proc`, `Exec-Interactive` | Explicitly enables legacy `Exec-Shell` and structured subprocesses |
| `forbid_shell()` | Denies `Exec-Shell` | Explicit fail-closed override blocking `Exec-Shell` even if `with_shell()` was registered earlier |
| `with_exec_timeout(Duration)` | Subprocess cap | Kills hung child processes after deadline (including `Exec-Interactive`) with concurrent deadlock-free 3-pipe streaming and explicit `ProcError::Timeout` if a grandchild keeps pipes open |
| `with_exec_env_allowlist(keys)` / `with_exec_env_map(map)` | Subprocess env | Default policy (`Clear`) rejects guest env overrides; `with_exec_env_allowlist` forwards allowlisted host base env keys first and overlays validated guest `req.env` keys while blocking forbidden loader/interpreter/`NIX_*`/`PATH`/`HOME` overrides |
| `with_par()` | `Par-Map` | Optional host-backed data parallelism for `std.par.{ map, filter, flat-map }` on pure closures with 4-way `ParSafetyCheck` (`Clean`, `SharedMutOrCont`, `InputTooDeep`, `BudgetExceeded`) and shared atomic step/memory budgets |
| `with_max_parallel_threads(n)` | Worker cap | Caps OS threads spawned by `Host::par_call` and `Host::with_par` (defaults to `available_parallelism()`) |

## 6. Precompiled Bytecode (`HostBytecode`, `.kkb` v2), Parallel Calls (`par_call` / `std.par`), and Replay (`EffectTrace`)

Compile once (or incrementally across modules via `Host::compile_module_bytecode_with_cache(&module, &mut ModuleCache::new())`), optionally serialize to deterministic portable Core `.kkb` v2 bytes (71 normative Core opcodes de-fused on encode, verified via constant-time FIPS 180-4 SHA-256, `Lambda::verify_portable_core`, and `Lambda::verify_detailed()`, then re-fused into load-time VM superinstructions via `Lambda::fuse_superinstructions`), and execute repeatedly across many inputs or threads with zero recompilation. For untrusted third-party `.kkb` files, use `HostBytecode::from_bytes_untrusted(&kkb_bytes)` to reject reserved `std.*` `EffectId` forgery and remap user effect IDs:

```rust
use kikkoscript::{Host, HostBytecode, Source};

let mut host = Host::sandbox(200_000)
    .with_max_parallel_threads(4)
    .with_par();
let compiled = host.compile_bytecode(Source::source("x -> x * 2")).unwrap();

// Serialize / deserialize verified `.kkb` v2 bytes (`#![no_std]` compatible):
let kkb_bytes: Vec<u8> = compiled.to_bytes().unwrap();
let verified = HostBytecode::from_bytes(&kkb_bytes).unwrap();
// Or for untrusted third-party bundles (rejects forged reserved std EffectIds):
let untrusted_ok = HostBytecode::from_bytes_untrusted(&kkb_bytes).unwrap();
let func = host.run_bytecode(verified).unwrap();
let _ = untrusted_ok;

// Parallel fan-out across bounded worker threads for pure functions:
let inputs = vec![1i64, 2, 3, 4];
let outputs: Vec<i64> = host.par_call(&func, inputs).unwrap();
// Or override the thread cap per call:
let outputs2: Vec<i64> = host.par_call_with_threads(&func, vec![5, 6], 2).unwrap();
```

Both `Host::par_call` and `Host::with_par` validate callbacks and payloads with a 4-way `ParSafetyCheck` (`Clean`, `SharedMutOrCont`, `InputTooDeep`, `BudgetExceeded`): shallow primitive-only lists/tuples/records/maps/sets fast-skip without exhausting the graph-walk node cap while metering scan work against `step_budget`, shared `mut` captures (including `Opcode::TakeCap` sites) and continuations are rejected, oversized compound graphs report a clean `"Resource"` error (`InputTooDeep`), and exhausted safety-scan step budgets report a clean `"Budget"` error (`BudgetExceeded`).

Record every host effect yielded during execution (snapshotting mutable closure upvalues in both `EffectEvent.payload` and `EffectEvent.response`) into an `EffectTrace` and deterministically replay the script offline without touching real IO, network, or clocks. Typed and bytecode/call variants (`eval_source_recorded_as`, `eval_str_recorded_as`, `run_bytecode_recorded[_as]`, `call_fn_recorded[_as]`, `call_method_recorded[_as]` paired with `replay_source_as`, `replay_str_as`, `replay_bytecode[_as]`, `replay_call_fn[_as]`, `replay_call_method[_as]`) enforce the same `expected_globals` and prelude validation as `run_bytecode`:

```rust
use kikkoscript::{Host, Source};

let src = Source::source("effect Clock-Now\nClock-Now ()");
let mut live = Host::sandbox(50_000).with_fixed_clock(1_700_000_000_000, 10);
let (val, trace) = live.eval_source_recorded(src.clone()).unwrap();

let offline = Host::sandbox(50_000);
let replayed = offline.replay_source(src, &trace).unwrap();
assert_eq!(val, replayed);
```

> **Cross-Process Replay Disclaimer (`UserData`)**:
> Effects carrying plain KikkoScript `Data` values (ints, floats including canonical `NaN`, strings, keywords, bytes, lists, maps, sets, records, labels) are self-contained and replay deterministically. Effects that return or consume opaque `UserDataHandle` values (such as `with_tcp_allowlist` socket handles or custom `with_user_data` objects) hold process-local `Arc<dyn Any>` pointers: in-process replay via `Host::replay_source` / `Host::replay_str` works cleanly, but traces containing `UserData` cannot be serialized to disk and replayed in a separate OS process. Model external resources with plain `Data` identifiers if traces must cross process boundaries.

## 7. Zero-VM Compiled Grammars & `#![no_std]` Incremental Highlighting (`CompiledGrammar`, `IncrementalHighlighter`)

Editors, log viewers, and language tools can evaluate a `.kk` `grammar` (or precompiled `.kkb` grammar bundle) once into a `Send + Sync`, pre-indexed [`CompiledGrammar`](../crates/kikkoscript-common/src/regex/compiled.rs) (dense `RuleId` dispatch, precomputed `proto_map`, and 128-bit ASCII `FirstSet` / `CharSet` pruning) and drive zero-VM parsing or incremental line-by-line syntax highlighting directly in Rust under `#![no_std] + alloc`:

- **Loading grammars**: `Host::eval_grammar_str(&code)`, `Host::eval_grammar_bytecode(bytecode)` (including `HostBytecode::from_bytes_untrusted`), or `Host::extract_grammar(&data)` / `CompiledGrammar::from_data(&data)`.
- **Zero-`SpanNode` flat highlight scanning**: `CompiledGrammar::scan_highlights` and `scan_highlights_with_params` return a `FlatScanResult` containing flat `Copy` `HighlightSpan { start, end, rule_id, depth }` tokens (flattenable via `flatten_non_overlapping`), honoring `GrammarOptions` (`max_steps`, `max_depth`, `max_bytes`, `max_lookbehind_bytes`) and `SliceContext` for partial-span / viewport resynchronization.
- **Per-line incremental highlighting**: `IncrementalHighlighter` maintains per-line `LexerState` checkpoints, declarative `TransitionTarget` mode switches (`Fixed`, `Push`, `Pop`, `PushCaptureParam` for multi-line comments, heredocs, or embedded languages), `apply_line_edit`, `highlight_viewport`, and `update_from_edit` with early convergence as soon as `new_exit_state == cached_exit_state`.

```rust
use std::sync::Arc;
use kikkoscript::{
    flatten_non_overlapping, GrammarOptions, Host, IncrementalHighlighter, TransitionTarget,
};

let mut host = Host::sandbox(200_000);
let grammar = Arc::new(
    host.eval_grammar_str(
        r#"
grammar Mini-Lang do
    flags #{:a}
    token kw { [ 'let' | 'in' ] <!before <alnum>> }
    token num { <digit>+ }
    token ident { <alpha> <alnum>* }
    token bopen { '/*' }
    token bclose { '*/' }
    token tok { <bopen> | <kw> | <num> | <ident> | \N }
    token in-comment { <bopen> | <bclose> | \N }
end
Mini-Lang
"#,
    )
    .unwrap(),
);

let tok = grammar.rule_id("tok").unwrap();
let bopen = grammar.rule_id("bopen").unwrap();
let bclose = grammar.rule_id("bclose").unwrap();
let in_comment = grammar.rule_id("in-comment").unwrap();
let mut hl = IncrementalHighlighter::new(Arc::clone(&grammar), tok, GrammarOptions::default())
    .with_transition(
        bopen,
        TransitionTarget::Push {
            target_rule: in_comment,
            params: vec![],
        },
    )
    .with_transition(bclose, TransitionTarget::Pop);

let mut lines = vec!["let x = 42", "let y = 99"];
let mut budget = 100_000;

let initial = hl
    .highlight_viewport(lines.len(), 0, lines.len(), |i| lines[i], &mut budget)
    .unwrap();
assert_eq!(initial.lines.len(), 2);

// Single-line edit re-lexes only the edited line and converges immediately.
lines[0] = "let x = 100";
hl.apply_line_edit(0, 1, 1);
let patch = hl
    .update_from_edit(lines.len(), 0, lines.len(), |i| lines[i], &mut budget)
    .unwrap();
assert_eq!(patch.lines_lexed, 1);
assert!(patch.converged_early);
let _flat = flatten_non_overlapping(&patch.lines[0].spans, |r| Some(r.0));
```

## 8. `#![no_std] + alloc` Embedding

Disable default features in `Cargo.toml` for bare-metal, kernel, or `wasm32-unknown-unknown` targets:

```toml
[dependencies]
kikkoscript = { version = "0.1", default-features = false }
```

In `#![no_std]` builds, `compile_with_prelude`, `typecheck_with_prelude`, `Fiber`, `Session`, `Host::sandbox`, `CompileConfig`, `SandboxConfig`, `HostBytecode::to_bytes`/`from_bytes`/`from_bytes_untrusted`, `kikkoscript::{KkStr, KkBytes}`, `CompiledGrammar`, `IncrementalHighlighter`, `HighlightSpan`, `LexerState`, `SliceContext`, `GrammarOptions`, `flatten_non_overlapping`, `kikkoscript_common::sha256::{Sha256, hmac_sha256, hmac_sha256_slices, ct_eq}` (FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256, and constant-time slice comparison), `kikkoscript_common::unicode` (Unicode 17.0 UAX #29 graphemes, UAX #15 NFC/NFD/NFKC/NFKD normalization, and `CaseFolding.txt` C+F folding), `kikkoscript::ii` (`parse`, `parse_with_registry`, `parse_with_options`, `stringify`, `stringify_pretty`, `try_stringify`, `try_stringify_pretty`, `format`, `IIValue` including `from_ii_data_bounded` and `try_to_string_compact`/`try_to_string_pretty`, `IIError`, `TagRegistry`, `Host::with_ii_tag`/`with_ii_tags`), `kikkoscript::json` (`parse`, `parse_with_limits`, `parse_strict`, `parse_strict_with_limits`, `stringify`, `stringify_pretty`, `escape_string`), `with_seed`, `with_fixed_clock`, `with_fixed_uid`, `with_os_umask`, `with_read_password`, `with_env_map`, `with_args`, `with_exit`, `on_effect`, `EffectTrace` replay, `inspect::analyze_document`, and `inspect::lint_module_with_prelude` remain available using only `core` and `alloc`. On `std` + Unix hosts, `kikkoscript::platform_o_nofollow()` and `kikkoscript::platform_o_nonblock()` also expose the platform-verified `O_NOFOLLOW` and `O_NONBLOCK` constants for zero-dependency symlink-safe file opens. Optional `#[derive(Inject)]`/`#[derive(Effect)]` macros can be combined additively with `no_std` via `default-features = false, features = ["derive"]`.
