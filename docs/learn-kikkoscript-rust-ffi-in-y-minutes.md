# Learn KikkoScript Rust FFI & Conditions Tie-In in Y Minutes

This mini-tutorial is for two audiences:

1. **Application embedders** hosting sandboxed KikkoScript plugins inside a Rust binary or service.
2. **Upstream Rust crate authors** who want their crates to interoperate cleanly with KikkoScript's static type-checker, algebraic effects, and Common Lisp-style **conditions and restarts** system — optionally without pulling the compiler or VM into their crate's default build.

All KikkoScript (`.kk`) blocks below are live-tested via `kk test docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`. Every Rust signature matches `kikkoscript 0.1.0` (`#![forbid(unsafe_code)]`, `#![no_std] + alloc`, MSRV `1.82`, zero external runtime or proc-macro dependencies).

---

## 1. Cargo Setup: Data-Only vs. Full Host Embedding

KikkoScript splits its Rust crates along a strict DAG (`kikkoscript-common` -> `kikkoscript`), so crate authors can choose the lightest dependency surface they need:

```toml
# Option A: Upstream library crate exposing typed values/effects ONLY
# (zero compiler, zero VM, zero third-party deps, #![no_std] + alloc safe).
[features]
kikkoscript-types = ["dep:kikkoscript-common", "dep:kikkoscript-derive"]

[dependencies]
kikkoscript-common = { version = "0.1", default-features = false, optional = true }
kikkoscript-derive = { version = "0.1", optional = true }
```

```toml
# Option B: Full host adapter or embedding application (includes Host, VM, compiler).
[features]
kikkoscript-host = ["dep:kikkoscript"]

[dependencies]
kikkoscript = { version = "0.1", optional = true }
# Or for #![no_std] + alloc targets with derive macros enabled:
# kikkoscript = { version = "0.1", default-features = false, features = ["derive"] }
```

---

## 2. Typed Values Across the Boundary (`#[derive(Inject)]`)

`Inject` handles bidirectional serialization (`Data <-> T`, including 1-element tuples `(A,)` through 4-tuples for both `Inject` and `HostReturn`), depth-bounded deserialization (`MAX_INJECT_DEPTH = 128`), and static KikkoScript type inference (`Inject::ty()`).

- Named Rust struct fields automatically map from `snake_case` to KikkoScript `kebab-case` (`max_retries` <-> `max-retries`), with `#[inject(rename = "...")]` overrides.
- Rust enums map to nominal KikkoScript `Title-Kebab` labels (`#[inject(name = "Rate-Limited")]`) and bridge automatically into declared non-opaque KikkoScript `type` ADTs with exact constructor-set verification.
- Add `#[inject(nominal = "Title-Kebab")]` on a struct or enum to bind its static `Inject::ty()` to a KikkoScript `record`, `opaque record`, or `type` ADT (`Ty::Named`) instead of a structural row (use `opaque record` or `type` ADT for strict anti-forgery nominal sealing; non-opaque `where`-contracted types never unseal structurally).
- Data-only crates depending solely on `kikkoscript-common` point the derive macro at it via `#[inject(crate = ::kikkoscript_common)]`.

```rust
// Inside a data-only crate with zero VM dependency:
#[cfg(feature = "kikkoscript-types")]
use kikkoscript_derive::{Effect, Inject};

#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "kikkoscript-types", derive(Inject))]
#[cfg_attr(feature = "kikkoscript-types", inject(crate = ::kikkoscript_common))]
pub struct SecretEntry {
    pub key_name: String,    // `key-name :: String` in `.kk`
    pub version: i64,        // `version :: Int` in `.kk`
    #[cfg_attr(feature = "kikkoscript-types", inject(rename = "ttl-secs"))]
    pub ttl_seconds: i64,    // `ttl-secs :: Int` in `.kk`
}

// Plain derived Rust enum: bridges automatically to any matching unsealed
// KikkoScript `type` ADT with the exact same constructors and field shapes.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "kikkoscript-types", derive(Inject))]
#[cfg_attr(feature = "kikkoscript-types", inject(crate = ::kikkoscript_common))]
pub enum VaultError {
    #[cfg_attr(feature = "kikkoscript-types", inject(name = "Not-Found"))]
    NotFound { key: String, message: String },
    #[cfg_attr(feature = "kikkoscript-types", inject(name = "Rate-Limited"))]
    RateLimited { retry_after_ms: i64, message: String },
}

// Strict nominal Rust enum: only unifies with KikkoScript `type Audit-Decision`.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "kikkoscript-types", derive(Inject))]
#[cfg_attr(
    feature = "kikkoscript-types",
    inject(crate = ::kikkoscript_common, nominal = "Audit-Decision")
)]
pub enum AuditDecision {
    Allow,
    #[cfg_attr(feature = "kikkoscript-types", inject(name = "Require-Review"))]
    RequireReview(String),
}

// Algebraic effect request payload (also derives Inject automatically):
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "kikkoscript-types", derive(Effect))]
#[cfg_attr(feature = "kikkoscript-types", inject(crate = ::kikkoscript_common))]
#[cfg_attr(feature = "kikkoscript-types", effect(name = "Vault-Fetch"))]
pub struct VaultFetch(pub String);
```

When deriving directly against the `kikkoscript` crate, omit `#[inject(crate = ...)]` because generated code targets `::kikkoscript::__private` by default.

---

## 3. Native Functions & Namespaced Modules (`HostModule`)

Bundle pure deterministic helpers, constants, and opaque `Send + Sync` handles into a [`HostModule`](../crates/kikkoscript/src/host/module.rs). Scripts access them as a first-class record (`vault.normalize-key "API_Token"`).

`with_fn` and `with_impure_fn` (on both `Host` and `HostModule`) accept any 0-to-6-argument Rust closure via `IntoHostFn`: multi-argument Rust closures automatically expose curried KikkoScript arrow types (`A -> B -> R`) that support partial application and pipeline composition, and closures may return either an infallible `HostReturn` value directly (`R`) or `Result<R, String>`:

```rust
use kikkoscript::{Data, Host, HostModule, UserDataHandle};
use std::sync::Arc;

pub struct VaultClient {
    endpoint: String,
}

pub fn vault_module(client: VaultClient) -> HostModule {
    HostModule::new("vault")
        // Pure, referentially transparent infallible callback:
        // zero effect-suspension overhead and safe inside `std.par` / `Host::par_call`.
        .with_fn("normalize-key", |raw: String| -> String {
            raw.trim().to_ascii_lowercase().replace('_', "-")
        })
        // Multi-argument curried callback (`String -> String -> Result[String, String]`):
        // scripts can call `vault.prefix-key "prod" k` or partially apply `map (vault.prefix-key "prod") keys`.
        .with_fn("prefix-key", |env: String, key: String| -> Result<String, String> {
            if env.is_empty() {
                return Err("environment prefix must not be empty".to_string());
            }
            Ok(format!("{env}/{key}"))
        })
        // Explicitly mark stateful or non-deterministic callbacks as impure so
        // `std.par` and `Host::par_call` refuse to execute them on worker threads.
        .with_impure_fn("inspect-endpoint", |handle: UserDataHandle| -> Result<String, String> {
            let cli = handle
                .downcast_ref::<VaultClient>()
                .ok_or_else(|| "expected VaultClient UserDataHandle".to_string())?;
            Ok(cli.endpoint.clone())
        })
        // Typed constant exposed as `vault.default-ttl`.
        .with_value("default-ttl", 300i64)
        // Opaque `Send + Sync` Rust object exposed as `vault.client`.
        .with_user_data("client", client)
}
```

> **Determinism & Replay Contract (`with_fn` vs. `on_effect`)**:
> `with_fn` and `with_raw_fn` execute inline without yielding an algebraic effect, so they are invisible to static `can ...` effect rows and [`EffectTrace`](../crates/kikkoscript/src/host/types.rs). Keep `with_fn` strictly referentially transparent (parsing, hashing, normalization). Route any IO, clock, randomness, network, or mutable state through `Host::on_effect` so static effect checking and offline replay stay sound.

---

## 4. Capability-Gated Effects (`#[derive(Effect)]` & `with_strict_effects`)

Every `Host::sandbox(steps)` starts default-deny (zero filesystem, zero network, zero subprocesses, zero clock, zero env, zero `Exit`, user compile-time `macro` disabled, bounded steps/frames/heap). Grant crate capabilities explicitly via `on_effect`, and opt into `with_strict_effects(true)` to reject scripts at compile time if they reference an unregistered effect.

```rust
use kikkoscript::{Effect, Host, HostError, Inject};

#[derive(Debug, Clone, PartialEq, Inject)]
struct SecretEntry {
    key_name: String,
    version: i64,
}

#[derive(Debug, Clone, PartialEq, Inject)]
enum VaultError {
    #[inject(name = "Not-Found")]
    NotFound { key: String, message: String },
    #[inject(name = "Rate-Limited")]
    RateLimited { retry_after_ms: i64, message: String },
}

#[derive(Debug, Clone, Effect)]
#[effect(name = "Vault-Fetch")]
struct VaultFetch(String);

fn eval_with_vault(script: &str) -> Result<SecretEntry, HostError> {
    let mut host = Host::sandbox(200_000)
        .with_strict_effects(true)
        .on_effect::<VaultFetch, Result<SecretEntry, VaultError>, _>(|VaultFetch(key)| {
            // Return `Ok(Result<T, DomainErr>)` for recoverable domain errors;
            // reserve outer `Err(String)` for hard sandbox/protocol violations.
            if key == "db-pass" {
                Ok(Ok(SecretEntry {
                    key_name: key,
                    version: 4,
                }))
            } else {
                Ok(Err(VaultError::NotFound {
                    message: format!("secret `{}` not found in vault", key),
                    key,
                }))
            }
        });

    host.eval_str_as(script)
}
```

---

## 5. Tying Rust Crates into KikkoScript's Conditions & Restarts System

KikkoScript's condition system separates **detection** (signaling `:ns/name` + structured payload without unwinding), **recovery mechanisms** (named `:restart` scopes installed near the failure site), and **policy** (deciding which restart to invoke — either inside KikkoScript via `on-raise`, or in Rust via `Host::on_condition` / `eval_str_async`).

Integrating a Rust crate cleanly works in **both directions**:

### 5A. Direction 1 — Rust Inspecting and Driving Script Conditions (`on_condition`, `on_warning`, `eval_str_async`)

When an unhandled `raise :ns/tag payload` bubbles out of a script, `Host` invokes registered `.on_condition(|eff| ...)` callbacks in order. Each [`RaisedEffect`](../crates/kikkoscript-common/src/effect.rs) exposes:

- `eff.condition_tag_and_payload()` — matches canonical `(:ns/tag, payload)` envelopes directly, returning `Option<(&str, &Data)>` with the tag omitting the leading `:`.
- `eff.condition_tag()` and `eff.condition_payload_as::<T>("ns/tag")` — match canonical `(:ns/tag, payload)` envelopes (and bare `:ns/tag` keywords) and deserialize typed payloads in one step via `Inject`.
- `eff.restarts()` and `eff.has_restart("use-value")` — inspect live restart names on the suspended stack, ordered innermost-first (e.g. `["use-key", "retry", "use-value"]`).
- `eff.is_serious_condition()` / `eff.is_warning()` — distinguish fatal `raise` conditions from advisory `warn` notifications.

Your handler returns:
- `Some(Ok(ResumeSignal::invoke_restart(name, arg)))` (or `ResumeSignal::InvokeRestart(name, data)`) — jump directly into a live script restart without unwinding caller frames.
- `Some(Ok(ResumeSignal::Value(val)))` — resume directly at the `raise` expression with `val`.
- `Some(Ok(ResumeSignal::raise_condition(tag, payload)))` — translate and re-signal a condition (guarded against infinite condition/decline ping-pong loops up to `MAX_CONSECUTIVE_HOST_RAISES` even under unbudgeted `Host::new()`).
- `Some(Err(msg))` — abort the script with a `Trace` error (still running all lexical `defer` cleanups in LIFO order).
- `None` — decline cleanly to the next outer `.on_condition` policy (matching in-script `err.decline ()`).

```rust
use kikkoscript::{Data, Host, ResumeSignal};

/// Reusable Rust-side recovery policy a crate can expose to embedding applications.
pub fn attach_dev_fallback<'a>(host: Host<'a>, fallback_secret: String) -> Host<'a> {
    host.on_warning(|eff| {
        // Observe advisory `warn :vault/deprecated-key ...` without halting execution.
        let _ = eff.condition_tag_and_payload();
        Ok(ResumeSignal::Value(Data::Unit))
    })
    .on_condition(move |eff| {
        match eff.condition_tag()? {
            "vault/not-found" if eff.has_restart("use-value") => {
                Some(Ok(ResumeSignal::invoke_restart(
                    "use-value",
                    fallback_secret.clone(),
                )))
            }
            "vault/rate-limited" if eff.has_restart("retry") => {
                Some(Ok(ResumeSignal::invoke_restart("retry", ())))
            }
            // Decline anything this crate policy does not own.
            _ => None,
        }
    })
}
```

Because KikkoScript `Fiber`s are `Send` and suspend as plain Rust values rather than pinning OS threads, the exact same recovery protocol works asynchronously via `Host::eval_str_async` (Tokio, smol, async-std, or a custom poll loop):

```rust
use kikkoscript::{Data, Host, HostError, ResumeSignal};

async fn run_with_async_operator(
    host: &mut Host<'_>,
    script: &str,
) -> Result<Data, HostError> {
    host.eval_str_async(script, |eff| async move {
        if eff.is_serious_condition() && eff.has_restart("use-value") {
            // Pause the script cleanly across `.await` while consulting an
            // external approval service, secret store, or operator prompt.
            let approved = String::from("approved-fallback-token");
            Some(Ok(ResumeSignal::invoke_restart("use-value", approved)))
        } else {
            None
        }
    })
    .await
}
```

### 5B. Direction 2 — Turning Fallible Rust Crate Calls into Recoverable Conditions

Crate authors have **two complementary tools** for exposing recoverable conditions to KikkoScript callers:

1. **Direct condition signaling with zero `.kk` shim (`ResumeSignal::RaiseCondition`)**:
   - Inside `Host::on_effect_signal(|req, restarts| ...)`, returning `Ok(ResumeSignal::RaiseCondition(cond_data))` raises a real KikkoScript condition **directly at the effect call site** — dispatching first to any live in-script `on-raise` handler (so `err.resume fallback` returns `fallback` straight from the effect call without unwinding, or `err.restart` jumps into a caller-installed `restart`), and bubbling out to `Host::on_condition` if unhandled in-script.
   - Reserve outer `Err(String)` for hard sandbox or protocol violations (which abort the fiber with a `Trace` after running `defer` cleanups).
2. **The Two-Layer `Result<T, CrateError>` + `.kk` Companion Shim (for crate-owned `:retry` / `:use-key` / `:use-value` restarts)**:
   - When a crate wants every call site to automatically offer crate-specific recovery restarts (`:retry`, `:use-key`, `:use-value`) without requiring callers to wrap every call in `restart do ... end`, ship:
     1. A typed `Host::on_effect` returning `Ok(Result<T, VaultError>)` (where `VaultError` is a derived Rust enum bridging directly into a declared KikkoScript `type Vault-Error`).
     2. A diagnostic-friendly condition payload (`:crate/error-kind` paired with a record carrying a `message` field, formatted automatically by [`RaisedEffect::format_unhandled`](../crates/kikkoscript-common/src/effect.rs)).
     3. A small companion `.kk` shim (`pub const KIKKO_SHIM: &str` or companion Umibudo `src/lib.kk`) wrapping the raw effect in a tail-recursive `restart` loop.

Here is the complete, live-tested `.kk` companion shim pattern (simulating the Rust `Vault-Fetch` effect with an `on-effect` stub so `kk test` executes every line):

```kk
;; --- Companion `.kk` shim shipped alongside a Rust crate (e.g. `vault/src/lib.kk`) ---

effect Vault-Fetch

record Secret-Entry = { key-name :: String, version :: Int }
record Vault-Fail = { key :: String, message :: String }
record Rate-Limit-Info = { retry-after-ms :: Int, message :: String }

type Vault-Error =
    | Not-Found Vault-Fail
    | Rate-Limited Rate-Limit-Info

vault = module do
    @pub { try-fetch, fetch }

    ;;; Layer 1: explicit Result API for callers who want Rust-style `match` handling.
    try-fetch = key -> Vault-Fetch key

    decode-entry :: (not Never) -> Secret-Entry
    decode-entry = val -> if is-record val do
        m = record-to-map val
        match (map-get 'key-name' m, map-get 'version' m) do
            | (Some key-name, Some version) if is-string key-name and is-int version ->
                Secret-Entry { key-name, version }
            | _ -> Secret-Entry { key-name = '', version = 0 }
        end
    else
        Secret-Entry { key-name = '', version = 0 }
    end

    ;;; Layer 2: Condition + Restart API built on top of `Vault-Fetch`.
    ;;; Callers (in `.kk` via `on-raise`, or in Rust via `Host::on_condition`)
    ;;; can retry, swap the key, or supply a fallback without unwinding the stack.
    fetch = key -> do
        attempt = cur-key -> match Vault-Fetch cur-key do
            | Ok entry -> entry
            | Err (Not-Found info) -> restart do
                raise :vault/not-found info
            end with do
                | :retry ()      -> attempt cur-key
                | :use-key alt   -> if is-string alt do attempt alt else attempt cur-key end
                | :use-value val -> decode-entry val
            end
            | Err (Rate-Limited info) -> restart do
                raise :vault/rate-limited info
            end with do
                | :retry ()      -> attempt cur-key
                | :use-value val -> decode-entry val
            end
        end
        attempt key
    end
end

;; --- Application code calling `vault.fetch` (oblivious to recovery policy) ---
load-pair = -> (vault.fetch 'primary-key', vault.fetch 'transient-key')

;; --- Simulate the Rust crate's `on_effect::<VaultFetch, Result<SecretEntry, VaultError>, _>` ---
with-mock-rust-vault = thunk -> do
    mut transient-calls = 0
    do
        on-effect k do
            | Vault-Fetch key -> match key do
                | 'backup-key' -> k.resume (Ok (Secret-Entry { key-name = 'backup-key', version = 2 }))
                | 'transient-key' -> do
                    transient-calls := transient-calls + 1
                    if transient-calls == 1 do
                        k.resume (Err (Rate-Limited (Rate-Limit-Info {
                            retry-after-ms = 25
                            message = 'slow down'
                        })))
                    else
                        k.resume (Ok (Secret-Entry { key-name = 'transient-key', version = 9 }))
                    end
                end
                | missing -> k.resume (Err (Not-Found (Vault-Fail {
                    key = missing
                    message = "secret '${missing}' not found"
                })))
            end
        end
        thunk ()
    end
end

;; Policy 1 (in-script `on-raise`): redirect `:vault/not-found` via `:use-key` and
;; retry `:vault/rate-limited` in place without unwinding `load-pair`.
(first-entry, second-entry) = with-mock-rust-vault (-> do
    on-raise err do
        | (:vault/not-found, _)    -> err.restart :use-key 'backup-key'
        | (:vault/rate-limited, _) -> err.restart :retry ()
    end
    load-pair ()
end)
assert-eq (first-entry.key-name, second-entry.version) ('backup-key', 9)

;; Policy 2 (`with-default` from prelude): any condition offering `:use-value`
;; plugs straight into standard KikkoScript combinators.
fallback = Secret-Entry { key-name = 'offline-default', version = 0 }
recovered = with-mock-rust-vault (-> with-default fallback (-> vault.fetch 'missing-key'))
assert-eq recovered fallback
```

Notice what this tie-in gives both ecosystems simultaneously:

- **Static effect rows remain exact**: `vault.fetch` has inferred row `can (Vault-Fetch, raise :vault/not-found, raise :vault/rate-limited)` so `with_strict_effects(true)` verifies the Rust host actually registered `Vault-Fetch`.
- **In-script AND Rust-side policies compose seamlessly**: if a script handles `:vault/rate-limited` locally and declines `:vault/not-found`, the declined condition bubbles straight out to Rust's `Host::on_condition` with all live restarts (`:retry`, `:use-key`, `:use-value`) still intact.
- **Deterministic replay stays lossless**: `EffectTrace` records every `Vault-Fetch` return value, every `ResumeSignal::RaiseCondition`, and every host `ResumeSignal::InvokeRestart`, so production incidents replay offline with zero live vault access.

### 5C. Inspecting Active Restarts & Direct Signaling (`Host::on_effect_signal`)

`Host::on_effect_signal` registers `E::ty()` for static argument-type verification at compile time (leaving the return type polymorphic so handlers may answer with `Value`, `InvokeRestart`, or `RaiseCondition`) and receives both the deserialized effect payload `E` and the live restart slice `restarts: &[String]` (ordered innermost-first).

> **Static `Condition` Effect-Row Semantics**: Returning `ResumeSignal::RaiseCondition` injects a serious condition dynamically at the suspended `E` call site (visible to active in-script `restart` and `on-raise` blocks, then `Host::on_condition`), rather than automatically adding `Condition` to `E`'s static `can ...` row. Pure functions (empty effect row) cannot trigger `on_effect_signal` or its `RaiseCondition` (only recoverable VM traps such as division by zero can still reach `Host::on_condition`). When you want `Condition` tracked statically in function signatures (and statically typed return values), use `Host::on_effect::<E, Result<T, Err>, _>` paired with a `.kk` companion shim as in Section 5B.

```rust
use kikkoscript::{Data, Effect, Host, ResumeSignal};

#[derive(Debug, Clone, Effect)]
#[effect(name = "Emit-Metric")]
struct EmitMetric(String);

fn attach_best_effort_metrics<'a>(host: Host<'a>, collector_up: bool) -> Host<'a> {
    host.on_effect_signal::<EmitMetric, _>(move |EmitMetric(name), restarts| {
        if collector_up {
            Ok(ResumeSignal::Value(Data::string(format!("sent:{}", name))))
        } else if restarts.iter().any(|r| r == "skip-metric") {
            // Caller installed `:skip-metric`; steer directly into it.
            Ok(ResumeSignal::invoke_restart("skip-metric", ()))
        } else {
            // No local restart: raise a real KikkoScript condition so an outer
            // `on-raise` or Rust `Host::on_condition` policy can decide.
            Ok(ResumeSignal::raise_condition("metrics/offline", name))
        }
    })
}
```

### 5D. Recommended Crate Packaging Helper (`pub fn install`)

Exposing a single `install` builder (or extension trait on `Host<'a>`) gives downstream Rust embedders a one-line integration point:

```rust
use kikkoscript::{Host, HostModule};

pub struct VaultConfig {
    pub dev_fallback: Option<String>,
}

/// Extension trait pattern for third-party Rust crates shipping KikkoScript bindings.
pub trait VaultHostExt<'a>: Sized {
    fn with_vault(self, cfg: VaultConfig) -> Self;
}

impl<'a> VaultHostExt<'a> for Host<'a> {
    fn with_vault(self, cfg: VaultConfig) -> Self {
        let module = HostModule::new("vault")
            .with_fn("normalize-key", |s: String| -> Result<String, String> {
                Ok(s.trim().to_ascii_lowercase())
            });
        let mut host = self.with_module(module);
        if let Some(fallback) = cfg.dev_fallback {
            host = attach_dev_fallback(host, fallback);
        }
        host
    }
}
```

---

## 6. Production Host Patterns: Reusable Configs, `.kkb` v2, Parallel Calls & Replay

```rust
use kikkoscript::{
    CompileConfig, Edition, EffectTrace, Host, HostBytecode, HostError, SandboxConfig, Source,
};

pub fn production_pipeline(script: &str) -> Result<(Vec<i64>, EffectTrace), HostError> {
    // 1. Share reusable `Send + Sync` compile & sandbox policies across hosts.
    let compile_cfg = CompileConfig {
        edition: Edition::Edition2026,
        use_prelude: true,
        typecheck: true,
        strict_effects: true,
        allow_macros: false,
    };
    let sandbox_cfg = SandboxConfig {
        max_frames: 256,
        step_budget: Some(200_000),
        memory_budget: Some(16 * 1024 * 1024),
        max_parallel_threads: Some(4),
    };

    let mut host = Host::new()
        .with_compile_config(compile_cfg)
        .with_sandbox_config(sandbox_cfg)
        .with_fixed_clock(1_700_000_000_000, 10)
        .with_par();

    // 2. Compile once, serialize to SHA-256-verified `.kkb` v2 bytes, and reload.
    //    Use `from_bytes_untrusted` when loading third-party bytecode so forged
    //    reserved `std.*` EffectIds (< 100) are rejected before execution.
    let compiled = host.compile_bytecode(Source::source(script))?;
    let bytes = compiled.to_bytes().expect("encode .kkb v2");
    let verified = HostBytecode::from_bytes_untrusted(&bytes).expect("verify .kkb v2");

    // 3. Execute precompiled bytecode or module methods while recording every
    //    effect and condition restart into `EffectTrace` (`eval_source_recorded[_as]`,
    //    `run_bytecode_recorded[_as]`, `call_fn_recorded[_as]`, `call_method_recorded[_as]`).
    let (exported_fn, trace) = host.run_bytecode_recorded(verified.clone())?;

    // 4. Fan out pure KikkoScript closures across bounded worker threads (`par_call`),
    //    or invoke repeatedly on the same host via `call_fn_as` / `call_method_as`
    //    (export monomorphic `.kk` wrappers for trait-constrained functions).
    let outputs: Vec<i64> = host.par_call(&exported_fn, vec![1i64, 2, 3, 4])?;

    // 5. Deterministically replay the recorded trace offline on a sealed zero-cap host
    //    via `replay_source[_as]`, `replay_bytecode[_as]`, or `replay_call_*[_as]`.
    let offline = Host::new()
        .with_compile_config(compile_cfg)
        .with_sandbox_config(sandbox_cfg);
    let _replayed = offline.replay_bytecode(verified, &trace)?;

    Ok((outputs, trace))
}
```

> **Cross-Process Replay Note (`UserDataHandle`)**:
> Effects carrying plain KikkoScript `Data` values (ints, floats including canonical `NaN`, strings, keywords, bytes, lists, maps, sets, records, labels) replay deterministically everywhere. Opaque `UserDataHandle` values hold process-local `Arc<dyn Any>` pointers — in-process replay works cleanly, while cross-process traces should model external resources with plain `Data` IDs (such as string or integer handles).

---

## 7. Rust Crate Author Quick Checklist

| Goal | Recommended KikkoScript Facility |
| --- | --- |
| Zero-VM optional data/effect types | Optional `kikkoscript-common` + `kikkoscript-derive` with `#[inject(crate = ::kikkoscript_common)]` |
| Automatic `snake_case` <-> `kebab-case` & `Title-Kebab` | `#[derive(Inject)]`, `#[inject(rename = "...")]`, `#[inject(name = "...")]` |
| Pure fast Rust helpers | `HostModule::with_fn` (strictly deterministic, parallel-safe) |
| Stateful/non-parallelizable helpers | `HostModule::with_impure_fn` (blocked inside `std.par` / `par_call`) |
| IO / stateful / replayable capabilities | `#[derive(Effect)]` + `Host::on_effect` returning `Ok(Result<T, DomainErr>)` |
| Direct condition signaling / restart steering | `Host::on_effect_signal(\|req, restarts\| ...)` returning `ResumeSignal::InvokeRestart` or `ResumeSignal::RaiseCondition` |
| Recoverable crate errors with crate-owned restarts | Companion `.kk` shim wrapping `Crate-*` effect in `restart` (`:retry`, `:use-value`, `:skip`) + `raise :crate/<kind> (Error-Info { message, ... })` |
| Rust-side condition policy / supervision | `Host::on_condition` (sync) or `Host::eval_str_async` (async) inspecting `eff.restarts()` and returning `ResumeSignal::InvokeRestart` |
| Compile-time capability verification | `Host::with_strict_effects(true)` + `Host::check_str` |

## Further Reading

- [`docs/embedding-rust.md`](./embedding-rust.md) — Complete `Host` builder reference table and `#![no_std]` configuration.
- [`docs/learn-kikkoscript-in-y-minutes.md`](./learn-kikkoscript-in-y-minutes.md) — Full language tour covering effects, conditions, restarts, and Hybrid B types.
- [`docs/stability.md`](./stability.md) — Public SemVer facade, `.kkb` v2 guarantees, and MSRV `1.82` policy.
