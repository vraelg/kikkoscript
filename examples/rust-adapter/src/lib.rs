#![forbid(unsafe_code)]

//! Standalone third-party Rust crate adapter depending strictly on the public
//! facades of `kikkoscript-common`, `kikkoscript-derive`, and `kikkoscript`.
//!
//! Realizes both Wave 7 Consumer 3 (strict public-facade FFI audit) and
//! Stage-3 Experiment #4 (Rust-crate TOML/config & policy-engine bridge).

pub mod domain {
    //! Domain model types depending strictly on `kikkoscript_common` and
    //! `kikkoscript_derive` via `#[inject(crate = kikkoscript_common)]`.

    use kikkoscript_common::Rat;
    use kikkoscript_derive::Inject;

    #[derive(Inject, Debug, Clone, PartialEq)]
    #[inject(crate = kikkoscript_common, nominal = "Deploy-Target")]
    pub struct DeployTarget {
        pub host: String,
        #[inject(rename = "max-cpu")]
        pub max_cpu: Rat,
        pub port: i64,
    }

    #[derive(Inject, Debug, Clone, PartialEq)]
    #[inject(crate = kikkoscript_common, nominal = "Policy-Verdict")]
    pub enum PolicyVerdict {
        #[inject(name = "Verdict-Allow")]
        Allow(String),
        #[inject(name = "Verdict-Deny")]
        Deny { reason: String, code: i64 },
    }

    #[derive(Inject, Debug, Clone, PartialEq)]
    #[inject(crate = kikkoscript_common, nominal = "Audit-Envelope")]
    pub struct AuditEnvelope<T> {
        pub actor: String,
        pub payload: T,
    }
}

pub mod toml_bridge {
    //! Minimal zero-dependency TOML table parser exposed to KikkoScript via a
    //! typed `HostModule` + opaque `UserData` handle.

    use std::collections::BTreeMap;

    use kikkoscript::{Data, HostModule, UserDataHandle};

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TomlDoc {
        pub sections: BTreeMap<String, BTreeMap<String, String>>,
    }

    impl TomlDoc {
        pub fn parse(input: &str) -> Result<Self, String> {
            let mut sections: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
            let mut current = String::from("root");
            for (idx, raw_line) in input.lines().enumerate() {
                let line = raw_line.split('#').next().unwrap_or("").trim();
                if line.is_empty() {
                    continue;
                }
                if line.starts_with('[') && line.ends_with(']') {
                    let sec = line[1..line.len() - 1].trim();
                    if sec.is_empty() {
                        return Err(format!("TOML line {}: empty section header", idx + 1));
                    }
                    current = sec.to_string();
                    sections.entry(current.clone()).or_default();
                    continue;
                }
                let Some((k, v)) = line.split_once('=') else {
                    return Err(format!("TOML line {}: expected `key = value`", idx + 1));
                };
                let key = k.trim().to_string();
                let raw_val = v.trim();
                let val = if raw_val.starts_with('"') && raw_val.ends_with('"') && raw_val.len() >= 2 {
                    raw_val[1..raw_val.len() - 1].to_string()
                } else {
                    raw_val.to_string()
                };
                sections.entry(current.clone()).or_default().insert(key, val);
            }
            Ok(TomlDoc { sections })
        }

        pub fn get(&self, section: &str, key: &str) -> Option<&str> {
            self.sections.get(section)?.get(key).map(String::as_str)
        }
    }

    pub fn build_host_module() -> HostModule {
        HostModule::new("toml")
            .with_value("version", "0.1.0".to_string())
            .with_fn("parse", |raw: String| {
                let doc = TomlDoc::parse(&raw)?;
                Ok(UserDataHandle::new(doc))
            })
            .with_fn(
                "get-str",
                |handle: UserDataHandle, section: String, key: String| {
                    let doc = handle
                        .downcast_ref::<TomlDoc>()
                        .ok_or_else(|| "Expected TomlDoc UserData handle".to_string())?;
                    Ok(doc.get(&section, &key).map(str::to_string))
                },
            )
            .with_fn(
                "get-int",
                |handle: UserDataHandle, section: String, key: String| {
                    let doc = handle
                        .downcast_ref::<TomlDoc>()
                        .ok_or_else(|| "Expected TomlDoc UserData handle".to_string())?;
                    match doc.get(&section, &key) {
                        None => Ok(None),
                        Some(v) => v
                            .parse::<i64>()
                            .map(Some)
                            .map_err(|_| format!("TOML `{}.{}` is not an Int: `{}`", section, key, v)),
                    }
                },
            )
            .with_raw_fn("section-names", |raw: Data| match raw {
                Data::UserData(handle) => {
                    let doc = handle
                        .downcast_ref::<TomlDoc>()
                        .ok_or_else(|| "Expected TomlDoc UserData handle".to_string())?;
                    let names: Vec<Data> = doc
                        .sections
                        .keys()
                        .map(|k| Data::string(k.clone()))
                        .collect();
                    Ok(Data::list(names))
                }
                other => Err(format!("Expected UserData, found {}", other.kind_name())),
            })
    }
}

pub mod policy_engine {
    use std::{
        collections::BTreeMap,
        future::Future,
        pin::Pin,
        sync::{Arc, Mutex},
        task::{Context, Poll, Waker},
    };

    use kikkoscript::{
        CompileConfig, Data, Effect, EffectTrace, Host, HostBytecode, HostError, IIValue, Inject,
        ResumeSignal, SandboxConfig, Source,
    };

    use crate::{
        domain::{AuditEnvelope, DeployTarget, PolicyVerdict},
        toml_bridge,
    };

    #[derive(Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Fetch-Secret")]
    pub struct FetchSecret(pub String);

    #[derive(Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Audit-Emit")]
    pub struct AuditEmit(pub String);

    #[derive(Inject, Debug, Clone, PartialEq)]
    pub struct BridgeOutcome {
        pub host: String,
        pub port: i64,
        pub secret: String,
        pub sections: Vec<String>,
        pub verdict: PolicyVerdict,
    }

    /// Minimal zero-dependency single-threaded async poller proving
    /// `Host::eval_str_async_as` is executor-agnostic.
    pub fn block_on_once<F: Future>(fut: F) -> F::Output {
        struct NoopWake;
        impl std::task::Wake for NoopWake {
            fn wake(self: Arc<Self>) {}
        }
        let waker = Waker::from(Arc::new(NoopWake));
        let mut cx = Context::from_waker(&waker);
        let mut pinned: Pin<Box<F>> = Box::pin(fut);
        loop {
            if let Poll::Ready(val) = pinned.as_mut().poll(&mut cx) {
                return val;
            }
        }
    }

    pub fn run_policy_bridge(
        script: &str,
        secrets: BTreeMap<String, String>,
    ) -> Result<(BridgeOutcome, EffectTrace, Vec<String>, Vec<String>), HostError> {
        let audit_log: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let warn_log: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let audit_ref = Arc::clone(&audit_log);
        let warn_ref = Arc::clone(&warn_log);

        let mut host = Host::new()
            .with_compile_config(CompileConfig {
                strict_effects: true,
                ..CompileConfig::default()
            })
            .with_sandbox_config(SandboxConfig::sandbox(3_000_000))
            .with_module(toml_bridge::build_host_module())
            .with_ii_tag("secret-ref", |val| match val {
                IIValue::Str(s) if !s.is_empty() => Ok(IIValue::Str(format!("vault://{}", s))),
                _ => Err("`#secret-ref` requires a non-empty string".to_string()),
            })
            .expect("register custom ii tag")
            .on_effect::<AuditEmit, (), _>(move |AuditEmit(msg)| {
                audit_ref.lock().unwrap().push(msg);
                Ok(())
            })
            .on_effect_signal::<FetchSecret, _>(move |FetchSecret(key), restarts| {
                if let Some(val) = secrets.get(&key) {
                    Ok(ResumeSignal::value(val.clone()))
                } else if restarts.iter().any(|r| r == "use-ephemeral") {
                    Ok(ResumeSignal::invoke_restart(
                        "use-ephemeral",
                        format!("ephemeral-{}", key),
                    ))
                } else {
                    Ok(ResumeSignal::raise_condition("vault/missing-secret", key))
                }
            })
            .on_condition(|raised| {
                let (tag, payload) = raised.condition_tag_and_payload()?;
                if tag == "vault/missing-secret" {
                    if let Data::String(key) = payload {
                        if raised.has_restart("use-fallback") {
                            return Some(Ok(ResumeSignal::invoke_restart(
                                "use-fallback",
                                format!("fallback-{}", key.as_str()),
                            )));
                        }
                    }
                }
                None
            })
            .on_warning(move |w| {
                let label = w
                    .condition_payload_as::<String>("policy/bridge-version")
                    .unwrap_or_else(|| w.format_unhandled());
                warn_ref.lock().unwrap().push(label);
                Ok(ResumeSignal::value(()))
            });

        let bytecode: HostBytecode = host.compile_bytecode(Source::source(script))?;
        let encoded = bytecode
            .to_bytes()
            .map_err(|e| HostError::replay_divergence(e.to_string()))?;
        let decoded = HostBytecode::from_bytes(&encoded)
            .map_err(|e| HostError::replay_divergence(e.to_string()))?;

        let (outcome, trace) = host.run_bytecode_recorded_as::<BridgeOutcome>(decoded)?;

        let audits = audit_log.lock().unwrap().clone();
        let warnings = warn_log.lock().unwrap().clone();
        Ok((outcome, trace, audits, warnings))
    }

    pub fn eval_nominal_envelope(
        target: DeployTarget,
    ) -> Result<AuditEnvelope<PolicyVerdict>, HostError> {
        let mut host = Host::sandbox(1_000_000).with_value("incoming", target);
        host.eval_str_as(
            r#"
record Deploy-Target = {
    host :: String,
    max-cpu :: Rat,
    port :: Int,
}

record Deny-Detail = {
    reason :: String,
    code :: Int,
}

type Policy-Verdict =
    | Verdict-Allow String
    | Verdict-Deny Deny-Detail

record Audit-Envelope[a] = {
    actor :: String,
    payload :: a,
}

verdict = if incoming.port == 443 and incoming.max-cpu <= 4.0 do
    Verdict-Allow "approved:${incoming.host}"
else
    Verdict-Deny (Deny-Detail { reason = "port-or-cpu", code = 403 })
end

Audit-Envelope {
    actor = "kikko-gate",
    payload = verdict,
}
"#,
        )
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use kikkoscript::{Data, Host, HostError, KkBytes, KkStr, Session};
    use kikkoscript_common::Rat;

    use crate::{
        domain::{AuditEnvelope, DeployTarget, PolicyVerdict},
        policy_engine::{block_on_once, eval_nominal_envelope, run_policy_bridge},
        toml_bridge,
    };

    #[test]
    fn standalone_facade_handles_nominal_types_toml_host_module_signals_and_replay() {
        let script = r#"
use std.ii.{ parse, get-keyword, as-string }

type Policy-Verdict =
    | Verdict-Allow String
    | Verdict-Deny { reason :: String, code :: Int }

record Bridge-Outcome = {
    host :: String,
    port :: Int,
    secret :: String,
    sections :: List[String],
    verdict :: Policy-Verdict,
}

effect Fetch-Secret
effect Audit-Emit

cfg-toml = '''
[service]
host = "vault.internal"
port = 8443

[policy]
tier = "prod"
'''

doc = toml.parse cfg-toml
host = option-or "unknown" (toml.get-str doc "service" "host")
port = option-or 0 (toml.get-int doc "service" "port")
sections = toml.section-names doc

meta-ii = match parse '{ :vault/ref #secret-ref "api-token" }' do
    | Ok v -> v
    | Err e -> raise :bridge/ii-err e
end
ref-uri = get-keyword :vault/ref meta-ii |?> as-string |> option-or ""

warn :policy/bridge-version toml.version

secret = do
    on-restart do
        | :use-fallback v -> if is-string v do v else "" end
    end
    Fetch-Secret ref-uri
end

_ = Audit-Emit "resolved:${host}:${port}:${secret}"

Bridge-Outcome {
    host = host,
    port = port,
    secret = secret,
    sections = sections,
    verdict = Verdict-Allow "ok:${secret}",
}
"#;

        let (outcome, trace, audits, warnings) =
            run_policy_bridge(script, BTreeMap::new()).expect("bridge run must succeed");
        assert_eq!(outcome.host, "vault.internal");
        assert_eq!(outcome.port, 8443);
        assert_eq!(outcome.secret, "fallback-vault://api-token");
        assert_eq!(outcome.sections, vec!["policy".to_string(), "service".to_string()]);
        assert_eq!(
            outcome.verdict,
            PolicyVerdict::Allow("ok:fallback-vault://api-token".to_string())
        );
        assert_eq!(
            audits,
            vec!["resolved:vault.internal:8443:fallback-vault://api-token".to_string()]
        );
        assert_eq!(warnings.len(), 1);
        assert!(trace.events.len() >= 3);

        // Offline zero-capability replay reproduces the exact outcome (including
        // the `RaiseCondition` -> `InvokeRestart("use-fallback")` recovery path).
        let replay_host = Host::sandbox(3_000_000)
            .with_module(toml_bridge::build_host_module())
            .with_ii_tag("secret-ref", |val| match val {
                kikkoscript::IIValue::Str(s) if !s.is_empty() => {
                    Ok(kikkoscript::IIValue::Str(format!("vault://{}", s)))
                }
                _ => Err("invalid".to_string()),
            })
            .unwrap();
        let replayed: crate::policy_engine::BridgeOutcome = replay_host
            .replay_str_as(script, &trace)
            .expect("offline replay must succeed");
        assert_eq!(replayed, outcome);

        // Bytecode replay enforces `expected_globals` fingerprint too.
        let bc = replay_host
            .compile_bytecode(kikkoscript::Source::source(script))
            .unwrap();
        let replayed_bc: crate::policy_engine::BridgeOutcome = replay_host
            .replay_bytecode_as(bc, &trace)
            .expect("offline bytecode replay must succeed");
        assert_eq!(replayed_bc, outcome);

        // Tampering with an effect payload causes `HostError::ReplayDivergence`.
        let tampered = script.replace("api-token", "other-token");
        let div = replay_host
            .replay_str(&tampered, &trace)
            .expect_err("tampered script must diverge during replay");
        assert!(matches!(div, HostError::ReplayDivergence(_)));
    }

    #[test]
    fn standalone_facade_nominal_generic_and_async_and_call_method() {
        let env = eval_nominal_envelope(DeployTarget {
            host: "edge-01".to_string(),
            max_cpu: Rat::new(3, 2).unwrap(),
            port: 443,
        })
        .expect("nominal envelope round-trip");
        assert_eq!(
            env,
            AuditEnvelope {
                actor: "kikko-gate".to_string(),
                payload: PolicyVerdict::Allow("approved:edge-01".to_string()),
            }
        );

        let denied = eval_nominal_envelope(DeployTarget {
            host: "edge-02".to_string(),
            max_cpu: Rat::new(9, 2).unwrap(),
            port: 8080,
        })
        .expect("denied nominal envelope round-trip");
        assert_eq!(
            denied.payload,
            PolicyVerdict::Deny {
                reason: "port-or-cpu".to_string(),
                code: 403,
            }
        );

        // Verify `call_method_as`, `call_method_recorded_as`, `replay_call_method_as`,
        // and the actionable `HostError::TypeMismatch` closure hint.
        let mut host = Host::sandbox(1_000_000).with_fixed_clock(1_700_000_000_000, 99);
        let exports = host
            .eval_str(
                r#"
use std.os.{ clock-monotonic }
module do
    @pub { double, greet, stamp, poly-sum }
    double = (n :: Int) -> n * 2
    greet = (name :: String) -> "hi " ~ name
    stamp = (tag :: String) -> "${tag}@${clock-monotonic ()}"
    poly-sum = xs -> sum xs
end
"#,
            )
            .unwrap();
        let doubled: i64 = host.call_method_as(&exports, "double", 21i64).unwrap();
        let greeting: String = host
            .call_method_as(&exports, "greet", "kikko".to_string())
            .unwrap();
        assert_eq!(doubled, 42);
        assert_eq!(greeting, "hi kikko");

        let (stamped, call_trace): (String, _) = host
            .call_method_recorded_as(&exports, "stamp", "req".to_string())
            .unwrap();
        assert_eq!(stamped, "req@99");
        let replayed_stamp: String = Host::sandbox(1_000_000)
            .replay_call_method_as(&exports, "stamp", "req".to_string(), &call_trace)
            .unwrap();
        assert_eq!(replayed_stamp, "req@99");

        // Trait-constrained polymorphic `poly-sum` takes a hidden leading `Arith`
        // dictionary argument; calling it directly from Rust yields a clear hint.
        let poly_err = host
            .call_method_as::<Vec<i64>, i64>(&exports, "poly-sum", vec![1, 2, 3])
            .expect_err("trait-constrained method must surface actionable closure hint");
        assert!(
            poly_err.to_string().contains("unresolved trait constraints"),
            "unexpected error: {}",
            poly_err
        );

        // Verify executor-agnostic `eval_str_async_as`.
        let mut async_host = Host::sandbox(1_000_000);
        let async_val: i64 = block_on_once(async_host.eval_str_async_as(
            r#"
effect Async-Add
Async-Add (20, 22)
"#,
            |eff| async move {
                match eff.name() {
                    "Async-Add" => {
                        let Some((a, b)): Option<(i64, i64)> = eff
                            .data()
                            .cloned()
                            .and_then(kikkoscript::Inject::deserialize)
                        else {
                            return Some(Err("expected (Int, Int)".to_string()));
                        };
                        Some(Ok(kikkoscript::ResumeSignal::value(a + b)))
                    }
                    _ => None,
                }
            },
        ))
        .expect("async eval must succeed");
        assert_eq!(async_val, 42);
    }

    #[test]
    fn crate_root_kkstr_kkbytes_and_renamed_builders_are_accessible() {
        let s: KkStr = KkStr::from("kikko");
        let b: KkBytes = KkBytes::new(vec![1, 2, 3]);
        assert!(matches!(Data::String(s.clone()), Data::String(ref v) if v.as_str() == "kikko"));
        assert!(matches!(Data::Bytes(b.clone()), Data::Bytes(ref v) if v.as_slice() == [1, 2, 3]));

        let mut stdout = Vec::new();
        let mut host = Host::sandbox(100_000)
            .with_stdout(&mut stdout)
            .forbid_shell()
            .forbid_net();
        let _: () = host
            .eval_str_as("use std.io.{ print }\nprint \"ok\"")
            .expect("with_stdout must route Write");
        drop(host);
        assert_eq!(String::from_utf8(stdout).unwrap(), "ok");

        let mut session = Session::new().with_macros(false);
        assert!(session.eval_str("macro bad = [x] -> x").is_err());
    }
}
