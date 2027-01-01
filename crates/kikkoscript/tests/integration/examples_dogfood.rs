//! End-to-end dogfooding tests for Wave 1:
//! - Lazy pure-`.kk` `std.json` parsing, round-tripping, error handling, and depth cap
//! - Capability-gated `kernel::ClockNow` / `ClockMonotonic` (`with_clock` & `with_fixed_clock`)
//! - All 3 real-world `.kk` programs in `examples/`
//! - Rust-embedded Kikko policy engine with `#[derive(Inject)]`, `#[derive(Effect)]`,
//!   `HostBytecode` caching, and deterministic `EffectTrace` offline replay.

use std::{
    io::{BufRead, BufReader, Write},
    net::TcpListener,
    sync::Arc,
    thread,
};

use kikkoscript::{
    common::Data,
    host::Host,
    Source,
};
use kikkoscript_derive::{Effect, Inject};

#[test]
fn std_json_parses_escapes_nested_structures_pretty_prints_and_caps_depth() {
    let src = r#"
use std.json.{parse, stringify, stringify-pretty, get-field, get-in, get-index, as-string, as-num, as-bool}

raw = "{\"name\":\"Kikko\\nScript\",\"ok\":true,\"count\":42,\"tags\":[\"ml\",\"effects\"],\"nested\":{\"rev\":\"deadbeef\"},\"empty\":null}"
doc = match parse raw do
    | Ok j  -> j
    | Err e -> raise :json/parse-fail e
end

name = get-field "name" doc |> option-and-then as-string |> option-or ""
ok = get-field "ok" doc |> option-and-then as-bool |> option-or false
n = get-field "count" doc |> option-and-then as-num |> option-or 0.0
tag1 = get-field "tags" doc |> option-and-then (get-index 1) |> option-and-then as-string |> option-or ""
bad-idx = get-field "tags" doc |> option-and-then (get-index 9) |> is-none
rev = get-in ["nested", "rev"] doc |> option-and-then as-string |> option-or ""
miss = get-in ["nested", "absent", "deep"] doc |> is-none
digest-ok = sha256-hex (bytes-from-list [0xff, 0x00, 0xfe, 0x01]) == bytes-to-hex (sha256-bytes (bytes-from-list [0xff, 0x00, 0xfe, 0x01]))
roundtrip = match parse (stringify-pretty doc) do
    | Ok j2 -> stringify j2 == stringify doc
    | Err _ -> false
end
((name, ok, n, roundtrip), (tag1, bad-idx, rev, miss and digest-ok))
"#;
    let out: ((String, bool, f64, bool), (String, bool, String, bool)) =
        Host::sandbox(1_000_000).eval_str_as(src).unwrap();
    assert_eq!(
        out,
        (
            ("Kikko\nScript".to_string(), true, 42.0, true),
            ("effects".to_string(), true, "deadbeef".to_string(), true)
        )
    );

    // Reject trailing tokens and excessive nesting depth (> 64).
    let trailing: Result<String, String> = Host::sandbox(500_000)
        .eval_str_as(
            r#"
match std.json.parse "123 extra" do
    | Ok _  -> Ok "bad"
    | Err e -> Err e
end
"#,
        )
        .unwrap();
    assert!(trailing.unwrap_err().contains("Trailing"));

    let deep_json = "[".repeat(70) + &"]".repeat(70);
    let deep_res: Result<String, String> = Host::sandbox(1_000_000)
        .with_value("deep", deep_json)
        .eval_str_as(
            r#"
match std.json.parse deep do
    | Ok _  -> Ok "bad"
    | Err e -> Err e
end
"#,
        )
        .unwrap();
    assert!(deep_res.unwrap_err().contains("depth limit"));
}

#[test]
fn std_json_get_in_supports_mixed_object_and_array_union_paths() {
    let src = r#"
use std.json.{ parse-exact, get-in, as-string, as-int }

raw = "{\"hosts\":[{\"name\":\"alpha\",\"port\":8080},{\"name\":\"beta\",\"port\":9090}],\"nested\":{\"rev\":\"deadbeef\"}}"
doc = match parse-exact raw do
    | Ok j -> j
    | Err e -> raise :json/parse-fail e
end

;; 1. Mixed object + array path: ["hosts", 0, "port"] and ["hosts", 1, "name"]
port0 = get-in ["hosts", 0, "port"] doc |?> as-int |> option-or (-1)
name1 = get-in ["hosts", 1, "name"] doc |?> as-string |> option-or ""

;; 2. Empty path returns `Some doc`
root-same = match get-in [] doc do
    | Some v -> v == doc
    | None -> false
end

;; 3. Negative and out-of-bounds array indices return `None`
neg-idx = get-in ["hosts", -1, "port"] doc |> is-none
oob-idx = get-in ["hosts", 5, "port"] doc |> is-none

;; 4. Wrong-kind segments (`Int` on object, `String` on array, segment past scalar) return `None`
int-on-obj = get-in [0] doc |> is-none
str-on-arr = get-in ["hosts", "port"] doc |> is-none
past-scalar = get-in ["hosts", 0, "port", 0] doc |> is-none

;; 5. Backwards-compatible `List[String]` paths (inline and explicitly typed)
str-path :: List[String] = ["nested", "rev"]
rev-inline = get-in ["nested", "rev"] doc |?> as-string |> option-or ""
rev-typed = get-in str-path doc |?> as-string |> option-or ""

(
    (port0, name1, root-same),
    [neg-idx, oob-idx, int-on-obj, str-on-arr, past-scalar],
    (rev-inline, rev-typed),
)
"#;
    let out: ((i64, String, bool), Vec<bool>, (String, String)) =
        Host::sandbox(1_000_000).eval_str_as(src).unwrap();
    assert_eq!(
        out,
        (
            (8080, "beta".to_string(), true),
            vec![true, true, true, true, true],
            ("deadbeef".to_string(), "deadbeef".to_string()),
        )
    );
}

#[test]
fn clock_capabilities_are_opt_in_and_support_deterministic_fixed_replay() {
    let src = r#"
use std.os.{ clock-now, clock-monotonic }
(clock-now (), clock-monotonic ())
"#;
    // Denied by default on sandbox.
    assert!(Host::sandbox(100_000).eval_str(src).is_err());

    // Deterministic fixed clock works and records/replays cleanly.
    let (val, trace) = Host::sandbox(100_000)
        .with_fixed_clock(1_700_000_000_000, 42)
        .eval_str_recorded(src)
        .unwrap();
    assert_eq!(
        val,
        Data::tuple(vec![Data::Integer(1_700_000_000_000), Data::Integer(42)])
    );
    let replayed = Host::sandbox(100_000).replay_str(src, &trace).unwrap();
    assert_eq!(replayed, val);

    // Real wall/monotonic clock returns non-negative epoch & elapsed ms.
    let (now_ms, mono_ms): (i64, i64) = Host::sandbox(100_000)
        .with_clock()
        .eval_str_as(src)
        .unwrap();
    assert!(now_ms > 1_600_000_000_000);
    assert!(mono_ms >= 0);
}

#[test]
fn example_1_config_transformer_runs_end_to_end() {
    #[derive(Inject, Debug, PartialEq)]
    struct Transformed {
        json: String,
        nix: String,
        #[inject(rename = "service-count")]
        service_count: i64,
        replicas: i64,
    }

    let src = include_str!("../../../../examples/config-transformer.kk");
    let out: Transformed = Host::sandbox(2_000_000).eval_str_as(src).unwrap();
    assert_eq!(out.service_count, 2);
    assert_eq!(out.replicas, 3);
    assert!(out.json.contains("\"env\": \"prod\""));
    assert!(out.json.contains("\"api.internal\""));
    assert!(out.nix.contains("replicas = 3;"));
    assert!(out.nix.contains("\"metrics\""));
}

#[test]
fn example_2_tcp_health_cli_checks_concurrent_endpoints_with_clock_and_json() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port() as i64;

    let server = thread::spawn(move || {
        for _ in 0..2 {
            let (mut stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            let _ = reader.read_line(&mut line);
            let reply = format!("PONG {}\n", line.trim());
            let _ = stream.write_all(reply.as_bytes());
            let _ = stream.flush();
        }
    });

    let src = include_str!("../../../../examples/tcp-health-cli.kk");
    let mut host = Host::sandbox(2_000_000)
        .with_tcp_allowlist(["127.0.0.1"])
        .with_clock();
    let check_fn = host.eval_str(src).unwrap();

    #[derive(Inject)]
    struct Target {
        name: String,
        host: String,
        port: i64,
    }

    let targets = vec![
        Target {
            name: "alpha".to_string(),
            host: "127.0.0.1".to_string(),
            port,
        },
        Target {
            name: "beta".to_string(),
            host: "127.0.0.1".to_string(),
            port,
        },
    ];
    let report: String = host.call_fn_as(&check_fn, targets).unwrap();
    server.join().unwrap();

    assert!(report.contains("\"name\":\"alpha\""), "report: {}", report);
    assert!(report.contains("\"name\":\"beta\""), "report: {}", report);
    assert!(report.contains("\"ok\":true"), "report: {}", report);
    assert!(report.contains("PONG PING alpha"), "report: {}", report);
}

#[test]
fn example_3_kikko_privacy_policy_enforces_contracts_effects_bytecode_and_replay() {
    #[derive(Effect, Debug, Clone, PartialEq)]
    struct Pledge(Vec<String>);

    #[derive(Effect, Debug, Clone, PartialEq)]
    #[effect(name = "Apply-Privacy-Policy")]
    struct ApplyPrivacyPolicy(String);

    let src = include_str!("../../../../examples/kikko-privacy-policy.kk");
    let mut pledged: Vec<Vec<String>> = Vec::new();
    let mut applied: Vec<String> = Vec::new();

    // Compile once into reusable HostBytecode, execute with host-defined effects,
    // record EffectTrace, and replay offline with zero host capabilities.
    let mut host = Host::sandbox(2_000_000)
        .on_effect::<Pledge, (), _>(|Pledge(promises)| {
            pledged.push(promises);
            Ok(())
        })
        .on_effect::<ApplyPrivacyPolicy, (), _>(|ApplyPrivacyPolicy(doc)| {
            applied.push(doc);
            Ok(())
        });

    let bytecode = host.compile_bytecode(Source::source(src)).unwrap();
    let (rendered_data, trace) = host.run_closure_recorded(
        kikkoscript::common::Closure::wrap(Arc::clone(bytecode.lambda())),
    ).unwrap();
    drop(host);
    let rendered = match &rendered_data {
        Data::String(s) => s.as_str().to_string(),
        other => panic!("expected String policy JSON, got {:?}", other),
    };

    assert_eq!(pledged, vec![vec!["stdio".to_string(), "rpath".to_string()]]);
    assert_eq!(applied.len(), 1);
    assert!(rendered.contains("\"profile\": \"travel-hardened\""));
    assert!(rendered.contains("\"ram_wipe\": \"zero-on-shutdown\""));
    assert!(rendered.contains("\"address\": \"02:ab:cd:ef:12:34\""));

    // Replay offline on a bare zero-capability sandbox host.
    let replayed = Host::sandbox(2_000_000).replay_str(src, &trace).unwrap();
    assert_eq!(replayed, rendered_data);
}
