//! Wave 7 end-to-end real-world downstream dogfooding, standalone public-facade
//! FFI adapter verification, and regression tests for every ergonomic, typing,
//! and FFI seam uncovered during Wave 7.

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use kikkoscript::{
    common::{Data, Rat},
    host::{Host, HostError},
    ii, MockTermDriver, Source,
};
use kikkoscript_common::{Bytes, EffectType};
use kikkoscript_derive::Inject as DeriveInject;

fn unique_temp_dir(label: &str) -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kikkoscript_wave7_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

// =============================================================================
// Consumer 1: Realistic Kikko NixOS Fleet Policy & Firewall Evaluator
// =============================================================================

#[test]
fn wave7_consumer1_kikko_nixos_policy_end_to_end_and_replay() {
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct FleetEvalReport {
        fleet: String,
        #[inject(rename = "active-hosts")]
        active_hosts: i64,
        #[inject(rename = "total-cpu")]
        total_cpu: Rat,
        #[inject(rename = "total-mem-mib")]
        total_mem_mib: i64,
        #[inject(rename = "total-rules")]
        total_rules: i64,
        #[inject(rename = "total-ports")]
        total_ports: i64,
        #[inject(rename = "quota-summary")]
        quota_summary: String,
        #[inject(rename = "nix-expr")]
        nix_expr: String,
        #[inject(rename = "ii-summary")]
        ii_summary: String,
        #[inject(rename = "verify-exit")]
        verify_exit: i64,
        #[inject(rename = "warnings-count")]
        warnings_count: i64,
    }

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct ProcReq {
        argv: Vec<String>,
        cwd: Option<String>,
        stdin: Bytes,
        env: Option<BTreeMap<String, String>>,
        #[inject(rename = "timeout-ms")]
        timeout_ms: Option<i64>,
    }

    impl EffectType for ProcReq {
        const NAME: &'static str = "Exec-Proc";
    }

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct ProcOutput {
        stdout: Bytes,
        stderr: Bytes,
        #[inject(rename = "exit-code")]
        exit_code: i64,
    }

    let src = include_str!("../../../../examples/kikko-nixos-policy.kk");
    let mut captured_argvs: Vec<Vec<String>> = Vec::new();
    let mut host = Host::sandbox(5_000_000).on_effect::<ProcReq, Result<ProcOutput, String>, _>(
        |req| {
            captured_argvs.push(req.argv);
            Ok(Ok(ProcOutput {
                stdout: Bytes(b"verified".to_vec()),
                stderr: Bytes(Vec::new()),
                exit_code: 0,
            }))
        },
    );

    let policy_mod = host.eval_str(src).expect("load kikko-nixos-policy.kk");
    let manifest: String = match &policy_mod {
        Data::Record(rec) => match rec.get("manifest") {
            Some(Data::String(s)) => s.as_str().to_string(),
            other => panic!("expected manifest string, got {:?}", other),
        },
        other => panic!("expected module record, got {:?}", other),
    };

    let (report, trace): (FleetEvalReport, _) = host
        .call_method_recorded_as(
            &policy_mod,
            "evaluate",
            (manifest.clone(), vec!["--strict".to_string()]),
        )
        .expect("evaluate fleet manifest");
    drop(host);

    assert_eq!(report.fleet, "tokyo-core");
    assert_eq!(report.active_hosts, 2);
    assert_eq!(report.total_cpu, Rat::new(15, 4).unwrap());
    assert_eq!(report.total_mem_mib, 6144);
    assert_eq!(report.total_rules, 3);
    assert_eq!(report.total_ports, 5);
    assert_eq!(report.warnings_count, 1);
    assert_eq!(report.verify_exit, 0);
    assert!(report.quota_summary.contains("3.75"));
    assert!(report.nix_expr.contains("\"edge-gw-01\""));
    assert!(report.nix_expr.contains("\"api-node-01\""));
    assert!(!report.nix_expr.contains("\"canary-01\""));
    assert!(report.nix_expr.contains("services.nginx.enable = true;"));
    assert_eq!(
        captured_argvs,
        vec![vec![
            "kikko-verify".to_string(),
            "--fleet".to_string(),
            "tokyo-core".to_string(),
            "--hosts".to_string(),
            "2".to_string(),
            "--strict".to_string(),
        ]]
    );

    // Canonical `.ii` summary parses cleanly back through `kikkoscript::ii`.
    let parsed_summary = ii::parse(&report.ii_summary).expect("parse ii summary");
    assert_eq!(
        parsed_summary.get_kw("kikko/total-cpu"),
        Some(&ii::IIValue::Rat(Rat::new(15, 4).unwrap()))
    );

    // Offline zero-capability replay reproduces the exact `FleetEvalReport`.
    let replayed: FleetEvalReport = Host::sandbox(5_000_000)
        .replay_call_method_as(
            &policy_mod,
            "evaluate",
            (manifest, vec!["--strict".to_string()]),
            &trace,
        )
        .expect("offline replay of evaluate must succeed");
    assert_eq!(replayed, report);

    // Exercise Wave 6 `~` goal-matching (`FAILGOAL`), `&`, and `&&` directly on `parse-rule`.
    let mut rule_host = Host::sandbox(2_000_000);
    let unclosed: Data = rule_host
        .call_method(
            &policy_mod,
            "parse-rule",
            Data::string("allow tcp [443, 8443 { unit = api-server }"),
        )
        .expect("parse-rule returns Result");
    let unclosed_preview = unclosed.format_preview(512);
    assert!(
        unclosed_preview.contains("Err") && unclosed_preview.contains("']'"),
        "expected FAILGOAL for missing `']'`, got: {}",
        unclosed_preview
    );

    let forbidden_root: Data = rule_host
        .call_method(
            &policy_mod,
            "parse-rule",
            Data::string("allow tcp [443] { unit = root-daemon }"),
        )
        .expect("parse-rule rejects root- prefix");
    assert!(
        forbidden_root.format_preview(256).starts_with("Err"),
        "sequential `&&` guard must reject `root-daemon`, got: {}",
        forbidden_root.format_preview(256)
    );

    let too_short: Data = rule_host
        .call_method(
            &policy_mod,
            "parse-rule",
            Data::string("allow tcp [443] { unit = ab }"),
        )
        .expect("parse-rule enforces LTM `&` min length");
    assert!(
        too_short.format_preview(256).starts_with("Err"),
        "LTM `&` must reject 2-char unit `ab`, got: {}",
        too_short.format_preview(256)
    );
}

// =============================================================================
// Consumer 2: Real `std.term` Fleet Monitor TUI (`with-mock-term` + `MockTermDriver`)
// =============================================================================

#[test]
fn wave7_consumer2_kikko_fleet_tui_headless_mock_and_driver_cleanup() {
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct TuiRunSummary {
        #[inject(rename = "final-selected")]
        final_selected: i64,
        #[inject(rename = "host-count")]
        host_count: i64,
        #[inject(rename = "healthy-count")]
        healthy_count: i64,
        #[inject(rename = "total-cpu")]
        total_cpu: Rat,
        #[inject(rename = "total-mem-mib")]
        total_mem_mib: i64,
        ticks: i64,
        ingested: i64,
        #[inject(rename = "frame-count")]
        frame_count: i64,
        #[inject(rename = "last-frame")]
        last_frame: String,
    }

    let src = include_str!("../../../../examples/kikko-fleet-tui.kk");
    let mut host = Host::sandbox(8_000_000).with_memory_budget(32 * 1024 * 1024);
    let tui_mod = host.eval_str(src).expect("load kikko-fleet-tui.kk");
    let summary: TuiRunSummary = host
        .call_method_as(&tui_mod, "run-demo", ())
        .expect("run headless TUI demo");

    assert_eq!(summary.host_count, 3);
    assert_eq!(summary.healthy_count, 2);
    assert_eq!(summary.total_cpu, Rat::new(7, 2).unwrap());
    assert_eq!(summary.total_mem_mib, 14336);
    assert_eq!(summary.ticks, 2);
    assert_eq!(summary.ingested, 2);
    assert_eq!(summary.frame_count, 6);
    assert_eq!(summary.final_selected, 0);
    assert!(summary.last_frame.contains("Kikko Fleet Monitor"));
    assert!(summary.last_frame.contains("DEGRADED"));
    assert!(summary.last_frame.contains("db-replica-02"));
    assert!(summary.last_frame.contains("┌"));
    assert!(summary.last_frame.contains("│"));

    // Also run the TUI directly against Rust's `MockTermDriver` to verify
    // host-driver RAII `defer` cleanup restores raw mode, alt screen, and cursor.
    use kikkoscript::host_term::{TermEvent, TermKey};
    let mut driver = MockTermDriver::new(
        76,
        24,
        vec![
            TermEvent::Key(TermKey::Down),
            TermEvent::Resize(84, 28),
            TermEvent::Key(TermKey::Char("q".to_string())),
        ],
    );
    let driver_script = format!(
        r#"
{}
use std.concurrency.{{ scope, make-queue }}
final-m = scope (s -> do
    q = make-queue s 2
    hosts = [
        Host-Telemetry {{ name = "node-a", region = "tyo", healthy = true, cpu-load = 0.5, mem-mib = 1024, latency-ms = 8 }},
        Host-Telemetry {{ name = "node-b", region = "osa", healthy = false, cpu-load = 1.25, mem-mib = 2048, latency-ms = 95 }},
    ]
    run-fleet-tui-with-queue true hosts q (-> ())
end)
(final-m.selected, final-m.cols, count final-m.hosts)
"#,
        src.rsplit_once("mod do").map(|(head, _)| head).unwrap_or(src)
    );
    let (sel, cols, n_hosts): (i64, i64, i64) = Host::sandbox(5_000_000)
        .with_term_driver(Box::new(&mut driver))
        .eval_str_as(&driver_script)
        .expect("run TUI against Rust MockTermDriver");
    assert_eq!((sel, cols, n_hosts), (1, 84, 2));
    assert!(!driver.raw_mode, "defer must restore cooked mode");
    assert!(!driver.alt_screen, "defer must exit alternate screen");
    assert!(!driver.cursor_hidden, "defer must restore cursor");
    assert_eq!(driver.frames.len(), 3);
    assert!(driver.frames[2].contains("node-b"));
}

// =============================================================================
// Consumer 3: Standalone Third-Party Rust Crate Adapter (`examples/rust-adapter`)
// =============================================================================

#[test]
fn wave7_consumer3_standalone_third_party_rust_adapter_crate() {
    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let manifest = workspace_root.join("examples/rust-adapter/Cargo.toml");
    assert!(
        manifest.is_file(),
        "standalone third-party adapter manifest must exist at {}",
        manifest.display()
    );

    let target_dir = unique_temp_dir("rust_adapter_target");
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let output = Command::new(&cargo)
        .args([
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            manifest.to_str().expect("utf8 manifest path"),
            "--target-dir",
            target_dir.to_str().expect("utf8 target dir"),
        ])
        .output()
        .expect("invoke cargo test on standalone rust-adapter crate");

    let _ = fs::remove_dir_all(&target_dir);

    assert!(
        output.status.success(),
        "standalone third-party rust-adapter crate tests failed (status {:?}):\n--- stdout ---\n{}\n--- stderr ---\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

// =============================================================================
// Consumer 4a: Streaming RFC 4180 CSV ETL & Exact-Rat Financial Ledger (Exp #12)
// =============================================================================

#[test]
fn wave7_consumer4a_streaming_csv_etl_and_parse_rat() {
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct LedgerTotals {
        gross: Rat,
        tax: Rat,
        net: Rat,
        units: i64,
    }

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct EtlSummary {
        #[inject(rename = "accepted-rows")]
        accepted_rows: i64,
        #[inject(rename = "skipped-rows")]
        skipped_rows: i64,
        #[inject(rename = "outlier-warnings")]
        outlier_warnings: i64,
        #[inject(rename = "batch-count")]
        batch_count: i64,
        totals: LedgerTotals,
        #[inject(rename = "totals-str")]
        totals_str: String,
        #[inject(rename = "per-currency-gross")]
        per_currency_gross: BTreeMap<String, Rat>,
        #[inject(rename = "ii-report")]
        ii_report: String,
    }

    let src = include_str!("../../../../examples/streaming-csv-etl.kk");
    let mut host = Host::sandbox(6_000_000);
    let etl_mod = host.eval_str(src).expect("load streaming-csv-etl.kk");
    let sample_csv: String = match &etl_mod {
        Data::Record(rec) => match rec.get("sample") {
            Some(Data::String(s)) => s.as_str().to_string(),
            other => panic!("expected sample CSV string, got {:?}", other),
        },
        other => panic!("expected module record, got {:?}", other),
    };

    let summary: EtlSummary = host
        .call_method_as(&etl_mod, "run-etl", sample_csv)
        .expect("run CSV ETL");

    assert_eq!(summary.accepted_rows, 3);
    assert_eq!(summary.skipped_rows, 2);
    assert_eq!(summary.outlier_warnings, 1);
    assert_eq!(summary.batch_count, 2);
    assert_eq!(summary.totals.units, 17);
    assert_eq!(summary.totals.gross, Rat::new(76397, 100).unwrap());
    assert_eq!(summary.totals.tax, Rat::new(140917, 1000).unwrap());
    assert_eq!(summary.totals.net, Rat::new(904887, 1000).unwrap());
    assert!(summary.totals_str.contains("units=17"));
    assert_eq!(
        summary.per_currency_gross.get("USD"),
        Some(&Rat::new(5997, 100).unwrap())
    );
    assert_eq!(
        summary.per_currency_gross.get("EUR"),
        Some(&Rat::new(655, 1).unwrap())
    );
    assert_eq!(
        summary.per_currency_gross.get("JPY"),
        Some(&Rat::new(49, 1).unwrap())
    );

    let ii_val = ii::parse(&summary.ii_report).expect("parse ETL ii report");
    assert_eq!(
        ii_val.get_kw("etl/net"),
        Some(&ii::IIValue::Rat(Rat::new(904887, 1000).unwrap()))
    );

    // Unclosed quoted CSV field surfaces Wave 6 `~` `FAILGOAL` for closing `'"'`.
    let bad_quote: Data = host
        .call_method(
            &etl_mod,
            "parse-line",
            Data::string("OPS-9001,\"Unclosed,USD,2,10.00,0.10"),
        )
        .expect("parse-line returns Result");
    let bad_preview = bad_quote.format_preview(512);
    assert!(
        bad_preview.contains("Err") && bad_preview.contains("'\"'"),
        "expected FAILGOAL for unclosed quote, got: {}",
        bad_preview
    );

    // Wave 6 `&` / `&&` SKU conjuncts reject all-zero numeric suffixes (`KK-0000`)
    // and reserved `TEST-` prefixes (`TEST-1234`) cleanly.
    let bad_skus_csv = "sku,merchant,currency,qty,unit_price,tax_rate\nKK-0000,Zero Co,USD,1,10.00,0.10\nTEST-1234,Test Co,USD,1,10.00,0.10\nKK-0001,Good Co,USD,2,5.00,0.10\n";
    let sku_summary: EtlSummary = host
        .call_method_as(&etl_mod, "run-etl", bad_skus_csv.to_string())
        .expect("run CSV ETL with bad SKUs");
    assert_eq!(sku_summary.accepted_rows, 1);
    assert_eq!(sku_summary.skipped_rows, 2);
}

// =============================================================================
// Consumer 4b: Pure-`.kk` KikkoScript Static Linter & Style Analyzer (Exp #15)
// =============================================================================

#[test]
fn wave7_consumer4b_pure_kk_linter_catches_all_rules_and_passes_clean_code() {
    let src = include_str!("../../../../examples/kk-linter.kk");
    let mut host = Host::sandbox(6_000_000);
    let linter_mod = host.eval_str(src).expect("load kk-linter.kk");
    let default_cfg_ii: String = match &linter_mod {
        Data::Record(rec) => match rec.get("default-config") {
            Some(Data::String(s)) => s.as_str().to_string(),
            other => panic!("expected default-config string, got {:?}", other),
        },
        other => panic!("expected module record, got {:?}", other),
    };

    let cfg_res = host
        .call_method(&linter_mod, "parse-config", Data::string(default_cfg_ii))
        .expect("parse-config");
    let cfg = match cfg_res {
        Data::Label(lbl) if lbl.0 == "Ok" => lbl.1.clone(),
        other => panic!("expected Ok Lint-Config, got {:?}", other),
    };

    let bang = "!";
    let dirty_kk = format!(
        "; Bad comment with exclamation{}\nbad_name = 1\nmut counter = 0\nrun-it = -> exec-shell \"echo hi\"\nlong-line = \"{}\"\nbroken = (1 + 2\n",
        bang,
        "x".repeat(95)
    );
    let report = host
        .call_method(
            &linter_mod,
            "lint",
            Data::tuple(vec![cfg.clone(), Data::string(dirty_kk)]),
        )
        .expect("lint dirty snippet");
    let Data::Record(rec) = report else {
        panic!("expected Lint-Report record");
    };
    assert_eq!(rec.get("passed"), Some(&Data::Boolean(false)));
    let rendered = match rec.get("rendered") {
        Some(Data::String(s)) => s.as_str().to_string(),
        other => panic!("expected rendered report string, got {:?}", other),
    };
    for expected_rule in [
        ":lint/comment-exclamation",
        ":lint/non-kebab-ident",
        ":lint/mut-in-pure",
        ":lint/exec-shell",
        ":lint/line-too-long",
        ":lint/unclosed-delim",
    ] {
        assert!(
            rendered.contains(expected_rule),
            "expected rule {} in linter report:\n{}",
            expected_rule,
            rendered
        );
    }
    assert_eq!(rec.get("error-count"), Some(&Data::Integer(3)));
    assert_eq!(rec.get("warning-count"), Some(&Data::Integer(3)));
    assert_eq!(rec.get("penalty-score"), Some(&Data::Integer(18)));

    // Clean KikkoScript program passes with zero findings.
    let clean_kk = "; Clean pure module\nadd-pair = (a, b) -> a + b\nadd-pair (20, 22)\n";
    let clean_report = host
        .call_method(
            &linter_mod,
            "lint",
            Data::tuple(vec![cfg, Data::string(clean_kk)]),
        )
        .expect("lint clean snippet");
    let Data::Record(clean_rec) = clean_report else {
        panic!("expected Lint-Report record");
    };
    assert_eq!(clean_rec.get("passed"), Some(&Data::Boolean(true)));
    assert_eq!(clean_rec.get("error-count"), Some(&Data::Integer(0)));
    assert_eq!(clean_rec.get("warning-count"), Some(&Data::Integer(0)));
    assert_eq!(
        clean_rec.get("rendered"),
        Some(&Data::string("ok: 0 findings"))
    );
}

// =============================================================================
// Regression Suite for All Wave 7 Discovered & Fixed Seams
// =============================================================================

#[test]
fn wave7_seam_regressions_parse_rat_grammar_maps_traits_effects_spec_and_enumerate() {
    // Seam #1 (`parse-rat` pure builtin) + Seam #8 (`enumerate` / `enumerate-from`)
    let ok_core: bool = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
check-pure :: String -> Result[Rat, String] can ()
check-pure = s -> parse-rat s

p1 = check-pure "19.99" == Ok 19.99
p2 = check-pure "  -0.25  " == Ok (-0.25)
p3 = check-pure "-1/3" == Ok (rat (-1) 3)
p4 = check-pure "6/-8" == Ok (rat (-3) 4)
p5 = check-pure "+42" == Ok 42.0
p6 = parse-rat (to-string (rat (-7) 16)) == Ok (rat (-7) 16) and to-string (rat (-7) 13) == "-0.538462"
p7 = is-err (check-pure "1/0") and is-err (check-pure "") and is-err (check-pure "1.2.3") and is-err (check-pure ".")

e1 = enumerate ["a", "b", "c"] == [(0, "a"), (1, "b"), (2, "c")]
e2 = enumerate-from 10 ["x", "y"] == [(10, "x"), (11, "y")]
e3 = (["p", "q"] |> enumerate-from 1) == [(1, "p"), (2, "q")]
e4 = enumerate [] == [] and enumerate-from (-2) ["k"] == [(-2, "k")]
e5 = enumerate-from 9223372036854775807 ["only"] == [(9223372036854775807, "only")]

p1 and p2 and p3 and p4 and p5 and p6 and p7 and e1 and e2 and e3 and e4 and e5
"#,
        )
        .expect("parse-rat and enumerate regressions must pass");
    assert!(ok_core);

    // Seam #2 (`std.grammar` map-based reducers with `TOP` and `term:sym<...>`)
    let grammar_res: ((i64, i64, i64, i64), (String, i64)) = Host::sandbox(2_000_000)
        .eval_str_as(
            r#"
use std.grammar.{
    default-grammar-opts, parse-with-map, parse-with-result-map,
    parse-with-opts-map, reduce-spans-map, walk-with-map,
}

grammar Expr-G do
    proto token term { <*> }
    multi token term:sym<dec> { <digit>+ }
    multi token term:sym<hex> { '0x' <xdigit>+ }
    rule TOP { ^ <term> $ }
end

acts = {
    "term:sym<dec>" (ctx -> result-or 0 (parse-int ctx.text))
    "term:sym<hex>" (ctx -> result-or 0 (parse-int-radix 16 (str-slice 2 (str-len ctx.text) ctx.text)))
    "term" (ctx -> match ctx.children-made do | [(_, n), .._] -> n | [] -> 0 end)
    "TOP" (ctx -> match map-get "term" ctx.made do | Some [n, .._] -> n | _ -> 0 end)
}

v-hex = result-or (-1) (parse-with-result-map Expr-G "TOP" acts (_ -> 0) "0x2a")
v-dec = result-or (-1) (parse-with-result-map Expr-G "TOP" acts (_ -> 0) "17")
v-opt = option-or (-1) (parse-with-map Expr-G "TOP" acts (_ -> 0) "0x10")
v-opts = result-or (-1) (parse-with-opts-map default-grammar-opts Expr-G "TOP" acts (_ -> 0) "99")

span-ok = match grammar-parse-spans Expr-G "TOP" "0x10" do
    | Ok root -> reduce-spans-map {
        "term:sym<hex>" (ctx -> "${ctx.start}..${ctx.end}")
        "term" (ctx -> match ctx.children-made do | [(_, s), .._] -> s | [] -> "" end)
        "TOP" (ctx -> match map-get "term" ctx.made do | Some [s, .._] -> s | _ -> "" end)
    } (_ -> "") root
    | Err _ -> "err"
end

v-walk = match grammar-parse-tree Expr-G "TOP" "7" do
    | Some root -> walk-with-map 100 (e _ -> e) {
        "term:sym<dec>" (ctx -> ctx.env + result-or 0 (parse-int ctx.text))
        "term" (ctx -> match ctx.children-made do | [(_, n), .._] -> n | [] -> 0 end)
        "TOP" (ctx -> match map-get "term" ctx.made do | Some [n, .._] -> n | _ -> 0 end)
    } (_ -> 0) root
    | None -> -1
end

((v-hex, v-dec, v-opt, v-opts), (span-ok, v-walk))
"#,
        )
        .expect("std.grammar map-based reducers must handle TOP and :sym<...>");
    assert_eq!(grammar_res, ((42, 17, 16, 99), ("0..4".to_string(), 107)));

    // Seam #3 (Unimplementable compound types report `No impl`, not `Ambiguous type`,
    // while genuinely polymorphic unresolved constraints never alias live solver `TyVarId(0)`)
    let err_fn = Host::sandbox(500_000)
        .check_str("to-string (x -> x)")
        .expect_err("closure must fail To-String");
    let err_fn_msg = err_fn.to_string();
    assert!(
        err_fn_msg.contains("No `impl` of trait `To-String`"),
        "expected `No impl` diagnostic for closure, got: {}",
        err_fn_msg
    );
    let err_list_fn = Host::sandbox(500_000)
        .check_str("to-string [x -> x]")
        .expect_err("list of closures must fail To-String");
    assert!(
        err_list_fn.to_string().contains("No `impl` of trait `To-String`"),
        "expected `No impl` diagnostic for list of closures, got: {}",
        err_list_fn
    );
    let err_ambig = Host::sandbox(500_000)
        .check_str("sum []")
        .expect_err("empty list sum must remain Ambiguous");
    assert!(
        err_ambig.to_string().contains("Ambiguous type"),
        "expected `Ambiguous type` for `sum []`, got: {}",
        err_ambig
    );
    // Audit MEDIUM-2: `TyVarId(0)` linked to `Ty::Function` MUST NOT poison `to-string []`.
    let err_ambig_tyvar0 = Host::sandbox(500_000)
        .check_str("g = h -> h 1\nto-string []")
        .expect_err("to-string [] must remain Ambiguous even when TyVarId(0) is a function");
    assert!(
        err_ambig_tyvar0.to_string().contains("Ambiguous type"),
        "MEDIUM-2: expected `Ambiguous type`, got: {}",
        err_ambig_tyvar0
    );

    // Seam #5 (Effect-row reflexive tail + covariant closed-effect preservation)
    let eff_ok: bool = Host::sandbox(3_000_000)
        .eval_str_as(
            r#"
use std.concurrency.{ scope, fork, await, yield, make-queue, try-recv }

; 1. `yield s` both outside and inside `run-state` in BOTH orders.
o1 = scope (s -> do
    yield s
    (v, st) = run-state 10 (-> do
        yield s
        modify-state (n -> n + 5)
        get-state ()
    end)
    v + st
end)

o2 = scope (s -> do
    (v, st) = run-state 1 (-> do
        yield s
        modify-state (n -> n + 2)
        get-state ()
    end)
    yield s
    v + st
end)

; 2. Shared `make-queue` between a plain fork and a `run-state` fork.
o3 = scope (s -> do
    q = make-queue s 4
    f1 = fork s (-> do
        q.send 99
        q.close ()
    end)
    f2 = fork s (-> run-state 0 (-> do
        yield s
        match try-recv q do
            | Some n -> do
                put-state n
                n
            end
            | None -> 0
        end
    end))
    (v, st) = await s f2
    _ = await s f1
    v == 99 and st == 99
end)

; 3. Pure closed HOF preservation in BOTH orders without leaking `State-Get`/`State-Put`.
check-wrap :: () -> (Int, (Int, Int)) can ()
check-wrap = () -> do
    wrap = f -> (x -> f x, x -> f x)
    pure-inc :: Int -> Int can ()
    pure-inc = x -> x + 1
    (f1, f2) = wrap pure-inc
    b = run-state 0 (-> f2 2)
    a = f1 1
    (a, b)
end

; 4. Curried mixed pure + effectful HOF still widens cleanly.
effect Ping
both = f g -> do
    f ()
    g ()
end
p :: () -> () can ()
p = -> ()
mix-ok = handle do
    both p (-> Ping ())
    true
end with k do
    | Ping () -> k.resume ()
end

; 5. Pre-existing `mut cell` escaping through callee MUST NOT spuriously close `cell`'s effect tail.
cell-ok = handle do
    mut cell = None
    _ = ((g -> do
        cell := Some g
        g ()
    end) p)
    cell := Some (-> Ping ())
    match cell do
        | Some h -> h ()
        | None -> ()
    end
    true
end with k do
    | Ping () -> k.resume ()
end

; 6. Audit MEDIUM-3: `if`, `match`, list literals, and unannotated `mut` bindings
;    covariantly join closed-pure and effectful HOF results in both orders.
effect Ask
pure-inc-m :: Int -> Int can ()
pure-inc-m = x -> x + 1
choose-if = flag -> if flag do map pure-inc-m else map (x -> x + Ask ()) end
choose-match = flag -> match flag do
    | true -> map pure-inc-m
    | false -> map (x -> x + Ask ())
end
mappers-list = [map pure-inc-m, map (x -> x + Ask ())]
run-mut-widen = -> do
    mut m = map pure-inc-m
    m := map (x -> x + Ask ())
    a = m [1, 2]
    m := map pure-inc-m
    b = m [3]
    (a, b)
end
join-ok = handle do
    r1 = choose-if true [1, 2]
    r2 = choose-if false [1, 2]
    r3 = choose-match false [1, 2]
    r4 = map (f -> f [1]) mappers-list
    (r5, r6) = run-mut-widen ()
    r1 == [2, 3] and r2 == [11, 12] and r3 == [11, 12] and r4 == [[2], [11]] and r5 == [11, 12] and r6 == [4]
end with k do
    | Ask () -> k.resume 10
end

; 7. Audit R2-MEDIUM-2: joining closed `<Ask>` with open `<Ping-Val | v2>` inside
;    `handle Ask` MUST NOT mutate `v2` or pollute `g` outside the handler.
effect Ping-Val
ask-closed :: Int -> Int can (Ask)
ask-closed = x -> x + Ask ()
r2-no-pollute :: () -> ((Int, Int, Int), (Int, Int)) can ()
r2-no-pollute = -> handle do
    g-local = x -> x + Ping-Val ()
    _ = handle do
        chosen = if true do ask-closed else g-local end
        chosen 10
    end with k do
        | Ask () -> k.resume 5
    end
    r-local = g-local 1
    r-param = ((g -> do
        _ = g 0
        _ = handle do
            chosen = if true do ask-closed else g end
            chosen 10
        end with k do
            | Ask () -> k.resume 5
        end
        g 1
    end) (x -> x + Ping-Val ()))
    r-param-direct = ((g -> do
        _ = handle do
            chosen = if true do ask-closed else g end
            chosen 10
        end with k do
            | Ask () -> k.resume 5
        end
        g 1
    end) (x -> x + Ping-Val ()))
    ; Audit R3-MEDIUM-1: `[ask-closed, g]` in list literals also joins without polluting `g`.
    r-list-open = ((g -> do
        _ = g 0
        _ = handle do
            xs = [ask-closed, g]
            match xs do
                | [f, .._] -> f 10
                | [] -> 0
            end
        end with k do
            | Ask () -> k.resume 5
        end
        g 1
    end) (x -> x + Ping-Val ()))
    r-list-direct = ((g -> do
        _ = handle do
            xs = [ask-closed, g]
            match xs do
                | [f, .._] -> f 10
                | [] -> 0
            end
        end with k do
            | Ask () -> k.resume 5
        end
        g 1
    end) (x -> x + Ping-Val ()))
    ((r-local, r-param, r-param-direct), (r-list-open, r-list-direct))
end with k do
    | Ping-Val () -> k.resume 2
end

; 8. Audit R2-MEDIUM-3: union-narrowed `if`, union `match`, and `restart` arms
;    all join closed-pure and effectful HOFs covariantly.
choose-u-if = (mode :: :pure | :ask) ->
    if mode == :pure do map pure-inc-m else map (x -> x + Ask ()) end
choose-u-match = (mode :: :pure | :ask) -> match mode do
    | :pure -> map pure-inc-m
    | :ask -> map (x -> x + Ask ())
end
choose-u-restart = -> do
    on-restart do
        | :fallback () -> map (x -> x + Ask ())
    end
    map pure-inc-m
end
r2-joins-ok = handle do
    a1 = choose-u-if :pure [1]
    a2 = choose-u-if :ask [1]
    b1 = choose-u-match :pure [2]
    b2 = choose-u-match :ask [2]
    c1 = choose-u-restart () [3]
    a1 == [2] and a2 == [11] and b1 == [3] and b2 == [12] and c1 == [4]
end with k do
    | Ask () -> k.resume 10
end

o1 == 30 and o2 == 6 and o3 and check-wrap () == (2, (3, 0)) and mix-ok and cell-ok and join-ok and r2-no-pollute () == ((3, 3, 3), (3, 3)) and r2-joins-ok
"#,
        )
        .expect("effect-row preservation regressions must pass");
    assert!(eff_ok);

    // Soundness guardrails for MEDIUM-3:
    // (a) Explicit `mut m :: List[Int] -> List[Int] can ()` still rejects effectful reassignment.
    assert!(
        Host::sandbox(500_000)
            .check_str(
                r#"
effect Ask
pure-inc :: Int -> Int can ()
pure-inc = x -> x + 1
mut m :: List[Int] -> List[Int] can () = map pure-inc
m := map (x -> x + Ask ())
"#
            )
            .is_err(),
        "explicit closed `mut` annotation must still reject effectful reassignment"
    );
    // (b) Unannotated `mut m` forced closed by a closed-pure consumer still rejects effectful reassignment.
    assert!(
        Host::sandbox(500_000)
            .check_str(
                r#"
effect Ask
pure-inc :: Int -> Int can ()
pure-inc = x -> x + 1
run-pure :: (() -> List[Int] can ()) -> List[Int]
run-pure = f -> f ()
mut m = map pure-inc
_ = run-pure (-> m [1, 2])
m := map (x -> x + Ask ())
"#
            )
            .is_err(),
        "mut cell already committed to closed pure cannot later accept effectful reassignment"
    );
    // (c) Zero implicit union widening on distinct base types in `if`.
    assert!(
        Host::sandbox(500_000)
            .check_str("f = b -> if b do 1 else \"a\" end")
            .is_err(),
        "if must never implicitly widen Int and String into a union"
    );

    // Seam #7 (`std.spec.matching` works WITHOUT `use std.pred`, AND diamond-dedupes with `std.pred`)
    let spec_alone: bool = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
use std.spec.{ matching, is-valid }
s-pred = matching :t/pos "positive" (n -> n > 0)
s-rx = matching :t/id "identifier" /^ <[a..z]>+ $/
s-set = matching :t/env "env" #{:dev, :prod}
is-valid s-pred 5 and not (is-valid s-pred (-1)) and is-valid s-rx "ok" and is-valid s-set :prod
"#,
        )
        .expect("std.spec.matching must work without importing std.pred");
    assert!(spec_alone);

    let spec_and_pred: bool = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
use std.pred.{ in-range }
use std.spec.{ matching, is-valid }
s = matching :t/port "port" (in-range 1 65535)
is-valid s 443 and (443 ~~ s)
"#,
        )
        .expect("importing both std.pred and std.spec must diamond-dedupe cleanly");
    assert!(spec_and_pred);
}

#[test]
fn wave7_seam_regressions_nominal_records_and_bytecode_replay_guardrails() {
    // Seam #6: `#[inject(nominal = "...")]` on plain non-opaque generic record,
    // while keeping sealed `opaque record` strictly sealed outside its module.
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Metric-Box")]
    struct MetricBox<T> {
        label: String,
        value: T,
    }

    let mut host = Host::sandbox(1_000_000).with_value(
        "box-in",
        MetricBox {
            label: "cpu".to_string(),
            value: 42i64,
        },
    );
    let out: (String, i64) = host
        .eval_str_as(
            r#"
record Metric-Box[a] = {
    label :: String,
    value :: a,
}
(box-in.label, box-in.value + 1)
"#,
        )
        .expect("nominal struct must unify with transparent record");
    assert_eq!(out, ("cpu".to_string(), 43));

    // Sealed `opaque record` MUST still reject field access outside its defining module.
    let sealed_err = Host::sandbox(1_000_000)
        .with_value(
            "secret-box",
            MetricBox {
                label: "secret".to_string(),
                value: 7i64,
            },
        )
        .check_str(
            r#"
vault = mod do
    @pub { Metric-Box }
    opaque record Metric-Box[a] = {
        label :: String,
        value :: a,
    }
end
use vault.{ Metric-Box }
secret-box.label
"#,
        )
        .expect_err("sealed opaque record must remain sealed against field access");
    assert!(
        sealed_err.to_string().contains("sealed opaque record"),
        "expected sealed opaque record error, got: {}",
        sealed_err
    );

    // Non-opaque `record ... where ...` and `type ... where ...` MUST NEVER unseal
    // into bare structural records or base types (preserving Wave 2 C2 anti-bypass).
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Positive-Val")]
    struct PositiveVal {
        val: i64,
    }
    let contract_bypass_err = Host::sandbox(1_000_000)
        .with_fn("accept-positive", |p: PositiveVal| Ok(p.val))
        .check_str(
            r#"
record Positive-Val = { val :: Int } where r -> r.val > 0
record Fake-Pos = { val :: Int }
accept-positive (Fake-Pos { val = -999 })
"#,
        )
        .expect_err("same-shape Fake-Pos must NOT bypass `record ... where ...` contract");
    assert!(
        contract_bypass_err.to_string().contains("cannot unify")
            || contract_bypass_err.to_string().contains("Mismatch"),
        "expected nominal contract rejection, got: {}",
        contract_bypass_err
    );

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Valid-Port")]
    struct ValidPort(i64);
    let type_contract_err = Host::sandbox(1_000_000)
        .with_fn("accept-port", |p: ValidPort| Ok(p.0))
        .check_str(
            r#"
type Valid-Port = Int where p -> p >= 1 and p <= 65535
accept-port -1
"#,
        )
        .expect_err("bare Int must NOT bypass non-opaque `type ... where ...` contract");
    assert!(
        type_contract_err.to_string().contains("cannot unify")
            || type_contract_err.to_string().contains("Mismatch"),
        "expected type contract rejection, got: {}",
        type_contract_err
    );

    // Audit HIGH-1: transparent aliases and records wrapping a `where`-contracted
    // type or record MUST NEVER unseal and bypass the underlying contract.
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Safe-Port")]
    struct SafePort(i64);
    assert!(
        Host::sandbox(1_000_000)
            .with_fn("accept-safe-port", |p: SafePort| Ok(p.0))
            .check_str(
                r#"
type Valid-Port = Int where p -> p >= 1 and p <= 65535
type Safe-Port = Valid-Port
accept-safe-port -1
"#,
            )
            .is_err(),
        "HIGH-1: transparent alias over `type ... where ...` must NOT bypass contract"
    );

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Safe-Pos")]
    struct SafePos {
        val: i64,
    }
    assert!(
        Host::sandbox(1_000_000)
            .with_fn("accept-safe-pos", |p: SafePos| Ok(p.val))
            .check_str(
                r#"
record Positive-Val = { val :: Int } where r -> r.val > 0
type Safe-Pos = Positive-Val
record Fake-Pos = { val :: Int }
accept-safe-pos (Fake-Pos { val = -999 })
"#,
            )
            .is_err(),
        "HIGH-1: transparent alias over `record ... where ...` must NOT bypass contract"
    );

    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Server-Cfg")]
    struct ServerCfg {
        port: i64,
    }
    assert!(
        Host::sandbox(1_000_000)
            .with_fn("accept-srv-cfg", |c: ServerCfg| Ok(c.port))
            .check_str(
                r#"
type Valid-Port = Int where p -> p >= 1 and p <= 65535
record Server-Cfg = { port :: Valid-Port }
record Fake-Cfg = { port :: Int }
accept-srv-cfg (Fake-Cfg { port = -1 })
"#,
            )
            .is_err(),
        "HIGH-1: transparent record wrapping a `where`-contracted field must NOT bypass contract"
    );

    // Audit MEDIUM-5: transparent record/alias containing a union unseals cleanly
    // in lockstep with `is_unsealed_bidirectional_opaque` for Rust FFI nominal types.
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    #[inject(nominal = "Mode-Cfg")]
    struct ModeCfg {
        mode: Data,
    }
    let mode_ok: i64 = Host::sandbox(1_000_000)
        .with_fn("read-mode", |c: ModeCfg| match c.mode {
            Data::Integer(n) => Ok(n),
            _ => Ok(-1),
        })
        .eval_str_as(
            r#"
record Mode-Cfg = { mode :: Int | String }
read-mode (Mode-Cfg { mode = 42 })
"#,
        )
        .expect("MEDIUM-5: transparent record with union field must typecheck bidirectionally");
    assert_eq!(mode_ok, 42);

    // Seam #4: `run_bytecode_recorded` and `replay_bytecode` enforce `expected_globals`
    // and prelude security checks (never bypassing `validate_bytecode`).
    let compile_host = Host::sandbox(1_000_000)
        .with_value("x", 10i64)
        .with_fixed_clock(1_700_000_000_000, 7);
    let bc = compile_host
        .compile_bytecode(Source::source("use std.os.{ clock-monotonic }\nx + clock-monotonic ()"))
        .unwrap();

    let mut wrong_globals_host = Host::sandbox(1_000_000).with_fixed_clock(1_700_000_000_000, 7);
    let gm_err = wrong_globals_host
        .run_bytecode_recorded(bc.clone())
        .expect_err("run_bytecode_recorded must enforce expected_globals");
    assert!(matches!(gm_err, HostError::GlobalMismatch(_)));

    let mut good_host = Host::sandbox(1_000_000)
        .with_value("x", 10i64)
        .with_fixed_clock(1_700_000_000_000, 7);
    let (val, trace): (i64, _) = good_host.run_bytecode_recorded_as(bc.clone()).unwrap();
    assert_eq!(val, 17);

    let wrong_replay_host = Host::sandbox(1_000_000);
    let replay_gm = wrong_replay_host
        .replay_bytecode(bc.clone(), &trace)
        .expect_err("replay_bytecode must enforce expected_globals");
    assert!(matches!(replay_gm, HostError::GlobalMismatch(_)));

    let replay_ok: i64 = Host::sandbox(1_000_000)
        .with_value("x", 10i64)
        .replay_bytecode_as(bc, &trace)
        .unwrap();
    assert_eq!(replay_ok, 17);

    // Audit HIGH-2: no-prelude host MUST reject `call_fn` / `call_fn_recorded` /
    // `replay_call_fn` on closures containing reserved built-in `std.*` EffectIds
    // (including when hidden inside a captured closure or argument).
    let std_fn = Host::sandbox(1_000_000)
        .eval_str("use std.os.{ clock-monotonic }\n_ -> clock-monotonic ()")
        .expect("build std.os closure");
    let mut no_prelude_host = Host::sandbox(1_000_000)
        .with_prelude(false)
        .with_fixed_clock(1_700_000_000_000, 99);
    let sec_err1 = no_prelude_host
        .call_fn(&std_fn, Data::Unit)
        .expect_err("HIGH-2: call_fn on no-prelude host must reject std.* closure");
    assert!(sec_err1.to_string().contains("reserved built-in std.* EffectIds"));
    let sec_err2 = no_prelude_host
        .call_fn_recorded(&std_fn, Data::Unit)
        .expect_err("HIGH-2: call_fn_recorded on no-prelude host must reject std.* closure");
    assert!(sec_err2.to_string().contains("reserved built-in std.* EffectIds"));
    let sec_err3 = no_prelude_host
        .replay_call_fn(&std_fn, Data::Unit, &trace)
        .expect_err("HIGH-2: replay_call_fn on no-prelude host must reject std.* closure");
    assert!(sec_err3.to_string().contains("reserved built-in std.* EffectIds"));
    let id_fn = Host::sandbox(1_000_000)
        .with_prelude(false)
        .eval_str("f -> f ()")
        .expect("build plain no-prelude closure");
    let sec_err4 = no_prelude_host
        .call_fn(&id_fn, std_fn.clone())
        .expect_err("HIGH-2: no-prelude host must reject std.* closure passed in arg");
    assert!(sec_err4.to_string().contains("reserved built-in std.* EffectIds"));

    // Audit R2-MEDIUM-1:
    // (a) 25-level pure diamond tuple DAG MUST NOT trip `MAX_SCAN_NODES` (O(N) DAG memoization).
    let mut dag = Data::Integer(1);
    for _ in 0..25 {
        dag = Data::tuple(vec![dag.clone(), dag]);
    }
    let const_fn = Host::sandbox(1_000_000)
        .with_prelude(false)
        .eval_str("_ -> 42")
        .expect("build no-prelude const fn");
    let dag_res: i64 = no_prelude_host
        .call_fn_as(&const_fn, dag)
        .expect("R2-MEDIUM-1: pure diamond DAG must not trigger bogus Security error");
    assert_eq!(dag_res, 42);

    // (b) `build_fiber` MUST reject reserved `std.*` closures passed via `with_value` globals
    //     when prelude is disabled.
    let mut no_prelude_global_host = Host::sandbox(1_000_000)
        .with_prelude(false)
        .with_value("smuggled", std_fn)
        .with_fixed_clock(1_700_000_000_000, 99);
    let sec_err5 = no_prelude_global_host
        .eval_str("smuggled ()")
        .expect_err("R2-MEDIUM-1: no-prelude host must reject std.* closure in host globals");
    assert!(sec_err5.to_string().contains("reserved built-in std.* EffectIds"));

    // Audit MEDIUM-1: `replay_call_method` freezes mutable closure upvalues so
    // repeated replays against a pristine module snapshot are strictly idempotent
    // and never mutate live caller state.
    #[derive(DeriveInject, Debug, Clone, PartialEq)]
    struct EmitCount(i64);
    impl EffectType for EmitCount {
        const NAME: &'static str = "Emit-Count";
    }
    let stateful_src = r#"
effect Emit-Count
mut n = 0
mod do
    @pub { tick, peek }
    tick = () -> do
        n := n + 1
        Emit-Count n
    end
    peek = () -> n
end
"#;
    let mut live_host = Host::sandbox(1_000_000)
        .on_effect::<EmitCount, i64, _>(|EmitCount(v)| Ok(v * 10));
    let live_mod = live_host.eval_str(stateful_src).expect("load live stateful mod");
    let (live_val, call_trace): (i64, _) = live_host
        .call_method_recorded_as(&live_mod, "tick", ())
        .expect("record stateful tick");
    assert_eq!(live_val, 10);

    let mut snap_host = Host::sandbox(1_000_000);
    let pristine_mod = snap_host
        .eval_str(stateful_src)
        .expect("load pristine snapshot mod");
    let offline = Host::sandbox(1_000_000);
    let r1: i64 = offline
        .replay_call_method_as(&pristine_mod, "tick", (), &call_trace)
        .expect("first replay_call_method must succeed");
    let r2: i64 = offline
        .replay_call_method_as(&pristine_mod, "tick", (), &call_trace)
        .expect("second replay_call_method must remain idempotent");
    assert_eq!((r1, r2), (10, 10));
    let live_n_after: i64 = snap_host
        .call_method_as(&pristine_mod, "peek", ())
        .expect("peek pristine snapshot");
    assert_eq!(
        live_n_after, 0,
        "MEDIUM-1: replay_call_method must NOT mutate live upvalue cells in pristine snapshot"
    );
}
