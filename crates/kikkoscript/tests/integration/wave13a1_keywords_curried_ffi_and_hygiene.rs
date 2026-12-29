//! Integration tests for bare dotted keywords, dynamic keyword constructors,
//! `std.map.qualify-keys`, polymorphic curried `Host::with_fn` / `HostModule::with_fn`,
//! `std.par.{map, filter, flat-map}`, and symmetric `str-*index-of*` metering.

use kikkoscript::{
    common::{Data, HostFnHandle, HostReturn},
    compile_with_prelude_checked,
    host::{Host, HostError, HostModule},
    inspect::highlight_kk_html,
    Effect, Inject, Source,
};

#[derive(Debug, Clone, PartialEq, Inject)]
struct ServiceEndpoint {
    host: String,
    port: i64,
}

#[derive(Debug, Clone, PartialEq, Inject)]
enum RouteAction {
    Forward(String),
    Reject { code: i64, reason: String },
}

#[derive(Debug, Effect)]
#[effect(name = "Inspect-Fn")]
struct InspectFn(Data);

#[test]
fn bare_dotted_keywords_and_namespaced_map_guards() {
    let ok: bool = Host::new()
        .eval_str_as(
            r##"
cfg = { :net.tls 443, :net.http 80 }
ns-cfg = #:net.tls{ :verify "strict", :_/raw "ok" }

classify :: (:net.tls | :net.http) -> Int
classify = match do
    | :net.tls  -> 443
    | :net.http -> 80
end

assert-eq (is-keyword :net.tls) true
assert-eq (keyword-ns :net.tls) None
assert-eq (keyword-name :net.tls) "net.tls"
assert-eq (keyword-ns :a.b.c) None
assert-eq (keyword-name :a.b.c) "a.b.c"
assert-eq (keyword-ns :net.tls/verify) (Some "net.tls")
assert-eq (keyword-name :net.tls/verify) "verify"
assert-eq (:net.tls cfg) (Some 443)
assert-eq (:net.tls/verify ns-cfg) (Some "strict")
assert-eq (:raw ns-cfg) (Some "ok")
assert-eq (classify :net.tls, classify :net.http) (443, 80)

;; `.ii` parser, serializer, and formatter round-trip for bare dotted keywords
;; and dotted namespaced map shorthands.
parsed-kw = ok-unwrap (std.ii.parse ":net.tls")
assert-eq (std.ii.as-keyword parsed-kw) (Some :net.tls)
assert-eq (std.ii.stringify parsed-kw) ":net.tls"
assert-eq (ok-unwrap (std.ii.format ":net.tls")) ":net.tls\n"

parsed-map = ok-unwrap (std.ii.parse "#:net.tls{ :verify true, :_/raw 1 }")
assert-eq (std.ii.get-keyword :net.tls/verify parsed-map |?> std.ii.as-bool) (Some true)
assert-eq (std.ii.get-keyword :raw parsed-map |?> std.ii.as-int) (Some 1)
assert-eq (ok-unwrap (std.ii.format "{ :net.tls 1 }")) "{ :net.tls 1 }\n"

;; Unqualified dotted keys remain rejected inside `#:ns{ ... }` in `.ii`.
assert-eq (is-err (std.ii.parse "#:db{ :a.b 1 }")) true
true
"##,
        )
        .expect("bare dotted keywords and .ii interop must succeed");
    assert!(ok);

    // Unqualified dotted keys inside `#:ns{ ... }` must fail at parse time in `.kk`.
    let kk_err = compile_with_prelude_checked(Source::source("x = #:db{ :a.b 1 }\nx"))
        .expect_err("unqualified dotted key inside #:db{ :a.b 1 } must be rejected in .kk");
    assert!(
        kk_err.to_string().contains("dotted")
            || kk_err.to_string().contains("keyword")
            || kk_err.to_string().contains("namespace"),
        "expected namespaced-map dotted-key diagnostic, got: {}",
        kk_err
    );

    // Highlighter parity: `:net.tls`, `:net.tls/verify`, and `#:net.tls{ :verify true }`
    // render as complete keyword/ns-map spans without splitting at `.`.
    let html = highlight_kk_html("m = #:net.tls{ :verify :net.tls }\nk = :net.tls/verify\n");
    assert!(
        html.contains(">:net.tls</span>"),
        "expected intact :net.tls span in highlighted HTML, got: {}",
        html
    );
    assert!(
        html.contains(">:net.tls/verify</span>"),
        "expected intact :net.tls/verify span in highlighted HTML, got: {}",
        html
    );
    assert!(
        html.contains(">#:net.tls</span>"),
        "expected intact #:net.tls span in highlighted HTML, got: {}",
        html
    );
}

#[test]
fn keyword_from_keyword_qualify_and_std_map_qualify_keys() {
    let ok: bool = Host::new()
        .eval_str_as(
            r#"
;; 1. `keyword-from` is the exact inverse of `(keyword-ns, keyword-name)`.
samples = [:host, :net.tls, :db/host, :net.tls/verify, :a1-b2.c3/d4-e5, :HTTP/get]
round-tripped = samples |> map (kw -> keyword-from (keyword-ns kw) (keyword-name kw))
assert-eq round-tripped (samples |> map Ok)

;; 2. `keyword-from` rejects invalid namespaces and local names.
bad-from = [
    keyword-from None "",
    keyword-from None ":a",
    keyword-from None "a..b",
    keyword-from None ".a",
    keyword-from None "a.",
    keyword-from None "-a",
    keyword-from None "a-",
    keyword-from None "a--b",
    keyword-from None "a/b",
    keyword-from None "1abc",
    keyword-from None "a b",
    keyword-from (Some "db") "a.b",
    keyword-from (Some "db") "a/b",
    keyword-from (Some "") "host",
    keyword-from (Some "a..b") "host",
    keyword-from (Some "a/b") "host",
    keyword-from (Some "1db") "host",
    keyword-from (Some "db-") "host",
    keyword-from (Some "db--1") "host",
]
assert-eq (all is-err bad-from) true

;; 3. `keyword-qualify` composes unqualified prefixes cleanly and fails closed on invalid inputs.
assert-eq (keyword-qualify :a :b) (Ok :a/b)
assert-eq (keyword-qualify :a.b :c) (Ok :a.b/c)
assert-eq (keyword-qualify :a :other/host) (Ok :a.other/host)
assert-eq (keyword-qualify :a.b :other.sub/host) (Ok :a.b.other.sub/host)
assert-eq (is-err (keyword-qualify :a/b :c)) true
assert-eq (is-err (keyword-qualify :a :b.c)) true
assert-eq (is-err (keyword-qualify :a.b :c.d)) true

;; 4. `std.map.qualify-keys` validates prefix even on empty maps, supports partial application,
;;    and fails closed if any key is a bare dotted keyword.
assert-eq (std.map.qualify-keys :net.tls {}) (Ok {})
assert-eq (is-err (std.map.qualify-keys :net/tls {})) true
assert-eq
    (std.map.qualify-keys :net.tls { :verify "strict", :cipher/suite "aes" })
    (Ok { :net.tls/verify "strict", :net.tls.cipher/suite "aes" })
assert-eq (is-err (std.map.qualify-keys :net.tls { :a.b 1 })) true

batch = [{ :host "a" }, { :sub/port "443" }] |> map (std.map.qualify-keys :db)
assert-eq batch [Ok { :db/host "a" }, Ok { :db.sub/port "443" }]
true
"#,
        )
        .expect("keyword-from, keyword-qualify, and std.map.qualify-keys must pass");
    assert!(ok);

    // Budget enforcement: `keyword-from` refuses oversized allocations under a tight memory budget.
    let big = "a".repeat(32 * 1024);
    let mem_err = Host::sandbox(200_000)
        .with_memory_budget(4 * 1024)
        .with_value("big", big)
        .eval_str("keyword-from (Some big) \"x\"")
        .expect_err("keyword-from exceeding memory budget must fail cleanly");
    assert!(
        matches!(mem_err, HostError::Runtime(ref t) if t.kind() == "Resource"),
        "expected Resource budget error, got: {:?}",
        mem_err
    );
}

#[test]
fn polymorphic_curried_host_fn_arity_0_to_6_and_host_return() {
    let math_mod = HostModule::new("mathx")
        // 0-arg infallible & fallible
        .with_fn("seven", || 7_i64)
        .with_fn("nine-ok", || -> Result<i64, String> { Ok(9) })
        // 1-arg infallible & fallible
        .with_fn("inc", |x: i64| x + 1)
        .with_fn("checked-div10", |x: i64| -> Result<i64, String> {
            if x == 0 {
                Err("zero".to_string())
            } else {
                Ok(10 / x)
            }
        })
        // 2-arg non-commutative (verifies left-to-right arg order)
        .with_fn("sub2", |a: i64, b: i64| a - b)
        // 3-arg fallible
        .with_fn("fmt3", |a: String, b: String, c: i64| -> Result<String, String> {
            Ok(format!("{}:{}:{}", a, b, c))
        })
        // 4-arg infallible
        .with_fn("sum4", |a: i64, b: i64, c: i64, d: i64| {
            a * 1000 + b * 100 + c * 10 + d
        })
        // 6-arg infallible
        .with_fn(
            "pack6",
            |a: i64, b: i64, c: i64, d: i64, e: i64, f: i64| {
                a * 100_000 + b * 10_000 + c * 1_000 + d * 100 + e * 10 + f
            },
        )
        // Derived `#[derive(Inject)]` infallible returns via auto-generated `HostReturn`
        .with_fn("mk-endpoint", |host: String, port: i64| ServiceEndpoint {
            host,
            port,
        })
        .with_fn("route", |ok: bool, dst: String| -> RouteAction {
            if ok {
                RouteAction::Forward(dst)
            } else {
                RouteAction::Reject {
                    code: 403,
                    reason: dst,
                }
            }
        });

    let mut host = Host::sandbox(200_000)
        .with_module(math_mod)
        .with_fn("top-zero", || 42_i64)
        .with_fn("top-sub", |a: i64, b: i64| a - b)
        .with_fn("top-tri", |a: i64, b: i64, c: i64| -> Result<i64, String> {
            Ok(a * 100 + b * 10 + c)
        })
        // Over-application: 2-arg HostFn returning another HostFn.
        .with_fn("make-offset-adder", |a: i64, b: i64| -> Data {
            let base = a + b;
            Data::host_fn("add-offset", move |arg| match arg {
                Data::Integer(x) => Ok(Data::Integer(base + x)),
                other => Err(format!("expected Int, got {:?}", other)),
            })
        });

    // Verify derived types satisfy `HostReturn` statically.
    fn assert_host_return<T: HostReturn>() {}
    assert_host_return::<ServiceEndpoint>();
    assert_host_return::<RouteAction>();

    let ok: bool = host
        .eval_str_as(
            r#"
assert-eq (top-zero (), mathx.seven (), mathx.nine-ok ()) (42, 7, 9)
assert-eq (mathx.inc 41, mathx.checked-div10 2) (42, 5)

;; Saturated vs partially applied non-commutative calls
assert-eq (top-sub 10 3, (top-sub 10) 3, mathx.sub2 20 5) (7, 7, 15)
assert-eq ([1, 2, 3] |> map (mathx.sub2 10)) [9, 8, 7]

;; 3-arg saturated, 1-by-1 partial, 2+1 partial, and pipeline composition
f1 = mathx.fmt3 "svc"
f2 = f1 "api"
assert-eq (mathx.fmt3 "svc" "api" 80, f2 80, (mathx.fmt3 "svc" "api") 80) ("svc:api:80", "svc:api:80", "svc:api:80")
assert-eq ([80, 443] |> map (mathx.fmt3 "web" "tls")) ["web:tls:80", "web:tls:443"]
assert-eq (top-tri 1 2 3, ((top-tri 1) 2) 3, (top-tri 1 2) 3) (123, 123, 123)

;; 4-arg and 6-arg curried calls
assert-eq (mathx.sum4 1 2 3 4, ((mathx.sum4 1 2) 3) 4) (1234, 1234)
assert-eq (mathx.pack6 1 2 3 4 5 6, (((mathx.pack6 1 2) 3 4) 5) 6) (123456, 123456)

;; Over-application across returned callable
assert-eq (make-offset-adder 10 20 5) 35
assert-eq ((make-offset-adder 10) 20 5) 35

;; Infallible derived struct return accessed in KikkoScript
ep = mathx.mk-endpoint "db.internal" 5432
assert-eq (ep.host, ep.port) ("db.internal", 5432)
true
"#,
        )
        .expect("polymorphic curried HostFn calls must succeed");
    assert!(ok);

    // Infallible derived struct & enum returns round-trip cleanly back to Rust.
    let ep: ServiceEndpoint = host
        .eval_str_as("mathx.mk-endpoint \"api.internal\" 8443")
        .expect("derived struct return must round-trip");
    assert_eq!(
        ep,
        ServiceEndpoint {
            host: "api.internal".to_string(),
            port: 8443,
        }
    );
    let r1: RouteAction = host
        .eval_str_as("mathx.route true \"backend\"")
        .expect("derived enum Forward return must round-trip");
    assert_eq!(r1, RouteAction::Forward("backend".to_string()));
    let r2: RouteAction = host
        .eval_str_as("mathx.route false \"denied\"")
        .expect("derived enum Reject return must round-trip");
    assert_eq!(
        r2,
        RouteAction::Reject {
            code: 403,
            reason: "denied".to_string(),
        }
    );

    // Fallible curried callback error propagation.
    let err = host
        .eval_str("mathx.checked-div10 0")
        .expect_err("fallible HostFn returning Err must surface HostFn runtime error");
    assert!(
        err.to_string().contains("zero"),
        "expected HostFn error containing `zero`, got: {}",
        err
    );
}

#[test]
fn curried_host_fn_memory_par_replay_and_drop_safety() {
    // 1. Pure partially applied curried HostFn works in `std.par.map`.
    let par_ok: Vec<i64> = Host::sandbox(200_000)
        .with_par()
        .with_fn("add2", |a: i64, b: i64| a + b)
        .eval_str_as("[1, 2, 3] |> std.par.map (add2 10)")
        .expect("pure partially applied HostFn must work inside std.par.map");
    assert_eq!(par_ok, vec![11, 12, 13]);

    // 2. Impure partially applied curried HostFn is rejected by `std.par.map`.
    let impure_err = Host::sandbox(200_000)
        .with_par()
        .with_impure_fn("impure-add2", |a: i64, b: i64| a + b)
        .eval_str("[1, 2, 3] |> std.par.map (impure-add2 10)")
        .expect_err("impure partially applied HostFn must be rejected in std.par.map");
    assert!(
        impure_err.to_string().contains("Concurrency") || impure_err.to_string().contains("parallel"),
        "expected parallel rejection for impure curried HostFn, got: {}",
        impure_err
    );

    // 3. Smuggling a `mut`-capturing closure inside a pure 2-arg HostFn's captured args
    //    must be rejected by `std.par.map`.
    let mut_smuggle_err = Host::sandbox(200_000)
        .with_par()
        .with_fn("pair-with", |_captured: Data, x: i64| x + 1)
        .eval_str(
            r#"
mut c = 0
bump = _ -> do
    c := c + 1
    c
end
smuggled = pair-with bump
[1, 2, 3] |> std.par.map smuggled
"#,
        )
        .expect_err("smuggling mut closure inside pure curried HostFn must fail in std.par.map");
    assert!(
        mut_smuggle_err.to_string().contains("Concurrency")
            || mut_smuggle_err.to_string().contains("parallel"),
        "expected parallel rejection for mut-smuggling curried HostFn, got: {}",
        mut_smuggle_err
    );

    // 4. Smuggling an impure HostFn inside a pure 2-arg HostFn's captured args
    //    must be rejected by `std.par.map`.
    let impure_smuggle_err = Host::sandbox(200_000)
        .with_par()
        .with_fn("pair-with", |_captured: Data, x: i64| x + 1)
        .with_impure_fn("impure-id", |x: i64| x)
        .eval_str(
            r#"
smuggled = pair-with impure-id
[1, 2, 3] |> std.par.map smuggled
"#,
        )
        .expect_err("smuggling impure HostFn inside pure curried HostFn must fail in std.par.map");
    assert!(
        impure_smuggle_err.to_string().contains("Concurrency")
            || impure_smuggle_err.to_string().contains("parallel"),
        "expected parallel rejection for impure-smuggling curried HostFn, got: {}",
        impure_smuggle_err
    );

    // 5. Smuggling a live continuation `k.resume` inside a pure 2-arg HostFn's captured args
    //    must be rejected by `std.par.map`.
    let cont_smuggle_err = Host::sandbox(200_000)
        .with_par()
        .with_fn("pair-with", |_captured: Data, x: i64| x + 1)
        .eval_str(
            r#"
effect Ping
handle do
    Ping ()
end with k do
    | Ping _ -> do
        smuggled = pair-with k.resume
        std.par.map smuggled [1, 2]
    end
end
"#,
        )
        .expect_err("smuggling continuation inside pure curried HostFn must fail in std.par.map");
    assert!(
        cont_smuggle_err.to_string().contains("Concurrency")
            || cont_smuggle_err.to_string().contains("parallel"),
        "expected parallel rejection for continuation-smuggling curried HostFn, got: {}",
        cont_smuggle_err
    );

    // 6. Memory budget accounts for captured args inside returned partially applied HostFn.
    let big_partial = Host::new()
        .with_fn("hold2", |s: String, _x: i64| s.len() as i64)
        .with_value("big", "A".repeat(128 * 1024))
        .eval_str("hold2 big")
        .expect("build partial HostFn capturing 128 KiB");
    let big_clone = big_partial.clone();
    let mem_err = Host::sandbox(100_000)
        .with_memory_budget(64 * 1024)
        .with_raw_fn("get-big-partial", move |_| Ok(big_clone.clone()))
        .eval_str("get-big-partial ()")
        .expect_err("returning curried HostFn capturing 128 KiB must exceed 64 KiB budget");
    assert!(
        matches!(mem_err, HostError::Runtime(ref t) if t.kind() == "Resource"),
        "expected Resource budget error, got: {:?}",
        mem_err
    );

    // 7. EffectTrace record + replay: matching captured args replay cleanly; differing
    //    captured args or differing remaining arities are caught as replay divergence.
    let src_a = r#"
effect Inspect-Fn
Inspect-Fn (add3 10 20)
"#;
    let src_b_diff_arg = r#"
effect Inspect-Fn
Inspect-Fn (add3 10 99)
"#;
    let src_c_diff_arity = r#"
effect Inspect-Fn
Inspect-Fn (add3 10)
"#;

    let mut rec_host = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .on_effect::<InspectFn, i64, _>(|InspectFn(_)| Ok(777));
    let (val, trace) = rec_host
        .eval_str_recorded(src_a)
        .expect("recording effect with partially applied HostFn must succeed");
    assert_eq!(val, Data::Integer(777));

    let replayed = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .replay_str(src_a, &trace)
        .expect("replaying identical partially applied HostFn must succeed");
    assert_eq!(replayed, Data::Integer(777));

    let div_arg = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .replay_str(src_b_diff_arg, &trace)
        .expect_err("differing captured arg inside HostFn must trigger replay divergence");
    assert!(
        div_arg.to_string().contains("Replay") || div_arg.to_string().contains("diverg"),
        "expected replay divergence on differing captured arg, got: {}",
        div_arg
    );

    let div_arity = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .replay_str(src_c_diff_arity, &trace)
        .expect_err("differing remaining arity on HostFn must trigger replay divergence");
    assert!(
        div_arity.to_string().contains("Replay") || div_arity.to_string().contains("diverg"),
        "expected replay divergence on differing remaining arity, got: {}",
        div_arity
    );

    // 8. Iterative Drop safety: 5,000-deep nested chain of partially applied HostFnHandles
    //    drops cleanly without exhausting the call stack.
    let mut cur = Data::Integer(0);
    for _ in 0..5_000 {
        let base = HostFnHandle::new_curried("nest", 2, true, |args| Ok(args[0].clone()));
        cur = base.invoke(cur).expect("partial application succeeds");
    }
    drop(cur);
}

#[test]
fn curried_host_fn_secret_bytes_redaction_and_clean_replay() {
    #[derive(Debug, Effect)]
    #[effect(name = "Inspect-Pair")]
    struct InspectPair(Data);

    // 1. A curried HostFn partially applied to `SecretBytes` is redacted in
    //    `EffectTrace` (`event.redacted == true`), never leaking secret bytes,
    //    both directly and nested inside containers.
    let secret_src = r#"
effect Inspect-Fn
effect Inspect-Pair
sec = secret-from-str "hostfn-curried-secret-token-9988"
h-secret = hold-secret sec
h-clean = add3 10 20
_ = Inspect-Fn h-secret
_ = Inspect-Pair (h-clean, h-secret)
_ = Inspect-Fn h-clean
true
"#;
    let mut rec_host = Host::sandbox(200_000)
        .with_fn("hold-secret", |_s: Data, x: i64| x + 1)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .on_effect::<InspectFn, i64, _>(|InspectFn(_)| Ok(1))
        .on_effect::<InspectPair, i64, _>(|InspectPair(_)| Ok(2));

    let (val, trace) = rec_host
        .eval_str_recorded(secret_src)
        .expect("recording curried HostFn with and without SecretBytes must succeed");
    assert_eq!(val, Data::Boolean(true));
    assert_eq!(trace.events.len(), 3);

    // Event 0: direct secret-capturing HostFn -> redacted to `"<redacted>"`.
    assert!(
        trace.events[0].redacted,
        "curried HostFn capturing SecretBytes must be marked redacted"
    );
    assert_eq!(trace.events[0].payload, Data::string("<redacted>"));

    // Event 1: tuple `(clean_hf, secret_hf)` -> clean kept, secret redacted.
    assert!(
        trace.events[1].redacted,
        "tuple containing secret-capturing curried HostFn must be marked redacted"
    );
    match &trace.events[1].payload {
        Data::Tuple(elems) => {
            assert_eq!(elems.len(), 2);
            assert!(
                matches!(&elems[0], Data::HostFn(hf) if hf.captured_args() == [Data::Integer(10), Data::Integer(20)]),
                "clean sibling HostFn must remain intact, got: {:?}",
                elems[0]
            );
            assert_eq!(elems[1], Data::string("<redacted>"));
        }
        other => panic!("expected 2-tuple payload, got: {:?}", other),
    }

    // Event 2: clean curried HostFn -> untouched (`redacted == false`).
    assert!(
        !trace.events[2].redacted,
        "clean curried HostFn must not be marked redacted"
    );
    assert!(
        matches!(&trace.events[2].payload, Data::HostFn(hf) if hf.captured_args() == [Data::Integer(10), Data::Integer(20)]),
        "clean curried HostFn must remain intact in EffectTrace, got: {:?}",
        trace.events[2].payload
    );

    // Ensure no trace event debug dump retains the secret bytes.
    let trace_dbg = format!("{:?}", trace.events);
    assert!(
        !trace_dbg.contains("hostfn-curried-secret-token-9988"),
        "EffectTrace must never retain secret bytes captured by a curried HostFn"
    );

    // 2. Clean curried HostFn remains cleanly replayable via `replay_str`.
    let clean_src = r#"
effect Inspect-Fn
Inspect-Fn (add3 4 5)
"#;
    let mut clean_host = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .on_effect::<InspectFn, i64, _>(|InspectFn(_)| Ok(42));
    let (clean_val, clean_trace) = clean_host
        .eval_str_recorded(clean_src)
        .expect("recording clean curried HostFn must succeed");
    assert_eq!(clean_val, Data::Integer(42));
    assert_eq!(clean_trace.events.len(), 1);
    assert!(!clean_trace.events[0].redacted);

    let replayed = Host::sandbox(200_000)
        .with_fn("add3", |a: i64, b: i64, c: i64| a + b + c)
        .replay_str(clean_src, &clean_trace)
        .expect("replaying clean curried HostFn must succeed");
    assert_eq!(replayed, Data::Integer(42));
}

#[test]
fn curried_host_fn_distinct_effect_row_vars_prevent_partial_app_effect_pollution() {
    use kikkoscript::{
        common::{EffectRow, RowVarId, Ty},
        host::IntoHostFn,
    };

    // 1. Static `IntoHostFn::fn_ty()` assigns distinct sequential `RowVarId`s
    //    to every curried arrow, and starts above any existing `RowVarId` in
    //    parameter or return types (such as `HostFnHandle`).
    fn collect_arrow_rows(mut ty: &Ty) -> Vec<RowVarId> {
        let mut out = Vec::new();
        while let Ty::Function { ret, effect, .. } = ty {
            if let EffectRow::Var(rv) = effect {
                out.push(*rv);
            }
            ty = ret;
        }
        out
    }

    fn add2_fn(a: i64, b: i64) -> i64 {
        a + b
    }
    fn add3_fn(a: i64, b: i64, c: i64) -> i64 {
        a + b + c
    }
    fn higher_order_fn(_f: HostFnHandle, _x: i64) -> HostFnHandle {
        HostFnHandle::new("id", Ok)
    }

    let ty2 = <fn(i64, i64) -> i64 as IntoHostFn<(i64, i64), i64>>::fn_ty();
    assert_eq!(collect_arrow_rows(&ty2), vec![RowVarId(0), RowVarId(1)]);
    let _ = add2_fn as fn(i64, i64) -> i64;

    let ty3 = <fn(i64, i64, i64) -> i64 as IntoHostFn<(i64, i64, i64), i64>>::fn_ty();
    assert_eq!(
        collect_arrow_rows(&ty3),
        vec![RowVarId(0), RowVarId(1), RowVarId(2)]
    );
    let _ = add3_fn as fn(i64, i64, i64) -> i64;

    // `HostFnHandle::ty()` uses `RowVarId(0)`, so the outer 2 curried arrows
    // must start at `RowVarId(1)` and `RowVarId(2)` (leaving the returned
    // `HostFnHandle`'s own arrow at `RowVarId(0)`).
    let ty_ho =
        <fn(HostFnHandle, i64) -> HostFnHandle as IntoHostFn<(HostFnHandle, i64), HostFnHandle>>::fn_ty();
    assert_eq!(
        collect_arrow_rows(&ty_ho),
        vec![RowVarId(1), RowVarId(2), RowVarId(0)]
    );
    let _ = higher_order_fn as fn(HostFnHandle, i64) -> HostFnHandle;

    // 2. End-to-end: partially applying a pure 2-arg HostFn `add 1` inside a
    //    `can Read-Env` function returns a pure `Int -> Int` closure (never
    //    polluted by `Read-Env`) that passes directly into `std.par.map`.
    let res: (Vec<i64>, Vec<i64>) = Host::sandbox(200_000)
        .with_par()
        .with_env_map(std::collections::BTreeMap::from([(
            "W13A1_TEST_KEY".to_string(),
            "ok".to_string(),
        )]))
        .with_fn("add", |a: i64, b: i64| a + b)
        .eval_str_as(
            r#"
use std.os.{ env }
use std.par.{ Par-Map }

make-adder :: () -> (Int -> Int) can Read-Env
make-adder = () -> do
    _ = env "W13A1_TEST_KEY"
    add 1
end

run-with-par :: () -> List[Int] can (Read-Env, Par-Map)
run-with-par = () -> do
    _ = env "W13A1_TEST_KEY"
    f = add 1
    std.par.map f [10, 20, 30]
end

pure-fn = make-adder ()
(std.par.map pure-fn [1, 2, 3], run-with-par ())
"#,
        )
        .expect("partially applied pure curried HostFn inside can Read-Env must stay pure");
    assert_eq!(res, (vec![2, 3, 4], vec![11, 21, 31]));
}

#[test]
fn std_par_canonical_names_and_effect_export_work() {
    let ok: bool = Host::sandbox(200_000)
        .with_par()
        .eval_str_as(
            r#"
use std.par.{ map as par-map, filter as par-filter, flat-map as par-flat-map, Par-Map }

xs = [1, 2, 3, 4, 5, 6]
assert-eq (std.par.map (x -> x * 10) xs) [10, 20, 30, 40, 50, 60]
assert-eq (std.par.filter (x -> x % 2 == 0) xs) [2, 4, 6]
assert-eq (std.par.flat-map (x -> [x, x * x]) [2, 3]) [2, 4, 3, 9]
assert-eq (par-map inc [1, 2, 3]) [2, 3, 4]
assert-eq (par-filter (x -> x > 2) [1, 2, 3, 4]) [3, 4]
assert-eq (par-flat-map (x -> [x, -x]) [1, 2]) [1, -1, 2, -2]

;; `Par-Map` can also be intercepted locally via `on-effect`.
mocked = do
    on-effect k do
        | Par-Map (f, items) -> k.resume (map f items)
    end
    std.par.map (x -> x + 100) [1, 2, 3]
end
assert-eq mocked [101, 102, 103]
true
"#,
        )
        .expect("std.par.{map, filter, flat-map, Par-Map} must work end-to-end");
    assert!(ok);
}

#[test]
fn str_index_of_symmetric_metering_and_results() {
    let ok: bool = Host::new()
        .eval_str_as(
            r#"
s = "a👨‍👩‍👧‍👦b👨‍👩‍👧‍👦c"
assert-eq (str-index-of "👨‍👩‍👧‍👦" s, str-index-of-from "👨‍👩‍👧‍👦" 0 s) (Some 1, Some 1)
assert-eq (str-index-of-from "👨‍👩‍👧‍👦" 2 s) (Some 3)
assert-eq (str-last-index-of "👨‍👩‍👧‍👦" s, str-last-index-of-from "👨‍👩‍👧‍👦" 4 s) (Some 3, Some 3)
assert-eq (str-last-index-of-from "👨‍👩‍👧‍👦" 2 s) (Some 1)

ascii = "kikkoscript-kikko"
assert-eq (str-index-of "kikko" ascii, str-index-of-from "kikko" 0 ascii) (Some 0, Some 0)
assert-eq (str-last-index-of "kikko" ascii, str-last-index-of-from "kikko" 16 ascii) (Some 12, Some 12)
assert-eq (str-index-of "zzz" ascii, str-last-index-of "zzz" ascii) (None, None)
true
"#,
        )
        .expect("str-*index-of* must return matching results");
    assert!(ok);

    // Symmetric metering: finding an immediate match at index 0 in a long non-ASCII
    // haystack must succeed under a small step budget for BOTH `str-index-of` and
    // `str-index-of-from` (no unconditional O(hay.len()) upfront debit on `str-index-of`).
    let long_unicode = format!("é{}", "β".repeat(40_000));
    for expr in [
        "str-index-of \"é\" hay",
        "str-index-of-from \"é\" 0 hay",
    ] {
        let res: Option<i64> = Host::sandbox(500)
            .with_prelude(false)
            .with_value("hay", long_unicode.clone())
            .eval_str_as(expr)
            .unwrap_or_else(|e| panic!("early match `{}` should succeed under 500 steps: {}", expr, e));
        assert_eq!(res, Some(0));
    }

    // Conversely, scanning the entire 40k-grapheme non-matching string must hit Budget
    // symmetrically across all 4 variants.
    for expr in [
        "str-index-of \"z\" hay",
        "str-index-of-from \"z\" 0 hay",
        "str-last-index-of \"z\" hay",
        "str-last-index-of-from \"z\" 40001 hay",
    ] {
        let err = Host::sandbox(500)
            .with_prelude(false)
            .with_value("hay", long_unicode.clone())
            .eval_str(expr)
            .expect_err("full scan should hit Budget under 500 steps");
        assert!(
            matches!(err, HostError::Runtime(ref t) if t.kind() == "Budget"),
            "expected Budget error for `{}`, got: {:?}",
            expr,
            err
        );
    }
}

#[test]
fn panel_a_h01_no_prelude_rejects_curried_host_fn_smuggling_std_effect() {
    use kikkoscript::common::effect::{CONDITION_EFFECT_ID, EXEC_SHELL_EFFECT_ID, EffectId};

    let base = HostFnHandle::new_curried("smuggle", 2, true, |args| Ok(args[0].clone()));
    let smuggled = base
        .invoke(Data::Effect(Box::new((
            EXEC_SHELL_EFFECT_ID,
            "Exec-Shell".to_string(),
        ))))
        .expect("partial apply Exec-Shell effect");

    // 1. Direct `with_value` injection under `with_prelude(false)` must fail closed.
    let err = Host::new()
        .with_prelude(false)
        .with_value("leak", smuggled.clone())
        .eval_str("leak ()")
        .expect_err("with_prelude(false) must reject curried HostFn capturing reserved std.* Effect");
    assert!(
        matches!(err, HostError::Runtime(ref t) if t.kind() == "Security"),
        "expected Security error for smuggled curried HostFn, got: {:?}",
        err
    );

    // 2. Nested curried HostFn smuggling inside another HostFn or tuple must also fail closed.
    let nested = base
        .invoke(Data::tuple(vec![smuggled.clone()]))
        .expect("nested partial apply");
    let nested_err = Host::new()
        .with_prelude(false)
        .with_value("leak", nested)
        .eval_str("leak ()")
        .expect_err("with_prelude(false) must reject nested curried HostFn smuggling std.* Effect");
    assert!(
        matches!(nested_err, HostError::Runtime(ref t) if t.kind() == "Security"),
        "expected Security error for nested smuggled curried HostFn, got: {:?}",
        nested_err
    );

    // 3. `call_fn` passing the smuggled curried HostFn as callee or arg must fail closed.
    let mut bare = Host::new().with_prelude(false);
    let call_err = bare
        .call_fn(&smuggled, Data::Unit)
        .expect_err("call_fn under with_prelude(false) must reject smuggled curried HostFn");
    assert!(
        matches!(call_err, HostError::Runtime(ref t) if t.kind() == "Security"),
        "expected Security error on call_fn, got: {:?}",
        call_err
    );

    // 4. Clean curried HostFn (plain data, condition effect, or user effect) remains allowed.
    let clean_int = base.invoke(Data::Integer(42)).expect("partial apply int");
    let ok_val: i64 = Host::new()
        .with_prelude(false)
        .with_value("okfn", clean_int)
        .eval_str_as("okfn ()")
        .expect("clean curried HostFn must be allowed under with_prelude(false)");
    assert_eq!(ok_val, 42);

    let clean_cond = base
        .invoke(Data::Effect(Box::new((
            CONDITION_EFFECT_ID,
            "Condition".to_string(),
        ))))
        .expect("partial apply condition effect");
    let clean_user = base
        .invoke(Data::Effect(Box::new((
            EffectId::fresh(),
            "User-Eff".to_string(),
        ))))
        .expect("partial apply user effect");
    let ok_pair = Host::new()
        .with_prelude(false)
        .with_value("c1", clean_cond)
        .with_value("c2", clean_user)
        .eval_str("(c1 (), c2 ())")
        .expect("non-reserved effects in curried HostFn remain allowed under with_prelude(false)");
    assert!(matches!(ok_pair, Data::Tuple(_)));
}

#[test]
fn panel_a_m01_fiber_drop_reclaims_cycle_through_curried_host_fn() {
    use kikkoscript::UserDataHandle;
    use std::sync::{Arc, Mutex};

    // 1. Unreachable cycle `mut cell -> hold f -> cell` where `f` captures an
    //    `Arc` drop probe and `Secret-Bytes` must be reclaimed on Fiber drop.
    let strong = Arc::new(());
    let weak = Arc::downgrade(&strong);
    let slot = Arc::new(Mutex::new(Some(strong)));
    let slot_cb = Arc::clone(&slot);

    let mut host = Host::sandbox(200_000)
        .with_fn("make-probe", move |()| -> Result<UserDataHandle, String> {
            let arc = slot_cb
                .lock()
                .unwrap()
                .take()
                .ok_or_else(|| "probe already taken".to_string())?;
            Ok(UserDataHandle::new(arc))
        })
        .with_fn("hold", |f: Data, x: Data| (f, x));

    let res = host
        .eval_str(
            r#"
do
    p = make-probe ()
    sec = secret-from-str "cycle-secret-zeroize"
    mut cell = hold (() -> ())
    f = () -> do
        _ = p
        _ = sec
        _ = cell
        ()
    end
    cell := hold f
    ()
end
"#,
        )
        .expect("cyclic HostFn script must succeed");
    assert_eq!(res, Data::Unit);
    assert_eq!(
        weak.strong_count(),
        0,
        "cycle mut cell -> hold f -> cell must be collected when Fiber drops"
    );

    // 2. Escaped cycle returned to the caller must stay alive until the caller
    //    breaks and drops it (collector must not prematurely clear live cycles).
    let strong2 = Arc::new(());
    let weak2 = Arc::downgrade(&strong2);
    let slot2 = Arc::new(Mutex::new(Some(strong2)));
    let slot2_cb = Arc::clone(&slot2);

    let mut host2 = Host::sandbox(200_000)
        .with_fn("make-probe", move |()| -> Result<UserDataHandle, String> {
            let arc = slot2_cb
                .lock()
                .unwrap()
                .take()
                .ok_or_else(|| "probe already taken".to_string())?;
            Ok(UserDataHandle::new(arc))
        })
        .with_fn("hold", |f: Data, x: Data| (f, x));

    let escaped = host2
        .eval_str(
            r#"
do
    p = make-probe ()
    mut cell = hold (() -> 0)
    f = () -> do
        _ = p
        _ = cell
        42
    end
    cell := hold f
    (cell, () -> do
        cell := hold (() -> 0)
        ()
    end)
end
"#,
        )
        .expect("escaped cyclic HostFn script must succeed");
    assert!(
        weak2.strong_count() > 0,
        "externally retained cycle through curried HostFn must stay alive after Fiber drop"
    );
    let Data::Tuple(parts) = escaped else {
        panic!("expected 2-tuple");
    };
    let held_hf = parts[0].clone();
    let clear_fn = parts[1].clone();
    let pair = host2
        .call_fn(&held_hf, Data::Unit)
        .expect("calling escaped curried HostFn must succeed");
    let Data::Tuple(called_parts) = pair else {
        panic!("expected (f, ()) from hold");
    };
    let out: i64 = host2
        .call_fn_as(&called_parts[0], ())
        .expect("calling captured closure from live escaped cycle must return 42");
    assert_eq!(out, 42);

    let _: () = host2
        .call_fn_as(&clear_fn, ())
        .expect("clearing escaped cell must succeed");
    drop(called_parts);
    drop(held_hf);
    drop(clear_fn);
    drop(parts);
    assert_eq!(
        weak2.strong_count(),
        0,
        "escaped cycle must drop cleanly once broken and released"
    );
}

#[test]
fn panel_a_m02_replay_enforces_generative_opaque_scope_bijection() {
    #[derive(Debug, Effect)]
    #[effect(name = "Sink-Opaque")]
    struct SinkOpaque(Data);

    // 1. Valid cross-run replay with distinct monotonic `scope_id`s passes
    //    (extra preceding opaque modules shift `A`'s scope_id from recorded run).
    let rec_record_src = r#"
effect Sink-Opaque
a = mod do
    @pub { Token, mk }
    opaque record Token = { v :: Int }
    mk = n -> Token { v = n }
end
Sink-Opaque (a.mk 1, a.mk 1)
"#;
    let replay_shifted_same_scope_src = r#"
effect Sink-Opaque
pad1 = mod do
    @pub { Pad1 }
    opaque record Pad1 = { x :: Int }
end
pad2 = mod do
    @pub { Pad2 }
    opaque record Pad2 = { x :: Int }
end
a = mod do
    @pub { Token, mk }
    opaque record Token = { v :: Int }
    mk = n -> Token { v = n }
end
Sink-Opaque (a.mk 1, a.mk 1)
"#;
    let replay_spoof_two_scopes_src = r#"
effect Sink-Opaque
a = mod do
    @pub { Token, mk }
    opaque record Token = { v :: Int }
    mk = n -> Token { v = n }
end
b = mod do
    @pub { Token, mk }
    opaque record Token = { v :: Int }
    mk = n -> Token { v = n }
end
Sink-Opaque (a.mk 1, b.mk 1)
"#;

    let mut rec_host = Host::sandbox(200_000)
        .with_typecheck(false)
        .on_effect::<SinkOpaque, i64, _>(|SinkOpaque(_)| Ok(7));
    let (val, trace) = rec_host
        .eval_str_recorded(rec_record_src)
        .expect("recording opaque record pair must succeed");
    assert_eq!(val, Data::Integer(7));

    // Confirm shifted scope_id replay passes.
    let replayed = Host::sandbox(200_000)
        .with_typecheck(false)
        .replay_str(replay_shifted_same_scope_src, &trace)
        .expect("replaying same scope with shifted monotonic scope_id must pass");
    assert_eq!(replayed, Data::Integer(7));

    // Confirm cross-scope spoofing `(A.mk 1, A.mk 1)` vs `(A.mk 1, B.mk 1)` fails.
    let spoof_err = Host::sandbox(200_000)
        .with_typecheck(false)
        .replay_str(replay_spoof_two_scopes_src, &trace)
        .expect_err("cross-scope opaque record spoofing must fail replay");
    assert!(
        matches!(spoof_err, HostError::ReplayDivergence(_)),
        "expected ReplayDivergence on cross-scope record spoofing, got: {:?}",
        spoof_err
    );

    // 2. Reverse direction: recording two distinct scopes `(A.mk 1, B.mk 1)`
    //    and replaying `(A.mk 1, A.mk 1)` must also fail with ReplayDivergence.
    let (_, trace_two_scopes) = rec_host
        .eval_str_recorded(replay_spoof_two_scopes_src)
        .expect("recording two-scope pair must succeed");
    let collapse_err = Host::sandbox(200_000)
        .with_typecheck(false)
        .replay_str(rec_record_src, &trace_two_scopes)
        .expect_err("collapsing two distinct opaque scopes into one must fail replay");
    assert!(
        matches!(collapse_err, HostError::ReplayDivergence(_)),
        "expected ReplayDivergence on collapsed scopes, got: {:?}",
        collapse_err
    );

    // 3. Cross-event opaque Label bijection across two separate effects in one session.
    #[derive(Debug, Effect)]
    #[effect(name = "Sink-First")]
    struct SinkFirst(Data);

    #[derive(Debug, Effect)]
    #[effect(name = "Sink-Second")]
    struct SinkSecond(Data);

    let rec_two_events_lbl = r#"
effect Sink-First
effect Sink-Second
a = mod do
    @pub { Boxed, mk }
    opaque type Boxed = | Wrap Int
    mk = n -> Wrap n
end
_ = Sink-First (a.mk 1)
Sink-Second (a.mk 2)
"#;
    let replay_shifted_lbl = r#"
effect Sink-First
effect Sink-Second
pad = mod do
    @pub { Ignored }
    opaque type Ignored = | Ignore Int
end
a = mod do
    @pub { Boxed, mk }
    opaque type Boxed = | Wrap Int
    mk = n -> Wrap n
end
_ = Sink-First (a.mk 1)
Sink-Second (a.mk 2)
"#;
    let replay_cross_event_spoof_lbl = r#"
effect Sink-First
effect Sink-Second
a = mod do
    @pub { Boxed, mk }
    opaque type Boxed = | Wrap Int
    mk = n -> Wrap n
end
b = mod do
    @pub { Boxed, mk }
    opaque type Boxed = | Wrap Int
    mk = n -> Wrap n
end
_ = Sink-First (a.mk 1)
Sink-Second (b.mk 2)
"#;
    let mut rec_two_host = Host::sandbox(200_000)
        .on_effect::<SinkFirst, i64, _>(|SinkFirst(_)| Ok(1))
        .on_effect::<SinkSecond, i64, _>(|SinkSecond(_)| Ok(7));
    let (_, lbl_trace) = rec_two_host
        .eval_str_recorded(rec_two_events_lbl)
        .expect("recording opaque label events must succeed");
    assert_eq!(
        Host::sandbox(200_000)
            .replay_str(replay_shifted_lbl, &lbl_trace)
            .expect("shifted monotonic opaque label scope across events must pass"),
        Data::Integer(7)
    );
    let lbl_spoof_err = Host::sandbox(200_000)
        .replay_str(replay_cross_event_spoof_lbl, &lbl_trace)
        .expect_err("cross-event opaque label scope spoofing must fail replay");
    assert!(
        matches!(lbl_spoof_err, HostError::ReplayDivergence(_)),
        "expected ReplayDivergence on cross-event opaque label spoofing, got: {:?}",
        lbl_spoof_err
    );
}

#[test]
fn panel_a_l02_curried_host_fn_meters_work_steps_on_partial_and_saturated_calls() {
    // A 200-arg curried HostFn partially applied to 197 args has 3 remaining args:
    // - Calling `(f 1)` takes the partial-application branch (`take = 1 < rem = 3`)
    //   and copies 198 args (`198 / 64 = 3` extra work steps per call).
    // - Calling `(f 1 2 3)` takes the saturated branch (`take = 3 == rem = 3`)
    //   and copies 200 args (`200 / 64 = 3` extra work steps per call).
    // - Partially applied to 199 args (`rem = 1`), calling `(f 1)` takes the
    //   single-arg saturation branch and copies 200 args (`200 / 64 = 3` extra steps).
    let base_200 = HostFnHandle::new_curried("sum200", 200, true, |args| {
        Ok(Data::Integer(args.len() as i64))
    });
    let mut partial_197 = Data::HostFn(base_200);
    for i in 0..197i64 {
        let Data::HostFn(hf) = partial_197 else {
            panic!("expected partial HostFn");
        };
        partial_197 = hf.invoke(Data::Integer(i)).expect("pre-apply arg");
    }
    let partial_199 = {
        let Data::HostFn(hf) = partial_197.clone() else {
            panic!("expected partial HostFn");
        };
        hf.invoke_many(vec![Data::Integer(197), Data::Integer(198)])
            .expect("pre-apply to 199 args")
    };

    let base_3 = HostFnHandle::new_curried("sum3", 3, true, |args| {
        Ok(Data::Integer(args.len() as i64))
    });
    let base_1 = HostFnHandle::new("id1", |_| Ok(Data::Integer(1)));

    let min_steps = |src: &str, f_val: &Data| -> usize {
        let mut lo = 1usize;
        let mut hi = 40_000usize;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match Host::sandbox(mid)
                .with_prelude(false)
                .with_typecheck(false)
                .with_value("f", f_val.clone())
                .eval_str(src)
            {
                Ok(_) => hi = mid,
                Err(HostError::Runtime(ref t)) if t.kind() == "Budget" => lo = mid + 1,
                Err(other) => panic!("unexpected error while measuring steps: {:?}", other),
            }
        }
        lo
    };

    let partial_loop_src = r#"
go = n -> if n == 0 do
    0
else
    _ = f 1
    go (n - 1)
end
go 200
"#;
    let sat3_loop_src = r#"
go = n -> if n == 0 do
    0
else
    _ = f 1 2 3
    go (n - 1)
end
go 200
"#;
    let sat1_loop_src = r#"
go = n -> if n == 0 do
    0
else
    _ = f 1
    go (n - 1)
end
go 200
"#;

    // 1. Partial-application branch (`take = 1 < rem = 3`): 200 * (198 / 64) = 600 extra steps.
    let small_partial_steps = min_steps(partial_loop_src, &Data::HostFn(base_3.clone()));
    let big_partial_steps = min_steps(partial_loop_src, &partial_197);
    assert!(
        big_partial_steps >= small_partial_steps + 600,
        "expected >= 600 extra work steps on partial apply (small={}, big={})",
        small_partial_steps,
        big_partial_steps
    );
    let partial_budget_err = Host::sandbox(small_partial_steps)
        .with_prelude(false)
        .with_typecheck(false)
        .with_value("f", partial_197.clone())
        .eval_str(partial_loop_src)
        .expect_err("197-captured HostFn partial loop must fail with Budget at 3-arg minimum");
    assert!(
        matches!(partial_budget_err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget error, got: {:?}",
        partial_budget_err
    );

    // 2. Multi-arg saturated branch (`take = 3 == rem = 3`): 200 * (200 / 64) = 600 extra steps.
    let small_sat3_steps = min_steps(sat3_loop_src, &Data::HostFn(base_3));
    let big_sat3_steps = min_steps(sat3_loop_src, &partial_197);
    assert!(
        big_sat3_steps >= small_sat3_steps + 600,
        "expected >= 600 extra work steps on saturated curried call (small={}, big={})",
        small_sat3_steps,
        big_sat3_steps
    );
    let sat3_budget_err = Host::sandbox(small_sat3_steps)
        .with_prelude(false)
        .with_typecheck(false)
        .with_value("f", partial_197)
        .eval_str(sat3_loop_src)
        .expect_err("197-captured HostFn saturated loop must fail with Budget at 3-arg minimum");
    assert!(
        matches!(sat3_budget_err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget error, got: {:?}",
        sat3_budget_err
    );

    // 3. Final single-arg saturation (`rem = 1`, `captured_args.len() = 199`): 200 * 3 = 600 extra steps.
    let small_sat1_steps = min_steps(sat1_loop_src, &Data::HostFn(base_1));
    let big_sat1_steps = min_steps(sat1_loop_src, &partial_199);
    assert!(
        big_sat1_steps >= small_sat1_steps + 600,
        "expected >= 600 extra work steps on final curried saturation (small={}, big={})",
        small_sat1_steps,
        big_sat1_steps
    );
}

#[test]
fn panel_b_l2_kernel_secret_sinks_reject_opaque_labels() {
    use kikkoscript::{
        common::{Bytes, OpaqueTag, SecretBytes},
        kernel::{DirWriteData, ProcStdin, TcpWriteData},
    };

    let tag = OpaqueTag::new("Forged", 99);
    let raw_bytes = Bytes::serialize(Bytes(b"hello".to_vec()));
    let raw_secret = SecretBytes::serialize(SecretBytes::from_slice(b"s3cr3t"));

    // Unsealed labels deserialize cleanly.
    assert!(TcpWriteData::deserialize(Data::label("Tcp-Bytes", raw_bytes.clone())).is_some());
    assert!(TcpWriteData::deserialize(Data::label("Tcp-Secret", raw_secret.clone())).is_some());
    assert!(ProcStdin::deserialize(Data::label("Stdin-Bytes", raw_bytes.clone())).is_some());
    assert!(ProcStdin::deserialize(Data::label("Stdin-Secret", raw_secret.clone())).is_some());
    assert!(DirWriteData::deserialize(Data::label("Write-Bytes", raw_bytes.clone())).is_some());
    assert!(DirWriteData::deserialize(Data::label("Write-Secret", raw_secret.clone())).is_some());

    // Opaque labels with matching constructor names must be rejected.
    assert!(
        TcpWriteData::deserialize(Data::label_opaque("Tcp-Bytes", raw_bytes.clone(), tag.clone()))
            .is_none()
    );
    assert!(
        TcpWriteData::deserialize(Data::label_opaque("Tcp-Secret", raw_secret.clone(), tag.clone()))
            .is_none()
    );
    assert!(
        ProcStdin::deserialize(Data::label_opaque("Stdin-Bytes", raw_bytes.clone(), tag.clone()))
            .is_none()
    );
    assert!(
        ProcStdin::deserialize(Data::label_opaque("Stdin-Secret", raw_secret.clone(), tag.clone()))
            .is_none()
    );
    assert!(
        DirWriteData::deserialize(Data::label_opaque("Write-Bytes", raw_bytes, tag.clone()))
            .is_none()
    );
    assert!(
        DirWriteData::deserialize(Data::label_opaque("Write-Secret", raw_secret, tag)).is_none()
    );
}

#[test]
fn audit_r2_run_closure_rejects_curried_host_fn_in_lambda_constants_and_captures() {
    use kikkoscript::{
        common::{
            effect::EXEC_SHELL_EFFECT_ID,
            lambda::{Captured, Lambda},
            opcode::Opcode,
            Closure, Upvalue, UpvalueCell,
        },
        HostError,
    };
    use std::sync::Arc;

    let base = HostFnHandle::new_curried("smuggle", 2, true, |args| Ok(args[0].clone()));
    let smuggled_std = base
        .invoke(Data::Effect(Box::new((
            EXEC_SHELL_EFFECT_ID,
            "Exec-Shell".to_string(),
        ))))
        .expect("partial apply Exec-Shell effect");

    // 1. Direct curried HostFn in root Lambda::constants rejected by `run_closure` under `with_prelude(false)`.
    let mut lam_direct = Lambda::empty();
    lam_direct.constants.push(smuggled_std.clone());
    lam_direct.emit(Opcode::Con);
    lam_direct.emit_u16(0);
    let err_direct = Host::new()
        .with_prelude(false)
        .run_closure(Closure::wrap(Arc::new(lam_direct)))
        .expect_err("run_closure must reject curried HostFn smuggling std.* Effect in constants");
    assert!(
        matches!(err_direct, HostError::Runtime(ref t) if t.kind() == "Security"),
        "expected Security error, got: {:?}",
        err_direct
    );

    // 2. Curried HostFn hidden inside a constant Closure's capture cell rejected by `run_closure`.
    let cap_cell = UpvalueCell::new(Some(smuggled_std));
    let mut inner_lam = Lambda::with_arity(1);
    inner_lam.captures.push(Captured::Local(0));
    inner_lam.emit(Opcode::Return);
    inner_lam.emit_u16(0);
    let mut inner_closure = Closure::wrap(Arc::new(inner_lam));
    inner_closure.captures.push(Upvalue::Strong(cap_cell));

    let mut lam_nested_cap = Lambda::empty();
    lam_nested_cap
        .constants
        .push(Data::Closure(Box::new(inner_closure)));
    lam_nested_cap.emit(Opcode::Con);
    lam_nested_cap.emit_u16(0);
    let err_nested = Host::new()
        .with_prelude(false)
        .run_closure(Closure::wrap(Arc::new(lam_nested_cap)))
        .expect_err("run_closure must reject std.* Effect in curried HostFn inside capture cell");
    assert!(
        matches!(err_nested, HostError::Runtime(ref t) if t.kind() == "Security"),
        "expected Security error, got: {:?}",
        err_nested
    );

    // 3. Malformed Data::Lambda wrapped in a curried HostFn constant rejected with Bytecode error.
    let mut bad_lam = Lambda::with_arity(1);
    bad_lam.emit(Opcode::Add);
    bad_lam.emit(Opcode::Return);
    bad_lam.emit_u16(0);
    let hf_bad_lam = base
        .invoke(Data::Lambda(Arc::new(bad_lam)))
        .expect("partial apply malformed lambda");
    let mut lam_bad_wrapped = Lambda::empty();
    lam_bad_wrapped.constants.push(hf_bad_lam);
    lam_bad_wrapped.emit(Opcode::Con);
    lam_bad_wrapped.emit_u16(0);
    let err_bad = Host::new()
        .with_prelude(false)
        .run_closure(Closure::wrap(Arc::new(lam_bad_wrapped)))
        .expect_err("run_closure must reject malformed Lambda inside curried HostFn constant");
    assert!(
        matches!(err_bad, HostError::Runtime(ref t) if t.kind() == "Bytecode"),
        "expected Bytecode error, got: {:?}",
        err_bad
    );

    // 4. Forged reserved EffectId < 100 (mismatched name) wrapped in a curried HostFn constant rejected with Bytecode error.
    let hf_forged = base
        .invoke(Data::Effect(Box::new((
            EXEC_SHELL_EFFECT_ID,
            "Forged".to_string(),
        ))))
        .expect("partial apply forged EffectId");
    let mut lam_forged = Lambda::empty();
    lam_forged.constants.push(hf_forged);
    lam_forged.emit(Opcode::Con);
    lam_forged.emit_u16(0);
    let err_forged = Host::new()
        .with_prelude(false)
        .run_closure(Closure::wrap(Arc::new(lam_forged)))
        .expect_err("run_closure must reject forged reserved EffectId inside curried HostFn constant");
    assert!(
        matches!(err_forged, HostError::Runtime(ref t) if t.kind() == "Bytecode"),
        "expected Bytecode error, got: {:?}",
        err_forged
    );
}

#[test]
fn audit_r2_par_call_charges_proportional_steps_for_curried_host_fn() {
    use kikkoscript::HostError;

    // 200-arg curried HostFn pre-applied to 199 args:
    // each `par_call` item debits `1 + 199 / 64 = 4` steps (vs 1 step for a unary HostFn).
    let base_200 = HostFnHandle::new_curried("count200", 200, true, |args| {
        Ok(Data::Integer(args.len() as i64))
    });
    let mut partial_199 = Data::HostFn(base_200);
    for i in 0..199i64 {
        let Data::HostFn(hf) = partial_199 else {
            panic!("expected partial HostFn");
        };
        partial_199 = hf.invoke(Data::Integer(i)).expect("pre-apply arg");
    }
    let unary = Data::HostFn(HostFnHandle::new("id1", |_| Ok(Data::Integer(1))));
    let inputs: Vec<i64> = (0..100).collect();

    // At 150 steps, 100 unary calls (1 step each + small safety scan) succeed cleanly.
    let unary_ok: Vec<i64> = Host::sandbox(150)
        .par_call_with_threads(&unary, inputs.clone(), 1)
        .expect("100 unary par_call items must fit within 150 steps");
    assert_eq!(unary_ok.len(), 100);

    // At 250 steps, 100 calls to the 199-captured curried HostFn need >= 400 steps and must fail with Budget.
    let curried_err = Host::sandbox(250)
        .par_call_with_threads::<i64, i64>(&partial_199, inputs.clone(), 1)
        .expect_err("100 199-captured curried HostFn par_call items must exceed 250 steps");
    assert!(
        matches!(curried_err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget error, got: {:?}",
        curried_err
    );

    // At 500 steps, 100 calls (400 execution steps + ~5 safety steps) succeed cleanly.
    let curried_ok: Vec<i64> = Host::sandbox(500)
        .par_call_with_threads(&partial_199, inputs.clone(), 1)
        .expect("100 199-captured curried HostFn par_call items must fit within 500 steps");
    assert_eq!(curried_ok, vec![200i64; 100]);

    // Multi-worker (`threads = 2`) CAS contention checks: 2 workers incur a 512-step
    // thread-spawn penalty plus 400 execution steps (~917 total).
    // Budgets 760 and 761 pass the spawn penalty and exhaust the shared budget inside
    // `debit_steps`, with at least one hitting non-zero `0 < cur < 4` CAS zero-saturation.
    for tight_budget in [760usize, 761usize] {
        let par_err = Host::sandbox(tight_budget)
            .par_call_with_threads::<i64, i64>(&partial_199, inputs.clone(), 2)
            .expect_err("2-worker curried HostFn par_call must exceed tight shared step budget");
        assert!(
            matches!(
                par_err,
                HostError::Runtime(ref t)
                    if t.kind() == "Budget"
                        && t.to_string()
                            .contains("Parallel HostFn exceeded shared instruction step budget")
            ),
            "expected HostFn debit_steps Budget error at budget {}, got: {:?}",
            tight_budget,
            par_err
        );
    }

    // At 1100 steps, 2 workers complete all 100 curried HostFn items under CAS contention.
    let par_ok: Vec<i64> = Host::sandbox(1_100)
        .par_call_with_threads(&partial_199, inputs, 2)
        .expect("2-worker curried HostFn par_call must fit within 1100 steps");
    assert_eq!(par_ok, vec![200i64; 100]);
}
