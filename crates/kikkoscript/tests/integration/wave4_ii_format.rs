//! Wave 4 integration & adversarial regression tests for the inert `.ii`
//! data format (`kikkoscript::ii`, `std.ii`, `Host::with_ii_tag`, and
//! comment-preserving `format`).

use kikkoscript::{
    ii::{self, IIValue, ParseOptions, TagRegistry},
    Data, Host, HostError, Rat, Session,
};

#[test]
fn wave4_rust_ii_complete_syntax_and_exact_roundtrip() {
    let doc = r#"
;; Top-level configuration comment
{
    :kikko.policy/enabled true,
    :kikko.policy/disabled false,
    :kikko.policy/empty-unit (),
    :kikko.policy/max-int 9223372036854775807,
    :kikko.policy/min-int -9223372036854775808,
    :kikko.policy/hex 0x2a,
    :kikko.policy/oct 0o52,
    :kikko.policy/bin 0b101010,
    :kikko.policy/neg-hex -0x10,
    :kikko.policy/price 19.99,
    :kikko.policy/tenth 0.1,
    :kikko.policy/third #rat "1/3",
    :kikko.policy/sci 1.5e-3,
    :kikko.policy/zero-f 0.0e0,
    :kikko.policy/inf #float "inf",
    :kikko.policy/neg-inf #float "-inf",
    :kikko.policy/nan #float "NaN",
    :kikko.policy/str "hello \"world\" \u{1F422} \uD83D\uDE00 ${not-evaluated}",
    :kikko.policy/raw 'C:\Users\ada\${literal}\'ok\'\\',
    :kikko.policy/heredoc-raw '''
        alpha
          beta
        ''',
    :kikko.policy/heredoc-quad ''''
        contains ''' safely
        '''',
    :kikko.policy/heredoc-esc """
        line1\tindented
        ${still-inert}
        """,
    :env :prod,
    :other/flag :net.tls/verify,
    :kikko.policy/list [1 2, 3, #_ 999, Some (Some 4), None, Some { :nested true }],
    :kikko.policy/set #{:read, :write, #_ :dropped, :exec},
    :kikko.policy/record Server-Cfg {
        host = "127.0.0.1",
        port = 8443,
        #_ old-field = "ignored",
        tls = Some Tls-Cfg { verify = true },
    },
    :kikko.policy/empty-rec Empty-Rec {},
    :kikko.policy/created #inst "2026-12-18T06:00:00.125+02:00",
    :kikko.policy/leap #inst "2024-02-29T23:59:59Z",
    :kikko.policy/id #uuid "550e8400-e29b-41d4-a716-446655440000",
    :kikko.policy/custom #vault/ref { :path "secret/app", :version 3 },
    #_ :ignored-key #_ [1, 2, 3]
}
;; Trailing comment
#_ :trailing-discard
"#;

    let val = ii::parse(doc).expect("full ii document must parse");
    assert_eq!(val.get_kw("kikko.policy/enabled"), Some(&IIValue::Bool(true)));
    assert_eq!(val.get_kw("kikko.policy/disabled"), Some(&IIValue::Bool(false)));
    assert_eq!(val.get_kw("kikko.policy/empty-unit"), Some(&IIValue::Unit));
    assert_eq!(val.get_kw("kikko.policy/max-int"), Some(&IIValue::Int(i64::MAX)));
    assert_eq!(val.get_kw("kikko.policy/min-int"), Some(&IIValue::Int(i64::MIN)));
    assert_eq!(val.get_kw("kikko.policy/hex"), Some(&IIValue::Int(42)));
    assert_eq!(val.get_kw("kikko.policy/oct"), Some(&IIValue::Int(42)));
    assert_eq!(val.get_kw("kikko.policy/bin"), Some(&IIValue::Int(42)));
    assert_eq!(val.get_kw("kikko.policy/neg-hex"), Some(&IIValue::Int(-16)));
    assert_eq!(
        val.get_kw("kikko.policy/price"),
        Some(&IIValue::Rat(Rat::new(1999, 100).unwrap()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/tenth"),
        Some(&IIValue::Rat(Rat::new(1, 10).unwrap()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/third"),
        Some(&IIValue::Rat(Rat::new(1, 3).unwrap()))
    );
    assert_eq!(val.get_kw("kikko.policy/sci"), Some(&IIValue::Float(1.5e-3)));
    assert_eq!(
        val.get_kw("kikko.policy/str"),
        Some(&IIValue::Str("hello \"world\" \u{1F422} \u{1F600} ${not-evaluated}".into()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/raw"),
        Some(&IIValue::Str(r"C:\Users\ada\${literal}'ok'\".into()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/heredoc-raw"),
        Some(&IIValue::Str("alpha\n  beta".into()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/heredoc-quad"),
        Some(&IIValue::Str("contains ''' safely".into()))
    );
    assert_eq!(
        val.get_kw("kikko.policy/heredoc-esc"),
        Some(&IIValue::Str("line1\tindented\n${still-inert}".into()))
    );
    assert_eq!(val.get_kw("env"), Some(&IIValue::Keyword("prod".into())));
    assert_eq!(
        val.get_kw("other/flag"),
        Some(&IIValue::Keyword("net.tls/verify".into()))
    );

    let rec = val.get_kw("kikko.policy/record").unwrap();
    let (rname, rfields) = rec.as_record().unwrap();
    assert_eq!(rname, "Server-Cfg");
    assert_eq!(rfields.get("host"), Some(&IIValue::Str("127.0.0.1".into())));
    assert_eq!(rfields.get("port"), Some(&IIValue::Int(8443)));
    assert!(!rfields.contains_key("old-field"));

    // Compact and pretty serialization round-trip 100% losslessly (including Rat, Float, NaN, inf).
    let compact = ii::stringify(&val);
    let pretty = ii::stringify_pretty(&val);
    assert_eq!(ii::parse(&compact).unwrap(), val);
    assert_eq!(ii::parse(&pretty).unwrap(), val);

    // Comment-preserving formatter preserves comments, discards, namespaces, heredocs,
    // is idempotent, and produces a semantically identical document.
    let formatted = ii::format(doc).expect("ii::format must succeed");
    assert!(formatted.contains("; Top-level configuration comment"));
    assert!(formatted.contains("; Trailing comment"));
    assert!(formatted.contains(":kikko.policy/enabled"));
    assert!(formatted.contains("#_ :ignored-key"));
    assert_eq!(ii::format(&formatted).unwrap(), formatted);
    assert_eq!(ii::parse(&formatted).unwrap(), val);
}

#[test]
fn wave4_std_ii_module_and_exact_rat_arithmetic() {
    let mut host = Host::new();
    let script = r#"
use std.ii.{
    parse, stringify, stringify-pretty, format,
    get-keyword, get-field, get-index, get-in,
    as-rat, as-int, as-string, as-bool, as-keyword, as-list, as-map, as-set, as-record, as-option, as-tag,
}

raw = '''
    {
        :order/a 0.1,
        :order/b 0.2,
        :order/third #rat "1/3",
        :order/items [10, 20, 30],
        :order/cfg App-Cfg { name = "demo", ok = true },
        :order/opt Some "hi",
        :order/none None,
        :order/tags #{:fast, :safe},
        :order/when #inst "2026-12-18T06:00:00Z",
        :id #uuid "550e8400-e29b-41d4-a716-446655440000",
    }
    '''

doc = unwrap (parse raw)
a = unwrap (get-keyword :order/a doc |?> as-rat)
b = unwrap (get-keyword :order/b doc |?> as-rat)
assert-eq (a + b) (rat 3 10)

third = unwrap (get-keyword :order/third doc |?> as-rat)
assert-eq (third * (rat 3 1)) (rat 1 1)

cfg-name = get-in [II-Keyword :order/cfg, II-Str "name"] doc |?> as-string
assert-eq cfg-name (Some "demo")

second-item = get-in [II-Keyword :order/items, II-Int 1] doc |?> as-int
assert-eq second-item (Some 20)

assert-eq (get-keyword :order/opt doc |?> as-option) (Some (Some (II-Str "hi")))
assert-eq (get-keyword :order/none doc |?> as-option) (Some None)
assert-eq (get-keyword :order/when doc |?> as-tag) (Some ("inst", II-Str "2026-12-18T06:00:00Z"))
assert-eq (get-keyword :id doc |?> as-tag) (Some ("uuid", II-Str "550e8400-e29b-41d4-a716-446655440000"))

;; Round-trip compact, pretty, and comment-preserving format inside KK
assert-eq (unwrap (parse (stringify doc))) doc
assert-eq (unwrap (parse (stringify-pretty doc))) doc
fmt1 = unwrap (format raw)
fmt2 = unwrap (format fmt1)
assert-eq fmt1 fmt2
assert-eq (unwrap (parse fmt1)) doc
true
"#;
    let out = host.eval_str(script).expect("std.ii script must pass");
    assert_eq!(out, Data::Boolean(true));
}

#[test]
fn wave4_host_registered_custom_tags_and_par_propagation() {
    let reg = TagRegistry::new()
        .with_tag("cents", |val| match val {
            IIValue::Int(n) => Rat::new(n as i128, 100)
                .map(IIValue::Rat)
                .map_err(|e| e.to_string()),
            _ => Err("`#cents` requires an Int".into()),
        })
        .unwrap()
        .with_tag("upper", |val| match val {
            IIValue::Str(s) => Ok(IIValue::Str(s.to_uppercase())),
            _ => Err("`#upper` requires a String".into()),
        })
        .unwrap()
        .with_strict(true);

    let mut host = Host::new().with_ii_tags(reg).with_par();

    let script = r##"
use std.ii.{ parse, get-keyword, as-rat, as-string }
use std.par as par

doc = unwrap (parse "{ :price #cents 1999, :code #upper \"kikko\" }")
assert-eq (get-keyword :price doc |?> as-rat) (Some (rat 1999 100))
assert-eq (get-keyword :code doc |?> as-string) (Some "KIKKO")

;; Strict mode rejects unknown tags cleanly as Err
bad = parse "#unknown 42"
assert (match bad do | Err _ -> true | Ok _ -> false end)

;; Parallel workers inherit host-registered custom `.ii` tags
inputs = ["#cents 100", "#cents 250", "#cents 500"]
parsed = par.map (s -> match parse s do | Ok (II-Rat r) -> r | _ -> rat-from-int 0 end) inputs
assert-eq parsed [rat 1 1, rat 5 2, rat 5 1]
true
"##;
    let ok = host.eval_str(script).expect("custom host ii tags must work");
    assert_eq!(ok, Data::Boolean(true));
}

#[test]
fn wave4_script_level_parse_with_and_parse_with_strict() {
    let mut host = Host::new();
    let script = r##"
use std.ii.{ parse-with, parse-with-strict, get-keyword, as-int }

handlers = {
    "double" (v -> match v do
        | II-Int n -> Ok (II-Int (n * 2))
        | _ -> Err "expected Int"
    end),
}

res = unwrap (parse-with handlers "{ :a #double 21, :keep #other \"ok\" }")
assert-eq (get-keyword :a res |?> as-int) (Some 42)
assert-eq (get-keyword :keep res) (Some (II-Tag ("other", II-Str "ok")))

;; `parse-with-strict` rejects unregistered tags (except `#inst` and `#uuid`)
strict-ok = parse-with-strict handlers "{ :a #double 5, :ts #inst \"2026-01-01T00:00:00Z\" }"
assert (match strict-ok do | Ok _ -> true | Err _ -> false end)

strict-err = parse-with-strict handlers "{ :a #other 5 }"
assert (match strict-err do | Err _ -> true | Ok _ -> false end)
true
"##;
    let ok = host.eval_str(script).expect("script tag handlers must work");
    assert_eq!(ok, Data::Boolean(true));
}

#[test]
fn wave4_inertness_validation_and_adversarial_rejections() {
    // Non-Turing-complete: rejects arbitrary code/expressions/identifiers.
    for bad in [
        "1 + 2",
        "x -> x",
        "foo",
        "(+ 1 2)",
        "do 1 end",
        "foo.bar",
        "Foo",
        "Some",
        "Some )",
        "[1, , 2]",
        "[, 1]",
        "[1, #_ 2, , 3]",
        "{ :a }",
        "{ :a 1, :a 2 }",
        "#:db{ :host \"a\", :db/host \"b\" }",
        "#:_{ :a 1 }",
        "#{1, 1}",
        "Rec { a = 1, a = 2 }",
        "Rec { true = 1 }",
        "Rec { a 1 }",
        "#_ ",
        "#_ ]",
        "1 2",
        "\"raw\nnewline\"",
        r#""bad \q escape""#,
        r#""\uD800""#,
        r#""\uDC00""#,
        r#"#inst "2026-02-29T00:00:00Z""#,
        r#"#inst "2026-13-01T00:00:00Z""#,
        r#"#inst "2026-01-01T25:00:00Z""#,
        r#"#inst "2026-01-01""#,
        r#"#inst 123"#,
        r#"#uuid "550e8400-e29b-41d4-a716-44665544000g""#,
        r#"#uuid "550e8400e29b41d4a716446655440000""#,
        r#"#rat "1/0""#,
        r#"#rat "1/-2""#,
        r#"#float "not-a-float""#,
        "1e99999",
        "1.",
        "0x",
        "123abc",
        ":",
        ":a/",
        ":a/b/c",
        "#",
        "#123 1",
        "#a/b/c 1",
    ] {
        assert!(
            ii::parse(bad).is_err(),
            "expected ii::parse to reject invalid input: {:?}",
            bad
        );
        assert!(
            ii::format(bad).is_err(),
            "expected ii::format to reject invalid input: {:?}",
            bad
        );
    }

    // Deep nesting in every wrapper form fails cleanly without stack overflow.
    for deep in [
        format!("{}1{}", "[".repeat(100), "]".repeat(100)),
        format!("{}1{}", "(".repeat(100), ")".repeat(100)),
        format!("{}1", "Some ".repeat(100)),
        format!("{}1", "#tag ".repeat(100)),
        format!("{}1{}", "A { x = ".repeat(100), " }".repeat(100)),
    ] {
        assert!(ii::parse(&deep).is_err());
    }

    // Stacked flat `#_` chains work iteratively without stack overflow.
    let flat_discards = format!("{}42", "#_ 1 ".repeat(500));
    assert_eq!(ii::parse(&flat_discards).unwrap(), IIValue::Int(42));
}

#[test]
fn wave4_sandbox_budgets_shared_dag_and_host_tag_limits() {
    // 1. Shared-DAG bomb in `std.ii.stringify` is stopped by step budget.
    let mut dag_host = Host::new().with_step_budget(2_000);
    let dag_script = r#"
use std.ii.{ stringify }
build = (n, acc) -> if n == 0 do acc else build (n - 1, II-List [acc, acc]) end
big = build (24, II-Int 1)
stringify big
"#;
    let err = dag_host
        .eval_str(dag_script)
        .expect_err("shared DAG stringify bomb must hit step budget");
    assert!(
        matches!(err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget trace, got {:?}",
        err
    );

    // 2. Huge comment padding in `std.ii.parse` is stopped by step budget.
    let mut pad_host = Host::new().with_step_budget(50);
    let pad_script = r#"
use std.ii.{ parse }
pad = str-repeat 5000 "; padding comment line\n"
parse (pad ~ "42")
"#;
    let err = pad_host
        .eval_str(pad_script)
        .expect_err("huge comment padding must hit step budget");
    assert!(
        matches!(err, HostError::Runtime(ref t) if t.kind() == "Budget"),
        "expected Budget trace, got {:?}",
        err
    );

    // 3. Host custom tag handler returning an oversized payload respects `max_bytes`.
    let bomb_reg = TagRegistry::new()
        .with_tag("bomb", |_| Ok(IIValue::Str("x".repeat(100_000))))
        .unwrap();
    let opts = ParseOptions {
        max_bytes: 1024,
        tags: Some(&bomb_reg),
        ..ParseOptions::default()
    };
    assert!(matches!(
        ii::parse_with_options("#bomb 1", &opts),
        Err(ii::IIError::MemoryLimit(_))
    ));

    // 4. Malformed KK-constructed `II-Record` / `II-Tag` fails cleanly on `stringify`.
    let mut host = Host::new();
    let bad_rec = host.eval_str(r#"std.ii.stringify (II-Record ("not-upper", {}))"#);
    assert!(matches!(bad_rec, Err(HostError::Runtime(ref t)) if t.kind() == "Type"));

    let bad_tag = host.eval_str(r#"std.ii.stringify (II-Tag ("bad tag", II-Int 1))"#);
    assert!(matches!(bad_tag, Err(HostError::Runtime(ref t)) if t.kind() == "Type"));
}

#[test]
fn wave4_session_lazy_std_ii_persistence() {
    let mut session = Session::with_prelude().expect("session with prelude");
    session
        .eval_str(r#"doc = unwrap (std.ii.parse "{ :lang \"kikko\", :exact 0.1 }")"#)
        .expect("prompt 1 loads std.ii");
    let exact = session
        .eval_str("std.ii.get-keyword :exact doc |?> std.ii.as-rat")
        .expect("prompt 2 reuses loaded std.ii and II value");
    assert_eq!(
        exact,
        Data::label("Some", Data::Rat(Box::new(Rat::new(1, 10).unwrap())))
    );
}

#[test]
fn wave4_r1_adversarial_audit_regressions() {
    // H1: Deeply nested `Data` -> `IIValue::from_ii_data` hits depth cap cleanly
    // without overflowing the stack, and custom tag handler returning deep IIValue
    // is rejected & dropped iteratively without stack overflow.
    let mut deep_data = Data::label("II-Int", Data::Integer(1));
    for _ in 0..5_000 {
        deep_data = Data::label("II-Some", deep_data);
    }
    assert!(IIValue::from_ii_data(&deep_data).is_err());

    let deep_tag_reg = TagRegistry::new()
        .with_tag("deep", |_| {
            let mut v = IIValue::Int(1);
            for _ in 0..5_000 {
                v = IIValue::Some(Box::new(v));
            }
            Ok(v)
        })
        .unwrap();
    assert!(ii::parse_with_registry("#deep 1", &deep_tag_reg).is_err());

    // Iterative Clone and depth-bounded Debug work on deep manually built trees.
    let mut manual_deep = IIValue::Int(1);
    for _ in 0..2_000 {
        manual_deep = IIValue::Some(Box::new(manual_deep));
    }
    let cloned = manual_deep.clone();
    let dbg_str = format!("{:?}", cloned);
    assert!(dbg_str.contains("..."));
    manual_deep.drop_iterative();
    cloned.drop_iterative();

    // H2: Zero-padded huge numbers and `#_`-discarded identifiers are billed by step budget.
    let mut num_host = Host::new().with_step_budget(200);
    let num_script = r#"
use std.ii.{ parse }
zeros = str-repeat 100000 "0"
parse ("0." ~ zeros)
"#;
    let err = num_host
        .eval_str(num_script)
        .expect_err("huge zero-padded decimal must hit step budget");
    assert!(matches!(err, HostError::Runtime(ref t) if t.kind() == "Budget"));

    let mut disc_host = Host::new().with_step_budget(200);
    let disc_script = r##"
use std.ii.{ parse }
ident = str-repeat 100000 "a"
parse ("#_ :" ~ ident ~ " 1")
"##;
    let err = disc_host
        .eval_str(disc_script)
        .expect_err("huge discarded keyword must hit step budget");
    assert!(matches!(err, HostError::Runtime(ref t) if t.kind() == "Budget"));

    // H2: Verbatim heredoc enforces `max_bytes` incrementally without transient OOM.
    let huge_lines = format!("'''\n{}'''", "\n".repeat(10_000));
    let tiny_opts = ParseOptions {
        max_bytes: 512,
        ..ParseOptions::default()
    };
    assert!(matches!(
        ii::parse_with_options(&huge_lines, &tiny_opts),
        Err(ii::IIError::MemoryLimit(_))
    ));

    // H3: `ii::parse` and `ii::format` reject raw control bytes in `'...'`, bare `\r`
    // in `'''...'''`, and bare `\r` in `;` comments identically, while preserving
    // valid CRLF multi-line raw strings.
    for rejected in ["'a\r\nb'", "'''\r'''", "; comment\r42"] {
        assert!(ii::parse(rejected).is_err(), "parse must reject {rejected:?}");
        assert!(ii::format(rejected).is_err(), "format must reject {rejected:?}");
    }

    let valid_crlf_heredoc = "'''\r\na\r\nb\r\n'''";
    let fmt_crlf = ii::format(valid_crlf_heredoc).expect("format valid crlf heredoc");
    assert_eq!(
        ii::parse(&fmt_crlf).unwrap(),
        ii::parse(valid_crlf_heredoc).unwrap()
    );

    // H4: Bare dotted keywords (`:a.b`) parse, stringify, and format cleanly
    // while `#:db{ :a.b 1 }` stays rejected because dots are disallowed after `/`.
    let bare_dotted = ii::parse(":a.b").expect("bare dotted keyword must parse");
    assert_eq!(bare_dotted, IIValue::Keyword("a.b".into()));
    assert_eq!(ii::try_stringify(&bare_dotted).unwrap(), ":a.b");
    assert_eq!(ii::format(":a.b").unwrap(), ":a.b\n");
    assert!(ii::parse("#:db{ :a.b 1 }").is_err());
    assert!(ii::parse(":net.tls/verify").is_ok());

    // H5: Built-in tags are validated on `std.ii.stringify`, and signed NaNs canonicalize.
    let mut host = Host::new();
    for bad_expr in [
        r#"std.ii.stringify (II-Tag ("inst", II-Str "not-a-date"))"#,
        r#"std.ii.stringify (II-Tag ("uuid", II-Int 1))"#,
        r#"std.ii.stringify (II-Tag ("rat", II-Str "1/3"))"#,
        r#"std.ii.stringify (II-Tag ("float", II-Str "NaN"))"#,
    ] {
        let res = host.eval_str(bad_expr);
        assert!(
            matches!(res, Err(HostError::Runtime(ref t)) if t.kind() == "Type"),
            "expected Type error for `{bad_expr}`, got {res:?}"
        );
    }

    let mut nan_host = Host::new()
        .with_value("nan-a", f64::NAN)
        .with_value("nan-b", -f64::NAN);
    let nan_roundtrip = nan_host
        .eval_str(
            r#"
use std.ii.{ parse, stringify }
s = II-Set #{ II-Float nan-a, II-Float nan-b }
m = II-Map { (II-Float nan-a) (II-Int 1), (II-Float nan-b) (II-Int 2) }
assert-eq (unwrap (parse (stringify s))) s
assert-eq (unwrap (parse (stringify m))) m
true
"#,
        )
        .expect("canonical NaN sets and maps must round-trip cleanly");
    assert_eq!(nan_roundtrip, Data::Boolean(true));

    // M1: `std.ii.format` enforces memory budget on comment/discard-heavy inputs.
    let mut fmt_mem_host = Host::new().with_memory_budget(64 * 1024);
    let fmt_mem_err = fmt_mem_host
        .eval_str(
            r##"
use std.ii.{ format }
s = "[" ~ (str-repeat 2000 "#_ 1 ") ~ "]"
format s
"##,
        )
        .expect_err("format must enforce memory budget on token-heavy discard inputs");
    assert!(matches!(fmt_mem_err, HostError::Runtime(ref t) if t.kind() == "Resource"));

    // M2: `std.ii.parse-with` rejects duplicate keys/elements created by tag transforms.
    let dup_tag = host
        .eval_str(
            r##"
use std.ii.{ parse-with }
handlers = {
    "ci" (v -> match v do | II-Str s -> Ok (II-Str (str-lower s)) | _ -> Err "str" end),
}
m-res = parse-with handlers "{ #ci \"A\" 1, #ci \"a\" 2 }"
s-res = parse-with handlers "#{#ci \"A\", #ci \"a\"}"
assert (match m-res do | Err _ -> true | Ok _ -> false end)
assert (match s-res do | Err _ -> true | Ok _ -> false end)
true
"##,
        )
        .expect("duplicate keys/elements after tag resolution must be rejected");
    assert_eq!(dup_tag, Data::Boolean(true));

    // L1: Hex literal ending in `e` followed immediately by signed number formats cleanly.
    let hex_fmt = ii::format("{ 0x1e-1 }").expect("format hex followed by signed int");
    assert_eq!(hex_fmt, "{ 0x1e -1 }\n");
    assert_eq!(ii::parse(&hex_fmt).unwrap(), ii::parse("{ 0x1e-1 }").unwrap());

    // L2: `\u{+41}` rejected and non-ASCII invalid escape displays valid UTF-8.
    assert!(ii::parse(r#""\u{+41}""#).is_err());
    let non_ascii_err = ii::parse("\"\\é\"").unwrap_err().to_string();
    assert!(non_ascii_err.contains("é"), "got: {non_ascii_err}");
}

#[test]
fn w12a_unicode_escape_scan_and_diagnostic_are_o1_bounded() {
    let payload = "a".repeat(256 * 1024);
    let closed_huge = format!("\"\\u{{{}}}\"", payload);
    let unclosed_huge = format!("\"\\u{{{}\"", payload);

    let tight_opts = ParseOptions {
        max_bytes: 4096,
        max_steps: 256,
        ..ParseOptions::default()
    };

    for (label, input) in [
        ("closed 256 KiB \\u{...}", &closed_huge),
        ("unclosed 256 KiB \\u{...}", &unclosed_huge),
    ] {
        let err = ii::parse_with_options(input, &tight_opts)
            .expect_err("huge malformed \\u{...} must be rejected cleanly");
        let msg = err.to_string();
        assert!(
            msg.len() <= 256,
            "{}: diagnostic must be O(1) bounded, got {} bytes: {}",
            label,
            msg.len(),
            &msg[..msg.len().min(120)]
        );

        let lex_err = kikkoscript::compile(kikkoscript::Source::source(input))
            .expect_err("lexer must reject huge malformed \\u{...}");
        let lex_msg = lex_err.reason();
        assert!(
            lex_msg.len() <= 256,
            "{}: lexer diagnostic must be O(1) bounded, got {} bytes",
            label,
            lex_msg.len()
        );
    }

    // Short invalid escapes (<= 16 bytes) still include the offending snippet;
    // slightly over 16 bytes (e.g. 20 hex digits) uses the bounded static message.
    let short_err = ii::parse(r#""\u{1234567}""#).unwrap_err().to_string();
    assert!(short_err.contains("1234567"), "got: {short_err}");
    let mid_err = ii::parse(r#""\u{12345678901234567890}""#)
        .unwrap_err()
        .to_string();
    assert!(mid_err.len() <= 256 && !mid_err.contains("12345678901234567890"));
}
