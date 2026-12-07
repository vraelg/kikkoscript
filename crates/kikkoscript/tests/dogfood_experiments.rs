//! Phase 8c feature tests (`match` guards, Raku `Q:to/END/` heredocs, `#{expr}`
//! string interpolation, `str-bytes`/`str-scalars`/`str-graphemes`, `quote { ... }`
//! quasiquote) AND real-world dogfooding / Stage-2 HM vs. `Simple-Sub` split-test
//! programs (effect-based TOML parser, mini O'Doyle Rules, Kikko/Nix config
//! evaluator, JSON/`jq`-lite, metacircular DSL evaluator, and proptest HM soundness).

use kikkoscript::{
    compile_with_prelude, run, typecheck_with_prelude, typecheck_with_prelude_union, Data, Host,
    Source,
};
use proptest::prelude::*;

fn eval_kk(code: &str) -> Data {
    let mut host = Host::sandbox(200_000);
    host.eval_str(code)
        .unwrap_or_else(|e| panic!("KikkoScript evaluation failed:\n{}\nCode:\n{}", e, code))
}

#[test]
fn match_guards_semantics_exhaustiveness_and_typechecking() {
    let code = r#"
classify = n -> match n {
    | x if x < 0 -> "neg"
    | 0 -> "zero"
    | x if x % 2 == 0 -> "even"
    | _ -> "odd"
}

check-pair = p -> match p {
    | (a, b) if a == b -> "same"
    | (a, b) if a > b -> "gt"
    | _ -> "lt"
}

(classify (-5), classify 0, classify 8, classify 7, check-pair (3, 3), check-pair (9, 2), check-pair (1, 4))
"#;
    // Type-checks under BOTH HM and Simple-Sub.
    let hm = typecheck_with_prelude(Source::source(code)).expect("HM match guards");
    assert_eq!(
        hm.to_string(),
        "(String, String, String, String, String, String, String)"
    );
    let sub = typecheck_with_prelude_union(Source::source(code)).expect("Simple-Sub match guards");
    assert_eq!(
        sub.to_string(),
        "(String, String, String, String, String, String, String)"
    );

    assert_eq!(
        eval_kk(code),
        Data::tuple(vec![
            Data::String("neg".into()),
            Data::String("zero".into()),
            Data::String("even".into()),
            Data::String("odd".into()),
            Data::String("same".into()),
            Data::String("gt".into()),
            Data::String("lt".into()),
        ])
    );

    // Exhaustiveness: guarded wildcard alone MUST NOT count as exhaustive.
    let non_exhaustive = r#"
f = n -> match n {
    | x if x > 0 -> "pos"
}
f 1
"#;
    let err = typecheck_with_prelude(Source::source(non_exhaustive)).unwrap_err();
    assert!(
        err.to_string().contains("Non-exhaustive match"),
        "expected non-exhaustive error, got: {}",
        err
    );

    // Guard type check: non-Bool guard MUST be rejected by BOTH checkers.
    let bad_guard = r#"
f = n -> match n {
    | x if x + 1 -> "bad"
    | _ -> "ok"
}
f 1
"#;
    assert!(typecheck_with_prelude(Source::source(bad_guard)).is_err());
    assert!(typecheck_with_prelude_union(Source::source(bad_guard)).is_err());

    // Redundancy: guarded arm after unguarded catch-all is unreachable.
    let unreachable_guard = r#"
f = n -> match n {
    | _ -> "all"
    | x if x > 0 -> "dead"
}
f 1
"#;
    let err = typecheck_with_prelude(Source::source(unreachable_guard)).unwrap_err();
    assert!(err.to_string().contains("Unreachable match arm"));
}

#[test]
fn raku_heredocs_string_interpolation_and_utf8_graphemes() {
    let code = r#"
name = "Kikko"
port = 8080
greeting = "Hello, #{name}! Port=#{port + 1}, nested=#{if port > 8000 { "hi-#{name}" } else { "lo" }}"
escaped = "literal \#{not-interpolated}"

heredoc = Q:to/END/
    line one
      indented two
    line three
    END

# Explicit UTF-8 layers: bytes, scalars, and UAX #29 grapheme clusters.
family = "👨‍👩‍👧‍👦"
flags = "🇺🇸🇫🇷"
accented = "e\u0301"
crlf = "a\r\nb"

(
    greeting,
    escaped,
    heredoc,
    count (str-bytes "Hi"),
    count (str-scalars family),
    count (str-graphemes family),
    count (str-graphemes flags),
    count (str-graphemes crlf),
)
"#;
    // Note: use actual combining acute accent directly in Rust UTF-8 string
    let code = code.replace(r#""e\u0301""#, "\"e\u{0301}\"");
    let code = code.replace(
        "count (str-graphemes crlf),",
        "count (str-graphemes crlf), count (str-scalars accented), count (str-graphemes accented),",
    );

    let hm = typecheck_with_prelude(Source::source(&code)).expect("HM heredoc/interp/utf8");
    assert!(hm.to_string().starts_with("(String, String, String, Int, Int, Int"));
    let _sub =
        typecheck_with_prelude_union(Source::source(&code)).expect("Simple-Sub heredoc/interp/utf8");

    assert_eq!(
        eval_kk(&code),
        Data::tuple(vec![
            Data::String("Hello, Kikko! Port=8081, nested=hi-Kikko".into()),
            Data::String("literal #{not-interpolated}".into()),
            Data::String("line one\n  indented two\nline three".into()),
            Data::Integer(2), // "Hi" = 2 UTF-8 bytes
            Data::Integer(7), // 👨‍👩‍👧‍👦 = 7 Unicode scalars (4 people + 3 ZWJ)
            Data::Integer(1), // 👨‍👩‍👧‍👦 = 1 grapheme cluster.
            Data::Integer(2), // 🇺🇸🇫🇷 = 2 flag grapheme clusters.
            Data::Integer(3), // "a\r\nb" = 3 grapheme clusters ("a", "\r\n", "b")
            Data::Integer(2), // "e\u{0301}" = 2 Unicode scalars
            Data::Integer(1), // "e\u{0301}" = 1 grapheme cluster
        ])
    );
}

#[test]
fn interpolated_heredocs_raku_quotes_shell_effects_and_custom_interp_delimiters() {
    let code = r###"
host = "kikko.local"
port = 8080

# 1. Raku-style interpolated heredoc (`QQ:to/DELIM/`) with dedent, unescaped
#    quotes, and a multi-line `#{ ... }` splice containing a `conf` line that
#    must NOT terminate the heredoc early.
tpl = QQ:to/conf/
    [server]
    host = "#{host}"
      port = #{ {
        conf = port + 1
        conf
      } }
    escaped = "\#{literal}"
    conf

# 2. Congruent Raku balanced quotes (`Q{...}`, `Q(...)`, `Q<...>`) and custom `Q{={...}=}`
raw-bal = Q{ json { "k": "v" } and #{verbatim} }
raw-par = Q(nested (parens))
raw-ang = Q<tag <inner>>
raw-custom = Q{=={
line with "quotes" and {={nested}=} and #{verbatim}
}==}

# 3. Interpolated Raku quotes (`QQ{...}`, `QQ{={...}=}`)
interp-bal = QQ{ hi #{host} { raw } }
interp-custom = QQ{={
"#{host}": #{= ({ p: port }).p =}
}=}

# 4. Custom-delimiter interpolation `#{= expr =}` and `#{== expr ==}` inside normal strings
custom-interp = "a=#{= ({ x: 40 }).x + 2 =}, b=#{== "inner=}" ==}"

# 5. Capability-gated `Qx{...}` and injection-safe `QQx{...}` mocked via `handle`
evil = "foo'; rm -rf / #"
shell-mock = handle {
    r1 = Qx{ git status --short }
    r2 = QQx{ echo #{evil} }
    (r1, r2)
} {
    | Exec-Shell cmd -> resume ("cmd:" + cmd)
}

(tpl, raw-bal, raw-par, raw-ang, raw-custom, interp-bal, interp-custom, custom-interp, shell-mock)
"###;

    let hm = typecheck_with_prelude(Source::source(code)).expect("HM Raku quoting & Qx forms");
    assert_eq!(
        hm.to_string(),
        "(String, String, String, String, String, String, String, String, (String, String))"
    );
    let _sub =
        typecheck_with_prelude_union(Source::source(code)).expect("Simple-Sub Raku quoting forms");

    let formatted = kikkoscript::format_source(code).expect("formatter handles QQ:to, Q{=={, Qx{");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "formatting Raku quoting and Qx forms must be idempotent"
    );

    let expected = Data::tuple(vec![
        Data::string(
            "[server]\nhost = \"kikko.local\"\n  port = 8081\nescaped = \"#{literal}\"",
        ),
        Data::string(" json { \"k\": \"v\" } and #{verbatim} "),
        Data::string("nested (parens)"),
        Data::string("tag <inner>"),
        Data::string("line with \"quotes\" and {={nested}=} and #{verbatim}\n"),
        Data::string(" hi kikko.local { raw } "),
        Data::string("\"kikko.local\": 8080\n"),
        Data::string("a=42, b=inner=}"),
        Data::tuple(vec![
            Data::string("cmd: git status --short "),
            Data::string("cmd: echo 'foo'\\''; rm -rf / #' "),
        ]),
    ]);
    assert_eq!(eval_kk(code), expected);
    assert_eq!(eval_kk(&formatted), expected);

    // 6. Verify `Host::sandbox` denies `Qx{}` by default, while `Host::with_shell()`
    //    executes safely (including injection-proof `QQx{}`) and `Host::with_exec_allowlist`
    //    gates structured `Exec` calls.
    let mut sandbox = kikkoscript::Host::sandbox(100_000);
    assert!(
        sandbox.eval_str("Qx{ echo denied }").is_err(),
        "Host::sandbox must deny Qx{{}} without explicit shell capability"
    );

    let mut shell_host = kikkoscript::Host::new().with_shell();
    let payload_out: String = shell_host
        .eval_str_as(
            r#"
bad = "safe; echo INJECTED"
str-trim (QQx{ printf '%s' #{bad} })
"#,
        )
        .expect("Host::with_shell executes injection-safe QQx");
    assert_eq!(payload_out, "safe; echo INJECTED");

    let mut exec_host = kikkoscript::Host::new().with_exec_allowlist(["printf"]);
    let ok_exec: String = exec_host
        .eval_str_as(r#"Exec ["printf", "%s", "argv-ok"]"#)
        .expect("allowlisted Exec program succeeds");
    assert_eq!(ok_exec, "argv-ok");
    assert!(
        exec_host
            .eval_str(r#"Exec ["sh", "-c", "echo nope"]"#)
            .is_err(),
        "non-allowlisted Exec program must be denied"
    );
}

#[test]
fn quote_quasiquote_splicing_hygiene_and_metacircular_dsl() {
    let code = r#"
# 1. Clean `quote { ... }` macro with `$var` unquoting & hygiene:
#    Macro's `tmp` must NEVER capture caller's `tmp`
macro add-via-tmp = [expr] -> quote {
    tmp = $expr
    tmp + 10
}

# 2. `quote { ... }` with `..$list` token splicing:
macro call-with = [fn-tok, ..args] -> quote {
    $fn-tok ..$args
}

# 3. Tiny metacircular arithmetic/let-binding evaluator + DSL inside `.kk`
type Expr =
    | ENum Int
    | EVar String
    | EAdd (Expr, Expr)
    | EMul (Expr, Expr)
    | ELet (String, Expr, Expr)

eval-expr = (env, e) -> match e {
    | ENum n -> n
    | EVar k -> match map-get (env, k) {
        | Some v -> v
        | None -> 0
    }
    | EAdd (a, b) -> eval-expr (env, a) + eval-expr (env, b)
    | EMul (a, b) -> eval-expr (env, a) * eval-expr (env, b)
    | ELet (k, v, body) -> eval-expr (map-assoc (env, k, eval-expr (env, v)), body)
}

macro let-expr = [name, val, body] -> quote {
    ELet ($name, $val, $body)
}

tmp = 32
hyg-res = add-via-tmp tmp
spliced = call-with inc 41
prog = let-expr "x" (ENum 6) (EMul (EVar "x", EAdd (EVar "x", ENum 1)))
meta-res = eval-expr (map-empty (), prog)

(tmp, hyg-res, spliced, meta-res)
"#;
    let hm = typecheck_with_prelude(Source::source(code)).expect("HM quote + metacircular");
    assert_eq!(hm.to_string(), "(Int, Int, Int, Int)");
    let sub =
        typecheck_with_prelude_union(Source::source(code)).expect("Simple-Sub quote + metacircular");
    assert_eq!(sub.to_string(), "(Int, Int, Int, Int)");

    assert_eq!(
        eval_kk(code),
        Data::tuple(vec![
            Data::Integer(32), // caller `tmp` untouched by macro's hygienic `tmp`
            Data::Integer(42), // 32 + 10
            Data::Integer(42), // inc 41 via `..$args` splice
            Data::Integer(42), // let x = 6 in x * (x + 1) = 42
        ])
    );
}

/// Experiment #3: Pure-`.kk` effect-based TOML parser from scratch.
/// Parses sections, strings, ints, booleans, flat string arrays, and comments
/// using `Q:to/TOML/`, algebraic effects (`effect Parse-Error`), and `match` guards.
#[test]
fn experiment_03_pure_kk_effect_based_toml_parser_hm_and_simplesub() {
    let code = r##"
type TomlVal =
    | TStr String
    | TInt Int
    | TBool Bool
    | TArr [TomlVal]

strip-quotes = s -> {
    t = str-trim s
    n = str-len t
    if (and (n >= 2) (and (str-starts-with (t, "\"")) (str-ends-with (t, "\"")))) {
        str-slice (t, 1, n - 1)
    } else {
        raise (Parse-Error "Expected quoted string: #{t}")
    }
}

parse-val = raw -> {
    t = str-trim raw
    match t {
        | "true" -> TBool True
        | "false" -> TBool False
        | s if str-starts-with (s, "\"") -> TStr (strip-quotes s)
        | s if str-starts-with (s, "[") -> {
            n = str-len s
            inner = str-trim (str-slice (s, 1, n - 1))
            if str-is-empty inner {
                TArr []
            } else {
                parts = str-split (inner, ",")
                TArr (map (parse-val, parts))
            }
        }
        | s -> match parse-int s {
            | Ok n -> TInt n
            | Err _ -> raise (Parse-Error "Invalid TOML value: #{s}")
        }
    }
}

parse-toml = text -> {
    lines = str-lines text
    go = (section, acc, remaining) -> match remaining {
        | [] -> acc
        | [line, ..rest] -> {
            t = str-trim line
            match t {
                | "" -> go (section, acc, rest)
                | s if str-starts-with (s, "#") -> go (section, acc, rest)
                | s if str-starts-with (s, "[") -> {
                    n = str-len s
                    sec = str-trim (str-slice (s, 1, n - 1))
                    go (sec, acc, rest)
                }
                | s -> {
                    parts = str-split (s, "=")
                    match parts {
                        | [k, v] -> {
                            key = if str-is-empty section {
                                str-trim k
                            } else {
                                "#{section}.#{str-trim k}"
                            }
                            go (section, map-assoc (acc, key, parse-val v), rest)
                        }
                        | _ -> raise (Parse-Error "Malformed TOML line: #{s}")
                    }
                }
            }
        }
    }
    go ("", map-empty (), lines)
}

sample = Q:to/TOML/
    # Kikko deployment manifest
    name = "kikko-edge"

    [server]
    host = "127.0.0.1"
    port = 8080
    tls = true
    tags = ["nix", "edge", "prod"]
    TOML

parsed = handle (Ok (parse-toml sample)) {
    | Parse-Error msg -> Err msg
}

match parsed {
    | Ok tbl -> (
        map-get (tbl, "name"),
        map-get (tbl, "server.port"),
        map-get (tbl, "server.tls"),
        map-get (tbl, "server.tags"),
    )
    | Err _ -> (None, None, None, None)
}
"##;

    // Verify BOTH HM and Simple-Sub type-check this entire real TOML parser.
    let _hm = typecheck_with_prelude(Source::source(code)).expect("HM TOML parser");
    let _sub = typecheck_with_prelude_union(Source::source(code)).expect("Simple-Sub TOML parser");

    assert_eq!(
        eval_kk(code),
        Data::tuple(vec![
            Data::label("Some", Data::label("TStr", Data::String("kikko-edge".into()))),
            Data::label("Some", Data::label("TInt", Data::Integer(8080))),
            Data::label("Some", Data::label("TBool", Data::Boolean(true))),
            Data::label(
                "Some",
                Data::label(
                    "TArr",
                    Data::list(vec![
                        Data::label("TStr", Data::String("nix".into())),
                        Data::label("TStr", Data::String("edge".into())),
                        Data::label("TStr", Data::String("prod".into())),
                    ])
                )
            ),
        ])
    );
}

/// Experiment #5 & #9 & #14: Mini O'Doyle Rules (HM closed ADT vs. Simple-Sub
/// open record unions), Kikko/Nix config evaluator, and JSON/`jq`-lite query.
#[test]
fn experiments_05_09_14_rules_nix_config_and_jq_lite_split_test() {
    // --- Experiment #5 (Mini O'Doyle Rules, HM nominal Fact ADT version) -----
    let rules_hm = r#"
type Fact =
    | Player { id: Int, hp: Int }
    | Damage { target: Int, amount: Int }

fire-rules = facts -> {
    total-dmg = target-id -> fold (0, ((acc, f) -> match f {
        | Damage { target: t, amount: amt } if t == target-id -> acc + amt
        | _ -> acc
    }), facts)

    keep (f -> match f {
        | Player { id: pid, hp: php } -> Some { id: pid, remaining-hp: max (0, php - total-dmg pid) }
        | Damage _ -> None
    }, facts)
}

fire-rules [
    Player { id: 1, hp: 100 },
    Damage { target: 1, amount: 30 },
    Damage { target: 1, amount: 25 },
    Player { id: 2, hp: 50 },
]
"#;
    let hm_ty = typecheck_with_prelude(Source::source(rules_hm)).expect("HM O'Doyle Rules");
    assert_eq!(hm_ty.to_string(), "[{ id: Int, remaining-hp: Int }]");
    let _sub_ty =
        typecheck_with_prelude_union(Source::source(rules_hm)).expect("Simple-Sub O'Doyle Rules");
    let res = eval_kk(rules_hm);
    assert!(res.to_string().contains("remaining-hp: 45"));
    assert!(res.to_string().contains("remaining-hp: 50"));

    // --- Experiment #9 (Kikko / NixOS Config Module Evaluator) ---------------
    let nix_cfg = r#"
enable-tls = cfg -> { ..cfg, tls: True, port: if cfg.port == 80 { 443 } else { cfg.port } }
base = { host: "kikko.local", port: 80, tls: False, workers: 4 }
prod = enable-tls base
(prod.host, prod.port, prod.tls, prod.workers)
"#;
    let hm_nix = typecheck_with_prelude(Source::source(nix_cfg)).expect("HM Nix config");
    assert_eq!(hm_nix.to_string(), "(String, Int, Bool, Int)");
    let sub_nix = typecheck_with_prelude_union(Source::source(nix_cfg))
        .expect("Simple-Sub with polar RecordOverlay preserves untouched fields");
    assert_eq!(sub_nix.to_string(), "(String, Int, Bool, Int)");
    assert_eq!(
        eval_kk(nix_cfg),
        Data::tuple(vec![
            Data::String("kikko.local".into()),
            Data::Integer(443),
            Data::Boolean(true),
            Data::Integer(4),
        ])
    );

    // --- Experiment #14 (JSON / `jq`-lite path query evaluator) --------------
    let jq_code = r#"
type Json =
    | JNull
    | JBool Bool
    | JInt Int
    | JStr String
    | JArr [Json]
    | JObj (Map String Json)

jq-step = (node, seg) -> match node {
    | JObj m -> map-get (m, seg)
    | JArr xs -> match parse-int seg {
        | Ok idx -> if (and (idx >= 0) (idx < count xs)) {
            Some (nth (idx, xs))
        } else {
            None
        }
        | Err _ -> None
    }
    | _ -> None
}

jq-path = (root, path) -> {
    segs = filter (s -> not (str-is-empty s), str-split (path, "."))
    go = (cur, rem) -> match rem {
        | [] -> Some cur
        | [s, ..rest] -> match jq-step (cur, s) {
            | Some next -> go (next, rest)
            | None -> None
        }
    }
    go (root, segs)
}

doc = JObj (map-from [
    ("service", JObj (map-from [
        ("name", JStr "kikkod"),
        ("ports", JArr [JInt 8080, JInt 8443]),
    ])),
])

(jq-path (doc, ".service.name"), jq-path (doc, ".service.ports.1"), jq-path (doc, ".service.missing"))
"#;
    let _hm_jq = typecheck_with_prelude(Source::source(jq_code)).expect("HM jq-lite");
    let _sub_jq = typecheck_with_prelude_union(Source::source(jq_code)).expect("Simple-Sub jq-lite");
    assert_eq!(
        eval_kk(jq_code),
        Data::tuple(vec![
            Data::label("Some", Data::label("JStr", Data::String("kikkod".into()))),
            Data::label("Some", Data::label("JInt", Data::Integer(8443))),
            Data::label("None", Data::Unit),
        ])
    );
}

// Property-based HM soundness suite (Pierce / TAPL progress & preservation):
// Fuzz generated programs combining `mut`, generics, `RecordUpdate`, `match`
// guards, and `handle`, proving every well-typed program NEVER triggers a
// runtime `Type` error.
proptest! {
    #![proptest_config(ProptestConfig::with_cases(40))]

    #[test]
    fn proptest_hm_soundness_mut_generics_record_update_guards_and_handle(
        a in -50i64..50i64,
        b in -50i64..50i64,
        use_handle in any::<bool>(),
        flip_guard in any::<bool>(),
    ) {
        let guard_op = if flip_guard { ">=" } else { "<" };
        let body = if use_handle {
            format!(
                r#"
effect Bump
id = x -> x
bump-rec = r -> {{ ..r, x: r.x + Bump 1 }}
mut acc = {a}
res = handle {{
    r0 = {{ x: id {a}, tag: id "ok" }}
    r1 = bump-rec r0
    acc := acc + r1.x
    match r1.x {{
        | n if n {guard_op} {b} -> r1.tag
        | _ -> "alt"
    }}
}} {{
    | Bump d -> resume (d + {b})
}}
(acc, res)
"#,
                a = a,
                b = b,
                guard_op = guard_op,
            )
        } else {
            format!(
                r#"
id = x -> x
mut v = id {a}
r = {{ ..{{ x: v, label: "tag" }}, x: v + {b} }}
v := r.x
tag = match v {{
    | n if n {guard_op} 0 -> r.label
    | _ -> "other"
}}
(v, tag)
"#,
                a = a,
                b = b,
                guard_op = guard_op,
            )
        };

        let src = Source::source(&body);
        if typecheck_with_prelude(src.clone()).is_ok() {
            let closure = compile_with_prelude(src).expect("typed program must compile");
            let val = run(closure).expect("well-typed pure/handled program must not fail at runtime");
            prop_assert!(matches!(val, Data::Tuple(ref xs) if xs.len() == 2));
        }
    }
}

#[test]
fn record_pattern_punning_and_inline_macro_positions() {
    let src = r##"
# 1. All-punned, single-punned, mixed, and open-tail record patterns
{ host, port } = { host: "kikko.local", port: 8080, extra: True }
{ only-one } = { only-one: 99, other: "ignored" }
{ kind, amount: qty } = { kind: "gold", amount: 7 }
{ tag, .. } = { tag: "v1", sha: "abc" }

# 2. Punned record literals (mixed with explicit field) and punned record updates
bonus = 5
built = { host, port: port + 1, bonus }
updated = { ..built, port, extra: False }

# 3. Record pattern punning in lambdas, match arms, and match guards + inline `if and/or` macros.
sum-fields = { host, port } -> "#{host}:#{port}"
classify = rec -> match rec {
    | { target, amount } if and (amount > 0) (target != "") -> "ok:#{target}:#{amount}"
    | { target } if or (target == "boss") (target == "admin") -> "special:#{target}"
    | _ -> "skip"
}

# 4. Inline macros after `if`, `else`, and `defer` without extra parens.
mut trace = []
check-branch = (a, b, c) -> {
    defer when a { trace := [..trace, "cleaned"] }
    if and a b {
        "both"
    } else if or b c {
        "either"
    } else if-not c {
        "neither"
    } {
        "unreachable"
    }
}

# 5. Single-identifier `{ x }` in expression position STILL behaves as a block.
blk-val = if True { only-one } else { 0 }

(
    host,
    port,
    only-one,
    kind,
    qty,
    tag,
    built.port,
    updated.port,
    sum-fields updated,
    classify { target: "orc", amount: 12 },
    classify { target: "boss", amount: 0 },
    classify { target: "", amount: 5 },
    check-branch (True, True, False),
    check-branch (False, False, True),
    check-branch (False, False, False),
    trace,
    blk-val,
)
"##;

    typecheck_with_prelude(Source::source(src))
        .expect("record pattern punning & inline macros must type-check under HM");
    typecheck_with_prelude_union(Source::source(src))
        .expect("record pattern punning & inline macros must type-check under Simple-Sub");
    let res = eval_kk(src);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::String("kikko.local".into()),
            Data::Integer(8080),
            Data::Integer(99),
            Data::String("gold".into()),
            Data::Integer(7),
            Data::String("v1".into()),
            Data::Integer(8081),
            Data::Integer(8080),
            Data::String("kikko.local:8080".into()),
            Data::String("ok:orc:12".into()),
            Data::String("special:boss".into()),
            Data::String("skip".into()),
            Data::String("both".into()),
            Data::String("either".into()),
            Data::String("neither".into()),
            Data::list(vec![Data::String("cleaned".into())]),
            Data::Integer(99),
        ])
    );
}

#[test]
fn macro_hygiene_punning_guards_quote_block_splice_and_inline_commas() {
    let src = r#"
# 1. Record pattern punning `{ target }` inside a macro preserves field name `"target"`
#    while hygienically renaming the local binder so caller's `target` is untouched.
macro extract-target = [rec-expr] -> quote {
    { target, .. } = $rec-expr
    target + 1
}

# 2. Match arm guard inside a macro (`| x if is-even x -> ...`) must NOT rename `is-even`
macro even-or-zero = [val-expr] -> quote {
    match $val-expr {
        | x if is-even x -> x
        | _ -> 0
    }
}

# 3. Multi-line `..$lines` splicing inside `quote { ... }` blocks.
macro with-preamble = [extra] -> {
    lines = [
        [Iden "a", Op "=", Lit 10],
        [Iden "b", Op "=", Lit 30],
    ]
    quote {
        ..$lines
        a + b + $extra
    }
}

# 4. Literal `$$` escaping inside `quote` emits `Op "$"` cleanly, and
#    `quote { ... }` yields `Block` uniformly for both 1-line and multi-line blocks.
dollar-form = quote ($$)
is-dollar-op = match dollar-form {
    | Form [Op "$"] -> True
    | _ -> False
}
dollar-block-ok = match (quote { $$ }) {
    | Block [[Op "$"]] -> True
    | _ -> False
}
assert-eq (dollar-block-ok, True)
one-line-is-block = match (quote { a = 1 }) {
    | Block [[Iden "a", Op "=", Lit 1]] -> True
    | _ -> False
}
two-line-is-block = match (quote { a = 1; b = 2 }) {
    | Block [[Iden "a", Op "=", Lit 1], [Iden "b", Op "=", Lit 2]] -> True
    | _ -> False
}
assert-eq (one-line-is-block, True)
assert-eq (two-line-is-block, True)

target = 500
pun-res = extract-target { target: 41, other: "ignored" }
guard-even = even-or-zero 12
guard-odd = even-or-zero 7
spliced = with-preamble 2

# 5. Inline macro expansion stops at `,` inside tuples and works on record field values.
(fn-and, num) = (x -> and x True, 2)
rec = { a: and True False, b: or False True }

(target, pun-res, guard-even, guard-odd, spliced, is-dollar-op, fn-and True, fn-and False, num, rec.a, rec.b)
"#;

    typecheck_with_prelude(Source::source(src))
        .expect("macro hygiene/quote/inline fixes must type-check under HM");
    let res = eval_kk(src);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::Integer(500),
            Data::Integer(42),
            Data::Integer(12),
            Data::Integer(0),
            Data::Integer(42),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(false),
            Data::Integer(2),
            Data::Boolean(false),
            Data::Boolean(true),
        ])
    );
}

#[test]
fn raku_style_regexes_composable_record_grammars_actions_trace_and_redos_guard() {
    let code = r###"
# 1. Raku regexes (`Qr{...}`, `:i`, `:r`, `:s`, custom `Qr{={...}=}`, `%%` separators)
kv-rx: Regex = Qr:s{
    # Comments and insignificant whitespace work just like Raku
    $<key>=<ident> '=' $<nums>=[ [ <digit>+ ]+ %% ',' ]
}
hit = match regex-match (kv-rx, "ports = 80, 443, 8080,") {
    | Some m -> (map-get (m.captures, "key"), map-get (m.captures, "nums"))
    | None   -> (None, None)
}
ci-ok = match regex-match (Qr:i{ 'hello' }, "HeLLo world") {
    | Some m -> m.text
    | None   -> ""
}
custom-rx = Qr{={ 'a' '{' 'b' '}' }=}
custom-ok = match regex-match (custom-rx, "x a{b} y") {
    | Some m -> m.text
    | None   -> ""
}
all-nums = map (m -> m.text, regex-find-all (Qr:r{ <digit>+ }, "a12 b345 c6"))
replaced = regex-replace (Qr:r{ <digit>+ }, "p=80 q=443", "X")
is-rx-ok = and (is-regex kv-rx) (not (is-regex "not-a-regex"))

# 2. Composable record grammars + Leijen spread inheritance + pure `Actions`
base-grammar = {
    pair: Qr:s{ $<k>=<ident> '=' $<v>=<-[\n]>+ },
    top: Qr:s{ ^ <pair>+ $ },
}
# Inherit & extend via standard Leijen record spread `{ ..base-grammar, ... }`
ini-grammar = {
    ..base-grammar,
    header: Qr:s{ '[' $<name>=<ident> ']' },
    section: Qr:s{ <header> <pair>+ },
    top: Qr:s{ ^ <section>+ $ },
}

type Ini-Ast =
    | A-Pair (String, String)
    | A-Section (String, [Ini-Ast])
    | A-Doc [Ini-Ast]
    | A-Text String

ini-actions = {
    pair: ctx -> {
        k = match map-get (ctx.captures, "k") { | Some s -> s | None -> "" }
        v = match map-get (ctx.captures, "v") { | Some s -> str-trim s | None -> "" }
        A-Pair (k, v)
    },
    header: ctx -> match map-get (ctx.captures, "name") {
        | Some s -> A-Text s
        | None   -> A-Text ""
    },
    section: ctx -> {
        sec-name = match map-get (ctx.made, "header") {
            | Some [A-Text s, .._] -> s
            | _ -> ""
        }
        pairs = match map-get (ctx.made, "pair") {
            | Some ps -> ps
            | None    -> []
        }
        A-Section (sec-name, pairs)
    },
    top: ctx -> match map-get (ctx.made, "section") {
        | Some secs -> A-Doc secs
        | None      -> A-Doc []
    },
}

ini-input = Q:to/INI/
    [server]
    host = kikko.local
    port = 8080
    [db]
    pool = 16
    INI

parsed-ast = grammar-parse-with (ini-grammar, "top", ini-input, ini-actions, ctx -> A-Text ctx.text)
sec-summary = match parsed-ast {
    | Some (A-Doc [A-Section (s1, p1), A-Section (s2, p2)]) -> (s1, count p1, s2, count p2)
    | _ -> ("err", 0, "err", 0)
}

# 3. `grammar-trace` records step-by-step rule events for `@jnthn`-style debugging
(traced-match, trace-events) = grammar-trace (ini-grammar, "top", ini-input)
traced-ok = match traced-match { | Some _ -> True | None -> False }
trace-len-ok = count trace-events >= 10

# 4. Static left-recursion check catches zero-consumption cycles as a condition
bad-grammar = {
    expr: Qr{ <expr> '+' <digit> },
}
left-rec-caught = handle {
    _ = grammar-parse (bad-grammar, "expr", "1+2")
    False
} {
    | Condition (Grammar-Left-Recursion _) -> True
}

(hit, ci-ok, custom-ok, all-nums, replaced, is-rx-ok, sec-summary, traced-ok, trace-len-ok, left-rec-caught)
"###;

    let ty = kikkoscript::typecheck_with_prelude_hybrid(Source::source(code))
        .expect("Raku regexes, record grammars, Actions, and trace must type-check");
    assert!(ty.to_string().starts_with("("));

    let formatted = kikkoscript::format_source(code).expect("formatter handles Qr{} and Qr{={}=}");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "formatting Qr{{}} regexes must be idempotent"
    );

    let res = eval_kk(code);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::tuple(vec![
                Data::label("Some", Data::string("ports")),
                Data::label("Some", Data::string("80, 443, 8080,")),
            ]),
            Data::string("HeLLo"),
            Data::string("a{b}"),
            Data::list(vec![
                Data::string("12"),
                Data::string("345"),
                Data::string("6"),
            ]),
            Data::string("p=X q=X"),
            Data::Boolean(true),
            Data::tuple(vec![
                Data::string("server"),
                Data::Integer(2),
                Data::string("db"),
                Data::Integer(1),
            ]),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 5. ReDoS protection: pathological backtracking halts cleanly at Fiber step_budget
    let mut sandbox = kikkoscript::Host::sandbox(5_000);
    let redos_err = sandbox
        .eval_str(r#"regex-match (Qr{ 'a'* 'a'* 'a'* 'a'* 'a'* 'b' }, "aaaaaaaaaaaaaaaaaaaaaaaaaac")"#)
        .expect_err("pathological backtracking must halt cleanly inside Host::sandbox");
    assert!(
        redos_err.to_string().contains("StepBudget"),
        "expected StepBudget error on ReDoS input, got: {}",
        redos_err
    );
}
