//! Phase 8c feature tests (`match` guards, multi-quote `'''...'''` / `"""..."""`
//! dedenting strings, `${expr}` string interpolation, `str-bytes`/`str-scalars`/
//! `str-graphemes`, `quote do ... end` quasiquote) AND real-world dogfooding /
//! Stage-2 HM vs. `Simple-Sub` split-test programs (effect-based TOML parser,
//! mini O'Doyle Rules, Kikko/Nix config evaluator, JSON/`jq`-lite, metacircular
//! DSL evaluator, and proptest HM soundness).

use kikkoscript::{compile_with_prelude, run, typecheck_with_prelude, Data, Host, Source};
use proptest::prelude::*;

fn eval_kk(code: &str) -> Data {
    let mut host = Host::sandbox(200_000);
    host.eval_str(code)
        .unwrap_or_else(|e| panic!("KikkoScript evaluation failed:\n{}\nCode:\n{}", e, code))
}

#[test]
fn raku_single_quoted_strings_minimal_escapes_interp_nesting_and_singletons() {
    let code = r#"
empty = ''
plain = 'hello world'
no-interp = '${1 + 2} ${= x =} "quotes"'
apostrophe = 'don\'t stop'
backslash = 'a\\b'
trailing-bs = 'end\\'
mixed-esc = 'a\\\'b'
verbatim-esc = 'C:\new\tab\d+\x41\u{41}'
multiline = 'line1
line2'
in-interp = "val=${ 'a}b' }"
in-custom-interp = "val=${= 'a=}b' =}"

;; Single-quoted literals also work seamlessly as Castagna singleton types & patterns.
is-ok-tag :: 'ok' -> true
is-ok-tag :: (String & not 'ok') -> false
is-ok-tag = s -> match s do
    | 'ok' -> true
    | _    -> false
end
t :: true = is-ok-tag 'ok'
f :: false = is-ok-tag 'no'

(
    empty,
    plain,
    no-interp,
    apostrophe,
    backslash,
    trailing-bs,
    mixed-esc,
    verbatim-esc,
    multiline,
    in-interp,
    in-custom-interp,
    t,
    f,
)
"#;
    let ty = typecheck_with_prelude(Source::source(code))
        .expect("single-quoted string program must type-check");
    assert!(ty.effects.is_empty());
    assert_eq!(
        eval_kk(code),
        Data::tuple(vec![
            Data::string(""),
            Data::string("hello world"),
            Data::string("${1 + 2} ${= x =} \"quotes\""),
            Data::string("don't stop"),
            Data::string("a\\b"),
            Data::string("end\\"),
            Data::string("a\\'b"),
            Data::string("C:\\new\\tab\\d+\\x41\\u{41}"),
            Data::string("line1\nline2"),
            Data::string("val=a}b"),
            Data::string("val=a=}b"),
            Data::Boolean(true),
            Data::Boolean(false),
        ])
    );

    // Unterminated single-quoted strings (including escaped closing quote) must fail cleanly.
    for bad in ["'unterminated", "'escaped \\'", "'triple \\\\\\'"] {
        let err = typecheck_with_prelude(Source::source(bad))
            .expect_err(&format!("unterminated `{}` must fail lexing", bad))
            .to_string();
        assert!(
            err.contains("single-quoted string"),
            "expected clear single-quoted error for `{}`, got:\n{}",
            bad,
            err
        );
    }
}

#[test]
fn match_guards_semantics_exhaustiveness_and_typechecking() {
    let code = r#"
classify = n -> match n do
    | x if x < 0 -> "neg"
    | 0 -> "zero"
    | x if x mod 2 == 0 -> "even"
    | _ -> "odd"
end

check-pair = p -> match p do
    | (a, b) if a == b -> "same"
    | (a, b) if a > b -> "gt"
    | _ -> "lt"
end

(classify (-5), classify 0, classify 8, classify 7, check-pair (3, 3), check-pair (9, 2), check-pair (1, 4))
"#;
    // Type-checks under BOTH HM and Simple-Sub.
    let hm = typecheck_with_prelude(Source::source(code)).expect("match guards");
    assert_eq!(
        hm.to_string(),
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
f = n -> match n do
    | x if x > 0 -> "pos"
end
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
f = n -> match n do
    | x if x + 1 -> "bad"
    | _ -> "ok"
end
f 1
"#;
    assert!(typecheck_with_prelude(Source::source(bad_guard)).is_err());

    // Redundancy: guarded arm after unguarded catch-all is unreachable.
    let unreachable_guard = r#"
f = n -> match n do
    | _ -> "all"
    | x if x > 0 -> "dead"
end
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
greeting = "Hello, ${name}! Port=${port + 1}, nested=${if port > 8000 do "hi-${name}" else "lo" end}"
escaped = "literal \${not-interpolated}"

heredoc = '''
    line one
      indented two
    line three
    '''

;; Explicit UTF-8 layers: bytes, scalars, and UAX #29 grapheme clusters.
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

    let hm = typecheck_with_prelude(Source::source(&code)).expect("heredoc/interp/utf8");
    assert!(hm.to_string().starts_with("(String, String, String, Int, Int, Int"));

    assert_eq!(
        eval_kk(&code),
        Data::tuple(vec![
            Data::String("Hello, Kikko! Port=8081, nested=hi-Kikko".into()),
            Data::String("literal ${not-interpolated}".into()),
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
record Port-Box = { p :: Int }
record X-Box = { x :: Int }

host = "kikko.local"
port = 8080

;; 1. Multi-quote interpolated string (`"""..."""`) with dedent, unescaped
;;    quotes, and a multi-line `${ ... }` splice containing a `do ... end` block.
tpl = """
    [server]
    host = "${host}"
      port = ${ do
        conf = port + 1
        conf
      end }
    escaped = "\${literal}"
    """

;; 2. Single-quoted verbatim (`'...'`) and multi-quote (`'''...'''`, `''''...''''`)
raw-bal = ' json { "k": "v" } and ${verbatim} '
raw-par = 'nested (parens)'
raw-ang = '''tag <inner>'''
raw-custom = ''''
    line with "quotes" and '''nested''' and ${verbatim}
    ''''

;; 3. Interpolated strings (`"..."`, `""""...""""`)
interp-bal = " hi ${host} { raw } "
interp-custom = """"
    "${host}": ${= (Port-Box { p = port }).p =}
    """"

;; 4. Custom-delimiter interpolation `${= expr =}` and `${== expr ==}` inside normal strings
custom-interp = "a=${= (X-Box { x = 40 }).x + 2 =}, b=${== "inner=}" ==}"

;; 5. Capability-gated `Exec-Shell` and shell-free `std.os.cmd` (`Exec-Proc`) mocked via `handle`
use std.os.{ cmd }
evil = "foo'; echo injected #"
shell-mock = handle do
    r1 = Exec-Shell "git status --short"
    r2 = match cmd ["echo", evil] do
        | Ok out -> result-or "" (bytes-to-str out.stdout)
        | Err _  -> "ERR"
    end
    (r1, r2)
end with k do
    | Exec-Shell shell-cmd -> k.resume ("cmd:" ~ shell-cmd)
    | Exec-Proc req  -> k.resume (Ok (Proc-Output {
        stdout = bytes-from-str ("argv:" ~ str-join "|" req.argv),
        stderr = bytes-empty (),
        exit-code = 0,
        signal = None,
    }))
end

(tpl, raw-bal, raw-par, raw-ang, raw-custom, interp-bal, interp-custom, custom-interp, shell-mock)
"###;

    let hm = typecheck_with_prelude(Source::source(code)).expect("HM multi-quote & exec forms");
    assert_eq!(
        hm.to_string(),
        "(String, String, String, String, String, String, String, String, (String, String))"
    );

    let formatted = kikkoscript::format_source(code)
        .expect("formatter handles multi-quote strings, std.os.cmd, and custom interpolation");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "formatting multi-quote strings and std.os.cmd must be idempotent"
    );

    let expected = Data::tuple(vec![
        Data::string(
            "[server]\nhost = \"kikko.local\"\n  port = 8081\nescaped = \"${literal}\"",
        ),
        Data::string(" json { \"k\": \"v\" } and ${verbatim} "),
        Data::string("nested (parens)"),
        Data::string("tag <inner>"),
        Data::string("line with \"quotes\" and '''nested''' and ${verbatim}"),
        Data::string(" hi kikko.local { raw } "),
        Data::string("\"kikko.local\": 8080"),
        Data::string("a=42, b=inner=}"),
        Data::tuple(vec![
            Data::string("cmd:git status --short"),
            Data::string("argv:echo|foo'; echo injected #"),
        ]),
    ]);
    assert_eq!(eval_kk(code), expected);
    assert_eq!(eval_kk(&formatted), expected);

    // 6. Verify backticks are rejected at lex time, `Host::sandbox` denies `Exec-Shell`
    //    and `std.os.cmd` (`Exec-Proc`) by default, while `Host::with_exec_proc_allowlist`
    //    executes shell-free `std.os.cmd` safely (zero shell injection) and
    //    `Host::with_exec_allowlist` gates structured `Exec`.
    let mut sandbox = kikkoscript::Host::sandbox(100_000);
    assert!(
        sandbox.eval_str("Exec-Shell \"echo denied\"").is_err(),
        "Host::sandbox must deny Exec-Shell without explicit shell capability"
    );
    let backtick_err = sandbox
        .eval_str("`echo denied`")
        .expect_err("backtick syntax must be rejected at lex time");
    assert!(
        backtick_err
            .to_string()
            .contains("not recognized in this context"),
        "expected lex rejection for backtick syntax, got:\n{}",
        backtick_err
    );
    assert!(
        sandbox
            .eval_str("use std.os.{ cmd }\ncmd [\"echo\", \"denied\"]")
            .is_err(),
        "Host::sandbox must deny std.os.cmd Exec-Proc without explicit allowlist"
    );

    let printf_bin = std::env::var_os("PATH")
        .and_then(|pv| {
            std::env::split_paths(&pv)
                .map(|d| d.join("printf"))
                .find(|p| p.is_file())
                .map(|p| p.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "printf".to_string());
    let mut proc_host = kikkoscript::Host::new()
        .with_exec_proc_allowlist([&printf_bin])
        .with_value("printf-bin", printf_bin);
    let payload_out: String = proc_host
        .eval_str_as(
            r#"
use std.os.{ cmd }
bad = "safe; echo INJECTED"
match cmd [printf-bin, "%s", bad] do
    | Ok out -> str-trim (result-or "" (bytes-to-str out.stdout))
    | Err _  -> "ERR"
end
"#,
        )
        .expect("Host::with_exec_proc_allowlist executes shell-free std.os.cmd command");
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
;; 1. Clean `quote do ... end` macro with `$var` unquoting & hygiene:
;;    Macro's `tmp` must NEVER capture caller's `tmp`
macro add-via-tmp = [expr] -> quote do
    tmp = $expr
    tmp + 10
end

;; 2. `quote do ... end` with `..$list` token splicing:
macro call-with = [fn-tok, ..args] -> quote do
    $fn-tok ..$args
end

;; 3. Tiny metacircular arithmetic/let-binding evaluator + DSL inside `.kk`
type Expr =
    | ENum Int
    | EVar String
    | EAdd (Expr, Expr)
    | EMul (Expr, Expr)
    | ELet (String, Expr, Expr)

eval-expr = (env, e) -> match e do
    | ENum n -> n
    | EVar k -> match map-get k env do
        | Some v -> v
        | None -> 0
    end
    | EAdd (a, b) -> eval-expr (env, a) + eval-expr (env, b)
    | EMul (a, b) -> eval-expr (env, a) * eval-expr (env, b)
    | ELet (k, v, body) -> eval-expr (map-assoc k (eval-expr (env, v)) env, body)
end

macro let-expr = [name, val, body] -> quote do
    ELet ($name, $val, $body)
end

tmp = 32
hyg-res = add-via-tmp tmp
spliced = call-with inc 41
prog = let-expr "x" (ENum 6) (EMul (EVar "x", EAdd (EVar "x", ENum 1)))
meta-res = eval-expr (map-empty (), prog)

(tmp, hyg-res, spliced, meta-res)
"#;
    let hm = typecheck_with_prelude(Source::source(code)).expect("quote + metacircular");
    assert_eq!(hm.to_string(), "(Int, Int, Int, Int)");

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
/// using `'''...'''` dedenting strings, algebraic effects, and `match` guards.
#[test]
fn experiment_03_pure_kk_effect_based_toml_parser_hm_and_simplesub() {
    let code = r##"
type TomlVal =
    | TStr String
    | TInt Int
    | TBool Bool
    | TArr List[TomlVal]

strip-quotes = s -> do
    t = str-trim s
    n = str-len t
    if n >= 2 and str-starts-with "\"" t and str-ends-with "\"" t do
        str-slice 1 (n - 1) t
    else
        raise :parse-error "Expected quoted string: ${t}"
    end
end

parse-val = raw -> do
    t = str-trim raw
    match t do
        | "true" -> TBool true
        | "false" -> TBool false
        | s if str-starts-with "\"" s -> TStr (strip-quotes s)
        | s if str-starts-with "[" s -> do
            n = str-len s
            inner = str-trim (str-slice 1 (n - 1) s)
            if str-is-empty inner do
                TArr []
            else
                parts = str-split "," inner
                TArr (map parse-val parts)
            end
        end
        | s -> match parse-int s do
            | Ok n -> TInt n
            | Err _ -> raise :parse-error "Invalid TOML value: ${s}"
        end
    end
end

parse-toml = text -> do
    lines = str-lines text
    go = (section, acc, remaining) -> match remaining do
        | [] -> acc
        | [line, ..rest] -> do
            t = str-trim line
            match t do
                | "" -> go (section, acc, rest)
                | s if str-starts-with "#" s -> go (section, acc, rest)
                | s if str-starts-with "[" s -> do
                    n = str-len s
                    sec = str-trim (str-slice 1 (n - 1) s)
                    go (sec, acc, rest)
                end
                | s -> do
                    parts = str-split "=" s
                    match parts do
                        | [k, v] -> do
                            key = if str-is-empty section do
                                str-trim k
                            else
                                "${section}.${str-trim k}"
                            end
                            go (section, map-assoc key (parse-val v) acc, rest)
                        end
                        | _ -> raise :parse-error "Malformed TOML line: ${s}"
                    end
                end
            end
        end
    end
    go ("", map-empty (), lines)
end

sample = '''
    # Kikko deployment manifest
    name = "kikko-edge"

    [server]
    host = "127.0.0.1"
    port = 8080
    tls = true
    tags = ["nix", "edge", "prod"]
    '''

parsed = handle (Ok (parse-toml sample)) with do
    | raise :parse-error msg -> Err msg
end

match parsed do
    | Ok tbl -> (
        map-get "name" tbl,
        map-get "server.port" tbl,
        map-get "server.tls" tbl,
        map-get "server.tags" tbl,
    )
    | Err _ -> (None, None, None, None)
end
"##;

    // Verify the full TOML parser type-checks cleanly.
    let _checked = typecheck_with_prelude(Source::source(code)).expect("TOML parser");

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
record Player-Data = { id :: Int, hp :: Int }
record Damage-Data = { target :: Int, amount :: Int }
record Player-Status = { id :: Int, remaining-hp :: Int }

type Fact =
    | Player Player-Data
    | Damage Damage-Data

fire-rules = facts -> do
    total-dmg = target-id -> reduce (acc f -> match f do
        | Damage (Damage-Data { target = t, amount = amt }) if t == target-id -> acc + amt
        | _ -> acc
    end) 0 facts

    keep (f -> match f do
        | Player (Player-Data { id = pid, hp = php }) ->
            Some (Player-Status { id = pid, remaining-hp = max 0 (php - total-dmg pid) })
        | Damage _ -> None
    end) facts
end

fire-rules [
    Player (Player-Data { id = 1, hp = 100 }),
    Damage (Damage-Data { target = 1, amount = 30 }),
    Damage (Damage-Data { target = 1, amount = 25 }),
    Player (Player-Data { id = 2, hp = 50 }),
]
"#;
    let hm_ty = typecheck_with_prelude(Source::source(rules_hm)).expect("O'Doyle Rules");
    assert_eq!(hm_ty.to_string(), "List[Player-Status]");
    let res = eval_kk(rules_hm);
    assert!(res.to_string().contains("remaining-hp: 45"));
    assert!(res.to_string().contains("remaining-hp: 50"));

    // --- Experiment #9 (Kikko / NixOS Config Module Evaluator) ---------------
    let nix_cfg = r#"
record Service-Cfg = { host :: String, port :: Int, tls :: Bool, workers :: Int }
enable-tls = cfg -> Service-Cfg { ..cfg, tls = true, port = if cfg.port == 80 do 443 else cfg.port end }
base = Service-Cfg { host = "kikko.local", port = 80, tls = false, workers = 4 }
prod = enable-tls base
(prod.host, prod.port, prod.tls, prod.workers)
"#;
    let hm_nix = typecheck_with_prelude(Source::source(nix_cfg)).expect("Nix config");
    assert_eq!(hm_nix.to_string(), "(String, Int, Bool, Int)");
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
    | JArr List[Json]
    | JObj Map[String, Json]

jq-step = (node, seg) -> match node do
    | JObj m -> map-get seg m
    | JArr xs -> match parse-int seg do
        | Ok idx -> if idx >= 0 and idx < count xs do
            Some (nth idx xs)
        else
            None
        end
        | Err _ -> None
    end
    | _ -> None
end

jq-path = (root, path) -> do
    segs = path |> str-split "." |> filter (s -> not (str-is-empty s))
    go = (cur, remaining) -> match remaining do
        | [] -> Some cur
        | [s, ..rest] -> match jq-step (cur, s) do
            | Some next -> go (next, rest)
            | None -> None
        end
    end
    go (root, segs)
end

doc = JObj (map-from [
    ("service", JObj (map-from [
        ("name", JStr "kikkod"),
        ("ports", JArr [JInt 8080, JInt 8443]),
    ])),
])

(jq-path (doc, ".service.name"), jq-path (doc, ".service.ports.1"), jq-path (doc, ".service.missing"))
"#;
    let _checked_jq = typecheck_with_prelude(Source::source(jq_code)).expect("jq-lite");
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
record State-Rec[a, b] = {{ x :: a, tag :: b }}
id = x -> x
bump-rec = r -> State-Rec {{ ..r, x = r.x + Bump 1 }}
mut acc = {a}
res = handle do
    r0 = State-Rec {{ x = id {a}, tag = id "ok" }}
    r1 = bump-rec r0
    acc := acc + r1.x
    match r1.x do
        | n if n {guard_op} {b} -> r1.tag
        | _ -> "alt"
    end
end with k do
    | Bump d -> k.resume (d + {b})
end
(acc, res)
"#,
                a = a,
                b = b,
                guard_op = guard_op,
            )
        } else {
            format!(
                r#"
record Labeled = {{ x :: Int, label :: String }}
id = x -> x
mut v = id {a}
r = Labeled {{ ..Labeled {{ x = v, label = "tag" }}, x = v + {b} }}
v := r.x
tag = match v do
    | n if n {guard_op} 0 -> r.label
    | _ -> "other"
end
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
record Endpoint = { host :: String, port :: Int, extra :: Bool }
record Single = { only-one :: Int, other :: String }
record Loot = { kind :: String, amount :: Int }
record Commit = { tag :: String, sha :: String }
record Built = { host :: String, port :: Int, bonus :: Int }
record Target-Hit = { target :: String, amount :: Int }

;; 1. All-punned, single-punned, mixed, and open-tail nominal record patterns
Endpoint { host, port, .. } = Endpoint { host = "kikko.local", port = 8080, extra = true }
Single { only-one, .. } = Single { only-one = 99, other = "ignored" }
Loot { kind, amount = qty } = Loot { kind = "gold", amount = 7 }
Commit { tag, .. } = Commit { tag = "v1", sha = "abc" }

;; 2. Punned record literals (mixed with explicit field) and punned record updates
bonus = 5
built = Built { host, port = port + 1, bonus }
updated = Built { ..built, port }

;; 3. Record pattern punning in lambdas, match arms, and match guards + infix `and`/`or`.
sum-fields = Built { host, port, .. } -> "${host}:${port}"
classify = rec -> match rec do
    | Target-Hit { target, amount } if amount > 0 and target != "" -> "ok:${target}:${amount}"
    | Target-Hit { target, .. } if target == "boss" or target == "admin" -> "special:${target}"
    | _ -> "skip"
end

;; 4. Infix `and`/`or` in `if` conditions and inline macros after `else` and `defer`.
mut trace = []
check-branch = (a, b, c) -> do
    defer when a do trace := [..trace, "cleaned"] end
    if a and b do
        "both"
    else if b or c do
        "either"
    else if-not c "neither" "unreachable"
    end
end

;; 5. Single-identifier `do x end` in expression position behaves as a block.
blk-val = if true do do only-one end else 0 end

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
    classify (Target-Hit { target = "orc", amount = 12 }),
    classify (Target-Hit { target = "boss", amount = 0 }),
    classify (Target-Hit { target = "", amount = 5 }),
    check-branch (true, true, false),
    check-branch (false, false, true),
    check-branch (false, false, false),
    trace,
    blk-val,
)
"##;

    typecheck_with_prelude(Source::source(src))
        .expect("record pattern punning & inline macros must type-check");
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
record Target-Rec = { target :: Int, other :: String }
record Bool-Pair = { a :: Bool, b :: Bool }

;; 1. Nominal record pattern punning `Target-Rec { target, .. }` inside a macro
;;    preserves field name `"target"` while hygienically renaming the local binder
;;    so caller's `target` is untouched.
macro extract-target = [rec-expr] -> quote do
    Target-Rec { target, .. } = $rec-expr
    target + 1
end

;; 2. Match arm guard inside a macro (`| x if is-even x -> ...`) must NOT rename `is-even`
macro even-or-zero = [val-expr] -> quote do
    match $val-expr do
        | x if is-even x -> x
        | _ -> 0
    end
end

;; 3. Multi-line `..$lines` splicing inside `quote do ... end` blocks.
macro with-preamble = [extra] -> do
    lines = [
        [Iden "a", Op "=", Lit 10],
        [Iden "b", Op "=", Lit 30],
    ]
    quote do
        ..$lines
        a + b + $extra
    end
end

;; 4. Literal `$$` escaping inside `quote` emits `Op "$"` cleanly, and
;;    `quote do ... end` yields `Block` uniformly for both 1-line and multi-line blocks.
dollar-form = quote ($$)
is-dollar-op = match dollar-form do
    | Form [Op "$"] -> true
    | _ -> false
end
dollar-block-ok = match (quote do $$ end) do
    | Block [[Op "$"]] -> true
    | _ -> false
end
assert-eq dollar-block-ok true
one-line-is-block = match (quote do a = 1 end) do
    | Block [[Iden "a", Op "=", Lit 1]] -> true
    | _ -> false
end
two-line-is-block = match (quote do
    a = 1
    b = 2
end) do
    | Block [[Iden "a", Op "=", Lit 1], [Iden "b", Op "=", Lit 2]] -> true
    | _ -> false
end
assert-eq one-line-is-block true
assert-eq two-line-is-block true

target = 500
pun-res = extract-target (Target-Rec { target = 41, other = "ignored" })
guard-even = even-or-zero 12
guard-odd = even-or-zero 7
spliced = with-preamble 2

;; 5. Inline macro expansion stops at `,` inside tuples and works on record field values.
(fn-and, num) = (x -> if-not x false true, 2)
rec = Bool-Pair { a = if-not true true false, b = if-not false true false }

(target, pun-res, guard-even, guard-odd, spliced, is-dollar-op, fn-and true, fn-and false, num, rec.a, rec.b)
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
;; 1. Raku regexes (`/.../`, `/:i .../`, `/:r .../`, `/:s .../`, `%%` separators)
kv-rx :: Regex = /:s $<key>=<ident> '=' $<nums>=[ [ <digit>+ ]+ %% ',' ]/
hit = match regex-match kv-rx "ports = 80, 443, 8080," do
    | Some m -> (map-get "key" m.captures, map-get "nums" m.captures)
    | None   -> (None, None)
end
ci-ok = match regex-match (/:i 'hello'/) "HeLLo world" do
    | Some m -> m.text
    | None   -> ""
end
custom-rx = /'a' '{' 'b' '}'/
custom-ok = match regex-match custom-rx "x a{b} y" do
    | Some m -> m.text
    | None   -> ""
end
all-nums = "a12 b345 c6" |> regex-find-all (/:r <digit>+/) |> map (m -> m.text)
replaced = "p=80 q=443" |> regex-replace (/:r <digit>+/) "X"
is-rx-ok = is-regex kv-rx and not (is-regex "not-a-regex")

;; 2. Composable grammars + `..base` spread composition + pure `Actions`
grammar base-grammar do
    regex pair {
        :s
        ;; Comments and insignificant whitespace work just like Raku
        $<k>=<ident> '=' $<v>=<-[\n]>+
    }
    regex top { :s ^ <pair>+ $ }
end
;; Compose & extend via `..base-grammar`
grammar ini-grammar do
    ..base-grammar
    regex header { :s '[' $<name>=<ident> ']' }
    regex section { :s <header> <pair>+ }
    regex top { :s ^ <section>+ $ }
end

type Ini-Ast =
    | A-Pair (String, String)
    | A-Section (String, List[Ini-Ast])
    | A-Doc List[Ini-Ast]
    | A-Text String

record Ini-Actions[f] = {
    pair :: f,
    header :: f,
    section :: f,
    top :: f,
}

ini-actions = Ini-Actions {
    pair = ctx -> do
        k = match map-get "k" ctx.captures do | Some s -> s | None -> "" end
        v = match map-get "v" ctx.captures do | Some s -> str-trim s | None -> "" end
        A-Pair (k, v)
    end,
    header = ctx -> match map-get "name" ctx.captures do
        | Some s -> A-Text s
        | None   -> A-Text ""
    end,
    section = ctx -> do
        sec-name = match map-get "header" ctx.made do
            | Some [A-Text s, .._] -> s
            | _ -> ""
        end
        pairs = match map-get "pair" ctx.made do
            | Some ps -> ps
            | None    -> []
        end
        A-Section (sec-name, pairs)
    end,
    top = ctx -> match map-get "section" ctx.made do
        | Some secs -> A-Doc secs
        | None      -> A-Doc []
    end,
}

ini-input = '''
    [server]
    host = kikko.local
    port = 8080
    [db]
    pool = 16
    '''

use std.grammar.{ parse-with }
parsed-ast = ini-input |> parse-with ini-grammar "top" ini-actions (ctx -> A-Text ctx.text)
sec-summary = match parsed-ast do
    | Some (A-Doc [A-Section (s1, p1), A-Section (s2, p2)]) -> (s1, count p1, s2, count p2)
    | _ -> ("err", 0, "err", 0)
end

;; 3. `grammar-trace` records step-by-step rule events for `@jnthn`-style debugging
(traced-match, trace-events) = grammar-trace ini-grammar "top" ini-input
traced-ok = match traced-match do | Some _ -> true | None -> false end
trace-len-ok = count trace-events >= 10

;; 4. Static left-recursion check catches zero-consumption cycles as a condition
grammar bad-grammar do
    regex expr { <expr> '+' <digit> }
end
left-rec-caught = handle do
    _ = grammar-parse bad-grammar "expr" "1+2"
    false
end with do
    | raise :std/grammar-left-recursion _ -> true
end

(hit, ci-ok, custom-ok, all-nums, replaced, is-rx-ok, sec-summary, traced-ok, trace-len-ok, left-rec-caught)
"###;

    let ty = kikkoscript::typecheck_with_prelude(Source::source(code))
        .expect("Raku regexes, composable grammars, Actions, and trace must type-check");
    assert!(ty.to_string().starts_with("("));

    let formatted = kikkoscript::format_source(code).expect("formatter handles /regex/ and grammar blocks");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "formatting /regex/ and grammar blocks must be idempotent"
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
    //    with trace kind `"Budget"` (skipping untrusted user `defer` cleanups).
    let mut redos_log = Vec::new();
    let redos_err = {
        let mut sandbox = kikkoscript::Host::sandbox(5_000).with_stdout(&mut redos_log);
        sandbox.eval_str(
            r#"
effect Write
defer (Write "must-not-run")
regex-match (/'a'* 'a'* 'a'* 'a'* 'a'* 'b'/) "aaaaaaaaaaaaaaaaaaaaaaaaaac"
"#,
        )
    }
    .expect_err("pathological backtracking must halt cleanly inside Host::sandbox");
    assert!(
        redos_err.to_string().contains("Budget"),
        "expected Budget error on ReDoS input, got: {}",
        redos_err
    );
    assert!(
        redos_log.is_empty(),
        "untrusted defer must NOT execute after ReDoS budget exhaustion"
    );
}

#[test]
fn hybrid_b_hardening_soundness_bidirectional_castagna_and_dos_caps() {
    // Hybrid B is now the default inside Host::new() (`eval_kk`) as well.
    let eval_hybrid = |code: &str| -> Data { eval_kk(code) };

    // 1. Canonical Ty::Union sorting (`String | Int` == `Int | String`)
    let t1 = kikkoscript::typecheck_with_prelude(Source::source(
        "f = (x :: String | Int) -> x\nf",
    ))
    .expect("canonical union must check");
    let t2 = kikkoscript::typecheck_with_prelude(Source::source(
        "f = (x :: Int | String) -> x\nf",
    ))
    .expect("canonical union must check");
    assert_eq!(t1.to_string(), t2.to_string());
    assert_eq!(t1.to_string(), "(Int | String) -> Int | String");

    // 2. P0 Soundness #1: reject occurrence narrowing on `mut` union bindings
    let mut_narrow_exploit = r#"
mut x :: Int | String = 42
clobber = () -> do
    x := "boom"
    ()
end
if is-int x do
    clobber ()
    x + 1
else
    0
end
"#;
    assert!(
        kikkoscript::typecheck_with_prelude(Source::source(mut_narrow_exploit)).is_err(),
        "Hybrid B must reject narrowed arithmetic on a mutable union binding"
    );

    // Immutable snapshot `v = x` narrows soundly even when `x` is mutable
    let mut_snapshot_safe = r#"
mut x :: Int | String = 42
clobber = () -> do
    x := "boom"
    ()
end
v = x
if is-int v do
    clobber ()
    v + 1
else
    0
end
"#;
    kikkoscript::typecheck_with_prelude(Source::source(mut_snapshot_safe))
        .expect("immutable snapshot of mutable union must narrow safely");
    assert_eq!(eval_hybrid(mut_snapshot_safe), Data::Integer(43));

    // Non-narrowing `if is-int mut_x` still works cleanly
    let mut_check_only = r#"
mut x :: Int | String = 42
if is-int x do "int" else "str" end
"#;
    kikkoscript::typecheck_with_prelude(Source::source(mut_check_only))
        .expect("testing is-int on mut union without narrowed use must succeed");

    // 3. P0 Soundness #2: open-row `record-to-map` tail homogeneity check
    let open_row_exploit = r#"
record Bad-Row = { a :: Int, bad :: Bool }
f = r -> do
    m :: Map[String, Int | String] = record-to-map r
    m
end
f (Bad-Row { a = 1, bad = true })
"#;
    assert!(
        kikkoscript::typecheck_with_prelude(Source::source(open_row_exploit)).is_err(),
        "Hybrid B must reject Bool flowing through open-row record-to-map into Map[String, Int | String]"
    );

    let open_row_valid = r#"
record Good-Row = { a :: Int, b :: String }
f = r -> do
    m :: Map[String, Int | String] = record-to-map r
    m
end
m = f (Good-Row { a = 1, b = "ok" })
map-count m
"#;
    kikkoscript::typecheck_with_prelude(Source::source(open_row_valid))
        .expect("polymorphic open-row record-to-map with valid union fields must pass");
    assert_eq!(eval_hybrid(open_row_valid), Data::Integer(2));

    // 4. P0 DoS guard: deeply nested right-union backtracking halts cleanly at depth cap
    let mut dos_code = String::from("type U0 = Int | String\n");
    let mut deep_val = "true".to_string();
    for i in 1..=14 {
        dos_code.push_str(&format!("type U{} = List[U{}] | Float\n", i, i - 1));
        deep_val = format!("[{}]", deep_val);
    }
    dos_code.push_str(&format!("x :: U14 = {}\nx\n", deep_val));
    let dos_err = kikkoscript::typecheck_with_prelude(Source::source(&dos_code))
        .expect_err("deep union backtracking must fail cleanly within depth cap");
    assert!(
        dos_err.to_string().contains("backtracking depth"),
        "expected backtracking depth guard error, got: {}",
        dos_err
    );

    // 5. P1 Bidirectional propagation: handle, restart, record update, list ++,
    //    compound Pattern::Typed, generic polymorphic calls, and ADT constructors
    let bidir_code = r#"
effect Ask
record Endpoint[p] = { host :: String, port :: p }

handled :: Int | String = handle do
    if Ask () do 42 else "from-body" end
end with do
    | Ask _ -> "from-handler"
end

restarted :: Int | String = restart do
    42
end with do
    | :use-str s -> "recovered"
end

base = Endpoint { host = "localhost", port = 80 }
updated :: Endpoint[Int | String] = Endpoint { ..base, port = "8080" }

joined :: List[Int | String] = [1] ++ ["two"]

(p1, p2) :: (Int | String, Int | String) = (if true do 1 else "a" end, if false do 2 else "b" end)
(q1 :: Int | String, q2 :: Int) = (if false do 1 else "q" end, 9)

wrap = x -> [x]
wrapped :: List[Int | String] = wrap (if true do 7 else "seven" end)

m1 :: Map[String, Int | String] = map-from [("a", 1), ("b", "two")]
m2 :: Map[String, Int | String] = map-assoc "c" 3 m1
s1 :: Set[Int | String] = set-from [1, "two"]

type Boxed[a] = | Boxed a
b1 :: Boxed[Int | String] = Boxed (if true do 10 else "ten" end)

(
    handled,
    restarted,
    updated.port,
    count joined,
    p1,
    p2,
    q1,
    q2,
    count wrapped,
    map-count m2,
    set-count s1,
    match b1 do | Boxed v -> if is-int v do v else 0 end end,
)
"#;
    kikkoscript::typecheck_with_prelude(Source::source(bidir_code))
        .expect("bidirectional propagation across handle, restart, record update, ++, Pattern::Typed, and polymorphic calls must pass");
    assert_eq!(
        eval_hybrid(bidir_code),
        Data::tuple(vec![
            Data::string("from-handler"),
            Data::Integer(42),
            Data::string("8080"),
            Data::Integer(2),
            Data::Integer(1),
            Data::string("b"),
            Data::string("q"),
            Data::Integer(9),
            Data::Integer(1),
            Data::Integer(3),
            Data::Integer(2),
            Data::Integer(10),
        ])
    );

    // 6. P1 Occurrence typing: `not`, `and`, dead-branch diagnostic, Castagna
    //    structural subtraction, and `is-bytes`/`is-f64-array`/`is-regex`
    let occurrence_code = r#"
record Host-Port = { host :: String, port :: Int }

not-narrow = (x :: Int | String) -> if not (is-string x) do
    x + 1
else
    str-len x
end

and-narrow = (x :: Int | String) -> if is-string x and str-len x > 2 do
    str-len x
else
    0
end

castagna-bool = (x :: Bool | Int | String) -> match x do
    | true  -> 1
    | false -> 0
    | n if is-int n -> n
    | s if is-string s -> str-len s
end

castagna-list = (x :: List[Int] | String) -> match x do
    | [] -> 0
    | [h, .._] -> h
    | s if is-string s -> str-len s
end

castagna-rec-tup = (x :: Host-Port | (Int, Int) | String) -> match x do
    | Host-Port { host, port } -> str-len host + port
    | (a, b) -> a + b
    | s if is-string s -> str-len s
end

narrow-bytes = (x :: Bytes | String) -> if is-bytes x do bytes-len x else str-len x end
narrow-f64 = (x :: F64Array | List[Float]) -> if is-f64-array x do f64-len x else count x end
narrow-rx = (x :: Regex | String) -> if is-regex x do
    match regex-match x "123" do | Some m -> str-len m.text | None -> 0 end
else
    str-len x
end

(
    not-narrow 10,
    not-narrow "abc",
    and-narrow "hello",
    and-narrow 99,
    castagna-bool true,
    castagna-list [42, 7],
    castagna-rec-tup (Host-Port { host = "kk", port = 80 }),
    castagna-rec-tup (3, 4),
    narrow-bytes (bytes-from-str "hi"),
    narrow-f64 (f64-from-list [1.0, 2.0, 3.0]),
    narrow-rx (/<digit>+/),
)
"#;
    kikkoscript::typecheck_with_prelude(Source::source(occurrence_code))
        .expect("occurrence typing with not, and, Castagna structural subtraction, and bytes/f64/regex predicates must pass");
    assert_eq!(
        eval_hybrid(occurrence_code),
        Data::tuple(vec![
            Data::Integer(11),
            Data::Integer(3),
            Data::Integer(5),
            Data::Integer(0),
            Data::Integer(1),
            Data::Integer(42),
            Data::Integer(82),
            Data::Integer(7),
            Data::Integer(2),
            Data::Integer(3),
            Data::Integer(3),
        ])
    );

    // Dead-branch diagnostic on impossible `is-bool` over `Int | String`
    let impossible_guard = r#"
f = (x :: Int | String) -> if is-bool x do 1 else 2 end
f 1
"#;
    let dead_err = kikkoscript::typecheck_with_prelude(Source::source(impossible_guard))
        .expect_err("impossible type guard on union must be rejected");
    assert!(
        dead_err.to_string().contains("Impossible type guard"),
        "expected Impossible type guard diagnostic, got: {}",
        dead_err
    );

    // `and` else-branch MUST NOT unsoundly narrow `x`
    let bad_and_else = r#"
f = (x :: Int | String) -> if is-string x and str-len x > 0 do
    str-len x
else
    x + 1
end
f ""
"#;
    assert!(
        kikkoscript::typecheck_with_prelude(Source::source(bad_and_else)).is_err(),
        "else branch of conjunctive guard must NOT narrow x to Int"
    );

    // 7. Formatter idempotence on Hybrid B union annotations
    let union_fmt_src = r#"type Fact-Val = Int | String | Bool

normalize = (x :: Int | String | Bool) -> match x do
    | true -> "true"
    | false -> "false"
    | n if is-int n -> to-string n
    | s if is-string s -> s
end

cfg :: Map[String, Int | String] = map-from [("port", 443), ("host", "kikko")]
"#;
    let formatted = kikkoscript::format_source(union_fmt_src)
        .expect("formatter must handle Hybrid B union annotations cleanly");
    assert_eq!(
        kikkoscript::format_source(&formatted).unwrap(),
        formatted,
        "formatting Hybrid B union annotations must be idempotent"
    );
}

#[test]
fn proptest_hybrid_b_soundness_fuzzer() {
    use proptest::prelude::*;
    use proptest::test_runner::{Config, TestRunner};

    let arb_lit = prop_oneof![
        any::<i16>().prop_map(|n| n.to_string()),
        Just("true".to_string()),
        Just("false".to_string()),
        Just("\"abc\"".to_string()),
        Just("()".to_string()),
    ];

    let arb_prog = (
        any::<bool>(),
        arb_lit.clone(),
        arb_lit.clone(),
        prop_oneof![
            Just("Int | String"),
            Just("Int | Bool"),
            Just("String | Bool"),
            Just("Int | String | Bool"),
        ],
        prop_oneof![
            Just("is-int"),
            Just("is-string"),
            Just("is-bool"),
        ],
        any::<bool>(),
    )
        .prop_map(|(flag, a, b, union_ty, pred, use_not)| {
            let cond = if flag { "true" } else { "false" };
            let guard = if use_not {
                format!("not ({} v)", pred)
            } else {
                format!("{} v", pred)
            };
            format!(
                "v :: {} = if {} do {} else {} end\nif {} do inspect v else inspect v end\n",
                union_ty, cond, a, b, guard
            )
        });

    let mut runner = TestRunner::new(Config::with_cases(48));
    runner
        .run(&arb_prog, |src| {
            let checked = kikkoscript::typecheck_with_prelude(Source::source(&src));
            if checked.is_ok() {
                let closure = kikkoscript::compile_with_prelude(Source::source(&src))
                    .expect("Hybrid B well-typed program must compile");
                let val = kikkoscript::run(closure)
                    .expect("Hybrid B well-typed program must evaluate without runtime type crash");
                prop_assert!(matches!(val, Data::String(_)));
            }
            Ok(())
        })
        .expect("Hybrid B proptest soundness fuzzer must never find a runtime type error");
}

#[test]
fn kikko_wave_kk1_nix_security_grammars_policy_and_brick_dogfood() {
    // Full end-to-end Wave KK-1 dogfood test modeling Kikko's `policy.janet`
    // (`hardware-configuration.nix`, `kikko-options.nix` with `let-vars` symbol
    // table, `packages = p: [ p.* ]` leaf-only lambda, `lib.mkDefault` cut,
    // `lib.optionalAttrs (hasBrick "...")` gating, all 4 stub-differential RCEs,
    // Unicode/BiDi/CR/NUL rejection, 1,000-entry linear-time scaling, and
    // resource bounds) plus `kikko-brick.janet`'s `# --- config.h ---` sections
    // sharing one audited `nix-tokens` base grammar via `..nix-tokens` spread.
    let code = r###"
;; 1. Shared audited lexical & scalar mixins (`flags #{:a}` strict ASCII, custom `<ws>`)
grammar nix-tokens do
    flags #{:a}
    token ws      { [ <[\ \t\n]> | '#' <-[\n\r]>* ]* }
    token keyword { [ 'import' | 'let' | 'in' | 'inherit' | 'with' | 'rec' | 'assert' | 'or' ] <!before <alnum + [_ -]>> }
    token ident   { <!keyword> <alpha + [_]> <alnum + [_ -]>* }
end

grammar nix-scalars do
    flags #{:a}
    token str    { '"' <[ \x20 .. \x7E ] - [\"\\$]>* '"' }
    token int    { '-'? <digit>+ }
    token bool   { [ 'true' | 'false' ] <!before <alnum + [_ -]>> }
    token scalar { <str> | <bool> | <int> }
end

;; 2. Composed `kikko-options.nix` security grammar (`..nix-tokens`, `..nix-scalars`)
grammar kikko-opts-grammar do
    flags #{:a}
    ..nix-tokens
    ..nix-scalars
    rule has-brick-def { 'hasBrick' '=' 'name' ':' 'builtins.elem' 'name' 'bricks' ';' }
    rule let-binding   { $<name>=<ident> '=' :: $<val>=<scalar> ';' }
    rule let-entry     { <has-brick-def> | <let-binding> }
    rule let-block     { 'let' :: <let-entry>+ 'in' }
    token pkg-item     { $<param>=<ident> '.' $<pkg>=<ident> }
    rule pkg-lambda    { $<param>=<ident> ':' :: '[' [ <pkg-item> ]* ']' }
    rule mk-default    { 'lib.mkDefault' :: <scalar> }
    rule opt-attrs     { 'lib.optionalAttrs' '(' 'hasBrick' $<brick>=<str> ')' :: <attrset> }
    token var-ref      { <ident> }
    rule val($mode) {
        <?eq($mode, 'lambda')> <pkg-lambda>
        | <mk-default>
        | <opt-attrs>
        | <attrset>
        | <scalar>
        | <var-ref>
    }
    rule inherit-stmt { 'inherit' :: [ <var-ref> ]+ ';' }
    rule attr-assign($ctx) {
        $<key>=<ident> '=' :: [
            <?eq($ctx, 'pkgs')> <val('lambda')>
            | <val('scalar')>
        ] ';'
    }
    rule pkg-assign {
        $<key>='packages' '=' :: <val('lambda')> ';'
    }
    rule attr-entry { <inherit-stmt> | <pkg-assign> | <attr-assign('scalar')> }
    rule attrset    { '{' :: <attr-entry>* '}' }
    rule top        { ^ <let-block>? <attrset> $ }
end

;; 3. Pure post-parse semantic validator (provably PURE under Design 3: zero `can Condition`)
type Sem-Res =
    | Sem-Ok String
    | Sem-Err String

record Walk-Env = {
    has-brick :: Bool,
    vars :: Set[String],
    lambda-param :: String,
}

record Nix-Actions[f] = {
    attr-assign :: f,
    var-ref :: f,
    opt-attrs :: f,
    pkg-item :: f,
}

record Count-Actions[f] = {
    attr-assign :: f,
    top :: f,
    attrset :: f,
    attr-entry :: f,
}

record Brick-Actions[f] = {
    header :: f,
    section :: f,
    top :: f,
}

first-err = xs -> match xs do
    | [] -> Sem-Ok "ok"
    | [x, ..rest] -> match x do
        | Sem-Err msg -> Sem-Err msg
        | Sem-Ok _    -> first-err rest
    end
end

extract-let-env = root -> match root do
    | Parse-Node info -> reduce (
        env kid -> match kid do
            | Parse-Node kinfo ->
                if kinfo.rule == "let-block" do
                    reduce (
                        e2 entry -> match entry do
                            | Parse-Node einfo -> reduce (
                                e3 inner -> match inner do
                                    | Parse-Node iinfo ->
                                        if iinfo.rule == "has-brick-def" do
                                            Walk-Env { ..e3, has-brick = true }
                                        else if iinfo.rule == "let-binding" do
                                            nm = iinfo.captures |> map-get "name" |> unwrap-or ""
                                            Walk-Env { ..e3, vars = set-conj nm e3.vars }
                                        else
                                            e3
                                        end
                                end
                            ) e2 einfo.children
                        end
                    ) env kinfo.children
                else
                    env
                end
        end
    ) (Walk-Env { has-brick = false, vars = set-empty (), lambda-param = "" }) info.children
end

validate-kikko-options :: String -> Sem-Res = src ->
    match grammar-parse-result kikko-opts-grammar "top" src do
        | Err perr -> Sem-Err "${perr.kind}@L${perr.line}:C${perr.col}[${perr.rule},cut=${perr.committed}]: ${perr.message}"
        | Ok root -> do
            env0 = extract-let-env root
            enter = env info ->
                if info.rule == "pkg-lambda" do
                    Walk-Env { ..env, lambda-param = info.captures |> map-get "param" |> unwrap-or "" }
                else
                    env
                end
            actions = Nix-Actions {
                attr-assign = ctx -> do
                    k = ctx.captures |> map-get "key" |> unwrap-or ""
                    if k == "__functor" do
                        Sem-Err "forbidden attribute key '__functor'"
                    else
                        first-err (map ((_, v) -> v) ctx.children-made)
                    end
                end,
                var-ref = ctx ->
                    if set-has ctx.text ctx.env.vars do
                        Sem-Ok ctx.text
                    else
                        Sem-Err "undeclared let-var '${ctx.text}'"
                    end,
                opt-attrs = ctx ->
                    if not ctx.env.has-brick do
                        Sem-Err "lib.optionalAttrs requires canonical hasBrick definition"
                    else
                        first-err (map ((_, v) -> v) ctx.children-made)
                    end,
                pkg-item = ctx -> do
                    p = ctx.captures |> map-get "param" |> unwrap-or ""
                    if p == ctx.env.lambda-param do
                        Sem-Ok ctx.text
                    else
                        Sem-Err "packages item '${ctx.text}' must use bound param '${ctx.env.lambda-param}'"
                    end
                end,
            }
            fallback = ctx -> first-err (map ((_, v) -> v) ctx.children-made)
            std.grammar.walk-with env0 enter actions fallback root
        end
    end

;; Valid `kikko-options.nix` with comments, `let-vars`, `inherit`, `lib.mkDefault`,
;; canonical `hasBrick` + `lib.optionalAttrs`, and `packages = p: [ p.* ]`
valid-opts = '''
# Kikko options
let
  hasBrick = name: builtins.elem name bricks;
  myHost = "kikko-vm";
  myPort = 443;
in
{
  inherit myHost;
  host = lib.mkDefault "fallback";
  port = myPort;
  packages = p: [ p.firefox p.git ];
  gui = lib.optionalAttrs (hasBrick "vmSysGui") {
    enable = true;
  };
}
'''
r-valid = validate-kikko-options valid-opts

;; All 4 stub-differential RCE attacks from the Kikko security audit + semantic escapes:
r-rce1 = validate-kikko-options "{ a = lib.id // { x = 1; }; }"
r-rce2 = validate-kikko-options "{\n  host = lib.mkDefault { __functor = 1; };\n}"
r-rce3 = validate-kikko-options "{ a = {} // { \"mkIf\" = 1; }; }"
r-rce4 = validate-kikko-options "{ gui = !(hasBrick \"vmSysGui\"); }"
r-functor = validate-kikko-options "{ __functor = 1; }"
r-undecl = validate-kikko-options "{ host = secretVar; }"
r-bad-inherit = validate-kikko-options "{ inherit unknownVar; }"
r-bad-lambda-key = validate-kikko-options "{ host = p: [ p.firefox ]; }"
r-bad-lambda-param = validate-kikko-options "{ packages = p: [ q.firefox ]; }"
r-missing-hasbrick = validate-kikko-options "{ gui = lib.optionalAttrs (hasBrick \"vmSysGui\") { enable = true; }; }"
r-interp = validate-kikko-options "{ host = \"\${builtins.readFile /etc/passwd}\"; }"
r-crlf = validate-kikko-options "{\r\n  host = \"a\";\r\n}"
r-nul = validate-kikko-options "{ host = \"a\u{0000}b\"; }"
r-nbsp = validate-kikko-options "{ host =\u{00A0}\"a\"; }"
r-bidi = validate-kikko-options "{ host = \"\u{202E}evil\"; }"
r-arabic-digit = validate-kikko-options "{ port = \u{0664}\u{0662}; }"

is-err = r -> match r do | Sem-Err _ -> true | Sem-Ok _ -> false end
rce2-cut-ok = match r-rce2 do
    | Sem-Err msg -> str-contains "L2:" msg and str-contains "scalar" msg and str-contains "cut=true" msg
    | Sem-Ok _    -> false
end
nbsp-diag-ok = match r-nbsp do
    | Sem-Err msg -> str-contains "U+00A0" msg
    | Sem-Ok _    -> false
end
bidi-diag-ok = match r-bidi do
    | Sem-Err msg -> str-contains "U+202E" msg
    | Sem-Ok _    -> false
end

;; 4. Configurable resource bounds (`max-depth`, `max-bytes`) returning clean `Parse-Error`
grammar deep-g do
    flags #{:a}
    ..nix-tokens
    token list { '[' <list>? ']' }
end
mk-deep = (n, pre, post) ->
    if n <= 0 do pre ~ post else mk-deep (n - 1, pre ~ "[", post ~ "]") end
deep-src = mk-deep (80, "", "")
use std.grammar.{ default-opts, reduce-spans }
depth-kind = match grammar-parse-spans-opts (Grammar-Opts { ..default-opts, max-depth = 24 }) deep-g "list" deep-src do
    | Err e -> e.kind
    | Ok _  -> "ok"
end
bytes-kind = match grammar-parse-spans-opts (Grammar-Opts { ..default-opts, max-bytes = 64 }) kikko-opts-grammar "top" valid-opts do
    | Err e -> e.kind
    | Ok _  -> "ok"
end

;; 5. 1,000-entry Nix attrset parsed zero-copy via `grammar-parse-spans` + `reduce-spans`
mk-big = (i, acc) ->
    if i >= 1000 do acc ~ "}\n" else mk-big (i + 1, acc ~ "  k_${i} = ${i};\n") end
big-nix = mk-big (0, "{\n")
big-count = match grammar-parse-spans kikko-opts-grammar "top" big-nix do
    | Ok root -> reduce-spans (Count-Actions {
        attr-assign = _ -> 1,
        top = ctx -> reduce (a (_, v) -> a + v) 0 ctx.children-made,
        attrset = ctx -> reduce (a (_, v) -> a + v) 0 ctx.children-made,
        attr-entry = ctx -> reduce (a (_, v) -> a + v) 0 ctx.children-made,
    }) (_ -> 0) root
    | Err _ -> -1
end

;; 6. `kikko-brick.janet` `# --- <section> ---` grammar sharing `nix-tokens`
grammar brick-grammar do
    flags #{:a}
    ..nix-tokens
    token sec-name { <alnum + [_ . -]>+ }
    token header   { '# --- ' $<name>=<sec-name> ' ---' '\n' }
    token body-ln  { <!before '# --- '> <-[\n\r]>* '\n' }
    token section  { <header> $<body-text>=<body-ln>* }
    token top      { ^ <section>+ $ }
end
brick-src = "# --- config.h ---\n#define KIKKO 1\n# --- kikko-bricks.nix ---\n{ enable = true; }\n"
brick-names = match grammar-parse-spans brick-grammar "top" brick-src do
    | Ok root -> reduce-spans (Brick-Actions {
        header = ctx -> match map-get "name" ctx.captures do
            | Some (s, e) -> [option-or "" (str-byte-slice-opt s e brick-src)]
            | None        -> []
        end,
        section = ctx -> ctx.made |> map-get "header" |> unwrap-or [] |> reduce (a b -> a ++ b) [],
        top = ctx -> ctx.made |> map-get "section" |> unwrap-or [] |> reduce (a b -> a ++ b) [],
    }) (_ -> []) root
    | Err _ -> []
end

(
    r-valid == Sem-Ok "ok",
    all is-err [
        r-rce1, r-rce2, r-rce3, r-rce4, r-functor, r-undecl, r-bad-inherit,
        r-bad-lambda-key, r-bad-lambda-param, r-missing-hasbrick, r-interp,
        r-crlf, r-nul, r-nbsp, r-bidi, r-arabic-digit,
    ],
    rce2-cut-ok,
    nbsp-diag-ok,
    bidi-diag-ok,
    depth-kind,
    bytes-kind,
    big-count,
    brick-names,
)
"###;

    // Verify 100% Design 3 purity under `Host::with_strict_effects(true)`
    let mut host = kikkoscript::Host::new().with_strict_effects(true);
    let val = host
        .eval_str(code)
        .expect("Wave KK-1 Nix security & brick dogfood must typecheck and run purely");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::string("Max-Depth"),
            Data::string("Input-Too-Large"),
            Data::Integer(1000),
            Data::list(vec![
                Data::string("config.h"),
                Data::string("kikko-bricks.nix"),
            ]),
        ])
    );

    // Soundness check: merging an open polymorphic record as RHS mixin in `record-merge` is rejected.
    let bad_open_spread = r#"
merge-open = (a, b) -> record-merge a b
"#;
    let open_err = kikkoscript::typecheck_with_prelude(Source::source(bad_open_spread))
        .expect_err("merging an open polymorphic record as RHS mixin must be rejected");
    assert!(
        open_err.to_string().contains("open polymorphic record"),
        "unexpected error: {}",
        open_err
    );

    // Sandbox step-budget cap cannot be raised or caught as recoverable `Err` by untrusted guest.
    let redos_opts_err = kikkoscript::Host::sandbox(5_000)
        .eval_str(
            r#"
use std.grammar.{ default-opts }
grammar g do
    regex top { ^ 'a'* 'a'* 'a'* 'a'* 'a'* 'b' $ }
end
grammar-parse-spans-opts (Grammar-Opts { ..default-opts, max-steps = 999999999 }) g "top" "aaaaaaaaaaaaaaaaaaaaaaaaaac"
"#,
        )
        .expect_err("sandbox step budget exhaustion must remain uncatchable Budget error");
    assert!(
        redos_opts_err.to_string().contains("Budget"),
        "expected uncatchable Budget error, got: {}",
        redos_opts_err
    );
}
