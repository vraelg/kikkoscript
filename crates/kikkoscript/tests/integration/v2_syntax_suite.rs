//! Comprehensive integration test suite for KikkoScript v2 surface syntax
//! (`Option D'` + Nominal `record`s + Choice B stdlib).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use kikkoscript::{
    common::Data,
    compile_with_prelude, compile_with_prelude_checked, format_source, run,
    typecheck_with_prelude, Host, Inject, Source,
};

#[test]
fn v2_strings_interpolation_multiquote_dedent_and_freed_identifiers() {
    let mut host = Host::new();

    // `${expr}`, `${= expr =}`, `\$` escape, bare `$5` literal, `#` completely free,
    // single-quoted verbatim `'...'`, and Janet/Raku `N >= 3` auto-dedenting multi-quotes.
    let src = r####"
name = "kikko"
price = 5
interp = "hello ${name}, cost \$${price} (literal $5, #free #{not-interp})"
delim = "sum=${= 20 + 22 =}"
nested = "outer ${"inner ${1 + 2}"}"
raw-sq = 'verbatim ${name} \n \' \\'

multi-raw = '''
    line 1 ${name}
      indented 'single' and ''double''
    line 3
    '''

multi-quad = ''''
    contains '''triple''' safely
    second line
    ''''

multi-interp = """
    greeting: ${name}
    price: \$${price} and $5
    """

multi-quad-interp = """"
    outer """${name}""" done
    """"

;; `q`, `qq`, `qx`, `qqx`, `rx` are ordinary user identifiers in v2
q = 10
qq = 20
qx = x -> x + 1
qqx = 5
rx = /:a \d+/
rx-hit = match regex-match rx "abc123def" do
    | Some m -> m.text
    | None -> ""
end

(
    (interp, delim, nested, raw-sq),
    (multi-raw, multi-quad, multi-interp, multi-quad-interp),
    (q + qq + qx qqx, rx-hit),
)
"####;

    let (
        (interp, delim, nested, raw_sq),
        (multi_raw, multi_quad, multi_interp, multi_quad_interp),
        (freed_sum, rx_hit),
    ): (
        (String, String, String, String),
        (String, String, String, String),
        (i64, String),
    ) = host.eval_str_as(src).expect("v2 string suite");

    assert_eq!(interp, "hello kikko, cost $5 (literal $5, #free #{not-interp})");
    assert_eq!(delim, "sum=42");
    assert_eq!(nested, "outer inner 3");
    assert_eq!(raw_sq, "verbatim ${name} \\n ' \\");
    assert_eq!(
        multi_raw,
        "line 1 ${name}\n  indented 'single' and ''double''\nline 3"
    );
    assert_eq!(multi_quad, "contains '''triple''' safely\nsecond line");
    assert_eq!(multi_interp, "greeting: kikko\nprice: $5 and $5");
    assert_eq!(multi_quad_interp, "outer \"\"\"kikko\"\"\" done");
    assert_eq!(freed_sum, 36);
    assert_eq!(rx_hit, "123");
}

#[test]
fn v2_keywords_callable_lookup_singleton_exhaustiveness_and_maps() {
    let mut host = Host::new().with_par();

    let src = r#"
;; First-class `:keyword` atoms: equality, ordering, predicates, callable lookup
k-eq = :host == :host and :host != :port
k-ord = map-keys { :beta 1, :alpha 2 } == [:alpha, :beta] and set-to-list (set-from [:z, :a, :m]) == [:a, :m, :z]
k-pred = is-keyword :net-io and not (is-keyword "net-io")
k-name = keyword-name :exit-code

;; Bare `{ ... }` persistent maps with inline commas and newline-optional commas
empty-m = {}
inline-m = { :host "kikko.local", :env "prod" }
multiline-m = {
    :host "db.local"
    :env "staging"
}
merged-m = { ..inline-m, :env "canary" }

;; Callable keyword lookup `:key map -> Option v`
direct-hit = :host inline-m
direct-miss = :missing inline-m
mapped = map :host [inline-m, multiline-m]
par-mapped = std.par.map :env [inline-m, multiline-m, merged-m]

;; Bidirectional union-typed heterogeneous keyword map
cfg :: Map[Keyword, String | Int | List[Int]]
cfg = {
    :host "kikko.local"
    :port 8080
    :ports [80, 443]
}

;; Newline-optional commas in lists while keeping ML `f x` single-element semantics
inc-list = [
    inc 1
    inc 2
    inc 3
]

;; Exhaustive singleton keyword matching
tier-port :: :prod | :staging | :dev -> Int
tier-port = env -> match env do
    | :prod -> 443
    | :staging -> 8443
    | :dev -> 3000
end

(
    (k-eq, k-ord, k-pred, k-name),
    ((map-count empty-m, direct-hit, direct-miss), (mapped, par-mapped)),
    (map-count cfg, inc-list, (tier-port :prod, tier-port :staging, tier-port :dev)),
)
"#;

    let (
        (k_eq, k_ord, k_pred, k_name),
        ((empty_cnt, direct_hit, direct_miss), (mapped, par_mapped)),
        (cfg_cnt, inc_list, (p_prod, p_stg, p_dev)),
    ): (
        (bool, bool, bool, String),
        (
            (i64, Option<String>, Option<String>),
            (Vec<Option<String>>, Vec<Option<String>>),
        ),
        (i64, Vec<i64>, (i64, i64, i64)),
    ) = host.eval_str_as(src).expect("v2 keywords and maps");

    assert!(k_eq && k_ord && k_pred);
    assert_eq!(k_name, "exit-code");
    assert_eq!(empty_cnt, 0);
    assert_eq!(direct_hit, Some("kikko.local".into()));
    assert_eq!(direct_miss, None);
    assert_eq!(
        mapped,
        vec![Some("kikko.local".into()), Some("db.local".into())]
    );
    assert_eq!(
        par_mapped,
        vec![
            Some("prod".into()),
            Some("staging".into()),
            Some("canary".into()),
        ]
    );
    assert_eq!(cfg_cnt, 3);
    assert_eq!(inc_list, vec![2, 3, 4]);
    assert_eq!((p_prod, p_stg, p_dev), (443, 8443, 3000));

    // Non-exhaustive singleton keyword match must fail statically.
    let non_exh = r#"
tier-port :: :prod | :staging | :dev -> Int
tier-port = env -> match env do
    | :prod -> 443
    | :staging -> 8443
end
tier-port :prod
"#;
    let err = typecheck_with_prelude(Source::source(non_exh))
        .expect_err("missing :dev arm must fail exhaustiveness check");
    assert!(
        err.to_string().contains(":dev"),
        "expected missing :dev witness, got:\n{}",
        err
    );
}

#[test]
fn v2_nominal_records_opaque_contracts_rust_inject_and_negative_checks() {
    #[derive(Inject, Debug, PartialEq)]
    struct ServerCfg {
        host: String,
        port: i64,
        tls: bool,
    }

    let mut host = Host::new();

    // Positive: nominal record, FBIP update, destructuring, standalone `::` sig,
    // polymorphic bidirectional record, opaque record with `where` contract,
    // and 1:1 Rust `#[derive(Inject)]` roundtrip.
    let src = r#"
record Server-Cfg = {
    host :: String,
    port :: Int,
    tls :: Bool,
}

record Box[a] = {
    val :: a,
}

record Range-Span = {
    start :: Int,
    end :: Int,
}

vault = module do
    @pub { Safe-Port, make, bump, value }
    opaque record Safe-Port = {
        port :: Int,
    } where p -> p.port >= 1 and p.port <= 65535

    make :: Int -> Safe-Port can Condition
    make = n -> Safe-Port { port = n }

    bump :: Safe-Port -> Safe-Port can Condition
    bump = s -> Safe-Port { ..s, port = s.port + 1 }

    value :: Safe-Port -> Int
    value = s -> s.port
end

describe-server :: Server-Cfg -> String
describe-server = s -> do
    Server-Cfg { host, port = p, .. } = s
    "${host}:${p}"
end

base = Server-Cfg { host = "kikko.local", port = 8080, tls = false }
prod = Server-Cfg { ..base, port = 443, tls = true }

;; Polymorphic record with bidirectional union field
b :: Box[Int | String]
b = Box { val = if false do 1 else "ok" end }

;; `end` as a record field name inside `do ... end`
seg = Range-Span { start = 2, end = 9 }
seg-len = seg.end - seg.start

;; Opaque record contract succeeds on valid input, raises non-restartable `:std/contract-failed` on invalid input
ok-port = vault.value (vault.bump (vault.make 8079))
patched-port = do
    on-raise err do
        | :std/contract-failed _ -> if err.has-restart :use-value do -1 else vault.value (vault.make 443) end
    end
    vault.value (vault.make 99999)
end

(prod, describe-server prod, b.val, seg-len, ok-port, patched-port)
"#;

    let raw = host.eval_str(src).expect("nominal records suite");
    let Data::Tuple(items) = raw else {
        panic!("expected tuple");
    };
    let cfg = ServerCfg::deserialize(items[0].clone()).expect("Inject ServerCfg roundtrip");
    assert_eq!(
        cfg,
        ServerCfg {
            host: "kikko.local".into(),
            port: 443,
            tls: true,
        }
    );
    assert_eq!(items[1], Data::string("kikko.local:443"));
    assert_eq!(items[2], Data::string("ok"));
    assert_eq!(items[3], Data::Integer(7));
    assert_eq!(items[4], Data::Integer(8080));
    assert_eq!(items[5], Data::Integer(443));

    // Compile-time negative checks for nominal records:
    let neg_cases: &[(&str, &str)] = &[
        // 1. Bare anonymous record `{ host = "a" }` rejected
        (r#"x = { host = "a", port = 80 }"#, "Anonymous record"),
        // 2. Undeclared record name rejected
        (r#"x = Ghost-Rec { a = 1 }"#, "Unknown record type"),
        // 3. Missing required field rejected
        (
            "record S = { host :: String, port :: Int }\nS { host = \"a\" }",
            "Missing required field",
        ),
        // 4. Unknown / misspelled field on construction rejected
        (
            "record S = { host :: String, port :: Int }\nS { host = \"a\", prot = 80 }",
            "Unknown field `prot`",
        ),
        // 5. Unknown field on update rejected
        (
            "record S = { host :: String, port :: Int }\ns = S { host = \"a\", port = 80 }\nS { ..s, prot = 443 }",
            "Unknown field `prot`",
        ),
        // 6. Unknown field on destructuring rejected
        (
            "record S = { host :: String, port :: Int }\ns = S { host = \"a\", port = 80 }\nS { prot } = s\nprot",
            "Unknown field `prot`",
        ),
        // 7. Duplicate field rejected
        (
            "record S = { a :: Int }\nS { a = 1, a = 2 }",
            "Duplicate field",
        ),
        // 8. Sealed `opaque record` construction outside module rejected
        (
            "m = module do\n    @pub { Tok, make }\n    opaque record Tok = { raw :: String }\n    make = s -> Tok { raw = s }\nend\nuse m.{ Tok }\nTok { raw = \"forged\" }",
            "opaque record `Tok`",
        ),
        // 9. Mismatched `do { end }` delimiter rejected
        ("do { end }", "Mismatched"),
    ];

    for (code, expected_substr) in neg_cases {
        let err = typecheck_with_prelude(Source::source(code))
            .expect_err(&format!("expected static error for:\n{}", code));
        assert!(
            err.to_string().contains(expected_substr),
            "expected `{}` in error for:\n{}\ngot:\n{}",
            expected_substr,
            code,
            err
        );
    }
}

#[test]
fn v2_thunks_do_end_quote_and_use_as() {
    let mut host = Host::new();

    let src = r#"
math = module do
    @pub { square }
    square :: Int -> Int
    square = n -> n * n
end

use math.{ square as sq }

;; Parameterless `-> expr` and `-> do ... end` thunk shorthand
(state-val, final-state) = run-state 5 (-> do
    x = get-state ()
    put-state (sq x)
    get-state () + 1
end)

def-val = with-default 77 (-> first [])

;; Hygienic `quote do ... end` and `quote { ... }` (`Brace`)
macro make-map = [k, v] -> quote { $k $v }
macro twice-add = [x] -> quote do
    tmp = $x
    tmp + tmp
end

tmp = 999
m = make-map :port 8080
d = twice-add 21

((state-val, final-state, def-val), (:port m, d, tmp))
"#;

    let out: ((i64, i64, i64), (Option<i64>, i64, i64)) =
        host.eval_str_as(src).expect("thunks, quote, use-as");
    assert_eq!(out, ((26, 25, 77), (Some(8080), 42, 999)));

    // Verify formatter handles v2 syntax cleanly and idempotently.
    let once = format_source(src).expect("format v2 source");
    let twice = format_source(&once).expect("reformat v2 source");
    assert_eq!(once, twice, "v2 formatting must be idempotent");
}

#[test]
fn v2_raku_grammars_ad_hoc_regexes_and_division_disambiguation() {
    let mut host = Host::new();

    let src = r#"
grammar Base-Tokens do
    flags #{:a}
    token ws { [ <[\ \t\n]> | '#' <-[\n\r]>* ]* }
    token ident { <alpha + [_]> <alnum + [_ -]>* }
    token num { <digit>+ }
    token end { 'END' }
end

grammar Config-Grammar do
    flags #{:a}
    ..Base-Tokens
    rule entry { $<k>=<ident> '=' $<v>=<num> ';' }
    rule top { ^ <entry>+ <end> $ }
end

;; Exported rule works directly as `Config-Grammar.ident`
ident-hit = match regex-match Config-Grammar.ident "hello-world 123" do
    | Some m -> m.text
    | None -> ""
end

;; Parse full document with custom `Grammar-Opts`
use std.grammar.{ default-opts }
opts = Grammar-Opts { ..default-opts, max-depth = 48 }
parsed-count = match grammar-parse-spans-opts opts Config-Grammar "top" "port = 8080; # comment\nworkers = 4;\nEND" do
    | Ok (Span-Node info) -> count info.children
    | Err _ -> -1
end

;; Ad-hoc `/regex/` with inline adverbs and Raku `'...'` path literals (zero `\/` escapes)
ci-hit = match regex-match /:i cat/ "My CAT sleeps" do
    | Some m -> m.text
    | None -> ""
end
nix-path-ok = match regex-match /^'/nix/store/' <[a..z0..9]>+ '-' <[a..z0..9-]>+ $/ "/nix/store/abc123-kikko" do
    | Some _ -> true
    | None -> false
end

;; Ruby whitespace disambiguation keeps division intact
a = 20
b = 4
div-vals = (a / b, 10/2, (a + b) / 6)

((ident-hit, parsed-count), (ci-hit, nix-path-ok, div-vals))
"#;

    let ((ident_hit, parsed_count), (ci_hit, nix_path_ok, div_vals)): (
        (String, i64),
        (String, bool, (i64, i64, i64)),
    ) = host.eval_str_as(src).expect("v2 grammar and regex suite");

    assert_eq!(ident_hit, "hello-world");
    assert_eq!(parsed_count, 3); // 2 `entry` + 1 `end`
    assert_eq!(ci_hit, "CAT");
    assert!(nix_path_ok);
    assert_eq!(div_vals, (5, 5, 4));
}

#[test]
fn v2_shell_free_backticks_zero_sh_and_injection_immunity() {
    // 0. Backtick command syntax is rejected at lex time as an unrecognized character.
    for legacy in ["`echo hi`", "`rg --fixed-strings ${evil} ${file}`"] {
        let err = compile_with_prelude_checked(Source::source(legacy))
            .expect_err("backtick command syntax must be rejected");
        let msg = err.to_string();
        assert!(
            msg.contains("not recognized in this context"),
            "expected lex rejection for `{}`, got:\n{}",
            legacy,
            msg
        );
    }

    // 1. Pure in-language verification via `on-effect` handler for `std.os.cmd`
    //    and `std.os.cmd-in`: metacharacters `$(id); echo pwned` occupy ONE exact
    //    argv slot and NEVER pass through `/bin/sh -c`.
    let src_mock = r#"
use std.os.{ cmd, cmd-in }

evil = "$(id); echo pwned"
file = "a b.txt"
captured = do
    on-effect k do
        | Exec-Proc req -> do
            cwd-prefix = match req.cwd do
                | Some (Cwd-Path d) -> d ~ "::"
                | Some (Cwd-Dir _) -> "DIR::"
                | None -> ""
            end
            k.resume (Ok (Proc-Output {
                stdout = bytes-from-str (cwd-prefix ~ str-join "|" req.argv),
                stderr = bytes-empty (),
                exit-code = 0,
                signal = None,
            }))
        end
    end
    a = match cmd ["rg", "--fixed-strings", evil, file] do
        | Ok out -> result-or "" (bytes-to-str out.stdout)
        | Err _ -> "ERR"
    end
    b = match cmd-in "/srv/work" ["rg", "--fixed-strings", evil, file] do
        | Ok out -> result-or "" (bytes-to-str out.stdout)
        | Err _ -> "ERR"
    end
    (a, b)
end
captured
"#;
    let (cl, ty) =
        compile_with_prelude_checked(Source::source(src_mock)).expect("std.os.cmd typecheck");
    assert_eq!(ty.to_string(), "(String, String)");
    assert_eq!(
        run(cl).unwrap(),
        Data::tuple(vec![
            Data::string("rg|--fixed-strings|$(id); echo pwned|a b.txt"),
            Data::string("/srv/work::rg|--fixed-strings|$(id); echo pwned|a b.txt"),
        ])
    );

    // 2. Real Unix execution via `Host::with_exec_proc_allowlist`:
    //    proves `cmd` and `cmd-in` execute allowlisted binaries directly without
    //    `/bin/sh`, preserve literal metacharacters, and deny unallowlisted binaries.
    #[cfg(unix)]
    {
        let echo_bin = ["/bin/echo", "/usr/bin/echo"]
            .into_iter()
            .find(|p| std::path::Path::new(p).exists())
            .map(String::from)
            .or_else(|| {
                std::env::var("PATH").ok().and_then(|pv| {
                    std::env::split_paths(&pv)
                        .map(|d| d.join("echo"))
                        .find(|p| p.is_file())
                        .map(|p| p.to_string_lossy().into_owned())
                })
            })
            .expect("echo binary");
        let work_dir = std::fs::canonicalize(std::env::temp_dir())
            .expect("canonical temp_dir")
            .to_string_lossy()
            .into_owned();

        let mut host = Host::new()
            .with_exec_proc_allowlist([&echo_bin])
            .with_value("echo-bin", echo_bin)
            .with_value("work-dir", work_dir);

        let (out_str, out_in_str, denied): (String, String, bool) = host
            .eval_str_as(
                r#"
use std.os.{ cmd, cmd-in }

payload = "$(id); echo pwned | cat"
ok-out = match cmd [echo-bin, payload] do
    | Ok p -> str-trim (result-or "" (bytes-to-str p.stdout))
    | Err _ -> "ERR"
end
ok-in-out = match cmd-in work-dir [echo-bin, payload] do
    | Ok p -> str-trim (result-or "" (bytes-to-str p.stdout))
    | Err _ -> "ERR"
end
denied = match cmd ["/bin/sh", "-c", "evil"] do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
(ok-out, ok-in-out, denied)
"#,
            )
            .expect("real std.os.cmd / cmd-in exec-proc test");

        assert_eq!(out_str, "$(id); echo pwned | cat");
        assert_eq!(out_in_str, "$(id); echo pwned | cat");
        assert!(denied);
    }

    // 3. Default-deny: `std.os.cmd` fails closed on bare sandbox with zero capabilities.
    let mut sandbox = Host::sandbox(100_000);
    assert!(
        sandbox
            .eval_str("use std.os.{ cmd }\ncmd [\"echo\", \"blocked\"]")
            .is_err(),
        "std.os.cmd must be denied by default on Host::sandbox"
    );

    // Suppress unused import warning on non-unix if any
    let _ = BTreeMap::<String, String>::new();
    let _ = compile_with_prelude(Source::source("1")).unwrap();
}

#[test]
fn v2_1_phase1_keywords_sets_match_clauses_and_zero_cap_hoisting() {
    let mut host = Host::new();

    let src = r#"
;; 1. Namespaced keywords (`:ns/name`, `:net.tls/verify`) + `keyword-ns` / `keyword-name`
k-plain = :host
k-db = :db/host
k-tls = :net.tls/verify-peer
cfg = {
    :db/host "pg.local"
    :net.tls/verify-peer "strict"
}
kw-res = (
    keyword-ns k-plain,
    keyword-name k-plain,
    keyword-ns k-db,
    keyword-name k-db,
    keyword-ns k-tls,
    keyword-name k-tls,
    :db/host cfg,
    :net.tls/verify-peer cfg,
    to-string k-tls,
)

;; 2. `#{...}` set literals (empty, multi-line newline-optional commas, spread) + callable `Set a :: a -> Bool`
empty-s = #{}
base-s = #{
    :dev
    :staging
}
allowed = #{ ..base-s, :prod }
envs = [:dev, :qa, :prod, :staging, :local]
kept-envs = envs |> filter allowed
direct-hit = #{1, 2, 3} 2
direct-miss = #{1, 2, 3} 9

;; 3. Explicit `match` lambda + Castagna intersection signature
classify-env :: :dev -> 8080
classify-env :: :prod -> 443
classify-env = env -> match env do
    | :dev  -> 8080
    | :prod -> 443
end
point-free-mapped = [Some 10, None, Some 32] |> map #(match % do
    | Some x -> x
    | None   -> 0
end)

;; 4. Adjacent multi-clause & guarded function equations (1-arg, 2-arg, recursive, Castagna-typed)
tier-port :: :dev -> 8080
tier-port :: :prod -> 443
tier-port :dev  = 8080
tier-port :prod = 443

fib 0 = 0
fib 1 = 1
fib n = fib (n - 1) + fib (n - 2)

ack 0 n = n + 1
ack m 0 = ack (m - 1) 1
ack m n = ack (m - 1) (ack m (n - 1))

abs-val n if n < 0 = -n
abs-val n          = n

add-two a b = a + b

;; 5. Postfix `pat as whole` + zero-capture `.field` closure hoisting
record Node = { id :: Int, label :: String }
Node { id, .. } as whole-node = Node { id = 7, label = "root" }
labels = [whole-node, Node { id = 8, label = "leaf" }] |> map .label

(
    kw-res,
    (set-count empty-s, count kept-envs, direct-hit, direct-miss),
    (classify-env :dev, classify-env :prod, point-free-mapped),
    (tier-port :dev, tier-port :prod, fib 7, ack 2 3, abs-val (-9), abs-val 4, add-two 19 23),
    (id, whole-node.label, labels),
)
"#;

    let val = host
        .eval_str(src)
        .expect("v2.1 Phase 1 suite must typecheck and run");
    let expected = Data::tuple(vec![
        Data::tuple(vec![
            Data::label("None", Data::Unit),
            Data::string("host"),
            Data::label("Some", Data::string("db")),
            Data::string("host"),
            Data::label("Some", Data::string("net.tls")),
            Data::string("verify-peer"),
            Data::label("Some", Data::string("pg.local")),
            Data::label("Some", Data::string("strict")),
            Data::string(":net.tls/verify-peer"),
        ]),
        Data::tuple(vec![
            Data::Integer(0),
            Data::Integer(3),
            Data::Boolean(true),
            Data::Boolean(false),
        ]),
        Data::tuple(vec![
            Data::Integer(8080),
            Data::Integer(443),
            Data::list(vec![Data::Integer(10), Data::Integer(0), Data::Integer(32)]),
        ]),
        Data::tuple(vec![
            Data::Integer(8080),
            Data::Integer(443),
            Data::Integer(13),
            Data::Integer(9),
            Data::Integer(9),
            Data::Integer(4),
            Data::Integer(42),
        ]),
        Data::tuple(vec![
            Data::Integer(7),
            Data::string("root"),
            Data::list(vec![Data::string("root"), Data::string("leaf")]),
        ]),
    ]);
    assert_eq!(val, expected);

    // Zero-capture `.field` section must hoist to a `Data::Lambda` constant (zero `Closure` allocation).
    let section_val = host
        .eval_str("record P = { x :: Int }\n.x")
        .expect("standalone `.x` section must evaluate");
    assert!(
        matches!(section_val, Data::Lambda(ref l) if l.captures.is_empty()),
        "expected zero-capture `.x` section to hoist as Data::Lambda, got {:?}",
        section_val
    );

    // Callable set works via `Host::call_fn`.
    let set_val = host.eval_str("#{:dev, :prod}").unwrap();
    assert_eq!(
        host.call_fn(&set_val, Data::keyword("prod")).unwrap(),
        Data::Boolean(true)
    );
    assert_eq!(
        host.call_fn(&set_val, Data::keyword("qa")).unwrap(),
        Data::Boolean(false)
    );

    // Qualified keyword lex errors, removed legacy syntax errors, and arity mismatch errors.
    for bad in [
        ":db/",
        ":db//host",
        ":a/b/c",
        "f :: Int -> Int / {}\nf = x -> x\nf",
        "f :: Int -> Int can {}\nf = x -> x\nf",
        "f 0 = 1\nf 1 2 = 3\nf",
    ] {
        assert!(
            compile_with_prelude(Source::source(bad)).is_err(),
            "expected `{}` to fail cleanly",
            bad
        );
    }
}

#[test]
fn v2_1_phase2_keyword_conditions_restarts_and_closed_title_kebab() {
    let mut host = Host::new();

    let src = r#"
;; 1. Namespaced `:ns/name` conditions backed by first-class `(:tag, payload)` pairs
;;    with `can raise (:a, :b)` row-typed precision and `:keyword` restarts.
parse-port :: String -> Int can raise (:net/empty-port, :net/bad-port)
parse-port = raw -> do
    on-restart do
        | :use-value v -> if is-int v do v else -1 end
        | :skip        -> -1
    end
    if raw == "" do
        raise :net/empty-port
    else
        match parse-int raw do
            | Ok n  -> n
            | Err _ -> raise :net/bad-port { :raw raw }
        end
    end
end

;; Selective discharge: handle `:net/empty-port` only, leaving `:net/bad-port` in row
handle-empty-only :: String -> Int can raise :net/bad-port
handle-empty-only = raw -> do
    on-raise err do
        | :net/empty-port -> err.restart :use-value 80
    end
    parse-port raw
end

;; Inspect `err.restarts :: [Keyword]`, `err.has-restart`, `err.try-restart`, and `err.restart`
r-empty = handle-empty-only ""
r-patched = do
    on-raise err do
        | :net/bad-port info -> do
            has-uv = err.has-restart :use-value
            has-sk = err.has-restart :skip
            has-no = err.has-restart :missing
            if has-uv and has-sk and not has-no and count err.restarts == 2 do
                raw-opt = if is-map info do :raw info else None end
                raw-val = match raw-opt do
                    | Some s -> if is-string s do s else "" end
                    | None   -> ""
                end
                err.try-restart :use-value (if raw-val == "https" do 443 else 8080 end) 0
            else
                -99
            end
        end
    end
    handle-empty-only "https"
end

r-skipped = do
    on-raise err do
        | :net/bad-port _ -> err.restart :skip ()
    end
    parse-port "bad"
end

;; 2. First-class `(:tag, payload)` forwarding & `as whole` aliasing
forwarded = do
    on-raise do
        | :app/deprecated msg -> if is-string msg do "caught:" ~ msg else "caught:?" end
    end
    do
        on-warn do
            | w -> raise w
        end
        warn :app/deprecated "v1"
        "ok"
    end
end

pair-alias = do
    on-raise do
        | (:db/timeout, info) as raw-pair -> do
            tag-ok = match raw-pair do
                | (tag-k, _) -> is-keyword tag-k and tag-k == :db/timeout
                | _          -> false
            end
            ms-opt = if is-map info do
                match :ms info do
                    | Some n -> if is-int n do Some n else None end
                    | None   -> None
                end
            else
                None
            end
            (tag-ok, ms-opt)
        end
    end
    raise :db/timeout { :ms 250 }
end

;; 3. Built-in `:std/*` conditions
z-div = do
    on-raise do
        | :std/zero-div info if is-record info ->
            match map-get "op" (record-to-map info) do
                | Some op if is-string op -> op
                | _                       -> ""
            end
    end
    10 / 0
    "ok"
end

(r-empty, r-patched, r-skipped, forwarded, pair-alias, z-div)
"#;

    let val = host
        .eval_str(src)
        .expect("v2.1 Phase 2 keyword conditions & restarts must pass");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(80),
            Data::Integer(443),
            Data::Integer(-1),
            Data::string("caught:v1"),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::label("Some", Data::Integer(250)),
            ]),
            Data::string("/"),
        ])
    );

    // Zero undeclared open `Title-Kebab` tags left anywhere in KK.
    for bad in [
        "raise (Ghost-Tag 1)",
        "warn (Ghost-Warn 1)",
        "do on-raise do | Ghost-Tag _ -> 0 end\n1 end",
        "do on-restart do | Use-Value v -> v end\n1 end",
        "f :: Int -> Int can raise Ghost-Tag\nf = x -> x\nf",
    ] {
        assert!(
            kikkoscript::compile_with_prelude_checked(Source::source(bad)).is_err(),
            "undeclared Title-Kebab or legacy restart `{}` must be rejected",
            bad
        );
    }
}

#[test]
fn v2_1_phase3_strict_pub_modules_and_zero_ambient_siblings() {
    use kikkoscript::{
        compile_module_with_prelude_checked, format_source, run, Module,
    };
    use std::fs;
    use std::path::PathBuf;

    // 1. Build a Rust-native package on disk with `src/lib.kk`, `src/main.kk`,
    //    Rust 2018 `src/net.kk` + `src/net/{http,tls}.kk`, and `src/db.kk`.
    let base = std::env::temp_dir().join(format!(
        "kk-v21-phase3-modules-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&base);
    let src = base.join("src");
    fs::create_dir_all(src.join("net")).unwrap();

    fs::write(
        src.join("config.kk"),
        "@pub { base-url }\nbase-url = \"https://api.local\"\n",
    )
    .unwrap();
    fs::write(
        src.join("net/tls.kk"),
        "@pub { wrap }\nwrap = s -> \"tls:\" ~ s\n",
    )
    .unwrap();
    fs::write(
        src.join("net/http.kk"),
        r#"
@pub { get }
use config.{ base-url }
use tls.{ wrap }
get = path -> wrap (base-url ~ path)
"#,
    )
    .unwrap();
    fs::write(
        src.join("net.kk"),
        r#"
@pub use http
use tls
internal-net-tag = tls.wrap "hidden"
"#,
    )
    .unwrap();
    fs::write(
        src.join("db.kk"),
        r#"
@pub {
    User,
    Conn-Token,
    Db-Query,
    make-token,
    read-token,
    fetch-user,
    default-ms as timeout-ms,
    double-it,
    with-double,
}

record Internal-Row = { raw :: Int }
record User = { id :: Int, name :: String }
opaque record Conn-Token = { secret :: String }
effect Db-Query

connect-raw = id -> Internal-Row { raw = id }
default-ms = 5000
make-token = s -> Conn-Token { secret = s }
read-token = Conn-Token { secret } -> secret
double-it = n -> n * 2
macro private-mac = [x] -> quote do $x + 100 end
macro with-double = [x] -> quote do double-it ($x) + 1 end

fetch-user = id -> do
    row = connect-raw id
    prefix = Db-Query row.raw
    User { id = row.raw, name = prefix }
end
"#,
    )
    .unwrap();
    fs::write(
        src.join("script-only.kk"),
        "private-num = 99\nprivate-num + 1\n",
    )
    .unwrap();
    fs::write(
        src.join("lib.kk"),
        r#"
@pub use net
@pub use net.http as web
@pub use db.{ fetch-user, User, Conn-Token, Db-Query, make-token, read-token, timeout-ms, double-it, with-double }
"#,
    )
    .unwrap();
    fs::write(
        src.join("main.kk"),
        r#"
use lib.{ web, fetch-user, User, Db-Query, make-token, read-token, timeout-ms, with-double }

user = do
    on-effect k do
        | Db-Query n -> k.resume ("u#" ~ to-string n)
    end
    fetch-user 7
end

u2 = User { id = 8, name = "ada" }
tok = make-token "xyz"
doubled = with-double 20
(
    web.get "/health",
    user.name,
    u2.id,
    read-token tok,
    timeout-ms,
    doubled,
)
"#,
    )
    .unwrap();

    // Run package binary entrypoint (`src/main.kk`).
    let bin_mod = Module::new_package_from_dir(&src, kikkoscript::PackageEntry::Binary)
        .expect("load package bin");
    let (cl, _ty) = compile_module_with_prelude_checked(&bin_mod)
        .expect("v2.1 @pub package must typecheck and compile");
    assert_eq!(
        run(cl).unwrap(),
        Data::tuple(vec![
            Data::string("tls:https://api.local/health"),
            Data::string("u#7"),
            Data::Integer(8),
            Data::string("xyz"),
            Data::Integer(5000),
            Data::Integer(41),
        ])
    );

    // 2. External consumer mounting `src/lib.kk` as dependency `mylib`:
    //    sees ONLY `lib.kk`'s `@pub` exports, never internal `config`, `db`, or `net.tls`.
    let dep_mod = Module::new_package_from_dir(&src, kikkoscript::PackageEntry::Library)
        .expect("load package lib")
        .with_name("mylib");
    let consumer_ok = Module::from_parts(
        Source::new(
            r#"
use mylib as m
use mylib.{ web, timeout-ms }
(m.timeout-ms, web.get "/ok", timeout-ms)
"#,
            &PathBuf::from("app/src/main.kk"),
        ),
        vec![dep_mod.clone()],
    );
    let (dep_cl, _) = compile_module_with_prelude_checked(&consumer_ok)
        .expect("external consumer must import @pub exports from lib.kk");
    assert_eq!(
        run(dep_cl).unwrap(),
        Data::tuple(vec![
            Data::Integer(5000),
            Data::string("tls:https://api.local/ok"),
            Data::Integer(5000),
        ])
    );

    // 3. Negative encapsulation & zero-ambient-sibling checks.
    let private_cases = [
        // Ambient sibling access without `use mylib` must fail.
        "mylib.timeout-ms\n",
        // Selective import `use mylib.{ timeout-ms }` must NOT leak `mylib`.
        "use mylib.{ timeout-ms }\nmylib.web.get \"/x\"\n",
        // Internal `config` module of `mylib` must NOT be exposed.
        "use mylib.config\n1\n",
        // Private `tls` submodule inside `net` must NOT be exposed.
        "use mylib.net.tls\n1\n",
        // Private helper `connect-raw` inside `db` must NOT be exported.
        "use mylib.{ connect-raw }\n1\n",
        // Private `Internal-Row` record must NOT leak into outer type scope.
        "use mylib.{ User }\nInternal-Row { raw = 1 }\n",
        // Sealed opaque record `Conn-Token` cannot be constructed outside `db.kk`.
        "use mylib.{ Conn-Token }\nConn-Token { secret = \"forged\" }\n",
    ];
    for bad_main in private_cases {
        let bad_pkg = Module::from_parts(
            Source::new(bad_main, &PathBuf::from("app/src/main.kk")),
            vec![dep_mod.clone()],
        );
        assert!(
            compile_module_with_prelude_checked(&bad_pkg).is_err(),
            "encapsulation violation must be rejected:\n{}",
            bad_main
        );
    }

    // 4. File without `@pub` exports nothing, private macros are hidden,
    //    and renamed exports hide their unaliased internal name.
    let db_only = Module::from_parts(
        Source::path(&src.join("db.kk")).unwrap(),
        vec![],
    );
    let script_only = Module::from_parts(
        Source::path(&src.join("script-only.kk")).unwrap(),
        vec![],
    );
    for bad in [
        "use script-only.{ private-num }\nprivate-num\n",
        "use db.{ default-ms }\ndefault-ms\n",
        "use db.{ connect-raw }\nconnect-raw 1\n",
        "use db.{ private-mac }\nprivate-mac 1\n",
        "db.timeout-ms\n",
    ] {
        let pkg = Module::from_parts(
            Source::new(bad, &PathBuf::from("src/main.kk")),
            vec![db_only.clone(), script_only.clone()],
        );
        assert!(
            compile_module_with_prelude_checked(&pkg).is_err(),
            "private / unexported item must be rejected:\n{}",
            bad
        );
    }

    // 5. Invalid `@pub` and bare `pub` syntax diagnostics.
    for bad in [
        "pub x = 1\nx\n",
        "pub record Foo = { x :: Int }\n1\n",
        "pub use db\n1\n",
        "@pub x = 1\nx\n",
        "@pub { ghost }\nx = 1\nx\n",
        "@pub { a, b as a }\na = 1\nb = 2\na\n",
    ] {
        assert!(
            kikkoscript::compile_with_prelude_checked(Source::source(bad)).is_err(),
            "invalid `@pub` / bare `pub` syntax must be rejected:\n{}",
            bad
        );
    }

    // 6. Formatter preserves `@pub { ... }` and `@pub use ...` idempotently.
    let fmt_src = "@pub { User, default-ms as timeout-ms }\n@pub use net.http as web\nx = 1\n";
    let fmt1 = format_source(fmt_src).expect("format @pub");
    let fmt2 = format_source(&fmt1).expect("reformat @pub");
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("@pub { User, default-ms as timeout-ms }"), "got:\n{}", fmt1);
    assert!(fmt1.contains("@pub use net.http as web"), "got:\n{}", fmt1);

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn v2_1_phase4_prelude_reorg_and_std_map_paths() {
    let mut host = Host::new();

    // 1. `std.map`: `select`, `select-all`, `get-in`, `assoc-in`, `update-in`
    let map_src = r#"
use std.map.{ select, select-all, get-in, assoc-in, update-in }

;; Homogeneous nested maps (2-level and 3-level)
counts = { :us { :east 10, :west 20 } }
east-v = counts |> get-in [:us, :east] |> option-or 0
missing-v = counts |> get-in [:eu, :north] |> option-or (-1)
counts2 = counts |> assoc-in [:eu, :north] 5
counts3 = counts2 |> update-in [:us, :east] 0 (n -> n + 7)
counts4 = counts3 |> update-in [:ap, :south] 100 (n -> n + 1)

deep = { :a { :b { :c 42 } } }
deep-v = get-in [:a, :b, :c] deep |> option-or 0

;; Open heterogeneous nested maps with `:ns/name` qualified keywords (explicit Hybrid B union)
cfg :: Map[Keyword, Map[Keyword, String | Int] | Keyword]
cfg = {
    :db { :db/host "db.local", :db/port 5432 },
    :app/env :prod,
}
db-host = cfg |> get-in [:db, :db/host]
cfg2 = cfg |> assoc-in [:db, :db/port] 6432
new-port = cfg2 |> get-in [:db, :db/port]
cfg3 = cfg2 |> assoc-in [:cache, :cache/ttl] 60
cache-ttl = cfg3 |> get-in [:cache, :cache/ttl]

;; `select` and `select-all`
schema = Map-Select-Spec { required = [:db/host], defaults = { :db/port "5432" } }
sel = { :db/host "a", :extra "x" } |> select schema
sel-all = { :db/host "a", :extra "x" } |> select-all schema

;; Prelude assertions still present without imports
assert (east-v == 10) "east-v"
assert-eq deep-v 42

(
    east-v,
    missing-v,
    counts3 |> get-in [:us, :east] |> option-or 0,
    counts4 |> get-in [:ap, :south] |> option-or 0,
    db-host,
    new-port,
    cache-ttl,
    map-keys sel.excess,
    map-count sel-all.selected,
)
"#;
    let map_val = host
        .eval_str(map_src)
        .expect("v2.1 Phase 4 std.map operations must succeed");
    assert_eq!(
        map_val,
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(-1),
            Data::Integer(17),
            Data::Integer(101),
            Data::label("Some", Data::string("db.local")),
            Data::label("Some", Data::Integer(6432)),
            Data::label("Some", Data::Integer(60)),
            Data::list(vec![Data::keyword("extra")]),
            Data::Integer(3),
        ])
    );

    // Soundness: `get-in` must NOT silently unify `String` with `Int`.
    let bad_map = r#"
use std.map.{ get-in }
1 + option-or 0 (get-in [:db, :host] { :db { :host "hi" } })
"#;
    assert!(
        kikkoscript::compile_with_prelude_checked(Source::source(bad_map)).is_err(),
        "nested get-in must preserve static leaf type soundness"
    );

    // 2. `std.net`, `std.os`, and `std.grammar` lazy modules work cleanly together.
    let multi_std_src = r#"
use std.net.{ Tcp-Open, Tcp-Close, tcp-open }
use std.os.{ exec-shell }
use std.grammar.{ default-opts, span-text, reduce-spans }

net-res = do
    on-effect k do
        | Tcp-Open target -> k.resume (Err ("mock:" ~ target.host ~ ":" ~ to-string target.port))
        | Tcp-Close _     -> k.resume ()
    end
    tcp-open "example.com" 443
end

os-res = do
    on-effect k do
        | Exec-Shell cmd -> k.resume ("ran:" ~ cmd)
    end
    exec-shell "echo hi"
end

grammar Pair-G do
    flags #{:a}
    token word { <alpha>+ }
    token top  { ^ <word> ':' <word> $ }
end

record Word-Actions = {
    word :: Span-Action-Ctx[List[String]] -> List[String],
    top  :: Span-Action-Ctx[List[String]] -> List[String],
}

input = "alpha:beta"
opts = Grammar-Opts { ..default-opts, max-depth = 32 }
g-res = match grammar-parse-spans-opts opts Pair-G "top" input do
    | Ok root -> reduce-spans (Word-Actions {
        word = ctx -> [option-or "" (str-byte-slice-opt ctx.start ctx.end input)],
        top  = ctx -> ctx.made |> map-get "word" |> unwrap-or [] |> reduce (a b -> a ++ b) [],
    }) (_ -> []) root
    | Err _ -> []
end
span-head = match grammar-parse-spans Pair-G "top" input do
    | Ok root -> span-text input root
    | Err _   -> ""
end

(net-res, os-res, g-res, span-head)
"#;
    let multi_val = host
        .eval_str(multi_std_src)
        .expect("std.net + std.os + std.grammar combined must succeed");
    assert_eq!(
        multi_val,
        Data::tuple(vec![
            Data::label("Err", Data::string("mock:example.com:443")),
            Data::string("ran:echo hi"),
            Data::list(vec![Data::string("alpha"), Data::string("beta")]),
            Data::string("alpha:beta"),
        ])
    );

    // 3. Moved helpers & dropped duplicate alias are no longer ambient in raw prelude.
    for removed in [
        "grammar-default-opts",
        "select",
        "select-all",
        "grammar-parse-with",
        "default-grammar-opts",
        "span-text",
    ] {
        assert!(
            kikkoscript::compile_with_prelude_checked(Source::source(removed)).is_err(),
            "`{}` must live in its `std.*` module, not ambient prelude",
            removed
        );
    }

    // 3b. Retired long twin exports in `std.path` and `std.grammar` must not resolve.
    for retired in [
        "std.path.path-join",
        "use std.path.{ path-join }\npath-join",
        "std.grammar.grammar-parse-with",
        "use std.grammar.{ grammar-parse-with }\ngrammar-parse-with",
        "std.grammar.default-grammar-opts",
        "use std.grammar.{ default-grammar-opts }\ndefault-grammar-opts",
    ] {
        assert!(
            kikkoscript::compile_with_prelude_checked(Source::source(retired)).is_err(),
            "retired twin export `{}` must fail to resolve",
            retired
        );
    }

    // 4. Zero `mut` in prelude and all pure stdlib modules.
    for (name, src) in [
        ("prelude.kk", kikkoscript::PRELUDE_SOURCE),
        ("std-net.kk", kikkoscript::STD_NET_SOURCE),
        ("std-os.kk", kikkoscript::STD_OS_SOURCE),
        ("std-grammar.kk", kikkoscript::STD_GRAMMAR_SOURCE),
        ("std-map.kk", kikkoscript::STD_MAP_SOURCE),
        ("std-stream.kk", kikkoscript::STD_STREAM_SOURCE),
        ("std-ord.kk", kikkoscript::STD_ORD_SOURCE),
        ("std-par.kk", kikkoscript::STD_PAR_SOURCE),
        ("std-pred.kk", kikkoscript::STD_PRED_SOURCE),
        ("std-spec.kk", kikkoscript::STD_SPEC_SOURCE),
    ] {
        let has_mut_stmt = src.lines().any(|line| {
            let trimmed = line.trim();
            !trimmed.starts_with(';') && (trimmed.starts_with("mut ") || trimmed.contains(" mut "))
        });
        assert!(!has_mut_stmt, "`{}` must contain zero `mut` bindings", name);
    }
}

#[test]
fn v2_1_phase5_unused_variable_linter_and_formatter() {
    use kikkoscript::{
        analyze_document,
        inspect::lint_module_with_prelude,
        Module,
    };

    // 1. Nominal record pattern punning warns with `field = _` hint, while explicit discard / `_` prefix is clean.
    let pun_src = r#"
record Secret-Cfg = { secret :: String, host :: String }
host-of = cfg -> match cfg do
    | Secret-Cfg { secret, host } -> host
end
host-of (Secret-Cfg { secret = "pw", host = "db.local" })
"#;
    let pun_analysis = analyze_document(Source::named(pun_src, "pun.kk"));
    assert!(pun_analysis.diagnostics.is_empty(), "{:?}", pun_analysis.diagnostics);
    assert_eq!(pun_analysis.warnings.len(), 1, "{:?}", pun_analysis.warnings);
    assert!(pun_analysis.warnings[0].message.contains("`secret`"));
    assert!(pun_analysis.warnings[0]
        .hint
        .as_deref()
        .is_some_and(|h| h.contains("secret = _")));

    let clean_pun_src = r#"
record Secret-Cfg = { secret :: String, host :: String }
host-of = cfg -> match cfg do
    | Secret-Cfg { secret = _, host } -> host
end
alt-host = (Secret-Cfg { secret = _secret, host }) -> host
(host-of (Secret-Cfg { secret = "pw", host = "a" }), alt-host (Secret-Cfg { secret = "pw", host = "b" }))
"#;
    let clean_pun = analyze_document(Source::named(clean_pun_src, "clean_pun.kk"));
    assert!(clean_pun.diagnostics.is_empty(), "{:?}", clean_pun.diagnostics);
    assert!(clean_pun.warnings.is_empty(), "{:?}", clean_pun.warnings);

    // 2. Unused lambda param, dead local `mut` (written but never read), unused `as` alias, and unused handler cap/arm binding.
    let local_warn_src = r#"
fn-dead = x unused-param -> do
    on-raise unused-cap do
        | :std/zero-div unused-info -> 0
    end
    mut dead-mut = 0
    dead-mut := 1
    [h, .._] as unused-whole = [x]
    h + 1
end
fn-dead 41 0
"#;
    let local_analysis = analyze_document(Source::named(local_warn_src, "local.kk"));
    assert!(local_analysis.diagnostics.is_empty(), "{:?}", local_analysis.diagnostics);
    let local_msgs: Vec<&str> = local_analysis
        .warnings
        .iter()
        .map(|w| w.message.as_str())
        .collect();
    for expected in [
        "`unused-param`",
        "`dead-mut`",
        "`unused-whole`",
        "`unused-cap`",
        "`unused-info`",
    ] {
        assert!(
            local_msgs.iter().any(|m| m.contains(expected)),
            "expected warning for {}, got {:?}",
            expected,
            local_msgs
        );
    }

    // 3. `@pub` file catches dead private bindings while leaving `@pub` exports and `_`-prefixed names clean.
    let pub_src = r#"
@pub { api, alias-out as renamed }
@pub use std.map.{ get-in }

live-helper = x -> x + 1
dead-private = 99
_silenced = 100
api = x -> live-helper x
alias-out = 42
"#;
    let pub_analysis = analyze_document(Source::named(pub_src, "lib.kk"));
    assert!(pub_analysis.diagnostics.is_empty(), "{:?}", pub_analysis.diagnostics);
    assert_eq!(pub_analysis.warnings.len(), 1, "{:?}", pub_analysis.warnings);
    assert!(pub_analysis.warnings[0].message.contains("`dead-private`"));

    // 4. Inline `module do ... end` is private-by-default: `@pub` exports stay clean while dead private/local bindings are flagged.
    let open_mod_src = r#"
m = module do
    @pub { pub-val, fn-with-dead }
    pub-val = 10
    fn-with-dead = x dead-arg -> x + pub-val
end
m.fn-with-dead 32 0
"#;
    let open_mod = analyze_document(Source::named(open_mod_src, "open_mod.kk"));
    assert!(open_mod.diagnostics.is_empty(), "{:?}", open_mod.diagnostics);
    assert_eq!(open_mod.warnings.len(), 1, "{:?}", open_mod.warnings);
    assert!(open_mod.warnings[0].message.contains("`dead-arg`"));

    // 5. Multi-file package linter flags dead private binding inside child `src/db.kk`.
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("kk_v2_1_phase5_lint_{}", nanos));
    let src_dir = dir.join("src");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::write(
        src_dir.join("db.kk"),
        "@pub { port }\ndead-secret = 'hidden'\nport = 5432\n",
    )
    .unwrap();
    std::fs::write(
        src_dir.join("main.kk"),
        "use db.{ port }\nscript-val = port\nscript-val\n",
    )
    .unwrap();
    let pkg = Module::new_from_dir(&src_dir).expect("load package");
    let pkg_warnings = lint_module_with_prelude(&pkg);
    assert_eq!(pkg_warnings.len(), 1, "{:?}", pkg_warnings);
    assert!(pkg_warnings[0].0.ends_with("db.kk"), "{:?}", pkg_warnings[0]);
    assert!(pkg_warnings[0].1.message.contains("`dead-secret`"));
    let _ = std::fs::remove_dir_all(&dir);

    // 6. Completions include v2.1 builtins & `@pub`.
    let labels: Vec<&str> = clean_pun
        .completions
        .iter()
        .map(|c| c.label.as_str())
        .collect();
    for expected in ["keyword-ns", "keyword-name", "is-keyword", "str-compare", "@pub"] {
        assert!(
            labels.contains(&expected),
            "expected completion `{}` in static/document completions",
            expected
        );
    }
}

#[test]
fn v2_1_phase6_match_guard_narrowing_and_map_update_in_unions() {
    let mut host = Host::new();
    let src = r#"
use std.map.{ get-in, assoc-in, update-in }

type Leaf = Int | String | Keyword
type Cfg = Map[Keyword, Map[Keyword, Leaf]]

extract-kw = (opt :: Option[Leaf]) -> match opt do
    | Some k if is-keyword k -> keyword-name k
    | Some s if is-string s  -> s
    | Some n if is-int n     -> to-string (n + 1)
    | _                      -> "none"
end

assert-eq (extract-kw (Some :net/tls), extract-kw (Some "raw"), extract-kw (Some 41), extract-kw None) ("tls", "raw", "42", "none")

cfg :: Cfg = {
    :db { :db/pool 16, :db/host "pg.local" }
}
pure-double :: Leaf -> Leaf
pure-double = v -> match v do
    | n if is-int n -> n * 2
    | other         -> other
end

updated = cfg
    |> assoc-in [:db, :db/env] :env/prod
    |> update-in [:db, :db/pool] 4 #(match % do
        | n if is-int n -> n + 4
        | _             -> 4
    end)
    |> update-in [:db, :db/pool] 4 pure-double

(get-in [:db, :db/pool] updated, get-in [:db, :db/env] updated)
"#;
    let val = host
        .eval_str(src)
        .expect("nested match guard narrowing + update-in union callbacks must succeed");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::label("Some", Data::Integer(40)),
            Data::label("Some", Data::keyword("env/prod")),
        ])
    );

    // Soundness: mutable outer variable referenced in a match guard must NOT be narrowed.
    let mut_guard_src = r#"
mut x :: Int | String = 1
match Some () do
    | Some () if is-int x -> do
        x := "swapped"
        x + 1
    end
    | _ -> 0
end
"#;
    assert!(
        kikkoscript::typecheck_with_prelude(Source::source(mut_guard_src)).is_err(),
        "mutable variable must never be narrowed in match arm guards"
    );
}

#[test]
fn batch1_rustacean_dwim_core_semantics() {
    use kikkoscript::{
        common::{lambda::Lambda, opcode::Opcode, Data, Source},
        inspect::analyze_document,
        typecheck_with_prelude, Host,
    };

    // 1. Strict left-to-right evaluation across curried calls, multi-arg calls,
    //    callee expressions, partial application, over-application, and self-recursion.
    let eval_order_src = r#"
mut log = []
step = tag val -> do
    log := [..log, tag]
    val
end

pair = a b -> (a, b)
triple = a b c -> (a, b, c)
make-pair = a -> b -> (a, b)

r1 = pair (step :p1 1) (step :p2 2)
r2 = triple (step :t1 10) (step :t2 20) (step :t3 30)
r3 = (do
    _ = step :callee 0
    pair
end) (step :c1 3) (step :c2 4)
r4 = make-pair (step :over1 5) (step :over2 6)

rec-sum = n acc -> if n <= 0 do acc else rec-sum (step :rec-n (n - 1)) (step :rec-acc (acc + n)) end
r5 = rec-sum 2 0

(r1, r2, r3, r4, r5, log)
"#;
    let mut host = Host::sandbox(1_000_000);
    let val = host
        .eval_str(eval_order_src)
        .expect("left-to-right call evaluation suite must pass");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
            Data::tuple(vec![Data::Integer(10), Data::Integer(20), Data::Integer(30)]),
            Data::tuple(vec![Data::Integer(3), Data::Integer(4)]),
            Data::tuple(vec![Data::Integer(5), Data::Integer(6)]),
            Data::Integer(3),
            Data::list(vec![
                Data::keyword("p1"),
                Data::keyword("p2"),
                Data::keyword("t1"),
                Data::keyword("t2"),
                Data::keyword("t3"),
                Data::keyword("callee"),
                Data::keyword("c1"),
                Data::keyword("c2"),
                Data::keyword("over1"),
                Data::keyword("over2"),
                Data::keyword("rec-n"),
                Data::keyword("rec-acc"),
                Data::keyword("rec-n"),
                Data::keyword("rec-acc"),
            ]),
        ])
    );

    // 2. Lexical block-scoped `defer` (normal exit, nested LIFO, abnormal unwind,
    //    O(1) TCO outside inner `do defer ... end`, bytecode verifier, and linter warning).
    let defer_src = r#"
mut events = []
push = tag -> do events := [..events, tag] end

outer-res = do
    defer push :outer
    inner-res = do
        defer push :inner-1
        defer push :inner-2
        push :inner-body
        99
    end
    push :after-inner
    inner-res + 1
end

;; Abnormal unwind drains inner then outer defers in strict LIFO order.
mut unwind-events = []
upush = tag -> do unwind-events := [..unwind-events, tag] end
caught = do
    on-raise do | :boom msg -> msg end
    defer upush :u-outer
    do
        defer upush :u-inner
        upush :u-before-raise
        raise :boom "stopped"
    end
end

(outer-res, events, caught, unwind-events)
"#;
    let defer_val = host
        .eval_str(defer_src)
        .expect("lexical block-scoped defer must run at inner block exit");
    assert_eq!(
        defer_val,
        Data::tuple(vec![
            Data::Integer(100),
            Data::list(vec![
                Data::keyword("inner-body"),
                Data::keyword("inner-2"),
                Data::keyword("inner-1"),
                Data::keyword("after-inner"),
                Data::keyword("outer"),
            ]),
            Data::string("stopped"),
            Data::list(vec![
                Data::keyword("u-before-raise"),
                Data::keyword("u-inner"),
                Data::keyword("u-outer"),
            ]),
        ])
    );

    // Tail-recursive loop with inner `do defer ... end` executes in O(1) stack frames.
    let tco_defer_src = r#"
mut cleanups = 0
loop-work = n acc -> if n <= 0 do
    acc
else
    step-val = do
        defer do cleanups := cleanups + 1 end
        1
    end
    loop-work (n - 1) (acc + step-val)
end
total = loop-work 2000 0
(total, cleanups)
"#;
    let mut small_stack_host = Host::sandbox(5_000_000).with_max_frames(32);
    assert_eq!(
        small_stack_host
            .eval_str(tco_defer_src)
            .expect("tail recursion outside inner defer block must preserve O(1) TCO"),
        Data::tuple(vec![Data::Integer(2000), Data::Integer(2000)])
    );

    // Bytecode verifier rejects unbalanced `EnterDeferScope` / `ExitDeferScope`.
    let bad_unclosed = Lambda {
        code: vec![
            Opcode::EnterDeferScope as u8,
            Opcode::Con as u8,
            0,
            Opcode::Return as u8,
        ],
        constants: vec![Data::Unit],
        ..Lambda::empty()
    };
    assert!(
        !bad_unclosed.verify(),
        "verifier must reject Return with unclosed EnterDeferScope"
    );
    let bad_extra_exit = Lambda {
        code: vec![
            Opcode::Con as u8,
            0,
            Opcode::ExitDeferScope as u8,
            Opcode::Return as u8,
        ],
        constants: vec![Data::Unit],
        ..Lambda::empty()
    };
    assert!(
        !bad_extra_exit.verify(),
        "verifier must reject ExitDeferScope at defer_depth 0"
    );

    // Static linter warns when `defer` sits directly in a self-tail-recursive block,
    // and stays silent when wrapped in an inner `do ... end` block.
    let warn_src = r#"
loop-bad = n -> do
    defer ()
    if n <= 0 do 0 else loop-bad (n - 1) end
end
loop-bad 5
"#;
    let warn_doc = analyze_document(Source::named(warn_src, "warn_defer.kk"));
    assert!(
        warn_doc
            .warnings
            .iter()
            .any(|w| w.message.contains("disables tail-call optimization")
                && w.hint
                    .as_deref()
                    .is_some_and(|h| h.contains("inner `do ... end`"))),
        "expected TCO-defer warning, got: {:?}",
        warn_doc.warnings
    );
    let clean_doc = analyze_document(Source::named(tco_defer_src, "clean_defer.kk"));
    assert!(
        clean_doc
            .warnings
            .iter()
            .all(|w| !w.message.contains("disables tail-call optimization")),
        "inner defer block before tail call must not trigger TCO warning, got: {:?}",
        clean_doc.warnings
    );

    // 3. Closed-by-default nominal record and struct-variant ADT patterns.
    let closed_rec_err = typecheck_with_prelude(Source::source(
        "record Cfg = { host :: String, port :: Int }\nCfg { host } = Cfg { host = \"a\", port = 80 }\nhost",
    ))
    .expect_err("omitting nominal record fields without `, ..` must fail");
    let closed_rec_msg = closed_rec_err.to_string();
    assert!(
        closed_rec_msg.contains("missing field(s) `port`")
            && closed_rec_msg.contains("Cfg { ..., .. }"),
        "unexpected closed record pattern error:\n{}",
        closed_rec_msg
    );
    let closed_adt_err = typecheck_with_prelude(Source::source(
        "type Node = | Node { rule :: String, text :: String }\nf = Node { rule } -> rule\nf",
    ))
    .expect_err("omitting struct-variant fields without `, ..` must fail");
    assert!(
        closed_adt_err.to_string().contains("missing field(s) `text`")
            && closed_adt_err.to_string().contains("Node { ..., .. }"),
        "unexpected closed struct-variant error:\n{}",
        closed_adt_err
    );
    assert_eq!(
        host.eval_str(
            "record Cfg = { host :: String, port :: Int }\nCfg { host, .. } = Cfg { host = \"ok\", port = 80 }\nCfg { .. } = Cfg { host = \"ok\", port = 80 }\nhost"
        )
        .unwrap(),
        Data::string("ok")
    );

    // 4. `=` shadowing an active `mut` binding in the same function scope fails with `:=` hint.
    for bad_mut_shadow in [
        "mut x = 0\nx = 1\nx",
        "mut x = 0\nif true do\n    x = 1\n    x\nelse\n    0\nend",
        "mut x = 0\n(x, y) = (1, 2)\nx + y",
    ] {
        let err = host
            .eval_str(bad_mut_shadow)
            .expect_err("shadowing active mut variable with `=` must fail");
        let msg = err.to_string();
        assert!(
            msg.contains("Cannot shadow mutable variable `x` with `=`")
                && msg.contains("x := ..."),
            "unexpected mut-shadow error for `{}`:\n{}",
            bad_mut_shadow,
            msg
        );
    }
    // Allowed: lambda parameter, match arm local, explicit `mut` re-declaration, disjoint arms.
    assert_eq!(
        host.eval_str(
            r#"
mut x = 10
f = x -> x + 1
m = match Some 5 do | Some x -> x | None -> 0 end
d = if false do
    mut y = 1
    y := 2
    y
else
    y = 3
    y
end
mut x = 20
x := x + 2
(f 1, m, d, x)
"#
        )
        .unwrap(),
        Data::tuple(vec![
            Data::Integer(2),
            Data::Integer(5),
            Data::Integer(3),
            Data::Integer(22),
        ])
    );

    // 5. Uniform private-by-default inline `module do ... end` (values, types, macros, functors).
    assert!(
        typecheck_with_prelude(Source::source("m = module do\n    x = 1\nend\nm.x")).is_err(),
        "inline `module do ... end` without `@pub` must not export private bindings"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "m = module do\n    macro inc-one = [e] -> quote do ($e) + 1 end\nend\nuse m.{ inc-one }\ninc-one 1"
        ))
        .is_err(),
        "inline `module do ... end` without `@pub` must not export private macros"
    );
    assert_eq!(
        host.eval_str(
            r#"
make-adder = base -> module do
    @pub { add }
    secret = 1
    add = n -> n + base + secret
end
a = make-adder 10
a.add 31
"#
        )
        .unwrap(),
        Data::Integer(42)
    );
    assert!(
        typecheck_with_prelude(Source::source(
            "make-adder = base -> module do\n    @pub { add }\n    secret = 1\n    add = n -> n + base + secret\nend\n(make-adder 10).secret"
        ))
        .is_err(),
        "inline functor private helper must remain hidden"
    );
}

#[test]
fn batch2_nominal_records_has_fields_and_union_guard() {
    use kikkoscript::{inspect, typecheck_with_prelude, Data, Host, Source};

    let mut host = Host::sandbox(2_000_000);

    // 1. Nominal separation (`Meters` vs `Seconds`) and distinct trait `impl`s.
    let nominal_sep = r#"
record Meters = { val :: Int }
record Seconds = { val :: Int }

trait Describe[a] = do
    desc :: a -> String
end

impl Describe for Meters = do
    desc = m -> to-string m.val ~ "m"
end

impl Describe for Seconds = do
    desc = s -> to-string s.val ~ "s"
end

(desc (Meters { val = 10 }), desc (Seconds { val = 5 }))
"#;
    assert_eq!(
        host.eval_str(nominal_sep)
            .expect("distinct nominal records must support distinct trait impls"),
        Data::tuple(vec![Data::string("10m"), Data::string("5s")])
    );

    assert!(
        typecheck_with_prelude(Source::source(
            r#"
record Meters = { val :: Int }
record Seconds = { val :: Int }
take-m :: Meters -> Int
take-m = m -> m.val
take-m (Seconds { val = 5 })
"#
        ))
        .is_err(),
        "Meters and Seconds must not unify even with identical field shapes"
    );

    // 2. Recursive nominal `record` and F-bounded `HasFields` polymorphism.
    let recursive_rec = r#"
record Node = { val :: Int, next :: Option[Node] }

step-or-self = n -> match n.next do
    | Some m -> m
    | None -> n
end

n2 = Node { val = 2, next = None }
n1 = Node { val = 1, next = Some n2 }
(step-or-self n1).val + (step-or-self n2).val
"#;
    assert_eq!(
        host.eval_str(recursive_rec)
            .expect("recursive nominal record and F-bounded polymorphic helper must work"),
        Data::Integer(4)
    );
    let f_bounded_sig = typecheck_with_prelude(Source::source(
        "n -> match n.next do | Some m -> m | None -> n end",
    ))
    .expect("F-bounded polymorphic record function must typecheck")
    .to_string();
    assert_eq!(f_bounded_sig, "a has { next :: Option[a] } => a -> a");

    // 3. `filter .healthy hosts` preserves nominal `List[Host-Telemetry]` type.
    let filter_hosts = r#"
record Host-Telemetry = { name :: String, healthy :: Bool }
hosts = [
    Host-Telemetry { name = "web-1", healthy = true },
    Host-Telemetry { name = "web-2", healthy = false },
]
filter .healthy hosts
"#;
    let filter_ty = typecheck_with_prelude(Source::source(filter_hosts))
        .expect("filter .healthy hosts must typecheck")
        .to_string();
    assert_eq!(filter_ty, "List[Host-Telemetry]");

    // 4. Writable `r has { val :: a } => r -> r` preserves nominal type,
    //    rejects missing fields, rejects over-constrained body, and round-trips
    //    verbatim through `Scheme::to_string()` and LSP hover.
    let has_fields_src = r#"
record Box[a] = { val :: a, tag :: String }
touch :: r has { val :: a } => r -> r
touch = r -> do
    _ = r.val
    r
end
b :: Box[Int] = touch (Box { val = 41, tag = "k" })
b.val + 1
"#;
    assert_eq!(
        host.eval_str(has_fields_src)
            .expect("touch :: r has { val :: a } => r -> r must preserve nominal Box Int"),
        Data::Integer(42)
    );

    let touch_sig = typecheck_with_prelude(Source::source(
        "r -> do _ = r.val\n r end",
    ))
    .unwrap()
    .to_string();
    assert_eq!(touch_sig, "a has { val :: b } => a -> a");
    let roundtrip_src = format!(
        "f :: {}\nf = r -> do\n    _ = r.val\n    r\nend\nf",
        touch_sig
    );
    assert!(
        typecheck_with_prelude(Source::source(&roundtrip_src)).is_ok(),
        "printed multi-position HasFields signature `{}` must re-parse verbatim",
        touch_sig
    );

    let single_use_sig = typecheck_with_prelude(Source::source("r -> r.host"))
        .unwrap()
        .to_string();
    assert_eq!(single_use_sig, "{ host :: a, .. } -> a");
    let single_roundtrip = format!("f :: {}\nf = r -> r.host\nf", single_use_sig);
    assert!(
        typecheck_with_prelude(Source::source(&single_roundtrip)).is_ok(),
        "printed single-use HasFields signature `{}` must re-parse verbatim",
        single_use_sig
    );

    // Reject missing required field on `r has { ... }`.
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
record Empty-Tag = { tag :: String }
touch :: r has { val :: a } => r -> r
touch = r -> do
    _ = r.val
    r
end
touch (Empty-Tag { tag = "x" })
"#
        ))
        .is_err(),
        "calling r has {{ val :: a }} function on record missing val must fail"
    );

    // Reject over-constrained body accessing undeclared field `.other`.
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
bad :: r has { val :: a } => r -> Int
bad = r -> r.other
"#
        ))
        .is_err(),
        "body accessing undeclared field .other under r has {{ val :: a }} must fail"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
bad :: { val :: Int, .. } -> Int
bad = r -> r.other
"#
        ))
        .is_err(),
        "body accessing undeclared field .other under {{ val :: Int, .. }} must fail"
    );

    // LSP hover renders `touch` with round-trippable `has { ... }` constraint.
    let analysis = inspect::analyze_document(Source::source(has_fields_src));
    assert!(
        analysis.diagnostics.is_empty(),
        "LSP analysis on has-fields program must have zero diagnostics, got: {:?}",
        analysis.diagnostics
    );
    assert!(
        analysis
            .hovers
            .iter()
            .any(|h| h.contents.contains("has { val ::")),
        "LSP hover must render `has {{ val :: ... }}` constraint, got: {:?}",
        analysis.hovers
    );

    // 5. `opaque record` does not unify with raw structural `Ty::Record` or
    //    another record even inside its defining module, stays usable inside,
    //    and stays sealed outside.
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
m = module do
    @pub { Token, make-tok }
    opaque record Token = { raw :: String }
    record Plain = { raw :: String }
    make-tok = s -> Token { raw = s }
    bad :: Plain = Token { raw = "x" }
end
m
"#
        ))
        .is_err(),
        "opaque record must not unify with another record even inside its defining module"
    );
    let opaque_ok = r#"
m = module do
    @pub { Token, make-tok, tok-len, peek }
    opaque record Token = { raw :: String }
    make-tok = s -> Token { raw = s }
    tok-len :: Token -> Int
    tok-len = t -> str-len t.raw
    peek = -> str-len (make-tok "hi").raw
end
use m.{ Token, make-tok, tok-len, peek }
(tok-len (make-tok "secret"), peek ())
"#;
    assert_eq!(
        host.eval_str(opaque_ok)
            .expect("opaque record must allow field access inside defining module"),
        Data::tuple(vec![Data::Integer(6), Data::Integer(2)])
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
m = module do
    @pub { Token, make-tok }
    opaque record Token = { raw :: String }
    make-tok = s -> Token { raw = s }
end
use m.{ Token, make-tok }
generic-raw = t -> str-len t.raw
generic-raw (make-tok "secret")
"#
        ))
        .is_err(),
        "polymorphic HasFields function outside module must not pierce sealed opaque record"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
m = module do
    @pub { Token, make-tok }
    opaque record Token = { raw :: String }
    make-tok = s -> Token { raw = s }
end
use m.{ Token, make-tok }
(make-tok "secret").raw
"#
        ))
        .is_err(),
        "sealed opaque record must reject field access outside its defining module"
    );

    // 6. Untagged-record union `match` guard: rejects overlapping nominal
    //    records (`Meters | Seconds`) while keeping disjoint records and
    //    `Meters | Int` sound.
    let overlap_err = typecheck_with_prelude(Source::source(
        r#"
record Meters = { val :: Int }
record Seconds = { val :: Int }
f :: (Meters | Seconds) -> Int
f = x -> match x do
    | Meters { val } -> val
    | Seconds { val } -> val * 10
end
f (Meters { val = 1 })
"#,
    ))
    .expect_err("overlapping nominal records in union match must be rejected")
    .to_string();
    assert!(
        overlap_err.contains("no runtime type tag") && overlap_err.contains("type"),
        "expected untagged-record overlap error recommending `type` variant, got:\n{}",
        overlap_err
    );

    let disjoint_union = r#"
record Rec-A = { a :: Int }
record Rec-B = { b :: String }
record Meters = { val :: Int }

f :: (Rec-A | Rec-B) -> Int
f = x -> match x do
    | Rec-A { a } -> a + 1
    | Rec-B { b } -> str-len b
end

g :: (Meters | Int) -> Int
g = x -> match x do
    | Meters { val } -> val * 2
    | n -> n + 1
end

(f (Rec-A { a = 10 }), f (Rec-B { b = "kikko" }), g (Meters { val = 4 }), g 9)
"#;
    assert_eq!(
        host.eval_str(disjoint_union)
            .expect("disjoint nominal record union and Meters | Int must pass"),
        Data::tuple(vec![
            Data::Integer(11),
            Data::Integer(5),
            Data::Integer(8),
            Data::Integer(10),
        ])
    );

    // 7. `record-keys`, `record-has`, `record-to-map`, and `record-merge` work
    //    on unsealed nominal `record`s and reject sealed `opaque record`s.
    let builtins_on_nominal = r#"
record Pair-Nums = { a :: Int, b :: Int }
record Extra-Tag = { tag :: String }
p = Pair-Nums { a = 1, b = 2 }
e = Extra-Tag { tag = "ok" }
m = record-to-map p
merged = record-merge p e
(count (record-keys p), record-has "a" p, map-get "b" m, merged.a, merged.tag)
"#;
    assert_eq!(
        host.eval_str(builtins_on_nominal)
            .expect("record builtins must work on unsealed nominal records"),
        Data::tuple(vec![
            Data::Integer(2),
            Data::Boolean(true),
            Data::label("Some", Data::Integer(2)),
            Data::Integer(1),
            Data::string("ok"),
        ])
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
m = module do
    @pub { Vault, mk }
    opaque record Vault = { pin :: Int }
    mk = n -> Vault { pin = n }
end
record-keys (m.mk 1234)
"#
        ))
        .is_err(),
        "record-keys must reject sealed opaque record outside its defining module"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
m = module do
    @pub { Vault, mk }
    opaque record Vault = { pin :: Int }
    mk = n -> Vault { pin = n }
end
record-to-map (m.mk 1234)
"#
        ))
        .is_err(),
        "record-to-map must reject sealed opaque record outside its defining module"
    );
}

#[test]
fn batch3_syntax_parser_macros_and_diagnostics_polish() {
    let mut host = Host::sandbox(500_000);

    // 10. Parenthesized nullary constructor patterns and unparenthesized hints.
    let nullary_ok = r#"
add-opt (Some x) y = x + y
add-opt (None) y = y

lam = (None) y -> y + 1

(add-opt (Some 10) 5, add-opt None 7, lam None 41)
"#;
    assert_eq!(
        host.eval_str(nullary_ok)
            .expect("parenthesized (None) must stop parameter absorption"),
        Data::tuple(vec![Data::Integer(15), Data::Integer(7), Data::Integer(42)])
    );

    let err_eq = typecheck_with_prelude(Source::source(
        "add-opt (Some x) y = x + y\nadd-opt None y = y\n",
    ))
    .expect_err("unparenthesized None in multi-arg clause must error")
    .to_string();
    assert!(
        err_eq.contains("(None)"),
        "expected `(None)` hint in multi-clause arity mismatch, got:\n{}",
        err_eq
    );

    let err_lam = typecheck_with_prelude(Source::source("f = None y -> y\nf None\n"))
        .expect_err("bare None absorbing payload must error")
        .to_string();
    assert!(
        err_lam.contains("(None)"),
        "expected `(None)` hint when nullary constructor absorbs pattern, got:\n{}",
        err_lam
    );

    // 11. `end` and `do` shorthand record punning plus formatter idempotence.
    let pun_src = r#"
record Span-Rec = { start :: Int, end :: Int }
record Step-Rec = { do :: Int, end :: Int }

start = 3
end = 9
s1 = Span-Rec { start, end }
s2 = Span-Rec {
    start,
    end
}
Span-Rec { start = a, end = b } = s1
Span-Rec { start = c, end } = s2

do = 11
st = Step-Rec { do, end }

(a, b, c, s1.end, st.do, st.end)
"#;
    assert_eq!(
        host.eval_str(pun_src)
            .expect("`end` and `do` shorthand record punning must work"),
        Data::tuple(vec![
            Data::Integer(3),
            Data::Integer(9),
            Data::Integer(3),
            Data::Integer(9),
            Data::Integer(11),
            Data::Integer(9),
        ])
    );
    let formatted_pun =
        kikkoscript::format::format_source("record Span = { start :: Int, end :: Int }\nmk = s -> Span { start, end }\n")
            .expect("formatter must accept `end` record punning");
    let formatted_pun_2 = kikkoscript::format::format_source(&formatted_pun)
        .expect("second format pass must succeed");
    assert_eq!(formatted_pun, formatted_pun_2);

    // 12. Syntax and parser ergonomics: `[a, ..]`, `split_arms_on_bar`, `t.0`,
    //     direct `:=` in `if`/`->`, `impl` equation syntax, and `_` separators.
    let ergo_src = r#"
;; 12a. `[a, ..]` unnamed rest in list patterns
head-or-zero = xs -> match xs do
    | [a, ..] -> a
    | [] -> 0
end
any-list = xs -> match xs do
    | [..] -> 1
end

;; 12b. `split_arms_on_bar` after body type annotation
bar-fix = x -> match x do
    | 1 -> (10 :: Int) | 2 -> 20 | _ -> 30
end
bar-unparen = x -> match x do
    | 1 -> 10 :: Int | 2 -> 20 | _ -> 30
end
bar-union :: Int -> Int | String
bar-union = x -> match x do
    | 1 -> 10 :: Int | String | 2 -> 20 | _ -> 30
end

;; 12c. Tuple projection `t.0`, `t.1`, chained `.0.1`, annotated function
pair = (10, "ok")
nested = ((1, 2), 3)
first-of :: (Int, String) -> Int
first-of = t -> t.0

;; 12d. Direct `:=` in `if` branches and lambda bodies
mut total = 0
if true do total := total + 5 else total := total + 100 end
if false do total := total + 100 else total := total + 7 end
_ = map (x -> total := total + x) [1, 2, 3]
(bump, tag) = (x -> total := total + x, 99)
bump 4

;; 12e. `impl` method equation syntax (1-arg, multi-arg, multi-clause guarded)
trait Combine[a] = do
    comb :: a -> a -> a
    label-of :: a -> String
end
type Box-Val = | Empty | Full Int
impl Combine for Box-Val = do
    comb (Empty) b = b
    comb a Empty = a
    comb (Full x) (Full y) = Full (x + y)
    label-of Empty = "empty"
    label-of (Full n) if n > 0 = "pos"
    label-of (Full _) = "nonpos"
end

;; 12f. Numeric `_` digit separators
big = 1_000_000
hex = 0xFF_FF
bin = 0b1010_0101
dec = 1_000.5_0
flt = 1_000e1_0

(
    head-or-zero [7, 8, 9],
    any-list [],
    bar-fix 2 + bar-unparen 2,
    bar-union 2,
    pair.0,
    nested.0.1,
    first-of pair,
    total,
    tag,
    label-of (comb (Full 2) (Full 3)),
    label-of Empty,
    big,
    hex,
    bin,
    dec == 1000.5,
    flt == 1000e10,
)
"#;
    assert_eq!(
        host.eval_str(ergo_src)
            .expect("all Batch 3 syntax ergonomics features must run cleanly"),
        Data::tuple(vec![
            Data::Integer(7),
            Data::Integer(1),
            Data::Integer(40),
            Data::Integer(20),
            Data::Integer(10),
            Data::Integer(2),
            Data::Integer(10),
            Data::Integer(22),
            Data::Integer(99),
            Data::string("pos"),
            Data::string("empty"),
            Data::Integer(1_000_000),
            Data::Integer(0xFFFF),
            Data::Integer(0b1010_0101),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // Bare `[1, ..]` in expression position is rejected cleanly.
    assert!(
        typecheck_with_prelude(Source::source("xs = [1, ..]\n")).is_err(),
        "bare `..` in list literal expression must fail"
    );
    // Out-of-bounds tuple index and unknown-arity tuple index fail cleanly.
    let oob_err = typecheck_with_prelude(Source::source("t = (1, 2)\nt.2\n"))
        .expect_err("t.2 on 2-tuple must fail")
        .to_string();
    assert!(oob_err.contains("out of bounds"), "got:\n{}", oob_err);
    let unk_err = typecheck_with_prelude(Source::source("f = t -> t.0\n"))
        .expect_err("unannotated t -> t.0 must fail")
        .to_string();
    assert!(unk_err.contains("known tuple type"), "got:\n{}", unk_err);

    // 13. Macro hygiene: local variable shadowing, pipe RHS, infix diagnostic.
    let macro_hygiene_src = r#"
;; Local variable bindings shadow unsigiled prelude macros (`comment`, `when`, `unless`).
comment = "a note"
c-copy = comment

mut when = 10
when := when + 5

f-param = comment -> comment
g-param = unless -> if true do unless else 0 end
m-arm = s -> match s do
    | comment if comment != "" -> comment
    | _ -> "empty"
end
when-eq x = x + 1

val-mod = module do
    @pub { comment }
    comment = "from-mod"
end
use-shadow = do
    use val-mod.{ comment }
    comment
end

;; Pipe RHS macro calls
macro adder = [n] -> quote do x -> x + $n end
piped = 5 |> adder 10 |> adder 2

;; Zero-arg macro on pipe RHS
macro dbl-fn = [] -> quote do x -> x * 2 end
piped-zero = 7 |> dbl-fn |> adder 1

(c-copy, when, f-param "ok", g-param 8, m-arm "hi", when-eq 4, use-shadow, piped, piped-zero)
"#;
    assert_eq!(
        host.eval_str(macro_hygiene_src)
            .expect("local lexical shadowing and pipe RHS macro calls must work"),
        Data::tuple(vec![
            Data::string("a note"),
            Data::Integer(15),
            Data::string("ok"),
            Data::Integer(8),
            Data::string("hi"),
            Data::Integer(5),
            Data::string("from-mod"),
            Data::Integer(17),
            Data::Integer(15),
        ])
    );

    let infix_mac_err = typecheck_with_prelude(Source::source(
        "macro dbl = [x] -> quote do $x * 2 end\ny = 1 + dbl 5\n",
    ))
    .expect_err("unparenthesized macro after infix + must emit direct hint")
    .to_string();
    assert!(
        infix_mac_err.contains("1 + (dbl") || infix_mac_err.contains("parenthesize"),
        "expected infix macro parenthesization hint, got:\n{}",
        infix_mac_err
    );

    // 14. `quote { ... }` block-statement diagnostic and private `#mh` macro helpers.
    let quote_brace_err = typecheck_with_prelude(Source::source(
        "macro bad = [x] -> quote {\n    tmp = $x + 1\n    tmp * 2\n}\n",
    ))
    .expect_err("block statements inside `quote { ... }` must hint `quote do ... end`")
    .to_string();
    assert!(
        quote_brace_err.contains("quote do ... end"),
        "expected `quote do ... end` hint, got:\n{}",
        quote_brace_err
    );

    let quote_expr_err = typecheck_with_prelude(Source::source(
        "macro bad = [x] -> quote { $x + 1 }\n",
    ))
    .expect_err("infix expression inside `quote { ... }` must hint `quote do ... end`")
    .to_string();
    assert!(
        quote_expr_err.contains("quote do ... end"),
        "expected `quote do ... end` hint, got:\n{}",
        quote_expr_err
    );

    let priv_helper_src = r#"
helper-mod = module do
    @pub { wrap }
    secret-triple x = x * 3
    macro wrap = [v] -> quote do secret-triple ($v) end
end
use helper-mod.{ wrap }
wrap 14
"#;
    assert_eq!(
        host.eval_str(priv_helper_src)
            .expect("macro must access private module helper via hidden `#mh` export"),
        Data::Integer(42)
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
helper-mod = module do
    @pub { wrap }
    secret-triple x = x * 3
    macro wrap = [v] -> quote do secret-triple ($v) end
end
helper-mod.secret-triple 14
"#
        ))
        .is_err(),
        "private macro helper must NOT be accessible via `.` from outside module"
    );
    assert!(
        typecheck_with_prelude(Source::source(
            r#"
helper-mod = module do
    @pub { wrap }
    secret-triple x = x * 3
    macro wrap = [v] -> quote do secret-triple ($v) end
end
use helper-mod.{ secret-triple }
"#
        ))
        .is_err(),
        "private macro helper must NOT be importable via `use`"
    );
    // `std.os.__cmd-run` is no longer leaked into `@pub` or `use std.os.{ .. }`.
    assert!(
        typecheck_with_prelude(Source::source("std.os.__cmd-run [\"echo\"]\n")).is_err(),
        "std.os.__cmd-run must not be publicly accessible via `.`"
    );
    assert!(
        typecheck_with_prelude(Source::source("use std.os.{ __cmd-run }\n")).is_err(),
        "std.os.__cmd-run must not be importable via `use`"
    );
    assert!(
        typecheck_with_prelude(Source::source("use std.os.{ .. }\n__cmd-run [\"echo\"]\n"))
            .is_err(),
        "std.os.__cmd-run must not be imported by wildcard `use std.os.{{ .. }}`"
    );
    // `kk doc` hides private macro helpers.
    let doc = kikkoscript::docgen::extract_module_doc(Source::source(
        "@pub { wrap }\nsecret-triple x = x * 3\nmacro wrap = [v] -> quote do secret-triple ($v) end\n",
    ));
    assert!(
        !doc.symbols.iter().any(|s| s.name.contains("secret-triple")),
        "kk doc must not expose private macro helpers: {:?}",
        doc.symbols
    );

    // 15. Diagnostic and hint sweep.
    let stale_mod = typecheck_with_prelude(Source::source("m = module\n"))
        .expect_err("incomplete module must fail")
        .to_string();
    assert!(stale_mod.contains("do ... end"), "got:\n{}", stale_mod);

    let at_pat = typecheck_with_prelude(Source::source("f = cfg @ (a, b) -> a\n"))
        .expect_err("prefix `@` pattern must hint `pattern as name`")
        .to_string();
    assert!(at_pat.contains("pattern as name"), "got:\n{}", at_pat);

    let trailing_spread = typecheck_with_prelude(Source::source(
        "record Cfg = { host :: String, port :: Int }\nc = Cfg { host = \"a\", port = 80 }\nc2 = Cfg { port = 9090, ..c }\n",
    ))
    .expect_err("trailing ..base update must hint leading-base order")
    .to_string();
    assert!(
        trailing_spread.contains("Cfg { ..base, field = val }"),
        "got:\n{}",
        trailing_spread
    );

    let rat_ovf = host
        .eval_str(
            r#"
step = (w, n) -> if n == 0 do w else step (w * 0.99 + 0.01, n - 1) end
step (0.5, 40)
"#,
        )
        .expect_err("iterative Rat loop must overflow with Float hint")
        .to_string();
    assert!(
        rat_ovf.contains("Rational overflow") && rat_ovf.contains(":: Float") && rat_ovf.contains("0.0e0"),
        "got:\n{}",
        rat_ovf
    );

    let str_ord = typecheck_with_prelude(Source::source("\"a\" < \"b\"\n"))
        .expect_err("`<` on String must hint str-compare / std.ord")
        .to_string();
    assert!(
        str_ord.contains("str-compare") && str_ord.contains("std.ord"),
        "got:\n{}",
        str_ord
    );

    let neg_fn = typecheck_with_prelude(Source::source("-abs 5\n"))
        .expect_err("unary `-` on function must hint `-(f x)`")
        .to_string();
    assert!(neg_fn.contains("-(f x)"), "got:\n{}", neg_fn);

    let rx_num = typecheck_with_prelude(Source::source("1 + /abc/\n"))
        .expect_err("Regex in numeric expression must hint division spaces")
        .to_string();
    assert!(rx_num.contains("a / b"), "got:\n{}", rx_num);

    let rx_call = typecheck_with_prelude(Source::source("x = 10\nx /2 + x /2\n"))
        .expect_err("x /2 + x /2 parsed as Int called with Regex must hint division spaces")
        .to_string();
    assert!(rx_call.contains("a / b"), "got:\n{}", rx_call);

    for (pat, expected_hint) in [
        ("/[a-z]/", "<[a..z]>"),
        ("/a{1,3}/", "** n..m"),
        ("/(?:abc)/", "[...]"),
        ("/(?=abc)/", "<?before ...>"),
        ("/(?!abc)/", "<!before ...>"),
        ("/(?<name>a)/", "$<name>=(...)"),
    ] {
        let msg = typecheck_with_prelude(Source::source(pat))
            .expect_err(&format!("PCRE regex `{}` must fail with hint", pat))
            .to_string();
        assert!(
            msg.contains(expected_hint),
            "regex `{}` expected hint `{}` in:\n{}",
            pat,
            expected_hint,
            msg
        );
    }

    let use_colons = typecheck_with_prelude(Source::source("use std::io\n"))
        .expect_err("`use std::io` must hint `.`")
        .to_string();
    assert!(use_colons.contains("use a.b"), "got:\n{}", use_colons);

    let use_star = typecheck_with_prelude(Source::source("use std.*\n"))
        .expect_err("`use std.*` must hint `{ .. }`")
        .to_string();
    assert!(use_star.contains("{ .. }"), "got:\n{}", use_star);

    let use_brace_star = typecheck_with_prelude(Source::source("use std.{ * }\n"))
        .expect_err("`use std.{ * }` must hint `{ .. }`")
        .to_string();
    assert!(use_brace_star.contains("{ .. }"), "got:\n{}", use_brace_star);
}

#[test]
fn batch4_numerics_strings_stdlib_and_par() {
    let mut host = Host::new().with_par().with_max_parallel_threads(2);

    // 1. Truncating integer `/` and `rem` satisfy `(a / b) * b + (a rem b) == a`,
    //    while `mod`, `div-euclid`, and `rem-euclid` provide Euclidean division & remainder.
    let int_div_ok: bool = host
        .eval_str_as(
            r#"
pairs = [(-7, 3), (7, -3), (-7, -3), (7, 3), (-3, 5), (0, 5)]
ident-ok = all ((a, b) -> (a / b) * b + (a rem b) == a) pairs
trunc-vals = ((-7) / 3, (-7) rem 3, 7 / (-3), 7 rem (-3), (-7) / (-3), (-7) rem (-3))
euclid-vals = (
    div-euclid (-7) 3, rem-euclid (-7) 3,
    div-euclid (-3) 5, rem-euclid (-3) 5,
    div-euclid 7 (-3), rem-euclid 7 (-3),
)
mod-vals = ((-7) mod 3, (-3) mod 5, 7 mod (-3), (-7) mod (-3))
z1 = try-condition (-> div-euclid 7 0) |> is-err
z2 = try-condition (-> rem-euclid 7 0) |> is-err
ident-ok
    and trunc-vals == (-2, -1, -2, 1, 2, -1)
    and euclid-vals == (-3, 2, -1, 2, -2, 1)
    and mod-vals == (2, 2, 1, 2)
    and z1 and z2
"#,
        )
        .expect("integer division and Euclidean builtins must succeed");
    assert!(int_div_ok);

    // 2. Float predicates (`is-nan`, `is-inf`, `is-finite`) and total-order
    //    Float comparisons (`NaN == NaN`, `NaN <= NaN`, `NaN > +Inf`, `-0.0 == 0.0`).
    let float_ok: bool = host
        .eval_str_as(
            r#"
nan = sqrt (-1.0e0)
pos-inf = exp 1000.0e0
neg-inf = -(exp 1000.0e0)
neg-zero = -0.0e0
preds = (
    is-nan nan, is-nan 1.0e0, is-nan pos-inf,
    is-inf pos-inf, is-inf neg-inf, is-inf nan, is-inf 1.0e0,
    is-finite 1.0e0, is-finite neg-zero, is-finite nan, is-finite pos-inf,
)
ord-laws = (
    nan == nan,
    nan <= nan,
    nan >= nan,
    not (nan < nan),
    not (nan > nan),
    pos-inf < nan,
    nan > pos-inf,
    neg-inf < 0.0e0,
    neg-zero == 0.0e0,
    neg-zero <= 0.0e0,
    0.0e0 <= neg-zero,
)
sorted = list-sort [3.0e0, nan, neg-inf, 1.0e0, pos-inf]
sort-ok = match sorted do
    | [a, 1.0e0, 3.0e0, b, c] -> is-inf a and a < 0.0e0 and is-inf b and b > 0.0e0 and is-nan c
    | _ -> false
end
preds == (true, false, false, true, true, false, false, true, true, false, false)
    and ord-laws == (true, true, true, true, true, true, true, true, true, true, true)
    and sort-ok
"#,
        )
        .expect("float predicates and total ordering must succeed");
    assert!(float_ok);

    // 3. Raku-congruent decimal `Display` for `Rat` (exact terminating decimals,
    //    clean decimal precision for non-terminating, exact numerator/denominator preserved).
    let rat_ok: bool = host
        .eval_str_as(
            r#"
r-third = rat 1 3
r-two-thirds = rat 2 3
to-string 1.5 == "1.5"
    and to-string (0.1 + 0.2) == "0.3"
    and to-string (rat 15 4) == "3.75"
    and to-string (rat 6 2) == "3"
    and to-string (rat (-1) 8) == "-0.125"
    and to-string r-third == "0.333333"
    and to-string r-two-thirds == "0.666667"
    and rat-num r-third == 1
    and rat-den r-third == 3
    and r-third * rat 3 1 == 1.0
"#,
        )
        .expect("Raku-congruent Rat display must succeed");
    assert!(rat_ok);

    // 4. `str-byte-slice` raises recoverable `:std/invalid-utf8-boundary` with `:use-value`
    //    restart on mid-codepoint and out-of-range offsets; `str-byte-slice-opt` is pure total.
    let slice_ok: bool = host
        .eval_str_as(
            r#"
pure-slice :: Int -> Int -> String -> Option[String] can ()
pure-slice = a b s -> str-byte-slice-opt a b s

emoji = "a🦀b"
p1 = pure-slice 0 1 emoji == Some "a"
p2 = pure-slice 1 5 emoji == Some "🦀"
p3 = pure-slice 1 3 emoji == None
p4 = pure-slice (-1) 2 emoji == None
p5 = pure-slice 2 1 emoji == None
p6 = pure-slice 0 99 emoji == None

ok-val = str-byte-slice 1 5 emoji == "🦀"
caught-mid = do
    on-raise do
        | :std/invalid-utf8-boundary info if is-record info -> do
            m = record-to-map info
            match (map-get "start" m, map-get "end" m, map-get "byte-len" m) do
                | (Some start, Some stop, Some byte-len) if is-int start and is-int stop and is-int byte-len ->
                    (start, stop, byte-len)
                | _ -> (0, 0, 0)
            end
        end
    end
    _ = str-byte-slice 1 3 emoji
    (0, 0, 0)
end
restarted = do
    on-raise err do
        | :std/invalid-utf8-boundary _ -> err.restart :use-value "fallback"
    end
    "[" ~ str-byte-slice 1 3 emoji ~ "]"
end
defaulted = with-default "safe" (-> str-byte-slice 0 99 emoji)
p1 and p2 and p3 and p4 and p5 and p6
    and ok-val
    and caught-mid == (1, 3, 6)
    and restarted == "[fallback]"
    and defaulted == "safe"
"#,
        )
        .expect("recoverable str-byte-slice and pure str-byte-slice-opt must succeed");
    assert!(slice_ok);

    // 5. `result-or`, Rust-faithful data-last `ok-or`, `map-err`, and data-last `record-merge`.
    let stdlib_ok: bool = host
        .eval_str_as(
            r#"
record Base-Cfg = { host :: String, port :: Int }
record Override-Cfg = { port :: Int, tls :: Bool }

r1 = Ok 10 |> result-or 0
r2 = Err "boom" |> result-or 99
r3 = Some 42 |> ok-or "missing"
r4 = (None :: Option[Int]) |> ok-or "missing"
r5 = (Err 404 :: Result[Int, Int]) |> map-err (code -> "err:" ~ to-string code)
r6 = Ok 7 |> map-err ((code :: Int) -> "err:" ~ to-string code)

base = Base-Cfg { host = "localhost", port = 8080 }
over = Override-Cfg { port = 443, tls = true }
merged = base |> record-merge over
merged-direct = record-merge over base

r1 == 10
    and r2 == 99
    and r3 == Ok 42
    and r4 == Err "missing"
    and r5 == Err "err:404"
    and r6 == Ok 7
    and merged.host == "localhost"
    and merged.port == 443
    and merged.tls
    and merged-direct.port == 443
"#,
        )
        .expect("result-or, ok-or, map-err, and data-last record-merge must succeed");
    assert!(stdlib_ok);

    // 6. `std.par` shallow primitive container fast-skip + accurate `"Resource"` error
    //    when a deep compound input graph exceeds the 250,000-node safety scan cap.
    let shallow_par_ok: bool = host
        .eval_str_as(
            r#"
use std.par as par
record Pt = { x :: Int, y :: Int }
pts = map (i -> Pt { x = i, y = i * 2 }) (range 0 500)
sums = par.map (p -> p.x + p.y) pts
count sums == 500 and nth 0 sums == 0 and nth 499 sums == 1497
"#,
        )
        .expect("std.par over primitive-field records must pass");
    assert!(shallow_par_ok);

    // Build > 250,000 unique nested compound nodes (`List` of 17 elements > shallow width cap)
    // and invoke `Host::par_call` directly to verify the 3-way check returns `Resource`,
    // NOT the misleading `Concurrency` (`mut`) error.
    let id_fn = host.eval_str("x -> x").expect("compile identity fn");
    let big_items: Vec<Data> = (0..14_800i64)
        .map(|i| {
            let mut outer = Vec::with_capacity(17);
            for j in 0..17i64 {
                // Depth 3 nested tuples defeat shallow fast-skip and create 17 + 1 = 18 unique
                // compound heap nodes per item (14,800 * 18 = 266,400 > 250,000).
                outer.push(Data::tuple(vec![Data::tuple(vec![Data::tuple(vec![
                    Data::Integer(i),
                    Data::Integer(j),
                ])])]));
            }
            Data::list(outer)
        })
        .collect();
    let par_err = host
        .par_call::<Data, Data>(&id_fn, big_items)
        .expect_err("deep graph > 250,000 unique compound nodes must fail safety scan");
    match par_err {
        kikkoscript::HostError::Runtime(trace) => {
            assert_eq!(
                trace.kind(),
                "Resource",
                "expected Resource error, got: {}",
                trace
            );
            assert!(
                trace.to_string().contains("safety-scan node budget"),
                "expected accurate safety-scan message, got: {}",
                trace
            );
        }
        other => panic!("expected HostError::Runtime(Resource), got: {:?}", other),
    }

    // Conversely, 260,000 flat `(Int, Int)` tuples fast-skip cleanly via `is_shallow_primitive_only`.
    let flat_items: Vec<Data> = (0..260_000i64)
        .map(|i| Data::tuple(vec![Data::Integer(i), Data::Integer(1)]))
        .collect();
    let sum_pair = host.eval_str("(a, b) -> a + b").expect("compile pair adder");
    let flat_out: Vec<i64> = host
        .par_call(&sum_pair, flat_items)
        .expect("260,000 flat primitive tuples must pass shallow fast-skip without hitting node cap");
    assert_eq!(flat_out.len(), 260_000);
    assert_eq!(flat_out[0], 1);
    assert_eq!(flat_out[259_999], 260_000);
}

#[test]
fn batch5_performance_cliffs_and_fbip_completeness() {
    use kikkoscript::{
        common::{
            bytecode::{decode_host_bytecode, encode_host_bytecode},
            opcode::Opcode,
        },
        compile_source_checked,
    };

    // 1. O(1) `list-get` and O(1) `nth` (including negative/OOB conditions & `:use-value` restart).
    let list_get_ok: bool = Host::sandbox(600_000)
        .eval_str_as(
            r#"
xs = range 0 20000
basic = (
    list-get 0 xs == Some 0,
    list-get 19999 xs == Some 19999,
    list-get 20000 xs == None,
    list-get (-1) xs == None,
    (xs |> list-get 42) == Some 42,
    nth 19999 xs == 19999,
)
neg-msg = do
    on-raise do
        | :std/index-out-of-bounds info if is-record info ->
            match map-get "message" (record-to-map info) do
                | Some message if is-string message -> message
                | _                                 -> ""
            end
    end
    _ = nth (-3) xs
    ""
end
oob-restarted = do
    on-raise do
        | :std/index-out-of-bounds _ -> 777
    end
    nth 99999 xs
end
;; 500 lookups at index 19,999 would exceed 10M steps if `nth` were O(N).
loop-nth = (i, acc) -> if i == 0 do acc else loop-nth (i - 1, acc + nth 19999 xs) end
sum-nth = loop-nth (500, 0)
basic == (true, true, true, true, true, true)
    and neg-msg == "List index cannot be negative"
    and oob-restarted == 777
    and sum-nth == 500 * 19999
"#,
        )
        .expect("O(1) list-get and nth must succeed within tight step budget");
    assert!(list_get_ok);

    // 2. O(1) `KkStr` `is_flat_ascii` fast paths (`str-len`, `str-at`, `str-slice`,
    //    `str-scalar-len`, `str-scalar-slice`, `str-index-of`, `str-is-nfc`) while
    //    preserving exact UAX #29 grapheme semantics for `\r\n` and Unicode clusters.
    let ascii_fast_ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
big = str-repeat 10000 "0123456789"
loop-str = (i, acc) -> if i == 0 do
    acc
else
    n = str-len big
    sn = str-scalar-len big
    ch = str-at 99999 big |> option-or ""
    sl = str-slice 50000 50005 big
    ssl = str-scalar-slice 50000 50005 big
    ok = n == 100000 and sn == 100000 and ch == "9" and sl == "01234" and ssl == "01234" and str-is-nfc big
    loop-str (i - 1, acc and ok)
end
;; 400 iterations over a 100 KB ASCII string would require 40M+ steps without O(1) flat-ASCII cache.
fast-ok = loop-str (400, true)
crlf = "a\r\nb"
emoji = "a👨‍👩‍👧‍👦b"
non-ascii-ok = (
    str-len crlf == 3,
    str-scalar-len crlf == 4,
    str-at 1 crlf == Some "\r\n",
    str-slice 1 2 crlf == "\r\n",
    str-len emoji == 3,
    str-at 1 emoji == Some "👨‍👩‍👧‍👦",
    str-index-of "bc" "abcdef" == Some 1,
    str-index-of "b" crlf == Some 2,
    str-nfc big == big,
)
fast-ok and non-ascii-ok == (true, true, true, true, true, true, true, true, true)
"#,
        )
        .expect("O(1) flat-ASCII string fast paths and UAX #29 fallback must succeed");
    assert!(ascii_fast_ok);

    // 3. Zero-copy `Data::Bytes` (`KkBytes`) slicing + retention compaction + CoW isolation.
    let bytes_ok: bool = Host::sandbox(2_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str_as(
            r#"
big-str = str-repeat 1024 "0123456789abcdef"
big = bytes-from-str big-str
;; 400 half-buffer slices (400 * 8 KiB = 3.2 MiB if copied) stay well under 512 KiB via zero-copy sharing.
slice-loop = (i, acc) -> if i == 0 do
    acc
else
    s = bytes-slice 100 8292 big
    slice-loop (i - 1, acc + bytes-len s)
end
total-sliced = slice-loop (400, 0)
a = bytes-slice 0 4 big
b = bytes-slice 4 8 big
a-mod = bytes-set 0 65 a
conc = a ++ b
hex-ok = bytes-to-hex (bytes-slice 0 4 (bytes-from-list [1, 2, 3, 4, 5])) == "01020304"
sha-ok = sha256-hex (bytes-slice 0 3 (bytes-from-str "abcdef")) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
u32-ok = bytes-read-u32-be 0 (bytes-slice 1 5 (bytes-from-list [0, 0, 0, 1, 2, 9])) == Some 258
;; Distinct slices of the same buffer compare unequal; CoW mutation leaves original untouched.
total-sliced == 400 * 8192
    and a != b
    and bytes-to-str a == Ok "0123"
    and bytes-to-str b == Ok "4567"
    and bytes-to-str a-mod == Ok "A123"
    and bytes-to-str conc == Ok "01234567"
    and hex-ok and sha-ok and u32-ok
"#,
        )
        .expect("zero-copy KkBytes slicing and CoW mutation must succeed within 512 KiB budget");
    assert!(bytes_ok);

    // 4. Multi-field `RecordUpdate` `TakeField` FBIP regardless of field order + soundness guards.
    let multi_field_src = r#"
record St = { xs :: List[Int], count :: Int, tag :: Int }
step = (n, st) -> if n == 0 do
    st
else
    step (n - 1, St { ..st, xs = st.xs ++ [n], count = st.count + 1 })
end
res = step (4000, St { xs = [], count = 0, tag = 7 })
(list-len res.xs, res.count, res.tag)
"#;
    let (mf_lam, _) = compile_source_checked(Source::source(multi_field_src)).expect("compile");
    assert!(
        mf_lam.count_opcode(Opcode::TakeFieldAt) + mf_lam.count_opcode(Opcode::TakeField) >= 2,
        "multi-field dead-base record update must emit TakeField/TakeFieldAt for BOTH xs and count"
    );
    let mf_res: (i64, i64, i64) = Host::sandbox(4_000_000)
        .with_memory_budget(1024 * 1024)
        .eval_str_as(multi_field_src)
        .expect("multi-field TakeField FBIP must run O(N) within 1 MiB budget");
    assert_eq!(mf_res, (4000, 4000, 7));

    // Soundness: whole-record read in a later field (`helper st`), duplicate field read
    // (`copy = st.xs`), and non-overwritten field read (`st.tag`) all stay 100% pure.
    let mf_sound_ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
record St2 = { xs :: List[Int], copy :: List[Int], count :: Int, tag :: Int }
helper = r -> count r.xs + r.tag
s0 = St2 { xs = [1, 2], copy = [], count = 0, tag = 10 }
s1 = St2 { ..s0, xs = s0.xs ++ [3], count = helper s0 }
s2 = St2 { ..s1, xs = s1.xs ++ [4], copy = s1.xs }
s3 = St2 { ..s2, xs = s2.xs ++ [s2.tag] }
s1.xs == [1, 2, 3] and s1.count == 12
    and s2.xs == [1, 2, 3, 4] and s2.copy == [1, 2, 3]
    and s3.xs == [1, 2, 3, 4, 10]
"#,
        )
        .expect("TakeField soundness guards must preserve exact immutable values");
    assert!(mf_sound_ok);

    // 5. Guarded `Opcode::TakeCap` for captured `mut` collections + aliasing/re-entrancy soundness.
    let takecap_src = r#"
record Acc = { n :: Int, tag :: String }
mut xs = []
mut buf = ""
mut m = {}
mut s = #{}
mut acc = Acc { n = 0, tag = "ok" }

push-all = k -> if k == 0 do
    ()
else
    xs := [..xs, k]
    buf := buf ~ "ab"
    m := map-assoc k k m
    s := set-conj k s
    acc := Acc { ..acc, n = acc.n + 1 }
    push-all (k - 1)
end

push-all 2000
((list-len xs, str-byte-len buf, map-count m), (set-count s, acc.n, acc.tag))
"#;
    let (tc_lam, _) = compile_source_checked(Source::source(takecap_src)).expect("compile");
    assert!(
        tc_lam.count_opcode(Opcode::TakeCap) >= 5,
        "pure non-reentrant captured mut updates must emit Opcode::TakeCap (found {})",
        tc_lam.count_opcode(Opcode::TakeCap)
    );
    // Round-trip `.kkb` v2 containing `Opcode::TakeCap` and verify clean execution under 2 MiB.
    let kkb_bytes = encode_host_bytecode(&tc_lam, &[]).expect("encode kkb with TakeCap");
    let (decoded_lam, _) = decode_host_bytecode(&kkb_bytes).expect("decode kkb with TakeCap");
    assert!(decoded_lam.verify_detailed().is_ok());
    assert!(decoded_lam.count_opcode(Opcode::TakeCap) >= 5);

    let tc_res: ((i64, i64, i64), (i64, i64, String)) = Host::sandbox(5_000_000)
        .with_memory_budget(2 * 1024 * 1024)
        .eval_str_as(takecap_src)
        .expect("TakeCap mut upvalue updates must run O(N) within 2 MiB budget");
    assert_eq!(tc_res, ((2000, 4000, 2000), (2000, 2000, "ok".to_string())));

    // Soundness: aliased snapshots, re-entrant RHS calls, and self-double-reads stay exact,
    // and `std.par` still rejects closures containing `TakeCap`.
    let tc_sound_ok: bool = Host::sandbox(500_000)
        .eval_str_as(
            r#"
mut log = [1, 2]
snap = log
add = x -> do
    log := [..log, x]
end
add 3

mut reent = [10]
peek-and-bump = () -> do
    cur = count reent
    reent := [..reent, 99]
    cur
end
trigger = () -> do
    reent := [..reent, peek-and-bump ()]
end
trigger ()

mut dbl = [1, 2]
dup = () -> do
    dbl := dbl ++ dbl
end
dup ()

snap == [1, 2] and log == [1, 2, 3] and reent == [10, 1] and dbl == [1, 2, 1, 2]
"#,
        )
        .expect("TakeCap aliasing, re-entrancy, and double-read soundness must hold");
    assert!(tc_sound_ok);

    let par_takecap_err = Host::new()
        .with_par()
        .eval_str(
            r#"
use std.par as par
mut xs = []
bad = n -> do
    xs := [..xs, n]
    n
end
par.map bad [1, 2, 3]
"#,
        )
        .expect_err("std.par must reject closures containing TakeCap / SaveCap");
    assert!(
        par_takecap_err.to_string().contains("mut"),
        "expected mut rejection in par-map, got: {}",
        par_takecap_err
    );

    // 6. O(N) `std.path.normalize` (tricky edge cases + 1,500-segment path under tight budget).
    let path_ok: bool = Host::sandbox(2_000_000)
        .with_memory_budget(1024 * 1024)
        .eval_str_as(
            r#"
use std.path.{ normalize }
edge-ok = (
    normalize "/a/b/../c" == "/a/c",
    normalize "/a/../../b" == "/b",
    normalize "/a/../b/../c" == "/c",
    normalize "a/.." == ".",
    normalize "a/../.." == "..",
    normalize "../../a/../b" == "../../b",
    normalize "a/../b/../.." == "..",
    normalize "///a/./b//../c" == "/a/c",
    normalize "" == ".",
)
deep-segs = map (i -> if i mod 5 == 0 do ".." else "seg" end) (range 0 1500)
deep-path = "/" ~ str-join "/" deep-segs
deep-norm = normalize deep-path
;; 1500 segments: 300 ".." (indices 0,5,10,...,1495). Index 0 clamps at root; 299 cancel 299 "seg"s;
;; remaining "seg" count = 1200 - 299 = 901.
deep-ok = count (str-split "/" deep-norm) == 902 and str-starts-with "/seg/" deep-norm
edge-ok == (true, true, true, true, true, true, true, true, true) and deep-ok
"#,
        )
        .expect("O(N) std.path.normalize must pass all edge cases and 1500-segment stress test");
    assert!(path_ok);

    // 7. Relaxed `uncurry_sst` for irrefutable `Pattern::Tuple` and `Pattern::Record` parameters
    //    unlocking multi-arg `TailCallSelfN` with zero closure allocation.
    let uncurry_src = r#"
record Pt = { x :: Int, y :: Int }

go-pair = (a, b) n -> if n == 0 do a + b else go-pair (a + 1, b + 2) (n - 1) end
go-rec = Pt { x, y } n -> if n == 0 do x + y else go-rec (Pt { x = x + 1, y = y + 2 }) (n - 1) end

partial-pair = go-pair (10, 20)
partial-rec = go-rec (Pt { x = 10, y = 20 })

(go-pair (0, 0) 5000, go-rec (Pt { x = 0, y = 0 }) 5000, partial-pair 5, partial-rec 5)
"#;
    let (unc_lam, _) = compile_source_checked(Source::source(uncurry_src)).expect("compile");
    assert!(
        unc_lam.count_opcode(Opcode::TailCallSelfN) >= 2,
        "uncurry_sst must collapse irrefutable Tuple and Record parameters into multi-arg TailCallSelfN (found {})",
        unc_lam.count_opcode(Opcode::TailCallSelfN)
    );
    let unc_res: (i64, i64, i64, i64) = Host::sandbox(2_000_000)
        .eval_str_as(uncurry_src)
        .expect("uncurried Tuple and Record recursive functions must succeed");
    assert_eq!(unc_res, (15000, 15000, 45, 45));
}

#[test]
fn wave11a_pass2d1_stdlib_indexing_exit_annotation_and_token_shape_collisions() {
    // 1. Full Holm stdlib indexing congruency: O(1) total `list-get` (including
    //    negative & out-of-bounds indices returning `None`) across `std.json`,
    //    `std.ii`, `std.cli`, and `prelude.kk`.
    let idx_ok: bool = Host::sandbox(2_500_000)
        .eval_str_as(
            r#"
big = range 0 15000
json-arr = Json-Arr (map Json-Int big)
ii-list = II-List (map II-Int big)
spec = Cmd-Spec (Cmd-Info {
    name = "demo",
    version = "1.0",
    about = "demo",
    flags = [],
    opts = [],
    args = [Arg-Spec { name = "first", help = "first arg", required = true, variadic = true }],
    subcommands = [],
    subcommand-required = true,
})
cli-ok = match std.cli.parse-args spec ["a", "b", "c"] do
    | Cli-Ok p ->
        std.cli.get-arg 0 p == Some "a"
            and std.cli.get-arg 2 p == Some "c"
            and std.cli.get-arg 3 p == None
            and std.cli.get-arg (-1) p == None
    | _ -> false
end
cli-missing = match std.cli.parse-args spec [] do
    | Cli-Err msg -> str-contains "first" msg
    | _ -> false
end
list-ok =
    list-get 0 big == Some 0
        and list-get 14999 big == Some 14999
        and list-get 15000 big == None
        and list-get (-1) big == None
        and list-get (-999999) big == None
json-ok =
    std.json.get-index 14999 json-arr == Some (Json-Int 14999)
        and std.json.get-index (-1) json-arr == None
        and std.json.get-index 15000 json-arr == None
ii-ok =
    std.ii.get-index 14999 ii-list == Some (II-Int 14999)
        and std.ii.get-index (-1) ii-list == None
        and std.ii.get-index 15000 ii-list == None
cli-ok and cli-missing and list-ok and json-ok and ii-ok
"#,
        )
        .expect("O(1) stdlib indexing across list-get, std.json, std.ii, and std.cli must succeed");
    assert!(idx_ok);

    // 2. `std.io.exit` parameter annotation: accepts `Int` and statically rejects
    //    non-`Int` arguments.
    for ok_exit in [
        "std.io.exit 0\n",
        "flag -> if flag do std.io.exit 0 else 42 end\n",
        "flag -> if flag do std.io.exit 1 else \"ok\" end\n",
    ] {
        let exit_ok = typecheck_with_prelude(Source::source(ok_exit));
        assert!(
            exit_ok.is_ok(),
            "`{}` must typecheck, got: {:?}",
            ok_exit.trim(),
            exit_ok.err()
        );
    }
    for bad_exit in [
        "std.io.exit \"not-an-int\"\n",
        "std.io.exit true\n",
        "std.io.exit ()\n",
    ] {
        let err = typecheck_with_prelude(Source::source(bad_exit))
            .expect_err("non-Int argument to std.io.exit must be rejected statically");
        let msg = err.to_string();
        assert!(
            msg.contains("Int") || msg.contains("Type mismatch"),
            "expected Int type mismatch for `{}`: {}",
            bad_exit.trim(),
            msg
        );
    }

    // 3. Token-shape collision regressions discovered in the static audit:
    //    (a) `pub` prefix declarations always hit the `@pub` diagnostic instead of
    //        being captured by `as_fn_clause_line` as a function named `pub`.
    for bad_pub in [
        "pub x = 1\n1\n",
        "pub record Foo = { x :: Int }\n1\n",
        "pub type Foo = Int\n1\n",
    ] {
        let err = compile_with_prelude_checked(Source::source(bad_pub))
            .expect_err("bare `pub` declaration prefix must be rejected");
        let msg = err.to_string();
        assert!(
            msg.contains("@pub"),
            "expected `@pub` migration diagnostic for `{}`: {}",
            bad_pub.trim(),
            msg
        );
    }

    //    (b) `Some { ..m }` parses as constructor `Some` applied to map spread `{ ..m }`,
    //        contextual `grammar`/`actions` work as ordinary variables inside `if`/`else if`,
    //        local function `record` applies cleanly to labels, and `match` handles nested
    //        `if ... do ... end` scrutinees.
    let collisions_ok: bool = Host::sandbox(1_000_000)
        .eval_str_as(
            r#"
m = { :a 1 }
wrapped = Some { ..m }
map-spread-ok = match wrapped do
    | Some m2 -> map-get :a m2 == Some 1
    | None -> false
end

record-fn-ok = do
    record = x -> match x do
        | Some n -> n
        | None -> 0
    end
    record None == 0 and record (Some 7) == 7
end

if-ctx-ok = do
    grammar = false
    actions = true
    a = if grammar do 1 else if actions do 2 else 3 end
    b = if not grammar do 10 else 20 end
    a == 2 and b == 10
end

match-if-ok =
    match if true do 1 else 2 end do
        | 1 -> 100
        | _ -> 0
    end == 100

map-spread-ok and record-fn-ok and if-ctx-ok and match-if-ok
"#,
        )
        .expect("token-shape collision regressions must compile and evaluate cleanly");
    assert!(collisions_ok);
}
