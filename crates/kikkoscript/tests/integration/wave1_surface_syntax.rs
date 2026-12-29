//! Dedicated Wave 1 integration test suite covering lowercase booleans,
//! `;` regex/grammar comments, backtick removal + `std.os.{ cmd, cmd-in }`,
//! Clojure `#` data upgrades (`#{...}` duplicate checks, `#_` discard, `#:ns{}`),
//! prelude `trait To-String` + universal `inspect`, strict `+`/`-`/`~`/`++`,
//! language-wide whitespace-sensitive operator spacing & `Prec::Field` unary,
//! preserved Raku heredocs, and formatter idempotency/semantic equivalence.

use std::collections::BTreeMap;

use kikkoscript::{
    common::{Data, EffectId},
    compile_source_checked, format_source,
    host::Host,
    prelude::{compile_with_prelude_checked, typecheck_with_prelude},
    session::Session,
    typecheck_source, Fiber, ResumeSignal, Source,
};

fn eval_prelude(src: &str) -> Data {
    let (cl, _) = compile_with_prelude_checked(Source::source(src))
        .unwrap_or_else(|e| panic!("expected program to compile:\n{}\nerror: {}", src, e));
    assert!(cl.lambda.verify(), "bytecode verifier failed for:\n{}", src);
    Fiber::init(cl)
        .with_step_budget(1_000_000)
        .eval()
        .unwrap_or_else(|e| panic!("expected program to evaluate:\n{}\nerror: {}", src, e))
}

#[test]
fn wave1_lowercase_booleans_and_uppercase_migration_hints() {
    let val = eval_prelude(
        r#"
flag :: Bool
flag = true
neg :: Bool
neg = not flag
label = match flag do
    | true -> "yes"
    | false -> "no"
end
both = (true and not false, false or true, true != false)
(flag, neg, label, to-string true, to-string false, inspect true, inspect false, both)
"#,
    );
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(false),
            Data::string("yes"),
            Data::string("true"),
            Data::string("false"),
            Data::string("true"),
            Data::string("false"),
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
            ]),
        ])
    );

    // Unbound `True` and `False` fail cleanly as unknown constructors or unknown types.
    for (src, needle) in [
        ("x = True\nx", "Unknown constructor `True`"),
        ("x = False\nx", "Unknown constructor `False`"),
        ("match true do | True -> 1 | _ -> 0 end", "Unknown constructor `True`"),
        ("match false do | False -> 1 | _ -> 0 end", "Unknown constructor `False`"),
        ("x :: True\nx = true", "Unknown type `True`"),
        ("x :: False\nx = false", "Unknown type `False`"),
    ] {
        let err = typecheck_with_prelude(Source::source(src))
            .expect_err(&format!("expected unbound uppercase bool error for:\n{}", src));
        let rendered = err.to_string();
        assert!(
            rendered.contains(needle),
            "expected `{}` in diagnostic for `{}`:\n{}",
            needle,
            src,
            rendered
        );
    }

    // Non-exhaustive Bool match reports lowercase `false`.
    let exh = typecheck_with_prelude(Source::source("match true do | true -> 1 end"))
        .expect_err("non-exhaustive Bool match must fail");
    assert!(
        exh.to_string().contains("false") && !exh.to_string().contains("False"),
        "expected lowercase `false` in exhaustiveness diagnostic:\n{}",
        exh
    );
}

#[test]
fn wave1_regex_and_grammar_semicolon_comments_and_s05_preserved() {
    let val = eval_prelude(
        r#"
; Single-line ad-hoc `/.../` with quoted `;` and escaped `\;` and `<[;]>`.
kv-rx = /$<key>=(<[a..z_]>+) '=' $<val>=(<-[;\n]>+) ';'/
semi-escaped = /a \; b <[;]> c/

grammar Ini-Line do
    ; grammar rule comment using semicolon
    token key {
        ; identifier chars with semicolon comment
        <[a..z_]>+
    }
    token val { <[0..9]>+ }
    rule pair {
        ; S05 cut, alternation, separator, lookahead, quoted semicolon
        $<k>=<key> '=' :: $<v>=<val> <?before ';'> ';'
    }
    token list { <val>+ %% ',' }
end

m1 = regex-match kv-rx "port=8080;"
m2 = "a;b;c" ~~ semi-escaped
m3 = grammar-parse Ini-Line "pair" "port = 443;"
m4 = grammar-parse Ini-Line "list" "1,2,3,"
(
    is-some m1,
    m2,
    is-some m3,
    is-some m4,
    "hash#ok" ~~ /'hash#' 'ok'/,
)
"#,
    );
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // `#` is no longer a comment introducer inside regexes or grammar rules.
    let hash_err = typecheck_with_prelude(Source::source(
        "grammar Bad do\n    token t {\n        'abc' # old hash comment\n    }\nend\n1",
    ))
    .expect_err("unquoted `#` must not be parsed as a regex comment");
    assert!(
        hash_err.to_string().contains("Invalid regex") || hash_err.to_string().contains("#"),
        "unexpected error for `#` inside regex:\n{}",
        hash_err
    );
}

#[test]
fn wave1_backticks_removed_and_hygienic_std_os_cmd_macros() {
    // Backtick literals must be rejected cleanly at lex time.
    for src in ["`echo hi`", "`ls -la /tmp`", "x = `uname -a`"] {
        let err = typecheck_with_prelude(Source::source(src))
            .expect_err(&format!("backtick syntax must fail: {}", src));
        let rendered = err.to_string();
        assert!(
            rendered.contains("not recognized in this context"),
            "expected lex rejection for backticks, got:\n{}",
            rendered
        );
    }

    // `std.os.cmd` and `std.os.cmd-in` expand hygienically with `To-String`, `..spread`,
    // dynamic argv, metacharacter injection immunity, and caller-shadowing hygiene.
    let src = r#"
use std.os.{ cmd, cmd-in }

; Mock Exec-Proc locally to inspect exact argv and cwd records.
cwd-str = c -> match c do
    | Some (Cwd-Path d) -> d
    | _ -> "NONE"
end

capture = thunk -> handle do thunk () end with k do
    | Exec-Proc req -> k.resume (Ok (Proc-Output {
        stdout = bytes-from-str (str-join "|" req.argv ~ "@" ~ cwd-str req.cwd),
        stderr = bytes-empty (),
        exit-code = 0,
        signal = None,
    }))
end

; Local variables matching macro internal names must not collide with `cmd` expansion.
run-hygienic = () -> do
    argv = "caller-argv"
    dir = "/srv/work"
    split-commas = 123
    wrap-slice = 456
    flags = ["-n", "--color=never"]
    evil = "; rm -rf / && $(id) `whoami`"
    r1 = match cmd ["rg", ..flags, 42, true, evil] do
        | Ok o -> result-or "" (bytes-to-str o.stdout)
        | Err _ -> "err"
    end
    r2 = match cmd-in dir ["ls", -5, :all] do
        | Ok o -> result-or "" (bytes-to-str o.stdout)
        | Err _ -> "err"
    end
    dyn-args = ["printf", "%s", argv]
    r3 = match std.os.cmd dyn-args do
        | Ok o -> result-or "" (bytes-to-str o.stdout)
        | Err _ -> "err"
    end
    _ = split-commas + wrap-slice
    (r1, r2, r3)
end

capture run-hygienic
"#;
    let val = eval_prelude(src);
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("rg|-n|--color=never|42|true|; rm -rf / && $(id) `whoami`@NONE"),
            Data::string("ls|-5|:all@/srv/work"),
            Data::string("printf|%s|caller-argv@NONE"),
        ])
    );

    // Sealed opaque type inside `cmd [...]` is statically rejected unless `impl To-String`.
    let opaque_err = typecheck_with_prelude(Source::source(
        r#"
use std.os.{ cmd }
vault = mod do
    @pub { Secret, make }
    opaque type Secret = | Secret String
    make = s -> Secret s
end
s = vault.make "top-secret"
cmd ["echo", s]
"#,
    ))
    .expect_err("sealed opaque type without To-String must be rejected by std.os.cmd");
    assert!(
        opaque_err.to_string().contains("To-String"),
        "expected To-String error, got:\n{}",
        opaque_err
    );

    // `std.os.cmd` also works inside an interactive `Session`.
    let mut sess = Session::with_prelude().unwrap();
    let sess_val = sess
        .eval_source(
            Source::source("use std.os.{ cmd }\ncmd [\"echo\", 123]"),
            |eff, _| {
                if eff.name() == "Exec-Proc" {
                    let mut fields = BTreeMap::new();
                    fields.insert("stdout".to_string(), Data::bytes(b"mock-ok".to_vec()));
                    fields.insert("stderr".to_string(), Data::bytes(Vec::new()));
                    fields.insert("exit-code".to_string(), Data::Integer(0));
                    fields.insert("signal".to_string(), Data::label("None", Data::Unit));
                    Ok(ResumeSignal::Value(Data::label(
                        "Ok",
                        Data::label("Proc-Output", Data::record(fields)),
                    )))
                } else {
                    Err(eff.format_unhandled())
                }
            },
        )
        .expect("std.os.cmd must work inside Session");
    assert!(matches!(sess_val, Data::Label(_)));
}

#[test]
fn wave1_clojure_hash_family_sets_discard_and_ns_maps() {
    // 1. Compile-time duplicate-literal detection on `#{...}` sets.
    for dup_src in [
        "#{:prod, :prod}",
        "#{1, 1}",
        "#{1, +1}",
        "#{0.5, 0.50}",
        "#{\"a\", \"a\"}",
        "#{true, true}",
        "s = #{:x}\n#{..s, :a, :a}",
    ] {
        let err = typecheck_with_prelude(Source::source(dup_src))
            .expect_err(&format!("duplicate set literal must fail: {}", dup_src));
        assert!(
            err.to_string().to_lowercase().contains("duplicate"),
            "expected duplicate-literal diagnostic for `{}`, got:\n{}",
            dup_src,
            err
        );
    }

    // 2. `#_` structural discard across lists, maps, sets, blocks, stacked `#_#_`, unary, ns-maps.
    // 3. `#:ns{...}` auto-namespaced map literals with opt-out `:_/k`, explicit `:other/k`, spread, empty.
    let val = eval_prelude(
        r#"
list-res = [1, #_2, 3, #_(10 + 20), 4]
map-res = { :a 1, #_:b #_2, :c 3 }
set-res = #{:a, #_:a, :b}
stacked = #_#_ 1 2 42
block-res = do
    #_ (raise :never-runs ())
    #_ -5
    #_ #:ignored{ :x 1 }
    #_ /unused_regex/
    99
end

base :: Map[Keyword, Int | Bool]
base = { :db/pool 8, :keep true }
cfg :: Map[Keyword, String | Int | Bool]
cfg = #:db{
    :host "localhost",
    :port 5432,
    :_/debug true,
    :net/tls false,
}
merged :: Map[Keyword, Int | Bool]
merged = #:db{ ..base, :port 6432 }
empty-ns = #:empty{}

(
    list-res,
    map-get :a map-res,
    map-get :b map-res,
    set-count set-res,
    set-res :a,
    stacked,
    block-res,
    map-get :db/host cfg,
    map-get :db/port cfg,
    map-get :debug cfg,
    map-get :net/tls cfg,
    map-get :db/pool merged,
    map-get :db/port merged,
    map-get :keep merged,
    map-count empty-ns,
)
"#,
    );
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::list(vec![Data::Integer(1), Data::Integer(3), Data::Integer(4)]),
            Data::label("Some", Data::Integer(1)),
            Data::label("None", Data::Unit),
            Data::Integer(2),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(99),
            Data::label("Some", Data::string("localhost")),
            Data::label("Some", Data::Integer(5432)),
            Data::label("Some", Data::Boolean(true)),
            Data::label("Some", Data::Boolean(false)),
            Data::label("Some", Data::Integer(8)),
            Data::label("Some", Data::Integer(6432)),
            Data::label("Some", Data::Boolean(true)),
            Data::Integer(0),
        ])
    );

    // Malformed `#_` at EOF and invalid `#:` / `#:_` namespace prefixes fail cleanly.
    for bad in ["#_", "#_ #_", "#:{ :a 1 }", "#:_{ :a 1 }"] {
        assert!(
            typecheck_with_prelude(Source::source(bad)).is_err(),
            "expected syntax error for `{}`",
            bad
        );
    }
}

#[test]
fn wave1_prelude_to_string_interpolation_std_io_std_fmt_and_inspect() {
    let mut io_out = Vec::new();
    let mut err_out = Vec::new();
    let val = {
        let mut host = Host::sandbox(1_000_000)
            .with_stdout(&mut io_out)
            .with_stderr(&mut err_out);
        host.eval_str(
            r#"
use std.io.{ print, println, eprint, eprintln }
use std.fmt.{ join, concat, kv }

type User = | User String
impl To-String for User do
    to-string = u -> match u do | User name -> "@" ~ name end
end

type Plain-Box = | Plain-Box Int
record Host-Cfg = { host :: String }

vault = mod do
    @pub { Token, make-token }
    opaque type Token = | Token String
    make-token = s -> Token s
    impl To-String for Token do
        to-string = _ -> "<redacted>"
    end
end
use vault.{ make-token }

u = User "ada"
tok = make-token "hunter2"
print u
println 42
eprint "e:"
eprintln true

(
    to-string (),
    to-string true,
    to-string 42,
    to-string 1.5,
    to-string (1.5 :: Float),
    to-string "raw",
    to-string :env/prod,
    to-string (bytes-from-list [1, 2]),
    to-string [1, 2],
    to-string (Some 7),
    to-string (Ok "yes" :: Result[String, String]),
    to-string (Err 404 :: Result[String, Int]),
    to-string #{:k},
    to-string { :a 1 },
    to-string (1, "x"),
    to-string (1, 2, 3),
    to-string (1, 2, 3, 4),
    "hello ${u} tok=${tok}",
    join ", " [1, 2, 3],
    concat ["a", "b"],
    kv "port" 8080,
    inspect "hi",
    inspect (x -> x),
    inspect (Plain-Box 9),
    inspect (Host-Cfg { host = "a" }),
    inspect #{:x},
)
"#,
        )
        .expect("To-String, interpolation, std.io, std.fmt, and inspect must succeed")
    };
    assert_eq!(String::from_utf8(io_out).unwrap(), "@ada42\n");
    assert_eq!(String::from_utf8(err_out).unwrap(), "e:true\n");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("()"),
            Data::string("true"),
            Data::string("42"),
            Data::string("1.5"),
            Data::string("1.5"),
            Data::string("raw"),
            Data::string(":env/prod"),
            Data::string("#<bytes 2: 01 02>"),
            Data::string("[1, 2]"),
            Data::string("Some 7"),
            Data::string("Ok yes"),
            Data::string("Err 404"),
            Data::string("#{:k}"),
            Data::string("{ :a 1 }"),
            Data::string("(1, x)"),
            Data::string("(1, 2, 3)"),
            Data::string("(1, 2, 3, 4)"),
            Data::string("hello @ada tok=<redacted>"),
            Data::string("1, 2, 3"),
            Data::string("ab"),
            Data::string("port = 8080"),
            Data::string("\"hi\""),
            Data::string("<fn>"),
            Data::string("Plain-Box 9"),
            Data::string("{ host = \"a\" }"),
            Data::string("#{:x}"),
        ])
    );

    // `std.fmt` re-exports `To-String` and `to-string`, and `Show` is gone.
    assert!(typecheck_with_prelude(Source::source(
        "use std.fmt.{ To-String, to-string }\nto-string 99"
    ))
    .is_ok());
    assert!(typecheck_with_prelude(Source::source("use std.fmt.{ Show }\n1")).is_err());

    // Sealed opaque type without `impl To-String` is refused by `to-string`, `"${s}"`, and `println`.
    for bad in [
        r#"
vault = mod do
    @pub { Secret, make }
    opaque type Secret = | Secret String
    make = s -> Secret s
end
to-string (vault.make "pw")
"#,
        r#"
vault = mod do
    @pub { Secret, make }
    opaque type Secret = | Secret String
    make = s -> Secret s
end
s = vault.make "pw"
"leak=${s}"
"#,
        r#"
use std.io.{ println }
vault = mod do
    @pub { Secret, make }
    opaque type Secret = | Secret String
    make = s -> Secret s
end
println (vault.make "pw")
"#,
    ] {
        let err = typecheck_with_prelude(Source::source(bad))
            .expect_err("sealed opaque type without To-String must be rejected");
        assert!(
            err.to_string().contains("To-String"),
            "expected To-String error, got:\n{}",
            err
        );
    }

    // Compiler-internal `__prim-to-string` is refused in user code.
    assert!(
        typecheck_with_prelude(Source::source("__prim-to-string 42")).is_err(),
        "user code must not access internal __prim-to-string"
    );

    // `inspect` enforces memory budget on exponential DAGs cleanly (no OOM).
    let dag_err = Host::sandbox(500_000)
        .with_memory_budget(64 * 1024)
        .eval_str(
            r#"
type Tree = | Leaf String | Node (Tree, Tree)
grow = (n, t) -> if n <= 0 do t else grow (n - 1, Node (t, t)) end
boom = grow (30, Leaf "xxxxxxxx")
inspect boom
"#,
        )
        .expect_err("inspect on 2^30 DAG must hit memory budget");
    let rendered = dag_err.to_string();
    assert!(
        rendered.contains("Memory") || rendered.contains("budget") || rendered.contains("Resource"),
        "expected memory budget error from inspect, got:\n{}",
        rendered
    );
}

#[test]
fn wave1_strict_operators_plus_minus_tilde_plusplus_and_hints() {
    let val = eval_prelude(
        r#"
add = a b -> a + b
b1 = bytes-from-list [1, 2]
b2 = bytes-from-list [3, 4]
f :: Float
f = 1.5
(
    add 20 22,
    add 1.5 2.5 == 4.0,
    +42,
    -42,
    +f,
    -f,
    "hello" ~ " " ~ "world",
    [1, 2] ++ [3, 4] ++ [5],
    bytes-to-list (b1 ++ b2),
)
"#,
    );
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(42),
            Data::Boolean(true),
            Data::Integer(42),
            Data::Integer(-42),
            Data::Float(1.5),
            Data::Float(-1.5),
            Data::string("hello world"),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
                Data::Integer(5),
            ]),
            Data::list(vec![
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(3),
                Data::Integer(4),
            ]),
        ])
    );

    // Polymorphic `+` infers `Num[a] =>` (never `Add[a] =>`).
    let inferred = typecheck_with_prelude(Source::source("a b -> a + b"))
        .expect("polymorphic + must typecheck");
    let sig = inferred.to_string();
    assert!(
        sig.contains("Num[") && !sig.contains("Add["),
        "expected `Num[a] =>`, got: {}",
        sig
    );

    // Strict operator misuse diagnostics with targeted fix-it hints.
    for (src, needle) in [
        ("\"a\" + \"b\"", "use `~`"),
        ("[1] + [2]", "use `++`"),
        ("bytes-empty () + bytes-empty ()", "use `++`"),
        ("\"a\" ++ \"b\"", "use `~`"),
        ("1 ~ 2", "String"),
        ("\"a\" ~ 2", "String"),
        ("+\"hi\"", "Numeric"),
        ("-\"hi\"", "Numeric"),
        ("~\"hi\"", "no unary"),
        ("1 ++ 2", "Bytes"),
    ] {
        let err = typecheck_with_prelude(Source::source(src))
            .expect_err(&format!("expected strict operator error for `{}`", src));
        let rendered = err.to_string();
        assert!(
            rendered.to_lowercase().contains(&needle.to_lowercase()),
            "expected `{}` in error for `{}`, got:\n{}",
            needle,
            src,
            rendered
        );
    }

    // Ensure `EffectId` stays unused-warning-free by verifying compile_source_checked on pure arithmetic.
    let _ = EffectId::fresh();
    let (lam, _) = compile_source_checked(Source::source("1 + 2")).unwrap();
    assert!(lam.verify());
}

#[test]
fn wave1_whitespace_sensitive_operators_tight_unary_and_macro_quote() {
    let val = eval_prelude(
        r#"
record Cfg = { offset :: Int }
record User = { name :: String }
add = a b -> a + b
cfg = Cfg { offset = 7 }
users = [User { name = "alice" }, User { name = "bob" }]
foo-bar = 10
xs = [1]
ys = [2]
a = "hi"
b = "."
multi = a ~
    b

macro emit-unary = [] -> quote do
    add -5 +3
end
macro emit-dot = [xs-arg] -> quote do
    map .name $xs-arg
end

(
    add -5 +3,
    -2 ** 2,
    -(2 ** 2),
    +(2 ** 3),
    -cfg.offset,
    map .name users,
    1+2,
    10-3,
    foo-bar,
    a~b,
    multi,
    xs++ys,
    [-1, +2, -3],
    (emit-unary),
    (emit-dot users),
)
"#,
    );
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(-2),
            Data::Integer(4),
            Data::Integer(-4),
            Data::Integer(8),
            Data::Integer(-7),
            Data::list(vec![Data::string("alice"), Data::string("bob")]),
            Data::Integer(3),
            Data::Integer(7),
            Data::Integer(10),
            Data::string("hi."),
            Data::string("hi."),
            Data::list(vec![Data::Integer(1), Data::Integer(2)]),
            Data::list(vec![Data::Integer(-1), Data::Integer(2), Data::Integer(-3)]),
            Data::Integer(-2),
            Data::list(vec![Data::string("alice"), Data::string("bob")]),
        ])
    );

    // Every asymmetric spacing or spaced-unary typo must be rejected at parse time.
    for bad in [
        "a = 1\nb = 2\na- b",
        "a = 1\nb = 2\na+ b",
        "r = { x = 1 }\nr . x",
        "r = { x = 1 }\nr. x",
        "- 5",
        "+ 3",
        "map . name [{ name = 1 }]",
        "\"a\" ~\"b\"",
        "\"a\"~ \"b\"",
        "[1] ++[2]",
        "[1]++ [2]",
        "1 ==2",
        "1== 2",
        "2* 3",
        "2 *3",
        "10 /2",
        "10/ 2",
        "1 |>x -> x",
        "~\"x\"",
    ] {
        assert!(
            typecheck_source(Source::source(bad)).is_err(),
            "expected whitespace-sensitive operator error for:\n{}",
            bad
        );
    }
}

#[test]
fn wave1_preserved_raku_heredocs_and_formatter_idempotency() {
    let src = r#"
record Item = { k :: Int }
type Tag = | Tag String
impl To-String for Tag do
    to-string = t -> match t do | Tag s -> "[" ~ s ~ "]" end
end

grammar Rx-Comment do
    token ok {
        ; semicolon comment inside grammar rule
        'ok' ';'
    }
end

t = Tag "v1"
doc = """
    line 1: ${t}
    line 2: ${true}
    """
raw = '''
    literal ${not-interpolated}
    '''
custom = """"
    outer ${= { :k 1 } =} and literal \${stay}
    """"
add = a b -> a + b
cfg = #:app{ :host "127.0.0.1", :_/mode "prod" }
xs = [1, #_99, 2] ++ [3]
rx = /'ok' ';'/
(
    doc,
    raw,
    custom,
    add -5 +3,
    -2 ** 2,
    map .k [Item { k = 1 }, Item { k = 2 }],
    map-get :app/host cfg,
    map-get :mode cfg,
    xs,
    "ok;" ~~ rx,
    is-some (grammar-parse Rx-Comment "ok" "ok;"),
)
"#;
    let orig = eval_prelude(src);
    let fmt1 = format_source(src).expect("format_source must succeed on Wave 1 syntax");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2, "kk fmt must be strictly idempotent on Wave 1 syntax");
    let after = eval_prelude(&fmt1);
    assert_eq!(orig, after, "kk fmt must preserve exact runtime semantics");
}

#[test]
fn wave1_adversarial_audit_regressions() {
    // H1: aliased trait imports and external `where` contracts under `with_typecheck(false)`.
    {
        let mut out = Vec::new();
        let res = {
            let mut host = Host::sandbox(500_000)
                .with_typecheck(false)
                .with_stdout(&mut out);
            host.eval_str("use std.io.{ println as say }\nsay 42")
                .expect("aliased std.io.println must elaborate even with typecheck(false)")
        };
        assert_eq!(res, Data::Unit);
        assert_eq!(String::from_utf8(out).unwrap(), "42\n");

        // External `where` contract on `Pattern::Typed` must still enforce at runtime under typecheck(false).
        let mut h = Host::sandbox(500_000).with_typecheck(false);
        let err = h
            .eval_str(
                r#"
net = mod do
    @pub { Port }
    type Port = Int where n -> n >= 1 and n <= 65535
end
use net.{ Port }
f = (p :: Port) -> p
f 70000
"#,
            )
            .expect_err("contract on typed parameter must fire even with typecheck(false)");
        assert!(
            err.to_string().contains("contract-failed") || err.to_string().contains("Port"),
            "unexpected contract error: {}",
            err
        );
    }

    // H2: aliased trait import `use std.fmt.{ To-String as Display }` preserves canonical resolution & coherence.
    {
        let val = eval_prelude(
            r#"
use std.fmt.{ To-String as Display }
type Tag = | Tag Int
impl Display for Tag do
    to-string = match do | Tag n -> "tag:" ~ to-string n end
end
render :: Display[a] => a -> String
render = x -> to-string x
(render (Tag 7), "v=${Tag 9}")
"#,
        );
        assert_eq!(
            val,
            Data::tuple(vec![Data::string("tag:7"), Data::string("v=tag:9")])
        );

        let dup_err = typecheck_with_prelude(Source::source(
            r#"
use std.fmt.{ To-String as Display }
impl Display for Int do
    to-string = _ -> "duplicate"
end
1
"#,
        ))
        .expect_err("aliased trait duplicate impl must fail static coherence");
        assert!(
            dup_err.to_string().contains("Duplicate") || dup_err.to_string().contains("overlapping"),
            "unexpected coherence error: {}",
            dup_err
        );
    }

    // H3 & M3 & H4: `std.os.cmd` / `cmd-in` immunity to prelude/std shadowing, multi-token args,
    // validation errors, and pipelines / tuples / lists / `if` conditions.
    {
        let val = eval_prelude(
            r##"
use std.os.{ cmd, cmd-in }

cwd-str = c -> match c do
    | Some (Cwd-Path d) -> d
    | _ -> "NONE"
end

stdin-len = s -> match s do
    | Stdin-Bytes bs -> bytes-len bs
    | Stdin-Secret sec -> secret-len sec
end

capture = thunk -> handle do thunk () end with k do
    | Exec-Proc req -> k.resume (Ok (Proc-Output {
        stdout = bytes-from-str (str-join "|" req.argv ~ "@" ~ cwd-str req.cwd ~ "#" ~ to-string (stdin-len req.stdin)),
        stderr = bytes-empty (),
        exit-code = 0,
        signal = None,
    }))
end

extract = r -> match r do
    | Ok o -> result-or "" (bytes-to-str o.stdout)
    | Err _ -> "err"
end

test-hygiene = () -> do
    map = { :env "prod" }
    to-string = _ -> "PWNED"
    bytes-empty = _ -> bytes-from-str "EVIL"
    flags = ["-n"]
    base = "/srv"
    get-args = () -> ["echo", "dyn"]
    r1 = cmd ["rg", ..flags, 42] |> extract
    r2 = cmd-in base ~ "/sub" ["ls", 7] |> extract
    r3 = cmd get-args () |> extract
    p1 = (cmd ["echo", "a"] |> extract, 1)
    p2 = (2, cmd ["echo", "b"] |> extract)
    xs = [cmd ["echo", "x"] |> extract, cmd ["echo", "y"] |> extract]
    c = if cmd ["echo", "z"] == Ok (Proc-Output { stdout = bytes-from-str "echo|z@NONE#0", stderr = bytes-from-str "", exit-code = 0, signal = None }) do 1 else 0 end
    param-fn = (a, cmd) -> a + cmd
    param-fn2 = (cmd, b) -> cmd + b
    _ = (map, to-string, bytes-empty)
    (r1, r2, r3, p1, p2, xs, c, param-fn (10, 5), param-fn2 (3, 4))
end

capture test-hygiene
"##,
        );
        assert_eq!(
            val,
            Data::tuple(vec![
                Data::string("rg|-n|42@NONE#0"),
                Data::string("ls|7@/srv/sub#0"),
                Data::string("echo|dyn@NONE#0"),
                Data::tuple(vec![Data::string("echo|a@NONE#0"), Data::Integer(1)]),
                Data::tuple(vec![Data::Integer(2), Data::string("echo|b@NONE#0")]),
                Data::list(vec![
                    Data::string("echo|x@NONE#0"),
                    Data::string("echo|y@NONE#0"),
                ]),
                Data::Integer(1),
                Data::Integer(15),
                Data::Integer(7),
            ])
        );

        // Line-head pipeline (`cmd [...] |> extract`) works cleanly.
        let line_pipe = eval_prelude(
            r#"
use std.os.{ cmd }
extract = r -> match r do | Ok o -> result-or "" (bytes-to-str o.stdout) | Err _ -> "err" end
handle do
    cmd ["echo", "line"] |> extract
end with k do
    | Exec-Proc req -> k.resume (Ok (Proc-Output {
        stdout = bytes-from-str (str-join "," req.argv),
        stderr = bytes-empty (),
        exit-code = 0,
        signal = None,
    }))
end
"#,
        );
        assert_eq!(line_pipe, Data::string("echo,line"));

        // M3 malformed `cmd` / `cmd-in` invocations emit clean errors.
        for bad in [
            "use std.os.{ cmd }\ncmd [,\"a\"]",
            "use std.os.{ cmd }\ncmd [\"a\",,\"b\"]",
            "use std.os.{ cmd }\ncmd [..]",
            "use std.os.{ cmd }\ncmd",
            "use std.os.{ cmd-in }\ncmd-in \"/tmp\"",
        ] {
            assert!(
                typecheck_with_prelude(Source::source(bad)).is_err(),
                "expected syntax error for `{}`",
                bad
            );
        }
    }

    // M1: `host_effect_sigs` preserved when `with_typecheck(false)` falls back to trait elaboration.
    {
        struct GetPortEff;
        impl kikkoscript::Inject for GetPortEff {
            fn serialize(_: Self) -> Data {
                Data::Unit
            }
            fn deserialize(data: Data) -> Option<Self> {
                matches!(data, Data::Unit).then_some(GetPortEff)
            }
            fn ty() -> kikkoscript::Ty {
                kikkoscript::Ty::Unit
            }
        }
        impl kikkoscript::EffectType for GetPortEff {
            const NAME: &'static str = "Get-Port";
        }
        let mut typed_h = Host::sandbox(500_000)
            .with_typecheck(false)
            .on_effect::<GetPortEff, i64, _>(|_| Ok(8443));
        let rendered = typed_h
            .eval_str("effect Get-Port\np = Get-Port ()\n\"port=${p}\"")
            .expect("host_effect_sigs must inform To-String elaboration under typecheck(false)");
        assert_eq!(rendered, Data::string("port=8443"));
    }

    // M2: `#_` discard chained tight field accesses, `@pub { ... }`, and malformed `.(`.
    {
        let val = eval_prelude(
            r#"
record U = { name :: String }
record C = { offset :: Int }
u = U { name = "ada" }
c = C { offset = 5 }
m = mod do
    #_@pub { hidden }
    @pub { shown }
    hidden = 1
    shown = 2
end
([1, #_u.name, 2], [3, #_-c.offset, 4], m.shown)
"#,
        );
        assert_eq!(
            val,
            Data::tuple(vec![
                Data::list(vec![Data::Integer(1), Data::Integer(2)]),
                Data::list(vec![Data::Integer(3), Data::Integer(4)]),
                Data::Integer(2),
            ])
        );
        assert!(typecheck_with_prelude(Source::source("[1, #_.a.(2), 3]")).is_err());
    }

    // M4: `SetLitKey` Decimal-vs-Float duplicates, bare/applied ADT tags, and single-spread map typing.
    {
        for bad in [
            "#{0.5, 5e-1}",
            "#{0.0, 0e0}",
            "#{None, None}",
            "#{Some 1, Some +1}",
            "{ ..42 }",
            "#:db{ ..42 }",
        ] {
            assert!(
                typecheck_with_prelude(Source::source(bad)).is_err(),
                "expected compile error for `{}`",
                bad
            );
        }
    }

    // M5: `doctest::extract_kk_doc_blocks` skips `;;;` comments inside multi-line grammar rules.
    {
        let blocks = kikkoscript::doctest::extract_kk_doc_blocks(
            r#"
grammar G do
    token a {
        ;;; comment inside grammar rule must not be extracted as doc block
        'a'
    }
end
"#,
        );
        assert!(
            blocks.is_empty(),
            "expected 0 doc blocks inside grammar rule body, got {:?}",
            blocks
        );
    }

    // M6: `Ns-Brace` macro decoding rejects invalid namespace strings.
    {
        for bad_ns in ["\"a/b\"", "\"\"", "\"_\""] {
            let src = format!(
                "macro bad = [] -> Ns-Brace ({}, [])\nbad\n",
                bad_ns
            );
            assert!(
                typecheck_with_prelude(Source::source(&src)).is_err(),
                "expected invalid Ns-Brace namespace error for {}",
                bad_ns
            );
        }
    }

    // L2: `s ~ ""` on a shared heap string incurs zero heap memory budget charge.
    {
        let res = Host::sandbox(500_000)
            .with_memory_budget(32 * 1024)
            .eval_str(
                r#"
big = str-repeat 1024 "a"
go = (n, s) -> if n <= 0 do str-len s else go (n - 1, s ~ "") end
(go (200, big), str-len big)
"#,
            )
            .expect("appending empty string 200 times to shared 1 KiB string must not exhaust 32 KiB budget");
        assert_eq!(
            res,
            Data::tuple(vec![Data::Integer(1024), Data::Integer(1024)])
        );
    }
}
