//! Comprehensive end-to-end integration tests for Wave 13B.1.5 syntax and ergonomics:
//! 1. `name :: multi` Castagna multi-dispatch (omitted-name, recited-name, formatting, REPL, negatives)
//! 2. Retired point-free `match do` (rejection + valid explicit/`#(...)`/`match do ... end do ... end`)
//! 3. `;` statement separator and uniform `;;`/`;;;`/`;;;;` comments across `.kk`, `/regex/`, `grammar`, `.ii`
//! 4. `(e1,)` 1-element tuples (values, patterns, types, `.0`, `Eq`/`Ord`/`To-String`, `Inject`/`HostReturn`, fmt)
//! 5. `cond do | ... | else -> ... end` (branches, omitted `else`, nesting, contextual `cond` variable, negatives)

use kikkoscript::{
    common::Ty, format_source, format_source_with_options, ii, typecheck_with_prelude, Data,
    FormatOptions, Host, Session, Source,
};

#[test]
fn wave13b15_multi_dispatch_positive_formatting_repl_and_negatives() {
    let mut host = Host::new();

    // 1. Omitted-name, recited-name, one-line `;`, multi-arg curried, or-patterns,
    //    stacked cross-line or-patterns, `:=` in arms, and `f :: multi -> multi` poly var.
    let src = r#"
;; Omitted-name multi dispatch with inline and stacked cross-line or-patterns
tier-port :: multi
    | :http
    | :dev -> 8080
    | :https | :prod -> 443

;; Recited-name multi dispatch with stacked cross-line or-patterns
tier-label :: multi
tier-label | :http
    | :dev -> "dev"
tier-label | :https | :prod -> "prod"

;; Inline single-line multi declaration followed by `;` statement on same line
one-line-a :: multi | :a -> 1 | :b -> 2; one-line-b = one-line-a :b

;; Multi-arg curried multi dispatch
route :: multi
    | :get "/health" -> 200
    | :post "/items" -> 201

;; Direct `:=` mutation inside multi arm body
mut hits = 0
bump :: multi
    | :one -> hits := hits + 1
    | :ten -> hits := hits + 10

_ = bump :one
_ = bump :ten

;; `multi` remains a regular polymorphic type variable in type expressions
id-multi :: multi -> multi
id-multi = x -> x

p-http :: 8080 = tier-port :http
p-dev :: 8080 = tier-port :dev
p-prod :: 443 = tier-port :prod
l-http :: "dev" = tier-label :http
l-prod :: "prod" = tier-label :prod
r-get :: 200 = route :get "/health"
r-post :: 201 = route :post "/items"
(
    (p-http, p-dev, p-prod),
    (l-http, l-prod),
    (one-line-a :a, one-line-b),
    ((r-get, r-post, hits), (id-multi 42, id-multi "ok")),
)
"#;
    let out: (
        (i64, i64, i64),
        (String, String),
        (i64, i64),
        ((i64, i64, i64), (i64, String)),
    ) = host
        .eval_str_as(src)
        .expect("positive `name :: multi` suite must typecheck and evaluate");
    assert_eq!(
        out,
        (
            (8080, 8080, 443),
            ("dev".to_string(), "prod".to_string()),
            (1, 2),
            ((200, 201, 11), (42, "ok".to_string())),
        )
    );

    // 2. Bidirectional idempotent formatting between omitted-name and recited-name styles.
    let omitted_in = "\
tier-port :: multi
    | :http
    | :dev -> 8080
    | :prod -> 443
";
    let recited_expected = "\
tier-port :: multi
tier-port | :http
    | :dev -> 8080
tier-port | :prod -> 443
";
    let opts_omitted = FormatOptions {
        multi_recite_name: false,
    };
    let opts_recited = FormatOptions {
        multi_recite_name: true,
    };

    let f_omitted_1 = format_source_with_options(omitted_in, opts_omitted)
        .expect("format omitted multi");
    assert_eq!(f_omitted_1, omitted_in);
    assert_eq!(
        format_source_with_options(&f_omitted_1, opts_omitted).expect("reformat omitted"),
        f_omitted_1
    );

    let f_recited_1 = format_source_with_options(&f_omitted_1, opts_recited)
        .expect("convert omitted to recited multi");
    assert_eq!(f_recited_1, recited_expected);
    assert_eq!(
        format_source_with_options(&f_recited_1, opts_recited).expect("reformat recited"),
        f_recited_1
    );

    let f_back_omitted = format_source_with_options(&f_recited_1, opts_omitted)
        .expect("convert recited back to omitted multi");
    assert_eq!(f_back_omitted, omitted_in);

    // 3. REPL `needs_signature_continuation` recognizes `name :: multi`.
    let sess = Session::with_prelude().expect("prelude session");
    assert!(sess.needs_signature_continuation("tier-port :: multi\n"));
    assert!(!sess.needs_signature_continuation(omitted_in));
    assert!(!sess.needs_signature_continuation(recited_expected));

    // 4. Negative tests for `name :: multi` and retired `<&>`.
    for (label, code) in [
        ("0-clause multi at EOF", "f :: multi\n"),
        ("0-clause multi before unrelated stmt", "f :: multi\nx = 1\n"),
        (
            "mixed omitted then recited",
            "f :: multi\n    | :a -> 1\nf | :b -> 2\n",
        ),
        (
            "mixed recited then omitted",
            "f :: multi\nf | :a -> 1\n    | :b -> 2\n",
        ),
        (
            "mismatched recited name",
            "f :: multi\nf | :a -> 1\ng | :b -> 2\n",
        ),
        ("retired <&> operator", "f :: <&>\nf :a = 1\n"),
        (
            "if guard under multi",
            "f :: multi\n    | (n :: Int) if n > 0 -> 1\n    | (_ :: Int) -> 0\n",
        ),
        (
            "where guard under multi",
            "f :: multi\n    | (n :: Int) where n > 0 -> 1\n    | (_ :: Int) -> 0\n",
        ),
        (
            "stacked sig plus multi",
            "f :: Int -> Int\nf :: multi\n    | 0 -> 0\n",
        ),
        (
            "old = clauses after multi",
            "f :: multi\nf :a = 1\n",
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "negative multi case `{}` must be rejected:\n{}",
            label,
            code
        );
    }
}

#[test]
fn wave13b15_retired_point_free_match_do_and_valid_alternatives() {
    let mut host = Host::new();

    // Retired point-free `match do | ... end` fails cleanly at parse time.
    for (label, bad) in [
        ("top-level point-free match do", "match do | :a -> 1 end"),
        (
            "assigned point-free match do",
            "f = match do\n    | :a -> 1\n    | _ -> 2\nend\n",
        ),
        (
            "piped point-free match do",
            "[Some 1, None] |> map (match do | Some n -> n | None -> 0 end)",
        ),
    ] {
        let err = host
            .check_str(bad)
            .expect_err(&format!("point-free `{}` must fail", label))
            .to_string();
        assert!(
            err.contains("scrutinee") || err.contains("match"),
            "expected clear scrutinee diagnostic for `{}`, got:\n{}",
            label,
            err
        );
    }

    // Valid forms: explicit `match x do`, `#(match % do ... end)`, and block scrutinee
    // `match do 1 end do | 1 -> :one | _ -> :other end`.
    let out: (i64, Vec<i64>, String) = host
        .eval_str_as(
            r#"
f = x -> match x do
    | :a -> 1
    | _ -> 2
end
mapped = [Some 10, None, Some 32] |> map #(match % do
    | Some n -> n
    | None -> 0
end)
block-scrut = match do 1 end do
    | 1 -> "one"
    | _ -> "other"
end
(f :a, mapped, block-scrut)
"#,
        )
        .expect("explicit match, #(match % ...), and block-scrutinee match must succeed");
    assert_eq!(out, (1, vec![10, 0, 32], "one".to_string()));
}

#[test]
fn wave13b15_semicolon_statement_separator_and_uniform_double_semicolon_comments() {
    let mut host = Host::new();

    // 1. Positive `;` statement separator cases across top-level, `do ... end`,
    //    `${ ... }`, `${= ... =}`, regex after `;`, unary `-` after `;`, and `;;` comments.
    let out: ((i64, i64, i64), (String, String), (bool, i64)) = host
        .eval_str_as(
            r#"
x = 1; y = 2; sum-xy = x + y
mut a = 0; mut b = 0
do a := 1; b := 2; end
interp1 = "${ z = 1; z + 2 }"
interp2 = "${= z = 1; z + 2 =}"
r-ok = do k = 1; /foo/ "foo" end
neg-y = do k = 1; -y end ;; trailing uniform comment
((sum-xy, a, b), (interp1, interp2), (r-ok, neg-y))
"#,
        )
        .expect("positive `;` statement separator suite must pass");
    assert_eq!(
        out,
        ((3, 1, 2), ("3".to_string(), "3".to_string()), (true, -2))
    );

    // 2. Formatter preserves inline `; ` separators and strips trailing `;` before EOL/`end`.
    let fmt_in = "x = 1; y = 2;\ndo a := 1; b := 2; end\n";
    let fmt_out = format_source(fmt_in).expect("format `;` statement separators");
    assert_eq!(fmt_out, "x = 1; y = 2\ndo a := 1; b := 2 end\n");
    assert_eq!(
        format_source(&fmt_out).expect("reformat `;` statement separators"),
        fmt_out
    );

    // 3. Rejections for `;` inside delimiters, `#_;`, and infix positions.
    for (label, bad) in [
        ("semi in parens", "(1; 2)"),
        ("semi in list", "[1; 2]"),
        ("semi in map", "{ :a 1; :b 2 }"),
        ("semi in set", "#{1; 2}"),
        ("semi in placeholder lambda", "#(% + 1; 2)"),
        ("discard of semi", "#_; 1"),
        ("semi after infix op", "1 + ; 2"),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "illegal `;` case `{}` must be rejected: `{}`",
            label,
            bad
        );
    }

    // 4. Single-`;` comments rejected across `.kk`, `/regex/`, `grammar`, and `.ii`.
    for (label, bad) in [
        ("single-semi line comment in .kk", "; hello world\n1\n"),
        ("single-semi trailing comment in .kk", "x = 1 ; hello world\nx\n"),
        ("single-semi comment in /regex/", "r = /:i foo ; note/\nr \"foo\"\n"),
        (
            "single-semi comment in grammar",
            "grammar G do\n    ; bad comment\n    token a { 'a' }\nend\n",
        ),
        (
            "single-semi comment inside grammar rule body",
            "grammar G do\n    token a { 'a' ; bad }\nend\n",
        ),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "single-semi comment `{}` must be rejected",
            label
        );
    }

    for (label, bad_ii) in [
        ("single-semi header in .ii", "; comment\n1"),
        ("single-semi inline in .ii", "{ :a 1 ; comment\n}"),
    ] {
        assert!(
            ii::parse(bad_ii).is_err(),
            "single-semi `.ii` case `{}` must be rejected",
            label
        );
    }
    assert!(ii::parse(";; valid comment\n{ :a 1 } ;; trailing\n").is_ok());
}

#[test]
fn wave13b15_one_element_tuples_end_to_end() {
    let mut host = Host::new().with_fn("wrap-one", |n: i64| (n + 1,));

    let src = r#"
single :: (Int,) = (42,)
(unpacked,) = single
matched = match single do
    | (n,) -> n + 8
end
nested :: ((Int,),) = ((1,),)
((deep,),) = nested
unit-tup :: ((),) = ((),)
(u,) = unit-tup
proj = (42,).0
mapped = [(1,), (2,), (3,)] |> map .0
eq-t = (1,) == (1,) and (1,) != (2,)
ord-t = compare (1,) (2,) == LT and list-sort [(3,), (1,), (2,)] == [(1,), (2,), (3,)]
str-t = to-string (42,) == "(42,)" and "${(42,)}" == "(42,)"
ffi-t = (wrap-one 41).0
((unpacked, matched, deep, u == ()), (proj, mapped), (eq-t, ord-t, str-t, ffi-t))
"#;
    let out: ((i64, i64, i64, bool), (i64, Vec<i64>), (bool, bool, bool, i64)) = host
        .eval_str_as(src)
        .expect("1-element tuple suite must typecheck and evaluate");
    assert_eq!(
        out,
        ((42, 50, 1, true), (42, vec![1, 2, 3]), (true, true, true, 42))
    );

    // Rust `Inject` round-trip directly via `eval_str_as::<(i64,)>`.
    let single_val: (i64,) = host
        .eval_str_as("(99,)")
        .expect("eval_str_as::<(i64,)> must succeed");
    assert_eq!(single_val, (99,));

    // `Data::Display` and `Ty::Display`.
    assert_eq!(Data::tuple(vec![Data::Integer(42)]).to_string(), "(42,)");
    assert_eq!(Ty::Tuple(vec![Ty::Int]).to_string(), "(Int,)");
    let inferred = typecheck_with_prelude(Source::source("(42,)")).expect("typecheck (42,)");
    assert_eq!(inferred.to_string(), "(Int,)");

    // Formatter preserves trailing comma on 1-tuples in values, patterns, and types.
    let fmt_src = "f :: (Int,) -> (Int,)\nf = (x,) -> (x,)\n";
    let fmt1 = format_source(fmt_src).expect("format 1-tuple source");
    assert_eq!(fmt1, fmt_src);
    assert_eq!(format_source(&fmt1).expect("reformat 1-tuple"), fmt1);

    // Rejections: `(,)`, `(1,,)`, and bare `x = 1,`.
    for (label, bad) in [
        ("empty comma tuple", "(,)"),
        ("double comma tuple", "(1,,)"),
        ("bare trailing comma", "x = 1,\nx\n"),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "malformed tuple `{}` must be rejected: `{}`",
            label,
            bad
        );
    }
}

#[test]
fn wave13b15_cond_do_and_contextual_cond_variable() {
    let mut host = Host::new();

    let src = r#"
classify = n -> cond do
    | n < 0 -> :neg
    | n == 0 -> :zero
    | else -> :pos
end

;; Omitted `else` yields `()`
mut trace = []
side = n -> cond do
    | n > 10 -> do trace := [..trace, n]; () end
end
u1 = side 5
u2 = side 20

;; Nested `cond do`
nested = a b -> cond do
    | a > 0 -> cond do
        | b > 0 -> :pp
        | else -> :pn
    end
    | else -> :non-pos
end

;; `cond` remains a normal live variable in every non-`cond do | ...` position
cond = true
v-if = if cond do 1 else 2 end
v-if-not = if not cond do 1 else 2 end
v-match = match cond do | true -> 10 | false -> 20 end
v-match-cond = match cond do | false -> false | else -> true end do | true -> 100 | false -> 200 end
v-if-cond = if cond do | false -> false | else -> true end do 1000 else 2000 end

(
    (keyword-name (classify -3), keyword-name (classify 0), keyword-name (classify 7)),
    (u1 == (), u2 == (), trace),
    (keyword-name (nested 1 1), keyword-name (nested 1 -1), keyword-name (nested -1 1)),
    ((v-if, v-if-not, v-match), (v-match-cond, v-if-cond)),
)
"#;
    let out: (
        (String, String, String),
        (bool, bool, Vec<i64>),
        (String, String, String),
        ((i64, i64, i64), (i64, i64)),
    ) = host
        .eval_str_as(src)
        .expect("positive `cond do` and contextual `cond` variable suite must pass");
    assert_eq!(
        out,
        (
            ("neg".to_string(), "zero".to_string(), "pos".to_string()),
            (true, true, vec![20]),
            ("pp".to_string(), "pn".to_string(), "non-pos".to_string()),
            ((1, 2, 10), (100, 1000)),
        )
    );

    // Formatting idempotency on `cond do`.
    let fmt_in = "x = cond do\n    | true -> 1\n    | else -> 2\nend\n";
    let fmt1 = format_source(fmt_in).expect("format cond do");
    assert_eq!(fmt1, fmt_in);
    assert_eq!(format_source(&fmt1).expect("reformat cond do"), fmt1);

    // Negative `cond do` rejections.
    for (label, bad) in [
        ("0-arm cond do end", "cond do end"),
        (
            "non-final else arm",
            "cond do\n    | else -> 1\n    | true -> 2\nend\n",
        ),
        (
            "duplicate else arm",
            "cond do\n    | true -> 1\n    | else -> 2\n    | else -> 3\nend\n",
        ),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "invalid `cond do` case `{}` must be rejected:\n{}",
            label,
            bad
        );
    }
}

#[test]
fn wave13b15_reflector_remediation_regressions() {
    let mut host = Host::new();

    // 1. Contextual `cond` variable vs `cond do` across `match`, `if`, `if-let`,
    //    pipes, nested `match`, and repeated `cond do` chains (eval + format).
    let cond_matrix = r#"
cond = true
flag = true
y = 1
a = false
b = true
f = x -> (v -> v + x)

e1 = match cond do | true -> 1 | false -> 2 end + if flag do 10 else 20 end
e2 = match cond do | true -> 1 | false -> 2 end + match y do | 1 -> 1 | _ -> 2 end
e3 = match cond do | true -> 1 | false -> 2 end + cond do | b -> 100 | else -> 200 end
e4 = match cond do | true -> 1 | false -> 2 end |> f do 99 end
e5 = (cond -> match match cond do | 1 -> 1 | _ -> 2 end do | 1 -> :a | _ -> :b end) 1
e6 = if match cond do | true -> true | false -> false end do 1 else 2 end
e7 = if a do 1 else if if-let x = cond do | b -> Some true | else -> None end do x else false end do 2 else 3 end
e7b = if a do 1 else if when-match Some x = cond do | b -> Some true | else -> None end do x else false end do 2 else 3 end
e8 = match cond do | b -> 1 | else -> 2 end do | 1 -> :one | _ -> :other end
((e1, e2, e3, e4), (keyword-name e5, e6, e7 + e7b, keyword-name e8))
"#;
    let out: ((i64, i64, i64, i64), (String, i64, i64, String)) = host
        .eval_str_as(cond_matrix)
        .expect("all contextual `cond` + `match`/`if`/`if-let` matrix cases must evaluate");
    assert_eq!(
        out,
        ((11, 2, 101, 100), ("a".to_string(), 1, 4, "one".to_string()))
    );
    let fmt1 = format_source(cond_matrix).expect("format cond matrix");
    let fmt2 = format_source(&fmt1).expect("reformat cond matrix");
    assert_eq!(fmt1, fmt2);

    // Bounded O(N) scan on long repeated `cond do` chain inside `match`.
    let mut chain = String::from("match ");
    for i in 0..80 {
        if i > 0 {
            chain.push_str(" + ");
        }
        chain.push_str("cond do | true -> 1 | else -> 0 end");
    }
    chain.push_str(" do | 80 -> 80 | _ -> 0 end\n");
    let chain_val: i64 = host
        .eval_str_as(&chain)
        .expect("80-term repeated `cond do` chain inside `match` must parse and evaluate");
    assert_eq!(chain_val, 80);

    // 2. Malformed `cond` and `multi` arms (missing leading `|`, dangling trailing `|`).
    for (label, bad) in [
        ("cond missing leading bar", "cond do true -> 1 end"),
        (
            "cond second line missing leading bar",
            "cond do\n    | true -> 1\n    false -> 2\nend\n",
        ),
        ("cond dangling trailing bar", "cond do | true -> 1 | end"),
        ("cond empty bar", "cond do | end"),
        ("multi inline dangling bar", "f :: multi | :a -> 1 |\n"),
        ("multi omitted trailing bar", "f :: multi\n    | :a -> 1\n    |\n"),
        ("multi recited trailing bar", "f :: multi\nf | :a -> 1\n|\n"),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "malformed arm case `{}` must be rejected:\n{}",
            label,
            bad
        );
    }

    // 3. String interpolation `has_top_level_semi` with `else if ... do` chains
    //    and `{ do }` / `{ end }` record punning.
    let interp_out: (String, String, String, String) = host
        .eval_str_as(
            r#"
record Box-Do = { do :: Int }
record Step-Rec = { do :: Int, end :: Int }
a = false
b = true
do = 7
end = 9
s1 = "${if a do 1 else if b do 2 else 3 end; 4}"
s2 = "${Box-Do { do }; 1}"
s3 = "${Step-Rec { do, end }; 2}"
s4 = "${do x = 1; x + 2 end}"
(s1, s2, s3, s4)
"#,
        )
        .expect("interpolation splices with `else if` and record punning must evaluate");
    assert_eq!(
        interp_out,
        (
            "4".to_string(),
            "1".to_string(),
            "2".to_string(),
            "3".to_string()
        )
    );

    // 4. Trailing-comma parenthesized tuple precedence rejects assignments
    //    while keeping valid tuple expressions working.
    for (label, bad) in [
        ("assign in 1-tuple", "(x = 1,)"),
        ("assign in 2-tuple trailing comma", "(x = 1, 2,)"),
        ("mut-assign in 1-tuple", "mut x = 0\n(x := 1,)"),
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "trailing-comma assignment `{}` must be rejected: `{}`",
            label,
            bad
        );
    }
    let tup_ok: (((i64,), (i64, i64), i64), ((i64,), ((),), i64)) = host
        .eval_str_as(
            r#"
t1 = (1,)
t2 = (1, 2,)
tf = (a -> a + 1,)
ta = (42 :: Int,)
tg = ((x = 5),)
tm = match (2,) do
    | (1 | 2,) -> 99
    | _ -> 0
end
((t1, t2, tf.0 41), (ta, tg, tm + x))
"#,
        )
        .expect("valid trailing-comma parenthesized tuples must evaluate");
    assert_eq!(tup_ok, (((1,), (1, 2), 42), ((42,), ((),), 104)));

    // 5. `#_` discards containing `;` between signatures / `multi` headers and
    //    clauses must NEVER act as a top-level `;` separator, while real `;` does.
    let discard_val: (i64, i64, i64) = host
        .eval_str_as(
            r#"
inc :: Int -> Int
#_ "a;b"
inc x = x + 1

pick :: multi
#_ "a;b"
pick | :a -> 10
#_ do a = 1; b = 2 end
pick | :b -> 20

(inc 41, pick :a, pick :b)
"#,
        )
        .expect("#_ discards containing `;` between sig/multi and clauses must succeed");
    assert_eq!(discard_val, (42, 10, 20));
    assert!(
        host.check_str("pick :: multi; pick | :a -> 1\n").is_err(),
        "real `;` between `pick :: multi` and clause must still be rejected"
    );

    // 6. 1-tuple exhaustiveness witness formats as `(false,)` and cross-module
    //    `fmt_portable` displays 1-tuple fields as `(Int,)`.
    let exh_err = host
        .check_str("match (true,) do | (true,) -> 1 end\n")
        .expect_err("non-exhaustive 1-tuple Bool match must fail")
        .to_string();
    assert!(
        exh_err.contains("(false,)"),
        "1-tuple exhaustiveness witness must render `(false,)`, got:\n{}",
        exh_err
    );

    let mod_one_tup = kikkoscript::Module::from_parts(
        Source::named(
            "use mod_one_tup.{ Boxed, Pair-Union }\nf :: Pair-Union -> Int\nf = x -> match x do\n    | Boxed { v } -> v.0\n    | _ -> 0\nend\n0\n",
            "src/main.kk",
        ),
        vec![kikkoscript::Module::from_parts(
            Source::named(
                "record Boxed = { v :: (Int,) }\ntype Pair-Union = Boxed | { v :: (Int,) }\n@pub { Boxed, Pair-Union }\n",
                "src/mod_one_tup.kk",
            ),
            vec![],
        )
        .with_name("mod_one_tup")],
    );
    let mut mod_host = Host::new();
    let portable_err = mod_host
        .eval_module(&mod_one_tup)
        .expect_err("overlapping nominal record vs structural record with 1-tuple must fail")
        .to_string();
    assert!(
        portable_err.contains("(Int,)"),
        "portable type display must render 1-tuple as `(Int,)`, got:\n{}",
        portable_err
    );

    // 7. REPL `needs_signature_continuation` waits on incomplete stacked `multi` arms.
    let sess = Session::with_prelude().expect("prelude session");
    assert!(sess.needs_signature_continuation("my-fn :: multi\n    | :http\n"));
    assert!(sess.needs_signature_continuation("my-fn :: multi\n    | :http -> 80\n    | :https\n"));
    assert!(sess.needs_signature_continuation("my-fn :: multi\nmy-fn | :http\n"));
    assert!(!sess.needs_signature_continuation("my-fn :: multi\n    | :http\n    | :https -> 443\n"));
    assert!(!sess.needs_signature_continuation("my-fn :: multi\nmy-fn | :http\n    | :https -> 443\n"));
}

#[test]
fn wave13b15_audit_r1_panel_a_and_panel_b_end_to_end() {
    let mut host = Host::new();

    // R1-A-HIGH-5: formatter preserves exact runtime semantics AND idempotency
    // on both semicolon-barrier repros.
    let repro_fn_clause = "f 0 = 1;\nf _ = 2\nf 0\n";
    let before_1: i64 = host.eval_str_as(repro_fn_clause).expect("eval fn clause repro before fmt");
    let fmt_1 = format_source(repro_fn_clause).expect("format fn clause repro");
    assert_eq!(format_source(&fmt_1).expect("reformat fn clause repro"), fmt_1);
    let after_1: i64 = host.eval_str_as(&fmt_1).expect("eval fn clause repro after fmt");
    assert_eq!(before_1, 2);
    assert_eq!(after_1, 2);

    let repro_sig_val = "f = 1\ndo\n    f :: Int;\n    f = \"hello\"\n    f\nend\n";
    let before_2a: String = host.eval_str_as(repro_sig_val).expect("eval val sig repro before fmt");
    let fmt_2a = format_source(repro_sig_val).expect("format val sig repro");
    assert_eq!(format_source(&fmt_2a).expect("reformat val sig repro"), fmt_2a);
    let after_2a: String = host.eval_str_as(&fmt_2a).expect("eval val sig repro after fmt");
    assert_eq!(before_2a, "hello");
    assert_eq!(after_2a, "hello");

    let repro_sig_fn = "f = x -> x + 1\ndo\n    f :: (Int -> Int);\n    f = x -> \"hello\"\n    f 1\nend\n";
    let before_2b: String = host.eval_str_as(repro_sig_fn).expect("eval fn sig repro before fmt");
    let fmt_2b = format_source(repro_sig_fn).expect("format fn sig repro");
    assert_eq!(format_source(&fmt_2b).expect("reformat fn sig repro"), fmt_2b);
    let after_2b: String = host.eval_str_as(&fmt_2b).expect("eval fn sig repro after fmt");
    assert_eq!(before_2b, "hello");
    assert_eq!(after_2b, "hello");

    // R1-A-MED-1: `#_` discards inside `has_top_level_semi_in_tokens` and
    // `has_top_level_semi_in_range` match `Reader`.
    let med1_out: (String, String) = host
        .eval_str_as(
            r#"
record Rec = { do :: Int }
do = 1
s1 = "${ Rec #_ 1 { do }; 42 }"
s2 = "${ if false do 1 else #_ 0 if true do 2 else 3 end; 42 }"
(s1, s2)
"#,
        )
        .expect("R1-A-MED-1 interpolation discard repros must evaluate");
    assert_eq!(med1_out, ("42".to_string(), "42".to_string()));
    assert!(
        host.check_str(
            "f :: multi\n#_ (if false do 1 else #_ 0 if true do 2 else 3 end) ;\nf | :a -> 1\n"
        )
        .is_err(),
        "real `;` after `#_ (if ... else #_ 0 if ... end)` must break `f :: multi`"
    );

    // R1-A-HIGH-4 + R1-A-HIGH-1..3 perf sanity checks (bounded linear runtime).
    let t0 = std::time::Instant::now();
    let mut eol_semis = String::from("1");
    for _ in 0..50_000 {
        eol_semis.push_str("; ");
    }
    eol_semis.push('\n');
    assert_eq!(format_source(&eol_semis).expect("50k semis"), "1\n");
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(5),
        "50k trailing semicolons took {:?}",
        t0.elapsed()
    );

    // R1-B-HIGH-1: `cond do` macro expansion in arm conditions, no false
    // shadowing of arm bodies, and macro hygiene preserving free helpers.
    let cond_macro_out: ((String, i64), (String, String, i64)) = host
        .eval_str_as(
            r#"
;; Repro A: macro called inside `cond` arm condition.
macro is-zero = [x] -> quote do $x == 0 end
r-a = cond do
    | is-zero 0 -> :zero
    | else -> :other
end

;; Repro B: condition macro / identifier must not shadow macro in arm body.
macro inc = [x] -> quote do $x + 1 end
r-b = cond do
    | inc 0 == 1 -> inc 10
    | else -> 0
end

;; Repro C: `quote do cond do | is-big $x -> :big | else -> :small end end`
;; preserves free helpers without alpha-renaming them, and auto-qualifies
;; module-exported helpers across module boundaries.
is-big = n -> n > 10
macro classify = [x] -> quote do
    cond do
        | is-big $x -> :big
        | else -> :small
    end
end
r-c1 = classify 20

m = module do
    @pub { is-empty, check-empty }
    is-empty = xs -> list-len xs == 0
    macro check-empty = [xs] -> quote do
        cond do
            | is-empty $xs -> :empty
            | else -> :non-empty
        end
    end
end
use m.check-empty
r-c2 = check-empty []

;; Disambiguation: `match cond do ... end` with macro in scope still works.
cond = 5
r-d = match cond do
    | 5 -> inc 41
    | _ -> 0
end

((keyword-name r-a, r-b), (keyword-name r-c1, keyword-name r-c2, r-d))
"#,
        )
        .expect("R1-B-HIGH-1 cond macro expansion and hygiene repros must evaluate");
    assert_eq!(
        cond_macro_out,
        (
            ("zero".to_string(), 11),
            ("big".to_string(), "empty".to_string(), 42),
        )
    );

    // R1-B-HIGH-2: `name :: multi` macro expansion, per-arm shadowing, built-in
    // macro shadowing, module export auto-qualification, and hygiene.
    let multi_macro_out: (
        ((i64, i64, i64), (i64, i64)),
        (i64, i64),
        (i64, i64),
        ((i64, String), (i64, String), i64),
    ) = host
        .eval_str_as(
            r#"
;; Repro A: `comment` and user macro `inc` in non-final omitted-name clauses
;; do not swallow subsequent `|` arms, and per-arm binders do not leak across `|`.
macro inc = [x] -> quote do $x + 1 end
h :: multi
    | :a -> comment "todo"
    | :b -> 2
g :: multi
    | :a -> do
        comment "todo"
        1
    end
    | :b -> inc 10
    | (:num, inc :: Int) -> inc + 100
    | :c -> inc 20

;; Repro B: `name :: multi` (both omitted and recited) shadows outer/built-in macro.
r-b1 = do
    comment :: multi
        | :a -> 10
        | :b -> 20
    comment :a
end
r-b2 = do
    comment :: multi
    comment | :a -> 30
    comment | :b -> 40
    comment :b
end

;; Repro C: module exporting `multi` function auto-qualifies inside module macros.
mod-multi = module do
    @pub { helper, call-helper }
    helper :: multi
        | :a -> 10
        | :b -> 20
    macro call-helper = [k] -> quote do helper $k end
end
use mod-multi.call-helper
r-c1 = call-helper :a
r-c2 = call-helper :b

;; Repro D: hygiene in `quote do module do foo :: multi ... end end` (omitted
;; and recited) preserves exported `foo` and hygienically renames arm binders
;; across all arms without colliding with caller variables.
macro make-omitted-mod = [] -> quote do
    module do
        @pub { foo }
        foo :: multi
            | (:num, x :: Int) -> x + 1
            | (:str, s :: String) -> s
    end
end
macro make-recited-mod = [] -> quote do
    module do
        @pub { foo }
        foo :: multi
        foo | (:num, x :: Int) -> x + 2
        foo | (:str, s :: String) -> s
    end
end
macro use-local-multi = [v] -> quote do
    helper :: multi
        | (:num, x :: Int) -> x + 3
        | (:str, s :: String) -> str-len s
    helper $v
end
x = 999
s = "caller"
helper = 777
om = make-omitted-mod
rm = make-recited-mod
r-d = ((om.foo (:num, 10), om.foo (:str, "hi")), (rm.foo (:num, 10), rm.foo (:str, "ok")), (use-local-multi (:num, 4)) + (if helper == 777 do 0 else 100 end))

(((h :b, g :a, g :b), (g (:num, 5), g :c)), (r-b1, r-b2), (r-c1, r-c2), r-d)
"#,
        )
        .expect("R1-B-HIGH-2 multi macro expansion, shadowing, export, and hygiene must evaluate");
    assert_eq!(
        multi_macro_out,
        (
            ((2, 1, 11), (105, 21)),
            (10, 40),
            (10, 20),
            ((11, "hi".to_string()), (12, "ok".to_string()), 7)
        )
    );

    // R1-B-HIGH-3, R1-B-MED-1, R1-B-LOW-1, R1-B-LOW-4: end-to-end eval.
    let ctrl_out: ((i64, i64, i64), (i64, i64, i64, i64)) = host
        .eval_str_as(
            r#"
b = true
r1 = if false do 1 else if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do 2 else 3 end
r2 = if false do 1 else if if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do true else false end do 2 else 3 end
r3 = if-let x = match cond do | b -> Some 41 | else -> None end do | Some v -> Some (v + 1) | None -> None end do x else 0 end
r3b = when-match Some x = match cond do | b -> Some 41 | else -> None end do | Some v -> Some (v + 1) | None -> None end do x else 0 end
r4 = if false do 1 else if cond do #_ note | true -> true | else -> false end do 2 else 3 end
r5 = do
    cond = Some 7
    when-match Some x = match cond do | Some v -> Some (v + 3) | None -> None end do x else 0 end
end
r6 = do
    cond = x -> x + 1
    cond do a = 10; a + 5 end
end
((r1, r2, r3), (r3b, r4, r5, r6))
"#,
        )
        .expect("R1-B-HIGH-3, R1-B-MED-1, R1-B-LOW-1, and R1-B-LOW-4 repros must evaluate");
    assert_eq!(ctrl_out, ((2, 2, 42), (42, 2, 10, 16)));
}

#[test]
fn wave13b15_audit_r2_dos_and_linear_perf_regressions() {
    use kikkoscript::{inspect::analyze_document, is_balanced_input};

    let mut host = Host::new();

    // R2-A-CRIT-1 payload 1: 45 pairs of `do #_ do` (~550 bytes) across eval,
    // parse, format_source, is_balanced_input, and LSP analyze_document.
    let mut p1 = String::new();
    for _ in 0..45 {
        p1.push_str("do #_ do ");
    }
    p1.push('1');
    for _ in 0..90 {
        p1.push_str(" end");
    }
    let t0 = std::time::Instant::now();
    assert!(is_balanced_input(&p1));
    let _ = format_source(&p1).expect("format 45-pair do #_ do");
    let v1 = host.eval_str(&p1).expect("eval 45-pair do #_ do");
    assert_eq!(v1, Data::Unit);
    let _ = analyze_document(Source::named(&p1, "r2_crit_p1.kk"));
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(5),
        "R2-A-CRIT-1 payload 1 took {:?}",
        t0.elapsed()
    );

    // R2-A-CRIT-1 payload 2: 60 nested `do #_ ...` (~360 bytes).
    let mut p2 = String::new();
    for _ in 0..60 {
        p2.push_str("do #_ ");
    }
    p2.push('1');
    for _ in 0..60 {
        p2.push_str(" end");
    }
    let t1 = std::time::Instant::now();
    assert!(is_balanced_input(&p2));
    let _ = format_source(&p2).expect("format 60-nested do #_");
    let v2 = host.eval_str(&p2).expect("eval 60-nested do #_");
    assert_eq!(v2, Data::Unit);
    let _ = analyze_document(Source::named(&p2, "r2_crit_p2.kk"));
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(5),
        "R2-A-CRIT-1 payload 2 took {:?}",
        t1.elapsed()
    );

    // R2-A-CRIT-1 payload 3: `if true do 1 else if` + (`do #_ do ` x 12) +
    // 10 KB body + (` end` x 24) + ` do 2 end`.
    let mut p3 = String::from("if true do 1 else if ");
    for _ in 0..12 {
        p3.push_str("do #_ do ");
    }
    p3.push_str("do\n");
    for _ in 0..500 {
        p3.push_str("    _ = 1234567890123456\n");
    }
    p3.push_str("    true\nend");
    for _ in 0..24 {
        p3.push_str(" end");
    }
    p3.push_str(" == () do 2 else 3 end\n");
    let t2 = std::time::Instant::now();
    assert!(is_balanced_input(&p3));
    let _ = format_source(&p3).expect("format else-if 12-pair 10KB payload");
    let v3: i64 = host
        .eval_str_as(&p3)
        .expect("eval else-if 12-pair 10KB payload");
    assert_eq!(v3, 1);
    let _ = analyze_document(Source::named(&p3, "r2_crit_p3.kk"));
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(5),
        "R2-A-CRIT-1 payload 3 took {:?}",
        t2.elapsed()
    );

    // Also verify `has_top_level_semi_in_tokens` inside interpolated strings
    // stays linear on nested `do #_ do`.
    let mut p4 = String::from("\"${ ");
    for _ in 0..30 {
        p4.push_str("do #_ do ");
    }
    p4.push('1');
    for _ in 0..60 {
        p4.push_str(" end");
    }
    p4.push_str("; 1 }\"");
    let t3 = std::time::Instant::now();
    let v4: String = host
        .eval_str_as(&p4)
        .expect("eval interpolated 30-pair do #_ do");
    assert_eq!(v4, "1");
    assert!(
        t3.elapsed() < std::time::Duration::from_secs(5),
        "R2-A-CRIT-1 interpolation payload took {:?}",
        t3.elapsed()
    );

    // R2-A-HIGH-1 & R2-A-HIGH-2: 3,000 chained `match cond do | true -> 1 end`
    // in a list (full parse + eval + format) AND 3,000 `+`-chained terms
    // (format + parse) must run in strictly linear time.
    let mut list_3k = String::with_capacity(140_000);
    list_3k.push_str("cond = true\nxs = [");
    for i in 0..3000 {
        if i > 0 {
            list_3k.push_str(", ");
        }
        list_3k.push_str("match cond do | true -> 1 | false -> 0 end");
    }
    list_3k.push_str("]\nlist-len xs\n");
    let t4 = std::time::Instant::now();
    let len_3k: i64 = host
        .eval_str_as(&list_3k)
        .expect("eval 3k list of match cond");
    assert_eq!(len_3k, 3000);
    let fmt_list1 = format_source(&list_3k).expect("format 3k list of match cond");
    let fmt_list2 = format_source(&fmt_list1).expect("reformat 3k list of match cond");
    assert_eq!(fmt_list1, fmt_list2);

    let mut chain_3k = String::with_capacity(140_000);
    chain_3k.push_str("cond = true\n");
    for i in 0..3000 {
        if i > 0 {
            chain_3k.push_str(" + ");
        }
        chain_3k.push_str("match cond do | true -> 1 | false -> 0 end");
    }
    chain_3k.push('\n');
    let fmt1 = format_source(&chain_3k).expect("format 3k chained match cond");
    let fmt2 = format_source(&fmt1).expect("reformat 3k chained match cond");
    assert_eq!(fmt1, fmt2);
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(10),
        "R2-A-HIGH-1/2 3k match cond list + chain took {:?}",
        t4.elapsed()
    );

    // R2-A-HIGH-4 (part 1): 500 `cond do` expressions inside a `quote` macro
    // must expand and evaluate in linear time via `raw_find_cond_block_indices`.
    let mut quote_500_cond = String::from("macro emit-many = [] -> quote do\n    [");
    for i in 0..500 {
        if i > 0 {
            quote_500_cond.push_str(", ");
        }
        quote_500_cond.push_str("cond do | true -> 1 | else -> 0 end");
    }
    quote_500_cond.push_str("]\nend\nxs = emit-many\nlist-len xs\n");
    let t5 = std::time::Instant::now();
    let q_len: i64 = host
        .eval_str_as(&quote_500_cond)
        .expect("eval 500 cond expressions inside quote");
    assert_eq!(q_len, 500);
    assert!(
        t5.elapsed() < std::time::Duration::from_secs(5),
        "R2-A-HIGH-4 500 cond in quote took {:?}",
        t5.elapsed()
    );

    // R2-A-HIGH-4 (part 2): 500 chained `when-pipe cond do | true -> identity end`
    // in a pipe chain must expand in linear time via `BlockEndCache`.
    let mut wp_500 = String::from("cond = 1\nxs = [");
    for i in 0..500 {
        if i > 0 {
            wp_500.push_str(", ");
        }
        wp_500.push_str("when-pipe cond do | true -> identity end");
    }
    wp_500.push_str("]\nlist-len xs\n");
    let t6 = std::time::Instant::now();
    let wp_len: i64 = host
        .eval_str_as(&wp_500)
        .expect("eval 500 when-pipe cond elements");
    assert_eq!(wp_len, 500);
    assert!(
        t6.elapsed() < std::time::Duration::from_secs(10),
        "R2-A-HIGH-4 500 when-pipe chain took {:?}",
        t6.elapsed()
    );
}

#[test]
fn wave13b15_audit_r2_semantic_eol_semi_and_format_regressions() {
    let mut host = Host::new();

    // R2-A-HIGH-3 & R2-B-HIGH-4: multi-line function clauses, multi-line
    // standalone signatures, and `#_`-prefixed clauses with trailing EOL `;`
    // must evaluate identically before and after `format_source` and format idempotently.
    let eval_cases: &[(&str, &str, i64)] = &[
        (
            "multiline-infix-plus-clause",
            "f 0 = 1 +\n    10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "multiline-eq-newline-clause",
            "f 0 =\n    1;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "multiline-do-end-then-plus-clause",
            "f 0 = do 1 end\n    + 2;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "leading-discard-clause",
            "#_note f 0 = 10;\nf _ = 2\nf 0\n",
            2,
        ),
    ];
    for &(label, src, expected) in eval_cases {
        let before: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: before-format eval failed: {e}"));
        assert_eq!(before, expected, "{label}: before-format value mismatch");
        let fmt1 = format_source(src)
            .unwrap_or_else(|e| panic!("{label}: format_source pass 1 failed: {e}"));
        let fmt2 = format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: format_source pass 2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent format:\n{fmt1}");
        let after: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: after-format eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(after, expected, "{label}: after-format value drifted:\n{fmt1}");
    }

    // Standalone multi-line type signatures separated by `;` from a shadowing definition.
    let sig_arrow_fmt_src = "f :: Int ->\n    Int;\nf = x -> \"hello\"\n";
    let sa1 = format_source(sig_arrow_fmt_src).expect("format multiline arrow sig");
    let sa2 = format_source(&sa1).expect("reformat multiline arrow sig");
    assert_eq!(sa1, sa2);
    assert!(
        sa1.contains("Int;"),
        "expected trailing-arrow signature barrier `;` preserved, got:\n{sa1}"
    );

    let sig_paren_arrow_src = "f = x -> x + 1\nf :: (Int ->\n    Int);\nf = x -> \"hello\"\nf 0\n";
    let sig_before: String = host
        .eval_str_as(sig_paren_arrow_src)
        .expect("multiline paren arrow sig before format");
    assert_eq!(sig_before, "hello");
    let sig_fmt1 = format_source(sig_paren_arrow_src).expect("format multiline paren arrow sig");
    let sig_fmt2 = format_source(&sig_fmt1).expect("reformat multiline paren arrow sig");
    assert_eq!(sig_fmt1, sig_fmt2);
    let sig_after: String = host
        .eval_str_as(&sig_fmt1)
        .expect("multiline paren arrow sig after format");
    assert_eq!(sig_after, "hello");

    let sig_union_src = "f = 1\nf :: Int\n    | String;\nf = x -> \"hello\"\nf 0\n";
    let u_before: String = host
        .eval_str_as(sig_union_src)
        .expect("multiline union sig before format");
    assert_eq!(u_before, "hello");
    let u_fmt1 = format_source(sig_union_src).expect("format multiline union sig");
    let u_fmt2 = format_source(&u_fmt1).expect("reformat multiline union sig");
    assert_eq!(u_fmt1, u_fmt2);
    let u_after: String = host
        .eval_str_as(&u_fmt1)
        .expect("multiline union sig after format");
    assert_eq!(u_after, "hello");

    // Leading `->` continuation in standalone signature keeps `;` and stays idempotent.
    let sig_lead_arrow = "f :: Int\n    -> Int;\nf = x -> \"hello\"\n";
    let la1 = format_source(sig_lead_arrow).expect("format leading arrow sig");
    let la2 = format_source(&la1).expect("reformat leading arrow sig");
    assert_eq!(la1, la2);
    assert!(
        la1.contains("-> Int;"),
        "expected leading-arrow signature barrier `;` preserved, got:\n{la1}"
    );

    // R2-B-MED-5: `multi_block_allows_recite` must detect a second `| ... ->`
    // arm on a continuation line and stay in omitted-name style under `multi_recite_name: true`.
    let cont_multi = "f :: multi\n    | :a ->\n        1 | :b -> 2\n(f :a, f :b)\n";
    let recite_opts = FormatOptions {
        multi_recite_name: true,
    };
    let cm1 = format_source_with_options(cont_multi, recite_opts)
        .expect("format continuation multi-arm with multi_recite_name");
    let cm2 = format_source_with_options(&cm1, recite_opts)
        .expect("reformat continuation multi-arm with multi_recite_name");
    assert_eq!(cm1, cm2);
    assert!(
        !cm1.contains("f | :a"),
        "must not emit recited head when continuation line holds another arm, got:\n{cm1}"
    );
    let cm_val: (i64, i64) = host
        .eval_str_as(&cm1)
        .expect("eval formatted continuation multi-arm");
    assert_eq!(cm_val, (1, 2));

    // R2-B-LOW-1: `match cond do | ... end + match cond do | ... end do | _ -> 0 end`
    // formats accurately with `BlockKind::Match` on the outer arms block and evaluates cleanly.
    let r2_low1 = "\
cond = true
match cond do | true -> 1 | else -> 2 end + match cond do | true -> 10 | false -> 20 end do
    | 11 -> Some [1]
    | _ -> None
end
";
    let l1 = format_source(r2_low1).expect("format R2-B-LOW-1 nested match cond");
    assert_eq!(l1, r2_low1);
    let l2 = format_source(&l1).expect("reformat R2-B-LOW-1 nested match cond");
    assert_eq!(l1, l2);
    let low1_val: Option<Vec<i64>> = host
        .eval_str_as(&l1)
        .expect("eval R2-B-LOW-1 nested match cond");
    assert_eq!(low1_val, Some(vec![1]));
}

#[test]
fn wave13b15_audit_r2_expander_hygiene_and_pipe_regressions() {
    use kikkoscript::is_balanced_input;

    let mut host = Host::new();

    // R2-B-MED-1: `#_ "${ "hello" }"` and `#_ "${= "hello" =}"` inside `cond do`
    // within an `else if` header must balance and evaluate cleanly.
    let r2_med1_a = r#"if false do 1 else if cond do #_ "${ "hello" }" | true -> true | else -> false end do 2 else 3 end"#;
    let r2_med1_b = r#"if false do 1 else if cond do #_ "${= "hello" =}" | true -> true | else -> false end do 2 else 3 end"#;
    assert!(is_balanced_input(r2_med1_a));
    assert!(is_balanced_input(r2_med1_b));
    let m1a: i64 = host
        .eval_str_as(r2_med1_a)
        .expect("eval R2-B-MED-1 standard interp discard");
    let m1b: i64 = host
        .eval_str_as(r2_med1_b)
        .expect("eval R2-B-MED-1 custom delim interp discard");
    assert_eq!((m1a, m1b), (2, 2));
    assert_eq!(
        format_source(&format_source(r2_med1_a).expect("fmt med1a")).expect("refmt med1a"),
        format_source(r2_med1_a).unwrap()
    );

    // R2-B-HIGH-3: `some-pipe` / `when-pipe` with `cond do | ... end` as init
    // expression (outer, inside `if-let`, and inside `else if`), plus preserving
    // `cond` as a variable with `|`-led `some-pipe` / `when-pipe` bodies.
    let pipe_src = r#"
r1 = some-pipe cond do | true -> Some 1 | else -> None end do x -> Some (x + 1) end
r2 = if-let n = some-pipe cond do | true -> Some 1 | else -> None end do x -> Some (x + 1) end do n else 0 end
r3 = if false do
    :a
else if some-pipe cond do | true -> Some 1 | else -> None end do x -> Some (x + 1) end == Some 2 do
    :yes
else
    :no
end
r4 = do
    cond = Some 1
    if false do
        :a
    else if some-pipe cond do | x -> Some (x + 1) end == Some 2 do
        :yes
    else
        :no
    end
end
r5 = do
    cond = [1, 2]
    if false do
        :a
    else if when-pipe cond do | true -> map (x -> x + 1) end == [2, 3] do
        :yes
    else
        :no
    end
end
r6 = do
    cond = Some 10
    if-let n = some-pipe cond do | x -> Some (x + 5) end do n else 0 end
end
((r1, r2, keyword-name r3), (keyword-name r4, keyword-name r5, r6))
"#;
    assert!(is_balanced_input(pipe_src));
    let pipe_out: ((Option<i64>, i64, String), (String, String, i64)) = host
        .eval_str_as(pipe_src)
        .expect("R2-B-HIGH-3 some-pipe / when-pipe with cond do and cond variable");
    assert_eq!(
        pipe_out,
        (
            (Some(2), 2, "yes".to_string()),
            ("yes".to_string(), "yes".to_string(), 15),
        )
    );

    // R2-B-HIGH-1: `multi` and `cond` keywords inside `quote` must never be
    // alpha-renamed or module-qualified when local/module bindings share their names.
    let high1_out: (i64, i64, i64) = host
        .eval_str_as(
            r#"
macro m-local-multi = [] -> quote do
    multi = 10
    f :: multi
        | :a -> 1
        | :b -> 2
    f :a + multi
end

macro m-local-cond = [] -> quote do
    cond = true
    cond do
        | cond -> 10
        | else -> 20
    end
end

mod-cond = module do
    @pub { cond, pick }
    cond = 42
    macro pick = [] -> quote do
        cond do
            | true -> cond
            | else -> 0
        end
    end
end
use mod-cond.pick

r-multi = m-local-multi
r-cond = m-local-cond
r-pick = pick
(r-multi, r-cond, r-pick)
"#,
        )
        .expect("R2-B-HIGH-1 local multi/cond and module-level cond inside quote");
    assert_eq!(high1_out, (11, 10, 42));

    // R2-B-HIGH-2: `if match cond do | x -> x + $e == 101 end do :ok else :captured end`
    // must treat the `match` arm block as a match block (not `cond`), renaming `x`
    // hygienically so caller `x` in `$e` is never silently captured.
    let high2_out: String = host
        .eval_str_as(
            r#"
macro check-hygiene = [e] -> quote do
    cond = 1
    if match cond do | x -> x + $e == 101 end do :ok else :captured end
end
x = 100
keyword-name (check-hygiene x)
"#,
        )
        .expect("R2-B-HIGH-2 no silent hygienic capture in if match cond");
    assert_eq!(high2_out, "ok");

    // R2-B-MED-3: `|` inside a pattern type annotation `(x :: Int | b)` is a
    // type union, not a pattern disjunction, so `b` is not collected as a binder.
    let med3_out: (i64, i64) = host
        .eval_str_as(
            r#"
macro keep-caller-b = [e] -> quote do
    f = (x :: Int | b) -> $e
    f 1
end
b = 99
r1 = keep-caller-b b

macro inc = [n] -> quote do $n + 1 end
g = (x :: Int | inc) -> inc 41
r2 = g 0
(r1, r2)
"#,
        )
        .expect("R2-B-MED-3 union type variable after | must not shadow value binders or macros");
    assert_eq!(med3_out, (99, 42));

    // R2-B-MED-2: valid typed lambdas and type-ascription expressions directly
    // above `x :: multi` must parse and evaluate cleanly, while genuine stacked
    // overload signatures above `x :: multi` remain rejected.
    let med2_out: (i64, i64) = host
        .eval_str_as(
            r#"
r1 = do
    x :: Int -> x + 1
    x :: multi
        | 0 -> 1
        | (n :: Int) -> n + 10
    x 5
end
r2 = do
    x = 10
    x :: Int + 1
    x :: multi
        | 0 -> 1
        | (n :: Int) -> n + 20
    x 5
end
(r1, r2)
"#,
        )
        .expect("R2-B-MED-2 typed lambda and ascription directly above x :: multi");
    assert_eq!(med2_out, (15, 25));
    let stacked_multi_err = host
        .check_str("x :: Int -> Int\nx :: multi\n    | 0 -> 1\n    | n -> n\n")
        .expect_err("real stacked signature above x :: multi must still be rejected")
        .to_string();
    assert!(
        stacked_multi_err.contains("Cannot combine `multi` with stacked overload signatures"),
        "unexpected stacked multi diagnostic: {stacked_multi_err}"
    );

    // R2-B-MED-4: synthetic macro slices sharing the same call-site span must
    // not collide in `last_block_idx_cache` or `match_owner_cache`.
    let med4_out: (i64, i64) = host
        .eval_str_as(
            r#"
macro emit-two-matches = [] -> quote do
    cond = true
    a = match cond do | true -> 10 | false -> 20 end
    b = match cond do | true -> 1 | else -> 2 end do | 1 -> 30 | _ -> 40 end
    (a, b)
end
emit-two-matches
"#,
        )
        .expect("R2-B-MED-4 synthetic macro match slices must not collide in caches");
    assert_eq!(med4_out, (10, 30));
}

#[test]
fn wave13b15_audit_r2_inspect_recited_multi_punning_and_grammar() {
    use kikkoscript::inspect::{analyze_document, OccurrenceRole};

    // R2-B-MED-6: `{ do }` record punning and `token do { ... }` grammar rule
    // inside a recited `multi` clause must not desynchronize `TokenScanFrame`,
    // so both recited clauses receive occurrences, hovers, go-to-def, and rename key.
    let src = "\
record Box-Do = { do :: Int }

f :: multi
f | :a -> do
    do = 1
    b = Box-Do { do }
    g = grammar do
        token do { 'x' }
    end
    _ = g
    b.do
end
f | :b -> 2
";
    let analysis = analyze_document(Source::named(src, "r2_med6_recited_punning.kk"));
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        analysis.diagnostics
    );

    let f_header_off = src.find("f :: multi").expect("header offset");
    let f_a_off = src.find("f | :a").expect("first recited offset");
    let f_b_off = src.find("f | :b").expect("second recited offset");

    let decl_occ = analysis
        .occurrences
        .iter()
        .find(|o| o.name == "f" && o.role == OccurrenceRole::Declaration)
        .expect("declaration occurrence for `f`");
    assert_eq!(decl_occ.range.start_byte, f_header_off);

    for &(label, off) in &[("first recited clause", f_a_off), ("second recited clause", f_b_off)] {
        let occ = analysis
            .occurrences
            .iter()
            .find(|o| o.name == "f" && o.range.start_byte == off)
            .unwrap_or_else(|| panic!("missing SymbolOccurrence for {label} at byte {off}"));
        assert_eq!(
            occ.key, decl_occ.key,
            "{label} must share rename SymbolTargetKey with declaration"
        );
        assert!(
            analysis
                .hovers
                .iter()
                .any(|h| h.range.start_byte == off && h.contents.contains('f')),
            "missing hover for {label} at byte {off}"
        );
        assert!(
            analysis
                .definitions
                .iter()
                .any(|d| d.origin.start_byte == off && d.target.start_byte == f_header_off),
            "missing go-to-definition link for {label} at byte {off}"
        );
    }

    // R2-A-MED-1: large omitted-name `multi` takes O(1) fast path cleanly.
    let mut big_omitted = String::from("big :: multi\n    | :a -> do\n");
    for i in 0..200 {
        big_omitted.push_str(&format!("        _ = {i}\n"));
    }
    big_omitted.push_str("        1\n    end\n    | :b -> 2\n");
    let big_analysis = analyze_document(Source::named(&big_omitted, "r2_med1_omitted.kk"));
    assert!(
        big_analysis.diagnostics.is_empty(),
        "unexpected diagnostics on omitted multi: {:?}",
        big_analysis.diagnostics
    );
}

#[test]
fn wave13b15_audit_r3_dos_perf_and_string_skip_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input, parse_syntax};

    let mut host = Host::new();

    // R3-A-CRIT-1 Repro 1: deep chained `else if a do #_ do` (200 levels for
    // balancer/Lexer/Reader AND 100 levels > old 64-depth cap through full formatter).
    let mut repro1 = String::from("if a do 1");
    for _ in 0..200 {
        repro1.push_str(" else if a do #_ do");
    }
    repro1.push_str(" 1");
    for _ in 0..201 {
        repro1.push_str(" end");
    }
    let mut repro1_60 = String::from("if a do 1");
    for _ in 0..60 {
        repro1_60.push_str(" else if a do #_ do");
    }
    repro1_60.push_str(" 1");
    for _ in 0..61 {
        repro1_60.push_str(" end");
    }
    let t1 = std::time::Instant::now();
    assert!(is_balanced_input(&repro1), "repro1 (200) must balance");
    check_lex(Source::named(&repro1, "r3_crit1_repro1_200.kk")).expect("lex repro1 (200)");
    let _ = check_read(Source::named(&repro1, "r3_crit1_repro1_200.kk"));
    assert!(is_balanced_input(&repro1_60), "repro1 (60) must balance");
    check_lex(Source::named(&repro1_60, "r3_crit1_repro1_60.kk")).expect("lex repro1 (60)");
    check_read(Source::named(&repro1_60, "r3_crit1_repro1_60.kk")).expect("read repro1 (60)");
    let fmt1_a = format_source(&repro1_60).expect("format repro1 (60)");
    let fmt1_b = format_source(&fmt1_a).expect("reformat repro1 (60)");
    assert_eq!(fmt1_a, fmt1_b);
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(2),
        "R3-A-CRIT-1 repro1 took {:?}",
        t1.elapsed()
    );

    // R3-A-CRIT-1 Repro 2: deep nested `if a do 1 else if a do #_ ( ... ) end`
    // at 250 levels (balancer, Lexer, Reader, formatter) AND 40 levels (120
    // delimiters, within Reader's 128 nesting cap) through full formatter.
    let mut repro2 = String::with_capacity(12_000);
    for _ in 0..250 {
        repro2.push_str("if a do 1 else if a do #_ ( ");
    }
    repro2.push('1');
    for _ in 0..250 {
        repro2.push_str(" ) end");
    }
    let mut repro2_40 = String::with_capacity(2_000);
    for _ in 0..40 {
        repro2_40.push_str("if a do 1 else if a do #_ ( ");
    }
    repro2_40.push('1');
    for _ in 0..40 {
        repro2_40.push_str(" ) end");
    }
    let t2 = std::time::Instant::now();
    assert!(is_balanced_input(&repro2), "repro2 (250) must balance");
    check_lex(Source::named(&repro2, "r3_crit1_repro2_250.kk")).expect("lex repro2 (250)");
    let _ = check_read(Source::named(&repro2, "r3_crit1_repro2_250.kk"));
    let _ = format_source(&repro2);
    assert!(is_balanced_input(&repro2_40), "repro2 (40) must balance");
    check_lex(Source::named(&repro2_40, "r3_crit1_repro2_40.kk")).expect("lex repro2 (40)");
    check_read(Source::named(&repro2_40, "r3_crit1_repro2_40.kk")).expect("read repro2 (40)");
    let fmt2_a = format_source(&repro2_40).expect("format repro2 (40)");
    let fmt2_b = format_source(&fmt2_a).expect("reformat repro2 (40)");
    assert_eq!(fmt2_a, fmt2_b);
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(3),
        "R3-A-CRIT-1 repro2 took {:?}",
        t2.elapsed()
    );

    // R3-A-CRIT-1 Repro 3: 4,000 unclosed `#_ (` inside `else if a do` must
    // finish in milliseconds via `SrcLookaheadCache::delim_end`.
    let mut repro3 = String::with_capacity(120_000);
    for _ in 0..4000 {
        repro3.push_str("if a do 1 else if a do #_ ( ");
    }
    repro3.push_str("1\n");
    let t3 = std::time::Instant::now();
    assert!(!is_balanced_input(&repro3), "repro3 is unclosed");
    assert!(
        t3.elapsed() < std::time::Duration::from_secs(2),
        "R3-A-CRIT-1 repro3 took {:?}",
        t3.elapsed()
    );

    // R3-A-HIGH-1 & R3-B-MED-2: 10,000-quote string after `#_` finishes in
    // milliseconds AND multi-quote trailing runs (`"""he said "hi""""`,
    // `'''hi''''`, escaped UTF-8) balance, lex, format, and evaluate accurately.
    let q10k = format!(
        "if a do 1 else if a do #_ {} | true -> 1 end",
        "\"".repeat(10_000)
    );
    let t4 = std::time::Instant::now();
    let _ = is_balanced_input(&q10k);
    let _ = check_lex(Source::named(&q10k, "r3_high1_q10k.kk"));
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(2),
        "R3-A-HIGH-1 10k-quote discard took {:?}",
        t4.elapsed()
    );

    let r3_med2_cases = [
        r#"if false do 1 else if cond do #_ """he said "hi"""" | true -> true | else -> false end do 2 else 3 end"#,
        r#"if false do 1 else if cond do #_ '''hi'''' | true -> true | else -> false end do 2 else 3 end"#,
    ];
    for case in r3_med2_cases {
        assert!(is_balanced_input(case), "must balance: {case}");
        let v: i64 = host
            .eval_str_as(case)
            .unwrap_or_else(|e| panic!("eval failed for `{case}`: {e}"));
        assert_eq!(v, 2);
        let f1 = format_source(case).expect("format R3-B-MED-2 case");
        let f2 = format_source(&f1).expect("reformat R3-B-MED-2 case");
        assert_eq!(f1, f2);
        let v_after: i64 = host.eval_str_as(&f1).expect("eval formatted R3-B-MED-2");
        assert_eq!(v_after, 2);
    }
    // Escaped non-ASCII UTF-8 char inside `#_ "\é"` must never panic on char boundary.
    let utf8_escape_discard =
        "if false do 1 else if cond do #_ \"\\é\" | true -> true | else -> false end do 2 else 3 end";
    assert!(is_balanced_input(utf8_escape_discard));

    // R3-A-HIGH-2: 3,200 `+`-chained `match cond do | true -> 1 end` followed by
    // `do | _ -> 1 end` must format in strictly linear time (milliseconds).
    let r3_high2 = format!(
        "cond = true\n{} do | _ -> 1 end\n",
        vec!["match cond do | true -> 1 end"; 3200].join(" + ")
    );
    let t5 = std::time::Instant::now();
    let h2_f1 = format_source(&r3_high2).expect("format R3-A-HIGH-2 3200 chain");
    let h2_f2 = format_source(&h2_f1).expect("reformat R3-A-HIGH-2 3200 chain");
    assert_eq!(h2_f1, h2_f2);
    assert!(
        t5.elapsed() < std::time::Duration::from_secs(3),
        "R3-A-HIGH-2 3200 chain format took {:?}",
        t5.elapsed()
    );

    // R3-A-HIGH-4 (Repro 1 & 2): `find_owner_block` cache propagation for
    // 2,000-element tuple of `match cond do ... end` followed by `, do 1 end`
    // (and `, f do 1 end`) AND 4,000 `match cond do ... end` followed by `, if 1`.
    let mut tup_do = String::from("cond = true\nf = x -> x\n(");
    for i in 0..2000 {
        if i > 0 {
            tup_do.push_str(", ");
        }
        tup_do.push_str("match cond do | true -> 1 | false -> 0 end");
    }
    tup_do.push_str(", do 1 end)\n");
    let mut tup_f_do = String::from("cond = true\nf = x -> x\n(");
    for i in 0..2000 {
        if i > 0 {
            tup_f_do.push_str(", ");
        }
        tup_f_do.push_str("match cond do | true -> 1 | false -> 0 end");
    }
    tup_f_do.push_str(", f do 1 end)\n");
    let mut trailing_if = String::from("cond = true\n(");
    for i in 0..4000 {
        if i > 0 {
            trailing_if.push_str(", ");
        }
        trailing_if.push_str("match cond do | true -> 1 | false -> 0 end");
    }
    trailing_if.push_str(", if 1)\n");
    let t6 = std::time::Instant::now();
    for (label, code) in [("tup_do", &tup_do), ("tup_f_do", &tup_f_do)] {
        parse_syntax(Source::named(code, label))
            .unwrap_or_else(|e| panic!("parse_syntax R3-A-HIGH-4 `{label}` failed: {e}"));
    }
    assert!(
        parse_syntax(Source::named(&trailing_if, "r3_high4_if.kk")).is_err(),
        "trailing `, if 1` must report clean syntax error"
    );
    assert!(
        t6.elapsed() < std::time::Duration::from_secs(3),
        "R3-A-HIGH-4 parse repros took {:?}",
        t6.elapsed()
    );

    // R3-A-HIGH-5: 4,000x `if when-pipe x`, `if if-let x = 1`, and `match when-pipe x`
    // (both bare and with a trailing `do ... end`) must expand in milliseconds.
    let t7 = std::time::Instant::now();
    for (label, chunk, suffix) in [
        ("if-when-pipe-bare", "if when-pipe x ", ""),
        ("if-when-pipe-tail", "if when-pipe x ", "do 1 end"),
        ("if-if-let-bare", "if if-let x = 1 ", ""),
        ("if-if-let-tail", "if if-let x = 1 ", "do 1 end"),
        ("match-when-pipe-bare", "match when-pipe x ", ""),
        ("match-when-pipe-tail", "match when-pipe x ", "do | _ -> 1 end"),
    ] {
        let mut payload = String::with_capacity(chunk.len() * 4000 + suffix.len() + 2);
        for _ in 0..4000 {
            payload.push_str(chunk);
        }
        payload.push_str(suffix);
        payload.push('\n');
        let res = host.check_str(&payload);
        assert!(res.is_err(), "R3-A-HIGH-5 `{label}` must reject cleanly");
    }
    assert!(
        t7.elapsed() < std::time::Duration::from_secs(5),
        "R3-A-HIGH-5 6x4000 inline macro repros took {:?}",
        t7.elapsed()
    );
}

#[test]
fn wave13b15_audit_r3_format_discard_and_multi_regressions() {
    let mut host = Host::new();

    // R3-A-HIGH-3: all 6 `#_` discard newline-continuation cases preserve semantic
    // EOL `;` barriers, runtime equivalence before/after formatting, and idempotency.
    let r3_high3_cases: &[(&str, &str, i64)] = &[
        (
            "trailing-discard-after-op",
            "f 0 = 1 + #_ note\n    10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "leading-discard-before-op",
            "f 0 = 1\n    #_ note + 10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "discard-only-middle-line-after-op",
            "f 0 = 1 +\n    #_ note\n    10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "discard-only-middle-line-before-op",
            "f 0 = 1\n    #_ note\n    + 10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "multiline-discard-group-after-op",
            "f 0 = 1 + #_ (\n    99\n)\n    10;\nf _ = 2\nf 0\n",
            2,
        ),
        (
            "discard-spanning-newline-before-op",
            "f 0 = 1 #_\n    note + 10;\nf _ = 2\nf 0\n",
            2,
        ),
    ];
    for &(label, src, expected) in r3_high3_cases {
        let before: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: before-format eval failed: {e}"));
        assert_eq!(before, expected, "{label}: before-format value mismatch");
        let fmt1 = format_source(src)
            .unwrap_or_else(|e| panic!("{label}: format pass 1 failed: {e}"));
        let fmt2 = format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: format pass 2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let after: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: after-format eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(after, expected, "{label}: after-format value drifted:\n{fmt1}");
    }

    // R3-B-LOW-1: `mut #_ note x` after a standalone type signature barrier `;`
    // must keep `;`, evaluate identically, and format idempotently.
    let r3_low1_src = "x = 1\nx :: Int;\nmut #_ note x = \"hello\"\nx\n";
    let l1_before: String = host
        .eval_str_as(r3_low1_src)
        .expect("R3-B-LOW-1 before format");
    assert_eq!(l1_before, "hello");
    let l1_fmt1 = format_source(r3_low1_src).expect("R3-B-LOW-1 format pass 1");
    let l1_fmt2 = format_source(&l1_fmt1).expect("R3-B-LOW-1 format pass 2");
    assert_eq!(l1_fmt1, l1_fmt2);
    assert!(
        l1_fmt1.contains("x :: Int;"),
        "expected `;` preserved before `mut #_ note x`, got:\n{l1_fmt1}"
    );
    let l1_after: String = host
        .eval_str_as(&l1_fmt1)
        .expect("R3-B-LOW-1 after format");
    assert_eq!(l1_after, "hello");

    // R3-B-HIGH-4: `#_` discard line between recited `multi` clauses must keep
    // `active_multi` alive under BOTH `multi_recite_name: false` and `true`.
    let r3_multi_cases = [
        "f :: multi\nf | :a -> 1\n#_ 0\nf | :b -> 2\n(f :a, f :b)\n",
        "f :: multi\n#_ 0\nf | :a -> 1\n#_ 0\nf | :b -> 2\n(f :a, f :b)\n",
    ];
    for src in r3_multi_cases {
        for recite in [false, true] {
            let opts = FormatOptions {
                multi_recite_name: recite,
            };
            let f1 = format_source_with_options(src, opts)
                .unwrap_or_else(|e| panic!("format R3-B-HIGH-4 (recite={recite}) failed: {e}"));
            let f2 = format_source_with_options(&f1, opts)
                .unwrap_or_else(|e| panic!("reformat R3-B-HIGH-4 (recite={recite}) failed: {e}"));
            assert_eq!(f1, f2, "R3-B-HIGH-4 non-idempotent (recite={recite}):\n{f1}");
            let out: (i64, i64) = host.eval_str_as(&f1).unwrap_or_else(|e| {
                panic!("R3-B-HIGH-4 eval failed (recite={recite}):\n{f1}\nerr: {e}")
            });
            assert_eq!(out, (1, 2));
        }
    }
}

#[test]
fn wave13b15_audit_r3_hygiene_pipe_sig_and_inspect_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::{analyze_document, OccurrenceRole},
        is_balanced_input,
    };

    let mut host = Host::new();

    // R3-B-HIGH-1: nested `match match cond do | ... end do | ... end` and
    // `(if match cond do | ... end do y -> y + $e end) 10` must preserve hygiene.
    let high1_out: (i64, i64, i64, i64) = host
        .eval_str_as(
            r#"
macro m-nested-match = [e] -> quote do
    cond = 1
    match match cond do | x -> x + $e end do | y -> y end
end

macro m-if-match-lam = [e] -> quote do
    cond = true
    opt-fn :: (Int -> Int) | () = if match cond do | x -> x end do y -> y + $e end
    match opt-fn do
        | () -> 0
        | f -> f 10
    end
end

macro m-three-block-cond = [] -> quote do
    match match cond do | true -> 1 | else -> 2 end do | 1 -> 10 | _ -> 20 end do | 10 -> 100 | _ -> 200 end
end

x = 100
y = 200
r-three = m-three-block-cond
(m-nested-match x, m-if-match-lam x, m-if-match-lam y, r-three)
"#,
        )
        .expect("R3-B-HIGH-1 nested match and if-match-lambda hygiene");
    assert_eq!(high1_out, (101, 110, 210, 100));

    // R3-B-HIGH-2: `(a | String)` inside `quote` must not treat `a` as a recited
    // multi binder, and `multi` clauses containing `if-let` inside `quote do module do ... end end`
    // must collect arm and `if-let` binders hygienically.
    let high2_out: (i64, i64, i64) = host
        .eval_str_as(
            r#"
macro m-union-sig = [e] -> quote do
    id :: (a | String) -> Int
    id = _ -> $e
    id "ok"
end

macro m-mod-multi-iflet = [e] -> quote do
    module do
        @pub { f, g }
        f :: multi
        f | (:opt, (x :: Option[Int])) -> if-let y = x do y + $e else 0 end
        f | (:num, (x :: Int)) -> x + $e
        g :: multi
            | (:opt, (x :: Option[Int])) -> if-let y = x do y + $e else 0 end
            | (:num, (x :: Int)) -> x + $e
    end
end

a = 42
x = 100
y = 200
m = m-mod-multi-iflet (x + y)
(m-union-sig a, m.f (:opt, Some 5), m.g (:opt, Some 7))
"#,
        )
        .expect("R3-B-HIGH-2 union type in quote and multi if-let in quoted module");
    assert_eq!(high2_out, (42, 305, 307));

    // R3-B-HIGH-3: all 4 Repros (A, B, C, D) plus `cond do` variants across
    // is_balanced_input, Lexer, Reader, Format (idempotent), and Eval.
    let pipe_cases: &[(&str, &str, i64)] = &[
        (
            "Repro A: else if-let with some-pipe cond var",
            "cond = Some 1\nif false do 0 else if-let x = some-pipe cond do | n -> Some (n + 1) end do x else 99 end\n",
            2,
        ),
        (
            "Repro B: else if with when-pipe cond var directly",
            "cond = true\nif false do 0 else if when-pipe cond do | true -> (b -> b) end do 2 else 3 end\n",
            2,
        ),
        (
            "Repro C: else if with some-pipe cond var piped into is-some",
            "cond = Some 1\nif false do 0 else if some-pipe cond do | n -> Some (n + 1) end |> is-some do 2 else 3 end\n",
            2,
        ),
        (
            "Repro D: if if-let with some-pipe cond var",
            "cond = Some 1\nif if-let x = some-pipe cond do | n -> Some (n + 1) end do x == 2 else false end do 10 else 20 end\n",
            10,
        ),
        (
            "Repro D (cond do): if if-let with some-pipe cond do",
            "if if-let x = some-pipe cond do | true -> Some 1 | else -> None end do n -> Some (n + 1) end do x == 2 else false end do 10 else 20 end\n",
            10,
        ),
        (
            "else if some-pipe cond do == Some 2",
            "if false do 1 else if some-pipe cond do | true -> Some 1 | else -> None end do x -> Some (x + 1) end == Some 2 do 2 else 3 end\n",
            2,
        ),
        (
            "else if-let with some-pipe cond do",
            "if false do 0 else if-let x = some-pipe cond do | true -> Some 1 | else -> None end do n -> Some (n + 1) end do x else 99 end\n",
            2,
        ),
        (
            "else if with some-pipe cond var compared to parenthesized some-pipe",
            "cond = Some 1\nif false do 0 else if some-pipe cond do | n -> Some (n + 1) end == (some-pipe cond do | n -> Some (n + 1) end) do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in pipe_cases {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: check_lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: check_read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src)
            .unwrap_or_else(|e| panic!("{label}: format pass 1 failed: {e}"));
        let fmt2 = format_source(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: format pass 2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: format non-idempotent:\n{fmt1}");
        let val_after: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-format eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(val_after, expected, "{label}: post-format eval mismatch");
    }

    // R3-B-MED-1: valid typed lambda followed by `x :: multi` then `x :: Int -> Int`
    // then `x :: multi` must cleanly reject the stacked signature on the second `multi`.
    let med1_err = host
        .check_str("x :: Int -> x + 1\nx :: multi | 0 -> 1\nx :: Int -> Int\nx :: multi | 1 -> 2\n")
        .expect_err("R3-B-MED-1 must reject stacked sig before second multi")
        .to_string();
    assert!(
        med1_err.contains("Cannot combine `multi` with stacked overload signatures"),
        "unexpected R3-B-MED-1 diagnostic: {med1_err}"
    );

    // R3-A-LOW-1: nested recited `multi` declarations reuse already-lexed tokens
    // via `partition_point` and resolve all recited heads cleanly at every level.
    let nested_recited = "\
outer :: multi
outer | :a -> do
    inner :: multi
    inner | 0 -> 10
    inner | (n :: Int) -> n + 1
    inner 0
end
outer | :b -> 20
";
    let analysis = analyze_document(Source::named(nested_recited, "r3_low1_nested_multi.kk"));
    assert!(
        analysis.diagnostics.is_empty(),
        "unexpected diagnostics on nested recited multi: {:?}",
        analysis.diagnostics
    );
    for (name, needle) in [
        ("outer", "outer | :a"),
        ("outer", "outer | :b"),
        ("inner", "inner | 0"),
        ("inner", "inner | (n :: Int)"),
    ] {
        let off = nested_recited.find(needle).expect("needle offset");
        let decl = analysis
            .occurrences
            .iter()
            .find(|o| o.name == name && o.role == OccurrenceRole::Declaration)
            .unwrap_or_else(|| panic!("missing declaration for `{name}`"));
        let rec = analysis
            .occurrences
            .iter()
            .find(|o| o.name == name && o.range.start_byte == off)
            .unwrap_or_else(|| panic!("missing recited occurrence for `{needle}`"));
        assert_eq!(rec.key, decl.key, "rename key mismatch for `{needle}`");
    }
}

#[test]
fn wave13b15_audit_r4_linear_perf_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input, parse_syntax};

    let host = Host::new();

    // R4-A-HIGH-1: O(1) `needs_following_do_lookahead` + Clean `Follow` Theorem
    // across K = 2,000 paired `some-pipe cond do | _ -> 1 end` forms.
    let mut r4_h1 = String::from("if false do\n    0\nelse if ");
    for i in 0..2000 {
        if i > 0 {
            r4_h1.push_str(" + ");
        }
        r4_h1.push_str("some-pipe cond do | _ -> 1 end + some-pipe cond do | _ -> 1 end do 1 end");
    }
    r4_h1.push_str(" do\n    1\nelse\n    2\nend\n");
    let t1 = std::time::Instant::now();
    assert!(is_balanced_input(&r4_h1), "R4-A-HIGH-1 balancer failed");
    check_lex(Source::named(&r4_h1, "r4_h1.kk")).expect("R4-A-HIGH-1 lex");
    check_read(Source::named(&r4_h1, "r4_h1.kk")).expect("R4-A-HIGH-1 read");
    let h1_f1 = format_source(&r4_h1).expect("R4-A-HIGH-1 format");
    let h1_f2 = format_source(&h1_f1).expect("R4-A-HIGH-1 reformat");
    assert_eq!(h1_f1, h1_f2);
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(4),
        "R4-A-HIGH-1 paired some-pipe cond took {:?}",
        t1.elapsed()
    );

    // R4-A-HIGH-2 (part 1): 5,000 chained `#_` + 5,000 `|` inside `f :: multi`
    // formats in strictly linear time under both `false` and `true` and re-parses cleanly.
    let mut r4_h2 = String::from("f :: multi\n    | 0 -> 1\n");
    for _ in 0..5000 {
        r4_h2.push_str("    #_\n");
    }
    for _ in 0..5000 {
        r4_h2.push_str("    |\n");
    }
    r4_h2.push_str("    | 1 -> 2\n");
    let t2 = std::time::Instant::now();
    for recite in [false, true] {
        let opts = FormatOptions {
            multi_recite_name: recite,
        };
        let f1 = format_source_with_options(&r4_h2, opts).expect("R4-A-HIGH-2 format pass 1");
        let f2 = format_source_with_options(&f1, opts).expect("R4-A-HIGH-2 format pass 2");
        assert_eq!(f1, f2, "R4-A-HIGH-2 non-idempotent (recite={recite})");
        parse_syntax(Source::named(&f1, "r4_h2_fmt.kk")).expect("R4-A-HIGH-2 re-parse");
    }
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(4),
        "R4-A-HIGH-2 5,000 chained discards took {:?}",
        t2.elapsed()
    );

    // R4-A-HIGH-2 (part 2): unclosed EOF `#_` / `do` chains must cache all pending
    // entries on EOF without dropping `do_stack` or `discard_stack` entries.
    let mut r4_h2_eof = String::from("if false do 0 else if ");
    for _ in 0..3000 {
        r4_h2_eof.push_str("#_ ");
    }
    let t2_eof = std::time::Instant::now();
    assert!(
        !is_balanced_input(&r4_h2_eof),
        "unclosed else-if EOF discard chain must report unbalanced"
    );
    assert!(
        t2_eof.elapsed() < std::time::Duration::from_secs(2),
        "R4-A-HIGH-2 EOF discard chain took {:?}",
        t2_eof.elapsed()
    );

    // R4-A-HIGH-4 & R4-B-MED-2: single-pass O(N) `precompute_cond_is_form` and
    // O(1) `handle_before_with_indices` across 3,000 `if match cond`, 3,000
    // `handle match cond`, and 2,000 `match` + 2,000 `cond` under `handle`.
    let r4_h4_if = format!(
        "cond = true\n{}\n",
        vec!["if match cond do | true -> true | false -> false end do 1 else 0 end"; 3000]
            .join(" + ")
    );
    let r4_h4_handle = format!(
        "cond = true\nhandle\n    {}\nwith do\n    | _ -> 0\nend\n",
        vec!["match cond do | true -> 1 | false -> 0 end"; 3000].join(" + ")
    );
    let mut r4_med2 = String::from("cond = true\nhandle\n    ");
    for _ in 0..2000 {
        r4_med2.push_str("match ");
    }
    r4_med2.push_str("cond ");
    for _ in 0..2000 {
        r4_med2.push_str("do | _ -> 1 end ");
    }
    r4_med2.push_str("\nwith do\n    | _ -> 0\nend\n");
    let t4 = std::time::Instant::now();
    for (label, code) in [
        ("if-match-cond-3000", &r4_h4_if),
        ("handle-match-cond-3000", &r4_h4_handle),
        ("handle-nested-match-cond-2000", &r4_med2),
    ] {
        let f1 = format_source(code).unwrap_or_else(|e| panic!("{label}: format failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: reformat failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent");
    }
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R4-A-HIGH-4 / R4-B-MED-2 format perf took {:?}",
        t4.elapsed()
    );

    // R4-A-HIGH-6: macro-expanded list `[comment 0, match cond ..., (3,000x)]`
    // and flat 3,000-element tuple `(comment 0, match cond ..., (3,000x))`
    // (where `trees[0]` carries synthetic `macro_origin`) must hit
    // `match_owner_cache` via monotonic `cur_slice_id` in O(N).
    let mut r4_h6_list = String::from("cond = true\n[comment 0");
    for _ in 0..3000 {
        r4_h6_list.push_str(", match cond do | true -> () | false -> () end");
    }
    r4_h6_list.push_str("]\n");
    let mut r4_h6_tuple = String::from("cond = true\n(comment 0");
    for _ in 0..3000 {
        r4_h6_tuple.push_str(", match cond do | true -> 1 | false -> 0 end");
    }
    r4_h6_tuple.push_str(")\n");
    let t6 = std::time::Instant::now();
    host.check_str(&r4_h6_list)
        .expect("R4-A-HIGH-6 comma list check");
    host.check_str(&r4_h6_tuple)
        .expect("R4-A-HIGH-6 macro-expanded 3,000-tuple check");
    assert!(
        t6.elapsed() < std::time::Duration::from_secs(5),
        "R4-A-HIGH-6 macro-expanded slice parse took {:?}",
        t6.elapsed()
    );

    // R4-A-HIGH-7: 5,000 `x :: Int` + `x :: Int + 1` + 5,000 `x :: Int` + `x :: multi`
    // must run in strictly O(N) via `all_stacked_sigs_valid` bounded by `m_idx`.
    let mut r4_h7 = String::new();
    for _ in 0..5000 {
        r4_h7.push_str("x :: Int\n");
    }
    r4_h7.push_str("x :: Int + 1\n");
    for _ in 0..5000 {
        r4_h7.push_str("x :: Int\n");
    }
    r4_h7.push_str("x :: multi\n    | 0 -> 1\n");
    let t7 = std::time::Instant::now();
    let err7 = parse_syntax(Source::named(&r4_h7, "r4_h7.kk"))
        .expect_err("R4-A-HIGH-7 must reject stacked sigs before multi")
        .to_string();
    assert!(
        err7.contains("Cannot combine `multi` with stacked overload signatures"),
        "unexpected R4-A-HIGH-7 diagnostic: {err7}"
    );
    assert!(
        t7.elapsed() < std::time::Duration::from_secs(3),
        "R4-A-HIGH-7 10,000 sig lines took {:?}",
        t7.elapsed()
    );

    // R4-A-HIGH-8: 10,000x `if comment + ` AND 3,000-element list of
    // `if some-pipe cond do | x -> Some x end == Some true do 1 else 0 end`.
    let mut r4_h8_default = String::with_capacity(13 * 10_000 + 2);
    for _ in 0..10_000 {
        r4_h8_default.push_str("if comment + ");
    }
    r4_h8_default.push('\n');
    let mut r4_h8_list = String::from("cond = Some true\n[");
    for i in 0..3000 {
        if i > 0 {
            r4_h8_list.push_str(", ");
        }
        r4_h8_list.push_str("if some-pipe cond do | x -> Some x end == Some true do 1 else 0 end");
    }
    r4_h8_list.push_str("]\n");
    let t8 = std::time::Instant::now();
    assert!(
        host.check_str(&r4_h8_default).is_err(),
        "R4-A-HIGH-8 10,000x `if comment + ` must reject cleanly"
    );
    // All 3,000 elements must expand and parse in strictly O(N) time (no syntax/parse
    // failure; if the typechecker's per-module complexity cap triggers after expansion,
    // verify the full 3,000-element list finishes within the O(N) time budget AND verify
    // a 500-element slice passes full typechecking cleanly).
    if let Err(err) = host.check_str(&r4_h8_list) {
        let msg = err.to_string();
        assert!(
            msg.contains("Type resolution exceeded maximum complexity limit"),
            "R4-A-HIGH-8 3,000-element list failed before typechecking: {msg}"
        );
    }
    let mut r4_h8_list_small = String::from("cond = Some true\n[");
    for i in 0..500 {
        if i > 0 {
            r4_h8_list_small.push_str(", ");
        }
        r4_h8_list_small
            .push_str("if some-pipe cond do | x -> Some x end == Some true do 1 else 0 end");
    }
    r4_h8_list_small.push_str("]\n");
    host.check_str(&r4_h8_list_small)
        .expect("R4-A-HIGH-8 500-element some-pipe list must typecheck cleanly");
    assert!(
        t8.elapsed() < std::time::Duration::from_secs(5),
        "R4-A-HIGH-8 expand perf took {:?}",
        t8.elapsed()
    );
}

#[test]
fn wave13b15_audit_r4_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::{analyze_document, byte_to_utf16_line_col, OccurrenceRole},
        is_balanced_input, parse_syntax,
    };

    let mut host = Host::new();

    // R4-B-HIGH-3: tentative-bar `match` and `grammar` / `actions` owners in
    // `DoEndElseTracker` (both construct forms and variable uses).
    let r4_b_h3_cases: &[(&str, &str, i64)] = &[
        (
            "else-if-match-cond-var",
            "cond = true\nif false do 1 else if match cond do | true -> true | false -> false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-match-cond-do",
            "if false do 1 else if match cond do | true -> 1 | else -> 0 end do | 1 -> true | _ -> false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-nested-match-match-cond-var",
            "cond = true\nif false do 1 else if match match cond do | true -> true | false -> false end do | true -> true | false -> false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-if-match-cond-var",
            "cond = true\nif false do 1 else if if match cond do | true -> true | false -> false end do 10 else 20 end == 10 do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-expr",
            "if false do 1 else if is-some (grammar-parse (grammar do token a { 'a' } end) \"a\" \"a\") do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-unparen-after-arrow",
            "if false do 1 else if (x -> grammar do token a { 'a' } end) 0 |> (g -> is-some (grammar-parse g \"a\" \"a\")) do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-unparen-lambda",
            "run-g = f -> is-some (grammar-parse (f 0) \"a\" \"a\")\nif false do 1 else if run-g (x -> grammar do token a { 'a' } end) do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-direct-do-eq",
            "grammar = n -> n\nif false do 1 else if grammar do 1 end == 1 do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-named-do-eq",
            "grammar = a -> b -> a + b\ng = 1\nif false do 1 else if grammar g do 1 end == 2 do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-var-eq",
            "grammar = 1\ng = 1\nif false do 1 else if grammar == g do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-grammar-var-bool",
            "grammar = true\nif false do 1 else if grammar do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-actions-expr",
            "grammar G do\n    token top { 'a' }\nend\nif false do 1 else if (actions Eval for G do\n    top = ctx -> 1\nend) == () do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-actions-in-cond-branch",
            "grammar G do\n    token top { 'a' }\nend\nif false do 1 else if if true do\n    actions Eval for G do\n        top = ctx -> 1\n    end\nelse\n    ()\nend == () do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-actions-var-eq",
            "actions = 1\na = 1\nif false do 1 else if actions == a do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-actions-var-bool",
            "actions = true\nif false do 1 else if actions do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in r4_b_h3_cases {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let val2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }

    // R4-B-HIGH-3 syntax/balance/format coverage for unparenthesized `grammar` and
    // `actions` headers directly at depth 0 of `else if` conditions.
    let r4_b_h3_unparen_syntax: &[(&str, &str)] = &[
        (
            "else-if-unparen-grammar-after-arrow",
            "if false do 1 else if x -> grammar do\n    token a { 'a' }\nend do 2 else 3 end\n",
        ),
        (
            "else-if-unparen-actions-after-arrow",
            "grammar G do\n    token top { 'a' }\nend\nif false do 1 else if x -> actions Eval for G do\n    top = ctx -> 1\nend do 2 else 3 end\n",
        ),
    ];
    for &(label, src) in r4_b_h3_unparen_syntax {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        parse_syntax(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: parse failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        parse_syntax(Source::named(&fmt1, label))
            .unwrap_or_else(|e| panic!("{label}: post-fmt parse failed:\n{fmt1}\nerr: {e}"));
    }
    // Literal `else if grammar do ... end == g do ...` and `else if actions ... do ... end == () do ...`
    // in `is_balanced_input` and `format_source` (both closed and unclosed forms).
    let lit_grammar_else_if = "if false do\n    1\nelse if grammar do\n    token a { 'a' }\nend == g do\n    2\nelse\n    3\nend\n";
    assert!(is_balanced_input(lit_grammar_else_if));
    assert!(!is_balanced_input(
        "if false do 1 else if grammar do token a { 'a' } end == g do 2"
    ));
    assert_eq!(
        format_source(lit_grammar_else_if).expect("format literal grammar else-if"),
        lit_grammar_else_if
    );
    let lit_actions_else_if = "if false do\n    1\nelse if actions Eval for G do\n    top = ctx -> 1\nend == () do\n    2\nelse\n    3\nend\n";
    assert!(is_balanced_input(lit_actions_else_if));
    assert!(!is_balanced_input(
        "if false do 1 else if actions Eval for G do top = ctx -> 1 end == () do 2"
    ));
    assert_eq!(
        format_source(lit_actions_else_if).expect("format literal actions else-if"),
        lit_actions_else_if
    );

    // R4-A-HIGH-3: `/regex/` inside delimiters and spaced `#_ ..` inside `else if` lookahead.
    let r4_a_h3_cases: &[(&str, &str, i64)] = &[
        (
            "else-if-cond-discard-regex-delim",
            "if false do 1 else if cond do #_ (/\\)/) | true -> true | else -> false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-cond-discard-regex-charclass-delim",
            "if false do 1 else if cond do #_ (/<[)]>/) | true -> true | else -> false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-some-pipe-regex-delim",
            "cond = Some 1\nif false do 1 else if some-pipe cond do | x -> Some x end == Some 1 and (\")\" ~~ (/\\)/)) do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-cond-discard-spaced-dots",
            "if false do 1 else if cond do #_ .. | true -> true | else -> false end do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in r4_a_h3_cases {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let val2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    // Also verify raw source scanners (`is_balanced_input`) on literal `(/)/)`.
    let raw_unquoted_rx =
        "if false do 1 else if cond do #_ (/)/) | true -> true | else -> false end do 2 else 3 end\n";
    assert!(is_balanced_input(raw_unquoted_rx));
    assert!(!is_balanced_input(
        "if false do 1 else if cond do #_ (/)/) | true -> true | else -> false end do 2"
    ));

    // R4-A-HIGH-4 correctness: cross-comma, cross-else, and nested `match match cond`.
    let r4_h4_fmt_cases: &[(&str, &str, i64)] = &[
        (
            "cross-comma-match-cond",
            "cond = 1\np = (match cond do\n    | 1 -> 2\n    | _ -> 0\nend + match cond do\n    | 1 -> 2\n    | _ -> 0\nend, some-pipe (Some 1) do\n    | x -> Some x\nend)\nmatch p do\n    | (n, Some m) -> n + m\n    | _ -> 0\nend\n",
            5,
        ),
        (
            "cross-else-match-cond",
            "cond = true\na = true\nr = if a do\n    match cond do\n        | true -> Some 1\n        | false -> None\n    end\nelse\n    some-pipe (Some 2) do\n        | x -> Some x\n    end\nend\nmatch r do\n    | Some v -> v\n    | None -> 0\nend\n",
            1,
        ),
        (
            "nested-match-match-cond-var",
            "cond = 1\nmatch match cond do\n    | 1 -> 10\n    | _ -> 0\nend do\n    | 10 -> 100\n    | _ -> 0\nend\n",
            100,
        ),
        (
            "nested-match-match-cond-form",
            "match match cond do\n    | true -> 1\n    | else -> 0\nend do\n    | 1 -> 10\n    | _ -> 0\nend do\n    | 10 -> 100\n    | _ -> 0\nend\n",
            100,
        ),
    ];
    for &(label, src, expected) in r4_h4_fmt_cases {
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: orig eval failed: {e}"));
        let v2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(v1, expected, "{label}: orig eval mismatch");
        assert_eq!(v2, expected, "{label}: post-fmt eval mismatch");
    }
    // Also check literal `(match cond ..., g do | x -> x end)` and cross-`else`
    // `g do | x -> x end` formatting idempotence (neither leaks across `,` or `else`).
    let cross_comma_g = "cond = 1\n(match cond do\n    | 1 -> 2\n    | _ -> 0\nend + match cond do\n    | 1 -> 2\n    | _ -> 0\nend, g do\n    | x -> x\nend)\n";
    let ccg1 = format_source(cross_comma_g).expect("format cross_comma_g");
    let ccg2 = format_source(&ccg1).expect("format cross_comma_g pass 2");
    assert_eq!(ccg1, cross_comma_g);
    assert_eq!(ccg1, ccg2);
    let cross_else_g = "cond = true\nif a do\n    match cond do\n        | true -> 1\n        | false -> 0\n    end\nelse\n    g do\n        | x -> x\n    end\nend\n";
    let ceg1 = format_source(cross_else_g).expect("format cross_else_g");
    let ceg2 = format_source(&ceg1).expect("format cross_else_g pass 2");
    assert_eq!(ceg1, cross_else_g);
    assert_eq!(ceg1, ceg2);

    // R4-A-HIGH-5 & R4-B-HIGH-4: `#_` discard precision and continuation-line `multi`
    // fidelity (verify parse, eval equivalence, and format idempotence under both
    // `multi_recite_name: false` and `true`).
    let r4_h5_cases: &[(&str, &str, i64)] = &[
        (
            "trailing-discard-after-plus",
            "x = 1 + #_ dead\n    2\nx\n",
            3,
        ),
        (
            "blank-line-after-do-discard",
            "do #_ dead\n\n    7\nend\n",
            7,
        ),
        (
            "multi-cont-after-trailing-discard",
            "f :: multi\n    | 0 -> 1 + #_ dead\n        2\n    | 1 -> 5\n(f 0 :: Int) + (f 1 :: Int)\n",
            8,
        ),
        (
            "multi-cont-after-if-kw",
            "f :: multi\n    | 0 -> if\n        true do 10 else 20 end\n    | 1 -> 3\n(f 0 :: Int) + (f 1 :: Int)\n",
            13,
        ),
        (
            "multi-cont-after-if-with-second-arm",
            "f :: multi\n    | 0 -> if\n        true do 10 else 20 end | 1 -> 3\n(f 0 :: Int) + (f 1 :: Int)\n",
            13,
        ),
        (
            "multi-cont-after-comma-pair",
            "f :: multi\n    | 0 -> 4,\n        5\n    | 1 -> 1, 1\nmatch f 0 do | (a, b) -> (a :: Int) + (b :: Int) end + match f 1 do | (a, b) -> (a :: Int) + (b :: Int) end\n",
            11,
        ),
        (
            "multi-cont-leading-pipe",
            "f :: multi\n    | 0 -> 4\n        |> (x -> x + 5)\n    | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            11,
        ),
        (
            "multi-cont-after-colon-colon",
            "f :: multi\n    | 0 -> 4 ::\n        Int\n    | 1 -> 5\n(f 0 :: Int) + (f 1 :: Int)\n",
            9,
        ),
        (
            "multi-leading-discard-header",
            "#_ dead f :: multi\n    | 0 -> 1\n    | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
        (
            "multi-inlaid-discard-before-colon",
            "f #_ dead :: multi\n    | 0 -> 1\n    | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
        (
            "multi-inlaid-discard-before-multi",
            "f :: #_ dead multi\n    | 0 -> 1\n    | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
        (
            "multi-recited-inlaid-discard",
            "f :: multi\nf #_ dead | 0 -> 1\nf | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
        (
            "multi-recited-leading-discard",
            "f :: multi\n#_ dead f | 0 -> 1\nf | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
        (
            "multi-omitted-leading-discard",
            "f :: multi\n    #_ dead | 0 -> 1\n    | 1 -> 2\n(f 0 :: Int) + (f 1 :: Int)\n",
            3,
        ),
    ];
    for &(label, src, expected) in r4_h5_cases {
        let orig_val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: orig eval failed: {e}"));
        assert_eq!(orig_val, expected, "{label}: orig eval mismatch");
        for recite in [false, true] {
            let opts = FormatOptions {
                multi_recite_name: recite,
            };
            let fmt1 = format_source_with_options(src, opts)
                .unwrap_or_else(|e| panic!("{label} (recite={recite}): fmt1 failed: {e}"));
            let fmt2 = format_source_with_options(&fmt1, opts)
                .unwrap_or_else(|e| panic!("{label} (recite={recite}): fmt2 failed: {e}"));
            assert_eq!(
                fmt1, fmt2,
                "{label} (recite={recite}): non-idempotent:\n--- pass1 ---\n{fmt1}\n--- pass2 ---\n{fmt2}"
            );
            parse_syntax(Source::named(&fmt1, label)).unwrap_or_else(|e| {
                panic!("{label} (recite={recite}): Parser::parse failed:\n{fmt1}\nerr: {e}")
            });
            let after_val: i64 = host.eval_str_as(&fmt1).unwrap_or_else(|e| {
                panic!("{label} (recite={recite}): post-fmt eval failed:\n{fmt1}\nerr: {e}")
            });
            assert_eq!(
                after_val, expected,
                "{label} (recite={recite}): post-fmt eval mismatch"
            );
        }
    }
    // Verify trailing `#_ dead` preserves continuation indent on `x = 1 + #_ dead\n2`.
    let trailing_disc_fmt = format_source("x = 1 + #_ dead\n2\n").expect("format trailing disc");
    assert_eq!(trailing_disc_fmt, "x = 1 + #_dead\n    2\n");
    // Verify blank line right after `do #_ dead` stays suppressed.
    let do_disc_fmt = format_source("do #_ dead\n\n    7\nend\n").expect("format do disc");
    assert_eq!(do_disc_fmt, "do #_dead\n    7\nend\n");

    // R4-B-HIGH-1: upward `tentative` transfer on nested `match` pop in both
    // `parse/control.rs::find_owner_block` and `expand.rs::find_block_terminated_end`.
    let r4_b_h1_cases: &[(&str, &str, i64)] = &[
        (
            "if-match-match-cond-var",
            "cond = true\nif match match cond do | true -> true | false -> false end do | true -> true | false -> false end do 1 else 2 end\n",
            1,
        ),
        (
            "if-match-match-cond-form",
            "if match match cond do | true -> true | else -> false end do | true -> true | false -> false end do | true -> true | false -> false end do 1 else 2 end\n",
            1,
        ),
        (
            "match-match-match-cond-var",
            "cond = 1\nmatch match match cond do | 1 -> 2 | _ -> 0 end do | 2 -> 3 | _ -> 0 end do | 3 -> 4 | _ -> 0 end\n",
            4,
        ),
        (
            "match-match-match-cond-form",
            "match match match cond do | true -> 1 | else -> 0 end do | 1 -> 2 | _ -> 0 end do | 2 -> 3 | _ -> 0 end do | 3 -> 4 | _ -> 0 end\n",
            4,
        ),
        (
            "if-some-pipe-match-match-cond-var",
            "cond = Some 1\nif some-pipe match match cond do | Some x -> Some x | None -> None end do | Some x -> Some x | None -> None end do | x -> Some (x + 1) end == Some 2 do 10 else 20 end\n",
            10,
        ),
        (
            "if-some-pipe-match-match-cond-form",
            "if some-pipe match match cond do | true -> Some 1 | else -> None end do | Some x -> Some x | None -> None end do | Some x -> Some x | None -> None end do | x -> Some (x + 1) end == Some 2 do 10 else 20 end\n",
            10,
        ),
    ];
    for &(label, src, expected) in r4_b_h1_cases {
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
    }

    // R4-B-HIGH-2: structural `if-let` / `when-match` hygiene across lambdas,
    // `if` conditions, single-line `else`, `cond` / `match` guards, and genuine
    // bindings named `if-let` / `when-match`.
    let r4_b_h2_src = r#"
record Boxed = { target :: Int }

macro m-lam = [] -> quote do
    x -> if-let Boxed { target } = x do target + 1 else 0 end
end

macro m-if-cond = [v] -> quote do
    if if-let y = $v do y else false end do 10 else 20 end
end

macro m-else-and-guard = [flag, free, opt] -> quote do
    a = if $flag do $free else if-let y = $opt do y else 0 end
    b = cond do
        | when-match Some y = $opt do $free == 77 and y > 0 else false end -> 5
        | else -> 0
    end
    c = match $free do
        | v if if-let y = $opt do v == 77 and y > 0 else false end -> 3
        | _ -> 0
    end
    a + b + c
end

macro m-genuine-bind = [x] -> quote do
    if-let :: Int = 10
    when-match, b = (20, 30)
    if-let + when-match + b + $x
end

target = 999
y = 888
b = 555

r1 = (m-lam) (Some (Boxed { target = 41 }))
r2 = m-if-cond (Some true)
r3 = m-else-and-guard true 77 (Some 5)
r4 = m-else-and-guard false 77 (Some 12)

if-let = 777
when-match = 666
r5 = m-genuine-bind 5
[r1, r2, r3, r4, r5, target, y, if-let, when-match, b]
"#;
    let h2_out: Vec<i64> = host
        .eval_str_as(r4_b_h2_src)
        .expect("R4-B-HIGH-2 structural if-let / when-match hygiene");
    assert_eq!(h2_out, vec![42, 10, 85, 20, 65, 999, 888, 777, 666, 555]);

    // R4-A-MED-1 & R4-B-MED-1: multiline `"${ ... }"` splices (both `do ... end`
    // and semicolon-delimited `Delim::DoEnd` wrap) containing recited `multi`
    // followed by 30 trailing tokens keep token `.span.start()` strictly monotonic
    // so LSP `SymbolOccurrence`, hover, go-to-definition, and semantic tokens all
    // resolve recited heads inside the interpolation cleanly.
    for (case_name, splice_body) in [
        (
            "r4_med1_interp_do_multi.kk",
            "s = \"${do\nf :: multi\nf | 0 -> 1\nf | 1 -> 2\nf 1 :: Int\nend}\"\n",
        ),
        (
            "r4_med1_interp_semi_multi.kk",
            "s = \"${\nx = 0;\nf :: multi\nf | 0 -> 1\nf | 1 -> 2\nf 1 :: Int\n}\"\n",
        ),
    ] {
        let mut interp_src = String::from(splice_body);
        for i in 0..30 {
            interp_src.push_str(&format!("t{i} = {i}\n"));
        }
        let analysis = analyze_document(Source::named(&interp_src, case_name));
        assert!(
            analysis.diagnostics.is_empty(),
            "{case_name}: unexpected R4-A-MED-1 diagnostics: {:?}",
            analysis.diagnostics
        );
        let f_decl = analysis
            .occurrences
            .iter()
            .find(|o| o.name == "f" && o.role == OccurrenceRole::Declaration)
            .unwrap_or_else(|| {
                panic!("{case_name}: missing declaration occurrence for `f` inside interpolation")
            });
        for needle in ["f | 0 -> 1", "f | 1 -> 2"] {
            let off = interp_src.find(needle).expect("recited needle offset");
            let (line, col) = byte_to_utf16_line_col(&interp_src, off);
            let occ = analysis
                .occurrence_at(line, col)
                .unwrap_or_else(|| panic!("{case_name}: missing SymbolOccurrence at `{needle}`"));
            assert_eq!(occ.name, "f");
            assert_eq!(occ.key, f_decl.key, "{case_name}: key mismatch at `{needle}`");
            assert!(
                analysis.hover_at(line, col).is_some(),
                "{case_name}: missing hover at `{needle}`"
            );
            let def = analysis
                .definition_at(line, col)
                .unwrap_or_else(|| panic!("{case_name}: missing go-to-definition at `{needle}`"));
            assert_eq!(
                def.target.start_byte, f_decl.range.start_byte,
                "{case_name}: go-to-definition target mismatch at `{needle}`"
            );
        }
        let sem_data = analysis.encode_semantic_tokens();
        assert!(
            !sem_data.is_empty(),
            "{case_name}: semantic tokens must be emitted for multiline interpolation with recited multi"
        );
    }
}

#[test]
fn wave13b15_audit_r5_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read, is_balanced_input, parse_syntax,
    };

    let mut host = Host::new();

    // R5-A-CRIT-1 / R5-B-CRIT-1: complete `with_slice_scope` isolation across
    // `parse_impl`, `parse_grammar`, `expr_in_type_mode`, and
    // `parse_refutable_pattern_expr` (zero panics and zero cache-collision misparses).
    // 1. Malformed pattern slice matching outer `match` slice length (Panel B repro).
    let crit_pat_repro = "match x do | match a + 1 do | 1 -> 2 end -> 0 end + 1\n";
    assert!(
        parse_syntax(Source::named(crit_pat_repro, "r5_crit_pat_repro")).is_err(),
        "malformed match inside arm pattern must return a Syntax error without panicking"
    );

    // 2. Malformed type slice inside `record` matching outer `match` slice length.
    let crit_type_repro =
        "match record R = { a :: match f x do | 1 -> Int end + 1 } do | _ -> 0 end\n";
    assert!(
        parse_syntax(Source::named(crit_type_repro, "r5_crit_type_repro")).is_err(),
        "malformed match inside record field type must return a Syntax error without panicking"
    );

    // 3. `impl` method RHS slice matching outer `match` slice length (panic repro
    //    where index 7 is `1`, not `Block`, AND valid-code misparse repro where
    //    index 7 is a second `Block`).
    let crit_impl_panic_repro =
        "a + match impl T for Int do\n    f = match g 1 do | 1 -> 42 | _ -> 0 end + 1\nend do | _ -> 99 end\n";
    let _ = parse_syntax(Source::named(crit_impl_panic_repro, "r5_crit_impl_panic"));

    let crit_impl_misparse_repro = r#"
trait R5Show[a] = do
    r5-show :: a -> Int
end
g = n -> n
a = 1
_ = a + match (impl R5Show for Int do
    r5-show = x -> match g x do | 1 -> 42 | _ -> 0 end + do 10 end
end) do | _ -> 99 end
r5-show 1
"#;
    let impl_val: i64 = host
        .eval_str_as(crit_impl_misparse_repro)
        .expect("impl match expression must evaluate cleanly");
    assert_eq!(impl_val, 52);

    // Direct `match ..., impl ...` on the same line so outer `match` populates
    // `(slice_id, 11, 3) -> Some(4)` while inner `impl` method RHS has length 11
    // with `match` at index 2 (`scrut_start = 3`, `line[4]` is `1`, not `Block`).
    let crit_impl_direct_src = r#"
trait R5Val[a] = do
    r5-val :: a -> Int
end
g = a b -> a + b
_ = (match 1 do | 1 -> 0 | _ -> 0 end)
a = match 1 do | 1 -> 0 | _ -> 0 end, impl R5Val for Int do
    r5-val = match g 1 2 + 3 + 4 do | 10 -> (n -> n + 40) | _ -> (n -> n) end
end
r5-val 2
"#;
    let impl_direct_val: i64 = host
        .eval_str_as(crit_impl_direct_src)
        .expect("impl method RHS must not collide with outer match_owner_cache entry");
    assert_eq!(impl_direct_val, 42);

    // Same-length collision where `line[6]` inside `impl` is a real expression
    // `Block` (`do 2 end`) while `line[12]` is the actual `match` arms `Block`
    // (before fix: silent misparse using `Some(6)` instead of `Some(12)`).
    let crit_impl_two_blocks = r#"
trait R5Two[a] = do
    r5-two :: a -> Int
end
f = n -> n
g = n -> n
a = match 1 + 0 do | 1 -> 0 | _ -> 0 end, impl R5Two for Int do
    r5-two = match f 1 + do 2 end + g 3 + 4 do | 10 -> (n -> n + 15) | _ -> (n -> n) end
end
r5-two 3
"#;
    let impl_two_val: i64 = host
        .eval_str_as(crit_impl_two_blocks)
        .expect("impl method with expression block at colliding index must not misparse");
    assert_eq!(impl_two_val, 18);

    // 4. `grammar` `.. <expr>` spread slice matching outer `match` slice length
    //    (outer len 8, `scrut_start = 2`, cached `(id, 8, 2) -> Some(3)`, while
    //    inner `.. match 1 + 2 + 3 do ... end` has len 8, `scrut_start = 2`,
    //    `toks[3]` is `+`).
    let crit_grammar_panic_repro =
        "f match 1 do | 1 -> 0 | _ -> 0 end, grammar G do\n    .. match 1 + 2 + 3 do | 6 -> g | _ -> g end\n    token a { 'a' }\nend\n";
    let _ = parse_syntax(Source::named(
        crit_grammar_panic_repro,
        "r5_crit_grammar_panic",
    ));

    let crit_grammar_valid_repro = r#"
base-g = grammar do
    token a { 'a' }
end
f = x -> x
_ = f match 1 do | 1 -> 0 | _ -> 0 end, grammar R5Sub do
    .. match 1 + 2 + 3 do | 6 -> base-g | _ -> base-g end
    token b { 'b' }
end
if is-some (grammar-parse R5Sub "a" "a") do 1 else 0 end
"#;
    let gram_val: i64 = host
        .eval_str_as(crit_grammar_valid_repro)
        .expect("grammar spread match with colliding slice len must parse and evaluate cleanly");
    assert_eq!(gram_val, 1);

    // Valid-code misparse collision in anonymous `grammar do .. match ... end`:
    // outer len 9, `match` at 1 (`scrut_start = 2`, cached `(id, 9, 2) -> Some(5)`),
    // inner `.. match 1 + 2 + do 3 end + 4 do ... end` has `Block1` at index 5 and
    // actual arms `Block2` at index 8.
    let crit_grammar_two_blocks = r#"
base-g = grammar do
    token a { 'a' }
end
f = x -> x
pair = f match 1 + 2 do | 3 -> 0 | _ -> 0 end, grammar do
    .. match 1 + 2 + do 3 end + 4 do | 10 -> base-g | _ -> base-g end
    token b { 'b' }
end
res = match pair do
    | (_, g) -> is-some (grammar-parse g "a" "a")
end
if res do 1 else 0 end
"#;
    let gram_two_val: i64 = host
        .eval_str_as(crit_grammar_two_blocks)
        .expect("grammar spread match with expression block at colliding index must not misparse");
    assert_eq!(gram_two_val, 1);

    // R5-A-HIGH-1: `GrammarHeader` balance + semantics in `else if` conditions.
    let r5_a_h1_eval: &[(&str, &str, i64)] = &[
        (
            "else-if-if-grammar-var",
            "grammar = true\nif false do 1 else if if grammar do true else false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-if-grammar-var-cmp",
            "grammar = true\nif false do 1 else if if grammar do 2 else 0 end == 2 do 3 else 4 end\n",
            3,
        ),
        (
            "else-if-grammar-literal-parse",
            "if false do 1 else if is-some (grammar-parse (grammar do token a { 'a' } end) \"a\" \"a\") do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in r5_a_h1_eval {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let val2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    let lit_if_grammar = "if false do 1 else if if grammar do 2 end do 3 end\n";
    assert!(is_balanced_input(lit_if_grammar));
    assert!(!is_balanced_input(
        "if false do 1 else if if grammar do 2 end do 3"
    ));
    let lit_grammar_eq = "if false do\n    1\nelse if grammar do\n    token a { 'a' }\nend == g do\n    2\nelse\n    3\nend\n";
    assert!(is_balanced_input(lit_grammar_eq));
    assert_eq!(
        format_source(lit_grammar_eq).expect("format literal grammar eq"),
        lit_grammar_eq
    );

    // R5-B-HIGH-2: `BarBodyMode::Disallow { tentative }` and upward transfer on
    // `!next_is_bar` across `if`, `some-pipe`, and `when-pipe`.
    let r5_b_h2_eval: &[(&str, &str, i64)] = &[
        (
            "else-if-if-when-pipe-cond-var",
            "cond = true\nif false do 1 else if if when-pipe cond do | true -> (b -> b) end do true else false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-if-when-pipe-cond-form",
            "if false do 1 else if if when-pipe cond do | true -> true | else -> false end do | true -> (b -> b) end do true else false end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-when-pipe-when-pipe-cond-var",
            "cond = true\nif false do 1 else if when-pipe when-pipe cond do | true -> (b -> b) end do true -> (b -> b) end do 2 else 3 end\n",
            2,
        ),
        (
            "else-if-if-some-pipe-eq-cond-var",
            "cond = Some true\nif false do 1 else if if some-pipe cond do | b -> Some b end == Some true do true else false end do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in r5_b_h2_eval {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let val2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    // Literal Panel B R5-B-HIGH-2 syntax/balance/format repros.
    for (label, src) in [
        (
            "r5-b-h2-lit-if-some-pipe",
            "if false do 1 else if if some-pipe cond do | Some b -> b | None -> false end do true else false end do 2 else 3 end\n",
        ),
        (
            "r5-b-h2-lit-when-pipe-some-pipe",
            "if false do 1 else if when-pipe some-pipe cond do | Some b -> b | None -> false end do true end do 2 else 3 end\n",
        ),
    ] {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
    }

    // R5-A-MED-1: `#_ ++1`, `#_ --1`, `#_ +/abc/` in raw source discard scanner.
    let r5_a_m1_cases: &[(&str, &str, i64)] = &[
        (
            "discard-plus-plus-before-do",
            "if false do 1 else if true #_ ++do 2 else 3 end\n",
            2,
        ),
        (
            "discard-minus-minus-before-do",
            "if false do 1 else if true #_ --do 2 else 3 end\n",
            2,
        ),
        (
            "discard-plus-slash-before-do",
            "if false do 1 else if true #_ +/do 2 else 3 end\n",
            2,
        ),
        (
            "discard-plus-plus-num",
            "if false do 1 else if #_ ++1 == 1 do 2 else 3 end\n",
            2,
        ),
        (
            "discard-minus-minus-num",
            "if false do 1 else if #_ --1 == 1 do 2 else 3 end\n",
            2,
        ),
    ];
    for &(label, src, expected) in r5_a_m1_cases {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
    }
    assert!(is_balanced_input(
        "if false do 1 else if cond do #_ +/abc/ | true -> true | else -> false end do 2 else 3 end\n"
    ));

    // R5-B-HIGH-1: asymmetric `Disallow + tentative` finalization on `is_bar`
    // across all 4 owner-stack engines AND `reserve_outer_block` bar swallow fix.
    let r5_b_h1_cases: &[(&str, &str, i64)] = &[
        (
            "match-if-when-pipe-cond-var",
            "cond = true\nmatch if when-pipe cond do | true -> (b -> b) end do true else false end do | true -> 10 | false -> 20 end\n",
            10,
        ),
        (
            "match-if-when-pipe-cond-form",
            "match if when-pipe cond do | true -> true | else -> false end do | true -> (b -> b) end do true else false end do | true -> 10 | false -> 20 end\n",
            10,
        ),
        (
            "match-if-when-pipe-when-pipe-cond-var",
            "cond = true\nmatch if when-pipe when-pipe cond do | true -> (b -> b) end do true -> (b -> b) end do true else false end do | true -> 10 | false -> 20 end\n",
            10,
        ),
        (
            "if-match-if-when-pipe-cond-var",
            "cond = true\nif match if when-pipe cond do | true -> (b -> b) end do true else false end do | true -> true | false -> false end do 42 else 0 end\n",
            42,
        ),
    ];
    for &(label, src, expected) in r5_b_h1_cases {
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: non-idempotent:\n{fmt1}");
        let val2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{fmt1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    // Also exercise `cond_scan_on_block` inside a macro `quote do ... end` for
    // `match if when-pipe cond do | ... end do ... end do | ... end`.
    let r5_b_h1_macro = r#"
macro m-r5-h1 = [c] -> quote do
    match if when-pipe cond do | true -> $c | else -> false end do | true -> (b -> b) end do
        true
    else
        false
    end do
        | true -> 77
        | false -> 0
    end
end
m-r5-h1 true
"#;
    let h1_macro_val: i64 = host
        .eval_str_as(r5_b_h1_macro)
        .expect("R5-B-HIGH-1 macro cond_scan_on_block eval");
    assert_eq!(h1_macro_val, 77);

    // R5-A-HIGH-2 & R5-B-MED-2: `#_` discard isolation in `format_tokens`,
    // `build_open_to_close_map`, and `precompute_cond_is_form`, plus `grammar`
    // in `precompute_cond_is_form` and `update_do_owners_for_token`.
    let r5_a_h2_cases: &[(&str, &str, i64)] = &[
        (
            "else-discard-group-if",
            "a = false\nb = true\nif a do\n    1\nelse #_ (foo) if b do\n    2\nelse\n    3\nend\n",
            2,
        ),
        (
            "else-if-discard-match",
            "if false do\n    1\nelse if true #_ match do\n    2\nelse\n    3\nend\n",
            2,
        ),
        (
            "else-if-discard-grammar",
            "if false do\n    1\nelse if true #_ grammar do\n    2\nelse\n    3\nend\n",
            2,
        ),
        (
            "match-discard-do-block",
            "x = 1\nmatch #_ do 99 end x do\n    | 1 -> 42\n    | _ -> 0\nend\n",
            42,
        ),
        (
            "discard-match-before-cond-form",
            "#_ match cond do\n    | true -> 19\n    | else -> 0\nend\n",
            19,
        ),
        (
            "discard-do-with-inner-else-if",
            "#_ do\n    if true do\n        1\n    else if false do\n        2\n    else\n        3\n    end\nend\n88\n",
            88,
        ),
    ];
    for &(label, src, expected) in r5_a_h2_cases {
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: orig eval failed: {e}"));
        assert_eq!(v1, expected, "{label}: orig eval mismatch");
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let v2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(v2, expected, "{label}: post-fmt eval mismatch");
    }
    // Verify `#_ match cond do | true -> 19 | else -> 0 end` formats `cond` arms
    // at match-arm indent (NOT broken by the discarded `match`).
    let disc_match_cond = format_source("#_ match cond do\n| true -> 19\n| else -> 0\nend\n")
        .expect("format discarded match before cond");
    assert_eq!(
        disc_match_cond,
        "#_match cond do\n    | true -> 19\n    | else -> 0\nend\n"
    );

    // R5-B-MED-2: `some-pipe grammar do it end + cond do | true -> 9 end` must
    // treat `grammar` as a variable completing `some-pipe` so `cond` is a genuine
    // `cond` form.
    let r5_b_m2_src = "some-pipe grammar do\n    it\nend + cond do\n    | true -> 9\n    | else -> 0\nend\n";
    let r5_b_m2_f1 = format_source(r5_b_m2_src).expect("format some-pipe grammar + cond");
    let r5_b_m2_f2 = format_source(&r5_b_m2_f1).expect("format some-pipe grammar + cond pass 2");
    assert_eq!(r5_b_m2_f1, r5_b_m2_src);
    assert_eq!(r5_b_m2_f1, r5_b_m2_f2);
    let r5_b_m2_eval = "grammar = 1\nwhen-pipe grammar do true -> (x -> x + 1) end + cond do\n    | true -> 9\n    | else -> 0\nend\n";
    let m2_val: i64 = host
        .eval_str_as(r5_b_m2_eval)
        .expect("when-pipe grammar var + cond eval");
    assert_eq!(m2_val, 11);
    let m2_f1 = format_source(r5_b_m2_eval).expect("format when-pipe grammar var + cond");
    assert_eq!(
        format_source(&m2_f1).expect("format when-pipe grammar var + cond pass 2"),
        m2_f1
    );

    // R5-B-MED-1: line-start semantic `;` canonicalizes idempotently to trailing
    // `;` on the previous statement, preserving exact evaluation semantics.
    let r5_b_m1_cases: &[(&str, &str, &str, i64)] = &[
        (
            "line-start-semi-same-line",
            "f x = 1\n; f x = 2\nf 0\n",
            "f x = 1;\nf x = 2\nf 0\n",
            2,
        ),
        (
            "line-start-semi-own-line",
            "f x = 1\n;\nf x = 2\nf 0\n",
            "f x = 1;\nf x = 2\nf 0\n",
            2,
        ),
        (
            "line-start-semi-after-inline-comment",
            "f x = 1 ;; note\n; f x = 2\nf 0\n",
            "f x = 1; ;; note\nf x = 2\nf 0\n",
            2,
        ),
        (
            "line-start-semi-after-intervening-comment",
            "f x = 1\n;; mid\n; f x = 2\nf 0\n",
            "f x = 1;\n;; mid\nf x = 2\nf 0\n",
            2,
        ),
        (
            "line-start-semi-inside-do",
            "do\n    f x = 1\n    ; f x = 2\n    f 0\nend\n",
            "do\n    f x = 1;\n    f x = 2\n    f 0\nend\n",
            2,
        ),
        (
            "line-start-semi-after-multi",
            "f :: multi\n    | 0 -> 1\n; f x = 2\nf 0\n",
            "f :: multi\n    | 0 -> 1;\nf x = 2\nf 0\n",
            2,
        ),
    ];
    for &(label, src, expected_fmt, expected_val) in r5_b_m1_cases {
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: orig eval failed: {e}"));
        assert_eq!(v1, expected_val, "{label}: orig eval mismatch");
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        assert_eq!(f1, expected_fmt, "{label}: formatted output mismatch");
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let v2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(v2, expected_val, "{label}: post-fmt eval mismatch");
    }

    // R5-B-LOW-2: leading `->` after `multi` does NOT continue the `multi`
    // clause and formats at indent level 0.
    let r5_b_l2_src = "f :: multi\n| 0 -> 1\n-> 42\n";
    let r5_b_l2_fmt = format_source(r5_b_l2_src).expect("format leading arrow after multi");
    assert_eq!(r5_b_l2_fmt, "f :: multi\n    | 0 -> 1\n-> 42\n");
    assert_eq!(
        format_source(&r5_b_l2_fmt).expect("format leading arrow pass 2"),
        r5_b_l2_fmt
    );

    // R5-A-MED-2: `propagate_block_end_cache` must not poison the unreserved
    // (`reserve_outer_block = false`) cache entry when a reserved call stops at `,`.
    let r5_a_m2_src = r#"
cond = Some 1
p = (if some-pipe cond do | x -> Some x end == Some 1 do 10 else 0 end, some-pipe cond do | x -> Some (x + 2) end)
match p do
    | (a, Some b) -> a + b
    | _ -> 0
end
"#;
    let a_m2_val: i64 = host
        .eval_str_as(r5_a_m2_src)
        .expect("R5-A-MED-2 reserved comma cache isolation eval");
    assert_eq!(a_m2_val, 13);

    // R5-B-HIGH-3: `raw_find_cond_block_indices` and `find_cond_block_indices`
    // truncate satisfied tentative owners on `,`, `=`, `->`, and `else`.
    let r5_b_h3_src = r#"
macro m-r5-h3 = [c] -> quote do
    pair = (match cond do | true -> 1 | false -> 2 end, cond do | true -> 10 | else -> 20 end)
    branch = if $c do match cond do | true -> 3 | false -> 4 end else cond do | true -> 30 | else -> 40 end end
    lam = (x -> match cond do | true -> x | false -> 0 end) 5
    match pair do | (a, b) -> a + b + branch + lam end
end
cond = true
direct_pair = (match cond do | true -> 1 | false -> 2 end, cond do | true -> 10 | else -> 20 end)
direct_branch = if false do match cond do | true -> 3 | false -> 4 end else cond do | true -> 30 | else -> 40 end end
match direct_pair do | (a, b) -> a + b + direct_branch + (m-r5-h3 false) end
"#;
    let b_h3_val: i64 = host
        .eval_str_as(r5_b_h3_src)
        .expect("R5-B-HIGH-3 cond block boundary truncation eval");
    assert_eq!(b_h3_val, 1 + 10 + 30 + (1 + 10 + 30 + 5));

    // R5-B-HIGH-4: `split_arm_ranges` and `split_raw_arm_ranges` do not split
    // on `|` inside `if-let` / `when-match` or-patterns in arm bodies.
    let r5_b_h4_src = r#"
type R5Bit = | R5Zero | R5One
macro m-r5-h4 = [x, b, y] -> quote do
    match $x do
        | 1 -> if-let R5Zero | R5One = $b do 10 else 20 end | 2 -> when-match Some 3 | Some 4 = $y do 30 else 40 end
        | _ -> 0
    end
end
direct = match 1 do
    | 1 -> if-let R5Zero | R5One = Some R5One do 10 else 20 end | 2 -> 99
    | _ -> 0
end
direct + (m-r5-h4 1 (Some R5Zero) None) + (m-r5-h4 2 None (Some 4)) + (m-r5-h4 2 None (Some 9))
"#;
    let b_h4_val: i64 = host
        .eval_str_as(r5_b_h4_src)
        .expect("R5-B-HIGH-4 or-pattern inside if-let/when-match in match arm body");
    assert_eq!(b_h4_val, 10 + 10 + 30 + 40);

    // R5-B-HIGH-5: `collect_seq_pattern_ranges` collects lambda patterns after
    // conditional-bind body blocks across `|>`, `|?>`, `,`, `else`, `=`, `:=`.
    let r5_b_h5_src = r#"
record R5Box = { target :: Int }

macro m-r5-h5 = [opt, boxed] -> quote do
    a = if-let x = $opt do x else 0 end |> y -> y + 1
    b = when-match Some x = $boxed do x else R5Box { target = 0 } end |> R5Box { target } -> target + 2
    p = (if-let x = $opt do x else 0 end, y -> y + 3)
    c = match p do | (v, f) -> f v end
    a + b + c
end

y = 999
target = 888
r = m-r5-h5 (Some 10) (Some (R5Box { target = 20 }))
[r, y, target]
"#;
    let b_h5_val: Vec<i64> = host
        .eval_str_as(r5_b_h5_src)
        .expect("R5-B-HIGH-5 hygiene for lambdas after conditional-bind block");
    assert_eq!(b_h5_val, vec![11 + 22 + 13, 999, 888]);

    // R5-B-LOW-1: `extract_line_binding_shadows` passes `&tokens[..=eq_idx]` so
    // `if-let` / `when-match` conditional binds do not shadow user bindings and
    // genuine `if-let = ...` bindings DO shadow the macro in subsequent lines.
    let r5_b_l1_src = r#"
do
    if-let = 55
    x = if-let + 1
    x
end + do
    if-let v = Some 7 do v else 0 end
end
"#;
    let b_l1_val: i64 = host
        .eval_str_as(r5_b_l1_src)
        .expect("R5-B-LOW-1 extract_line_binding_shadows eval");
    assert_eq!(b_l1_val, 63);
}

#[test]
fn wave13b15_audit_r5_linear_perf_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    // R5-A-HIGH-1: 5,000x `grammar do end` in `else if` (both direct and under
    // `handle ... with`) must remain strictly O(N) across balance, lex, read,
    // and format.
    let mut gram_direct = String::from("if false do 1 else if ");
    for i in 0..5_000 {
        if i > 0 {
            gram_direct.push_str(" + ");
        }
        gram_direct.push_str("grammar do end");
    }
    gram_direct.push_str(" do 2 end\n");

    let t1 = std::time::Instant::now();
    assert!(is_balanced_input(&gram_direct));
    check_lex(Source::named(&gram_direct, "r5_a_h1_direct"))
        .expect("R5-A-HIGH-1 direct 5k grammar lex");
    check_read(Source::named(&gram_direct, "r5_a_h1_direct"))
        .expect("R5-A-HIGH-1 direct 5k grammar read");
    let _ = format_source(&gram_direct).expect("R5-A-HIGH-1 direct 5k grammar format");
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-1 direct 5k grammar took {:?}",
        t1.elapsed()
    );

    let mut gram_handle = String::from("if false do 1 else if handle ");
    for i in 0..5_000 {
        if i > 0 {
            gram_handle.push_str(" + ");
        }
        gram_handle.push_str("grammar do end");
    }
    gram_handle.push_str(" with do | _ -> true end do 2 end\n");

    let t2 = std::time::Instant::now();
    assert!(is_balanced_input(&gram_handle));
    check_lex(Source::named(&gram_handle, "r5_a_h1_handle"))
        .expect("R5-A-HIGH-1 handle 5k grammar lex");
    check_read(Source::named(&gram_handle, "r5_a_h1_handle"))
        .expect("R5-A-HIGH-1 handle 5k grammar read");
    let _ = format_source(&gram_handle).expect("R5-A-HIGH-1 handle 5k grammar format");
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-1 handle 5k grammar took {:?}",
        t2.elapsed()
    );

    // R5-A-HIGH-3: 5,000x `if-let` without `=` (and with trailing `= 1` but no
    // `Block`) inside a macro `quote do ... end` must expand in O(N).
    let mut cb_no_eq = String::from("macro m-r5-h3-perf = [] -> quote do\n    ");
    for i in 0..5_000 {
        if i > 0 {
            cb_no_eq.push(' ');
        }
        cb_no_eq.push_str("if-let x");
    }
    cb_no_eq.push_str("\nend\n1\n");
    let t3 = std::time::Instant::now();
    let v3: i64 = host
        .eval_str_as(&cb_no_eq)
        .expect("R5-A-HIGH-3 5k if-let without eq eval");
    assert_eq!(v3, 1);
    assert!(
        t3.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-3 5k if-let without eq took {:?}",
        t3.elapsed()
    );

    let mut cb_no_block = String::from("macro m-r5-h3-perf2 = [] -> quote do\n    ");
    for i in 0..5_000 {
        if i > 0 {
            cb_no_block.push(' ');
        }
        cb_no_block.push_str("if-let x");
    }
    cb_no_block.push_str(" = 1\nend\n2\n");
    let t3b = std::time::Instant::now();
    let v3b: i64 = host
        .eval_str_as(&cb_no_block)
        .expect("R5-A-HIGH-3 5k if-let without block eval");
    assert_eq!(v3b, 2);
    assert!(
        t3b.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-3 5k if-let without block took {:?}",
        t3b.elapsed()
    );

    // R5-A-HIGH-4: repeated `+ some-pipe -> 1` and `else some-pipe -> 1` in a
    // long line must check `is_lambda_or_eq_lhs` in O(1) before scanning blocks.
    let mut infix_lam = String::from("if true do 1");
    for _ in 0..1_500 {
        infix_lam.push_str(" else some-pipe -> 1");
    }
    infix_lam.push_str(" end\n");
    let t4 = std::time::Instant::now();
    let _ = host.check_str(&infix_lam);
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-4 branch lambda perf took {:?}",
        t4.elapsed()
    );

    let mut plus_lam = String::from("0");
    for _ in 0..1_500 {
        plus_lam.push_str(" + some-pipe -> 1");
    }
    plus_lam.push('\n');
    let t4b = std::time::Instant::now();
    let _ = host.check_str(&plus_lam);
    assert!(
        t4b.elapsed() < std::time::Duration::from_secs(5),
        "R5-A-HIGH-4 infix lambda perf took {:?}",
        t4b.elapsed()
    );
}

#[test]
fn wave13b15_audit_r6_correctness_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input, Session};

    let mut host = Host::new();

    // 1. R6-B-CRIT-1 & R6-A-HIGH-3: unified grammar-body eligibility and exact
    //    tentative disambiguation across parser, expander, formatter, and
    //    DoEndElseTracker.
    let r6_grammar_eval: &[(&str, &str, i64)] = &[
        (
            "if-grammar-else-plus-if",
            "grammar = true\nif grammar do 1 else 2 end + if true do 10 else 20 end\n",
            11,
        ),
        (
            "if-grammar-no-else-plus-expr-do",
            "grammar = true\nval = _ -> 1\nval (if grammar do () end) + do 5 end\n",
            6,
        ),
        (
            "match-grammar-bar-plus-match",
            "grammar = 1\nmatch grammar do | 1 -> 10 | _ -> 20 end + match 1 do | 1 -> 100 | _ -> 200 end\n",
            110,
        ),
        (
            "if-some-pipe-grammar-bar",
            "grammar = Some 1\nif some-pipe grammar do | x -> Some (x + 1) end == Some 2 do 10 else 20 end\n",
            10,
        ),
        (
            "if-if-let-grammar-else",
            "grammar = Some true\nif if-let x = grammar do x else false end do 10 else 20 end\n",
            10,
        ),
        (
            "if-when-match-grammar-else",
            "grammar = Some true\nif when-match Some true = grammar do true else false end do 10 else 20 end\n",
            10,
        ),
        (
            "if-let-if-grammar-else",
            "grammar = true\nif-let x = Some (if grammar do 1 else 2 end) do x else 0 end\n",
            1,
        ),
        (
            "if-let-direct-if-grammar-else",
            "grammar = true\nif-let x = if grammar do Some 7 else None end do x else 0 end\n",
            7,
        ),
        (
            "if-some-pipe-grammar-var-non-bar",
            "grammar = Some 1\nif some-pipe grammar do x -> Some (x + 1) end == Some 2 do 10 else 20 end\n",
            10,
        ),
        (
            "if-grammar-literal-in-cond",
            "if is-some (grammar-parse (grammar do token a { 'a' } end) \"a\" \"a\") do 1 else 2 end\n",
            1,
        ),
        (
            "if-grammar-literal-via-lambda-in-cond",
            "run = f -> is-some (grammar-parse (f 0) \"a\" \"a\")\nif run (x -> grammar do token a { 'a' } end) do 1 else 2 end\n",
            1,
        ),
        (
            "match-grammar-fn-and-arms",
            "grammar = n -> n\nmatch grammar do 1 end do | 1 -> 10 | _ -> 20 end\n",
            10,
        ),
        (
            "match-grammar-literal-scrutinee",
            "match (grammar do token a { 'a' } end) do | _ -> 10 end\n",
            10,
        ),
        (
            "else-if-if-grammar-var-nested",
            "grammar = true\nif false do 1 else if if grammar do true else false end do 42 else 99 end\n",
            42,
        ),
    ];
    for &(label, src, expected) in r6_grammar_eval {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let val2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }

    // Also verify the exact literal `if grammar do 1 end + do 5 end` balances,
    // lexes, reads, formats idempotently, and parses `if grammar do 1 end` as
    // the LHS of `+` (reporting the branch-type mismatch on `if`, not a parse
    // error).
    let lit_if_gram_plus_do = "grammar = true\nif grammar do 1 end + do 5 end\n";
    assert!(is_balanced_input(lit_if_gram_plus_do));
    check_lex(Source::named(lit_if_gram_plus_do, "lit_if_gram_plus_do"))
        .expect("lit_if_gram_plus_do lex");
    check_read(Source::named(lit_if_gram_plus_do, "lit_if_gram_plus_do"))
        .expect("lit_if_gram_plus_do read");
    let lit_fmt1 = format_source(lit_if_gram_plus_do).expect("lit_if_gram_plus_do fmt1");
    assert_eq!(
        format_source(&lit_fmt1).expect("lit_if_gram_plus_do fmt2"),
        lit_fmt1
    );
    let err = host
        .check_str(lit_if_gram_plus_do)
        .expect_err("branchless `if grammar do 1 end` returns Int vs ()");
    assert!(
        err.to_string().contains("Type mismatch"),
        "expected type mismatch (confirming clean parse), got: {err}"
    );

    // R6-A-HIGH-3: `else if` balance, lex, read, and format checks for nested
    // `if` / `grammar` headers.
    for &(label, src, unbalanced) in &[
        (
            "else-if-if-grammar-body-do-true",
            "if false do 1 else if if grammar do a = /a/ end do true end do 42 else 99 end\n",
            "if false do 1 else if if grammar do a = /a/ end do true end do 42 else 99",
        ),
        (
            "else-if-grammar-plus-if-grammar",
            "if false do 1 else if grammar do a = /a/ end + if grammar do 2 end do 3 end\n",
            "if false do 1 else if grammar do a = /a/ end + if grammar do 2 end do 3",
        ),
        (
            "else-if-if-grammar-2-do-3",
            "if false do 1 else if if grammar do 2 end do 3 end\n",
            "if false do 1 else if if grammar do 2 end do 3",
        ),
    ] {
        assert!(is_balanced_input(src), "{label}: balanced check failed");
        assert!(
            !is_balanced_input(unbalanced),
            "{label}: unbalanced prefix must not report balanced"
        );
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
    }

    // 2. R6-B-HIGH-1: multi-frame tentative cascade and mixed-kind shielding
    //    across all 4 owner-stack engines (eval, balance, format, macro quote).
    let r6_cascade_eval: &[(&str, &str, i64)] = &[
        (
            "match-match-cond-plus-match-cond",
            "cond = 1\nmatch match cond do | 1 -> 1 | _ -> 0 end + match cond do | 1 -> 1 | _ -> 0 end do | 2 -> 10 | _ -> 20 end\n",
            10,
        ),
        (
            "else-if-match-match-cond-plus-match-cond",
            "cond = 1\nif false do 0 else if match match cond do | 1 -> 1 | _ -> 0 end + match cond do | 1 -> 1 | _ -> 0 end do | 2 -> true | _ -> false end do 10 else 20 end\n",
            10,
        ),
        (
            "when-pipe-match-cond-plus-match-cond",
            "cond = 1\nwhen-pipe match cond do | 1 -> 1 | _ -> 0 end + match cond do | 1 -> 1 | _ -> 0 end do | true -> (x -> x + 10) end\n",
            12,
        ),
        (
            "match-if-when-pipe-cond-eq-match-cond",
            "cond = true\nmatch if when-pipe cond do | true -> (b -> b) end == match cond do | true -> true | false -> false end do true else false end do | true -> 10 | false -> 20 end\n",
            10,
        ),
        (
            "else-if-match-if-when-pipe-cond-eq-match-cond",
            "cond = true\nif false do 0 else if match if when-pipe cond do | true -> (b -> b) end == match cond do | true -> true | false -> false end do true else false end do | true -> true | false -> false end do 10 else 20 end\n",
            10,
        ),
        (
            "mixed-kind-shielding-if-blocks-match",
            "cond = true\nmatch if when-pipe cond do | true -> 1 | else -> 0 end + match cond do | true -> 1 | false -> 0 end do | true -> (x -> x) end == 2 do true else false end do | true -> 10 | false -> 20 end\n",
            10,
        ),
    ];
    for &(label, src, expected) in r6_cascade_eval {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let val2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    let r6_cascade_macro = r#"
macro m-r6-h1 = [v, b] -> quote do
    cond = $v
    a = match match cond do | 1 -> 1 | _ -> 0 end + match cond do | 1 -> 1 | _ -> 0 end do | 2 -> 10 | _ -> 20 end
    w = when-pipe match cond do | 1 -> 1 | _ -> 0 end + match cond do | 1 -> 1 | _ -> 0 end do | true -> (x -> x + 10) end
    do
        cond = $b
        m = match if when-pipe cond do | true -> (z -> z) end == match cond do | true -> true | false -> false end do true else false end do | true -> 30 | false -> 40 end
        a + w + m
    end
end
m-r6-h1 1 true
"#;
    let r6_h1_macro_val: i64 = host
        .eval_str_as(r6_cascade_macro)
        .expect("R6-B-HIGH-1 macro cascade eval");
    assert_eq!(r6_h1_macro_val, 10 + 12 + 30);

    // 3. R6-B-HIGH-2 & R5-B-HIGH-3: no over-truncation on `->` or `Require` `,`,
    //    while preserving `Optional`/`Disallow` `,` truncation.
    let r6_trunc_cases: &[(&str, &str, i64)] = &[
        (
            "match-cond-comma-tuple-scrutinee",
            "match cond do | true -> 1 | else -> 2 end, 2 do | (1, 2) -> 10 | _ -> 20 end\n",
            10,
        ),
        (
            "match-cond-pipe-lambda-scrutinee",
            "match cond do | true -> 1 | else -> 2 end |> x -> x + 1 do | 2 -> 10 | _ -> 20 end\n",
            10,
        ),
        (
            "when-pipe-cond-pipe-lambda-scrutinee",
            "when-pipe cond do | true -> 1 | else -> 2 end |> x -> x + 1 do | true -> (n -> n + 10) end\n",
            12,
        ),
        (
            "r5-b-h3-some-pipe-cond-var-comma-block",
            "record R6Box = { a :: Int }\nf = v -> v\ncond = Some (R6Box { a = 5 })\np = (some-pipe cond do | R6Box { a } -> Some a end, f do 2 end)\nmatch p do | (Some x, y) -> x + y | _ -> 0 end\n",
            7,
        ),
        (
            "r5-b-h3-match-cond-var-comma-cond-form",
            "cond = true\np = (match cond do | true -> 1 | false -> 2 end, cond do | true -> 10 | else -> 20 end)\nmatch p do | (a, b) -> a + b end\n",
            11,
        ),
    ];
    for &(label, src, expected) in r6_trunc_cases {
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(f1, f2, "{label}: non-idempotent:\n{f1}");
        let val2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    }
    let r6_trunc_macro = r#"
record R6B2 = { a :: Int }
macro m-r6-h2 = [c] -> quote do
    r1 = match cond do | true -> 1 | else -> 2 end, 2 do | (1, 2) -> 10 | _ -> 20 end
    r2 = match cond do | true -> 1 | else -> 2 end |> x -> x + 1 do | 2 -> 30 | _ -> 40 end
    f = v -> v
    cond = $c
    p = (some-pipe cond do | R6B2 { a } -> Some a end, f do 2 end)
    r3 = match p do | (Some v, w) -> v + w | _ -> 0 end
    r1 + r2 + r3
end
m-r6-h2 (Some (R6B2 { a = 5 }))
"#;
    let r6_h2_macro_val: i64 = host
        .eval_str_as(r6_trunc_macro)
        .expect("R6-B-HIGH-2 macro quote eval");
    assert_eq!(r6_h2_macro_val, 10 + 30 + 7);

    // 4. R6-B-HIGH-3: `collect_seq_pattern_ranges` uniform `scan_lambda_pat_ranges`
    //    across piped lambdas, chained lambdas in `if-let` RHS, and `else` lambdas
    //    before `first_cb_kw`.
    let r6_h3_macro = r#"
record R6Target = { target :: Int }

macro m-r6-h3 = [flag, box_val] -> quote do
    a = $box_val |> R6Target { target } -> target + 1
    b = do
        $box_val |> R6Target { target } -> target + 2
    end
    c = if-let f = Some (x -> y -> x + y) do f 3 4 else 0 end
    d = (if $flag do x -> x + 10 else y -> if-let z = Some y do z + 20 else 0 end end) 5
    a + b + c + d
end

target = 999
x = 888
y = 777
z = 666
res = m-r6-h3 false (R6Target { target = 10 })
[res, target, x, y, z]
"#;
    let r6_h3_val: Vec<i64> = host
        .eval_str_as(r6_h3_macro)
        .expect("R6-B-HIGH-3 lambda hygiene eval");
    assert_eq!(r6_h3_val, vec![11 + 12 + 7 + 25, 999, 888, 777, 666]);

    // 5. R6-B-MED-1: `has_eq_before_arrow_or_block`, `Block` clearing `in_type_ann`,
    //    `extract_line_binding_shadows` for `if-let x = x + 1` and
    //    `if-let x = do x + 1 end`, and `Session::needs_signature_continuation`.
    let r6_m1_src = r#"
macro m = [v] -> quote do 999 end

direct-arm = do
    if-let = n -> n + 10
    match 2 do
        | 1 -> if-let 5 | 2 -> 20
        | _ -> 0
    end
end

block-ann = match 2 do
    | 1 -> if (1 :: Int) == 1 do 10 else 11 end | 2 -> 20
    | _ -> 0
end

fn-eq-plain = do
    if-let = 0
    do
        if-let m = m + 1
        if-let 41
    end
end

fn-eq-block = do
    if-let = 0
    do
        if-let m = do m + 1 end
        if-let 41
    end
end

macro m-r6-m1 = [v] -> quote do
    if-let = n -> n + 10
    match $v do
        | 1 -> if-let 5 | 2 -> 30
        | _ -> 0
    end
end

[direct-arm, block-ann, fn-eq-plain, fn-eq-block, m-r6-m1 2]
"#;
    let r6_m1_val: Vec<i64> = host
        .eval_str_as(r6_m1_src)
        .expect("R6-B-MED-1 eval");
    assert_eq!(r6_m1_val, vec![20, 20, 42, 42, 30]);

    let sess = Session::new();
    assert!(
        !sess.needs_signature_continuation(
            "f :: multi | 0 -> if-let Some 1 | Some 2 = x do 10 else 20 end"
        ),
        "R6-B-MED-1 session continuation must not split inside if-let or-pattern"
    );
    assert!(
        !sess.needs_signature_continuation("f :: multi | 0 -> if-let x | 1 -> 2"),
        "R6-B-MED-1 session continuation must split shadowed if-let call without eq"
    );

    // 6. R6-B-MED-2: semantic line-start `;` after multi-line `#_ (...)` discard.
    let r6_m2_src = "f 0 = 1 #_ (\n    ignored\n)\n;\nf 1 = 2\nf 1\n";
    let r6_m2_v1: i64 = host.eval_str_as(r6_m2_src).expect("R6-B-MED-2 orig eval");
    assert_eq!(r6_m2_v1, 2);
    let r6_m2_f1 = format_source(r6_m2_src).expect("R6-B-MED-2 fmt1");
    let r6_m2_f2 = format_source(&r6_m2_f1).expect("R6-B-MED-2 fmt2");
    assert_eq!(r6_m2_f1, r6_m2_f2, "R6-B-MED-2 non-idempotent:\n{r6_m2_f1}");
    assert!(
        r6_m2_f1.contains(");"),
        "R6-B-MED-2 must preserve semantic semicolon after discarded group:\n{r6_m2_f1}"
    );
    let r6_m2_v2: i64 = host
        .eval_str_as(&r6_m2_f1)
        .unwrap_or_else(|e| panic!("R6-B-MED-2 post-fmt eval failed:\n{r6_m2_f1}\nerr: {e}"));
    assert_eq!(r6_m2_v2, 2);

    // 7. R6-A-LOW-1: `#_ (1)` before `f :: multi` and before recited `f | 0 -> 1`.
    let r6_l1_a = format_source("#_ (1) f :: multi\n| 0 -> 1\n").expect("R6-A-LOW-1a fmt");
    assert_eq!(r6_l1_a, "#_(1) f :: multi\n    | 0 -> 1\n");
    assert_eq!(format_source(&r6_l1_a).expect("R6-A-LOW-1a fmt2"), r6_l1_a);

    let r6_l1_b = format_source("f :: multi\n#_ (1) f | 0 -> 1\n").expect("R6-A-LOW-1b fmt");
    assert_eq!(r6_l1_b, "f :: multi\n    #_(1) | 0 -> 1\n");
    assert_eq!(format_source(&r6_l1_b).expect("R6-A-LOW-1b fmt2"), r6_l1_b);

    // 8. R6-A-LOW-2: standalone `,` in `step_src_discard_base` and Unicode whitespace
    //    after `-`/`+`/`..` in raw source discard scanning.
    for &(label, src, expected) in &[
        (
            "discard-op-before-comma",
            "if false do 1 else if [1, #_ +, 2] == [1, 2] do 2 else 3 end\n",
            2,
        ),
        (
            "discard-minus-unicode-nbsp-before-do",
            "if false do 1 else if true #_ -\u{00A0}do 2 else 3 end\n",
            2,
        ),
    ] {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
    }
}

#[test]
fn wave13b15_audit_r6_linear_perf_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let host = Host::new();

    // R6-A-HIGH-1 & R6-A-HIGH-3: 5,000x `if if grammar do a = /a/ end do true end do 1 end`
    let mut nested_if_gram = String::new();
    for i in 0..5_000 {
        if i > 0 {
            nested_if_gram.push_str(" + ");
        }
        nested_if_gram.push_str("if if grammar do a = /a/ end do true end do 1 end");
    }
    nested_if_gram.push('\n');
    let t1 = std::time::Instant::now();
    assert!(is_balanced_input(&nested_if_gram));
    check_lex(Source::named(&nested_if_gram, "r6_a_h1_if_gram"))
        .expect("R6-A-HIGH-1 lex");
    check_read(Source::named(&nested_if_gram, "r6_a_h1_if_gram"))
        .expect("R6-A-HIGH-1 read");
    let _ = format_source(&nested_if_gram).expect("R6-A-HIGH-1 format");
    let _ = host.check_str(&nested_if_gram);
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-1 5k nested if-grammar took {:?}",
        t1.elapsed()
    );

    // R6-A-HIGH-2: M = 3,000 copies of `match cond do | _ -> 1 end + f do 1 end + ...`
    // ending with `+ match cond do | _ -> 1 end + match cond do | _ -> 1 end do | _ -> 2 end`.
    let mut match_chain = String::from("cond = 0\nf = x -> x\n");
    for _ in 0..3_000 {
        match_chain.push_str("match cond do | _ -> 1 end + f do 1 end + ");
    }
    match_chain.push_str("match cond do | _ -> 1 end + match cond do | _ -> 1 end do | _ -> 2 end\n");
    let t2 = std::time::Instant::now();
    let _ = host.check_str(&match_chain);
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-2 3k match-cond chain took {:?}",
        t2.elapsed()
    );

    // R6-A-HIGH-4: M = 2,000 sequential `f :: Int -> Int\n#_ do ... end\n;\nf x = x`
    // plus 100-deep nested `f :: Int -> Int\n#_ do ... end\n;\nf x = x` around 2,000 lines.
    let mut seq_semi = String::new();
    for _ in 0..2_000 {
        seq_semi.push_str("f :: Int -> Int\n#_ do\n    1\nend\n;\nf x = x\n");
    }
    let t4a = std::time::Instant::now();
    let f4a = format_source(&seq_semi).expect("R6-A-HIGH-4 format 2k sequential semi");
    assert!(
        t4a.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-4 2k sequential semi format took {:?}",
        t4a.elapsed()
    );
    assert!(!f4a.is_empty());

    let mut nested_semi = String::new();
    for _ in 0..100 {
        nested_semi.push_str("f :: Int -> Int\n#_ do\n");
    }
    for _ in 0..2_000 {
        nested_semi.push_str("x = 1\n");
    }
    for _ in 0..100 {
        nested_semi.push_str("end\n;\nf x = x\n");
    }
    let t4b = std::time::Instant::now();
    let f4b = format_source(&nested_semi).expect("R6-A-HIGH-4 format nested semi");
    assert!(
        t4b.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-4 nested semi format took {:?}",
        t4b.elapsed()
    );
    assert!(!f4b.is_empty());

    // R6-A-HIGH-5: 5,000x `defer when ` and 5,000x `1 mod when ` in `is_lambda_or_eq_lhs`.
    let mut defer_when = String::new();
    for _ in 0..5_000 {
        defer_when.push_str("defer when ");
    }
    defer_when.push_str("1\n");
    let t5a = std::time::Instant::now();
    let _ = host.check_str(&defer_when);
    assert!(
        t5a.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-5 5k defer-when took {:?}",
        t5a.elapsed()
    );

    let mut mod_when = String::new();
    for _ in 0..5_000 {
        mod_when.push_str("1 mod when ");
    }
    mod_when.push_str("1\n");
    let t5b = std::time::Instant::now();
    let _ = host.check_str(&mod_when);
    assert!(
        t5b.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-5 5k mod-when took {:?}",
        t5b.elapsed()
    );

    // R6-A-HIGH-6: 3,000x `when grammar do a = /a/ end do 1 end` + 10k trailing tokens.
    let mut when_gram = String::new();
    for i in 0..3_000 {
        if i > 0 {
            when_gram.push_str(" + ");
        }
        when_gram.push_str("when grammar do a = /a/ end do 1 end");
    }
    for _ in 0..10_000 {
        when_gram.push_str(" + 1");
    }
    when_gram.push('\n');
    let t6 = std::time::Instant::now();
    let _ = host.check_str(&when_gram);
    assert!(
        t6.elapsed() < std::time::Duration::from_secs(5),
        "R6-A-HIGH-6 3k when-grammar + 10k trailing tokens took {:?}",
        t6.elapsed()
    );
}

#[test]
fn wave13b15_audit_r7_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let mut host = Host::new();

    // Helper verifying lex, read, balance, idempotent format, inspect, and eval.
    let assert_all_frontends_i64 = |host: &mut Host, label: &str, src: &str, expected: i64| {
        assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let analysis = analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        let val: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
        assert_eq!(val, expected, "{label}: eval mismatch");
        let f1 = format_source(src)
            .unwrap_or_else(|e| panic!("{label}: format1 failed: {e}"));
        let f2 = format_source(&f1)
            .unwrap_or_else(|e| panic!("{label}: format2 failed:\n{f1}\nerr: {e}"));
        assert_eq!(f1, f2, "{label}: format not idempotent:\n{f1}");
        let val2: i64 = host
            .eval_str_as(&f1)
            .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
        assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
    };

    // 1. R7-B-HIGH-1 (Repro 1a & 1b) & R7-A-MED-1: ineligible grammar bodies
    //    (containing top-level `else` or barless `->` arms) must cancel top
    //    `GrammarHeader` and pop enclosing owners directly instead of becoming
    //    tentative across lexer, reader, formatter, balancer, and inspect.
    assert_all_frontends_i64(
        &mut host,
        "R7-A-MED-1_else_in_inner_if_grammar",
        "a = false\ngrammar = true\nf = x -> x\nmut hit = 0\nok = if a do hit := 1 else if if grammar do true else false end do hit := 3 end == () and f do true end\nif ok do hit + 4 else 0 end\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-A-MED-1_else_in_inner_if_grammar_with_else",
        "a = false\ngrammar = true\nf = x -> x\nif a do 1 else if if grammar do true else false end do 3 else 0 end + f do 4 end\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-1a_barless_arrow_after_else_if_grammar",
        "a = false\ngrammar = true\nf = b -> n -> n + b\napply40 = v :: (Int -> Int) | () -> match v do | () -> 0 | g -> g 40 end\nif a do x -> x else if grammar do x -> x + 1 end :: (Int -> Int) | () |> apply40 |> f do 2 end\n",
        43,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-1b_barless_arrow_in_inner_match_grammar",
        "a = false\ngrammar = 1\nf = x -> x\nmut hit = 0\nok = if a do hit := 1 else if match grammar do 1 -> true; _ -> false end do hit := 3 end == () and f do true end\nif ok do hit + 4 else 0 end\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-1b_follow_do_ineligible_grammar_in_when_pipe",
        "a = false\ngrammar = 1\nf = x -> x\nmut hit = 0\nok = if a do hit := 1 else if when-pipe grammar do true -> (n -> n + 1) end == 2 do hit := 3 end == () and f do true end\nif ok do hit + 4 else 0 end\n",
        7,
    );

    // 2. R7-B-HIGH-4: non-Label literals (`1`, `true`, `false`, `"s"`, `:k`,
    //    `/r/`, `%`) cancel speculative `grammar` headers inside nested `else if`.
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-4_grammar_int_lit_in_else_if",
        "a = false\ngrammar = n -> n == 1\nf = x -> x\nmut hit = 0\nok = if a do hit := 1 else if grammar 1 do hit := 3 end == () and f do true end\nif ok do hit + 4 else 0 end\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-4_grammar_bool_lit_in_else_if",
        "a = false\ngrammar = b -> b\nf = x -> x\nmut hit = 0\nok = if a do hit := 1 else if grammar true do hit := 3 end == () and f do true end\nif ok do hit + 4 else 0 end\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-4_grammar_nested_else_if_unit",
        "a = false\ngrammar = _ -> true\nf = x -> x\nif a do () else if grammar 1 do () end\nif a do () else if grammar true do () end\n1\n",
        1,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-4_grammar_other_lits_in_else_if",
        "a = false\ngrammar = _ -> true\nf = x -> x\nr1 = if a do 0 else if grammar \"s\" do 1 else 0 end + f do 2 end\nr2 = if a do 0 else if grammar :k do 3 else 0 end + f do 4 end\nr3 = if a do 0 else if grammar false do 5 else 0 end + f do 6 end\nr1 + r2 + r3\n",
        21,
    );

    // 3. R7-B-HIGH-2: `,` finalizes tentative `Disallow` / `Optional` owners in
    //    `find_owner_block`.
    {
        let src_2a = "grammar = true\nf = x -> x\n(if grammar do () end, f do 99 end)\n";
        assert!(is_balanced_input(src_2a));
        let analysis = analyze_document(Source::named(src_2a, "R7-B-HIGH-2a"));
        assert!(analysis.diagnostics.is_empty(), "R7-B-HIGH-2a inspect diags: {:?}", analysis.diagnostics);
        let val: ((), i64) = host.eval_str_as(src_2a).expect("R7-B-HIGH-2a eval");
        assert_eq!(val, ((), 99));
        let f1 = format_source(src_2a).expect("R7-B-HIGH-2a fmt");
        assert_eq!(format_source(&f1).expect("R7-B-HIGH-2a fmt2"), f1);
        let val2: ((), i64) = host.eval_str_as(&f1).expect("R7-B-HIGH-2a post-fmt eval");
        assert_eq!(val2, ((), 99));
    }
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-2b_match_comma_if_grammar",
        "grammar = true\nf = x -> x\nmatch if grammar do () end, f do 99 end do\n    | ((), 99) -> 1\n    | _ -> 0\nend\n",
        1,
    );

    // 4. R7-A-HIGH-4: 3 chained tentative grammar owners under `if` must reserve
    //    the trailing block for `if` rather than returning None.
    assert_all_frontends_i64(
        &mut host,
        "R7-A-HIGH-4_chained_tentative_under_if",
        "grammar = true\nwrap = b -> if b do Some 1 else None end\ninc = x -> Some (x + 1)\nif some-pipe wrap grammar do inc end == Some 2 and if grammar do () end == () and if grammar do () end == () do 42 else 0 end\n",
        42,
    );

    // 5. R7-B-HIGH-3 (3a): `try_expand_inline_match_macro` resolves the exact
    //    enclosing `match` arms block instead of `last_block_idx`.
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-3a_match_inline_some_pipe_with_trailing_block",
        "grammar = true\nwrap = b -> if b do Some 1 else None end\ninc = x -> Some (x + 1)\nf = x -> x\nmatch some-pipe wrap grammar do inc end do\n    | Some 2 -> 10\n    | _ -> 0\nend + f do 5 end\n",
        15,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-3a_match_inline_when_pipe_bar_and_trailing_block",
        "inc = x -> x + 1\nf = x -> x\nmatch when-pipe 1 do\n    | true -> inc\nend do\n    | 2 -> 10\n    | _ -> 0\nend + f do 5 end\n",
        15,
    );

    // 6. R7-B-HIGH-5 (5a & 5b): hygiene `scan_lambda_pat_ranges` resets on
    //    `and` / `or` and leading control keywords (`if`, `match`, `when-pipe`,
    //    `some-pipe`, `defer`, `raise`, `warn`).
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-5a_hygiene_match_warn_defer_raise_leading_lambda",
        "macro mk_match_lam = [v] -> quote do\n    match x -> x + $v do\n        | f -> f 10\n    end\nend\nmacro mk_warn_lam = [v] -> quote do\n    handle do\n        warn x -> x + $v\n        0\n    end with do\n        | warn _ -> 20\n    end\nend\nmacro mk_defer_lam = [v] -> quote do\n    do\n        defer x -> do _ = x + $v; () end\n        10\n    end\nend\nmacro mk_raise_lam = [v] -> quote do\n    handle do\n        raise x -> x + $v\n    end with do\n        | raise _ -> 100\n    end\nend\nx = 999\n(mk_match_lam x) + (mk_warn_lam x) + (mk_defer_lam x) + (mk_raise_lam x)\n",
        1139,
    );
    assert_all_frontends_i64(
        &mut host,
        "R7-B-HIGH-5b_hygiene_and_or_before_arrow",
        "t_flag = true\nf_flag = false\nmacro mk_and_or = [v] -> quote do\n    a = when-pipe 10 do\n        t_flag and true -> x -> x + $v\n    end\n    b = when-pipe 20 do\n        f_flag or true -> x -> x + $v\n    end\n    a + b\nend\nx = 100\nmk_and_or x\n",
        230,
    );

    // 7. R7-B-MED-1: `split_raw_arm_ranges` handles cross-line stacked
    //    or-patterns following a typed arm body spliced through a macro.
    assert_all_frontends_i64(
        &mut host,
        "R7-B-MED-1_split_raw_arm_ranges_cross_line_or_after_type_ann",
        "type Side = | Left Int | Right Int\nmacro passthrough = [scrut, body] -> quote do\n    x = 100\n    match $scrut $body\nend\nres = passthrough (Some (Right 5)) do\n    | None -> 0 :: Int | String\n    | Some (Left x)\n    | Some (Right x) -> (x + 100) :: Int | String\nend\nif is-int res do res else 0 end\n",
        105,
    );

    // 8. R7-B-MED-2: `extract_line_binding_shadows` checks whether `if-let` /
    //    `when-match` are active before suppressing function-equation param
    //    shadowing on `if-let m = do m end` / `when-match m = do m end`.
    assert_all_frontends_i64(
        &mut host,
        "R7-B-MED-2_shadowed_if_let_and_when_match_fn_eq",
        "macro m = [.._] -> quote do 999 end\nif-let = 0\nwhen-match = 0\nr1 = do\n    if-let m = do m end\n    if-let 20\nend\nr2 = do\n    when-match m = do m end\n    when-match 22\nend\nr1 + r2\n",
        42,
    );
}

#[test]
fn wave13b15_audit_r7_linear_perf_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let host = Host::new();

    // R7-A-HIGH-1 Repro 1A: `a = false; grammar = true; if a do 1 else if grammar do 1 end + ... (3,000x) ... + 1 (10,000x)`
    // across Lexer, Reader, format_source, is_balanced_input, and inspect.
    let mut repro_1a = String::from("a = false\ngrammar = true\nif a do 1 else if grammar do 1 end");
    for _ in 0..3_000 {
        repro_1a.push_str(" + if grammar do 1 end");
    }
    for _ in 0..10_000 {
        repro_1a.push_str(" + 1");
    }
    repro_1a.push('\n');
    let t1a = std::time::Instant::now();
    assert!(is_balanced_input(&repro_1a));
    check_lex(Source::named(&repro_1a, "r7_a_h1_1a")).expect("R7-A-HIGH-1 1A lex");
    check_read(Source::named(&repro_1a, "r7_a_h1_1a")).expect("R7-A-HIGH-1 1A read");
    let _ = format_source(&repro_1a).expect("R7-A-HIGH-1 1A format");
    let analysis_1a = analyze_document(Source::named(&repro_1a, "r7_a_h1_1a"));
    let _ = analysis_1a.encode_semantic_tokens();
    assert!(
        t1a.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-1 Repro 1A took {:?}",
        t1a.elapsed()
    );

    // R7-A-HIGH-1 Repro 1B: `grammar = true; if grammar do 1 end + ... (3,000x) ... + 1 (10,000x)` in format_source.
    let mut repro_1b = String::from("grammar = true\nif grammar do 1 end");
    for _ in 0..3_000 {
        repro_1b.push_str(" + if grammar do 1 end");
    }
    for _ in 0..10_000 {
        repro_1b.push_str(" + 1");
    }
    repro_1b.push('\n');
    let t1b = std::time::Instant::now();
    let _ = format_source(&repro_1b).expect("R7-A-HIGH-1 1B format");
    assert!(
        t1b.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-1 Repro 1B took {:?}",
        t1b.elapsed()
    );

    // R7-A-HIGH-2 Repro 2A: 5,000x `if grammar do 1 end` + 10k-token block in Parser.
    let mut repro_2a = String::from("grammar = true\n");
    for i in 0..5_000 {
        if i > 0 {
            repro_2a.push_str(" + ");
        }
        repro_2a.push_str("if grammar do 1 end");
    }
    repro_2a.push_str(" + if grammar do 1");
    for _ in 0..10_000 {
        repro_2a.push_str(" + 1");
    }
    repro_2a.push_str(" end\n");
    let t2a = std::time::Instant::now();
    let _ = host.check_str(&repro_2a);
    assert!(
        t2a.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-2 Repro 2A took {:?}",
        t2a.elapsed()
    );

    // R7-A-HIGH-2 Repro 2B: 5,000x `match cond do | _ -> 1 end` + unsat `when-pipe` in Parser.
    let mut repro_2b = String::from("cond = 0\nmatch cond do | _ -> 1 end + when-pipe x");
    for _ in 0..5_000 {
        repro_2b.push_str(" + match cond do | _ -> 1 end");
    }
    repro_2b.push('\n');
    let t2b = std::time::Instant::now();
    let _ = host.check_str(&repro_2b);
    assert!(
        t2b.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-2 Repro 2B took {:?}",
        t2b.elapsed()
    );

    // R7-A-HIGH-3 Repro 3A: 5,000x `if-let x = grammar do 1 end` + 10k-token block in Expander.
    let mut repro_3a = String::from("grammar = Some 1\n");
    for i in 0..5_000 {
        if i > 0 {
            repro_3a.push_str(" + ");
        }
        repro_3a.push_str("if-let x = grammar do 1 end");
    }
    repro_3a.push_str(" + if-let x = grammar do 1");
    for _ in 0..10_000 {
        repro_3a.push_str(" + 1");
    }
    repro_3a.push_str(" end\n");
    let t3a = std::time::Instant::now();
    let _ = host.check_str(&repro_3a);
    assert!(
        t3a.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-3 Repro 3A took {:?}",
        t3a.elapsed()
    );

    // R7-A-HIGH-3 Repro 3B: unsat inner owner followed by 5,000x `when-pipe grammar do 1 end` in Expander.
    let mut repro_3b = String::from("grammar = Some 1\nwhen-pipe a + if b");
    for _ in 0..5_000 {
        repro_3b.push_str(" + when-pipe grammar do 1 end");
    }
    repro_3b.push('\n');
    let t3b = std::time::Instant::now();
    let _ = host.check_str(&repro_3b);
    assert!(
        t3b.elapsed() < std::time::Duration::from_secs(5),
        "R7-A-HIGH-3 Repro 3B took {:?}",
        t3b.elapsed()
    );
}

fn assert_all_frontends_i64(host: &mut Host, label: &str, src: &str, expected: i64) {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    assert!(is_balanced_input(src), "{label}: is_balanced_input failed");
    check_lex(Source::named(src, label))
        .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
    check_read(Source::named(src, label))
        .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
    let analysis = analyze_document(Source::named(src, label));
    let _ = analysis.encode_semantic_tokens();
    let val: i64 = host
        .eval_str_as(src)
        .unwrap_or_else(|e| panic!("{label}: eval failed: {e}"));
    assert_eq!(val, expected, "{label}: eval mismatch");
    let f1 = format_source(src).unwrap_or_else(|e| panic!("{label}: format1 failed: {e}"));
    let f2 = format_source(&f1)
        .unwrap_or_else(|e| panic!("{label}: format2 failed:\n{f1}\nerr: {e}"));
    assert_eq!(f1, f2, "{label}: format not idempotent:\n{f1}");
    let val2: i64 = host
        .eval_str_as(&f1)
        .unwrap_or_else(|e| panic!("{label}: post-fmt eval failed:\n{f1}\nerr: {e}"));
    assert_eq!(val2, expected, "{label}: post-fmt eval mismatch");
}

#[test]
fn wave13b15_audit_r8_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let mut host = Host::new();

    // 1. R8-A-HIGH-2 & R8-B-HIGH-1: Exact GrammarBodyTrack parity across
    //    Lexer, Reader, is_balanced_input, format_source, inspect, and eval.
    // R8-A-HIGH-2: `1\n| 2 -> true` (multiline bar continuation in barless arms).
    assert_all_frontends_i64(
        &mut host,
        "R8-A-HIGH-2_multiline_or_pattern_in_match_grammar",
        "a = false\ngrammar = 2\nf = x -> x\nif a do 0 else if match grammar do\n    1\n    | 2 -> true\n    _ -> false\nend do 40 else 0 end + f do 2 end\n",
        42,
    );
    // R8-B-HIGH-1a: `x ->\n x + 1` and `x -> x\n + 1` (multiline arrow continuations).
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-1a_arrow_newline_rhs_in_else_if_grammar",
        "a = false\ngrammar = true\napply40 = v :: (Int -> Int) | () -> match v do | () -> 0 | g -> g 40 end\nf = b -> n -> n + b\nif a do x -> x else if grammar do\n    x ->\n        x + 1\nend :: (Int -> Int) | () |> apply40 |> f do 1 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-1a_arrow_newline_plus_in_else_if_grammar",
        "a = false\ngrammar = true\napply40 = v :: (Int -> Int) | () -> match v do | () -> 0 | g -> g 40 end\nf = b -> n -> n + b\nif a do x -> x else if grammar do\n    x -> x\n        + 1\nend :: (Int -> Int) | () |> apply40 |> f do 1 end\n",
        42,
    );
    // R8-B-HIGH-1b: unspaced `x->true` in `match grammar do x->true end`.
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-1b_unspaced_arrow_in_match_grammar",
        "a = false\ngrammar = 1\nf = x -> x\nif a do 0 else if match grammar do x->true end do 40 else 0 end + f do 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-1b_unspaced_arrow_in_else_if_grammar",
        "a = false\ngrammar = true\napply40 = v :: (Int -> Int) | () -> match v do | () -> 0 | g -> g 40 end\nf = b -> n -> n + b\nif a do x -> x else if grammar do x->x + 1 end :: (Int -> Int) | () |> apply40 |> f do 1 end\n",
        42,
    );
    // R8-B-HIGH-1c: `x -> x\n :ok` (keyword literal on line 2 splits statement).
    {
        let src_kw_eval = "a = false\ngrammar = true\nres = if a do () :: Keyword | () else if grammar do\n    x -> x\n    :ok\nend :: Keyword | ()\nmatch res do | :ok -> 42 | _ -> 0 end\n";
        assert_all_frontends_i64(&mut host, "R8-B-HIGH-1c_keyword_line_eval", src_kw_eval, 42);

        // Frontends must agree that `do\n x -> x\n :ok\n end` IS eligible as a
        // grammar body when a following `do` appears on the `else if` header.
        let src_kw_parity = "a = false\ngrammar = true\nf = x -> x\nif a do 0 else if grammar do\n    x -> x\n    :ok\nend + f do 1 end\n";
        assert!(is_balanced_input(src_kw_parity), "R8-B-HIGH-1c parity balance");
        check_lex(Source::named(src_kw_parity, "R8-B-HIGH-1c_parity"))
            .expect("R8-B-HIGH-1c parity lex");
        check_read(Source::named(src_kw_parity, "R8-B-HIGH-1c_parity"))
            .expect("R8-B-HIGH-1c parity read");
        let f1 = format_source(src_kw_parity).expect("R8-B-HIGH-1c parity fmt1");
        let f2 = format_source(&f1).expect("R8-B-HIGH-1c parity fmt2");
        assert_eq!(f1, f2, "R8-B-HIGH-1c parity fmt idempotent");
        let analysis = analyze_document(Source::named(src_kw_parity, "R8-B-HIGH-1c_parity"));
        let _ = analysis.encode_semantic_tokens();
    }

    // 2. R8-B-HIGH-3: non-bar block inside nested `match` with no enclosing
    //    `Disallow | Optional` owner must not finalize inner tentative `Require`.
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-3_nested_match_cond_with_non_bar_call_block",
        "f = x -> x\nmatch 1 == match cond do | true -> 2 | else -> 0 end == f do 3 end do\n    | false -> 1\n    | _ -> 0\nend do\n    | true -> 42\n    | _ -> 0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-3_nested_match_single_arm_cond_with_non_bar_call_block",
        "f = x -> x :: Int | ()\nmatch 1 == match cond do | true -> 2 end :: Int | () == f do 3 end do\n    | false -> 1\n    | _ -> 0\nend do\n    | true -> 42\n    | _ -> 0\nend\n",
        42,
    );

    // 3. R8-A-HIGH-4: `,` finalizes inner tentative `Require` frames while
    //    preserving bare-tuple `match cond do ... end, 2 do ... end`.
    {
        let src_comma = "grammar = true\ncond = 1\nf = x -> x\n(if grammar do () end == match cond do | _ -> () end, f do 99 end)\n";
        assert!(is_balanced_input(src_comma), "R8-A-HIGH-4 balance");
        let analysis = analyze_document(Source::named(src_comma, "R8-A-HIGH-4"));
        assert!(
            analysis.diagnostics.is_empty(),
            "R8-A-HIGH-4 inspect diags: {:?}",
            analysis.diagnostics
        );
        let val: (bool, i64) = host.eval_str_as(src_comma).expect("R8-A-HIGH-4 eval");
        assert_eq!(val, (true, 99));
        let f1 = format_source(src_comma).expect("R8-A-HIGH-4 fmt1");
        let f2 = format_source(&f1).expect("R8-A-HIGH-4 fmt2");
        assert_eq!(f1, f2, "R8-A-HIGH-4 fmt idempotent");
        let val2: (bool, i64) = host.eval_str_as(&f1).expect("R8-A-HIGH-4 post-fmt eval");
        assert_eq!(val2, (true, 99));
    }
    assert_all_frontends_i64(
        &mut host,
        "R8-A-HIGH-4_bare_tuple_match_cond_intact",
        "res = match cond do | true -> 1 | else -> 2 end, 2 do\n    | (1, 2) -> :ok\n    | _ -> :bad\nend\nif res == :ok do 42 else 0 end\n",
        42,
    );

    // 4. R8-A-MED-1 & R8-B-LOW-1: unmatched `with` suppresses cross-kind
    //    `owner_block_cache` pollution in `find_owner_block`.
    assert_all_frontends_i64(
        &mut host,
        "R8-A-MED-1_unmatched_with_in_if_before_match_cond",
        "grammar = true\ncond = true\nres = handle if grammar do () end == match cond do | true -> () | _ -> () end with do\n    | raise _ -> false\nend\nif res do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-LOW-1_match_broke_at_with_before_if_grammar",
        "grammar = true\ncond = true\nres = handle match cond do | true -> () | _ -> () end == if grammar do () end with do\n    | raise _ -> false\nend\nif res do 42 else 0 end\n",
        42,
    );

    // 5. R17-B-HIGH-2 (supersedes R8-A-HIGH-6): under unified outermost-greedy
    //    `find_owner_block` / `find_block_terminated_end` semantics, advancing
    //    `outer_tentative` to `prev_second` on `cnt > 1` gives `B3` to the outer
    //    unparenthesized `when-match`/`when-pipe` (matching Parser and Formatter),
    //    while parenthesizing `(some-pipe ...)` bounds `some-pipe` to `B1`.
    assert_all_frontends_i64(
        &mut host,
        "R8-A-HIGH-6_some_pipe_grammar_and_inner_if_grammar_with_body",
        "grammar = Some 1\ninc = x -> Some (x + 1)\nok = _ -> _ -> true\nif (some-pipe grammar do inc end) == Some 2 and if ok grammar do 1 end do () end == () do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-A-HIGH-6_wrap_grammar_and_inner_if_grammar_with_body",
        "grammar = true\nwrap = b -> if b do Some 1 else None end\ninc = x -> Some (x + 1)\nok = _ -> _ -> true\nif (some-pipe wrap grammar do inc end) == Some 2 and if ok grammar do 1 end do () end == () do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R17-B-HIGH-2_unparenthesized_if_let_grammar_and_inner_if_grammar_cnt_gt_one",
        "grammar Base do rule top { 'a' } end\ngrammar = true\nif if-let x = grammar do ..Base end |> _ -> if grammar do () end |> Some do () end == () do 42 else 0 end\n",
        42,
    );

    // 6. R8-B-HIGH-2: `scan_lambda_pat_ranges` preserves guarded unbarred match
    //    arm patterns across `and`/`or`/`|>` and resets on non-pattern binary ops.
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-2a_guarded_unbarred_match_arm_with_and",
        "ok = true\nmacro mk_guarded = [v, body] -> quote do\n    match $v do\n        x if x > 0 and ok -> $body\n        _ -> 0\n    end\nend\nx = 42\nmk_guarded 10 x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-2b_binary_op_prefixed_if_match_lambda",
        "macro mk_binop_if = [body, check] -> quote do\n    1 + if match x -> $body do | f -> $check f end do 10 else 20 end\nend\nx = 5\ncheck = f -> (f 99) == 5\nmk_binop_if x check\n",
        11,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-2b_var_binary_op_prefixed_if_match_lambda",
        "macro mk_base_binop_if = [body, check] -> quote do\n    base + if match x -> $body do | f -> $check f end do 10 else 20 end\nend\nbase = 32\nx = 5\ncheck = f -> (f 99) == 5\nmk_base_binop_if x check\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R8-B-HIGH-2b_var_binary_op_prefixed_match_lambda",
        "macro mk_base_binop_match = [body] -> quote do\n    base + match x -> $body do | f -> f 99 end\nend\nbase = 37\nx = 5\nmk_base_binop_match x\n",
        42,
    );

    // 7. R8-A-HIGH-1 soundness: `follow_hard_false` must never mis-cache across
    //    enclosing `Require` owners or soft stops.
    assert_all_frontends_i64(
        &mut host,
        "R8-A-HIGH-1_hard_false_soundness_with_enclosing_match",
        "a = false\ngrammar = true\nf = x -> x\nif a do 0 else if match 1 do | 1 -> if grammar do 10 else 0 end | _ -> 0 end + if grammar do 30 else 0 end == 40 do 40 else 0 end + f do 2 end\n",
        42,
    );
    {
        // Enclosing `match` (`Require` unsat) followed by `if grammar do 0 end`
        // + `do | _ -> 1 end` + `if grammar do 2 end do 3 end`: the outer
        // FollowDo reaching EOF must NOT mark the checkpoint after `do | _ -> 1 end`
        // as hard-false for the inner `if grammar do 0 end`.
        let src_sound = "grammar = true\nmatch 0 do | 0 -> 1 | _ -> 0 end\nif grammar do 1 end + match 1 + match 2 + if grammar do 0 end do | _ -> 1 end + if grammar do 2 end do 3 end\n";
        let f1 = format_source(src_sound).expect("R8-A-HIGH-1 soundness fmt1");
        let f2 = format_source(&f1).expect("R8-A-HIGH-1 soundness fmt2");
        assert_eq!(f1, f2, "R8-A-HIGH-1 soundness fmt idempotent");
    }
}

#[test]
fn wave13b15_audit_r8_linear_perf_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let host = Host::new();

    // R8-A-HIGH-1 Repro A: `if x do 1 else if grammar do 1 end + if b + ... (3,000 copies)`
    // across Lexer, Reader, is_balanced_input, format_source, and inspect.
    let mut r8_h1_a = String::from("x = false\nb = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..3_000 {
        r8_h1_a.push_str(" + if b + if grammar do 1 end");
    }
    r8_h1_a.push('\n');
    let t1a = std::time::Instant::now();
    assert!(is_balanced_input(&r8_h1_a), "R8-A-HIGH-1 Repro A balance");
    check_lex(Source::named(&r8_h1_a, "r8_a_h1_a")).expect("R8-A-HIGH-1 Repro A lex");
    check_read(Source::named(&r8_h1_a, "r8_a_h1_a")).expect("R8-A-HIGH-1 Repro A read");
    let _ = format_source(&r8_h1_a).expect("R8-A-HIGH-1 Repro A format");
    let analysis_1a = analyze_document(Source::named(&r8_h1_a, "r8_a_h1_a"));
    let _ = analysis_1a.encode_semantic_tokens();
    assert!(
        t1a.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-1 Repro A took {:?}",
        t1a.elapsed()
    );

    // R8-A-HIGH-1 Repro B: `if grammar do 1 end + if b + ... (3,000x) + 1 (10,000x)` in format_source.
    let mut r8_h1_b = String::from("b = false\ngrammar = true\nif grammar do 1 end");
    for _ in 0..3_000 {
        r8_h1_b.push_str(" + if b + if grammar do 1 end");
    }
    for _ in 0..10_000 {
        r8_h1_b.push_str(" + 1");
    }
    r8_h1_b.push('\n');
    let t1b = std::time::Instant::now();
    let _ = format_source(&r8_h1_b).expect("R8-A-HIGH-1 Repro B format");
    assert!(
        t1b.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-1 Repro B took {:?}",
        t1b.elapsed()
    );

    // R8-A-HIGH-3 Repro A1: 5,000x `match cond do | _ -> 1 end + f do 1 end` + `match 0 do | _ -> 1 end`.
    let mut r8_h3_a1 = String::from("f = x -> x\n");
    for i in 0..5_000 {
        if i > 0 {
            r8_h3_a1.push_str(" + ");
        }
        r8_h3_a1.push_str("match cond do | _ -> 1 end + f do 1 end");
    }
    r8_h3_a1.push_str(" + match 0 do | _ -> 1 end\n");
    let t3a1 = std::time::Instant::now();
    let _ = host.check_str(&r8_h3_a1);
    assert!(
        t3a1.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-3 Repro A1 took {:?}",
        t3a1.elapsed()
    );

    // R8-A-HIGH-3 Repro A2: 5,000x `match cond do | _ -> 1 end + f do x -> x end` + `match 0 do | _ -> 1 end`.
    let mut r8_h3_a2 = String::from("f = x -> x\n");
    for i in 0..5_000 {
        if i > 0 {
            r8_h3_a2.push_str(" + ");
        }
        r8_h3_a2.push_str("match cond do | _ -> 1 end + f do x -> x end");
    }
    r8_h3_a2.push_str(" + match 0 do | _ -> 1 end\n");
    let t3a2 = std::time::Instant::now();
    let _ = host.check_str(&r8_h3_a2);
    assert!(
        t3a2.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-3 Repro A2 took {:?}",
        t3a2.elapsed()
    );

    // R8-A-HIGH-3 Repro B: nested `if ok grammar do 1 end ...` across `cur.subslice`.
    let mut r8_h3_b = String::from("grammar = 0\nok = _ -> _ -> true\n");
    let depth = 1_500;
    for i in 0..depth {
        if i > 0 {
            r8_h3_b.push_str(" and ");
        }
        r8_h3_b.push_str("if ok grammar do 1 end");
    }
    for _ in 0..depth {
        r8_h3_b.push_str(" do true else false end");
    }
    r8_h3_b.push('\n');
    let t3b = std::time::Instant::now();
    let _ = host.check_str(&r8_h3_b);
    assert!(
        t3b.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-3 Repro B took {:?}",
        t3b.elapsed()
    );

    // R8-A-HIGH-4 comma tuple linear perf: 3,000x `(match cond do | _ -> 1 end, ...)`.
    let mut r8_h4_perf = String::from("(");
    for i in 0..3_000 {
        if i > 0 {
            r8_h4_perf.push_str(", ");
        }
        r8_h4_perf.push_str("match cond do | _ -> 1 end");
    }
    r8_h4_perf.push_str(")\n");
    let t4 = std::time::Instant::now();
    let _ = host.check_str(&r8_h4_perf);
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-4 comma-tuple perf took {:?}",
        t4.elapsed()
    );

    // R8-A-HIGH-5: `(if when-pipe grammar do 1 end + ... (3,000x), 2)`.
    let mut r8_h5 = String::from("grammar = 1\n(");
    for i in 0..3_000 {
        if i > 0 {
            r8_h5.push_str(" + ");
        }
        r8_h5.push_str("if when-pipe grammar do 1 end");
    }
    r8_h5.push_str(", 2)\n");
    let t5 = std::time::Instant::now();
    let _ = host.check_str(&r8_h5);
    assert!(
        t5.elapsed() < std::time::Duration::from_secs(5),
        "R8-A-HIGH-5 3k comma-stopped when-pipe grammar took {:?}",
        t5.elapsed()
    );
}

#[test]
fn wave13b15_audit_r9_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let mut host = Host::new();

    // 1. R9-A-HIGH-1 / R9-B-HIGH-1: buried `BindBeforeEq` must not hit a
    //    `follow_hard_false` entry recorded when `=` appeared in the suffix.
    {
        let buried_src = "if x do 1 else if grammar do 1 end + if-let a + match cond do | 1 -> 2 end + if x do 1 else if grammar do 1 end do | 1 -> 2 end + if d + if e = 1 do 2 end do 3 end\n";
        assert!(is_balanced_input(buried_src), "R9-A-HIGH-1 buried BindBeforeEq balance");
        check_lex(Source::named(buried_src, "r9_buried_bind")).expect("R9-A-HIGH-1 lex");
        check_read(Source::named(buried_src, "r9_buried_bind")).expect("R9-A-HIGH-1 read");
        let f1 = format_source(buried_src).expect("R9-A-HIGH-1 fmt1");
        let f2 = format_source(&f1).expect("R9-A-HIGH-1 fmt2");
        assert_eq!(f1, f2, "R9-A-HIGH-1 fmt idempotent");
        let analysis = analyze_document(Source::named(buried_src, "r9_buried_bind"));
        let _ = analysis.encode_semantic_tokens();
    }

    // 2. R9-B-HIGH-2 & R9-A-MED-1 (part 1): newlines inside `#_ (...)` or `#_\n 1`
    //    must not split statements in `format.rs` (`RawGroupEntry::DoEnd` / `RawFollowFrame`).
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-2a_discard_newline_in_arrow_body",
        "a = false\ngrammar = true\nf = x -> x\napply41 = v :: (Int -> Int) | () -> match v do | () -> 0 | g -> g 41 end\ninc = b -> n -> n + b\nif a do x -> x else if grammar do\n    x -> f #_ (\n 99\n) x\nend :: (Int -> Int) | () |> apply41 |> inc do 1 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-2b_discard_newline_after_grammar_var_in_else_if",
        "f = _ -> _ -> true\ngrammar = 1\nif false do 0 else if f grammar do 1 end #_ (\n 99\n) do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-2b_discard_newline_after_grammar_var_in_if",
        "f = _ -> _ -> true\ngrammar = 1\nif f grammar do 1 end #_ (\n 99\n) do 42 else 0 end\n",
        42,
    );
    {
        for (label, literal_repro) in [
            (
                "R9-B-HIGH-2b_literal_if",
                "if f grammar do token top { 'a' } end #_ (\n 99\n) do 42 else 0 end\n",
            ),
            (
                "R9-B-HIGH-2b_literal_else_if",
                "if false do 0 else if f grammar do token top { 'a' } end #_ (\n 99\n) do 42 else 0 end\n",
            ),
        ] {
            assert!(is_balanced_input(literal_repro), "{label} balance");
            check_lex(Source::named(literal_repro, label)).expect("literal lex");
            check_read(Source::named(literal_repro, label)).expect("literal read");
            let f1 = format_source(literal_repro).expect("literal fmt1");
            let f2 = format_source(&f1).expect("literal fmt2");
            assert_eq!(f1, f2, "{label} fmt idempotent");
        }
    }
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-2c_discard_newline_before_atom_in_else_if",
        "f = _ -> _ -> true\ngrammar = 1\nif false do 0 else if f grammar do 1 end #_\n 99 do 42 else 0 end\n",
        42,
    );

    // 3. R9-A-MED-1 (part 2): `prev_is_dot` persists across `\n` in `step_src_group_scan`.
    for (label, dot_src) in [
        ("R9-A-MED-1_dot_newline_else", "do\n    a.\n    else\nend\n"),
        ("R9-A-MED-1_dot_newline_end", "do\n    a.\n    end\nend\n"),
        (
            "R9-A-MED-1_dot_newline_else_in_else_if_grammar",
            "if false do 0 else if grammar do\n    a.\n    else\nend + f do 1 end\n",
        ),
        (
            "R9-A-MED-1_dot_newline_end_in_else_if_grammar",
            "if false do 0 else if grammar do\n    a.\n    end\nend + f do 1 end\n",
        ),
    ] {
        assert!(is_balanced_input(dot_src), "{label} balance");
        check_lex(Source::named(dot_src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(dot_src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(dot_src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let analysis = analyze_document(Source::named(dot_src, label));
        let _ = analysis.encode_semantic_tokens();
    }

    // 4. R9-B-LOW-1: slashless dotted keywords (`:net.tls`, `:net.end`) parity.
    assert_all_frontends_i64(
        &mut host,
        "R9-B-LOW-1_slashless_dotted_keyword",
        "k = :net.tls\nif k == :net.tls do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-LOW-1_slashless_dotted_keyword_end_suffix",
        "a = false\ngrammar = true\nres = if a do () :: Keyword | () else if grammar do\n    x -> x\n    :net.end\nend :: Keyword | ()\nmatch res do | :net.end -> 42 | _ -> 0 end\n",
        42,
    );

    // 5. R9-B-HIGH-3 (1-4): `where` guards in unbarred arms, barred arms, `if-let`,
    //    and `mod`/`rem`/`handle`/`restart` resets in macro hygiene.
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-3_1_unbarred_where_guard",
        "macro mk_unbarred_where = [body] -> quote do\n    match 42 do\n        x where x > 0 -> $body\n        _ -> 0\n    end\nend\nx = 99\nmk_unbarred_where x\n",
        99,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-3_2_barred_where_guard_free_var",
        "macro mk_barred_where = [body] -> quote do\n    match 10 do\n        | x where ok -> $body\n        | _ -> 0\n    end\nend\nok = true\nmk_barred_where 42\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-3_3_when_match_where_guard_free_var",
        "macro mk_when_match_where = [v] -> quote do\n    when-match x where ok = $v do x else 0 end\nend\nok = true\nmk_when_match_where 42\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-B-HIGH-3_4_mod_if_lambda_reset",
        "macro mk_mod_if = [body, check] -> quote do\n    base mod if match x -> $body do | f -> $check f end do 50 else 3 end\nend\nbase = 42\nx = 7\ncheck = f -> (f 99) == 7\nmk_mod_if x check\n",
        42,
    );

    // 6. R9-A-HIGH-6 (1-3 + top-level): `allow_guard` and `guard_if_depth`
    //    never misclassify `Some`/`f` before value `if ... do ... end` as patterns.
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-6_1_eq_rhs_some_if_pipe_lambda",
        "macro mk_eq_some_if = [body] -> quote do\n    res = Some if true do 1 else 2 end |> x -> $body\n    res\nend\nx = 42\nmk_eq_some_if x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-6_2_tuple_some_if_comma_lambda",
        "macro mk_tuple_some_if = [body] -> quote do\n    (_, g) = (Some if true do 1 else 2 end, x -> $body)\n    g 0\nend\nx = 42\nmk_tuple_some_if x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-6_3_eq_rhs_fn_if_pipe_lambda",
        "macro mk_eq_f_if = [body] -> quote do\n    res = f if true do 1 else 2 end |> x -> $body\n    res\nend\nf = n -> n + 1\nx = 42\nmk_eq_f_if x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-6_4_top_level_some_if_pipe_lambda",
        "macro mk_top_some_if = [body] -> quote do\n    Some if true do 1 else 2 end |> x -> $body\nend\nx = 42\nmk_top_some_if x\n",
        42,
    );

    // 7. R9-A-HIGH-3 (3b) / R9-B-HIGH-5 (2): inner unsat `match` rejects non-arm `do ... end`.
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-3b_if_match_call_block",
        "f = x -> x\nif match f do 1 end do | 1 -> true | _ -> false end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-3b_match_match_call_block",
        "f = x -> x\nmatch match f do 1 end do | 1 -> 1 | _ -> 0 end do | 1 -> 42 | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-3b_if_let_match_call_block",
        "f = x -> x\nif-let x = match f do 3 end do | 3 -> Some 42 | _ -> None end do x else 0 end\n",
        42,
    );

    // 8. R9-A-HIGH-3 (3a) / R9-B-HIGH-5 (1): unconditional `is_bar` rejection on `stack[0]`
    //    `Disallow`, plus exact `,` popping of tentative `Require` only atop tentative
    //    `Disallow`/`Optional`.
    {
        // `if f do | 1 -> 2 | _ -> 0 end do 42 else 0 end` must NOT accept `do | ... end`
        // as the `if` body (so the error targets `|` inside the condition rather than
        // mis-parsing `do 42 else 0 end` as trailing tokens).
        let err = host
            .check_str("f = x -> x\nif f do | 1 -> 2 | _ -> 0 end do 42 else 0 end\n")
            .expect_err("bare bar block in if condition must fail on `|`");
        let msg = format!("{err}");
        assert!(
            msg.contains("`|`"),
            "expected error on `|` inside condition, got: {msg}"
        );
    }
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-3a_if_nested_bare_tuple_match",
        "y = 40\nif match cond do | true -> 2 | else -> 0 end, y do | (a, b) -> a + b == 42 end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R9-A-HIGH-3a_match_nested_bare_tuple_match",
        "y = 40\nmatch match cond do | true -> 2 | else -> 0 end, y do | (a, b) -> a + b end do | c -> c end\n",
        42,
    );
    {
        // Preserves R8-A-HIGH-4 tuple element ending in `if grammar == match cond`.
        let src_r8_comma = "grammar = true\ncond = 1\nf = x -> x\n(if grammar do () end == match cond do | _ -> () end, f do 99 end)\n";
        let val: (bool, i64) = host.eval_str_as(src_r8_comma).expect("R9 preserved comma eval");
        assert_eq!(val, (true, 99));
    }

    // 9. R9-B-HIGH-4 / R9-A-MED-2: end-to-end tuple with `when-pipe` + comma.
    {
        let src_wp = "(when-pipe 1 do | true -> (x -> x + 41) end, 2)\n";
        let val: (i64, i64) = host.eval_str_as(src_wp).expect("R9 when-pipe tuple eval");
        assert_eq!(val, (42, 2));
    }
}

#[test]
fn wave13b15_audit_r9_linear_perf_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let host = Host::new();

    // R9-A-HIGH-2 Vector 2A: 3,000x `+ if a + ...` followed by `+ with` across all frontends.
    let mut r9_v2a_else_if =
        String::from("x = false\na = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..3_000 {
        r9_v2a_else_if.push_str(" + if a + if x do 1 else if grammar do 1 end");
    }
    r9_v2a_else_if.push_str(" + with\n");
    let t2a = std::time::Instant::now();
    assert!(is_balanced_input(&r9_v2a_else_if), "R9-A-HIGH-2 Vector 2A balance");
    check_lex(Source::named(&r9_v2a_else_if, "r9_v2a")).expect("R9-A-HIGH-2 Vector 2A lex");
    check_read(Source::named(&r9_v2a_else_if, "r9_v2a")).expect("R9-A-HIGH-2 Vector 2A read");
    let _ = format_source(&r9_v2a_else_if).expect("R9-A-HIGH-2 Vector 2A format");
    let analysis_2a = analyze_document(Source::named(&r9_v2a_else_if, "r9_v2a"));
    let _ = analysis_2a.encode_semantic_tokens();
    assert!(
        t2a.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-2 Vector 2A (else-if) took {:?}",
        t2a.elapsed()
    );

    let mut r9_v2a_fmt = String::from("a = false\ngrammar = true\nif grammar do 1 end");
    for _ in 0..3_000 {
        r9_v2a_fmt.push_str(" + if a + if grammar do 1 end");
    }
    r9_v2a_fmt.push_str(" + with\n");
    let t2a_fmt = std::time::Instant::now();
    let _ = format_source(&r9_v2a_fmt).expect("R9-A-HIGH-2 Vector 2A fmt-only format");
    assert!(
        t2a_fmt.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-2 Vector 2A (fmt-only) took {:?}",
        t2a_fmt.elapsed()
    );

    // R9-A-HIGH-2 Vector 2B: 3,000x `+ if-let a + ...` followed by `+ if b` across all frontends.
    let mut r9_v2b_else_if =
        String::from("x = false\nb = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..3_000 {
        r9_v2b_else_if.push_str(" + if-let a + if x do 1 else if grammar do 1 end");
    }
    r9_v2b_else_if.push_str(" + if b\n");
    let t2b = std::time::Instant::now();
    assert!(is_balanced_input(&r9_v2b_else_if), "R9-A-HIGH-2 Vector 2B balance");
    check_lex(Source::named(&r9_v2b_else_if, "r9_v2b")).expect("R9-A-HIGH-2 Vector 2B lex");
    check_read(Source::named(&r9_v2b_else_if, "r9_v2b")).expect("R9-A-HIGH-2 Vector 2B read");
    let _ = format_source(&r9_v2b_else_if).expect("R9-A-HIGH-2 Vector 2B format");
    let analysis_2b = analyze_document(Source::named(&r9_v2b_else_if, "r9_v2b"));
    let _ = analysis_2b.encode_semantic_tokens();
    assert!(
        t2b.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-2 Vector 2B (else-if) took {:?}",
        t2b.elapsed()
    );

    let mut r9_v2b_fmt = String::from("b = false\ngrammar = true\nif grammar do 1 end");
    for _ in 0..3_000 {
        r9_v2b_fmt.push_str(" + if-let a + if grammar do 1 end");
    }
    r9_v2b_fmt.push_str(" + if b\n");
    let t2b_fmt = std::time::Instant::now();
    let _ = format_source(&r9_v2b_fmt).expect("R9-A-HIGH-2 Vector 2B fmt-only format");
    assert!(
        t2b_fmt.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-2 Vector 2B (fmt-only) took {:?}",
        t2b_fmt.elapsed()
    );

    // R9-A-HIGH-4: 5,000x `match cond do | _ -> 1 end + ` followed by `with`.
    let mut r9_h4 = String::new();
    for _ in 0..5_000 {
        r9_h4.push_str("match cond do | _ -> 1 end + ");
    }
    r9_h4.push_str("with\n");
    let t4 = std::time::Instant::now();
    let _ = host.check_str(&r9_h4);
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-4 5k match cond + with took {:?}",
        t4.elapsed()
    );

    // R9-A-HIGH-5 Vector 5A: 3,000x `if when-pipe grammar do 1 end` + `, f do 99 end`.
    let mut r9_h5a = String::from("grammar = 1\nf = x -> x\n");
    for i in 0..3_000 {
        if i > 0 {
            r9_h5a.push_str(" + ");
        }
        r9_h5a.push_str("if when-pipe grammar do 1 end");
    }
    r9_h5a.push_str(", f do 99 end\n");
    let t5a = std::time::Instant::now();
    let _ = host.check_str(&r9_h5a);
    assert!(
        t5a.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-5 Vector 5A took {:?}",
        t5a.elapsed()
    );

    // R9-A-HIGH-5 Vector 5B: 3,000x `if when-pipe grammar do 1 end + handle a + ...`.
    let mut r9_h5b = String::from("grammar = 1\n");
    for i in 0..3_000 {
        if i > 0 {
            r9_h5b.push_str(" + ");
        }
        r9_h5b.push_str("if when-pipe grammar do 1 end + handle a");
    }
    r9_h5b.push('\n');
    let t5b = std::time::Instant::now();
    let _ = host.check_str(&r9_h5b);
    assert!(
        t5b.elapsed() < std::time::Duration::from_secs(5),
        "R9-A-HIGH-5 Vector 5B took {:?}",
        t5b.elapsed()
    );

    // Extra O(N) check: 3,000x stacked `match cond` followed by 3,000 commas.
    let mut r9_comma_stress = String::new();
    for i in 0..3_000 {
        if i > 0 {
            r9_comma_stress.push_str(" + ");
        }
        r9_comma_stress.push_str("match cond do | _ -> 1 end");
    }
    for _ in 0..3_000 {
        r9_comma_stress.push_str(", 1");
    }
    r9_comma_stress.push('\n');
    let t_cs = std::time::Instant::now();
    let _ = host.check_str(&r9_comma_stress);
    assert!(
        t_cs.elapsed() < std::time::Duration::from_secs(5),
        "R9 stacked match cond + 3k commas took {:?}",
        t_cs.elapsed()
    );
}

#[test]
fn wave13b15_audit_r10_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let mut host = Host::new();

    // 1. R10-A-HIGH-3: `foo if a |> x -> $body do 1 else 2 end` outside a match arm
    //    must not enter `guard_pat` (must not capture `foo`, must bind `x` hygienically).
    assert_all_frontends_i64(
        &mut host,
        "R10-A-HIGH-3_foo_if_pipe_lambda",
        "macro mk_foo_if = [body] -> quote do\n    foo if a |> x -> $body do 1 else 2 end\nend\nfoo = n -> n + 40\na = 10\nx = true\nmk_foo_if x\n",
        41,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-A-HIGH-3_unbarred_arm_body_foo_if",
        "macro mk_arm_body_foo_if = [body] -> quote do\n    match 10 do\n        z -> foo if z |> y -> $body do 2 else 99 end\n    end\nend\nfoo = n -> n + 40\ny = true\nmk_arm_body_foo_if y\n",
        42,
    );

    // 2. R10-B-HIGH-1 Repros 1-3: unbarred match arm guards containing `do ... end` blocks,
    //    and `when-match` / `if-let` guards containing `do ... end` blocks.
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro1_guard_do_block_and_y",
        "macro mk_guard_do = [body] -> quote do\n    match 42 do\n        x if true and do true end and y -> $body\n        _ -> 0\n    end\nend\ny = true\nx = 99\nmk_guard_do x\n",
        99,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro1_guard_do_eq_y",
        "macro mk_guard_do_eq = [body] -> quote do\n    match 42 do\n        x if do 1 end == y -> $body\n        _ -> 0\n    end\nend\ny = 1\nx = 77\nmk_guard_do_eq x\n",
        77,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro1_guard_f_do_true",
        "macro mk_guard_f_do = [body] -> quote do\n    match 42 do\n        x if f do true end -> $body\n        _ -> 0\n    end\nend\nf = b -> b\nx = 88\nmk_guard_f_do x\n",
        88,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro1_guard_nested_if",
        "macro mk_guard_if_if = [body] -> quote do\n    match 42 do\n        x if if flag do true else false end -> $body\n        _ -> 0\n    end\nend\nflag = true\nx = 66\nmk_guard_if_if x\n",
        66,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro2_guard_handler_do",
        "effect Ask\nmacro mk_guard_handler = [body] -> quote do\n    match 42 do\n        x if f handler do | Ask () -> true end and y -> $body\n        _ -> 0\n    end\nend\nf = _ -> true\ny = true\nx = 55\nmk_guard_handler x\n",
        55,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro2_match_with_if_scrutinee_and_guarded_arm",
        "macro mk_scrut_and_arm = [body] -> quote do\n    match if flag do foo if a |> y -> $body == 999 do 1 else 2 end else 0 end do\n        x if do true end -> $body\n        _ -> 0\n    end\nend\nflag = true\nfoo = n -> n + 1\na = 10\ny = 0\nx = 999\nmk_scrut_and_arm x\n",
        999,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro3_when_match_guard_if_block",
        "macro mk_wm_guard = [v, body] -> quote do\n    when-match x if if flag do true else false end == true = $v do $body else 0 end\nend\nflag = true\nx = 42\nmk_wm_guard 7 x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro3_when_match_guard_do_eq_block",
        "macro mk_wm_do_guard = [v, body] -> quote do\n    when-match x if do 1 end == y = $v do $body else 0 end\nend\ny = 1\nx = 42\nmk_wm_do_guard 7 x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-1_repro3_when_match_where_guard_do_block",
        "macro mk_wm_where_do_guard = [v, body] -> quote do\n    when-match x where do true end == true = $v do $body else 0 end\nend\nx = 42\nmk_wm_where_do_guard 7 x\n",
        42,
    );

    // 3. R10-B-HIGH-2: `comma_sealed` on tentative `Disallow` under tentative `Require`.
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-2_repro1_if_grammar_neq_match_cond_bare_tuple",
        "grammar = n -> n\ng = 2\nif grammar do 1 end != match cond do | true -> 1 | else -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end\n",
        99,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-2_repro2_outer_match_wrapper",
        "grammar = n -> n\ng = 2\nmatch if grammar do 1 end != match cond do | true -> 1 | else -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end do | x -> x end\n",
        99,
    );
    for (label, lit_src) in [
        (
            "R10-B-HIGH-2_literal_repro1",
            "if grammar do token a { 'a' } end != match cond do | true -> 1 | _ -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end\n",
        ),
        (
            "R10-B-HIGH-2_literal_repro2",
            "match if grammar do token a { 'a' } end != match cond do | true -> 1 | _ -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end do | x -> x end\n",
        ),
    ] {
        assert!(is_balanced_input(lit_src), "{label} balance");
        check_lex(Source::named(lit_src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(lit_src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(lit_src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let analysis = analyze_document(Source::named(lit_src, label));
        let _ = analysis.encode_semantic_tokens();
    }
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-2_repro2_outer_match_tuple_comma_sealed_finalize",
        "grammar = true\ncond = 1\nf = x -> x\nmatch if grammar do () end == match cond do | _ -> () end, f do 99 end do | (true, 99) -> 42 | _ -> 0 end\n",
        42,
    );
    {
        let src_r8_comma = "grammar = true\ncond = 1\nf = x -> x\n(if grammar do () end == match cond do | _ -> () end, f do 99 end)\n";
        let val: (bool, i64) = host.eval_str_as(src_r8_comma).expect("R10 preserved comma eval");
        assert_eq!(val, (true, 99));

        let src_r10_nested_match = "grammar = true\ncond = 1\nx = 1\nf = n -> n\n(if grammar do () end == match cond do | _ -> () end, match x do | 1 -> 2 | _ -> 0 end + f do 99 end)\n";
        let val2: (bool, i64) = host
            .eval_str_as(src_r10_nested_match)
            .expect("R10 comma_sealed with unsat match element");
        assert_eq!(val2, (true, 101));
    }

    // 4. R10-B-HIGH-3 & R10-A-MED-1: `else #_\n x if true do ... end` across all frontends.
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-3_else_discard_nl_if",
        "res = if false do\n    () :: Int | ()\nelse #_\n    x\n    if true do\n        3\n    end :: Int | ()\nend\nmatch res do | 3 -> 3 | _ -> 0 end\n",
        3,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-3_else_discard_nl_inline_if",
        "res = if false do () :: Int | () else #_\n x if true do 3 end :: Int | () end\nmatch res do | 3 -> 3 | _ -> 0 end\n",
        3,
    );
    {
        let lit_b_high3 = "if false do () else #_\n x if true do () end end\n";
        assert!(is_balanced_input(lit_b_high3), "R10-B-HIGH-3 lit balance");
        check_lex(Source::named(lit_b_high3, "r10_b_high3_lit")).expect("R10-B-HIGH-3 lit lex");
        check_read(Source::named(lit_b_high3, "r10_b_high3_lit")).expect("R10-B-HIGH-3 lit read");
        let f1 = format_source(lit_b_high3).expect("R10-B-HIGH-3 lit fmt1");
        let f2 = format_source(&f1).expect("R10-B-HIGH-3 lit fmt2");
        assert_eq!(f1, f2, "R10-B-HIGH-3 lit fmt idempotent");
        let analysis = analyze_document(Source::named(lit_b_high3, "r10_b_high3_lit"));
        let _ = analysis.encode_semantic_tokens();
        let _: () = host.eval_str_as(lit_b_high3).expect("R10-B-HIGH-3 lit eval");
    }
    assert_all_frontends_i64(
        &mut host,
        "R10-A-MED-1_else_discard_nl_if_else",
        "if false do 1 else #_\n foo if true do 2 else 3 end end\n",
        2,
    );
    assert_all_frontends_i64(
        &mut host,
        "R10-B-HIGH-3_inside_else_if_grammar_block",
        "a = false\ngrammar = true\nif a do\n    0\nelse if grammar do\n    if false do 1 else #_\n x if true do 3 else 0 end end\nelse\n    0\nend\n",
        3,
    );

    // 5. R10-B-MED-1: `prev_is_dot` preserved across `#_` discards in all 3 repros.
    for (label, med_src, expected_fmt) in [
        (
            "R10-B-MED-1_repro1_dot_discard_end",
            "if true do\n    r . #_ 1 end\nelse\n    0\nend\n",
            "if true do\n    r .#_1 end\nelse\n    0\nend\n",
        ),
        (
            "R10-B-MED-1_repro2_dot_discard_else",
            "if true do\n    r . #_ 1 else\nelse\n    0\nend\n",
            "if true do\n    r .#_1 else\nelse\n    0\nend\n",
        ),
        (
            "R10-B-MED-1_repro3_call_do_dot_discard_end",
            "if true do\n    f do 1 end . #_ 1 end\nelse\n    0\nend\n",
            "if true do\n    f do 1 end .#_1 end\nelse\n    0\nend\n",
        ),
        (
            "R10-B-MED-1_repro1_bare",
            "do\n    r . #_ 1 end\nend\n",
            "do\n    r .#_1 end\nend\n",
        ),
        (
            "R10-B-MED-1_repro2_bare",
            "do\n    r . #_ 1 else\nend\n",
            "do\n    r .#_1 else\nend\n",
        ),
        (
            "R10-B-MED-1_repro3_bare",
            "do\n    f do 1 end . #_ 1 end\nend\n",
            "do\n    f do 1 end .#_1 end\nend\n",
        ),
    ] {
        assert!(is_balanced_input(med_src), "{label} balance");
        check_lex(Source::named(med_src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(med_src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(med_src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        assert_eq!(f1, expected_fmt, "{label} fmt mismatch:\n{f1}");
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let analysis = analyze_document(Source::named(med_src, label));
        let _ = analysis.encode_semantic_tokens();
    }
    for (label, med_src) in [
        (
            "R10-B-MED-1_grammar_dot_discard_end",
            "if false do 0 else if grammar do r . #_ 1 end end + f do 1 end\n",
        ),
        (
            "R10-B-MED-1_grammar_dot_discard_else",
            "if false do 0 else if grammar do r . #_ 1 else end + f do 1 end\n",
        ),
        (
            "R10-B-MED-1_else_if_follow_dot_discard_end",
            "if false do 0 else if grammar do 1 end + f do 1 end . #_ 1 end + g do 2 end\n",
        ),
    ] {
        assert!(is_balanced_input(med_src), "{label} balance");
        check_lex(Source::named(med_src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(med_src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(med_src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let analysis = analyze_document(Source::named(med_src, label));
        let _ = analysis.encode_semantic_tokens();
    }

    // 6. R10-B-LOW-1: `:net.end/` scans `:net.end` followed by `/` (and `:net.end/ok`
    //    works across all frontends).
    {
        assert!(
            !is_balanced_input("do\n    :net.end/\n"),
            "R10-B-LOW-1 incomplete do with `:net.end/` must stay unbalanced"
        );
        assert!(
            is_balanced_input("do\n    :net.end/\nend\n"),
            "R10-B-LOW-1 closed do with `:net.end/` must balance"
        );
        let low1_valid = "do\n    x -> x\n    :net.end/ok\nend\n";
        assert!(is_balanced_input(low1_valid), "R10-B-LOW-1 valid balance");
        check_lex(Source::named(low1_valid, "r10_low1")).expect("R10-B-LOW-1 valid lex");
        check_read(Source::named(low1_valid, "r10_low1")).expect("R10-B-LOW-1 valid read");
        let f1 = format_source(low1_valid).expect("R10-B-LOW-1 valid fmt1");
        let f2 = format_source(&f1).expect("R10-B-LOW-1 valid fmt2");
        assert_eq!(f1, f2, "R10-B-LOW-1 valid fmt idempotent");
        let analysis = analyze_document(Source::named(low1_valid, "r10_low1"));
        let _ = analysis.encode_semantic_tokens();
    }

    // 7. R10-B-LOW-2: `Rec #_\n x { do }` stays nominal record pun across all frontends.
    assert_all_frontends_i64(
        &mut host,
        "R10-B-LOW-2_rec_discard_nl_do_pun",
        "record Rec = { do :: Int }\ndo = 42\nr = do\n    Rec #_\n    x { do }\nend\nr.do\n",
        42,
    );
}

#[test]
fn wave13b15_audit_r10_linear_perf_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let host = Host::new();

    // 1. R10-A-HIGH-1 (all 4 repros at N = 1,600 across Lexer, Reader,
    //    is_balanced_input, format_source, and inspect).
    let check_all_frontend_perf = |label: &str, src: &str| {
        let t = std::time::Instant::now();
        assert!(is_balanced_input(src), "{label} balance");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let _ = format_source(src).unwrap_or_else(|e| panic!("{label} format: {e}"));
        let analysis = analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        assert!(
            t.elapsed() < std::time::Duration::from_secs(5),
            "{label} took {:?}",
            t.elapsed()
        );
    };

    // 1A: `if-let ... + a = 1` (and balanced `if-let a = 1` chain)
    let mut r10_1a =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1a.push_str(" + if-let a + if x do 1 else if grammar do 1 end");
    }
    r10_1a.push_str(" + a = 1\n");
    check_all_frontend_perf("R10-A-HIGH-1A_if_let_eq", &r10_1a);

    let mut r10_1a_bal =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1a_bal.push_str(" + if-let a = 1 + if x do 1 else if grammar do 1 end");
    }
    r10_1a_bal.push('\n');
    check_all_frontend_perf("R10-A-HIGH-1A_if_let_eq_balanced", &r10_1a_bal);

    // 1B (single `with`): `N handle` followed by single `with`.
    let mut r10_1b_single =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1b_single.push_str(" + handle + if x do 1 else if grammar do 1 end");
    }
    r10_1b_single.push_str(" + with\n");
    check_all_frontend_perf("R10-A-HIGH-1B_single_with", &r10_1b_single);

    // 1B (balanced `N handle + N with`): both bare `with` and `with do | _ -> 1 end`.
    let mut r10_1b_bal =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1b_bal.push_str(" + handle + if x do 1 else if grammar do 1 end");
    }
    for _ in 0..1_600 {
        r10_1b_bal.push_str(" + with do | _ -> 1 end");
    }
    r10_1b_bal.push('\n');
    check_all_frontend_perf("R10-A-HIGH-1B_balanced_handle_with_do", &r10_1b_bal);

    let mut r10_1b_bal_bare =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1b_bal_bare.push_str(" + handle + if x do 1 else if grammar do 1 end");
    }
    for _ in 0..1_600 {
        r10_1b_bal_bare.push_str(" + with");
    }
    r10_1b_bal_bare.push('\n');
    check_all_frontend_perf("R10-A-HIGH-1B_balanced_handle_with_bare", &r10_1b_bal_bare);

    // 1C: `handle if-let`
    let mut r10_1c =
        String::from("x = false\ngrammar = true\nif x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r10_1c.push_str(" + handle if-let a + if x do 1 else if grammar do 1 end");
    }
    r10_1c.push('\n');
    check_all_frontend_perf("R10-A-HIGH-1C_handle_if_let", &r10_1c);

    // 2. R10-A-HIGH-2 (all 3 repros at N = 1,600..3,200 in compiler/expand.rs).
    //    Use stacked `if when-pipe ...` / `if if-let ...` (no infix `+` macro abort)
    //    and assert the error does NOT come from `check_inline_infix_macro_err`.
    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error instead of exercising find_block_terminated_end: {msg}"
            );
        }
    }

    // 4A (single matched `handle ... with` after unclosed `handle` chain + balanced `N handle + N with`).
    let mut r10_4a_single = String::from("grammar = 1\n");
    for _ in 0..1_200 {
        r10_4a_single.push_str("if when-pipe grammar do 1 end handle a ");
    }
    r10_4a_single.push_str("handle z with\n");
    let t4a_s = std::time::Instant::now();
    assert_not_infix_abort("R10-A-HIGH-2 4A single", host.check_str(&r10_4a_single));
    assert!(
        t4a_s.elapsed() < std::time::Duration::from_secs(5),
        "R10-A-HIGH-2 4A single matched with took {:?}",
        t4a_s.elapsed()
    );

    let mut r10_4a_bal = String::new();
    for _ in 0..1_200 {
        r10_4a_bal.push_str("if when-pipe a handle ");
    }
    for _ in 0..1_200 {
        r10_4a_bal.push_str("with do | _ -> 1 end ");
    }
    r10_4a_bal.push('\n');
    let t4a_b = std::time::Instant::now();
    assert_not_infix_abort("R10-A-HIGH-2 4A balanced", host.check_str(&r10_4a_bal));
    assert!(
        t4a_b.elapsed() < std::time::Duration::from_secs(5),
        "R10-A-HIGH-2 4A balanced handle+with took {:?}",
        t4a_b.elapsed()
    );

    // 4B (`when-pipe`): N = 1,600 stacked `if when-pipe` with trailing `,` and `do 1 end`.
    let mut r10_4b_wp = String::new();
    for _ in 0..1_600 {
        r10_4b_wp.push_str("if when-pipe a ");
    }
    r10_4b_wp.push_str(", 1 do 1 end\n");
    let t4b_wp = std::time::Instant::now();
    assert_not_infix_abort("R10-A-HIGH-2 4B when-pipe", host.check_str(&r10_4b_wp));
    assert!(
        t4b_wp.elapsed() < std::time::Duration::from_secs(5),
        "R10-A-HIGH-2 4B when-pipe took {:?}",
        t4b_wp.elapsed()
    );

    // 4B (`if-let`): N = 1,600 stacked `if if-let` with trailing `,` and `do 1 end`.
    let mut r10_4b_il = String::new();
    for _ in 0..1_600 {
        r10_4b_il.push_str("if if-let x = a ");
    }
    r10_4b_il.push_str(", 1 do 1 end\n");
    let t4b_il = std::time::Instant::now();
    assert_not_infix_abort("R10-A-HIGH-2 4B if-let", host.check_str(&r10_4b_il));
    assert!(
        t4b_il.elapsed() < std::time::Duration::from_secs(5),
        "R10-A-HIGH-2 4B if-let took {:?}",
        t4b_il.elapsed()
    );

    // 3. Extra O(N) check for R10-B-HIGH-2 `comma_sealed`: bind `grammar` and `cond`
    //    so all 1,600 tentative `Disallow` `parse_if` calls actually execute and succeed.
    let mut r10_seal_stress = String::from("grammar = true\ncond = 1\nf = x -> x\n(");
    for _ in 0..1_600 {
        r10_seal_stress.push_str("if grammar do () end == match cond do | _ -> () end, ");
    }
    r10_seal_stress.push_str("f do 99 end)\n");
    let t_seal = std::time::Instant::now();
    host.check_str(&r10_seal_stress)
        .unwrap_or_else(|e| panic!("R10-B-HIGH-2 comma_sealed stress failed: {e}"));
    assert!(
        t_seal.elapsed() < std::time::Duration::from_secs(5),
        "R10-B-HIGH-2 comma_sealed stress took {:?}",
        t_seal.elapsed()
    );
}

#[test]
fn wave13b15_audit_r11_correctness_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let mut host = Host::new();

    let assert_all_frontends_i64 =
        |host: &mut Host, label: &str, src: &str, expected: i64| {
            assert!(is_balanced_input(src), "{label}: is_balanced_input");
            check_lex(Source::named(src, label))
                .unwrap_or_else(|e| panic!("{label}: check_lex failed: {e}"));
            check_read(Source::named(src, label))
                .unwrap_or_else(|e| panic!("{label}: check_read failed: {e}"));
            let fmt1 = format_source(src)
                .unwrap_or_else(|e| panic!("{label}: format_source(1) failed: {e}"));
            let fmt2 = format_source(&fmt1)
                .unwrap_or_else(|e| panic!("{label}: format_source(2) failed: {e}"));
            assert_eq!(fmt1, fmt2, "{label}: formatter not idempotent:\n{fmt1}");
            let analysis = analyze_document(Source::named(src, label));
            let _ = analysis.encode_semantic_tokens();
            let val: i64 = host
                .eval_str_as(src)
                .unwrap_or_else(|e| panic!("{label}: eval original failed: {e}"));
            assert_eq!(val, expected, "{label}: original eval mismatch");
            let val_fmt: i64 = host
                .eval_str_as(&fmt1)
                .unwrap_or_else(|e| panic!("{label}: eval formatted failed: {e}\n{fmt1}"));
            assert_eq!(val_fmt, expected, "{label}: formatted eval mismatch");
        };

    // 1. R11-A-HIGH-5: Exact depth/count `comma_sealed` soundness (Case Y, Case X, Case W).
    {
        // Case Y: inner `match` M2 pushed AFTER `,` merges into M1 (`parent_accepts`)
        // without closing M1, so `IF` must keep its `comma_sealed` and finalize at `do () end`
        // rather than stealing `f do true end` as `IF`'s body.
        let src_case_y = "grammar = true\ncond = 1\nf = x -> x\nif (if grammar do () end == match cond do | true -> 1 | else -> 2 end, match cond do | _ -> 2 end do | (1, 2) -> () | _ -> () end and f do true end) do 102 else 0 end\n";
        assert_all_frontends_i64(&mut host, "R11-A-HIGH-5_case_y", src_case_y, 102);

        // Literal Panel A Case Y shape (verify lex, read, idempotent format, and inspect).
        let src_case_y_lit = "grammar = true\ncond = 1\nf = x -> x\n(if grammar do () end == match cond do | _ -> () end, match cond do | _ -> 2 end do | _ -> 3 end + f do 99 end)\n";
        assert!(is_balanced_input(src_case_y_lit), "Case Y lit balance");
        check_lex(Source::named(src_case_y_lit, "r11_case_y_lit")).expect("Case Y lit lex");
        check_read(Source::named(src_case_y_lit, "r11_case_y_lit")).expect("Case Y lit read");
        let fy1 = format_source(src_case_y_lit).expect("Case Y lit fmt1");
        let fy2 = format_source(&fy1).expect("Case Y lit fmt2");
        assert_eq!(fy1, fy2, "Case Y lit fmt idempotent");

        // Case X: M2 pushed BEFORE `,` closes on the next bar block, clearing `comma_sealed`.
        let src_case_x = "grammar = n -> n\ncond = 1\nif grammar do 1 end == match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end, 3 do | (2, 3) -> 1 | _ -> 0 end do | _ -> 1 end do 42 else 0 end\n";
        assert_all_frontends_i64(&mut host, "R11-A-HIGH-5_case_x", src_case_x, 42);

        // Case W: M1 itself receives a closing second bar block after M2 closed,
        // clearing `IF.comma_sealed` so the outer `if` can still take `do 77 else 0 end`.
        let src_case_w = "grammar = n -> n\ncond = 1\nif grammar do 1 end == match cond do | true -> 1 | else -> 0 end, match cond do | true -> 2 | else -> 0 end do | _ -> 3 end do | (1, 3) -> 1 | _ -> 0 end do 77 else 0 end\n";
        assert_all_frontends_i64(&mut host, "R11-A-HIGH-5_case_w", src_case_w, 77);
    }

    // 2. R11-A-HIGH-6: Cross-engine `comma_sealed` parity in `expand.rs` and `format.rs`.
    assert_all_frontends_i64(
        &mut host,
        "R11-A-HIGH-6_when_pipe_comma_sealed_cond_parity",
        "macro mk_wp = [body] -> quote do\n    (when-pipe (if grammar do () end == match cond do | _ -> () end, f do 99 end) do | true -> (p -> (p.0, p.1 + cond do | true -> $body | else -> 0 end)) end).1\nend\ngrammar = true\ncond = 1\nf = x -> x\nx = 10\nmk_wp x\n",
        109,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-A-HIGH-6_bare_when_pipe_comma_sealed_cond_block",
        "macro mk_wp_bare = [body] -> quote do\n    if true do\n        a = (if grammar do () end == match cond do | _ -> () end, f do 99 end)\n        a.1 + cond do | true -> $body | else -> 0 end\n    else\n        0\n    end\nend\ngrammar = true\ncond = 1\nf = x -> x\ny = 23\nmk_wp_bare y\n",
        122,
    );
    {
        // Case Y inside `when-pipe`: `expand.rs` `find_block_terminated_end`
        // and `format.rs` `precompute_cond_is_form` must agree on `comma_sealed`.
        let src_wp_case_y = "grammar = true\ncond = 1\nf = x -> x\nwhen-pipe (if (if grammar do () end == match cond do | true -> 1 | else -> 2 end, match cond do | _ -> 2 end do | (1, 2) -> () | _ -> () end and f do true end) do 102 else 0 end) do | true -> (n -> n + cond do | true -> 5 | else -> 0 end) end\n";
        assert_all_frontends_i64(&mut host, "R11-A-HIGH-6_when_pipe_case_y", src_wp_case_y, 107);

        // Statement-level unparenthesized `when-pipe` with `if grammar == match cond, 1`
        // followed by unbarred `do true -> ... end` and trailing `|> ... cond do | ... end`:
        // exercises `comma_sealed` + `sealed_cascade` across `MacroBlockTermState`,
        // `CondScanState`, `CondPreScope`, and `parse/control.rs` simultaneously.
        let src_wp_literal = "macro mk_wp_lit = [body] -> quote do\n    when-pipe if grammar do () end == match cond do | _ -> () end, 1 do true -> (p -> (p.0, p.1 + 10)) end |> p -> p.1 + cond do | true -> $body | else -> 0 end\nend\ngrammar = true\ncond = 1\np = 99\nmk_wp_lit p\n";
        assert_all_frontends_i64(&mut host, "R11-A-HIGH-6_literal_when_pipe_comma_sealed", src_wp_literal, 110);
    }

    // 3. R11-A-HIGH-7: `raw_find_cond_and_arm_blocks` marks `arm_flags` on `unsat_accept`,
    //    `below_accepts`, and `parent_accepts` (as well as unpromoted variable-`cond` blocks).
    assert_all_frontends_i64(
        &mut host,
        "R11-A-HIGH-7_nested_match_cond_unsat_accept_arm_hygiene",
        "macro mk_r11_h7 = [body] -> quote do\n    match match cond do | true -> 1 | else -> 2 end do | 2 -> 0\n        x if do true end -> $body\n        _ -> 0\n    end do | v -> v end\nend\nx = 77\nmk_r11_h7 x\n",
        77,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-A-HIGH-7_two_block_variable_cond_arm_hygiene",
        "macro mk_r11_h7_var = [body] -> quote do\n    match cond do | 2 -> 0\n        x if do true end -> $body\n        _ -> 0\n    end\nend\ncond = 1\nx = 88\nmk_r11_h7_var x\n",
        88,
    );

    // 4. R11-A-MED-2: `handler cond do | E -> ... end` (and `on-effect`/`on-raise`/
    //    `on-warn`/`on-restart`/resolved `handle ... with`) must treat `cond` as
    //    the capability binder name, NOT a tentative `cond` form.
    assert_all_frontends_i64(
        &mut host,
        "R11-A-MED-2_handler_cond_binder",
        "effect Ask\nh = handler cond do\n    | Ask () -> cond.resume 42\nend\nh (-> Ask ())\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-A-MED-2_handle_with_cond_binder",
        "effect Ask\nhandle do\n    Ask ()\nend with cond do\n    | Ask () -> cond.resume 53\nend\n",
        53,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-A-MED-2_on_effect_cond_binder",
        "effect Ping\ndo\n    on-effect cond do\n        | Ping () -> cond.resume 64\n    end\n    Ping ()\nend\n",
        64,
    );
    {
        // Combined with `if grammar do () end` and `handler cond do | ... end` in a tuple
        // so `control.rs`, `expand.rs`, and `format.rs` all close `handler` immediately.
        let src_h_tuple = "effect Ask\ngrammar = true\nf = x -> x\n(if grammar do () end, handler cond do | Ask () -> cond.resume 1 end, f do 99 end).2\n";
        assert_all_frontends_i64(&mut host, "R11-A-MED-2_handler_cond_tuple", src_h_tuple, 99);
    }

    // 5. R11-A-MED-1 & R11-B-HIGH-4: `#_` discard and `prev_surv_is_dot` parity in `format.rs`.
    for (label, src, expected) in [
        (
            "R11-B-HIGH-4_discarded_do_dot_discard_end",
            "#_ do x. #_ ignored end end\n42\n",
            42,
        ),
        (
            "R11-B-HIGH-4_discarded_do_dot_discard_do_end",
            "#_ do x. #_ ignored do end\n43\n",
            43,
        ),
        (
            "R11-B-HIGH-4_discard_label_newline_map",
            "m = do\n    #_ Foo\n    { :a 44 }\nend\nmatch map-get :a m do | Some v -> v | None -> 0 end\n",
            44,
        ),
        (
            "R11-B-HIGH-4_discard_attr_newline_map",
            "m = do\n    #_ @\n    pub\n    { :a 45 }\nend\nmatch map-get :a m do | Some v -> v | None -> 0 end\n",
            45,
        ),
        (
            "R11-A-MED-1_else_double_discard_newline_if",
            "if false do 1 else #_ #_\n x y if true do 46 else 0 end end\n",
            46,
        ),
        (
            "R11-A-MED-1_cond_discard_do_bar",
            "cond #_ note do | true -> 47 | else -> 0 end\n",
            47,
        ),
    ] {
        assert_all_frontends_i64(&mut host, label, src, expected);
    }
    {
        // `multi_block_allows_recite` with `r.#_note end` / `r.#_note do` (and spaced
        // `r . #_ note end` formatting) under both `multi_recite_name: false` and `true`.
        let multi_dot_end = "record R = { end :: Int, do :: Int }\nf :: multi\n    | r -> do\n        a = r.#_note end\n        b = r.#_note do\n        a + b\n    end\nf (R { end = 20, do = 22 })\n";
        assert!(is_balanced_input(multi_dot_end), "R11-B-HIGH-4 multi dot balance");
        check_lex(Source::named(multi_dot_end, "r11_multi_dot")).expect("multi dot lex");
        check_read(Source::named(multi_dot_end, "r11_multi_dot")).expect("multi dot read");
        let f0 = format_source(multi_dot_end).expect("multi dot fmt1");
        assert_eq!(format_source(&f0).expect("multi dot fmt2"), f0, "multi dot fmt idempotent");
        let opts_recite = FormatOptions {
            multi_recite_name: true,
        };
        let f1 = format_source_with_options(multi_dot_end, opts_recite)
            .expect("multi_recite_name fmt1");
        let f2 = format_source_with_options(&f1, opts_recite)
            .expect("multi_recite_name fmt2");
        assert_eq!(f1, f2, "multi_recite_name fmt not idempotent:\n{f1}");
        assert!(f1.contains("f | r ->"), "multi_recite_name must recite `f`: {f1}");
    }

    // 6. R11-A-MED-3 & R11-B-LOW-1: `find_cond_bind_spans` guard termination on nested
    //    `if-let`/`when-match` and `,` inside guard, while preserving bare-tuple patterns.
    assert_all_frontends_i64(
        &mut host,
        "R11-A-MED-3_shadowed_if_let_before_when_match",
        "macro mk_cb = [v, body] -> quote do\n    f if-let a if flag do 1 else 2 end |> when-match Some y = $v do (n -> n + $body) else (_ -> 0) end\nend\nf = _ -> _ -> _ -> 10\nif-let = 1\na = 2\nflag = true\ny = 32\nmk_cb (Some 7) y\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-LOW-1_tuple_when_match_guard_then_if_let",
        "macro mk_cb_tup = [body] -> quote do\n    (f when-match a if flag do 1 else 2 end, if-let y = Some 42 do $body else 0 end).1\nend\nf = _ -> _ -> _ -> 0\nwhen-match = 1\na = 2\nflag = true\ny = 55\nmk_cb_tup y\n",
        55,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-LOW-1_preserve_bare_tuple_cond_bind_hygiene",
        "macro mk_cb_pair = [p, body] -> quote do\n    when-match Some a, Some b = $p do $body + a + b else 0 end\nend\na = 100\nb = 200\nmk_cb_pair (Some 1, Some 2) (a + b)\n",
        303,
    );

    // 7. R11-A-LOW-1: `Block(_)` inside `when-match`/`if-let` guard inside `match` arm.
    assert_all_frontends_i64(
        &mut host,
        "R11-A-LOW-1_match_arm_when_match_or_pat_do_guard",
        "v = :a\nmatch 1 do | 1 -> when-match :a | :b if do true end == true = v do 11 else 22 end | _ -> 33 end\n",
        11,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-A-LOW-1_macro_match_arm_when_match_or_pat_do_guard",
        "macro mk_low1 = [v, body] -> quote do\n    match 1 do | 1 -> when-match :a | :b if do true end == true = $v do $body else 22 end | _ -> 33 end\nend\nv = :b\nmk_low1 v 19\n",
        19,
    );

    // 8. R11-B-HIGH-1: Comma-separated guarded unbarred `match` arms hygiene.
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-1_comma_separated_guarded_unbarred_arm",
        "macro mk_b1 = [body] -> quote do\n    match 42 do\n        0 -> 10, x if flag -> $body\n        _ -> 0\n    end\nend\nflag = true\nx = 77\nmk_b1 x\n",
        77,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-1_comma_separated_lambda_then_guarded_arm",
        "macro mk_b1_lam = [body] -> quote do\n    match 42 do\n        0 -> (a -> a) 10, x if do true end -> $body\n        _ -> 0\n    end\nend\nx = 88\nmk_b1_lam x\n",
        88,
    );

    // 9. R11-B-HIGH-2: `collect_macro_binders` and `apply_hygiene` on `quote [...]`, `#{...}`, `{...}`.
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_list_match_arm_hygiene",
        "macro mk_list_match = [body] -> quote [match 42 do x if flag -> $body; _ -> 0 end]\nflag = true\nx = 61\nmatch mk_list_match x do | [v] -> v | _ -> 0 end\n",
        61,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_list_cond_form_hygiene",
        "macro mk_list_cond = [body] -> quote [cond do | flag -> $body | else -> 2 end]\nflag = true\nmatch mk_list_cond 62 do | [v] -> v | _ -> 0 end\n",
        62,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_list_lambda_hygiene",
        "macro mk_list_lam = [body] -> quote [a -> $body]\na = 63\nmatch mk_list_lam a do | [f] -> f 0 | _ -> 0 end\n",
        63,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_set_match_hygiene",
        "macro mk_set_match = [body] -> quote #{ match 42 do x if flag -> $body; _ -> 0 end }\nflag = true\nx = 64\nif set-has 64 (mk_set_match x) do 64 else 0 end\n",
        64,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_brace_map_match_hygiene",
        "macro mk_map_match = [body] -> quote { :v match 42 do x if flag -> $body; _ -> 0 end }\nflag = true\nx = 65\nmatch map-get :v (mk_map_match x) do | Some v -> v | None -> 0 end\n",
        65,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-2_quote_brace_record_match_hygiene",
        "record Box = { v :: Int }\nmacro mk_rec_match = [body] -> quote do Box { v = match 42 do x if flag -> $body; _ -> 0 end } end\nflag = true\nx = 66\n(mk_rec_match x).v\n",
        66,
    );

    // 10. R11-B-HIGH-3: Container comma-boundary parity (`[...]`, `#{...}`, `{...}`)
    //     in `expand.rs` and `format.rs`.
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-3_list_match_cond_then_cond_form",
        "cond = 10\nmatch [match cond do | x -> x end, cond do | true -> 32 | else -> 0 end] do | [a, b] -> a + b | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-3_set_match_cond_then_cond_form",
        "cond = 10\ns = #{ match cond do | x -> x end, cond do | true -> 32 | else -> 0 end }\nif set-has 10 s and set-has 32 s do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-3_map_match_cond_then_cond_form",
        "cond = 10\nm = { :a match cond do | x -> x end, :b cond do | true -> 32 | else -> 0 end }\nmatch (map-get :a m, map-get :b m) do | (Some a, Some b) -> a + b | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-HIGH-3_quote_list_match_cond_then_cond_form",
        "macro mk_b3 = [body] -> quote [match cond do | x -> x end, cond do | true -> $body | else -> 0 end]\ncond = 10\nx = 33\nmatch mk_b3 x do | [a, b] -> a + b | _ -> 0 end\n",
        43,
    );

    // 11. R11-B-MED-1: `SrcLookaheadCache` `token`/`rule`/`regex` `do`/`end` rule-name exemption.
    assert_all_frontends_i64(
        &mut host,
        "R11-B-MED-1_src_group_scan_grammar_do_end_rule_names",
        "if false do\n    0\nelse if do\n    g = grammar do\n        token end { 'a' }\n        token do { 'b' }\n        rule top { <end> <do> }\n    end\n    true\nend do\n    42\nelse\n    0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R11-B-MED-1_src_follow_do_grammar_do_end_rule_names",
        "if false do\n    0\nelse if do\n    true\nend and do\n    g = grammar do\n        token end { 'a' }\n        token do { 'b' }\n        rule top { <end> <do> }\n    end\n    true\nend do\n    43\nelse\n    0\nend\n",
        43,
    );
}

#[test]
fn wave13b15_audit_r11_linear_perf_regressions() {
    use kikkoscript::{
        check_lex, check_read,
        inspect::analyze_document,
        is_balanced_input,
    };

    let host = Host::new();

    let check_all_frontend_perf = |label: &str, src: &str| {
        let t = std::time::Instant::now();
        assert!(is_balanced_input(src), "{label} balance");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let _ = format_source(src).unwrap_or_else(|e| panic!("{label} format: {e}"));
        let analysis = analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        assert!(
            t.elapsed() < std::time::Duration::from_secs(5),
            "{label} took {:?}",
            t.elapsed()
        );
    };

    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error: {msg}"
            );
        }
    }

    // 1. R11-A-HIGH-1: Stacked `if-let` + 2+ `=` + `,` tail + K-eq true/false chains
    //    across `TokenLookaheadCache`, `SrcLookaheadCache`, and `RawLookaheadCtx`.
    let mut r11_1a = String::from("if x do 1 else if grammar do 1 end");
    for _ in 0..1_600 {
        r11_1a.push_str(" + if-let a + if x do 1 else if grammar do 1 end");
    }
    r11_1a.push_str(" + a = 1 + b = 2\n");
    check_all_frontend_perf("R11-A-HIGH-1a_stacked_if_let_two_eq", &r11_1a);

    let mut r11_1b = String::new();
    for _ in 0..250 {
        r11_1b.push_str("if 0 do else if grammar do end + if-let ");
    }
    r11_1b.push_str("if 0 do else if grammar do end + = + = ");
    for _ in 0..9_800 {
        r11_1b.push(',');
    }
    r11_1b.push('\n');
    check_all_frontend_perf("R11-A-HIGH-1b_stacked_if_let_two_eq_comma_tail", &r11_1b);

    // K stacked `if-let`s + K `= 1 do 1 end`s (true-returning lookahead chain via `bind_eq_end`).
    // 100 `else if`s x 10 `if-let`s = 1,000 stacked `if-let`s + 1,000 `= 1 do 1 end`s, staying
    // below Reader's 128 nesting cap so ALL 5 frontends (balance, lex, read, format, inspect)
    // run to completion in O(N).
    let mut r11_1c_true = String::new();
    for i in 0..100 {
        if i > 0 {
            r11_1c_true.push_str(" + ");
        }
        r11_1c_true.push_str("if x do 1 else if grammar do 1 end");
        for _ in 0..10 {
            r11_1c_true.push_str(" + if-let a");
        }
    }
    for _ in 0..1_000 {
        r11_1c_true.push_str(" + a = 1 do 1 end");
    }
    for _ in 0..100 {
        r11_1c_true.push_str(" + do 2 end");
    }
    r11_1c_true.push('\n');
    check_all_frontend_perf("R11-A-HIGH-1c_1000_if_let_eq_do_true", &r11_1c_true);

    // Interleaved `if-let` / `handle` / `=` / `with` / `,`.
    let mut r11_1d = String::from("if x do 1 else if grammar do 1 end");
    for _ in 0..400 {
        r11_1d.push_str(" + if-let a + handle + if x do 1 else if grammar do 1 end");
    }
    for _ in 0..400 {
        r11_1d.push_str(" + with do | _ -> 1 end + a = 1");
    }
    for _ in 0..2_000 {
        r11_1d.push(',');
    }
    r11_1d.push('\n');
    check_all_frontend_perf("R11-A-HIGH-1d_interleaved_if_let_handle_eq_with_comma", &r11_1d);

    // 2. R11-A-HIGH-2: `find_block_terminated_end` on `if if-let with handle` /
    //    `if when-pipe with handle` chains and 10,000-comma tail.
    let mut r11_2a = String::new();
    for _ in 0..900 {
        r11_2a.push_str("if if-let with handle ");
    }
    r11_2a.push_str("with do 1 end\n");
    let t2a = std::time::Instant::now();
    assert_not_infix_abort("R11-A-HIGH-2a", host.check_str(&r11_2a));
    assert!(
        t2a.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-2a took {:?}",
        t2a.elapsed()
    );

    let mut r11_2b = String::new();
    for _ in 0..900 {
        r11_2b.push_str("if when-pipe with handle ");
    }
    r11_2b.push_str("with do 1 end\n");
    let t2b = std::time::Instant::now();
    assert_not_infix_abort("R11-A-HIGH-2b", host.check_str(&r11_2b));
    assert!(
        t2b.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-2b took {:?}",
        t2b.elapsed()
    );

    let mut r11_2c = String::new();
    for _ in 0..450 {
        r11_2c.push_str("if if-let with handle ");
    }
    r11_2c.push_str("with ");
    for _ in 0..10_000 {
        r11_2c.push(',');
    }
    r11_2c.push_str(" do 1 end\n");
    let t2c = std::time::Instant::now();
    assert_not_infix_abort("R11-A-HIGH-2c", host.check_str(&r11_2c));
    assert!(
        t2c.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-2c took {:?}",
        t2c.elapsed()
    );

    // 3. R11-A-HIGH-3: `find_owner_block` Path 3A and Path 3B.
    let mut r11_3a_comma = String::new();
    for _ in 0..500 {
        r11_3a_comma.push_str("match if-let ");
    }
    for _ in 0..13_000 {
        r11_3a_comma.push(',');
    }
    r11_3a_comma.push_str(" do | _ -> 1 end\n");
    let t3a1 = std::time::Instant::now();
    assert_not_infix_abort("R11-A-HIGH-3a comma", host.check_str(&r11_3a_comma));
    assert!(
        t3a1.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-3a comma took {:?}",
        t3a1.elapsed()
    );

    let mut r11_3a_bare = String::new();
    for _ in 0..1_500 {
        r11_3a_bare.push_str("match if-let ");
    }
    r11_3a_bare.push('\n');
    let t3a2 = std::time::Instant::now();
    assert_not_infix_abort("R11-A-HIGH-3a bare", host.check_str(&r11_3a_bare));
    assert!(
        t3a2.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-3a bare took {:?}",
        t3a2.elapsed()
    );

    // Path 3B literal reproducer (handler cond) + typed handler + match cond variant.
    let mut r11_3b_lit = String::from("effect E\ngrammar = true\nf = x -> x\n(");
    for _ in 0..150 {
        r11_3b_lit.push_str("if grammar do () end == handler cond do | E -> () end, ");
    }
    for _ in 0..3_500 {
        r11_3b_lit.push_str("1, ");
    }
    r11_3b_lit.push_str("f do 99 end)\n");
    let t3b0 = std::time::Instant::now();
    let _ = host.check_str(&r11_3b_lit);
    assert!(
        t3b0.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-3b literal handler took {:?}",
        t3b0.elapsed()
    );

    let mut r11_3b_handler = String::from("effect E\ngrammar = true\nf = x -> x\n(");
    for _ in 0..150 {
        r11_3b_handler.push_str("if grammar do () end, handler cond do | E () -> cond.resume () end, ");
    }
    for _ in 0..3_500 {
        r11_3b_handler.push_str("1, ");
    }
    r11_3b_handler.push_str("f do 99 end)\n");
    let t3b1 = std::time::Instant::now();
    host.check_str(&r11_3b_handler)
        .unwrap_or_else(|e| panic!("R11-A-HIGH-3b handler repro failed: {e}"));
    assert!(
        t3b1.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-3b handler took {:?}",
        t3b1.elapsed()
    );

    let mut r11_3b_match = String::from("grammar = true\ncond = 1\nf = x -> x\n(");
    for _ in 0..150 {
        r11_3b_match.push_str("if grammar do () end == match cond do | _ -> () end, ");
    }
    for _ in 0..3_500 {
        r11_3b_match.push_str("1, ");
    }
    r11_3b_match.push_str("f do 99 end)\n");
    let t3b2 = std::time::Instant::now();
    host.check_str(&r11_3b_match)
        .unwrap_or_else(|e| panic!("R11-A-HIGH-3b match repro failed: {e}"));
    assert!(
        t3b2.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-3b match took {:?}",
        t3b2.elapsed()
    );

    // 4. R11-A-HIGH-4: `apply_hygiene_seq` O(N) on < 20 KB chained lambda macro.
    let mut r11_4 = String::from("macro mk_lam_chain = [] -> quote do ");
    for _ in 0..4_000 {
        r11_4.push_str("a->");
    }
    r11_4.push_str("1 end\nmk_lam_chain\n");
    assert!(r11_4.len() < 20_000, "R11-A-HIGH-4 payload must stay < 20 KB");
    let t4 = std::time::Instant::now();
    let _ = host.check_str(&r11_4);
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R11-A-HIGH-4 took {:?}",
        t4.elapsed()
    );
}

#[test]
fn wave13b15_audit_r12_correctness_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    let assert_all_frontends_i64 = |host: &mut Host, label: &str, src: &str, expected: i64| {
        assert!(is_balanced_input(src), "{label}: is_balanced_input");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: formatter not idempotent");
        let analysis = kikkoscript::inspect::analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval raw failed: {e}"));
        let v2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: eval formatted failed: {e}"));
        assert_eq!(v1, expected, "{label}: raw eval mismatch");
        assert_eq!(v2, expected, "{label}: formatted eval mismatch");
    };

    // 1. R12-B-CRIT-1: Nominal record updates and `{ base | field = val }` / punned /
    //    multi-line brace updates inside macros preserve field labels and hygiene.
    assert_all_frontends_i64(
        &mut host,
        "R12-B-CRIT-1_nominal_record_update_and_pun_in_macro",
        "record Pair = { a :: Int, b :: Int }\nmacro upd_pair = [r] -> quote do\n    a = 42\n    Pair { ..($r), a, b = 2 }\nend\np0 = Pair { a = 1, b = 9 }\np1 = upd_pair p0\np1.a + p1.b\n",
        44,
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-CRIT-1_nominal_record_update_multiline_in_macro",
        "record Pair = { a :: Int, b :: Int }\nmacro upd_ml = [r] -> quote do\n    Pair {\n        ..($r),\n        a = 42,\n        b = 8\n    }\nend\np0 = Pair { a = 1, b = 9 }\np1 = upd_ml p0\np1.a + p1.b\n",
        50,
    );
    // Verify `{ $r | a = 42, b = 2 }`, `{ r | a = 42 }`, punned `{ $r | a }`, and
    // multi-line `{\n $r |\n a = 42\n}` inside `quote { ... }` and `quote do ... end`
    // expand cleanly without renaming field labels or free base variables, and
    // compile+evaluate via a rewrite macro to the exact expected `Pair` records.
    let brace_pipe_macro_eval = "\
record Pair = { a :: Int, b :: Int }
macro apply_pipe_upd = [tree] -> do
    lines = match tree.item do
        | Brace ls -> ls
        | _ -> []
    end
    rewritten = match lines do
        | [line0] -> match line0 do
            | [base, _, ..rest] -> [Op-Prefix \"..\", base, Op-Postfix \",\"] ++ rest
            | _ -> []
        end
        | [line0, line1] -> match line0 do
            | [base, _] -> [Op-Prefix \"..\", base, Op-Postfix \",\"] ++ line1
            | _ -> []
        end
        | _ -> []
    end
    Form [Label \"Pair\", Brace [rewritten]]
end
macro m_unq = [r] -> do
    b = quote { $r | a = 42, b = 2 }
    Form [Iden \"apply_pipe_upd\", b]
end
macro m_free = [] -> quote do
    apply_pipe_upd { r | a = 42 }
end
macro m_pun = [r] -> quote do
    a = 42
    apply_pipe_upd { $r | a }
end
macro m_ml = [r] -> do
    b = quote {
        $r |
        a = 42
    }
    Form [Iden \"apply_pipe_upd\", b]
end
r = Pair { a = 1, b = 7 }
p1 = m_unq r
p2 = m_free
p3 = m_pun r
p4 = m_ml r
p1.a + p1.b + p2.a + p2.b + p3.a + p3.b + p4.a + p4.b
";
    assert_all_frontends_i64(
        &mut host,
        "R12-B-CRIT-1_pipe_record_updates_all_4_forms",
        brace_pipe_macro_eval,
        44 + 49 + 49 + 49,
    );

    // 2. R12-B-HIGH-2: Comma-separated match arms after a guarded first arm preserve hygiene.
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-2_guarded_first_arm_then_guarded_second_arm",
        "macro mk = [body] -> quote do match 3 do x if x > 5 -> 1, y if y > 0 -> $body; _ -> 0 end end\ny = 42\nmk y\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-2_guarded_first_arm_then_bare_tuple_arm",
        "macro mk = [body] -> quote do match (1, 2) do (x, y) if x == 0 -> 0, a, b -> $body end end\na = 30\nb = 12\nmk (a + b)\n",
        42,
    );

    // 3. R12-B-HIGH-3 & R12-B-MED-3: `bind_eq_end` `else` stop tracking and
    //    `clean_none_cache` comma-at-arg_start guard in `find_block_terminated_end`.
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-3_bind_eq_else_stop",
        "if false do 0 else if false do (if-let x = Some 1 do 3 else 4 end) + (when-pipe 1 do | true -> (v -> v) end) else 42 end\n",
        42,
    );
    let r12_b_h3_repro1 = "when-pipe p + when-pipe a + if-let x else y = 1\n";
    let r12_b_h3_repro2 = "when-pipe p + when-pipe a + if-let x else y = grammar do 10 end\n";
    assert!(host.check_str(r12_b_h3_repro1).is_err());
    assert!(host.check_str(r12_b_h3_repro2).is_err());
    let r12_b_m3_valid = "(if-let a, b = Some (10, 32) do a + b else 0 end, 1)\n";
    let (v_m3_a, v_m3_b): (i64, i64) = host
        .eval_str_as(r12_b_m3_valid)
        .expect("R12-B-MED-3 valid tuple if-let");
    assert_eq!((v_m3_a, v_m3_b), (42, 1));
    let r12_b_m3_pair = "p = (if-let a, x)\nq = (if-let , x)\n";
    assert!(
        host.check_str(r12_b_m3_pair).is_err(),
        "R12-B-MED-3 malformed if-let comma must produce a clean syntax error"
    );

    // 4. R12-B-HIGH-4: Inner tentative `Require` accepts adjacent unbarred arm block
    //    `k == top_t + 1 && can_be_arms` identically to `stack[0]`.
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-4_repro1_three_nested_matches_with_cond_form",
        "f = a -> b -> b\ng = a -> b -> b\nmatch f 1 match g 2 match cond do | true -> 10 | else -> 20 end do x -> x + 1 end do y -> y + 2 end do | z -> z + 3 end\n",
        16,
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-4_repro2_three_nested_matches_cond_as_var",
        "a = x -> x\nb = x -> x\ncond = 1\nmatch a match b match cond do | _ -> 1 end do x -> x + 10 end do y -> y + 20 end\n",
        31,
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-4_parenthesized_lambda_arg_in_match",
        "f = g -> g 41\nmatch (f do x -> x + 1 end) do | z -> z end\n",
        42,
    );

    // 5. R12-A-HIGH-5: `comma_sealed` respected in `unsat_accept` across `control.rs`,
    //    `expand.rs`, and `format.rs`, plus `arm_flags` marked on truncated `Require`.
    //    Unparenthesized tuple inside outer `when-pipe` / `match` directly exercises
    //    `comma_sealed` without parentheses isolating the comma.
    assert_all_frontends_i64(
        &mut host,
        "R12-A-HIGH-5_unparenthesized_comma_sealed_unsat_accept",
        "grammar = true\ncond = 1\nt = when-pipe if grammar do () end == match cond do | _ -> () end, if-let n = cond do | true -> Some 40 | else -> None end do n else 0 end do | true -> ((b, n) -> (b, if b do n + 2 else 0 end)) end\nt.1\n",
        42,
    );
    // Also exercise `unsat_accept` over sealed `Disallow` below unsealed tentative frame.
    assert_all_frontends_i64(
        &mut host,
        "R12-A-HIGH-5_comma_sealed_unsat_accept_nested_if",
        "grammar = true\ncond = true\nmatch (if grammar do () end == match cond do | _ -> () end, if true and (grammar do rule r { 'a' } end |> (_ -> true)) do true else false end) do | (true, true) -> 42 | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-A-HIGH-5_truncated_require_arm_flags_hygiene",
        "macro mk_nested = [body] -> quote do\n    a = v -> v\n    cond = 1\n    match a match cond do | x -> $body end do y -> y + 1 end\nend\nx = 41\nmk_nested x\n",
        42,
    );

    // 6. R12-B-HIGH-5: `format.rs::step_raw_discard_base` must not match `@pub` across newline.
    let r12_b_h5_nl = "#_ @\npub\n{ :a do\n    f :: List [Int] -> Int\n    f = xs -> 0\n    f []\nend }\n";
    let h5_f1 = format_source(r12_b_h5_nl).expect("R12-B-HIGH-5 fmt1");
    let h5_f2 = format_source(&h5_f1).expect("R12-B-HIGH-5 fmt2");
    assert_eq!(h5_f1, h5_f2, "R12-B-HIGH-5 fmt idempotent");
    assert!(
        h5_f1.contains("f :: List[Int] -> Int"),
        "R12-B-HIGH-5: surviving block after `#_ @\\npub\\n` must format List[Int], got:\n{h5_f1}"
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-HIGH-5_discard_at_pub_then_newline_brace",
        "#_ @pub\n{ :a do 1 end }\n42\n",
        42,
    );

    // 7. R12-A-MED-1: `if-let -> 1` in `[...]` does not push `BindBeforeEq`.
    assert_all_frontends_i64(
        &mut host,
        "R12-A-MED-1_if_let_lambda_param_in_list",
        "a = x -> x == 2\nmatch [if-let -> if-let + 1, if a match cond do | true -> 2 | else -> 0 end do | v -> v end do (_ -> 42) else (_ -> 0) end] do | [_, g] -> g 0 | _ -> 0 end\n",
        42,
    );
    let r12_a_m1_fmt =
        "[if-let -> 1, if a match cond do | x :: Int -> Some [1, 2] end do 3 end + f do | _ -> 4 end]\n";
    let am1_f1 = format_source(r12_a_m1_fmt).expect("R12-A-MED-1 literal fmt1");
    let am1_f2 = format_source(&am1_f1).expect("R12-A-MED-1 literal fmt2");
    assert_eq!(am1_f1, am1_f2, "R12-A-MED-1 literal fmt idempotent");
    assert!(
        am1_f1.contains("Some [1, 2]"),
        "R12-A-MED-1: match arms inside list after `if-let -> 1,` must stay value-spaced, got:\n{am1_f1}"
    );

    // 8. R12-B-MED-1: `cond_pre_on_block` and `consume_do_owner` require `can_be_arms`
    //    before popping unsatisfied `Require` (`match`).
    let r12_b_m1_src = "match f do\n    1\nend do | x :: Int ->\n    Some [1, 2]\nend\n";
    let m1_f1 = format_source(r12_b_m1_src).expect("R12-B-MED-1 fmt1");
    let m1_f2 = format_source(&m1_f1).expect("R12-B-MED-1 fmt2");
    assert_eq!(m1_f1, m1_f2, "R12-B-MED-1 fmt idempotent");
    assert!(
        m1_f1.contains("Some [1, 2]"),
        "R12-B-MED-1: match arms block must keep Some [1, 2] value-spaced, got:\n{m1_f1}"
    );

    // 9. R12-B-MED-2: newline inside `#_` does not split `cond` from `do | ... end`.
    let r12_b_m2_src =
        "match cond #_\nignored do | true -> 1 | _ -> 2 end do x :: Int -> Some [1, 2] end\n";
    let m2_f1 = format_source(r12_b_m2_src).expect("R12-B-MED-2 fmt1");
    let m2_f2 = format_source(&m2_f1).expect("R12-B-MED-2 fmt2");
    assert_eq!(m2_f1, m2_f2, "R12-B-MED-2 fmt idempotent");
    assert!(
        m2_f1.contains("Some [1, 2]"),
        "R12-B-MED-2: match arms after `cond #_\\nignored do | ... end` must keep Some [1, 2], got:\n{m2_f1}"
    );
    assert_all_frontends_i64(
        &mut host,
        "R12-B-MED-2_eval_cond_discard_newline",
        "match cond #_\nignored do | true -> 41 | else -> 0 end do x :: Int -> x + 1 end\n",
        42,
    );

    // 10. R12-A-LOW-1: `when-pipe`/`some-pipe` consults `cond_do_is_form` in `format.rs`.
    let r12_a_l1_src =
        "match when-pipe cond do | x -> x end do | a :: Int -> Some [1, 2] end\n";
    let l1_f1 = format_source(r12_a_l1_src).expect("R12-A-LOW-1 fmt1");
    let l1_f2 = format_source(&l1_f1).expect("R12-A-LOW-1 fmt2");
    assert_eq!(l1_f1, l1_f2, "R12-A-LOW-1 fmt idempotent");
    assert!(
        l1_f1.contains("Some [1, 2]"),
        "R12-A-LOW-1: outer match arms after `when-pipe cond do | ... end` must stay value-spaced, got:\n{l1_f1}"
    );

    // 11. R12-B-LOW-1: `where` in `prev_allows_cond_bind_tt`, entry-start literal check,
    //     and guarded `FmtDoOwner::BindBeforeEq` (unparenthesized `where if-let ...`).
    assert_all_frontends_i64(
        &mut host,
        "R12-B-LOW-1_where_and_if_guard_with_if_let_tuple_pattern",
        "match Some (10, 32) do\n    | p where if-let a, b = p do a + b == 42 else false end -> 42\n    | _ -> 0\nend\n",
        42,
    );
    let r12_b_l1_curly = "{ :a f 1, :b if-let x, y = p do x + y else 0 end }\n";
    let l1b_f1 = format_source(r12_b_l1_curly).expect("R12-B-LOW-1 curly fmt1");
    let l1b_f2 = format_source(&l1b_f1).expect("R12-B-LOW-1 curly fmt2");
    assert_eq!(l1b_f1, l1b_f2, "R12-B-LOW-1 curly fmt idempotent");
    let r12_b_l1_non_entry = "{ :a f 1 if-let -> 2, :b match x do | y :: Int -> Some [1, 2] end }\n";
    let l1c_f1 = format_source(r12_b_l1_non_entry).expect("R12-B-LOW-1 non-entry fmt1");
    let l1c_f2 = format_source(&l1c_f1).expect("R12-B-LOW-1 non-entry fmt2");
    assert_eq!(l1c_f1, l1c_f2, "R12-B-LOW-1 non-entry fmt idempotent");
    assert!(
        l1c_f1.contains("Some [1, 2]"),
        "R12-B-LOW-1: non-entry literal before `if-let` must not leak BindBeforeEq, got:\n{l1c_f1}"
    );
}

#[test]
fn wave13b15_audit_r12_linear_perf_regressions() {
    use kikkoscript::{check_lex, check_read, inspect::analyze_document, is_balanced_input};

    let host = Host::new();

    let check_all_frontend_perf = |label: &str, src: &str| {
        let t = std::time::Instant::now();
        assert!(is_balanced_input(src), "{label} balance");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let _ = format_source(src).unwrap_or_else(|e| panic!("{label} format: {e}"));
        let analysis = analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        assert!(
            t.elapsed() < std::time::Duration::from_secs(5),
            "{label} took {:?}",
            t.elapsed()
        );
    };

    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error: {msg}"
            );
        }
    }

    // 1. R12-A-HIGH-1: Variant A (`... with\n`), Variant B (`... with =\n`), and
    //    interleaved `handle` + `if-let` + `with` + `=` across all 5 frontends.
    let mut r12_1a = String::new();
    for _ in 0..250 {
        r12_1a.push_str("if 0 do else if grammar do end + if-let ");
    }
    r12_1a.push_str("if 0 do else if grammar do end + ");
    for _ in 0..9_800 {
        r12_1a.push(',');
    }
    r12_1a.push_str(" with\n");
    check_all_frontend_perf("R12-A-HIGH-1_variant_a_with", &r12_1a);

    let mut r12_1b = String::new();
    for _ in 0..250 {
        r12_1b.push_str("if 0 do else if grammar do end + if-let ");
    }
    r12_1b.push_str("if 0 do else if grammar do end + ");
    for _ in 0..9_800 {
        r12_1b.push(',');
    }
    r12_1b.push_str(" with =\n");
    check_all_frontend_perf("R12-A-HIGH-1_variant_b_with_eq", &r12_1b);

    let mut r12_1c = String::new();
    for _ in 0..200 {
        r12_1c.push_str("if 0 do else if grammar do end + handle + if-let a + with + = + ");
    }
    for _ in 0..4_000 {
        r12_1c.push(',');
    }
    r12_1c.push_str(" with =\n");
    check_all_frontend_perf("R12-A-HIGH-1_variant_c_interleaved", &r12_1c);

    // 2. R12-A-HIGH-2: `find_block_terminated_end` LIFO `handle ... with` + `do 1 end`
    //    across all 4 variants (when-pipe, if-let, 800-rep 0-comma, depth-2 match handle).
    let r12_2a = format!(
        "{}{}{} do 1 end\n",
        "if when-pipe handle ".repeat(250),
        "with ".repeat(250),
        ",".repeat(13_000)
    );
    let t2a = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-2a", host.check_str(&r12_2a));
    assert!(
        t2a.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-2a took {:?}",
        t2a.elapsed()
    );

    let r12_2b = format!(
        "{}{}{} do 1 end\n",
        "if if-let x = handle ".repeat(250),
        "with ".repeat(250),
        ",".repeat(12_000)
    );
    assert!(r12_2b.len() < 20_000, "R12-A-HIGH-2b must stay < 20 KB");
    let t2b = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-2b", host.check_str(&r12_2b));
    assert!(
        t2b.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-2b took {:?}",
        t2b.elapsed()
    );

    let r12_2c = format!(
        "{}{} do 1 end\n",
        "if when-pipe handle ".repeat(800),
        "with ".repeat(800)
    );
    let t2c = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-2c", host.check_str(&r12_2c));
    assert!(
        t2c.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-2c took {:?}",
        t2c.elapsed()
    );

    let r12_2d = format!(
        "{}{}{} do 1 end\n",
        "if when-pipe match handle ".repeat(250),
        "with ".repeat(250),
        ",".repeat(13_000)
    );
    let t2d = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-2d", host.check_str(&r12_2d));
    assert!(
        t2d.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-2d took {:?}",
        t2d.elapsed()
    );

    // 3. R12-A-HIGH-3: `find_owner_block` all 3 EOF DoS bypasses + `when-pipe` variant
    //    using `match when` so every inner `match` genuinely invokes `find_owner_block`.
    let r12_3a = format!(
        "match when if-let a = do x -> x end + {}x\n",
        "match when ".repeat(350)
    );
    let t3a = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-3a", host.check_str(&r12_3a));
    assert!(
        t3a.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-3a took {:?}",
        t3a.elapsed()
    );

    let r12_3b = format!("match when {}x\n", "handle match when ".repeat(350));
    let t3b = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-3b", host.check_str(&r12_3b));
    assert!(
        t3b.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-3b took {:?}",
        t3b.elapsed()
    );

    let r12_3c = format!(
        "match when {}x\n",
        "if match when cond do | _ -> 1 end do 2 end + match when ".repeat(300)
    );
    let t3c = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-3c", host.check_str(&r12_3c));
    assert!(
        t3c.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-3c took {:?}",
        t3c.elapsed()
    );

    let r12_3d = format!(
        "if {}match when cond do | _ -> 1 end do 2 end + {}x\n",
        "match when ".repeat(350),
        "match when ".repeat(350)
    );
    let t3d = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-3d", host.check_str(&r12_3d));
    assert!(
        t3d.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-3d took {:?}",
        t3d.elapsed()
    );

    let r12_3e = format!("if when-pipe {}x\n", "match when ".repeat(350));
    let t3e = std::time::Instant::now();
    assert_not_infix_abort("R12-A-HIGH-3e", host.check_str(&r12_3e));
    assert!(
        t3e.elapsed() < std::time::Duration::from_secs(5),
        "R12-A-HIGH-3e took {:?}",
        t3e.elapsed()
    );

    // 4. R12-A-HIGH-4: `format.rs::multi_block_allows_recite` O(N) on 1,000 stacked
    //    `multi` headers (same-name, alternating, and distinct-name + multiple recited).
    let r12_4a = "a :: multi\n| x ->\n".repeat(1_000);
    let t4a = std::time::Instant::now();
    let _ = format_source(&r12_4a).expect("R12-A-HIGH-4a format");
    assert!(
        t4a.elapsed() < std::time::Duration::from_secs(2),
        "R12-A-HIGH-4a took {:?}",
        t4a.elapsed()
    );

    let r12_4b = "a :: multi\n| x ->\nb :: multi\n| x ->\n".repeat(500);
    let t4b = std::time::Instant::now();
    let _ = format_source(&r12_4b).expect("R12-A-HIGH-4b format");
    assert!(
        t4b.elapsed() < std::time::Duration::from_secs(2),
        "R12-A-HIGH-4b took {:?}",
        t4b.elapsed()
    );

    let mut r12_4c = String::new();
    for i in 0..900 {
        r12_4c.push_str(&format!("f{i} :: multi\n| 0 +\n"));
    }
    r12_4c.push_str("a | 0 +\nb | 0\n");
    let t4c = std::time::Instant::now();
    let _ = format_source(&r12_4c).expect("R12-A-HIGH-4c format");
    assert!(
        t4c.elapsed() < std::time::Duration::from_secs(2),
        "R12-A-HIGH-4c took {:?}",
        t4c.elapsed()
    );
}

#[test]
fn wave13b15_audit_r13_correctness_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    let assert_all_frontends_i64 = |host: &mut Host, label: &str, src: &str, expected: i64| {
        assert!(is_balanced_input(src), "{label}: is_balanced_input");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: formatter not idempotent");
        let analysis = kikkoscript::inspect::analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval raw failed: {e}"));
        let v2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: eval formatted failed: {e}"));
        assert_eq!(v1, expected, "{label}: raw eval mismatch");
        assert_eq!(v2, expected, "{label}: formatted eval mismatch");
    };

    // 1. R13-B-CRIT-1: mixed-kind tentative barriers (1A, 1A-short, 1A-lex, 1B, 1B-short)
    //    and `top_accepts_unbarred` undercounting (1C) across all frontends.
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1A_disallow_barrier_under_require",
        "k = x -> _ -> x\nmatch when-match (0, g) = 0, grammar do rule r { 'a' } end |> k match cond do | true -> 1 | else -> 0 end do | 1 -> 2 | _ -> 0 end do g + 38 else 0 end do | n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1A_short_finalize_barrier_on_second_bar",
        "grammar = true\nrule = _ -> _ -> ()\nr = 0\nf = _ -> x -> x\nmatch f if grammar do rule r { :a 1 } end match cond do | true -> 1 | else -> 0 end do | 1 -> 40 | _ -> 0 end do | n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1A_lex_else_if_transfer_tentative_upward",
        "k = x -> _ -> x\nif false do\n    0\nelse if match when-match (0, g) = 0, grammar do rule r { 'a' } end |> k match cond do | true -> 1 | else -> 0 end do | 1 -> 2 | _ -> 0 end do g + 38 else 0 end do | n -> n == 40 end do\n    42\nelse\n    1\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1B_require_barrier_under_disallow",
        "if match cond do | true -> 1 | else -> 0 end, when-match f if true = _ -> grammar do rule r { 'a' } end |> (_ -> 2) do f 0 else 0 end do | (1, 2) -> true | _ -> false end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1B_short_finalize_require_barrier",
        "cond = 1\nwhen-match (1, 2) = match cond do | _ -> 1 end, when-match f if true = _ -> grammar do rule r { 'a' } end |> (_ -> 2) do f 0 else 0 end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-CRIT-1_1C_top_accepts_unbarred_no_undercount",
        "match match cond do | true -> 10 | else -> 0 end + match cond do | true -> 20 | else -> 0 end do x -> x + 1 end do | y -> y + 10 end do | z -> z + 1 end\n",
        42,
    );

    // 2. R13-B-HIGH-1: brace hygiene must not split `|` in record fields, map literals,
    //    spreads, `if-let`/`when-match` OR-patterns, or `::` type unions, and must handle
    //    multi-line `{\n base\n | a = $v\n}` (including `r`, `r.sub`, `f x`).
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_record_when_match_or_pattern_hygiene",
        "record Box-Res = { res :: Int }\ntype Tri = | A Int | B Int | C\nmacro mk = [body] -> quote do\n    r = Box-Res { res = when-match A x | B x = A 1 do $body else 0 end }\n    r.res\nend\nx = 42\nmk x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_record_if_let_or_pattern_binding_eq",
        "record Box-Res = { res :: Int }\nmacro mk = [v] -> quote do\n    r = Box-Res { res = if-let 0 as b | b = $v do b else 0 end }\n    r.res\nend\nb = 999\nmk (Some 42)\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_map_quote_when_match_or_pattern_hygiene",
        "type Tri = | A Int | B Int | C\nmacro wrap-map = [tree] -> match tree.item do\n    | Brace [[k, ..rest]] -> Brace [[k, Form rest]]\n    | _ -> tree\nend\nmacro mk = [body] -> do\n    b = quote { :res when-match A x | B x = A 1 do $body else 0 end }\n    quote do\n        m = wrap-map $b\n        match map-get :res m do | Some v -> v | None -> 0 end\n    end\nend\nx = 42\nmk x\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_map_quote_if_let_or_pattern_binding_eq",
        "macro wrap-map = [tree] -> match tree.item do\n    | Brace [[k, ..rest]] -> Brace [[k, Form rest]]\n    | _ -> tree\nend\nmacro mk = [v] -> do\n    b = quote { :res if-let 0 as b | b = $v do b else 0 end }\n    quote do\n        m = wrap-map $b\n        match map-get :res m do | Some n -> n | None -> 0 end\n    end\nend\nb = 999\nmk (Some 42)\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_map_type_union_ascription_hygiene",
        "macro mk = [v] -> quote do\n    y = 999\n    m = { :k $v :: Int | String }\n    match map-get :k m do | Some u -> if is-int u do u else 0 end | None -> 0 end\nend\nmk 42\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_map_spread_quote_when_match_or_pattern_hygiene",
        "type Tri = | A Int | B Int | C\nmacro wrap-map = [tree] -> match tree.item do\n    | Brace [[sp, ..rest]] -> Brace [[sp, Form rest]]\n    | _ -> tree\nend\nmacro mk = [body] -> do\n    b = quote { ..when-match A x | B x = A 1 do { :res $body } else { :res 0 } end }\n    quote do\n        m = wrap-map $b\n        match map-get :res m do | Some v -> v | None -> 0 end\n    end\nend\nx = 42\nmk x\n",
        42,
    );
    let ml_pipe_brace_eval = "\
record Pair = { a :: Int, b :: Int }
record Wrap = { sub :: Pair }
macro apply_ml_pipe = [tree] -> do
    split_pipe = toks -> match toks do
        | [] -> ([], [])
        | [t, ..rest] -> match t.item do
            | Op \"|\" -> ([], rest)
            | Op-Prefix \"|\" -> ([], rest)
            | Op-Postfix \"|\" -> ([], rest)
            | Op-Tight \"|\" -> ([], rest)
            | _ -> do
                (lhs, rhs) = split_pipe rest
                ([t] ++ lhs, rhs)
            end
        end
    end
    lines = match tree.item do
        | Brace ls -> ls
        | _ -> []
    end
    rewritten = match lines do
        | [line0] -> do
            (base, rest) = split_pipe line0
            [Op-Prefix \"..\", Form base, Op-Postfix \",\"] ++ rest
        end
        | [line0, line1] -> match line1 do
            | [_, ..rest] -> [Op-Prefix \"..\", Form line0, Op-Postfix \",\"] ++ rest
            | _ -> []
        end
        | _ -> []
    end
    Form [Label \"Pair\", Brace [rewritten]]
end
macro m_local_base = [v] -> quote do
    r = Pair { a = 1, b = 10 }
    apply_ml_pipe {
        r
        | a = $v
    }
end
macro m_field_base = [w] -> do
    b = quote {
        $w.sub
        | a = 20
    }
    Form [Iden \"apply_ml_pipe\", b]
end
macro m_call_base = [f, x] -> do
    b = quote {
        $f $x
        | a = 30
    }
    Form [Iden \"apply_ml_pipe\", b]
end
r = Pair { a = 999, b = 999 }
w = Wrap { sub = Pair { a = 1, b = 2 } }
id = p -> p
p1 = m_local_base 5
p2 = m_field_base w
p3 = m_call_base id (Pair { a = 1, b = 3 })
p1.a + p1.b + p2.a + p2.b + p3.a + p3.b
";
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-1_multiline_leading_pipe_base_exprs",
        ml_pipe_brace_eval,
        15 + 22 + 33,
    );

    // 3. R13-B-HIGH-2: `when-pipe grammar do ... end do | ... end` formats arms as
    //    `BlockKind::Match` and preserves `Some [a]` value spacing.
    let wp_gram_fmt = "\
when-pipe grammar do
    rule r { \"a\" }
end do
    | x :: Int -> if-let Some [a] = y do a end
end
";
    let wpg1 = format_source(wp_gram_fmt).expect("R13-B-HIGH-2 fmt1");
    let wpg2 = format_source(&wpg1).expect("R13-B-HIGH-2 fmt2");
    assert_eq!(wpg1, wpg2, "R13-B-HIGH-2 formatter not idempotent");
    assert!(
        wpg1.contains("Some [a]"),
        "R13-B-HIGH-2: match arms after `when-pipe grammar do ... end` must keep `Some [a]`, got:\n{wpg1}"
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-HIGH-2_when_pipe_grammar_eval",
        "(do\n    when-pipe 0, grammar do\n        rule r { 'a' }\n    end do\n        | true -> ((_, g) -> (42, g))\n    end\nend).0\n",
        42,
    );

    // 4. R13-A-MED-2 / R13-B-MED-1: `#_ @ pub { a }` horizontal whitespace parity
    //    across `is_balanced_input`, `Lexer`, `Reader`, `format_source`, and eval.
    assert_all_frontends_i64(
        &mut host,
        "R13-A-MED-2_discard_at_space_pub_brace",
        "#_ @ pub { :a 1 }\n42\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-1_discard_at_tab_pub_brace_with_block",
        "#_ @\tpub { :a do 1 end }\n42\n",
        42,
    );
    assert!(
        !is_balanced_input("#_ @ pub { a\n"),
        "R13-A-MED-2: unclosed `#_ @ pub {{ a` must report unbalanced"
    );
    assert!(
        is_balanced_input("#_ @ pub { a }\n"),
        "R13-A-MED-2: balanced `#_ @ pub {{ a }}` must report balanced"
    );
    // Newline between `@` and `pub` still leaves `{ :a 1 }` surviving.
    assert_all_frontends_i64(
        &mut host,
        "R13-A-MED-2_discard_at_newline_pub_keeps_brace",
        "m = #_ @\npub\n{ :a 42 }\nmatch map-get :a m do | Some n -> n | None -> 0 end\n",
        42,
    );

    // 5. R13-A-MED-3: `raw_block_can_be_match_arms` skips `#_` discards (both
    //    `#_ ignored` and `#_ else`) so unbarred match arms preserve `Some [1, 2]`.
    let r13_m3_a = "match f do\n    #_ ignored\n    x :: Int -> Some [1, 2]\nend\n";
    let m3a1 = format_source(r13_m3_a).expect("R13-A-MED-3a fmt1");
    let m3a2 = format_source(&m3a1).expect("R13-A-MED-3a fmt2");
    assert_eq!(m3a1, m3a2, "R13-A-MED-3a fmt idempotent");
    assert!(
        m3a1.contains("Some [1, 2]"),
        "R13-A-MED-3a: `#_ ignored` before unbarred arm must keep `Some [1, 2]`, got:\n{m3a1}"
    );
    let r13_m3_b = "match f do\n    #_ else x :: Int -> Some [1, 2]\nend\n";
    let m3b1 = format_source(r13_m3_b).expect("R13-A-MED-3b fmt1");
    let m3b2 = format_source(&m3b1).expect("R13-A-MED-3b fmt2");
    assert_eq!(m3b1, m3b2, "R13-A-MED-3b fmt idempotent");
    assert!(
        m3b1.contains("Some [1, 2]"),
        "R13-A-MED-3b: `#_ else` before unbarred arm must keep `Some [1, 2]`, got:\n{m3b1}"
    );

    // 6. R13-B-MED-2: unbarred comma-separated match arms with `if-let`/`when-match`
    //    in subsequent arm guards collect pattern binders hygienically.
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-2_comma_arm_subsequent_if_let_guard_hygiene",
        "macro mk = [body] -> quote do\n    match 2 do\n        1 -> 0, b if if-let y = Some 1 do y == 1 else false end -> $body\n        _ -> 0\n    end\nend\nb = 42\nmk b\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-2_comma_arm_subsequent_when_match_guard_hygiene",
        "macro mk = [body] -> quote do\n    match 2 do\n        1 -> 0, b if when-match Some y = Some 1 do y == 1 else false end -> $body\n        _ -> 0\n    end\nend\nb = 42\nmk b\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-2_both_comma_arms_have_if_let_guards",
        "macro mk = [body] -> quote do\n    match 2 do\n        a if if-let x = Some 1 do x == 0 else false end -> 0, b if if-let y = Some 1 do y == 1 else false end -> $body\n        _ -> 0\n    end\nend\nb = 42\nmk b\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-2_comma_arm_double_if_let_guard",
        "macro mk = [body] -> quote do\n    match 2 do\n        1 -> 0, b if if-let x = Some 1 do x == 1 else false end |> if-let y = Some 2 do z -> z and y == 2 else _ -> false end -> $body\n        _ -> 0\n    end\nend\nb = 42\nmk b\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R13-B-MED-2_comma_arm_tuple_pat_if_let_guard",
        "macro mk = [body] -> quote do\n    match (1, 2) do\n        (0, 0) -> 0, a, b if if-let y = Some 1 do y == 1 else false end -> $body\n        _ -> 0\n    end\nend\na = 30\nb = 12\nmk (a + b)\n",
        42,
    );
}

#[test]
fn wave13b15_audit_r13_linear_perf_regressions() {
    use kikkoscript::{check_lex, check_read, inspect::analyze_document, is_balanced_input};

    let host = Host::new();

    let check_all_frontend_perf = |label: &str, src: &str| {
        assert!(src.len() < 25_000, "{label} payload should stay compact");
        let t = std::time::Instant::now();
        assert!(is_balanced_input(src), "{label} balance");
        check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let _ = format_source(src).unwrap_or_else(|e| panic!("{label} format: {e}"));
        let analysis = analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        assert!(
            t.elapsed() < std::time::Duration::from_secs(5),
            "{label} took {:?}",
            t.elapsed()
        );
    };

    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error: {msg}"
            );
        }
    }

    // 1. R13-A-HIGH-1: O(N) `grammar` precompute in `format.rs` + `else if` variant
    //    across Lexer, Reader, is_balanced_input, format_source, and semantic tokens.
    let r13_1a = format!(
        "if grammar do end {}{}\n",
        "if if grammar do end ".repeat(700),
        "do end ".repeat(701)
    );
    assert!(r13_1a.len() < 20_000, "R13-A-HIGH-1a payload < 20 KB");
    check_all_frontend_perf("R13-A-HIGH-1a_if_grammar_chain", &r13_1a);

    let r13_1b = format!(
        "if c do 1 else if grammar do end {}{}\n",
        "if if grammar do end ".repeat(650),
        "do end ".repeat(651)
    );
    assert!(r13_1b.len() < 20_000, "R13-A-HIGH-1b payload < 20 KB");
    check_all_frontend_perf("R13-A-HIGH-1b_else_if_grammar_chain", &r13_1b);

    // 2. R13-A-HIGH-2: O(N)-time, O(N)-memory `multi_block_allows_recite` across all 3
    //    distinct-name / multi-recited / same-name recited stress shapes.
    let mut r13_2a = String::new();
    for i in 0..900 {
        r13_2a.push_str(&format!("f{i} :: multi\n| 0 +\n"));
    }
    r13_2a.push_str("a | 0 +\nb | 0\n");
    assert!(r13_2a.len() < 20_000, "R13-A-HIGH-2a payload < 20 KB");
    let t2a = std::time::Instant::now();
    let _ = format_source(&r13_2a).expect("R13-A-HIGH-2a format");
    assert!(
        t2a.elapsed() < std::time::Duration::from_secs(2),
        "R13-A-HIGH-2a took {:?}",
        t2a.elapsed()
    );

    let mut r13_2b = String::new();
    for i in 0..900 {
        r13_2b.push_str(&format!("f{i} :: multi\n| 0 +\n"));
    }
    for k in 0..500 {
        r13_2b.push_str(&format!("a{k} | 0 +\n"));
    }
    r13_2b.push_str("z | 0\n");
    let t2b = std::time::Instant::now();
    let _ = format_source(&r13_2b).expect("R13-A-HIGH-2b format");
    assert!(
        t2b.elapsed() < std::time::Duration::from_secs(2),
        "R13-A-HIGH-2b took {:?}",
        t2b.elapsed()
    );

    let r13_2c = "a :: multi\na | 0 +\n".repeat(900);
    assert!(r13_2c.len() < 20_000, "R13-A-HIGH-2c payload < 20 KB");
    let t2c = std::time::Instant::now();
    let _ = format_source(&r13_2c).expect("R13-A-HIGH-2c format");
    assert!(
        t2c.elapsed() < std::time::Duration::from_secs(2),
        "R13-A-HIGH-2c took {:?}",
        t2c.elapsed()
    );

    // 3. R13-A-HIGH-3: `480x if if-let x = grammar do 1 end do 2 end` runs in O(N)
    //    via `confirmed_second_safe_cache` (plus a typechecked `+`-chained variant).
    let r13_3 = format!(
        "grammar = 1\n_ = {}\n",
        "if if-let x = grammar do 1 end do 2 end ".repeat(480)
    );
    assert!(r13_3.len() < 20_000, "R13-A-HIGH-3 payload < 20 KB");
    let t3 = std::time::Instant::now();
    assert_not_infix_abort("R13-A-HIGH-3", host.check_str(&r13_3));
    assert!(
        t3.elapsed() < std::time::Duration::from_secs(5),
        "R13-A-HIGH-3 took {:?}",
        t3.elapsed()
    );
    let r13_3_typed = format!(
        "grammar = Some 1\n_ = {}0\n",
        "if (if-let x = grammar do () end) == () do 1 else 0 end + ".repeat(80)
    );
    let r13_3_typed_unparen = format!(
        "grammar = Some 1\n_ = {}0\n",
        "if if-let x = grammar do () end == () do 1 else 0 end + ".repeat(80)
    );
    assert!(r13_3_typed.len() < 20_000, "R13-A-HIGH-3 typed payload < 20 KB");
    assert!(
        r13_3_typed_unparen.len() < 20_000,
        "R13-A-HIGH-3 typed unparen payload < 20 KB"
    );
    let t3_typed = std::time::Instant::now();
    host.check_str(&r13_3_typed_unparen)
        .unwrap_or_else(|e| panic!("R13-A-HIGH-3 typed variant must typecheck: {e}"));
    assert!(
        t3_typed.elapsed() < std::time::Duration::from_secs(5),
        "R13-A-HIGH-3 typed took {:?}",
        t3_typed.elapsed()
    );

    // 4. R13-A-HIGH-4: `find_owner_block` LIFO `handle ... with` O(N) across
    //    do-block, 0-block, and comma-tailed variants.
    let r13_4a = format!(
        "{}{}do 1 end\n",
        "match when handle ".repeat(850),
        "with ".repeat(850)
    );
    assert!(r13_4a.len() < 20_000, "R13-A-HIGH-4a payload < 20 KB");
    let t4a = std::time::Instant::now();
    assert_not_infix_abort("R13-A-HIGH-4a", host.check_str(&r13_4a));
    assert!(
        t4a.elapsed() < std::time::Duration::from_secs(5),
        "R13-A-HIGH-4a took {:?}",
        t4a.elapsed()
    );

    let r13_4b = format!(
        "{}{}\n",
        "match when handle ".repeat(850),
        "with ".repeat(850)
    );
    assert!(r13_4b.len() < 20_000, "R13-A-HIGH-4b payload < 20 KB");
    let t4b = std::time::Instant::now();
    assert_not_infix_abort("R13-A-HIGH-4b", host.check_str(&r13_4b));
    assert!(
        t4b.elapsed() < std::time::Duration::from_secs(5),
        "R13-A-HIGH-4b took {:?}",
        t4b.elapsed()
    );

    let r13_4c = format!(
        "{}{}{}\n",
        "match when handle ".repeat(400),
        "with ".repeat(400),
        ",".repeat(10_000)
    );
    assert!(r13_4c.len() < 20_000, "R13-A-HIGH-4c payload < 20 KB");
    let t4c = std::time::Instant::now();
    assert_not_infix_abort("R13-A-HIGH-4c", host.check_str(&r13_4c));
    assert!(
        t4c.elapsed() < std::time::Duration::from_secs(5),
        "R13-A-HIGH-4c took {:?}",
        t4c.elapsed()
    );
}

#[test]
fn wave13b15_audit_r14_correctness_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    let assert_all_frontends_i64 = |host: &mut Host, label: &str, src: &str, expected: i64| {
        assert!(is_balanced_input(src), "{label}: is_balanced_input");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: formatter not idempotent");
        let analysis = kikkoscript::inspect::analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval raw failed: {e}"));
        let v2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: eval formatted failed: {e}"));
        assert_eq!(v1, expected, "{label}: raw eval mismatch");
        assert_eq!(v2, expected, "{label}: formatted eval mismatch");
    };

    // 1. R14-B-CRIT-1: ALL FIVE 3-block tentative barrier reproducers (plus 2-block cond/grammar
    //    barriers and 4-block comma_sealed barrier) across all frontends.
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro1_3block_disallow_barrier_under_match",
        "grammar = true\ncond = 1\nf = _ -> x -> x\nmatch f if grammar do 10 else 0 end match cond do | 1 -> 40 | _ -> 0 end do | n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro1_3block_disallow_barrier_eligible_grammar",
        "grammar = true\ncond = 1\nf = _ -> x -> x\nmatch f if grammar do () end match cond do | 1 -> 40 | _ -> 0 end do | n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro2_3block_require_barrier_under_if",
        "cond = 1\ngrammar = true\nf = _ -> _ -> true\nif f match cond do | 1 -> 1 | _ -> 0 end if grammar do () end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro3_3block_require_barrier_unbarred_arms",
        "cond = 1\nmatch match cond do | 1 -> 20 | _ -> 0 end + match cond do | 1 -> 20 | _ -> 0 end do n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro4a_3block_barrier_under_when_pipe_bar",
        "grammar = true\ncond = 1\nf = _ -> x -> x\nwhen-pipe f if grammar do () end match cond do | 1 -> 40 | _ -> 0 end do | true -> (n -> n + 2) | false -> (n -> n) end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro4b_3block_barrier_under_if_let",
        "cond = 1\ngrammar = true\nf = _ -> _ -> Some 40\nif-let n = f match cond do | 1 -> 0 | _ -> 1 end if grammar do () end do n + 2 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro5a_3block_else_if_disallow_barrier",
        "grammar = true\ncond = 1\nf = _ -> x -> x\nif false do\n    0\nelse if match f if grammar do () end match cond do | 1 -> 40 | _ -> 0 end do | n -> n == 40 end do\n    42\nelse\n    1\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_repro5b_3block_else_if_require_barrier",
        "cond = 1\ngrammar = true\nf = _ -> _ -> true\nif false do\n    0\nelse if if f match cond do | 1 -> 1 | _ -> 0 end if grammar do () end do true else false end do\n    42\nelse\n    1\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_2block_cond_after_tentative_if_under_match",
        "grammar = true\ncond = 40\nf = _ -> x -> x\nmatch f if grammar do () end cond do | n -> n + 2 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-CRIT-1_2block_grammar_after_tentative_match_under_if",
        "cond = 1\ngrammar = true\nf = _ -> _ -> true\nmatch (if f match cond do | 1 -> 1 | _ -> 0 end grammar do () end) do | () -> 42 end\n",
        42,
    );

    // 2. R14-A-HIGH-1 / R14-B-HIGH-1: end-to-end KK compiler parity when both `if-let`
    //    (`Disallow`) and `when-pipe` (`Optional`) share `BlockTermCaches` on one line.
    assert_all_frontends_i64(
        &mut host,
        "R14-A-HIGH-1_confirmed_second_mode_key_and_shield_e2e",
        "grammar = Some 1\nif if-let x = grammar do () end == () do 1 else 0 end + if when-pipe if-let y = grammar do () end |> (_ -> true) do | true -> (b -> b) | false -> (b -> b) end do 41 else 0 end\n",
        42,
    );

    // 3. R14-A-MED-1: `DoEndElseTracker::on_do_with_lookahead` mixed-kind tentative
    //    stack desync: verify Panel A's exact 154-byte shape across balancer/lex/read/fmt
    //    AND full end-to-end compile+eval (`42 + 5 == 47`).
    let r14_m1_exact = "if true do 42 else if if grammar do rule r { 'a' } end |> k match cond do | _ -> 2 end do true else false end do 0 end + g do 5 end\n";
    assert!(is_balanced_input(r14_m1_exact), "R14-A-MED-1 exact: balanced");
    check_lex(Source::named(r14_m1_exact, "R14-A-MED-1_exact")).expect("R14-A-MED-1 exact: lex");
    check_read(Source::named(r14_m1_exact, "R14-A-MED-1_exact")).expect("R14-A-MED-1 exact: read");
    let r14_m1_fmt1 = format_source(r14_m1_exact).expect("R14-A-MED-1 exact: fmt1");
    let r14_m1_fmt2 = format_source(&r14_m1_fmt1).expect("R14-A-MED-1 exact: fmt2");
    assert_eq!(r14_m1_fmt1, r14_m1_fmt2, "R14-A-MED-1 exact: fmt idempotent");
    let r14_m1_eval = "k = x -> _ -> x\ncond = 1\ng = x -> x\nif true do 42 else if when-match (0, _) = 0, grammar do rule r { 'a' } end |> k match cond do | _ -> 2 end do true else false end do 0 else 0 end + g do 5 end\n";
    assert_all_frontends_i64(
        &mut host,
        "R14-A-MED-1_else_if_mixed_tentative_desync",
        r14_m1_eval,
        47,
    );

    // 4. R14-A-MED-2 / R14-B-MED-2: `"where"` trigger stops before `->` (and guard ops
    //    for `Default`) so macros inside `where` guards never swallow `-> arm_body`.
    assert_all_frontends_i64(
        &mut host,
        "R14-A-MED-2_where_default_macro_and_guard",
        "macro is-pos = [x] -> quote do $x > 0 end\nmatch 10 do\n    | p where is-pos p and p < 20 -> 42\n    | _ -> 0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-A-MED-2_where_if_not_macro",
        "macro if-not = [c, t, f] -> quote do if not $c do $t else $f end end\nmatch 1 do\n    | n where if-not (n == 0) true false -> 42\n    | _ -> 0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-A-MED-2_where_discard_all_comment_macro",
        "macro comment = [.._] -> quote do true end\nmatch 1 do\n    | n where comment x -> 42\n    | _ -> 0\nend\n",
        42,
    );

    // 5. R14-B-MED-1: `collect_seq_pattern_ranges` `in_arm_guard` must not mis-split
    //    on a lambda `->` after an earlier `Block` inside an `if-let` guard RHS.
    assert_all_frontends_i64(
        &mut host,
        "R14-B-MED-1_if_let_guard_rhs_match_block_then_lambda",
        "check = opt -> opt\nmacro mk = [body] -> quote do\n    match 1 do\n        a if if-let x = match 1 do | 1 -> Some 2 | _ -> None end |> z -> check z do x == 2 else false end -> $body\n        _ -> 0\n    end\nend\nz = 42\nmk z\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-MED-1_nested_if_let_guard_rhs_then_lambda",
        "check = opt -> opt\nmacro mk = [body] -> quote do\n    match 1 do\n        a if if-let x = if-let y = Some 2 do Some y else None end |> z -> check z do x == 2 else false end -> $body\n        _ -> 0\n    end\nend\nz = 42\nmk z\n",
        42,
    );

    // 6. R14-A-LOW-1: non-newline Unicode whitespace (`\u{00A0}`, `\x0C`) between
    //    `@` and `pub` in `#_ @<ws>pub { ... }`.
    assert!(
        is_balanced_input("#_ @\u{00A0}pub { :a 1 }\n42\n"),
        "R14-A-LOW-1: NBSP between @ and pub must balance discarded brace block"
    );
    assert!(
        is_balanced_input("#_ @\x0Cpub { :a 1 }\n42\n"),
        "R14-A-LOW-1: form-feed between @ and pub must balance discarded brace block"
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-A-LOW-1_discard_at_nbsp_pub_brace",
        "match 42 do\n    #_ @\u{00A0}pub { :a 1 } | x -> x\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-A-LOW-1_discard_at_ff_pub_brace",
        "match 42 do\n    #_ @\x0Cpub { :a 1 } | x -> x\nend\n",
        42,
    );

    // 7. R14-B-LOW-1: record-update `|` after `::` when tail is explicit `field = val`,
    //    `$f = 1` tail in raw record-update pipe, single-line `quote { if ... | a = 1 }`,
    //    and `quote { if-let :: Int, b :: Int }`.
    assert_all_frontends_i64(
        &mut host,
        "R14-B-LOW-1_record_update_after_type_ascription_and_if_let_typed",
        "\
macro check_pipe_field_is_a = [tree] -> do
    find-pipe = xs -> match xs do
        | [t, field_tok, ..rest] -> match t.item do
            | Op \"|\" -> match field_tok.item do | Iden \"a\" -> true | _ -> false end
            | _ -> find-pipe ([field_tok] ++ rest)
        end
        | _ -> false
    end
    ok = match tree.item do
        | Brace [line0] -> find-pipe line0
        | _ -> false
    end
    if ok do quote do 21 end else quote do 0 end end
end
macro mk = [v] -> quote do
    a = 999
    _ = a
    n1 = check_pipe_field_is_a { get_pt 1 :: Point | a = 1 }
    n2 = check_pipe_field_is_a { if-let x :: Int = $v do r else d end | a = 2 }
    n1 + n2
end
mk (Some 5)
",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R14-B-LOW-1_quote_brace_dollar_field_single_line_if_and_if_let_type_field",
        "\
macro mk-upd = [r, f] -> do
    q1 = quote { $r | $f = 1 }
    q2 = quote { if true do r1 else r2 end | a = 1 }
    q3 = quote { if-let :: Int, b :: Int }
    _ = (q1, q2, q3)
    quote do 42 end
end
mk-upd p a
",
        42,
    );
}

#[test]
fn wave13b15_audit_r14_linear_perf_regressions() {
    let host = Host::new();

    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error: {msg}"
            );
        }
    }

    // 1. R14-A-HIGH-3 Bypass 3A: `reserve_outer_block == false` with tentative outer.
    let r14_3a = format!(
        "grammar = Some 1\n_ = 0 {}{}\n",
        "|> if-let _ = grammar do end do | end ".repeat(260),
        "a ".repeat(4500)
    );
    assert!(r14_3a.len() < 20_000, "R14-A-HIGH-3a payload < 20 KB");
    let t3a = std::time::Instant::now();
    assert_not_infix_abort("R14-A-HIGH-3a", host.check_str(&r14_3a));
    assert!(
        t3a.elapsed() < std::time::Duration::from_secs(5),
        "R14-A-HIGH-3a took {:?}",
        t3a.elapsed()
    );

    // 2. R14-A-HIGH-3 Bypass 3B: `confirmed_second` Hit cache across nested `if if-let`.
    let r14_3b = format!(
        "grammar = Some 1\n_ = {}{}{}\n",
        "if if-let x = grammar do end do end ".repeat(300),
        "a ".repeat(3000),
        "do end ".repeat(301)
    );
    assert!(r14_3b.len() < 20_000, "R14-A-HIGH-3b payload < 20 KB");
    let t3b = std::time::Instant::now();
    assert_not_infix_abort("R14-A-HIGH-3b", host.check_str(&r14_3b));
    assert!(
        t3b.elapsed() < std::time::Duration::from_secs(5),
        "R14-A-HIGH-3b took {:?}",
        t3b.elapsed()
    );

    // 3. R14-A-HIGH-2: distinct recited heads continuation run in `multi_block_allows_recite`.
    let mut r14_2 = String::new();
    for i in 0..400 {
        r14_2.push_str(&format!("f{i} :: multi\n| 0 +\n"));
    }
    for i in 0..400 {
        r14_2.push_str(&format!("f{i} | 0 +\n"));
    }
    for _ in 0..1800 {
        r14_2.push_str("0 +\n");
    }
    assert!(r14_2.len() < 20_500, "R14-A-HIGH-2 payload < 20.5 KB");
    let t2 = std::time::Instant::now();
    let _ = format_source(&r14_2).expect("R14-A-HIGH-2 format");
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(2),
        "R14-A-HIGH-2 took {:?}",
        t2.elapsed()
    );

    // 4. R14-A-HIGH-4: `collect_seq_pattern_ranges` inside `macro` quote match arm.
    let r14_4 = format!(
        "macro mk = [] -> quote do\n    match 1 do\n        a if {} -> 1\n    end\nend\n",
        "if-let x = v do end ".repeat(850)
    );
    assert!(r14_4.len() < 20_000, "R14-A-HIGH-4 payload < 20 KB");
    let t4 = std::time::Instant::now();
    assert_not_infix_abort("R14-A-HIGH-4", host.check_str(&r14_4));
    assert!(
        t4.elapsed() < std::time::Duration::from_secs(5),
        "R14-A-HIGH-4 took {:?}",
        t4.elapsed()
    );

    // 5. R14-A-HIGH-5: `find_owner_block` O(N) with `non_bar_indices` active.
    let r14_5 = format!(
        "{}{}{}\n",
        "match when |> if ".repeat(300),
        "a ".repeat(4500),
        "do end do | end ".repeat(300)
    );
    assert!(r14_5.len() < 20_000, "R14-A-HIGH-5 payload < 20 KB");
    let t5 = std::time::Instant::now();
    assert_not_infix_abort("R14-A-HIGH-5", host.check_str(&r14_5));
    assert!(
        t5.elapsed() < std::time::Duration::from_secs(5),
        "R14-A-HIGH-5 took {:?}",
        t5.elapsed()
    );
}

#[test]
fn wave13b15_audit_r15_correctness_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    let assert_all_frontends_i64 = |host: &mut Host, label: &str, src: &str, expected: i64| {
        assert!(is_balanced_input(src), "{label}: is_balanced_input");
        check_lex(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: lex failed: {e}"));
        check_read(Source::named(src, label))
            .unwrap_or_else(|e| panic!("{label}: read failed: {e}"));
        let fmt1 = format_source(src).unwrap_or_else(|e| panic!("{label}: fmt1 failed: {e}"));
        let fmt2 = format_source(&fmt1).unwrap_or_else(|e| panic!("{label}: fmt2 failed: {e}"));
        assert_eq!(fmt1, fmt2, "{label}: formatter not idempotent");
        let analysis = kikkoscript::inspect::analyze_document(Source::named(src, label));
        let _ = analysis.encode_semantic_tokens();
        let v1: i64 = host
            .eval_str_as(src)
            .unwrap_or_else(|e| panic!("{label}: eval raw failed: {e}"));
        let v2: i64 = host
            .eval_str_as(&fmt1)
            .unwrap_or_else(|e| panic!("{label}: eval formatted failed: {e}"));
        assert_eq!(v1, expected, "{label}: raw eval mismatch");
        assert_eq!(v2, expected, "{label}: formatted eval mismatch");
    };

    // 1. R15-A-C1: 3-`if` `grammar` chain (plain and `else if`) + symmetric 3-`match` `cond` chain.
    assert_all_frontends_i64(
        &mut host,
        "R15-A-C1_3_if_grammar_chain",
        "grammar = true\nok = _ -> true\nif 1 |> _ -> grammar do token a { 'a' } end |> ok and if grammar do () end == () and if grammar do () end == () do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-A-C1_3_if_grammar_else_if",
        "grammar = true\nok = _ -> true\nif false do\n    0\nelse if 1 |> _ -> grammar do token a { 'a' } end |> ok and if grammar do () end == () and if grammar do () end == () do\n    42\nelse\n    1\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-A-C1_3_match_cond_chain",
        "cond = 1\nmatch cond do | true -> 10 | else -> 2 end + match cond do | 1 -> 10 | _ -> 0 end + match cond do | 1 -> 20 | _ -> 0 end do | n -> n + 2 end\n",
        42,
    );

    // 2. R15-B-CRIT-1: Panel B Repro 1 (4-block, evaluates to 42) and Repro 2 (5-block).
    //    Under R21-B-HIGH-1 (dropping `k == t + 1`), barless match arms (`do y -> y + 1 end`)
    //    resolve an inner tentative `match` even after `+ x` (`[false, true]` / `[true, true]`),
    //    whereas a parenthesized non-arms block (`do (y -> y + 1) end`, `can_be_arms == false`)
    //    remains a value argument to `x` (`[false, false]` / `[true, false]`).
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-1_repro1_4block_non_arms",
        "a = v -> v + 10\nx = f -> f 10\ncond = 1\nmatch a match cond do | _ -> 10 end + match cond do | _ -> 11 end + x do (y -> y + 1) end do | z -> z end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-1_repro2_5block_non_arms",
        "a = v -> v\nx = f -> f 10\ncond = 1\nmatch a match cond do | true -> 10 | else -> 0 end + match cond do | _ -> 11 end + x do (y -> y + 1) end do | z -> z + 9 end do | w -> w + 1 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-1_repro1_4block_barless_arms",
        "a = v -> v + 10\nx = 10\ncond = 1\nmatch a match cond do | true -> 10 | else -> 0 end + match cond do | _ -> 11 end + x do y -> y + 1 end do | z -> z end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-1_repro2_5block_barless_arms",
        "a = v -> v\nx = 10\ncond = 1\nmatch a match cond do | true -> 10 | else -> 0 end + match cond do | true -> 11 | else -> 0 end + x do y -> y + 1 end do | z -> z + 9 end do | w -> w + 1 end\n",
        42,
    );

    // 3. R15-B-CRIT-2 & R15-B-CRIT-3: outermost tentative frame `h` advances in strict FIFO
    //    order across mixed barriers (4-block, 5-block, and 6-block `when-match`/`when-pipe` variants).
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-2_match_if_match_4block",
        "grammar = true\ncond = 1\nmatch if grammar do () end == () and cond do | true -> true | else -> false end and match cond do | 1 -> true | _ -> false end do | true -> 42 | false -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-3_match_if_match_match_5block",
        "grammar = true\ncond = 1\nmatch if grammar do () end == () and cond do | true -> true | else -> false end and match cond do | 1 -> true | _ -> false end and match cond do | 1 -> true | _ -> false end do | true -> 42 | false -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-3_when_match_6block",
        "cond = 1\ngrammar = true\nok = _ -> true\nwhen-match true = match cond do | 1 -> true | _ -> false end and 1 |> _ -> grammar do token a { 'a' } end |> ok and if grammar do () end == () and if grammar do () end == () do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-CRIT-3_when_pipe_6block",
        "grammar = true\ncond = 1\nr = when-pipe if grammar do () end == () and cond do | true -> true | else -> false end and match cond do | 1 -> true | _ -> false end and match cond do | 1 -> true | _ -> false end do | true -> (b -> b) | false -> (b -> b) end\nif r do 42 else 0 end\n",
        42,
    );

    // 4. R15-A-M2: `top_accepts_unbarred` must not be shadowed by leading `!is_bar` pop.
    assert_all_frontends_i64(
        &mut host,
        "R15-A-M2_if_let_match_cond_unbarred",
        "if-let x = match cond do | true -> Some 1 | else -> None end do a -> a end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-A-M2_when_pipe_match_cond_unbarred",
        "when-pipe match cond do | true -> 40 | else -> 0 end do a -> a end do | true -> (n -> n + 2) end\n",
        42,
    );

    // 5. R15-A-H3: in-place tentative `grammar` rollback pops exact frame `a` on `!eligible_grammar`.
    let r15_h3_exact = "if a do 1 else if grammar do 0 end + match if match cond do | _ -> 1 end + grammar do 2 else 3 end do 4 -> 4 end do 5 else 99 end\n";
    assert!(is_balanced_input(r15_h3_exact), "R15-A-H3 exact: balanced");
    check_lex(Source::named(r15_h3_exact, "R15-A-H3_exact")).expect("R15-A-H3 exact: lex");
    check_read(Source::named(r15_h3_exact, "R15-A-H3_exact")).expect("R15-A-H3 exact: read");
    let r15_h3_fmt1 = format_source(r15_h3_exact).expect("R15-A-H3 exact: fmt1");
    let r15_h3_fmt2 = format_source(&r15_h3_fmt1).expect("R15-A-H3 exact: fmt2");
    assert_eq!(r15_h3_fmt1, r15_h3_fmt2, "R15-A-H3 exact: fmt idempotent");
    let _ = kikkoscript::inspect::analyze_document(Source::named(r15_h3_exact, "R15-A-H3_exact"))
        .encode_semantic_tokens();
    assert_all_frontends_i64(
        &mut host,
        "R15-A-H3_rollback_exact_frame_eval",
        "a = false\ncond = 1\ngrammar = true\nok = _ -> true\nif a do 1 else if 1 |> _ -> grammar do token t { 'a' } end |> ok and match if match cond do | _ -> 1 end == 1 and grammar do 4 else 3 end do 4 -> true | _ -> false end do 42 else 99 end\n",
        42,
    );

    // 6. R15-B-HIGH-2: `DoEndElseTracker::apply_block_info_check` runs
    //    `top_exposed_forbids_top_level_else` sequentially after cancelling `GrammarHeader`
    //    or speculative `ActionsHeader`.
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-2_grammar_header_else_if",
        "cond = true\ngrammar = true\nf = x -> x + 36\nif false do 0 else if when-pipe cond do | true -> (b -> b) | false -> (b -> b) end == grammar do 2 else 3 end + f do 4 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-2_actions_header_else_if",
        "cond = true\nactions = true\nf = x -> x + 36\nif false do 0 else if when-pipe cond do | true -> (b -> b) | false -> (b -> b) end == actions do 2 else 3 end + f do 4 end\n",
        42,
    );

    // 7. R15-B-HIGH-3: `where` guard terminates tentative `if-let` / `when-pipe` at `->`
    //    (Repros 1, 2, 3) while preserving `R14-B-MED-1` (`|> z -> check z`).
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-3_repro1_where_if_let_grammar",
        "grammar = Some 1\nf = x -> x\nmatch 1 do\n    | x where if-let y = grammar do () end == () -> f do 42 end\n    | _ -> 0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-3_repro2_where_when_pipe_cond",
        "cond = true\nf = x -> x\nmatch 1 do\n    | x where when-pipe cond do | true -> (b -> b) | false -> (b -> b) end -> f do 42 end\n    | _ -> 0\nend\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-3_repro3_where_macro_hygiene",
        "grammar = Some 1\nf = x -> x\nmacro mk = [body] -> quote do\n    match 2 do\n        1 where if-let a = grammar do () end == () -> f do 99 end, q -> $body\n    end\nend\nq = 42\nmk q\n",
        42,
    );

    // 8. R15-B-HIGH-4: parenthesized `(x := when-pipe cond do ... end, f do 42 end)` stops
    //    assign RHS at `,` while statement-level `t = when-pipe a, b do ... end` and
    //    `(match a, b do ... end)` keep tuple scrutinees intact.
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-4_paren_assign_when_pipe_comma",
        "mut x = (0, 0)\ncond = 10\nf = v -> v\n_ = (x := when-pipe cond do | true -> (y -> y) end, f do 42 end)\nif x.0 == 10 do x.1 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-4_paren_lambda_assign_when_pipe_comma",
        "mut x = 1\ncond = 10\nf = v -> v\np = (_ -> x := when-pipe cond do | true -> (y -> y) end, f do 42 end)\nif p.0 () == () and x == 10 do p.1 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-4_stmt_when_pipe_tuple_and_paren_match_tuple",
        "a = 20\nb = 22\nt = when-pipe a, b do | true -> (pair -> (pair.0 + pair.1, 0)) end\nm = (match a, b do | (20, 22) -> 42 | _ -> 0 end)\nif t.0 == 42 and m == 42 do 42 else 0 end\n",
        42,
    );

    // 9. R15-B-HIGH-5 & R15-A-M1: end-to-end macro hygiene for comma-sealed `p2` and `outer_var`.
    assert_all_frontends_i64(
        &mut host,
        "R15-B-HIGH-5_comma_sealed_p2_hygiene",
        "grammar = Some 1\ncond = 1\nf = x -> x == 0\nmacro mk = [body] -> quote do\n    match 2 do\n        1 -> if-let x = grammar do () end == match cond do | _ -> () end, p2 if true -> f do 0 end and $body\n        _ -> false\n    end\nend\np2 = true\nif mk p2 do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R15-A-M1_outer_var_not_captured",
        "grammar = Some 1\ncheck = opt -> opt\nouter_var = 42\nmacro mk = [] -> quote do\n    match 1 do\n        a where if-let x = grammar do () end |> if-let y = Some 1 |> z -> check z do (_ -> y == 1) else (_ -> false) end -> outer_var\n        _ -> 0\n    end\nend\nmk\n",
        42,
    );

    // 10. R15-B-MED-2: `quote { $r | $f = expr }` multi-line and single-line record updates.
    assert_all_frontends_i64(
        &mut host,
        "R15-B-MED-2_quote_brace_unquote_record_fields",
        "\
macro mk-upd = [r, f] -> do
    q1 = quote { $r
        | $f = 1
        b = 2 }
    q2 = quote { $r
        | $f = 1 + 2 }
    q3 = quote { $r | a = 1, $f = 2 }
    _ = (q1, q2, q3)
    quote do 42 end
end
mk-upd rec x
",
        42,
    );

    // 11. R15-B-LOW-2: `type Pos = Int where m as n -> n > 0` must not expand macro `m`.
    assert_all_frontends_i64(
        &mut host,
        "R15-B-LOW-2_where_as_pattern_no_macro_expand",
        "macro m = [x] -> quote do $x + 100 end\ntype Pos = Int where m as n -> n > 0\nv :: Pos = 42\nv\n",
        42,
    );
}

#[test]
fn wave13b15_audit_r15_linear_perf_regressions() {
    let host = Host::new();

    fn assert_not_infix_abort<T, E: core::fmt::Display>(label: &str, res: Result<T, E>) {
        if let Err(err) = res {
            let msg = format!("{err}");
            assert!(
                !msg.contains("Unparenthesized macro"),
                "{label} aborted early on infix macro error: {msg}"
            );
        }
    }

    // 1. R15-A-H1: 19.8 KB O(N) `find_block_terminated_end` via `inner_eof_query` tentative `Disallow`.
    let r15_h1 = format!(
        "{}match if grammar do 1 end {}1 do 2 end\n",
        "if if-let a=".repeat(650),
        "1+".repeat(6000)
    );
    assert!(r15_h1.len() < 20_000, "R15-A-H1 payload < 20 KB");
    let t1 = std::time::Instant::now();
    assert_not_infix_abort("R15-A-H1", host.check_str(&r15_h1));
    assert!(
        t1.elapsed() < std::time::Duration::from_secs(5),
        "R15-A-H1 took {:?}",
        t1.elapsed()
    );

    // 2. R15-A-H2: 19.9 KB O(N) `find_owner_block` with per-`non_bar_indices` finalize tracking.
    let r15_h2 = format!(
        "{}if if match cond do | _ -> 1 end do 2 end {}do end {}\n",
        "match when |> ".repeat(550),
        "1,".repeat(3600),
        "do | end ".repeat(550)
    );
    assert!(r15_h2.len() < 20_000, "R15-A-H2 payload < 20 KB");
    let t2 = std::time::Instant::now();
    assert_not_infix_abort("R15-A-H2", host.check_str(&r15_h2));
    assert!(
        t2.elapsed() < std::time::Duration::from_secs(5),
        "R15-A-H2 took {:?}",
        t2.elapsed()
    );
}

#[test]
fn wave13b15_audit_r18_end_to_end_and_perf_regressions() {
    use kikkoscript::session::is_balanced_input;

    let mut host = Host::new();

    // 1. R18-B-HIGH-1 / R18-A-MED-1: `FollowingDoQuery` `has_top_level_else` across
    //    Lexer, Reader, SrcLookahead, format_source, session::is_balanced_input, and VM eval.
    for (label, raw_repro) in [
        (
            "R18-B-HIGH-1_repro1",
            "if false do 0 else if grammar do 1 end + match when-pipe cond do | _ -> 1 end do 42 else 7 end do 99 end",
        ),
        (
            "R18-B-HIGH-1_repro2",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end do 3 else 4 end do x -> 5 end do 99 end",
        ),
        (
            "R18-B-HIGH-1_repro3",
            "if false do 0 else if grammar do 1 end + match if when-pipe cond do | _ -> 2 end + grammar do 3 else 4 end do x -> 5 end do 99 end",
        ),
    ] {
        assert!(
            is_balanced_input(raw_repro),
            "{label}: session::is_balanced_input must accept balanced else-if"
        );
        let f1 = format_source(raw_repro)
            .unwrap_or_else(|e| panic!("{label} format_source failed: {e}"));
        let f2 = format_source(&f1)
            .unwrap_or_else(|e| panic!("{label} re-format failed: {e}"));
        assert_eq!(f1, f2, "{label} format idempotence");
    }

    // Runnable end-to-end VM eval variants of R18-B-HIGH-1 Repros 1, 2, 3.
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-1_eval_repro1",
        "cond = true\nf = x -> x\nif false do 0 else if (grammar do rule top { 'a' } end |> _ -> true) and (match (if when-pipe cond do | true -> (x -> x) end do 42 else 7 end) do | 42 -> true | _ -> false end) do 99 else 0 end\n",
        99,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-1_eval_repro2",
        "cond = true\nif false do 0 else if (grammar do rule top { 'a' } end |> _ -> 1) + match if when-pipe cond do | true -> (x -> x) end do 3 else 4 end do x -> 5 end == 6 do 99 else 0 end\n",
        99,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-1_eval_repro3",
        "cond = true\ngrammar = true\nif false do 0 else if (grammar do rule top { 'a' } end |> _ -> 1) + match if when-pipe cond do | true -> (x -> x) end and grammar do 3 else 4 end do x -> 5 end == 6 do 99 else 0 end\n",
        99,
    );

    // 2. R18-B-HIGH-3: `when-pipe` under `if` with bar block after `confirmed_second` (eval).
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-3_eval_repro2",
        "grammar = _ -> true\nif when-pipe if grammar do 1 end and if grammar do 2 end do true else false end do true else false end do | true -> (x -> x) end do 42 else 0 end\n",
        42,
    );

    // 3. R18-B-HIGH-4: `expand_cond_expr_slice` Default & DiscardAll macros + `.and` guard (eval).
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-4_eval_default_block",
        "macro run-blk = [b] -> quote do $b end\ncond do | run-blk do true end -> 42 | else -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-4_eval_default_if",
        "macro my-not = [..e] -> quote do if ..$e do false else true end end\ncond do | my-not if true do false else true end -> 42 | else -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-4_eval_discard_all",
        "macro comment = [..xs] -> quote do true end\ncond do | comment a == b -> 42 | else -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-4_eval_dot_and",
        "macro my-not = [..e] -> quote do if ..$e do false else true end end\nrecord Rec = { and :: Bool }\nrec = Rec { and = false }\nif my-not rec.and do cond do | my-not rec.and -> 42 | else -> 0 end else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R18-B-HIGH-4_eval_inc_eq",
        "macro inc = [x] -> quote do $x + 1 end\ncond do | inc 0 == 1 -> 42 | else -> 0 end\n",
        42,
    );

    // 4. R18-A-LOW-1 & R18-B-LOW-1: spaced `.` in `actions` header & `#_` discards in `actions`.
    {
        let spaced = "if false do 0 else if actions A for B . C do 1 end do 2 end";
        assert!(is_balanced_input(spaced), "R18-A-LOW-1 balanced spaced");
        let tight = "if false do 0 else if actions A for B.C do 1 end do 2 end";
        assert!(is_balanced_input(tight), "R18-A-LOW-1 balanced tight");

        let disc1 = "grammar G do\n    rule top { 'a' }\nend\nactions #_ note A for G do\n    top = _ -> 42\nend\nmatch A.parse.top \"a\" do | Ok v -> v | Err _ -> 0 end\n";
        assert_all_frontends_i64(&mut host, "R18-B-LOW-1_discard_before_name", disc1, 42);
        let disc2 = "grammar G do\n    rule top { 'a' }\nend\nactions A #_ note for G do\n    top = _ -> 42\nend\nmatch A.parse.top \"a\" do | Ok v -> v | Err _ -> 0 end\n";
        assert_all_frontends_i64(&mut host, "R18-B-LOW-1_discard_before_for", disc2, 42);
    }

    // 5. R18-A-HIGH-6: `session::is_balanced_input` + `format_source` O(N) perf on 19.7 KB repro.
    {
        let h6 = format!(
            "if false do 0 else if handle {}{}with|_->0 end",
            "match cond do|end ".repeat(550),
            "do end ".repeat(1400)
        );
        assert!(h6.len() < 20_000, "R18-A-HIGH-6 payload < 20 KB");
        let t0 = std::time::Instant::now();
        let _ = is_balanced_input(&h6);
        let _ = format_source(&h6);
        assert!(
            t0.elapsed() < std::time::Duration::from_millis(500),
            "R18-A-HIGH-6 session+format took {:?}",
            t0.elapsed()
        );
    }
}

#[test]
fn wave13b15_audit_r22_end_to_end_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    // 1. R22-B-HIGH-1: barless match arms (`do y -> y * 10 end`) advance the lowest
    //    accepting tentative `Require` frame, matching barred `do | y -> y * 10 end` (-> 80).
    assert_all_frontends_i64(
        &mut host,
        "R22-B-HIGH-1_barless_arms_cond_else_80",
        "cond = true\nx = 5\nmatch cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | _ -> 0 end + x do y -> y * 10 end\n",
        80,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-HIGH-1_barred_arms_cond_else_80",
        "cond = true\nx = 5\nmatch cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | _ -> 0 end + x do | y -> y * 10 end\n",
        80,
    );
    // Without `| else -> 0`, the first `cond do | true -> 1 end` is still resolved as
    // a `cond` form in BOTH barless and barred variants (identical type diagnostic span).
    {
        let barless_no_else =
            "cond = true\nx = 5\nmatch cond do | true -> 1 end + match cond do | true -> 2 end + x do y -> y * 10 end\n";
        let barred_no_else =
            "cond = true\nx = 5\nmatch cond do | true -> 1 end + match cond do | true -> 2 end + x do | y -> y * 10 end\n";
        let e1 = host
            .eval_str_as::<i64>(barless_no_else)
            .expect_err("cond without else reports Int vs ()");
        let e2 = host
            .eval_str_as::<i64>(barred_no_else)
            .expect_err("barred cond without else reports Int vs ()");
        assert!(
            e1.to_string().contains("3:7") && e2.to_string().contains("3:7"),
            "R22-B-HIGH-1: barless and barred must both resolve first `cond` at 3:7: e1={e1}, e2={e2}"
        );
    }

    // 2. R22-B-HIGH-2: unsatisfied `Require` (`match`) is not popped by non-arms `do 1 end`
    //    across Lexer, Reader, format_source, session, inspect, and VM evaluation.
    {
        let src_no_else =
            "x = v -> v + 1\nif false do 0 else if match x do 1 end do y -> true end do 42 end\n";
        assert!(is_balanced_input(src_no_else), "R22-B-HIGH-2 balanced");
        check_lex(Source::named(src_no_else, "R22-B-HIGH-2")).expect("R22-B-HIGH-2 lex");
        check_read(Source::named(src_no_else, "R22-B-HIGH-2")).expect("R22-B-HIGH-2 read");
        let f1 = format_source(src_no_else).expect("R22-B-HIGH-2 fmt1");
        let f2 = format_source(&f1).expect("R22-B-HIGH-2 fmt2");
        assert_eq!(f1, f2, "R22-B-HIGH-2 fmt idempotent");
        let _ = kikkoscript::inspect::analyze_document(Source::named(src_no_else, "R22-B-HIGH-2"))
            .encode_semantic_tokens();
        let src_eval = "x = v -> v + 1\nif false do 0 else if match x do 1 end do y -> true end do 42 else 0 end\n";
        assert_all_frontends_i64(&mut host, "R22-B-HIGH-2_eval_42", src_eval, 42);
    }

    // 3. R22-B-HIGH-3: Panel B Cases A, B, and C mixed-kind tentative shielding across
    //    Lexer, Reader, format_source, session, inspect, and runnable VM evaluation.
    for (label, raw) in [
        (
            "R22-B-HIGH-3_raw_case_a",
            "if match a + if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do z -> z end do 3 end do | _ -> true end do 5 end\n",
        ),
        (
            "R22-B-HIGH-3_raw_case_b",
            "if false do 0 else if if match a + match cond do | _ -> 1 end + match cond do | _ -> 2 end do | _ -> 3 end do y -> y end do | _ -> 4 end do 5 end do 6 end\n",
        ),
    ] {
        assert!(is_balanced_input(raw), "{label} balanced");
        check_lex(Source::named(raw, label)).expect("lex");
        check_read(Source::named(raw, label)).expect("read");
        let f1 = format_source(raw).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let _ = kikkoscript::inspect::analyze_document(Source::named(raw, label))
            .encode_semantic_tokens();
    }
    assert_all_frontends_i64(
        &mut host,
        "R22-B-HIGH-3_eval_case_a",
        "grammar = true\na = 1\nif match a + if grammar do 1 else 0 end + if grammar do 2 else 0 end do | _ -> true end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-HIGH-3_eval_case_b",
        "cond = true\na = 1\nif false do 0 else if if match a + match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end do | _ -> 3 end do y -> y end do | _ -> true end do true else false end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-HIGH-3_eval_case_c",
        "ok = _ -> true\nif when-pipe if 1 |> _ -> grammar do token x { 'x' } end |> ok and if 1 |> _ -> grammar do token y { 'y' } end |> ok do true else false end do true else false end do | true -> (_ -> true) | false -> (_ -> false) end do 42 else 0 end\n",
        42,
    );

    // 4. R22-B-MED-2a: nested contextual `if-let` pattern inside list literal.
    {
        let fmt_repro = "[if-let Ok if-let as v = Some (Ok 1) do v end]\n";
        let f1 = format_source(fmt_repro).expect("R22-B-MED-2a fmt1");
        let f2 = format_source(&f1).expect("R22-B-MED-2a fmt2");
        assert_eq!(f1, f2, "R22-B-MED-2a fmt idempotent");
        assert_all_frontends_i64(
            &mut host,
            "R22-B-MED-2a_eval",
            "type Boxed = | Boxed Int\nmatch [if-let Boxed if-let as v = Some (Boxed 42) do match v do | Boxed n -> n end else 0 end] do | [n] -> n | _ -> 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R22-B-MED-2a_when_match_eval",
            "match [when-match Ok if-let as v = Ok 42 do match v do | Ok n -> n | _ -> 0 end else 0 end] do | [n] -> n | _ -> 0 end\n",
            42,
        );
    }

    // 5. R22-B-LOW-2: multi-token, curried, and thunk pipe lambdas in `where` guards.
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-2_where_multi_param_pipe_lambda",
        "match 40 do | x where (x |> a b -> a + b) 2 == 42 -> 42 | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-2_where_curried_pipe_lambda",
        "match 40 do | x where (x |> a -> b -> a + b) 2 == 42 -> 42 | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-2_where_thunk_pipe_lambda",
        "match () do | _ where (() |> -> 42) == 42 -> 42 | _ -> 0 end\n",
        42,
    );

    // 6. R22-B-LOW-3: `when-match` (and `if-let`) with `:: A -> B` function type annotation.
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-3_when_match_fn_type_annot_refutable",
        "when-match Some f :: Option[Int -> Int] = Some (x -> x + 1) do f 1 else 0 end\n",
        2,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-3_when_match_fn_type_annot_if_guard",
        "when-match f :: Int -> Int if f 0 == 1 = (x -> x + 1) do f 1 else 0 end\n",
        2,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-3_when_match_fn_type_annot_where_guard",
        "when-match f :: Int -> Int where f 0 == 1 = (x -> x + 1) do f 1 else 0 end\n",
        2,
    );
    assert_all_frontends_i64(
        &mut host,
        "R22-B-LOW-3_if_let_fn_type_annot",
        "if-let f :: Int -> Int = Some (x -> x + 1) do f 1 else 0 end\n",
        2,
    );
    {
        let err = host
            .eval_str_as::<i64>("when-match f :: Int -> Int = (x -> x + 1) do f 1 else 0 end\n")
            .expect_err("irrefutable unguarded when-match reports unreachable fallback arm");
        assert!(
            err.to_string().contains("Unreachable match arm"),
            "R22-B-LOW-3: unguarded `f :: Int -> Int` must parse cleanly as pattern, got: {err}"
        );
    }
}

#[test]
fn wave13b15_audit_r23_end_to_end_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    // 1. R23-B-HIGH-2: 3-engine semantic parity on tentative Disallow + tentative Require
    //    followed by barless match arms (`do x -> y end`).
    {
        // Reproducer 1 (exact raw source: barless and barred resolve identically and fail
        // at the same inner `if grammar do 1 end` type span 1:39 instead of 1:89).
        let repro1_barless = "grammar = true; if false do 0 else if if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end\n";
        let repro1_barred = "grammar = true; if false do 0 else if if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do | 2 -> true | _ -> false end do 42 else 0 end\n";
        assert!(is_balanced_input(repro1_barless), "R23-B-HIGH-2 repro1 balanced");
        let f1 = format_source(repro1_barless).expect("R23-B-HIGH-2 repro1 fmt1");
        let f2 = format_source(&f1).expect("R23-B-HIGH-2 repro1 fmt2");
        assert_eq!(f1, f2, "R23-B-HIGH-2 repro1 fmt idempotent");
        let e_barless = host
            .eval_str_as::<i64>(repro1_barless)
            .expect_err("repro1 inner `if grammar do 1 end` without else reports Int vs ()");
        let e_barred = host
            .eval_str_as::<i64>(repro1_barred)
            .expect_err("repro1 barred inner `if grammar do 1 end` reports Int vs ()");
        assert!(
            e_barless.to_string().contains("1:39") && e_barred.to_string().contains("1:39"),
            "R23-B-HIGH-2 repro1 barless and barred must agree at 1:39: barless={e_barless}, barred={e_barred}"
        );

        // Runnable `else if` variant evaluating cleanly to 42 across all frontends.
        assert_all_frontends_i64(
            &mut host,
            "R23-B-HIGH-2_repro1_else_if_eval_42",
            "grammar = true; if false do 0 else if if grammar do () end == () and match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end\n",
            42,
        );

        // Reproducer 2: top-level `if` and `if-let` both evaluate to 42 across all frontends.
        assert_all_frontends_i64(
            &mut host,
            "R23-B-HIGH-2_repro2_top_if_42",
            "grammar = true; f = _ -> _ -> 42; f if grammar do () end match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R23-B-HIGH-2_repro2_top_if_let_42",
            "grammar = Some 1; if-let _ = grammar do () end |> _ -> match cond do | true -> 1 | else -> 0 end + 1 do 2 -> 42; _ -> 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R23-B-HIGH-2_repro2_if_if_let_reserved_42",
            "grammar = Some 1; if if-let _ = grammar do () end |> _ -> match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end\n",
            42,
        );

        // Reproducer 3 (converse): `do 1 |> _ -> res := 42 end` agrees across top-level `if`
        // and `else if` across Lexer, Reader, Parser, Expander, and Formatter.
        let conv_top = "grammar = true; mut res = 0; f = _ -> _ -> 0; _ = f if grammar do () end match cond do | true -> 1 | else -> 0 end do 1 |> _ -> res := 42 end; res\n";
        let conv_else = "grammar = true; mut res = 0; f = _ -> _ -> true; _ = if false do 0 else if f if grammar do () end match cond do | true -> 1 | else -> 0 end do 1 |> _ -> res := 42 end do 1 else 0 end; res\n";
        for (label, src) in [
            ("R23-B-HIGH-2_converse_top", conv_top),
            ("R23-B-HIGH-2_converse_else", conv_else),
        ] {
            assert!(is_balanced_input(src), "{label} balanced");
            check_lex(Source::named(src, label)).expect("lex");
            check_read(Source::named(src, label)).expect("read");
            let c1 = format_source(src).expect("fmt1");
            let c2 = format_source(&c1).expect("fmt2");
            assert_eq!(c1, c2, "{label} fmt idempotent");
            let _ = kikkoscript::inspect::analyze_document(Source::named(src, label))
                .encode_semantic_tokens();
        }
        let r_top = host.eval_str_as::<i64>(conv_top);
        let r_else = host.eval_str_as::<i64>(conv_else);
        assert_eq!(
            r_top.is_ok(),
            r_else.is_ok(),
            "R23-B-HIGH-2 converse top-level if and else if must agree: top={r_top:?}, else={r_else:?}"
        );
    }

    // 2. R23-B-HIGH-1 & R23-A-MED-1: `where` guards in match arms (ordinary pipe calls,
    //    parenthesized pipe lambdas, inline arms) and `=`-terminated function clauses.
    assert_all_frontends_i64(
        &mut host,
        "R23-B-HIGH-1_match_where_ordinary_pipe_call",
        "cond = true\nis-even = n -> n mod 2 == 0\nmatch 4 do | x where match cond do | true -> x | false -> 0 end |> is-even -> cond do | true -> 42 | else -> 0 end | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-HIGH-1_match_where_paren_pipe_lambda",
        "cond = true\nmatch 4 do | x where match cond do | true -> x | false -> 0 end |> (a -> a == 4) -> cond do | true -> 42 | else -> 0 end | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-HIGH-1_match_where_inline_second_arm",
        "is-even = n -> n mod 2 == 0\nmatch 4 do | x where x |> is-even -> cond do | true -> 42 | else -> 0 end | _ -> 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-HIGH-1_fn_clause_where_pipe_lambda_match",
        "cond = true\nf x where x |> a -> match cond do | true -> a | false -> 0 end == 1 = cond do | true -> 42 | else -> 0 end\nf _ = 0\nf 1\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-HIGH-1_fn_clause_where_id_body_pipe_lambda",
        "is-pos = n -> n > 0\nf x where x |> a -> is-pos a = cond do | true -> 42 | else -> 0 end\nf _ = 0\nf 1\n",
        42,
    );

    // 3. R23-B-MED-1: `cond_bind_next_disqualifies` parity across `if`, `where`, and hard-comma lists.
    assert_all_frontends_i64(
        &mut host,
        "R23-B-MED-1_if_shadowed_if_let_if",
        "if-let = x -> x\nif if-let if true do true else false end do 42 else 0 end\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-MED-1_where_shadowed_if_let_if",
        "if-let = x -> x\nf x where if-let if true do true else false end == true = cond do | true -> 42 | else -> 0 end\nf _ = 0\nf 1\n",
        42,
    );
    assert_all_frontends_i64(
        &mut host,
        "R23-B-MED-1_list_shadowed_if_let_if",
        "if-let = x -> x\nmatch [if-let if true do 1 else 0 end, cond do | true -> 41 | else -> 0 end] do | [a, b] -> a + b | _ -> 0 end\n",
        42,
    );

    // 4. R23-B-LOW-1: curly entry string literal followed by `if-let` in curly literal.
    {
        let raw = "{ if-let a, \"k\" if-let b = Some 1 do b end }\n";
        assert!(is_balanced_input(raw), "R23-B-LOW-1 balanced");
        check_lex(Source::named(raw, "R23-B-LOW-1")).expect("R23-B-LOW-1 lex");
        check_read(Source::named(raw, "R23-B-LOW-1")).expect("R23-B-LOW-1 read");
        let f1 = format_source(raw).expect("R23-B-LOW-1 fmt1");
        let f2 = format_source(&f1).expect("R23-B-LOW-1 fmt2");
        assert_eq!(f1, f2, "R23-B-LOW-1 fmt idempotent");
        let _ = kikkoscript::inspect::analyze_document(Source::named(raw, "R23-B-LOW-1"))
            .encode_semantic_tokens();
    }
    assert_all_frontends_i64(
        &mut host,
        "R23-B-LOW-1_curly_record_entry_if_let_eval",
        "record Box2 = { a :: Int, k :: Int }\nr = Box2 { a = 1, k = if-let b = Some 42 do b else 0 end }\nr.k\n",
        42,
    );
}

#[test]
fn wave13b15_audit_r24_end_to_end_regressions() {
    use kikkoscript::{check_lex, check_read, is_balanced_input};

    let mut host = Host::new();

    // 1. R24-A-HIGH-1: valid contextual variable names in function clause `where` heads
    //    plus format idempotence on `f handle where handle > 0 = 1`.
    assert_all_frontends_i64(
        &mut host,
        "R24-A-HIGH-1_contextual_grammar_fn_clause",
        "f grammar where grammar > 0 = 1\nf _ = 0\nf 5\n",
        1,
    );
    assert_all_frontends_i64(
        &mut host,
        "R24-A-HIGH-1_contextual_cond_fn_clause",
        "f cond where cond > 0 = 1\nf _ = 0\nf 5\n",
        1,
    );
    {
        let h_src = "f handle where handle > 0 = 1\n";
        let hf1 = format_source(h_src).expect("R24-A-HIGH-1 fmt1");
        let hf2 = format_source(&hf1).expect("R24-A-HIGH-1 fmt2");
        assert_eq!(hf1, hf2, "R24-A-HIGH-1 handle where fmt idempotent");
    }

    // 2. R24-B-HIGH-1: Form A (`raise`), Form B (lowercase effect var `ask`), and shadowed `import`
    //    function clause all compile, evaluate, and format idempotently.
    for (label, raw) in [
        (
            "R24-B-HIGH-1_form_a_raw",
            "cond = true; f = g -> g 1; handle raise 4 with do raise x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | raise _ -> y = 0 end\n",
        ),
        (
            "R24-B-HIGH-1_form_b_raw",
            "effect Ask; ask = Ask; cond = true; f = g -> g 1; handle ask 4 with do ask x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | ask _ -> y = 0 end\n",
        ),
    ] {
        assert!(is_balanced_input(raw), "{label} balanced");
        check_lex(Source::named(raw, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(raw, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(raw).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
        let err = host
            .eval_str_as::<i64>(raw)
            .expect_err("raw `match cond do | true -> ... | else -> ... end` rejects `else` as match pattern");
        assert!(
            err.to_string().contains("Unexpected `else`"),
            "{label} must parse `match cond` as variable scrutinee, got: {err}"
        );
    }
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-1_form_a_raise_barless_arm",
        "macro m = [.._] -> Lit 999\nmut res = 0; cond = true; f = g -> g 1; handle do raise 4; () end with do raise x where match cond do | true -> is-int x | m -> false end -> res := f do a -> a end | raise _ -> y = 0 end; res\n",
        1,
    );
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-1_form_b_effect_var_barless_arm",
        "macro m = [.._] -> Lit 999\neffect Ask; ask = Ask; mut res = 0; cond = true; f = g -> g 1; handle do ask 4; () end with do ask x where match cond do | true -> is-int x | m -> false end -> res := f do a -> a end | ask _ -> y = 0 end; res\n",
        1,
    );
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-1_shadowed_import_fn_clause",
        "import x where x |> a -> a > 0 = cond do | true -> 42 | else -> 0 end\nimport _ = 0\nimport 3\n",
        42,
    );

    // 3. R24-B-HIGH-2: `type` and `record` trailing `where` expressions containing `->`
    //    (plus `opaque` prefixes) compile, evaluate, and format idempotently.
    for (label, raw) in [
        (
            "R24-B-HIGH-2_type_raw",
            "cond = true; type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end\n",
        ),
        (
            "R24-B-HIGH-2_record_raw",
            "cond = true; record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end\n",
        ),
    ] {
        assert!(is_balanced_input(raw), "{label} balanced");
        check_lex(Source::named(raw, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
        check_read(Source::named(raw, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
        let f1 = format_source(raw).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
        let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
        assert_eq!(f1, f2, "{label} fmt idempotent");
    }
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-2_type_trailing_where_arrow",
        "macro m = [.._] -> Lit 999\ncond = true; type Pos = Int where match x -> match cond do | true -> 1 | m -> 0 end do | _ -> (z -> z > 0) end; v :: Pos = 7; v\n",
        7,
    );
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-2_record_trailing_where_arrow",
        "macro m = [.._] -> Lit 999\ncond = true; record R = { v :: Int } where match x -> match cond do | true -> 1 | m -> 0 end do | _ -> (z -> z.v > 0) end; r = R { v = 9 }; r.v\n",
        9,
    );
    assert_all_frontends_i64(
        &mut host,
        "R24-B-HIGH-2_opaque_record_where_arrow",
        "macro m = [.._] -> Lit 999\nm = module do\n    @pub { get-r }\n    cond = true\n    opaque record R = { v :: Int } where match x -> match cond do | true -> 1 | m -> 0 end do | _ -> (z -> z.v > 0) end\n    get-r = (n :: Int) -> (R { v = n }).v\nend\nm.get-r 11\n",
        11,
    );

    // 4. R24-B-HIGH-3: 4-engine parity across Lexer, Reader, Parser, Expander, Formatter,
    //    Session, and `if-let z = ...` on Repro A and Repro B.
    {
        let repro_a = "cond = true; if false do 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end\n";
        let repro_b = "if false do 0 else if match if grammar do () end + if grammar do () end + 1 do 2 -> true end do 3 -> false end do x -> x end\n";
        for (label, src) in [("R24-B-HIGH-3_repro_a", repro_a), ("R24-B-HIGH-3_repro_b", repro_b)] {
            assert!(is_balanced_input(src), "{label} must be balanced");
            check_lex(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} lex: {e}"));
            check_read(Source::named(src, label)).unwrap_or_else(|e| panic!("{label} read: {e}"));
            let f1 = format_source(src).unwrap_or_else(|e| panic!("{label} fmt1: {e}"));
            let f2 = format_source(&f1).unwrap_or_else(|e| panic!("{label} fmt2: {e}"));
            assert_eq!(f1, f2, "{label} fmt idempotent");
            assert!(is_balanced_input(&f1), "{label} formatted must be balanced");
            let _ = kikkoscript::inspect::analyze_document(Source::named(src, label))
                .encode_semantic_tokens();
        }
        // Runnable Repro A variant proving `cond #1` is `cond` form (= 1) while `cond #2` is
        // variable `cond` (= false -> 0), so `1 + 0 + 1 == 2` matches `2 -> true`.
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_cond_false_eval_42",
            "cond = false; if false do 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end\n",
            42,
        );
        // Runnable Repro A variant (well-typed branches returning 42) and `if-let z = ...` variant.
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_eval_42",
            "cond = true; if false do 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 4 -> true; _ -> false end do 42 else 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_if_let_unparen_eval_42",
            "cond = true; if-let z = match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 4 -> Some 42; _ -> None end do z else 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_else_if_let_unparen_eval_42",
            "cond = true; if false do 0 else if-let z = match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 4 -> Some 42; _ -> None end do z else 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_if_if_let_reserved_eval_42",
            "cond = true; if if-let z = match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 4 -> Some true; _ -> None end do z else false end do 42 else 0 end\n",
            42,
        );
        assert_all_frontends_i64(
            &mut host,
            "R24-B-HIGH-3_repro_a_else_if_lambda_eval_42",
            "cond = true; f = if false do x -> 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | false -> 0 end + 1 do 4 -> true; _ -> false end do x -> x else x -> 0 end; f 42\n",
            42,
        );
    }
}
