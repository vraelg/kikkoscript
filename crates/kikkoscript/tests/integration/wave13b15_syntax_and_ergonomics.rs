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
