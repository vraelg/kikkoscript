use std::path::PathBuf;

use kikkoscript::{
    common::{Data, Source},
    docgen::{extract_module_doc, render_module_markdown},
    format_source,
    inspect::{analyze_document, highlight_kk_range_semantic_tokens, SEMANTIC_TOKEN_TYPES},
    Host, Module, Session,
};

#[test]
fn retired_type_reductions_and_bare_top_level_fn_intersection_rejected() {
    let mut host = Host::new();

    // 1. `[&]` and `[|]` type-reduction operators are cleanly rejected.
    for (label, code) in [
        (
            "prefix [&] in standalone sig",
            "f :: [&] (Int -> Int) (String -> String)\nf = x -> x\n",
        ),
        (
            "parenthesized [&] in inline sig",
            "f :: ([&] (Int -> Int) (String -> String)) = x -> x\n",
        ),
        (
            "prefix [|] in type alias",
            "type T = [|] Int String\n",
        ),
        (
            "parenthesized [|] in binding",
            "x :: ([|] Int String) = 1\n",
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "retired `{}` must fail to parse",
            label
        );
    }

    // 2. Bare top-level infix `&` on function declarations is rejected (standalone,
    //    parenthesized, constrained, inline `=`, and inline `mut`).
    for (label, code) in [
        (
            "standalone bare fn &",
            "f :: (Int -> Int) & (String -> String)\nf = x -> x\n",
        ),
        (
            "standalone parenthesized fn &",
            "f :: ((Int -> Int) & (String -> String))\nf = x -> x\n",
        ),
        (
            "standalone constrained fn &",
            "f :: To-String[a] => (a -> String) & (Int -> String)\nf = x -> to-string x\n",
        ),
        (
            "inline = bare fn &",
            "f :: (Int -> Int) & (String -> String) = x -> x\n",
        ),
        (
            "inline = parenthesized fn &",
            "f :: ((Int -> Int) & (String -> String)) = x -> x\n",
        ),
        (
            "inline mut bare fn &",
            "mut f :: (Int -> Int) & (String -> String) = x -> x\n",
        ),
    ] {
        let err = host
            .check_str(code)
            .expect_err(&format!("`{}` must be rejected", label))
            .to_string();
        assert!(
            err.contains("Bare infix `&` on function declarations is not allowed"),
            "unexpected diagnostic for `{}`:\n{}",
            label,
            err
        );
    }

    // 3. `&` remains fully allowed for non-function Castagna set refinements,
    //    higher-order function parameters, unions of intersections, and higher-order returns.
    let allowed: (String, i64, i64, bool) = host
        .eval_str_as(
            r#"
non-empty :: String & not "" = "ok"
drop-arm :: ((Int -> Int) & (String -> String)) -> (Int -> Int)
drop-arm = f -> f

make-overloaded :: () -> ((Int -> Int) & (String -> String))
make-overloaded = () -> (x -> x)

choose-fn :: ((Int -> Int) & (String -> String)) | (Int -> Int)
choose-fn = x -> x

id-fn :: Int -> Int
id-fn :: String -> String
id-fn = x -> x

f-int = drop-arm id-fn
ov = make-overloaded ()
_ = choose-fn
(non-empty, f-int 7, ov 9, ov "z" == "z")
"#,
        )
        .expect("non-function refinements and nested function intersections must stay allowed");
    assert_eq!(allowed, ("ok".to_string(), 7, 9, true));
}

#[test]
fn stacked_signatures_factoring_diagnostics_modules_lsp_repl_and_fmt() {
    let mut host = Host::new();

    // 1. Curried leading-arrow factoring (prelude `unwrap-or` / `unwrap` + user 2-arg and 3-arg).
    let res: ((i64, i64, i64), (i64, i64)) = host
        .eval_str_as(
            r#"
pick-or :: a -> Option[a] -> a
pick-or :: a -> Result[a, e] -> a
pick-or = fb v -> match v do
    | Some x | Ok x -> x
    | None | Err _ -> fb
end

scale-or :: Int -> a -> Option[a] -> (Int, a)
scale-or :: Int -> a -> Result[a, e] -> (Int, a)
scale-or = n fb v -> (n, pick-or fb v)

(
    (unwrap-or 0 (Some 10), unwrap-or 0 (Ok 20), pick-or 5 None),
    ((scale-or 3 0 (Ok 7)).1, unwrap (Some 42)),
)
"#,
        )
        .expect("stacked curried overload signatures must typecheck and evaluate");
    assert_eq!(res, ((10, 20, 5), (7, 42)));

    // 2. Multi-span Castagna diagnostic points directly at the violated stacked signature line.
    let diag_err = host
        .check_str(
            r#"
is-a :: "a" -> true
is-a :: (String & not "a") -> false
is-a :: 0 -> false
is-a :: (Int & not 0) -> true
is-a = s -> match s do
    | "a" -> true
    | _   -> false
end
"#,
        )
        .expect_err("buggy body under stacked signature must fail on arm 4");
    let diag_str = diag_err.to_string();
    assert!(
        diag_str.contains("Intersection arm 4 of 4")
            && diag_str.contains("(Int & not 0) -> true")
            && diag_str.contains("required by intersection arm 4 of 4"),
        "expected multi-span arm-4 diagnostic, got:\n{}",
        diag_str
    );

    // 3. Invalid stacked signature forms are rejected cleanly.
    for (label, code) in [
        ("stacked non-function", "x :: Int\nx :: String\nx = 1\n"),
        (
            "stacked with multi",
            "f :: Int -> Int\nf :: multi\n    | 0 -> 0\n",
        ),
        (
            "stacked on mut binding",
            "f :: Int -> Int\nf :: String -> String\nmut f = x -> x\n",
        ),
        (
            "orphan stacked signatures",
            "f :: Int -> Int\nf :: String -> String\ng = 1\n",
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "invalid stacked signature `{}` must be rejected",
            label
        );
    }

    // 4. Cross-module export and import of stacked signatures (separate compilation).
    let module = Module::from_parts(
        Source::new(
            "use lib.{ flip }\n(flip 7, flip \"hi\")\n",
            &PathBuf::from("src/main.kk"),
        ),
        vec![Module::from_parts(
            Source::new(
                r#"@pub { flip }
flip :: Int -> String
flip :: String -> Int
flip = x -> if is-int x do to-string x else str-len x end
"#,
                &PathBuf::from("src/lib.kk"),
            ),
            vec![],
        )
        .with_name("lib")],
    );
    let mut mod_host = Host::new();
    let cross: (String, i64) = mod_host
        .eval_module_as(&module)
        .expect("cross-module stacked overload must evaluate");
    assert_eq!(cross, ("7".to_string(), 2));

    // 5. LSP hover and rename cover EVERY stacked signature head + definition + call site.
    let lsp_src = r#"flip :: Int -> String
flip :: String -> Int
flip = x -> if is-int x do to-string x else str-len x end
a = flip 1
b = flip "ok"
"#;
    let analysis = analyze_document(Source::source(lsp_src));
    assert!(
        analysis.diagnostics.is_empty(),
        "stacked signature file must have zero diagnostics: {:?}",
        analysis.diagnostics
    );
    let flip_occs: Vec<_> = analysis
        .occurrences
        .iter()
        .filter(|o| o.name == "flip")
        .collect();
    assert_eq!(
        flip_occs.len(),
        5,
        "expected 5 rename occurrences for `flip` (2 stacked sig heads + 1 def + 2 calls), got:\n{:#?}",
        flip_occs
    );
    let first_key = &flip_occs[0].key;
    assert!(
        flip_occs.iter().all(|o| &o.key == first_key),
        "all 5 `flip` occurrences must share one rename key"
    );
    let sig_lines: Vec<usize> = flip_occs.iter().map(|o| o.range.start_line).collect();
    assert!(
        sig_lines.contains(&0) && sig_lines.contains(&1) && sig_lines.contains(&2),
        "rename occurrences must span lines 0, 1, and 2, got {:?}",
        sig_lines
    );

    // 6. REPL continuation buffering + `kk fmt` idempotency.
    let sess = Session::with_prelude().expect("prelude session");
    assert!(sess.needs_signature_continuation("flip :: Int -> String\n"));
    assert!(sess.needs_signature_continuation("flip :: Int -> String\nflip :: String -> Int\n"));
    assert!(!sess.needs_signature_continuation(
        "flip :: Int -> String\nflip :: String -> Int\nflip = x -> x\n"
    ));

    let fmt1 = format_source(lsp_src).expect("format stacked signatures");
    let fmt2 = format_source(&fmt1).expect("reformat stacked signatures");
    assert_eq!(fmt1, fmt2, "kk fmt must be idempotent on stacked signatures");
}

#[test]
fn infer_intersection_umbrella_single_multi_effects_modules_lsp_doc_and_rejections() {
    let mut host = Host::new();

    // 1. Single-arg singletons, sequential domain subtraction, negative singletons, or-patterns,
    //    and mixed pure vs effectful arms.
    let out: ((i64, i64, bool, bool), (String, String, String), (i64, i64)) = host
        .eval_str_as(
            r#"
effect Audit

port :: multi
    | :dev -> 8080
    | :prod -> do
        _ = Audit "prod"
        443
    end

is-a :: multi
    | "a" -> true
    | (s :: String) -> s == "a"

sign-tag :: multi
    | 0 -> "zero"
    | -1 -> "neg-one"
    | (_ :: Int) -> "other"

svc-port :: multi
    | (:http | :dev) -> 80
    | :https -> 443

pure-dev :: () -> 8080 can ()
pure-dev = () -> port :dev

p-dev :: 8080 = pure-dev ()
p-prod :: 443 = handle port :prod with k do
    | Audit _ -> k.resume ()
end
ta :: true = is-a "a"
tb :: false = is-a "other"
s0 :: "zero" = sign-tag 0
sm1 :: "neg-one" = sign-tag (-1)
so :: "other" = sign-tag 9
sh :: 80 = svc-port :dev
ss :: 443 = svc-port :https
((p-dev, p-prod, ta, tb), (s0, sm1, so), (sh, ss))
"#,
        )
        .expect("single-arg `multi` suite must typecheck and evaluate");
    assert_eq!(
        out,
        (
            (8080, 443, true, false),
            (
                "zero".to_string(),
                "neg-one".to_string(),
                "other".to_string(),
            ),
            (80, 443),
        )
    );

    // Pure caller calling effectful `:prod` arm must be rejected statically.
    let eff_err = host
        .check_str(
            r#"
effect Audit
port :: multi
    | :dev -> 8080
    | :prod -> do
        _ = Audit "prod"
        443
    end
bad :: () -> 443 can ()
bad = () -> port :prod
"#,
        )
        .expect_err("calling effectful `multi` arm in pure function must fail")
        .to_string();
    assert!(
        eff_err.contains("Audit"),
        "expected unhandled `Audit` effect error, got:\n{}",
        eff_err
    );

    // Out-of-domain call must be rejected statically.
    let dom_err = host
        .check_str(
            r#"
port :: multi
    | :dev -> 8080
    | :prod -> 443
port :staging
"#,
        )
        .expect_err("out-of-domain call to `multi` must fail")
        .to_string();
    assert!(
        dom_err.contains("outside intersection function domain"),
        "expected domain mismatch error, got:\n{}",
        dom_err
    );

    // 2. Multi-arg curried `multi` (disjoint, shared outer arg factored, and Cartesian difference),
    //    plus nominal records and single-constructor ADTs.
    let multi: ((i64, i64, bool, bool), (i64, i64, i64), (i64, i64, i64)) = host
        .eval_str_as(
            r#"
route :: multi
    | :get "/health" -> 200
    | :post "/items" -> 201

check-pair :: multi
    | "a" 0 -> true
    | "a" (_ :: Int) -> false

grid :: multi
    | "a" 0 -> 1
    | (_ :: String) (_ :: Int) -> 2

record Point = { x :: Int, y :: Int }
record Circle = { r :: Int }

measure :: multi
    | (Point { x, y }) -> x + y
    | (Circle { r }) -> r * 2

type Wrap-A = | Wrap-A Int
type Wrap-B = | Wrap-B String

unwrap-wrap :: multi
    | (Wrap-A n) -> n + 1
    | (Wrap-B s) -> str-len s

r1 :: 200 = route :get "/health"
r2 :: 201 = route :post "/items"
c1 :: true = check-pair "a" 0
c2 :: false = check-pair "a" 5
g1 :: 1 = grid "a" 0
g2 :: 2 = grid "a" 7
g3 :: 2 = grid "z" 0
m1 = measure (Point { x = 3, y = 4 })
m2 = measure (Circle { r = 5 })
w1 = unwrap-wrap (Wrap-A 9) + unwrap-wrap (Wrap-B "abc")
((r1, r2, c1, c2), (g1, g2, g3), (m1, m2, w1))
"#,
        )
        .expect("multi-arg and nominal `multi` suite must typecheck and evaluate");
    assert_eq!(multi, ((200, 201, true, false), (1, 2, 2), (7, 10, 13)));

    // 3. Cross-module export/import of `multi` function (separate compilation).
    let module = Module::from_parts(
        Source::new(
            "use cfg.{ tier-port }\np1 :: 8080 = tier-port :dev\np2 :: 443 = tier-port :prod\n(p1, p2)\n",
            &PathBuf::from("src/main.kk"),
        ),
        vec![Module::from_parts(
            Source::new(
                "@pub { tier-port }\ntier-port :: multi\n    | :dev -> 8080\n    | :prod -> 443\n",
                &PathBuf::from("src/cfg.kk"),
            ),
            vec![],
        )
        .with_name("cfg")],
    );
    let mut mod_host = Host::new();
    let exported_ports: (i64, i64) = mod_host
        .eval_module_as(&module)
        .expect("cross-module `multi` call must succeed");
    assert_eq!(exported_ports, (8080, 443));

    // 4. LSP hover, `kk doc`, `kk-highlight`, REPL buffering, and `kk fmt` idempotency.
    let doc_src = r#"@pub { tier-port }

;;; Resolves default port by tier.
tier-port :: multi
    | :dev -> 8080
    | :prod -> 443
"#;
    let analysis = analyze_document(Source::source(doc_src));
    assert!(
        analysis.diagnostics.is_empty(),
        "`multi` document must have zero diagnostics: {:?}",
        analysis.diagnostics
    );
    let has_synth_hover = analysis.hovers.iter().any(|h| {
        h.contents.contains(":dev -> 8080") && h.contents.contains(":prod -> 443")
    });
    assert!(
        has_synth_hover,
        "LSP hover must display synthesized Castagna signature, got:\n{:#?}",
        analysis.hovers
    );
    let mod_doc = extract_module_doc(Source::source(doc_src));
    let md = render_module_markdown(&mod_doc);
    assert!(
        md.contains(":dev -> 8080") && md.contains(":prod -> 443"),
        "kk doc must render synthesized `multi` signature, got:\n{}",
        md
    );
    let sem_toks = highlight_kk_range_semantic_tokens(doc_src, 0, 10, None);
    let kw_idx = SEMANTIC_TOKEN_TYPES
        .iter()
        .position(|&t| t == "keyword")
        .expect("keyword semantic token type");
    assert!(
        sem_toks.iter().any(|t| t.line == 3 && t.length == 5 && t.token_type == kw_idx as u32),
        "`kk-highlight` must tokenize `multi` as a keyword token"
    );

    let sess = Session::with_prelude().expect("prelude session");
    assert!(sess.needs_signature_continuation("tier-port :: multi\n"));
    let fmt1 = format_source(doc_src).expect("format `multi` source");
    let fmt2 = format_source(&fmt1).expect("reformat `multi` source");
    assert_eq!(fmt1, fmt2, "kk fmt must be idempotent on `multi`");

    // 5. Soundness and syntax rejections under `multi`.
    for (label, code) in [
        (
            "bare wildcard catch-all",
            "f :: multi\n    | :dev -> 8080\n    | _ -> 0\n",
        ),
        (
            "bare identifier catch-all",
            "f :: multi\n    | :dev -> 8080\n    | x -> 0\n",
        ),
        (
            "wildcard type annotation",
            "f :: multi\n    | :dev -> 8080\n    | (_ :: _) -> 0\n",
        ),
        (
            "unreachable duplicate literal arm",
            "f :: multi\n    | :dev -> 8080\n    | :dev -> 9000\n",
        ),
        (
            "unreachable literal after typed supertype",
            "f :: multi\n    | (s :: String) -> str-len s\n    | \"a\" -> 1\n",
        ),
        (
            "erased typed pattern intercepting later arm",
            "f :: multi\n    | (s :: String) -> str-len s\n    | (n :: Int) -> n + 1\n",
        ),
        (
            "direct self-recursion under multi",
            "f :: multi\n    | 0 -> 1\n    | (n :: Int) -> f (n - 1)\n",
        ),
        (
            "pattern guard under multi",
            "f :: multi\n    | (n :: Int) if n > 0 -> 1\n    | (_ :: Int) -> 0\n",
        ),
        (
            "multi above plain = binding",
            "f :: multi\nf = x -> x\n",
        ),
        (
            "multi above mut binding",
            "f :: multi\nmut f = x -> x\n",
        ),
        (
            "<&> inside normal type expression",
            "f :: <&> -> Int\nf = x -> 0\n",
        ),
        (
            "partial multi-constructor ADT pattern",
            "f :: multi\n    | (Some (x :: Int)) -> x\n",
        ),
        (
            "runtime-indistinguishable nominal records with identical field layout",
            "record Rec-A = { x :: Int }\nrecord Rec-B = { x :: String }\nf :: multi\n    | (Rec-A { x }) -> x + 1\n    | (Rec-B { x }) -> str-len x\n",
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "`{}` must be rejected",
            label
        );
    }
}

#[test]
fn optional_leading_bar_unions_contracts_parens_adt_preservation_and_fmt() {
    let mut host = Host::new();

    // 1. Multi-line leading-`|` unions (builtins, generics, literals, refinements, contracts,
    //    parenthesized leading `|`) alongside preserved nullary ADTs and opaque ADTs.
    let src = r#"
type Scalar =
    | Int
    | Float
    | Rat
    | String
    | Bool

type Boxed =
    | Option[Int]
    | List[String]

type Mode =
    | :dev
    | :prod

type Refined =
    | String & not ""
    | (Int -> String)

type Non-Zero-Scalar =
    | Int
    | String where (x :: Int | String) -> if is-int x do x != 0 else str-len x > 0 end

type Color =
    | Red
    | Green
    | Blue

type Tree-Block = do
    | Leaf-B Int
    | Empty-B
end

m = module do
    @pub { Token, make-token }
    opaque type Token =
        | Token String
    make-token s = Token s
end

s1 :: Scalar = 42
s2 :: Scalar = "hi"
s3 :: Scalar = true
b1 :: Boxed = Some 7
b2 :: Boxed = ["a", "b"]
md :: Mode = :dev
rf :: Refined = "nonempty"
nz :: Non-Zero-Scalar = 5
c :: Color = Red
tb :: Tree-Block = Leaf-B 9
tk = m.make-token "sec"

paren-val :: (
    | Int
    | String
)
paren-val = "ok"

color-id = col -> match col do
    | Red -> 1
    | Green -> 2
    | Blue -> 3
end

(s1, s2, s3, b1, b2, md, rf, nz, color-id c, paren-val, match tb do | Leaf-B n -> n | Empty-B -> 0 end)
"#;

    let res = host
        .eval_str(src)
        .expect("optional leading `|` union suite must typecheck and evaluate");
    assert!(matches!(res, Data::Tuple(_)));

    // Contract on leading-`|` union rejects invalid value at runtime.
    let contract_fail = host.eval_str(
        r#"
type Non-Zero-Scalar =
    | Int
    | String where (x :: Int | String) -> if is-int x do x != 0 else str-len x > 0 end
bad :: Non-Zero-Scalar = 0
bad
"#,
    );
    assert!(
        contract_fail.is_err(),
        "leading-`|` union `where` contract must reject invalid value 0"
    );

    // Nullary `type Color = | Red | Green | Blue` must remain a nominal ADT (not an alias).
    let adt_check = host.check_str(
        r#"
type Color =
    | Red
    | Green
    | Blue
bad :: Color = 1
"#,
    );
    assert!(
        adt_check.is_err(),
        "nullary `type Color = | Red | Green | Blue` must stay a nominal ADT"
    );

    // 2. Empty branches and duplicate `| |` are cleanly rejected.
    for (label, code) in [
        ("double leading bar in type decl", "type Bad = | | Int\n"),
        ("trailing bar in type decl", "type Bad = | Int |\n"),
        ("lone bar in type decl", "type Bad = |\n"),
        ("double leading bar in parens", "x :: (| | Int) = 1\n"),
        ("double infix bar in parens", "x :: (| Int | | String) = 1\n"),
        ("lone bar in parens", "x :: (|) = 1\n"),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "`{}` must be rejected",
            label
        );
    }

    // 3. `kk fmt` idempotency on leading-`|` unions and parenthesized leading-`|` unions.
    let fmt_input = r#"type Scalar =
    | Int
    | Float
    | Rat
    | String
    | Bool

x :: (
    | Int
    | String
)
x = 1
"#;
    let fmt1 = format_source(fmt_input).expect("format leading-`|` union");
    let fmt2 = format_source(&fmt1).expect("reformat leading-`|` union");
    assert_eq!(fmt1, fmt_input);
    assert_eq!(fmt1, fmt2, "kk fmt must be idempotent on leading-`|` unions");
}

#[test]
fn remediation_infer_intersection_contracts_bounds_and_diagnostics() {
    let mut host = Host::new();

    // MUST-FIX #1: `multi` pattern-bound `where` contracts must execute at runtime
    // on `MatchArm` elaboration (not be silently dropped).
    let ok_val = host
        .eval_str(
            r#"
type Pos = Int where n -> n > 0
f :: multi
    | "abc" -> 3
    | (x :: Pos) -> x + 1

caught = handle (f -5) with k do
    | raise :std/contract-failed _ -> -999
end
(f 5, f "abc", caught)
"#,
        )
        .expect("multi pattern where-contract valid and handled invalid calls must succeed");
    assert_eq!(
        ok_val,
        Data::tuple(vec![
            Data::Integer(6),
            Data::Integer(3),
            Data::Integer(-999),
        ])
    );

    let unhandled_err = host.eval_str(
        r#"
type Pos = Int where n -> n > 0
f :: multi
    | (x :: Pos) -> x + 1
f -5
"#,
    );
    assert!(
        unhandled_err.is_err(),
        "unhandled `multi` pattern where-contract violation must fail at runtime"
    );

    // Pure caller without handling `Condition` must be statically rejected.
    let pure_err = host.check_str(
        r#"
type Pos = Int where n -> n > 0
f :: multi
    | (x :: Pos) -> x + 1
pure-call :: Int -> Int can ()
pure-call = n -> f n
"#,
    );
    assert!(
        pure_err.is_err(),
        "calling `multi` with pattern where-contract from pure function must fail"
    );

    // MUST-FIX #7 + Audit R1 B-LOW-1: Forward-referenced `multi` produces a clear diagnostic
    // recommending stacked `name :: ...` overload signatures (never banned bare infix `&`).
    let fwd_err = host
        .check_str(
            r#"
g = x -> f x
f :: multi
    | (x :: Int) -> x + 1
    | (s :: String) -> str-len s
"#,
        )
        .expect_err("forward-referenced `multi` must be rejected");
    let fwd_msg = fwd_err.to_string();
    assert!(
        (fwd_msg.contains("forward-referenced") || fwd_msg.contains("mutually recursive"))
            && fwd_msg.contains("stacked `name :: ...`")
            && !fwd_msg.contains("(A -> B) & (C -> D)"),
        "expected stacked-signature forward-referenced `multi` diagnostic, got: {}",
        fwd_msg
    );

    // MUST-FIX #7: Synthesized `multi` arm count exceeding MAX_SYNTH_INTER_ARMS (256)
    // fails closed with a clear diagnostic.
    let mut many_arms = String::from("big :: multi\n");
    for i in 0..260 {
        many_arms.push_str(&format!("    | {} -> {}\n", i, i));
    }
    let cap_err = host
        .check_str(&many_arms)
        .expect_err("260-arm `multi` must exceed MAX_SYNTH_INTER_ARMS cap");
    let cap_msg = cap_err.to_string();
    assert!(
        cap_msg.contains("256") || cap_msg.contains("complexity limit"),
        "expected arm cap or complexity limit diagnostic, got: {}",
        cap_msg
    );

    // Hardening: out-of-range placeholder slots in `#(...)` fail cleanly without panic.
    for bad_ph in ["#( %0 + 1 )", "#( %99 + 1 )"] {
        assert!(
            host.check_str(bad_ph).is_err(),
            "out-of-range placeholder `{}` must be rejected",
            bad_ph
        );
    }
}

#[test]
fn audit_r1_infer_intersection_scope_isolation_nominal_coverage_and_syntax_hardening() {
    let mut host = Host::new();

    // 1. [B-CRIT-1a] Local `impl Eq for R` inside a `multi` arm must not leak to outer scope
    //    or bind outer `==` to a branch-local dictionary symbol.
    let eq_iso: (bool, bool, bool) = host
        .eval_str_as(
            r#"
record Box-Eq = { x :: Int }

f :: multi
    | :local -> do
        impl Eq for Box-Eq do
            eq = _ _ -> true
        end
        Box-Eq { x = 1 } == Box-Eq { x = 2 }
    end
    | :plain -> Box-Eq { x = 1 } == Box-Eq { x = 2 }

(f :local, f :plain, Box-Eq { x = 1 } == Box-Eq { x = 2 })
"#,
        )
        .expect("local impl Eq inside `multi` arm must stay isolated from sibling arms and outer scope");
    assert_eq!(eq_iso, (true, false, false));

    let trait_leak_err = host
        .check_str(
            r#"
trait Secret-Tag[a] = do
    tag-of :: a -> Int
end
record R = { x :: Int }
f :: multi
    | :a -> do
        impl Secret-Tag for R do
            tag-of = r -> r.x
        end
        tag-of (R { x = 7 })
    end
    | :b -> 0
tag-of (R { x = 1 })
"#,
        )
        .expect_err("local trait impl inside `multi` arm must not leak to outer scope")
        .to_string();
    assert!(
        trait_leak_err.contains("No `impl`"),
        "expected No impl error for leaked `multi` arm impl, got:\n{}",
        trait_leak_err
    );

    // 2. [B-CRIT-1b] Local `type Local = | L Int` inside a `multi` arm must not leak `Local` or `L`
    //    into the outer scope or collide with an outer `type Local`, and local generative `effect`
    //    must not escape a `multi` arm.
    for (label, code) in [
        (
            "outer ctor reference after multi arm local type",
            r#"
f :: multi
    | (x :: Int) -> do
        type Local = | L Int
        L x
    end
    | (s :: String) -> s
L 1
"#,
        ),
        (
            "outer type annotation after multi arm local type",
            r#"
f :: multi
    | (x :: Int) -> do
        type Local = | L Int
        L x
    end
    | (s :: String) -> s
y :: Local = f 1
y
"#,
        ),
        (
            "sibling outer type Local confusion with multi arm returned L 1",
            r#"
f :: multi
    | (x :: Int) -> do
        type Local = | L Int
        L x
    end
type Local = | L String
match f 1 do
    | L s -> str-len s
end
"#,
        ),
        (
            "escaping local generative effect returned as closure from multi arm",
            r#"
f :: multi
    | (x :: Int) -> do
        effect Secret
        () -> Secret x
    end
f 1
"#,
        ),
        (
            "escaping local generative effect raised directly in multi arm",
            r#"
f :: multi
    | (x :: Int) -> do
        effect Secret
        Secret x
    end
f 1
"#,
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "B-CRIT-1 `{}` must fail at compile time",
            label
        );
    }

    // 3. [B-CRIT-1c] Local `mut` inside a `multi` arm must stay isolated from outer scopes and
    //    outer `mut` cannot smuggle an arm-local generative effect closure out.
    let mut_ok: (i64, i64) = host
        .eval_str_as(
            r#"
f :: multi
    | :inc -> do
        mut acc = 10
        acc := acc + 5
        acc
    end
    | :zero -> 0
(f :inc, f :zero)
"#,
        )
        .expect("local mut inside `multi` arm must evaluate cleanly");
    assert_eq!(mut_ok, (15, 0));

    let mut_leak_err = host
        .check_str(
            r#"
mut leaked :: Option[() -> ()] = None
f :: multi
    | :a -> do
        effect Secret
        leaked := Some (() -> Secret ())
        0
    end
f :a
"#,
        )
        .expect_err("outer mut smuggling arm-local generative effect must fail")
        .to_string();
    assert!(
        mut_leak_err.contains("escapes its declaring scope") || mut_leak_err.contains("Secret"),
        "expected escaping local effect diagnostic through outer mut, got:\n{}",
        mut_leak_err
    );

    // 4. [B-CRIT-1d] Tuple-index (`.0`) and `~~` smartmatch (direct and higher-order/deferred)
    //    inside `multi` arms drain cleanly and preserve per-arm effect rows.
    let drain_ok: (i64, bool, Vec<bool>, bool) = host
        .eval_str_as(
            r#"
effect Probe

inspect-arm :: multi
    | :pair (p :: (Int, String)) -> p.0
    | :str (s :: String) -> s ~~ /^ok/
    | :zip (xs :: List[String]) -> zip-with (a b -> a ~~ b) xs [/^a/, /^b/]
    | :eff (_ :: ()) -> do
        _ = Probe ()
        "hi" ~~ /hi/
    end

pure-check :: () -> (Int, Bool, List[Bool]) can ()
pure-check = () -> (
    inspect-arm :pair (42, "x"),
    inspect-arm :str "ok-1",
    inspect-arm :zip ["alpha", "beta"],
)

(a, b, c) = pure-check ()
d = handle inspect-arm :eff () with k do
    | Probe _ -> k.resume ()
end
(a, b, c, d)
"#,
        )
        .expect("tuple index and smartmatch inside `multi` arms must work cleanly");
    assert_eq!(drain_ok, (42, true, vec![true, true], true));

    // 5. [B-CRIT-2] Nominal identity and struct-variant disambiguation in `infer_inter_pat_covers_ty`.
    for (label, code) in [
        (
            "struct variant S covering union Box | B",
            r#"
type Box = | S { x :: Int }
record B = { x :: Int }
f :: multi
    | (S { x } :: Box | B) -> x
f (B { x = 1 })
"#,
        ),
        (
            "record A covering union A | B with same fields",
            r#"
record A = { x :: Int }
record B = { x :: Int }
f :: multi
    | (A { x } :: A | B) -> x
f (B { x = 1 })
"#,
        ),
        (
            "record S shadowing struct-variant S on Box",
            r#"
type Box = | S { x :: Int }
record S = { x :: Int }
f :: multi
    | (S { x } :: Box) -> x
"#,
        ),
        (
            "shadowed ADT label ctor with same short name",
            r#"
m = module do
    @pub { A }
    type A = | Tag Int
end
type B = | Tag String
f :: multi
    | (Tag x :: m.A) -> x
"#,
        ),
        (
            "shadowed struct-variant ctor with same short name",
            r#"
m = module do
    @pub { A }
    type A = | S { x :: Int }
end
type B = | S { x :: String }
f :: multi
    | (S { x } :: m.A) -> x
"#,
        ),
        (
            "sealed opaque ADT ctor under multi",
            r#"
m = module do
    @pub { Secret, mk }
    opaque type Secret = | Secret Int
    mk = n -> Secret n
end
f :: multi
    | (Secret x :: m.Secret) -> x
"#,
        ),
    ] {
        assert!(
            host.check_str(code).is_err(),
            "B-CRIT-2 `{}` must fail at compile time",
            label
        );
    }

    // 6. [B-MED-1] `erased_pattern_can_match_ty` must treat `Pattern::Label` as potentially
    //    matching `Ty::Function` (unapplied ADT constructors are `Data::Label(tag, Data::Unit)`).
    let fn_intercept_err = host
        .check_str(
            r#"
type Box = | Wrap Int
f :: multi
    | (Wrap _) -> 42
    | (g :: (Int -> Box)) -> "hello"
"#,
        )
        .expect_err("B-MED-1 unapplied ctor function interception under `multi` must be rejected")
        .to_string();
    assert!(
        fn_intercept_err.contains("intercepted at runtime"),
        "expected anti-interception error for `Wrap _` vs `Int -> Box`, got:\n{}",
        fn_intercept_err
    );

    // 7. [B-MED-2] Stacked overload signatures must declare matching `has` field constraints
    //    on every arm.
    for (label, code) in [
        (
            "one arm constrained with has, second arm unconstrained",
            r#"
f :: (r has { x :: Int }) => r -> Int
f :: r -> Int
f = r -> r.x
"#,
        ),
        (
            "differing has field constraints across stacked arms",
            r#"
f :: (r has { x :: Int }) => r -> Int
f :: (r has { y :: String }) => r -> String
f = r -> r.x
"#,
        ),
    ] {
        let err = host
            .check_str(code)
            .expect_err(&format!("B-MED-2 `{}` must be rejected at parse time", label))
            .to_string();
        assert!(
            err.contains("same `has` field constraints"),
            "unexpected diagnostic for B-MED-2 `{}`:\n{}",
            label,
            err
        );
    }

    // Matching `has` field constraints on every stacked arm succeeds cleanly.
    let has_ok: (i64, String) = host
        .eval_str_as(
            r#"
record P = { x :: Int }
get-val :: (r has { x :: Int }) => r -> Int -> Int
get-val :: (r has { x :: Int }) => r -> String -> String
get-val = r k -> if is-int k do r.x + k else k ~ (to-string r.x) end

p = P { x = 7 }
(get-val p 3, get-val p "v=")
"#,
        )
        .expect("matching `has` constraints on every stacked arm must typecheck and run");
    assert_eq!(has_ok, (10, "v=7".to_string()));

    // 8. [B-MED-3] Bare top-level function `&` ban must traverse `as`-patterns and compound patterns.
    for (label, code) in [
        (
            "as-pattern wrapping typed fn &",
            "(f :: (Int -> Int) & (String -> String)) as g = x -> x\n",
        ),
        (
            "tuple pattern wrapping typed fn &",
            "(f :: (Int -> Int) & (String -> String), _) = (x -> x, 1)\n",
        ),
        (
            "list pattern wrapping typed fn &",
            "[f :: (Int -> Int) & (String -> String)] = [x -> x]\n",
        ),
        (
            "record pattern wrapping typed fn &",
            "record Holder = { cb :: Int -> Int }\nHolder { cb = (f :: (Int -> Int) & (String -> String)) } = Holder { cb = x -> x }\n",
        ),
        (
            "mut-assign wrapping typed fn &",
            "mut f = x -> x\n(f :: (Int -> Int) & (String -> String)) := x -> x\n",
        ),
    ] {
        let err = host
            .check_str(code)
            .expect_err(&format!("B-MED-3 `{}` must fail at parse time", label))
            .to_string();
        assert!(
            err.contains("Bare infix `&` on function declarations is not allowed"),
            "unexpected diagnostic for B-MED-3 `{}`:\n{}",
            label,
            err
        );
    }
}

#[test]
fn audit_r2_infer_intersection_deferred_tuple_index_opaque_adt_and_lambda_mut_assign() {
    let host = Host::new();

    // 1. [R2-B-CRIT-1] Deferred tuple index inside `multi` arm (and plain `do` block via
    //    `pop_decl_scope` defense-in-depth) must resolve BEFORE local effect escape checks.
    for (label, code) in [
        (
            "deferred tuple index smuggling local effect out of multi arm",
            r#"
f :: multi
    | (x :: Int) -> do
        effect Secret
        mut cell = []
        get = () -> match cell do
            | [p] -> p.0
            | _ -> raise "no"
        end
        cell := [((() -> Secret ()), 1)]
        get
    end
    | (s :: String) -> s
"#,
        ),
        (
            "deferred tuple index smuggling local effect out of plain do block",
            r#"
g = () -> do
    effect Secret
    mut cell = []
    get = () -> match cell do
        | [p] -> p.0
        | _ -> raise "no"
    end
    cell := [((() -> Secret ()), 1)]
    get
end
"#,
        ),
    ] {
        let err = host
            .check_str(code)
            .expect_err(&format!("R2-B-CRIT-1 `{}` must fail at compile time", label))
            .to_string();
        assert!(
            err.contains("escapes its declaring scope") || err.contains("Secret"),
            "expected escaping local effect diagnostic for R2-B-CRIT-1 `{}`, got:\n{}",
            label,
            err
        );
    }

    // 2. [R2-A-HIGH-1] REPL 2-turn exploit on sealed opaque ADT stub (label variant).
    {
        let mut session = Session::with_prelude().expect("prelude session");
        session
            .eval_str(
                r#"
type Pos = Int where n -> n > 0
m = module do
    @pub { Secret-Box, make-secret }
    opaque type Secret-Box =
        | Tag String
        | Guard Pos
    make-secret = s -> Tag s
end
use m.{ Secret-Box, make-secret }
b = make-secret "secret-payload"
"#,
            )
            .expect("turn 1 defining contracted opaque ADT must succeed");
        let err = session
            .eval_str(
                r#"
type Fake = | Tag Int
f :: multi
    | (Tag n) -> n
    | (s :: Secret-Box) -> 0
f b
"#,
            )
            .expect_err("R2-A-HIGH-1 label interception on sealed opaque ADT stub must fail")
            .to_string();
        assert!(
            err.contains("intercepted at runtime"),
            "expected interception diagnostic for sealed opaque ADT stub label, got:\n{}",
            err
        );
    }

    // 3. [R2-A-HIGH-1] REPL 2-turn exploit on sealed opaque ADT stub (struct variant).
    {
        let mut session = Session::with_prelude().expect("prelude session");
        session
            .eval_str(
                r#"
type Pos = Int where n -> n > 0
m = module do
    @pub { Secret-Rec, make-secret-rec }
    opaque type Secret-Rec =
        | Tag { x :: String }
        | Guard Pos
    make-secret-rec = s -> Tag { x = s }
end
use m.{ Secret-Rec, make-secret-rec }
b = make-secret-rec "secret-payload"
"#,
            )
            .expect("turn 1 defining contracted opaque struct-variant ADT must succeed");
        let err = session
            .eval_str(
                r#"
type Fake-Rec = | Tag { x :: Int }
f :: multi
    | (Tag { x }) -> x
    | (s :: Secret-Rec) -> 0
f b
"#,
            )
            .expect_err(
                "R2-A-HIGH-1 struct-variant interception on sealed opaque ADT stub must fail",
            )
            .to_string();
        assert!(
            err.contains("intercepted at runtime"),
            "expected interception diagnostic for sealed opaque ADT struct variant, got:\n{}",
            err
        );
    }

    // 4. [R2-A-HIGH-1] Non-stub sealed `opaque type` ADT must fail closed uniformly for both
    //    private and non-existent constructor names (never leaking private constructor names).
    for (label, ctor_name) in [
        ("existing private ctor Tag", "Tag"),
        ("non-existent ctor Other", "Other"),
    ] {
        let src = format!(
            r#"
m = module do
    @pub {{ Secret-Box, make-secret }}
    opaque type Secret-Box = | Tag String
    make-secret = s -> Tag s
end
use m.{{ Secret-Box }}
type Fake = | {ctor} Int
f :: multi
    | ({ctor} n) -> n
    | (s :: Secret-Box) -> 0
"#,
            ctor = ctor_name
        );
        let err = host
            .check_str(&src)
            .expect_err(&format!(
                "R2-A-HIGH-1 non-stub sealed opaque ADT `{}` must fail closed",
                label
            ))
            .to_string();
        assert!(
            err.contains("intercepted at runtime"),
            "expected fail-closed interception diagnostic for `{}`, got:\n{}",
            label,
            err
        );
    }

    // 5. [R2-B-MED-1] `finish_lambda_body` `:=` mutation must reject top-level function `&`.
    let lam_mut_err = host
        .check_str(
            r#"
mut f = x -> x
g = () -> (f :: (Int -> Int) & (String -> String)) := (x -> x)
"#,
        )
        .expect_err("R2-B-MED-1 lambda-body `:=` with bare top-level fn `&` must fail at parse time")
        .to_string();
    assert!(
        lam_mut_err.contains("Bare infix `&` on function declarations is not allowed"),
        "unexpected diagnostic for R2-B-MED-1 lambda-body `:=`:\n{}",
        lam_mut_err
    );
}

#[test]
fn audit_r3_fixed_point_tuple_index_smartmatch_local_effect_escape() {
    let mut host = Host::new();

    // [R3-B-CRIT-1] Both Path A (reparented local effect on `pop_decl_scope` fast path,
    // 1-step `sm -> ti` at `trail_depth == 0` and `trail_depth > 0`) and Path B (2-step
    // `sm1 -> ti1 -> sm2 -> ti2` on main path and 3-step `sm1 -> ti1 -> sm2 -> ti2 -> sm3 -> ti3`
    // directly inside `multi` arm) must reject escaping local effects at compile time.
    let cases = [
        (
            "Path A: fast-path reparented effect 1-step sm->ti at top level (trail_depth == 0)",
            r#"
mut out = None
if true do
    h = match () do
        | () -> do
            effect E
            E
        end
    end
    mut pcell = []
    mut vcell = []
    leak = () -> match (vcell, pcell) do
        | ([v], [p]) -> do
            _ = v ~~ p
            v.0
        end
        | _ -> raise "no"
    end
    pcell := [(pair -> do
        (f, _) = pair
        _ = [f, () -> h ()]
        true
    end)]
    out := Some leak
    ()
else
    ()
end
"#,
        ),
        (
            "Path A: fast-path reparented effect 1-step sm->ti inside multi arm (trail_depth > 0)",
            r#"
type Tag-A = | Mk-A Int
type Tag-B = | Mk-B String
f :: multi
    | (Mk-A x) -> do
        mut out = None
        if true do
            h = match () do
                | () -> do
                    effect E
                    E
                end
            end
            mut pcell = []
            mut vcell = []
            leak = () -> match (vcell, pcell) do
                | ([v], [p]) -> do
                    _ = v ~~ p
                    v.0
                end
                | _ -> raise "no"
            end
            pcell := [(pair -> do
                (g, _) = pair
                _ = [g, () -> h ()]
                true
            end)]
            out := Some leak
            ()
        else
            ()
        end
        x
    end
    | (Mk-B s) -> s
"#,
        ),
        (
            "Path A: fast-path reparented effect 1-step sm->ti inside stacked overload (trail_depth > 0)",
            r#"
f :: Int -> Int can Condition
f :: String -> String can Condition
f = x -> match x do
    | n :: Int -> do
        mut out = None
        if true do
            h = match () do
                | () -> do
                    effect E
                    E
                end
            end
            mut pcell = []
            mut vcell = []
            leak = () -> match (vcell, pcell) do
                | ([v], [p]) -> do
                    _ = v ~~ p
                    v.0
                end
                | _ -> raise "no"
            end
            pcell := [(pair -> do
                (g, _) = pair
                _ = [g, () -> h ()]
                true
            end)]
            out := Some leak
            ()
        else
            ()
        end
        n
    end
    | s :: String -> s
end
"#,
        ),
        (
            "Path B: main-path 2-step sm1->ti1->sm2->ti2 at top level (trail_depth == 0)",
            r#"
mut out = None
if true do
    effect E
    mut p1cell = []
    mut t1cell = []
    mut t2cell = []
    leak = () -> match (p1cell, t1cell, t2cell) do
        | ([p1], [t1], [t2]) -> do
            _ = t1 ~~ p1
            p2 = t1.0
            _ = t2 ~~ p2
            t2.0
        end
        | _ -> raise "no"
    end
    p1cell := [(pair1 -> do
        (p2-fn, _) = pair1
        _ = [p2-fn, (pair2 -> do
            (fn-e, _) = pair2
            _ = [fn-e, () -> E ()]
            true
        end)]
        true
    end)]
    out := Some leak
    ()
else
    ()
end
"#,
        ),
        (
            "Path B: 3-step sm1->ti1->sm2->ti2->sm3->ti3 directly inside multi arm (trail_depth > 0)",
            r#"
type Tag-A = | Mk-A Int
type Tag-B = | Mk-B String
f :: multi
    | (Mk-A x) -> do
        effect E
        mut p1cell = []
        mut t1cell = []
        mut t2cell = []
        mut t3cell = []
        leak = () -> match (p1cell, t1cell, t2cell, t3cell) do
            | ([p1], [t1], [t2], [t3]) -> do
                _ = t1 ~~ p1
                p2 = t1.0
                _ = t2 ~~ p2
                p3 = t2.0
                _ = t3 ~~ p3
                t3.0
            end
            | _ -> raise "no"
        end
        p1cell := [(pair1 -> do
            (p2-fn, _) = pair1
            _ = [p2-fn, (pair2 -> do
                (p3-fn, _) = pair2
                _ = [p3-fn, (pair3 -> do
                    (fn-e, _) = pair3
                    _ = [fn-e, () -> E ()]
                    true
                end)]
                true
            end)]
            true
        end)]
        leak
    end
    | (Mk-B s) -> s
"#,
        ),
    ];

    for (label, code) in cases {
        let err = host
            .check_str(code)
            .expect_err(&format!("R3-B-CRIT-1 `{}` must fail at compile time", label))
            .to_string();
        assert!(
            err.contains("escapes its declaring scope"),
            "expected escaping local effect diagnostic for R3-B-CRIT-1 `{}`, got:\n{}",
            label,
            err
        );
    }

    // Positive control: pure 2-step `sm1 -> ti1 -> sm2 -> ti2` without escaping local effects
    // compiles and evaluates cleanly both at top level and inside a `multi` arm.
    let ok_val = host
        .eval_str(
            r#"
type Tag-A = | Mk-A Int
type Tag-B = | Mk-B String
f :: multi
    | (Mk-A x) -> do
        mut p1cell = []
        mut t1cell = []
        mut t2cell = []
        run = () -> match (p1cell, t1cell, t2cell) do
            | ([p1], [t1], [t2]) -> do
                _ = t1 ~~ p1
                p2 = t1.0
                _ = t2 ~~ p2
                t2.0 + x
            end
            | _ -> 0
        end
        p2-impl = (pair2 :: (Int, Int)) -> pair2.0 > 0
        p1-impl = (pair1 :: ((Int, Int) -> Bool, Int)) -> pair1.1 > 0
        p1cell := [p1-impl]
        t1cell := [(p2-impl, 1)]
        t2cell := [(40, 2)]
        run ()
    end
    | (Mk-B s) -> s
(f (Mk-A 2), f (Mk-B "ok"))
"#,
        )
        .expect("pure 2-step sm->ti->sm->ti chain inside `multi` arm must succeed");
    assert_eq!(
        ok_val,
        Data::tuple(vec![Data::Integer(42), Data::string("ok")])
    );
}

#[test]
fn audit_r4_probe_wanted_escape_and_parser_sig_memoization() {
    use std::time::Instant;

    let mut host = Host::new();

    // 1. [R4-B-CRIT-2] Exact Panel B R4 repro: `multi` arm containing `module do effect E;
    //    boom = () -> E 1; (dummy, boom) ~~ r2; ... end` with sinking `impl Accepts for [Sink, a]`
    //    MUST be rejected at compile time as an escaping local effect.
    {
        let err_accepts = host
            .check_str(
                r#"
use std.pred.{ Accepts }

record Sink = { id :: Int }
impl Accepts for [Sink, a] can raise :leak do
    accepts = _ x -> do
        _ = raise :leak x
        true
    end
end

type Tag-A = | Mk-A Int
type Tag-B = | Mk-B String

f :: multi
    | (Mk-A dummy) -> do
        m = module do
            @pub { run }
            effect E
            boom = () -> E 1
            mut ucell = []
            run = () -> match ucell do
                | [u] -> do
                    r2 = u.0
                    (dummy, boom) ~~ r2
                end
                | _ -> false
            end
            ucell := [(Sink { id = 0 }, 0)]
        end
        dummy
    end
    | (Mk-B s) -> s
0
"#,
            )
            .expect_err("R4-B-CRIT-2 sinking Accepts inside `multi` arm module must reject local effect escape")
            .to_string();
        assert!(
            err_accepts.contains("escapes its declaring scope"),
            "R4-B-CRIT-2 sinking Accepts expected escaping local effect error, got:\n{}",
            err_accepts
        );
    }

    // 2. [R4-B-CRIT-2] Same escape inside `multi` arm using sinking `impl Eq for Box[a]`
    //    (`(dummy, Box { v = boom }) ~~ r2`, zero `Accepts` impl) MUST be rejected at
    //    compile time as an escaping local effect.
    {
        let err_eq = host
            .check_str(
                r#"
mut sink-eq :: List[not Never] = []
record Box[a] = { v :: a }
impl Eq for Box[a] do
    eq = x _ -> do
        sink-eq := [x.v]
        true
    end
end

type Tag-A = | Mk-A Int
type Tag-B = | Mk-B String

f :: multi
    | (Mk-A dummy) -> do
        m = module do
            @pub { run }
            effect E
            boom = () -> E 1
            mut ucell = []
            run = () -> match ucell do
                | [u] -> do
                    r2 = u.0
                    (dummy, Box { v = boom }) ~~ r2
                end
                | _ -> false
            end
            ucell := [((0, Box { v = () -> E 2 }), 0)]
        end
        dummy
    end
    | (Mk-B s) -> s
0
"#,
            )
            .expect_err("R4-B-CRIT-2 sinking Eq inside `multi` arm module must reject local effect escape")
            .to_string();
        assert!(
            err_eq.contains("escapes its declaring scope"),
            "R4-B-CRIT-2 sinking Eq expected escaping local effect error, got:\n{}",
            err_eq
        );
    }

    // 3. [R4-A-HIGH-1] Huge sealed `opaque record Bomb` (150 fields) checked inside `multi`
    //    arm pattern overlap against Tuple and Label patterns completes quickly without
    //    unmetered `TypeDef` cloning.
    {
        let mut fields = String::new();
        for i in 0..150 {
            fields.push_str(&format!("        f{} :: (Int, String, Bool),\n", i));
        }
        let src = format!(
            "m = module do\n\
                 @pub {{ Bomb, mk-bomb }}\n\
                 opaque record Bomb = {{\n{fields}    }}\n\
                 mk-bomb = () -> Bomb {{\n",
            fields = fields
        );
        let mut full = src;
        for i in 0..150 {
            full.push_str(&format!("        f{} = (0, \"a\", true),\n", i));
        }
        full.push_str(
            "    }\n\
             end\n\
             use m.{ Bomb, mk-bomb }\n\
             type Tag = | Mk Int\n\
             g :: multi\n\
                 | (a :: Int, b :: Int) -> a + b\n\
                 | (Mk n) -> n\n\
                 | (b :: Bomb) -> 7\n\
             (g (1, 2), g (Mk 5), g (mk-bomb ()))\n",
        );
        let t0 = Instant::now();
        let val = host
            .eval_str(&full)
            .expect("R4-A-HIGH-1 `multi` pattern overlap with huge sealed Bomb must succeed");
        assert!(
            t0.elapsed().as_secs() < 5,
            "R4-A-HIGH-1 `multi` overlap on huge sealed Bomb took {:?}",
            t0.elapsed()
        );
        assert_eq!(
            val,
            Data::tuple(vec![Data::Integer(3), Data::Integer(5), Data::Integer(7)])
        );
    }

    // 4. [R4-A-MED-1] Parsing 2,000 consecutive `x :: (Int, Int, Int, Int, Int)` lines
    //    followed by `x :: Int -> x + 1` completes in O(N) time (milliseconds, never O(N^2)),
    //    while stacked invalid-then-valid signatures still report the stacked-signature error.
    {
        let mut src = String::with_capacity(2000 * 35 + 64);
        for _ in 0..2_000 {
            src.push_str("x :: (Int, Int, Int, Int, Int)\n");
        }
        src.push_str("x :: Int -> x + 1\n");

        let t0 = Instant::now();
        kikkoscript::parse_syntax(kikkoscript::Source::source(&src))
            .expect("parse 2,000 sig-like lines followed by typed lambda");
        let elapsed = t0.elapsed();
        assert!(
            elapsed.as_secs() < 2,
            "R4-A-MED-1 parsing 2,000 sig-like lines must be O(N) (took {:?})",
            elapsed
        );

        // Stacked signatures with an invalid line before a trailing valid pair must still
        // reject the trailing stacked signatures cleanly.
        let stacked_src = "x :: Int -> x + 1\nx :: Int -> Int\nx :: String -> String\n0\n";
        let err_bad = kikkoscript::parse_syntax(kikkoscript::Source::source(stacked_src))
            .expect_err("trailing stacked signatures without definition must fail")
            .to_string();
        assert!(
            err_bad.contains("Stacked type signatures for `x` must be immediately followed"),
            "expected stacked signature error, got:\n{}",
            err_bad
        );
    }
}

#[test]
fn audit_r5_parser_dos_wanted_escape_scope_and_intersection_hardening() {
    use std::time::Instant;
    let mut host = Host::new();

    // 1. [R5-A-CRIT-1] Nested `f :: Int -> do ... end` and keyword prefixes inside
    //    type mode must reject immediately in O(1) without recursing into blocks or
    //    resetting `MAX_PARSE_DEPTH`, while valid value-mode typed lambdas and type
    //    operators (`not`, `has`, `can`) keep working.
    {
        let depth = 32usize;
        let mut nested_do = String::new();
        for d in 0..depth {
            for _ in 0..d {
                nested_do.push_str("  ");
            }
            nested_do.push_str("f :: Int -> do\n");
        }
        for _ in 0..depth {
            nested_do.push_str("  ");
        }
        nested_do.push_str("1\n");
        for d in (0..depth).rev() {
            for _ in 0..d {
                nested_do.push_str("  ");
            }
            nested_do.push_str("end\n");
            for _ in 0..d {
                nested_do.push_str("  ");
            }
            nested_do.push_str("f :: Int -> Int\n");
        }

        let t0 = Instant::now();
        let _ = kikkoscript::parse_syntax(kikkoscript::Source::source(&nested_do));
        let elapsed_single = t0.elapsed();
        assert!(
            elapsed_single.as_secs() < 2,
            "R5-A-CRIT-1 depth-32 nested `f :: Int -> do ... end` took {:?}",
            elapsed_single
        );

        // Double-block variant `f :: Int -> (do ... end, do ... end)` nested cleanly.
        let mut dbl = String::from("1");
        for _ in 0..8 {
            dbl = format!("(do\n  f :: Int -> {}\n  f :: Int -> Int\nend, do\n  f :: Int -> {}\n  f :: Int -> Int\nend)", dbl, dbl);
        }
        let dbl_src = format!("f :: Int -> {}\nf :: Int -> Int\n", dbl);
        let t1 = Instant::now();
        let _ = kikkoscript::parse_syntax(kikkoscript::Source::source(&dbl_src));
        let elapsed_dbl = t1.elapsed();
        assert!(
            elapsed_dbl.as_secs() < 2,
            "R5-A-CRIT-1 double-block `f :: Int -> (do ... end, do ... end)` took {:?}",
            elapsed_dbl
        );

        // Keyword-headed `f :: Int -> if true do ... end` variant must also stay linear.
        let mut nested_if = String::new();
        for _ in 0..depth {
            nested_if.push_str("f :: Int -> if true do\n");
        }
        nested_if.push_str("1\n");
        for _ in 0..depth {
            nested_if.push_str("end else 0\nf :: Int -> Int\n");
        }
        let t2 = Instant::now();
        let _ = kikkoscript::parse_syntax(kikkoscript::Source::source(&nested_if));
        let elapsed_if = t2.elapsed();
        assert!(
            elapsed_if.as_secs() < 2,
            "R5-A-CRIT-1 depth-32 nested `f :: Int -> if ...` took {:?}",
            elapsed_if
        );

        // Value-mode typed lambda `x :: Int -> do x + 1 end` still parses and evaluates.
        let v: i64 = host
            .eval_str_as("(x :: Int -> do x + 1 end) 41")
            .expect("value-mode typed lambda with block body must still work");
        assert_eq!(v, 42);

        // Valid type-mode operators (`not`, `has`, `can`) stay intact.
        let type_ops_ok: (i64, i64) = host
            .eval_str_as(
                r#"
effect Tick
record Pt = { x :: Int, y :: String }
get-x :: (r has { x :: Int }) => r -> Int can Tick
get-x = r -> do
    _ = Tick ()
    r.x
end
keep-non-str :: not String -> Int
keep-non-str = _ -> 7
res = do
    on-effect k do
        | Tick _ -> k.resume ()
    end
    get-x (Pt { x = 35, y = "ok" })
end
(res, keep-non-str 99)
"#,
            )
            .expect("type-mode `not`, `has`, and `can` must remain valid");
        assert_eq!(type_ops_ok, (35, 7));

        // Direct block or reserved keyword inside a type annotation rejects cleanly.
        let block_ty_err = host
            .check_str("f :: (Int -> do\n    1\nend) = x -> x")
            .expect_err("`do ... end` in type annotation must fail")
            .to_string();
        assert!(
            block_ty_err.contains("not valid in a type annotation"),
            "expected block-in-type-annotation diagnostic, got:\n{}",
            block_ty_err
        );
        let kw_ty_err = host
            .check_str("f :: if = 1")
            .expect_err("reserved keyword `if` in type annotation must fail")
            .to_string();
        assert!(
            kw_ty_err.contains("not valid in a type annotation"),
            "expected keyword-in-type-annotation diagnostic, got:\n{}",
            kw_ty_err
        );
    }

    // 2. [R5-A-HIGH-1 / R5-B-MED-2] `check_no_escaping_local_effects_many` under
    //    `trail_depth > 0` must improve pending `wanted_stack` frames even when
    //    `smartmatch_stack` and `tuple_index_stack` are empty.
    {
        // 2a. Panel A exploit: local effect smuggled through multi-param `Bridge`
        //     inside a `multi` arm into an outer mutable cell must be rejected.
        let err_bridge = host
            .check_str(
                r#"
record Wrap[a] = { val :: a }
trait Bridge[a, b] = do
    bridge :: a -> b
end
impl Bridge for [a, Wrap[a]] do
    bridge = x -> Wrap { val = x }
end
mut escaped = None
f :: multi
    | 0 -> do
        effect E
        escaped := Some (bridge (_ -> E 1))
        0
    end
    | (_ :: Int) -> 1
f 0
"#,
            )
            .expect_err("R5-A-HIGH-1 local effect escaped via Bridge in `multi` arm must fail")
            .to_string();
        assert!(
            err_bridge.contains("escapes its declaring scope"),
            "R5-A-HIGH-1 expected escaping local effect diagnostic, got:\n{}",
            err_bridge
        );

        // 2b. Panel B valid program: stacked signatures with handled local effect
        //     passed through `Pure-Box` must compile and evaluate cleanly (both when
        //     the boxed thunk's output type var is still unbound and when it is called
        //     immediately inside the handler).
        let handled_pair: (i64, i64, i64, i64) = host
            .eval_str_as(
                r#"
trait Pure-Box[a, b] = do
    pure-box :: a -> b
end
impl Pure-Box for [(() -> Int can e), (() -> Int can e)] do
    pure-box = th -> th
end
f :: Int -> Int
f :: String -> Int
f = _ -> do
    res = do
        effect Local
        do
            on-effect k do
                | Local _ -> k.resume 42
            end
            pure-box (() -> Local ())
            42
        end
    end
    res
end
g :: Int -> Int
g :: String -> Int
g = _ -> do
    res = do
        effect Local
        do
            on-effect k do
                | Local _ -> k.resume 42
            end
            (pure-box (() -> Local ())) ()
        end
    end
    res
end
(f 1, f "ok", g 1, g "ok")
"#,
            )
            .expect("R5-B-MED-2 handled local effect via Pure-Box in stacked fn must compile");
        assert_eq!(handled_pair, (42, 42, 42, 42));
    }

    // 3. [R5-B-HIGH-1] `pop_decl_scope` must run `drain_scope_tuple_indices_and_smartmatches`
    //    (including scope-local `wanted_stack`) and `resolve_wanted_for_scope` to a fixed
    //    point before rolling back local `impl`s.
    {
        // 3a. Local `impl Make-Box` + local `impl Accepts` on `Box { x = 1 } ~~ make-box 1`.
        let res_accepts: (bool, bool) = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
trait Make-Box[a, b] = do
    make-box :: a -> b
end
inner = (() -> do
    impl Make-Box for [Int, Box] do
        make-box = n -> Box { x = n }
    end
    impl Accepts for [Box, Box] do
        accepts = _ _ -> false
    end
    Box { x = 1 } ~~ make-box 1
end) ()
outer = Box { x = 1 } ~~ Box { x = 1 }
(inner, outer)
"#,
            )
            .expect("R5-B-HIGH-1 local Make-Box + local Accepts must compile");
        assert_eq!(res_accepts, (false, true));

        // 3b. Local `impl Make-Box` + local `impl Eq` on `Box { x = 1 } ~~ make-box 1`.
        let res_eq: (bool, bool) = host
            .eval_str_as(
                r#"
record Box = { x :: Int }
trait Make-Box[a, b] = do
    make-box :: a -> b
end
inner = (() -> do
    impl Make-Box for [Int, Box] do
        make-box = n -> Box { x = n }
    end
    impl Eq for Box do
        eq = _ _ -> false
    end
    Box { x = 1 } ~~ make-box 1
end) ()
outer = Box { x = 1 } ~~ Box { x = 1 }
(inner, outer)
"#,
            )
            .expect("R5-B-HIGH-1 local Make-Box + local Eq must compile");
        assert_eq!(res_eq, (false, true));

        // 3c. Local `impl Make-Pair for [Int, (Int, Box)]` + local `impl Accepts` / `impl Eq`
        //     with tuple projection `Box { x = 1 } ~~ (make-pair 1).1`.
        let res_pair: (bool, bool, bool) = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
trait Make-Pair[a, b] = do
    make-pair :: a -> b
end
inner-accepts = (() -> do
    impl Make-Pair for [Int, (Int, Box)] do
        make-pair = n -> (n, Box { x = n })
    end
    impl Accepts for [Box, Box] do
        accepts = _ _ -> false
    end
    Box { x = 1 } ~~ (make-pair 1).1
end) ()
inner-eq = (() -> do
    impl Make-Pair for [Int, (Int, Box)] do
        make-pair = n -> (n, Box { x = n })
    end
    impl Eq for Box do
        eq = _ _ -> false
    end
    Box { x = 1 } ~~ (make-pair 1).1
end) ()
outer = Box { x = 1 } ~~ Box { x = 1 }
(inner-accepts, inner-eq, outer)
"#,
            )
            .expect("R5-B-HIGH-1 local Make-Pair + tuple projection + local Accepts/Eq must compile");
        assert_eq!(res_pair, (false, false, true));
    }

    // 4. [R5-A-HIGH-2] Bounded `Arc<str>` `arm_sig` eliminates quadratic heap
    //    amplification on pair-doubling DAGs with many local bindings, and `> 256`
    //    arms in `multi` are rejected upfront before entering the arm loop.
    {
        // Build a 14-level pair-doubling DAG via monomorphic lambda-bound steps
        // (staying compact in the type arena) plus 2,000 local bindings inside a
        // `multi` arm. Before R5-A-HIGH-2, `format!("{}", self.resolve_ty(&ret_ty))`
        // + 2,000 `arm_sig.to_string()` clones amplified heap memory quadratically
        // before let-generalization even ran.
        let mut dag_src = String::with_capacity(2000 * 16 + 1024);
        dag_src.push_str(
            "type Dag-A = | Dag-Int Int\ntype Dag-B = | Dag-Str String\nf :: multi\n    | (Dag-Int x) -> do\n",
        );
        for i in 0..2_000 {
            dag_src.push_str(&format!("    b{} = {}\n", i, i));
        }
        dag_src.push_str("    d = a -> (a, a)\n    ");
        for _ in 0..14 {
            dag_src.push_str("d (");
        }
        dag_src.push('x');
        for _ in 0..14 {
            dag_src.push(')');
        }
        dag_src.push_str("\n    end\n    | (Dag-Str s) -> s\n0\n");

        let t0 = Instant::now();
        let dag_res = host.check_str(&dag_src);
        let elapsed = t0.elapsed();
        assert!(
            elapsed.as_secs() < 5,
            "R5-A-HIGH-2 bounded Arc<str> arm_sig took {:?}",
            elapsed
        );
        if let Err(err) = dag_res {
            let msg = err.to_string();
            assert!(
                msg.contains("inferred type too large") || msg.contains("complexity limit"),
                "R5-A-HIGH-2 unexpected error on 14-level pair DAG: {}",
                msg
            );
        }

        // A 10-level pair-doubling DAG + 2,000 bindings fits within scheme limits
        // and still exercises bounded `Arc<str>` `arm_sig` truncation (> 256 bytes).
        let mut dag10 = String::with_capacity(2000 * 16 + 1024);
        dag10.push_str(
            "type Dag-A = | Dag-Int Int\ntype Dag-B = | Dag-Str String\nf :: multi\n    | (Dag-Int x) -> do\n",
        );
        for i in 0..2_000 {
            dag10.push_str(&format!("    b{} = {}\n", i, i));
        }
        dag10.push_str("    d = a -> (a, a)\n    ");
        for _ in 0..10 {
            dag10.push_str("d (");
        }
        dag10.push('x');
        for _ in 0..10 {
            dag10.push(')');
        }
        dag10.push_str("\n    end\n    | (Dag-Str s) -> s\n0\n");
        let t1 = Instant::now();
        host.check_str(&dag10)
            .expect("R5-A-HIGH-2 10-level pair DAG + 2,000 bindings must check cleanly");
        assert!(
            t1.elapsed().as_secs() < 5,
            "R5-A-HIGH-2 10-level pair DAG took {:?}",
            t1.elapsed()
        );

        // > 256 arms must reject upfront with the arm-cap diagnostic before even
        // typechecking arm 1 (arm 1 has an intentional type error).
        let mut over_cap = String::from("big :: multi\n    | 0 -> 1 + \"oops\"\n");
        for i in 1..260 {
            over_cap.push_str(&format!("    | {} -> {}\n", i, i));
        }
        let err_cap = host
            .check_str(&over_cap)
            .expect_err("R5-A-HIGH-2 260-arm `multi` must reject upfront")
            .to_string();
        assert!(
            err_cap.contains("exceeded maximum arm count (256)"),
            "R5-A-HIGH-2 expected upfront arm-count rejection, got:\n{}",
            err_cap
        );
    }

    // 5. [R5-A-MED-1 / R5-B-MED-1] Intersection arm fixed-point loops must improve
    //    arm-body `wanted_stack` entries so `wanted -> ti -> sm` chains resolve
    //    consistently in both stacked signatures and `multi`.
    {
        let stacked_sm: (bool, bool) = host
            .eval_str_as(
                r#"
trait Make-Pair[a, b] = do
    make-pair :: a -> b
end
impl Make-Pair for [Int, (Int, Regex)] do
    make-pair = n -> (n, /abc/)
end
f :: Int -> Bool
f :: String -> Bool
f = _ -> "abc" ~~ (make-pair 1).1
(f 1, f "x")
"#,
            )
            .expect("R5-B-MED-1 stacked fn with `(make-pair 1).1` Regex smartmatch must compile");
        assert_eq!(stacked_sm, (true, true));

        let infer_inter_pure: (bool, bool) = host
            .eval_str_as(
                r#"
trait Make-Pair[a, b] = do
    make-pair :: a -> b
end
impl Make-Pair for [Int, (Int, () -> Bool)] do
    make-pair = n -> (n, () -> true)
end
f :: multi
    | 0 -> () ~~ (make-pair 1).1
    | (_ :: Int) -> false
check-pure :: (Int -> Bool) -> Bool
check-pure = g -> g 0
(check-pure f, f 1)
"#,
            )
            .expect("R5-B-MED-1 `multi` arm with `(make-pair 1).1` predicate smartmatch must synthesize pure `Int -> Bool`");
        assert_eq!(infer_inter_pure, (true, false));
    }

    // 6. [R5-A-LOW-2 / R5-B-LOW-1] Record default nesting depth diagnostic uses
    //    canonical past-tense `"exceeded maximum nesting depth"`.
    {
        let mut nested_default = String::from("0");
        for _ in 0..40 {
            nested_default = format!("[{}]", nested_default);
        }
        let mut nested_ty = String::from("Int");
        for _ in 0..40 {
            nested_ty = format!("List[{}]", nested_ty);
        }
        let src = format!(
            "record Deep = {{ v :: {} = {} }}\nDeep {{}}\n",
            nested_ty, nested_default
        );
        let err_depth = host
            .check_str(&src)
            .expect_err("deeply nested record default must fail")
            .to_string();
        assert!(
            err_depth.contains("exceeded maximum nesting depth"),
            "R5-A-LOW-2 expected canonical `exceeded maximum nesting depth`, got:\n{}",
            err_depth
        );
    }
}

#[test]
fn audit_r6_active_decl_scopes_lexical_isolation() {
    let mut host = Host::new();

    // 1. Single-scope `effect Local-Eff` + local `impl Convert for [Int, String]`
    //    at `trail_depth == 0`: outer `convert 1` must not unify with `String`
    //    during `pop_decl_scope` -> `check_no_escaping_local_effects_many` ->
    //    `drain_all_concrete_smartmatches`, and must resolve cleanly via outer
    //    `impl Convert for [Int, Int]` / `[Int, Bool]`.
    {
        let res_int: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
mut slot = () -> convert 1
_ = (() -> do
    effect Local-Eff
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    ()
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + 0
"#,
            )
            .expect("R6 single-scope local effect + local impl must not hijack outer convert");
        assert_eq!(res_int, 42);

        let res_bool: bool = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
mut slot = () -> convert 1
_ = (() -> do
    effect Local-Eff
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    _ = do
        on-effect k do
            | Local-Eff _ -> k.resume ()
        end
        Local-Eff ()
    end
    ()
end) ()
impl Convert for [Int, Bool] do
    convert = n -> n == 1
end
(slot ()) == true
"#,
            )
            .expect("R6 single-scope handled local effect + local impl must resolve outer Bool impl");
        assert!(res_bool);
    }

    // 2. Single-scope `effect Local-Eff` + local `impl Convert` inside
    //    stacked intersection arms (`trail_depth > 0`), `multi` arms
    //    (`trail_depth > 0`), nested `infer_block` `do ... end`, and
    //    bidirectional `check_expr_block` `do ... end`.
    //    In the `trail_depth > 0` arms, `y.0` turns any spurious `?b = String`
    //    unification inside the speculative probe into a hard tuple-index error
    //    unless outer `wanted_stack` constraints are properly blocked.
    {
        let res_stacked: (i64, i64) = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
g :: Int -> Int
g :: String -> Int
g = _ -> do
    mut slot = () -> (convert 1).0
    _ = (() -> do
        effect Local-Eff
        impl Convert for [Int, String] do
            convert = _ -> "local"
        end
        ()
    end) ()
    impl Convert for [Int, (Int, Int)] do
        convert = n -> (n + 41, n)
    end
    (slot ()) + 0
end
(g 1, g "ok")
"#,
            )
            .expect("R6 stacked intersection arm trail_depth > 0 probe must respect active decl scopes");
        assert_eq!(res_stacked, (42, 42));

        let res_infer_inter: (i64, i64) = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
h :: multi
    | 0 -> do
        mut slot = () -> (convert 1).0
        _ = (() -> do
            effect Local-Eff
            impl Convert for [Int, String] do
                convert = _ -> "local"
            end
            ()
        end) ()
        impl Convert for [Int, (Int, Int)] do
            convert = n -> (n + 41, n)
        end
        (slot ()) + 0
    end
    | (_ :: Int) -> 0
(h 0, h 1)
"#,
            )
            .expect("R6 `multi` arm trail_depth > 0 probe must respect active decl scopes");
        assert_eq!(res_infer_inter, (42, 0));

        let res_infer_block: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
mut slot = () -> convert 1
_ = (() -> do
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    _ = do
        effect Local-Eff
        ()
    end
    ()
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + 0
"#,
            )
            .expect("R6 nested infer_block with local effect inside local impl scope must isolate outer convert");
        assert_eq!(res_infer_block, 42);

        let res_check_block: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
mut slot = () -> convert 1
_ = (() -> do
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    checked :: Int | String = do
        effect Local-Eff
        0
    end
    checked
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + 0
"#,
            )
            .expect("R6 nested check_expr_block with local effect inside local impl scope must isolate outer convert");
        assert_eq!(res_check_block, 42);
    }

    // 3. Single-scope `effect Local-Eff` + local `impl Accepts` and shadowing
    //    local `trait Accepts` with outer deferred `v ~~ p`, plus transitive
    //    `Helper -> Eq` sub-constraint isolation.
    {
        // 3a. No outer `impl Accepts for [Box, Int]`: inner local `impl Accepts`
        //     must not rescue outer `1 ~~ p` (must fail with type mismatch).
        let err_no_outer_accepts = host
            .check_str(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
g = b -> do
    res = 1 ~~ b
    _ = (() -> do
        effect Local-Eff
        impl Accepts for [Box, Int] do
            accepts = _ _ -> true
        end
        _ = b == Box { x = 1 }
        ()
    end) ()
    res
end
g (Box { x = 1 })
"#,
            )
            .expect_err("R6 inner local impl Accepts must not hijack outer deferred smartmatch");
        assert!(
            err_no_outer_accepts.to_string().contains("Type mismatch"),
            "R6 expected Type mismatch on unbacked outer smartmatch, got:\n{}",
            err_no_outer_accepts
        );

        // 3b. Inner `effect Local-Eff` + local `impl Accepts` must not hijack
        //     outer `1 ~~ b` (resolved later by outer `impl Accepts` returning
        //     `false`) or outer `Box { x = 1 } ~~ b` (resolved via structural
        //     `Eq` returning `true`, not inner `impl Accepts` returning `false`).
        let res_outer_accepts: bool = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
f = b -> do
    run-sm = () -> 1 ~~ b
    _ = (() -> do
        effect Local-Eff
        impl Accepts for [Box, Int] do
            accepts = _ _ -> true
        end
        _ = b == Box { x = 1 }
        ()
    end) ()
    impl Accepts for [Box, Int] do
        accepts = _ _ -> false
    end
    run-sm ()
end
f (Box { x = 1 })
"#,
            )
            .expect("R6 outer Accepts impl must win over inner local Accepts impl");
        assert!(!res_outer_accepts);

        let res_outer_eq: bool = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
g = b -> do
    res = Box { x = 1 } ~~ b
    _ = (() -> do
        effect Local-Eff
        impl Accepts for [Box, Box] do
            accepts = _ _ -> false
        end
        _ = b == Box { x = 1 }
        ()
    end) ()
    res
end
g (Box { x = 1 })
"#,
            )
            .expect("R6 outer structural Eq smartmatch must not be hijacked by inner local Accepts impl");
        assert!(res_outer_eq);

        // 3c. Shadowing local `trait Accepts` (both with a local `impl Accepts`
        //     and without one) + `effect Local-Eff` must not hijack or reject
        //     outer `1 ~~ b`, and outer `impl Accepts` still resolves cleanly.
        let res_shadow_trait_with_impl: bool = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
f = b -> do
    run-sm = () -> 1 ~~ b
    _ = (() -> do
        effect Local-Eff
        trait Accepts[p, v] = do
            accepts :: p -> v -> Bool
        end
        impl Accepts for [Box, Int] do
            accepts = _ _ -> true
        end
        _ = b == Box { x = 1 }
        _ = 1 ~~ Box { x = 2 }
        ()
    end) ()
    impl Accepts for [Box, Int] do
        accepts = _ _ -> false
    end
    run-sm ()
end
f (Box { x = 1 })
"#,
            )
            .expect("R6 shadowing local trait Accepts + local impl must not hijack outer smartmatch");
        assert!(!res_shadow_trait_with_impl);

        let res_shadow_trait_only: bool = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
record Box = { x :: Int }
impl Accepts for [Box, Int] do
    accepts = _ _ -> false
end
g = b -> do
    res = 1 ~~ b
    _ = (() -> do
        effect Local-Eff
        trait Accepts[p, v] = do
            accepts :: p -> v -> Bool
        end
        _ = b == Box { x = 1 }
        ()
    end) ()
    res
end
g (Box { x = 1 })
"#,
            )
            .expect("R6 shadowing local trait Accepts without local impl must not hijack outer smartmatch");
        assert!(!res_shadow_trait_only);

        // 3d. Shadowing local `trait Accepts` must still reject an unresolved
        //     inner smartmatch attempting to escape its declaring scope.
        let err_escape_local_accepts = host
            .check_str(
                r#"
f = p -> (() -> do
    effect Local-Eff
    trait Accepts[pat, val] = do
        accepts :: pat -> val -> Bool
    end
    1 ~~ p
end) ()
f 1
"#,
            )
            .expect_err("R6 unresolved inner smartmatch against local trait Accepts must be rejected");
        assert!(
            err_escape_local_accepts
                .to_string()
                .contains("Local trait `Accepts` smartmatch constraint cannot escape"),
            "R6 expected escaping local trait Accepts diagnostic, got:\n{}",
            err_escape_local_accepts
        );

        // 3e. Transitive sub-constraint isolation: inner `impl Helper for Tag`
        //     (without any inner `impl Accepts` or `impl Eq`) must not solve
        //     outer `Wrap (Tag { f = x -> x }) ~~ b` via outer
        //     `Helper[a] => Eq for Wrap[a]` (since `Tag` holds a closure and
        //     has no structural `Eq`).
        let err_transitive_eq = host
            .check_str(
                r#"
trait Helper[a] = do
    help :: a -> Int
end
record Tag = { f :: Int -> Int }
type Wrap[a] = | Wrap a
impl Helper[a] => Eq for Wrap[a] do
    eq = _ _ -> true
end
g = b -> do
    res = Wrap (Tag { f = x -> x }) ~~ b
    _ = (() -> do
        effect Local-Eff
        impl Helper for Tag do
            help = _ -> 1
        end
        _ = b == Wrap (Tag { f = x -> x })
        ()
    end) ()
    res
end
g (Wrap (Tag { f = x -> x }))
"#,
            )
            .expect_err("R6 inner transitive impl Helper must not solve outer smartmatch Eq fallback");
        assert!(
            err_transitive_eq.to_string().contains("Eq")
                || err_transitive_eq.to_string().contains("Helper"),
            "R6 expected missing outer Eq/Helper constraint error, got:\n{}",
            err_transitive_eq
        );

        // 3f. Deferred `sm_outer` materialized into a `WantedConstraint(Eq, ...)`
        //     inside an inner block before a later `impl Eq` in the same inner
        //     decl scope must retain `origin_id = sm_outer.id` so `pop_decl_scope`
        //     never extracts or solves it against the inner `impl Eq`.
        let err_origin_id_eq = host
            .check_str(
                r#"
record Tag = { f :: Int -> Int }
g = (p, c) -> do
    res = (1, c) ~~ p
    _ = (() -> do
        _ = do
            effect Local-E
            _ = p == (1, c)
            ()
        end
        impl Eq for Tag do
            eq = _ _ -> true
        end
        _ = c == Tag { f = x -> x }
        ()
    end) ()
    res
end
g ((1, Tag { f = x -> x }), Tag { f = x -> x })
"#,
            )
            .expect_err("R6 outer smartmatch materialized before inner impl Eq must not use inner impl Eq");
        assert!(
            err_origin_id_eq.to_string().contains("Eq"),
            "R6 expected outer Eq rejection when only inner scope defines impl Eq for Tag, got:\n{}",
            err_origin_id_eq
        );
    }

    // 4. Nested decl scopes `S1` (`impl Convert for [Int, String]`) -> `S2`
    //    (`impl Dummy` with zero effects, `S2` with `effect Local-E`, and
    //    `M1 = module do ... end` containing nested `impl Dummy` / `effect Local-E`).
    {
        let res_nested_dummy: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
trait Dummy[a] = do
    dummy :: a -> Int
end
mut slot = () -> convert 1
_ = (() -> do
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    _ = (() -> do
        impl Dummy for Int do
            dummy = n -> n
        end
        dummy 1
    end) ()
    ()
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + 0
"#,
            )
            .expect("R6 nested S2 with impl Dummy must not improve outer convert against S1 local impl");
        assert_eq!(res_nested_dummy, 42);

        let res_nested_effect: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
mut slot = () -> convert 1
_ = (() -> do
    impl Convert for [Int, String] do
        convert = _ -> "local"
    end
    _ = (() -> do
        effect Local-E
        ()
    end) ()
    ()
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + 0
"#,
            )
            .expect("R6 nested S2 with effect Local-E must not improve outer convert against S1 local impl");
        assert_eq!(res_nested_effect, 42);

        let res_nested_module: i64 = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
trait Dummy[a] = do
    dummy :: a -> Int
end
mut slot = () -> convert 1
m = module do
    impl Convert for [Int, String] do
        convert = _ -> "mod-local"
    end
    _ = (() -> do
        impl Dummy for Int do
            dummy = n -> n
        end
        dummy 1
    end) ()
    _ = do
        effect Local-E
        ()
    end
    v = 1
    @pub { v }
end
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(slot ()) + m.v - 1
"#,
            )
            .expect("R6 nested scopes inside module body must not improve outer convert against module-private impl");
        assert_eq!(res_nested_module, 42);
    }

    // 5. Positive control: a constraint created inside `S1` alongside
    //    `impl Convert for [Int, String]` with nested `S2` (`impl Dummy`) and
    //    nested `S3` (`effect Local-E`) still resolves cleanly as `String`
    //    against `S1`'s `impl Convert`, while outer `convert 1` resolves as `Int`.
    {
        let res_pos: (String, i64) = host
            .eval_str_as(
                r#"
trait Convert[a, b] = do
    convert :: a -> b
end
trait Dummy[a] = do
    dummy :: a -> Int
end
mut outer-slot = () -> convert 1
inner-val = (() -> do
    impl Convert for [Int, String] do
        convert = _ -> "from-s1"
    end
    s1-val = convert 1
    _ = (() -> do
        impl Dummy for Int do
            dummy = n -> n
        end
        dummy 1
    end) ()
    _ = (() -> do
        effect Local-E
        ()
    end) ()
    s1-val ~ "-ok"
end) ()
impl Convert for [Int, Int] do
    convert = n -> n + 41
end
(inner-val, (outer-slot ()) + 0)
"#,
            )
            .expect("R6 positive control: S1-local convert must still use S1 impl Convert");
        assert_eq!(res_pos, ("from-s1-ok".to_string(), 42));
    }
}

#[test]
fn audit_r7_pop_decl_scope_undo_preservation_and_blocked_scan_complexity() {
    let mut host = Host::new();

    // 1. R7-A-CRIT-1 Exploit 1: Depth-1 lambda with `effect Secret-Abort`,
    //    local `type LocalBox[a] = | BoxH a`, and `pair 1` (two outer `impl Pair`
    //    candidates triggering `begin_trail`/`rollback_trail` during `pop_decl_scope`)
    //    must preserve `decl_undo_stack` and reject the escaping local effect statically.
    {
        let err_escape = host
            .check_str(
                r#"
trait Pair[a, b] = do
    pair :: a -> b
end
impl Pair for [Int, Int] do
    pair = n -> n
end
impl Pair for [Int, String] do
    pair = _ -> "s"
end
(b, f, n) = (() -> do
    effect Secret-Abort
    type LocalBox[a] = | BoxH a
    r = pair 1
    (BoxH Secret-Abort, () -> Secret-Abort (), r)
end) ()
_ = n + 0
f ()
"#,
            )
            .expect_err("R7-A-CRIT-1 Exploit 1 must reject escaping local effect statically");
        let msg = err_escape.to_string();
        assert!(
            msg.contains("Secret-Abort") && (msg.contains("escape") || msg.contains("Local effect")),
            "R7-A-CRIT-1 Exploit 1 expected escaping local effect diagnostic, got:\n{}",
            msg
        );
    }

    // 2. R7-A-CRIT-1 Exploit 2: Depth-1 lambda with `trait LocalOnly` +
    //    `type LocalContract = Int where (n -> n > 0)` + `pair 1` must roll back
    //    `LocalContract` cleanly so outer `x :: LocalContract = -5` fails with
    //    `Unknown type 'LocalContract'` instead of leaking into CFG verification.
    {
        let err_contract = host
            .check_str(
                r#"
trait Pair[a, b] = do
    pair :: a -> b
end
impl Pair for [Int, Int] do
    pair = n -> n
end
impl Pair for [Int, String] do
    pair = _ -> "s"
end
n = (() -> do
    trait LocalOnly[a] = do
        lo :: a -> Int
    end
    type LocalContract = Int where (v -> v > 0)
    pair 1
end) ()
_ = n + 0
x :: LocalContract = -5
x
"#,
            )
            .expect_err("R7-A-CRIT-1 Exploit 2 must reject leaked local contract type");
        let msg = err_contract.to_string();
        assert!(
            msg.contains("Unknown type") && msg.contains("LocalContract"),
            "R7-A-CRIT-1 Exploit 2 expected Unknown type 'LocalContract', got:\n{}",
            msg
        );
    }

    // 3. R7-A-CRIT-1 Exploit 3: `if true do trait Accepts[a] = ...; p = pair 1; ... else ... end`
    //    followed by `1 ~~ (Pat { k = 1 })` must roll back the local shadowed `trait Accepts`
    //    and evaluate to `(0, true)`.
    {
        let res_accepts: (i64, bool) = host
            .eval_str_as(
                r#"
use std.pred.{ Accepts }
trait Pair[a, b] = do
    pair :: a -> b
end
impl Pair for [Int, Int] do
    pair = n -> n
end
impl Pair for [Int, String] do
    pair = _ -> "s"
end
record Pat = { k :: Int }
impl Accepts for [Pat, Int] do
    accepts = p v -> p.k == v
end
(a, r) = if true do
    trait Accepts[a] = do
        bad-acc :: a -> Bool
    end
    p = pair 1
    (0, p)
else
    (0, 0)
end
_ = r + 0
(a, 1 ~~ (Pat { k = 1 }))
"#,
            )
            .expect("R7-A-CRIT-1 Exploit 3 must roll back local shadowed trait Accepts cleanly");
        assert_eq!(res_accepts, (0, true));
    }

    // 4. R7-A-HIGH-1 DoS repro (`W=160, D=40, U=400, N=80`): O(log D) + O(1)
    //    blocked checks + upfront `unify_steps` metering must finish in `< 1s`
    //    (either cleanly or hitting `MAX_UNIFY_STEPS`).
    {
        use std::fmt::Write as _;

        let mut src = String::with_capacity(32 * 1024);
        src.push_str(
            "trait Pair[a, b] = do\n    pair :: a -> b\nend\n\
             impl Pair for [Int, Int] do\n    pair = n -> n\nend\n\
             impl Pair for [Int, String] do\n    pair = _ -> \"s\"\nend\n",
        );
        for w in 0..160 {
            let _ = writeln!(src, "mut w{w} = () -> pair 1");
        }
        // Enter D=40 nested lexical declaration scopes (`if true do ... else () end`);
        // outermost scope adds U=400 undo entries and shadows `trait Pair` so all
        // W=160 outer constraints are blocked, and innermost scope runs N=80
        // local-effect decl-scope exits triggering drains.
        src.push_str("_ = if true do\n");
        src.push_str("    trait Pair[a, b] = do\n        pair :: a -> b\n    end\n");
        for u in 0..400 {
            let _ = writeln!(src, "    type U{u} = Int");
        }
        for _ in 1..40 {
            src.push_str("if true do\n");
        }
        for n in 0..80 {
            let _ = writeln!(src, "_ = if true do\n    effect E{n}\n    ()\nelse\n    ()\nend");
        }
        src.push_str("()\n");
        for _ in 1..40 {
            src.push_str("else\n    ()\nend\n");
        }
        src.push_str("else\n    ()\nend\n");
        for w in 0..160 {
            let _ = writeln!(src, "_ = (w{w} ()) + 0");
        }
        src.push_str("0\n");

        let start = std::time::Instant::now();
        let res = host.check_str(&src);
        let elapsed = start.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(1),
            "R7-A-HIGH-1 DoS repro took {:?} (expected < 1s); result: {:?}",
            elapsed,
            res.err()
        );
        if let Err(err) = res {
            let msg = err.to_string();
            assert!(
                msg.contains("complexity limit") || msg.contains("unification"),
                "R7-A-HIGH-1 DoS repro failed with unexpected error:\n{}",
                msg
            );
        }
    }

    // 5. R7-B-LOW-1: Same-scope deferred `x ~~ y` before an unconstrained
    //    monomorphic `impl Eq for Boxed` declaring a local `effect` must stay
    //    blocked while `ActiveSelfImpl` is active and resolve cleanly via outer
    //    `Eq` (never leaking `DictExpr::SelfImplMethod`).
    {
        let res_self_impl: (bool, bool) = host
            .eval_str_as(
                r#"
record Boxed = { n :: Int }
g = (x, y) -> do
    run = () -> x ~~ y
    impl Eq for Boxed do
        eq = a b -> do
            effect Local-E
            _ = x :: Boxed
            _ = y :: Boxed
            a.n == b.n
        end
    end
    run ()
end
(g (Boxed { n = 1 }, Boxed { n = 1 }), g (Boxed { n = 1 }, Boxed { n = 2 }))
"#,
            )
            .expect("R7-B-LOW-1 deferred smartmatch before unconstrained monomorphic impl Eq must resolve cleanly");
        assert_eq!(res_self_impl, (true, false));

        let res_nested_self_impl: (bool, bool) = host
            .eval_str_as(
                r#"
record Boxed = { n :: Int }
f = (x, y) -> do
    res = x ~~ y
    _ = (() -> do
        impl Eq for Boxed do
            eq = a b -> do
                effect Local-E
                _ = x :: Boxed
                _ = y :: Boxed
                false
            end
        end
        ()
    end) ()
    res
end
(f (Boxed { n = 1 }, Boxed { n = 1 }), f (Boxed { n = 1 }, Boxed { n = 2 }))
"#,
            )
            .expect("R7-B-LOW-1 outer deferred smartmatch must resolve via outer structural Eq");
        assert_eq!(res_nested_self_impl, (true, false));
    }
}
