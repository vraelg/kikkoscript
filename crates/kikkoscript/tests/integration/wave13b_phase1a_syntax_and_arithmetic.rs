use std::sync::Arc;

use kikkoscript::{
    common::{Data, Rat},
    compile_with_prelude,
    docgen::{extract_module_doc, render_module_markdown},
    format_source, ii,
    inspect::{analyze_document, highlight_kk_range_semantic_tokens, SEMANTIC_TOKEN_TYPES},
    is_balanced_input, Fiber, Host, HostBytecode, HostError, Source, Step,
};

#[test]
fn module_keyword_rename_inline_nested_functor_opaque_and_mod_rejection() {
    let mut host = Host::new();

    // Inline module, nested module, `@pub` exports, functor, and opaque type.
    let res: (i64, i64, i64) = host
        .eval_str_as(
            r#"
math = module do
    @pub { add-scaled, inner }
    scale = 10
    add-scaled x y = (x + y) * scale
    inner = module do
        @pub { bump }
        bump n = n + 1
    end
end

make-adder = delta -> module do
    @pub { apply }
    apply x = x + delta
end

vault = module do
    @pub { Secret, make, read }
    opaque type Secret = | Secret Int
    make n = Secret n
    read s = match s do
        | Secret n -> n
    end
end

use math.{ add-scaled }
adder = make-adder 5
s = vault.make 42
(add-scaled 2 3, math.inner.bump (adder.apply 6), vault.read s)
"#,
        )
        .expect("module do ... end suite must evaluate");
    assert_eq!(res, (50, 12, 42));

    // Private member of `module do ... end` stays inaccessible outside.
    let priv_err = host
        .check_str(
            "m = module do\n    @pub { a }\n    secret = 1\n    a = secret\nend\nm.secret\n",
        )
        .expect_err("private binding in module do ... end must be rejected");
    assert!(matches!(priv_err, HostError::Syntax(_)));

    // Retired `mod do ... end` is rejected cleanly because `mod` is an infix operator.
    let old_mod = host
        .check_str("m = mod do\n    @pub { x }\n    x = 1\nend\nm.x\n")
        .expect_err("retired `mod do ... end` must be rejected")
        .to_string();
    assert!(
        old_mod.contains("infix operator"),
        "expected infix operator diagnostic for prefix `mod do`, got:\n{}",
        old_mod
    );

    // Incomplete `module` gives `do ... end` guidance.
    let incomplete_mod = host
        .check_str("m = module\n")
        .expect_err("incomplete `module` must be rejected")
        .to_string();
    assert!(
        incomplete_mod.contains("do ... end"),
        "expected `do ... end` hint for incomplete `module`, got:\n{}",
        incomplete_mod
    );
}

#[test]
fn euclidean_mod_and_truncated_rem_across_int_rat_float_and_precedence() {
    let mut host = Host::new();

    // Int: negative dividend and divisor combinations distinguishing `mod` vs `rem`.
    let int_cases: Vec<i64> = host
        .eval_str_as(
            r#"
[
    7 mod 3,
    7 rem 3,
    (-7) mod 3,
    (-7) rem 3,
    7 mod (-3),
    7 rem (-3),
    (-7) mod (-3),
    (-7) rem (-3),
    0 mod 5,
    0 rem 5,
    (-6) mod 3,
    (-6) rem 3,
]
"#,
        )
        .expect("Int mod/rem cases must evaluate");
    assert_eq!(int_cases, vec![1, 1, 2, -1, 1, 1, 2, -1, 0, 0, 0, 0]);

    // Int mathematical laws: `0 <= a mod b < abs b`, `a mod b == rem-euclid a b`,
    // and `(a / b) * b + (a rem b) == a`.
    let int_laws: bool = host
        .eval_str_as(
            r#"
pairs = [(-17, 5), (17, -5), (-17, -5), (17, 5), (-10, 5), (0, -3)]
all (p -> do
    (a, b) = p
    m = a mod b
    r = a rem b
    (m >= 0) and (m < abs b) and (m == rem-euclid a b) and (((a / b) * b + r) == a)
end) pairs
"#,
        )
        .expect("Int mod/rem laws must evaluate");
    assert!(int_laws);

    // Rat: exact Euclidean `mod` vs truncated `rem`.
    let rat_ok: bool = host
        .eval_str_as(
            r#"
(
    ((-7.0) mod 3.0 == 2.0)
    and ((-7.0) rem 3.0 == -1.0)
    and (7.0 mod (-3.0) == 1.0)
    and (7.0 rem (-3.0) == 1.0)
    and ((-7.0) mod (-3.0) == 2.0)
    and ((-7.0) rem (-3.0) == -1.0)
    and ((-1.5) mod 1.0 == 0.5)
    and ((-1.5) rem 1.0 == -0.5)
    and ((rat (-7) 2) mod (rat 3 2) == rat 1 1)
    and ((rat (-7) 2) rem (rat 3 2) == rat (-1) 2)
)
"#,
        )
        .expect("Rat mod/rem cases must evaluate");
    assert!(rat_ok);

    // Float: IEEE-aware Euclidean `mod` vs truncated `rem`.
    let float_ok: bool = host
        .eval_str_as(
            r#"
nan-val = sqrt (-1.0e0)
(
    ((-7.0e0) mod 3.0e0 == 2.0e0)
    and ((-7.0e0) rem 3.0e0 == -1.0e0)
    and (7.0e0 mod (-3.0e0) == 1.0e0)
    and (7.0e0 rem (-3.0e0) == 1.0e0)
    and ((-7.0e0) mod (-3.0e0) == 2.0e0)
    and ((-7.0e0) rem (-3.0e0) == -1.0e0)
    and ((-0.25e0) mod 1.0e0 == 0.75e0)
    and ((-0.25e0) rem 1.0e0 == -0.25e0)
    and (0.0e0 mod 3.0e0 == 0.0e0)
    and (is-nan (nan-val mod 2.0e0))
)
"#,
        )
        .expect("Float mod/rem cases must evaluate");
    assert!(float_ok);

    // Precedence (MulDiv, left-associative) and multiline continuation.
    let prec: Vec<i64> = host
        .eval_str_as(
            r#"
a = 1 + 10 mod 4
b = 1 + 10 rem 4
c = 20 / 3 mod 4
d = 20 mod 7 * 2
e = 2 ** 5 mod 7
f = 10 mod
    3
g = (-10) rem
    3
[a, b, c, d, e, f, g]
"#,
        )
        .expect("precedence and continuation cases must evaluate");
    assert_eq!(prec, vec![3, 3, 2, 12, 4, 1, -1]);

    // Value-space `%` is retired with a clear diagnostic mentioning `mod` / `rem`.
    let retired_pct = host
        .check_str("10 % 3\n")
        .expect_err("value-space infix `%` must be rejected")
        .to_string();
    assert!(
        retired_pct.contains("mod") && retired_pct.contains("rem"),
        "expected diagnostic mentioning `mod` and `rem`, got:\n{}",
        retired_pct
    );

    // Regex and grammar separator quantifiers (`%` and `%%`) stay intact.
    let regex_sep: (bool, bool) = host
        .eval_str_as(
            r#"
m1 = "1,2,3" ~~ /^ \d+ % ',' $/
m2 = "1,2,3," ~~ /^ \d+ %% ',' $/
(m1, m2)
"#,
        )
        .expect("regex `%` and `%%` separator quantifiers must still work");
    assert_eq!(regex_sep, (true, true));

    // Bare `mod` and `rem` cannot be used as identifiers or prefix operators,
    // while kebab-case names like `mod-a` and `rem-post` remain valid.
    for bad in [
        "mod = 1\n",
        "rem = 1\n",
        "f mod = mod\n",
        "f rem = rem\n",
        "mod 10 3\n",
        "rem 10 3\n",
    ] {
        assert!(
            host.check_str(bad).is_err(),
            "expected `{}` to be rejected",
            bad.trim()
        );
    }
    let kebab_ok: i64 = host
        .eval_str_as("mod-a = 10\nrem-post = 3\n(mod-a mod rem-post) + (mod-a rem rem-post)\n")
        .expect("kebab-case names starting with mod-/rem- must remain valid");
    assert_eq!(kebab_ok, 2);

    // Bytecode `.kkb` v2 round-trip for `mod` and `rem`.
    let bc = host
        .compile_bytecode(Source::source("(-7) mod 3 * 10 + ((-7) rem 3)\n"))
        .expect("compile mod/rem to bytecode");
    let raw = bc.to_bytes().expect("serialize mod/rem bytecode");
    let loaded = HostBytecode::from_bytes_untrusted(&raw).expect("decode mod/rem bytecode");
    let out = host.run_bytecode(loaded).expect("eval mod/rem bytecode");
    assert_eq!(out, Data::Integer(19));
}

#[test]
fn unified_arithmetic_overflow_and_zero_div_conditions_recovery_defer_and_purity() {
    let mut host = Host::new();

    // Arithmetic remains statically pure (`can ()`).
    host.check_str(
        r#"
pure-ops :: Int -> Int -> Int can ()
pure-ops a b = (a + b) - (a * 2) + (a / b) + (a mod b) + (a rem b) + (2 ** 3) + (-a) + (abs b)
pure-ops 10 3
"#,
    )
    .expect("arithmetic functions must remain pure `can ()`");

    // Catch and recover via `on-raise :std/arithmetic-overflow` across ALL Int
    // opcodes, fused superinstructions, builtins, and Rat overflow sites.
    let recovered: Vec<(String, i64)> = host
        .eval_str_as(
            r#"
imin = -9223372036854775807 - 1
imax = 9223372036854775807

catch-ovf = thunk -> do
    mut seen-op = ""
    val = do
        on-raise do
            | :std/arithmetic-overflow info -> do
                if is-record info do
                    match map-get "op" (record-to-map info) do
                        | Some op if is-string op -> seen-op := op
                        | _ -> ()
                    end
                end
                99
            end
        end
        thunk ()
    end
    (seen-op, val)
end

;; Fused superinstruction helpers
fused-load-add a b = (a + b) + a
fused-load-sub a b = (a - b) + b
fused-move-add a b = a + b
fused-move-sub a b = a - b
fused-load-add-con a = (a + 1) + a
fused-load-sub-con a = (a - 1) + a
fused-move-add-con a = a + 1
fused-move-sub-con a = a - 1

;; Non-fused stack Add/Sub/Mul
stack-add = () -> (imax + 0) + (1 + 0)
stack-sub = () -> (imin - 0) - (1 + 0)
stack-mul = () -> (imax * 1) * (2 + 0)

[
    catch-ovf stack-add,
    catch-ovf stack-sub,
    catch-ovf stack-mul,
    catch-ovf (() -> fused-load-add imax 1),
    catch-ovf (() -> fused-load-sub imin 1),
    catch-ovf (() -> fused-move-add imax 1),
    catch-ovf (() -> fused-move-sub imin 1),
    catch-ovf (() -> fused-load-add-con imax),
    catch-ovf (() -> fused-load-sub-con imin),
    catch-ovf (() -> fused-move-add-con imax),
    catch-ovf (() -> fused-move-sub-con imin),
    catch-ovf (() -> imin / (-1)),
    catch-ovf (() -> imin rem (-1)),
    catch-ovf (() -> imin mod (-1)),
    catch-ovf (() -> 2 ** 63),
    catch-ovf (() -> 2 ** 5000000000),
    catch-ovf (() -> -imin),
    catch-ovf (() -> abs imin),
    catch-ovf (() -> div-euclid imin (-1)),
    catch-ovf (() -> rem-euclid imin (-1)),
]
"#,
        )
        .expect("Int arithmetic overflow recovery matrix must succeed");

    let expected_ops = [
        "+", "-", "*", "+", "-", "+", "-", "+", "-", "+", "-", "/", "rem", "mod", "**", "**",
        "-", "abs", "div-euclid", "rem-euclid",
    ];
    assert_eq!(recovered.len(), expected_ops.len());
    for ((op, val), expected_op) in recovered.iter().zip(expected_ops.iter()) {
        assert_eq!(op, expected_op);
        assert_eq!(*val, 99, "recovered value mismatch for op `{}`", expected_op);
    }

    // Direct Fiber::resume after overflow in stack Add/Sub/Mul and fused superinstructions
    // verifies the critical VM stack & IP invariant (operands popped, IP advanced before yield).
    for (label, expr) in [
        ("stack Add", "imax = 9223372036854775807\n((imax + 0) + (1 + 0)) * 3\n"),
        ("stack Sub", "imin = -9223372036854775807 - 1\n((imin - 0) - (1 + 0)) * 3\n"),
        ("stack Mul", "imax = 9223372036854775807\n((imax * 1) * (2 + 0)) * 3\n"),
        ("fused MoveAddCon", "imax = 9223372036854775807\nf x = (x + 1) * 3\nf imax\n"),
        ("fused LoadAdd", "imax = 9223372036854775807\nf a b = ((a + b) * 3) + (a - a)\nf imax 1\n"),
        ("fused MoveSubCon", "imin = -9223372036854775807 - 1\nf x = (x - 1) * 3\nf imin\n"),
        ("int Div", "imin = -9223372036854775807 - 1\n(imin / (-1)) * 3\n"),
        ("int Mod", "imin = -9223372036854775807 - 1\n(imin mod (-1)) * 3\n"),
        ("int Rem", "imin = -9223372036854775807 - 1\n(imin rem (-1)) * 3\n"),
        ("int Neg", "imin = -9223372036854775807 - 1\n(-imin) * 3\n"),
        ("int Abs", "imin = -9223372036854775807 - 1\n(abs imin) * 3\n"),
    ] {
        let closure = compile_with_prelude(Source::source(expr))
            .unwrap_or_else(|e| panic!("compile failed for {label}: {e}"));
        let mut fiber = Fiber::init(closure);
        let step1 = fiber
            .resume(None)
            .unwrap_or_else(|e| panic!("step1 failed for {label}: {e}"));
        match step1 {
            Step::Effect(eff) => {
                let (tag, _) = eff
                    .condition_tag_and_payload()
                    .expect("expected condition effect");
                assert_eq!(tag, "std/arithmetic-overflow", "wrong tag for {label}");
            }
            other => panic!("expected condition yield for {label}, got {:?}", other),
        }
        let step2 = fiber
            .resume(Some(Data::Integer(14)))
            .unwrap_or_else(|e| panic!("resume failed for {label}: {e}"));
        assert_eq!(
            step2,
            Step::Done(Data::Integer(42)),
            "post-resume stack alignment failed for {label}"
        );
    }

    // Rat overflows raise `:std/arithmetic-overflow` with guidance text preserved.
    let rat_ovf_info: (String, bool, bool, bool) = host
        .eval_str_as(
            r#"
big = 1000000000000000000000000000000.0
mut op = ""
mut has-rat-msg = false
mut has-float-hint = false
mut has-sci-hint = false
res = do
    on-raise do
        | :std/arithmetic-overflow info -> do
            if is-record info do
                m = record-to-map info
                match map-get "op" m do
                    | Some v if is-string v -> op := v
                    | _ -> ()
                end
                match map-get "message" m do
                    | Some msg if is-string msg -> do
                        has-rat-msg := str-contains "Rational overflow" msg
                        has-float-hint := str-contains ":: Float" msg
                        has-sci-hint := str-contains "0.0e0" msg
                    end
                    | _ -> ()
                end
            end
            0.0
        end
    end
    big * big
end
_ = res
(op, has-rat-msg, has-float-hint, has-sci-hint)
"#,
        )
        .expect("Rat overflow must raise :std/arithmetic-overflow with guidance");
    assert_eq!(rat_ovf_info, ("*".to_string(), true, true, true));

    // Unhandled overflow unwinds `defer` blocks cleanly and reports `:std/arithmetic-overflow`.
    let defer_log = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let defer_log_c = Arc::clone(&defer_log);
    let unhandled_err = Host::new()
        .with_impure_fn("log-step", move |s: String| {
            defer_log_c.lock().unwrap().push(s);
            Ok(())
        })
        .eval_str(
            r#"
imax = 9223372036854775807
do
    defer do log-step "cleaned" end
    imax + 1
end
"#,
        )
        .expect_err("unhandled integer overflow must fail");
    assert!(
        unhandled_err.to_string().contains(":std/arithmetic-overflow"),
        "expected :std/arithmetic-overflow, got: {}",
        unhandled_err
    );
    assert_eq!(*defer_log.lock().unwrap(), vec!["cleaned".to_string()]);

    // Unified `:std/zero-div` across `/`, `mod`, `rem`, `div-euclid`, `rem-euclid`,
    // `u64-div`, `u64-rem`, `rat`, and Rat `0.0 ** -1.0`.
    let zdiv_ops: Vec<String> = host
        .eval_str_as(
            r#"
extract-op = (info :: not Never) ->
    if is-record info do
        match map-get "op" (record-to-map info) do
            | Some v if is-string v -> v
            | _ -> ""
        end
    else
        ""
    end

catch-zdiv = thunk -> do
    mut seen = ""
    _ = do
        on-raise do
            | :std/zero-div info -> do
                seen := extract-op info
                0
            end
        end
        thunk ()
    end
    seen
end

catch-zdiv-rat = thunk -> do
    mut seen = ""
    _ = do
        on-raise do
            | :std/zero-div info -> do
                seen := extract-op info
                0.0
            end
        end
        thunk ()
    end
    seen
end

catch-zdiv-float = thunk -> do
    mut seen = ""
    _ = do
        on-raise do
            | :std/zero-div info -> do
                seen := extract-op info
                0.0e0
            end
        end
        thunk ()
    end
    seen
end

[
    catch-zdiv (() -> 10 / 0),
    catch-zdiv (() -> 10 mod 0),
    catch-zdiv (() -> 10 rem 0),
    catch-zdiv (() -> div-euclid 10 0),
    catch-zdiv (() -> rem-euclid 10 0),
    catch-zdiv (() -> u64-div 10 0),
    catch-zdiv (() -> u64-rem 10 0),
    catch-zdiv-rat (() -> rat 1 0),
    catch-zdiv-rat (() -> 1.0 mod 0.0),
    catch-zdiv-rat (() -> 1.0 rem 0.0),
    catch-zdiv-rat (() -> 0.0 ** (-1.0)),
    catch-zdiv-float (() -> 1.0e0 mod 0.0e0),
    catch-zdiv-float (() -> 1.0e0 rem 0.0e0),
]
"#,
        )
        .expect(":std/zero-div recovery matrix must succeed");
    assert_eq!(
        zdiv_ops,
        vec![
            "/",
            "mod",
            "rem",
            "div-euclid",
            "rem-euclid",
            "u64-div",
            "u64-rem",
            "rat",
            "mod",
            "rem",
            "**",
            "mod",
            "rem",
        ]
    );

    // Direct Rat::checked_rem_euclid sanity check.
    let a = Rat::new(-7, 2).unwrap();
    let b = Rat::new(3, 2).unwrap();
    assert_eq!(a.checked_rem_euclid(b), Ok(Some(Rat::new(1, 1).unwrap())));
    assert_eq!(
        a.checked_rem_euclid(Rat::from_int(0)),
        Err("Division by zero in Rat remainder")
    );
}

#[test]
fn option_e_namespaced_maps_cleanly_deleted_in_kk_and_ii() {
    let host = Host::new();

    // `.kk` rejects `#:ns{ ... }` with standard syntax error and zero migration hints.
    let kk_err = host
        .check_str("m = #:user{ :name \"Ada\" }\nm\n")
        .expect_err("`#:ns{...}` must fail cleanly in `.kk`")
        .to_string();
    let kk_lower = kk_err.to_ascii_lowercase();
    assert!(
        !kk_lower.contains("namespaced map")
            && !kk_lower.contains("retired")
            && !kk_lower.contains("migrat"),
        "Option E forbids migration hints for `#:ns{{...}}`, got:\n{}",
        kk_err
    );

    // `.ii` rejects `#:ns{ ... }` cleanly with zero migration hints.
    let ii_err = ii::parse("#:user{ :name \"Ada\" }")
        .expect_err("`#:ns{...}` must fail cleanly in `.ii`")
        .to_string();
    let ii_lower = ii_err.to_ascii_lowercase();
    assert!(
        !ii_lower.contains("namespaced map")
            && !ii_lower.contains("retired")
            && !ii_lower.contains("migrat"),
        "Option E forbids migration hints in `.ii`, got:\n{}",
        ii_err
    );

    // `Ns-Brace` is no longer a valid `Token-Tree` constructor.
    assert!(
        host.check_str("x = Ns-Brace (\"ns\", [])\nx\n").is_err(),
        "`Ns-Brace` must no longer exist in prelude Token-Tree"
    );
}

#[test]
fn placeholder_lambdas_positive_edge_cases_lint_macros_and_kkb() {
    let mut host = Host::new();

    // Thunk, single-arg `%`/`%1`, aliasing `% + %1`, multi-arg, reversed, skipped slot,
    // tight operators/projections/division disambiguation, blocks, inner explicit lambdas,
    // discards, pipelines, and multiline bodies.
    let (nums, cat_res, piped): (Vec<i64>, String, Vec<i64>) = host
        .eval_str_as(
            r#"
record Box = { x :: Int }
thunk = #(42)
inc = #(% + 1)
inc1 = #(%1 + 1)
dbl = #(% + %1)
sub = #(%1 - %2)
swap-cat = #(%2 ~ %1)
second-only = #(%2)
piped = [1, 2, 3, 4, 5] |> map #(% + 1) |> filter #(% mod 2 == 0)
tight-div = #(%/2)
tight-div1 = #(%1/2)
tight-ops = #(%+1) 9 + #(%-1) 9 + #(-%) (-3)
proj = #(%.x) (Box { x = 7 }) + #(%.0) (8, 9) + #(%1.1) (10, 11)
block-and-inner = #(do
    y = % + 1
    xs = map (x -> x + y) [1, 2, 3]
    reduce (a b -> a + b) 0 xs
end) 4

;; Discarded nested `#(...)` inside `#(...)` is allowed, and top-level `#_` discards `#(...)`.
#_ #(% + 1)
disc-inner = #(#_ #(% + 99) % + 5) 10

;; Multiline placeholder lambda
multi = #(
    %1
    + %2
) 12 30

(
    [
        thunk (),
        inc 5,
        inc1 5,
        dbl 6,
        sub 10 3,
        second-only 100 77,
        tight-div 14 + tight-div1 16,
        tight-ops,
        proj,
        block-and-inner,
        disc-inner + multi,
    ],
    swap-cat "world" "hello ",
    piped,
)
"#,
        )
        .expect("placeholder lambda positive suite must evaluate");
    assert_eq!(nums, vec![42, 6, 6, 12, 7, 77, 15, 21, 26, 21, 57]);
    assert_eq!(cat_res, "hello world");
    assert_eq!(piped, vec![2, 4, 6]);

    // Max arity `%16` (slots 2..15 are wildcards).
    let arity16: i64 = host
        .eval_str_as(
            r#"
f = #(%1 + %16)
f 10 0 0 0 0 0 0 0 0 0 0 0 0 0 0 32
"#,
        )
        .expect("16-arg placeholder lambda must evaluate");
    assert_eq!(arity16, 42);

    // Skipped slot `#(%2)` and multi-slot `#(%1 + %16)` must emit ZERO unused-variable warnings.
    let analysis = analyze_document(Source::source(
        "f = #(%2)\ng = #(%1 + %16)\n(f 1 2, g 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 3)\n",
    ));
    assert!(
        analysis.diagnostics.is_empty(),
        "skipped placeholder slots must not trigger unused-variable warnings, got: {:?}",
        analysis.diagnostics
    );

    // `quote #(% + 1)` and explicit `Fn-Form` / `Placeholder` macro construction round-trip.
    let macro_out: (i64, i64) = host
        .eval_str_as(
            r#"
macro make-adder = [n] -> quote #(% + $n)
macro build-raw = [] -> do
    sp = 0
    Fn-Form [
        Spanned-Token { item = Placeholder 2, span = sp },
        Spanned-Token { item = Op "+", span = sp },
        Spanned-Token { item = Placeholder 1, span = sp },
    ]
end

f = make-adder 7
g = build-raw
(f 5, g 10 32)
"#,
        )
        .expect("macro quote and Fn-Form/Placeholder construction must work");
    assert_eq!(macro_out, (12, 42));

    // Invalid macro `Placeholder` bounds (`< 0` or `> 16`) are rejected cleanly.
    for bad_slot in ["-1", "17"] {
        let src = format!(
            "macro bad = [] -> Fn-Form [Spanned-Token {{ item = Placeholder {}, span = 0 }}]\nbad\n",
            bad_slot
        );
        let err = host
            .check_str(&src)
            .expect_err(&format!("macro Placeholder {} must be rejected", bad_slot))
            .to_string();
        assert!(
            err.contains("Placeholder"),
            "expected Placeholder bounds error for {}, got:\n{}",
            bad_slot,
            err
        );
    }

    // Bytecode `.kkb` v2 round-trip for `#(...)`.
    let bc = host
        .compile_bytecode(Source::source("f = #(%2 ~ %1)\nf \"B\" \"A\"\n"))
        .expect("compile placeholder lambda to bytecode");
    let raw = bc.to_bytes().expect("serialize placeholder bytecode");
    let loaded = HostBytecode::from_bytes_untrusted(&raw).expect("decode placeholder bytecode");
    let kkb_res = host.run_bytecode(loaded).expect("eval placeholder bytecode");
    assert_eq!(kkb_res, Data::string("AB"));

    // REPL `is_balanced_input` handles `#(`.
    assert!(is_balanced_input("#(% + 1)"));
    assert!(is_balanced_input("map #(% * 2) [1, 2, 3]"));
    assert!(!is_balanced_input("#(% + 1"));
    assert!(!is_balanced_input("map #(% * 2"));
}

#[test]
fn placeholder_lambdas_negative_diagnostics() {
    let host = Host::new();

    // Direct nested `#(... #(...) ...)` rejected with outer note.
    let nested_err = host
        .check_str("#(#(% + 1) %)\n")
        .expect_err("nested `#(...)` must be rejected")
        .to_string();
    assert!(
        nested_err.contains("Nested `#(...)`") && nested_err.contains("Outer `#(...)`"),
        "expected nested `#(...)` diagnostic with outer span note, got:\n{}",
        nested_err
    );

    // Macro-expanded nested `#(...)` is also rejected statically.
    let macro_nested = host
        .check_str("macro inner = [arg] -> quote (#(% + 1) $arg)\n#(inner %)\n")
        .expect_err("macro-expanded nested `#(...)` must be rejected")
        .to_string();
    assert!(
        macro_nested.contains("Nested `#(...)`"),
        "expected nested `#(...)` error on macro expansion, got:\n{}",
        macro_nested
    );

    // Empty `#()` rejected.
    let empty_err = host
        .check_str("#()\n")
        .expect_err("empty `#()` must be rejected")
        .to_string();
    assert!(
        empty_err.contains("Empty `#()`"),
        "expected empty `#()` error, got:\n{}",
        empty_err
    );

    // Placeholders outside `#(...)`.
    for outside in ["%\n", "%1\n", "f = x -> x + %1\n", "inc %\n"] {
        let err = host
            .check_str(outside)
            .expect_err(&format!(
                "expected `{}` to fail outside `#(...)`",
                outside.trim()
            ))
            .to_string();
        assert!(
            err.contains("#(...)"),
            "expected `#(...)` guidance for `{}`, got:\n{}",
            outside.trim(),
            err
        );
    }

    // Invalid lexer placeholders: `%0`, `%01`, `%17`, `%99`, `%1a`, `%foo`.
    for bad_lex in [
        "#(%0)\n",
        "#(%01)\n",
        "#(%17)\n",
        "#(%99)\n",
        "#(%1a)\n",
        "#(%foo)\n",
    ] {
        assert!(
            host.check_str(bad_lex).is_err(),
            "expected lexer error for `{}`",
            bad_lex.trim()
        );
    }

    // Disallowed in type annotations and patterns.
    for bad_pos in [
        "x :: #(% + 1) = 1\n",
        "x :: % = 1\n",
        "x :: %1 = 1\n",
        "match 1 do | #(% + 1) -> 1 end\n",
        "#(% = 1)\n",
        "#(% -> 1)\n",
        "#(mut % = 1)\n",
        "#(match 1 do | % -> 2 end)\n",
    ] {
        assert!(
            host.check_str(bad_pos).is_err(),
            "expected `{}` to be rejected",
            bad_pos.trim()
        );
    }
}

#[test]
fn formatter_highlighter_lsp_and_docgen_phase1a_parity() {
    let sample = r#"record Box = { x :: Int }
math = module do
    @pub { calc }
    calc xs = xs |> map #(% * 2) |> filter #(% mod 3 == 0)
end
r = ((-7) mod 3, (-7) rem 3, #(%/2) 8, #(%2 ~ %1) "b" "a", #(%.x) (Box { x = 1 }))
(math.calc [1, 2, 3], r)
"#;

    // Formatter preserves Phase 1A constructs idempotently.
    let fmt1 = format_source(sample).expect("format sample");
    let fmt2 = format_source(&fmt1).expect("re-format sample");
    assert_eq!(fmt1, fmt2, "format_source must be idempotent");
    assert!(fmt1.contains("module do"));
    assert!(fmt1.contains("#(% * 2)"));
    assert!(fmt1.contains("#(% mod 3 == 0)"));
    assert!(fmt1.contains("(-7) rem 3"));
    assert!(fmt1.contains("#(% / 2)"));
    assert!(fmt1.contains("#(%2 ~ %1)"));
    assert!(fmt1.contains("#(%.x)"));

    // Highlighting via compiled grammar covers `module`, `mod`, `rem`, and `%`/`%N`,
    // and never misclassifies `%/2` as a regex.
    let line_count = sample.lines().count();
    let tokens = highlight_kk_range_semantic_tokens(sample, 0, line_count, None);
    let lines: Vec<&str> = sample.lines().collect();
    let mut saw_module_kw = false;
    let mut saw_mod_kw = false;
    let mut saw_rem_kw = false;
    let mut saw_placeholder = false;
    let mut saw_regex = false;
    for tok in &tokens {
        let line_str = lines[tok.line as usize];
        let text =
            &line_str[tok.start_char as usize..(tok.start_char + tok.length) as usize];
        let kind = SEMANTIC_TOKEN_TYPES[tok.token_type as usize];
        if text == "module" && kind == "keyword" {
            saw_module_kw = true;
        }
        if text == "mod" && matches!(kind, "keyword" | "operator") {
            saw_mod_kw = true;
        }
        if text == "rem" && matches!(kind, "keyword" | "operator") {
            saw_rem_kw = true;
        }
        if matches!(text, "%" | "%1" | "%2") && kind == "parameter" {
            saw_placeholder = true;
        }
        if kind == "regexp" {
            saw_regex = true;
        }
    }
    assert!(saw_module_kw, "expected `module` keyword highlight");
    assert!(saw_mod_kw, "expected `mod` operator/keyword highlight");
    assert!(saw_rem_kw, "expected `rem` operator/keyword highlight");
    assert!(
        saw_placeholder,
        "expected `%` / `%N` placeholder parameter highlight"
    );
    assert!(!saw_regex, "`#(%/2)` must NOT be highlighted as a regex");

    // LSP document analysis succeeds cleanly with zero diagnostics.
    let analysis = analyze_document(Source::source(sample));
    assert!(
        analysis.diagnostics.is_empty(),
        "expected clean LSP analysis on Phase 1A sample, got: {:?}",
        analysis.diagnostics
    );

    // Docgen renders `module do ... end` / `module { ... }` (never `mod do`).
    let doc = extract_module_doc(Source::named(
        "@pub { sub }\nsub = module do\n    @pub { f }\n    f x = x + 1\nend\n",
        "phase1a_doc.kk",
    ));
    let md = render_module_markdown(&doc);
    assert!(
        md.contains("module do ... end") || md.contains("module { f }"),
        "expected docgen markdown to use `module`, got:\n{}",
        md
    );
    assert!(
        !md.contains("mod do ... end") && !md.contains("mod { f }"),
        "docgen markdown must not emit legacy `mod do` / `mod {{`, got:\n{}",
        md
    );
}

#[test]
fn audit_r1_placeholder_lambda_hygiene_unforgeable_param_names() {
    let mut host = Host::new();

    // User attempts to forge `__kikko_p1_0` are rejected as a compiler-reserved prefix.
    let reserved_err = host
        .check_str("__kikko_p1_0 = 999\nf = #(% + __kikko_p1_0)\nf 5\n")
        .expect_err("forging compiler-reserved `__kikko_p1_0` must fail")
        .to_string();
    assert!(
        reserved_err.contains("compiler-reserved"),
        "expected compiler-reserved error, got: {}",
        reserved_err
    );

    // Normal outer and inner bindings (including similarly prefixed user identifiers) never
    // collide with synthesized `#(...)` parameters.
    let res: (i64, i64, i64) = host
        .eval_str_as(
            r#"
p1_0 = 999
f = #(% + p1_0)
a = f 5

b = #(do
    v = %
    p1_0 = 5
    v + p1_0
end) 10

p2_1 = 100
c = #(%1 + %2 + p2_1) 2 3

(a, b, c)
"#,
        )
        .expect("placeholder lambda params must remain hygienic with outer and inner bindings");
    assert_eq!(res, (1004, 15, 105));
}
