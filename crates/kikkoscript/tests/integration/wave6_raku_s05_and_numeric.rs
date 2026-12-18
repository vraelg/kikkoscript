//! Wave 6 Gate 6b integration tests: Raku S05 `&`/`&&` conjunction, `~` goal
//! matching, `goal`/`conj`/`cut` trace events, formatter round-tripping, and
//! Gate 6a `trait Numeric` polymorphic `sum` / `product`.

use kikkoscript::{
    common::{Data, Module, Rat, Source},
    compile_module_with_prelude_cache, format_source, Fiber, Host, ModuleCache,
};

fn rat_data(num: i128, den: i128) -> Data {
    Data::Rat(Box::new(Rat::new(num, den).unwrap()))
}

#[test]
fn wave6_raku_s05_conjunction_and_goal_matching_end_to_end() {
    let src = r#"
use std.grammar.{ grammar-parse-with-result }

; 1. Ad-hoc `/regex/` declarative `&` vs sequential `&&` conjunction
pw-ok = "abc12" ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/
pw-no-digit = "abcdef" ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/
decl-len = regex-match /'a'+? & 'a'+/ "aaa" |> map-option .text
seq-len = regex-match /'a'+? && 'a'+/ "aaa" |> map-option .text

; 2. Grammar combining LTM `|`, `&`, `&&`, `::`, and `~` goal matching
grammar Mini-Lang do
    rule top { ^ <expr>+ $ }
    rule expr { <let-stmt> | <paren> | <bracket> | <ident> | <digit>+ }
    rule let-stmt { [ <ident> & 'let' ] :: $<name>=<ident> '=' $<val>=<digit>+ }
    rule paren { '(' ~ ')' <expr>* }
    rule bracket { '[' ~ ']' <expr>* }
end

ok-parsed = grammar-parse-result Mini-Lang "top" "let port = 8080 ( foo [ 1 2 ] )"
ok-flag = is-ok ok-parsed

; 3. Missing outer closer triggers committed FAILGOAL diagnostic with opener L:C
miss-outer = grammar-parse-result Mini-Lang "top" "( foo ( bar )"
miss-outer-info = match miss-outer do
    | Err e -> (e.committed, e.rule, e.line, e.col, e.expected, e.message)
    | Ok _ -> (false, "", 0, 0, [], "")
end

; 4. Mismatched inner closer `([1 2)` pinpoints `'['` at line 1:2 and found `')'`
miss-inner = grammar-parse-result Mini-Lang "top" "([1 2)"
miss-inner-msg = match miss-inner do
    | Err e -> e.message
    | Ok _ -> ""
end

; 5. `grammar-trace` exposes `conj`, `cut`, and `goal` events directly to scripts
(_, trace-evs) = grammar-trace Mini-Lang "top" "let port = 8080 ( foo"
has-conj = any (ev -> ev.kind == "conj") trace-evs
has-cut = any (ev -> ev.kind == "cut") trace-evs
has-goal-open = any (ev -> ev.kind == "goal" and str-contains "open" ev.detail) trace-evs
has-goal-miss = any (ev -> ev.kind == "goal" and str-contains "missing closing ')'" ev.detail) trace-evs

(
    pw-ok,
    pw-no-digit,
    decl-len,
    seq-len,
    ok-flag,
    miss-outer-info,
    miss-inner-msg,
    has-conj,
    has-cut,
    has-goal-open,
    has-goal-miss,
)
"#;

    let res = Host::sandbox(5_000_000)
        .eval_str(src)
        .expect("wave 6 Raku S05 script must evaluate cleanly");
    let Data::Tuple(items) = res else {
        panic!("expected tuple result, got {:?}", res);
    };
    assert_eq!(items[0], Data::Boolean(true));
    assert_eq!(items[1], Data::Boolean(false));
    assert_eq!(items[2], Data::label("Some", Data::string("aaa")));
    assert_eq!(items[3], Data::label("Some", Data::string("a")));
    assert_eq!(items[4], Data::Boolean(true));

    let Data::Tuple(ref outer_info) = items[5] else {
        panic!("expected miss-outer tuple, got {:?}", items[5]);
    };
    assert_eq!(outer_info[0], Data::Boolean(true));
    assert_eq!(outer_info[1], Data::string("paren"));
    assert_eq!(outer_info[2], Data::Integer(1));
    assert_eq!(outer_info[3], Data::Integer(14));
    assert_eq!(outer_info[4], Data::list(vec![Data::string("')'")]));
    let Data::String(ref outer_msg) = outer_info[5] else {
        panic!("expected message string");
    };
    assert!(
        outer_msg.contains("Expected closing ')'")
            && outer_msg.contains("to match '(' at line 1:1"),
        "unexpected outer goal message: {}",
        outer_msg
    );

    let Data::String(ref inner_msg) = items[6] else {
        panic!("expected inner mismatch message string");
    };
    assert!(
        inner_msg.contains("Expected closing ']'")
            && inner_msg.contains("to match '[' at line 1:2")
            && inner_msg.contains("')'"),
        "unexpected inner mismatch message: {}",
        inner_msg
    );

    assert_eq!(items[7], Data::Boolean(true), "expected conj trace event");
    assert_eq!(items[8], Data::Boolean(true), "expected cut trace event");
    assert_eq!(items[9], Data::Boolean(true), "expected goal open trace event");
    assert_eq!(items[10], Data::Boolean(true), "expected goal missing trace event");
}

#[test]
fn wave6_formatter_preserves_conjunction_and_goal_matching_idempotently() {
    let raw = r#"
grammar Expr do
    rule top { ^ <item>+ $ }
    rule item { [ <ident> & 'let' ] :: <ident> '=' <digit>+ | '(' ~ ')' <item>* }
    regex both { 'a'+? && 'a'+ }
end

ok = "abc12" ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/
"#;
    let fmt1 = format_source(raw).expect("formatter must accept &, &&, and ~ in grammars/regexes");
    let fmt2 = format_source(&fmt1).expect("second format pass must succeed");
    assert_eq!(fmt1, fmt2, "formatter output must be strictly idempotent");
    assert!(fmt1.contains("'(' ~ ')'"));
    assert!(fmt1.contains("& 'let'"));
    assert!(fmt1.contains("&& 'a'+"));
    Host::sandbox(5_000_000)
        .eval_str(&fmt1)
        .expect("formatted Wave 6 grammar script must evaluate cleanly");
}

#[test]
fn wave6_trait_numeric_sum_and_product_across_int_rat_float_custom_and_separate_compile() {
    let src = r#"
; Int, Rat, and Float direct + matrix transpose pipelines
int-sum = sum [1, 2, 3, 4]
int-prod = product [2, 3, 4]
rat-cols = transpose [[1.5, 2.5], [0.5, 1.5]] |> map sum
rat-prods = transpose [[0.5, 2.0], [4.0, 1.5]] |> map product
flt-sum = sum [1.25e0, 2.75e0]
flt-prod = product [0.5e0, 8.0e0]

; Empty list resolves additive/multiplicative identity from target type
empty-int = (sum ([] :: [Int]), product ([] :: [Int]))
empty-rat = (sum ([] :: [Rat]), product ([] :: [Rat]))
empty-flt = (sum ([] :: [Float]), product ([] :: [Float]))

; Custom numeric record participates via `impl Numeric`
record Money = { cents :: Int }

impl Numeric for Money do
    sum = ms -> Money { cents = ms |> map .cents |> sum }
    product = ms -> Money { cents = ms |> map .cents |> product }
end

wallet-total = sum [Money { cents = 150 }, Money { cents = 275 }]
wallet-empty = sum ([] :: [Money])

; Positional `(left, right)` pipeline check with `flip zip` and `flip (zip-with f)`
piped-zip = [1, 2, 3] |> flip zip [10, 20]
piped-sub = [10, 20, 30] |> flip (zip-with (a b -> a - b)) [1, 2]

(
    int-sum,
    int-prod,
    rat-cols,
    rat-prods,
    flt-sum,
    flt-prod,
    empty-int,
    empty-rat,
    empty-flt,
    wallet-total.cents,
    wallet-empty.cents,
    piped-zip,
    piped-sub,
)
"#;

    let res = Host::sandbox(5_000_000)
        .eval_str(src)
        .expect("trait Numeric sum/product script must succeed");
    let Data::Tuple(items) = res else {
        panic!("expected tuple result, got {:?}", res);
    };
    assert_eq!(items[0], Data::Integer(10));
    assert_eq!(items[1], Data::Integer(24));
    assert_eq!(items[2], Data::list(vec![rat_data(2, 1), rat_data(4, 1)]));
    assert_eq!(items[3], Data::list(vec![rat_data(2, 1), rat_data(3, 1)]));
    assert_eq!(items[4], Data::Float(4.0));
    assert_eq!(items[5], Data::Float(4.0));
    assert_eq!(
        items[6],
        Data::tuple(vec![Data::Integer(0), Data::Integer(1)])
    );
    assert_eq!(items[7], Data::tuple(vec![rat_data(0, 1), rat_data(1, 1)]));
    assert_eq!(
        items[8],
        Data::tuple(vec![Data::Float(0.0), Data::Float(1.0)])
    );
    assert_eq!(items[9], Data::Integer(425));
    assert_eq!(items[10], Data::Integer(0));
    assert_eq!(
        items[11],
        Data::list(vec![
            Data::tuple(vec![Data::Integer(1), Data::Integer(10)]),
            Data::tuple(vec![Data::Integer(2), Data::Integer(20)]),
        ])
    );
    assert_eq!(
        items[12],
        Data::list(vec![Data::Integer(9), Data::Integer(18)])
    );

    // Verify `trait Numeric` resolves cleanly across separate compilation (`ModuleCache`).
    let mut cache = ModuleCache::new();
    let lib_src = "@pub { col-sums }\ncol-sums = rows -> transpose rows |> map sum\n";
    let main_src = "use math.{ col-sums }\ncol-sums [[1.5, 2.5], [0.5, 1.5]]\n";
    let child = Module::from_parts(Source::named(lib_src, "math.kk"), vec![]).with_name("math");
    let root = Module::from_parts(Source::named(main_src, "main.kk"), vec![child]);
    let (closure, _ty) = compile_module_with_prelude_cache(&root, &mut cache)
        .expect("separate compilation with trait Numeric must succeed");
    let val = Fiber::init(closure)
        .with_step_budget(5_000_000)
        .eval()
        .expect("separately compiled module using trait Numeric must run");
    assert_eq!(val, Data::list(vec![rat_data(2, 1), rat_data(4, 1)]));
}

#[test]
fn wave6_r1_typecheck_false_plain_record_sum_and_product_fields() {
    let src = "\
record Tally = { sum :: Int, product :: Int }
r = Tally { sum = 11, product = 22 }
m = mod do
  sum = 33
  product = 44
end
self-app = x -> x x
(r.sum, r.product, m.sum, m.product)
";
    let val = Host::new()
        .with_typecheck(false)
        .eval_str(src)
        .expect("typecheck(false) script accessing plain .sum/.product fields must succeed");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(11),
            Data::Integer(22),
            Data::Integer(33),
            Data::Integer(44),
        ])
    );
}
