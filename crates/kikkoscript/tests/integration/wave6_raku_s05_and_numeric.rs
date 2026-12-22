//! Wave 6 Gate 6b integration tests: Raku S05 `&`/`&&` conjunction, `~` goal
//! matching, `goal`/`conj`/`cut` trace events, formatter round-tripping, and
//! Gate 6a `trait Arith` polymorphic `sum` / `product` / `inc` / `dec` and `std.stream` sinks.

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
fn wave6_trait_arith_sum_product_inc_dec_stream_sinks_custom_and_separate_compile() {
    let src = r#"
use std.stream.{ collect, collect-raw, mapping, sink-both, to-sum, to-product, to-count }

; Int, Rat, and Float direct + matrix transpose pipelines
int-sum = sum [1, 2, 3, 4]
int-prod = product [2, 3, 4]
rat-cols = transpose [[1.5, 2.5], [0.5, 1.5]] |> map sum
rat-prods = transpose [[0.5, 2.0], [4.0, 1.5]] |> map product
flt-sum = sum [1.25e0, 2.75e0]
flt-prod = product [0.5e0, 8.0e0]

; Polymorphic `inc` and `dec` across Int, Rat, Float
inc-dec-int = (inc 41, dec 43)
inc-dec-rat = (inc 1.5, dec 3.5)
inc-dec-flt = (inc 1.5e0, dec 3.5e0)

; Empty list resolves additive/multiplicative identity from target type
empty-int = (sum ([] :: List[Int]), product ([] :: List[Int]))
empty-rat = (sum ([] :: List[Rat]), product ([] :: List[Rat]))
empty-flt = (sum ([] :: List[Float]), product ([] :: List[Float]))

; Custom arithmetic record participates via `impl Arith`
record Money = { cents :: Int }

impl Arith for Money do
    zero = Money { cents = 0 }
    one = Money { cents = 1 }
    add = a b -> Money { cents = a.cents + b.cents }
    sub = a b -> Money { cents = a.cents - b.cents }
    mul = a b -> Money { cents = a.cents * b.cents }
end

wallet-total = sum [Money { cents = 150 }, Money { cents = 275 }]
wallet-empty = sum ([] :: List[Money])
(wallet-inc, wallet-dec) = (inc (Money { cents = 99 }), dec (Money { cents = 101 }))

; Tuple-destructured lambdas calling trait methods resolve monomorphically at use sites
(tup-inc, tup-str) = (x -> inc x, y -> to-string y)
tup-trait-res = (tup-inc 1.5, tup-str 42)

; Positional `(left, right)` pipeline check with `flip zip` and first-class `add`/`sub`/`mul`
piped-zip = [1, 2, 3] |> flip zip [10, 20]
piped-sub = [10, 20, 30] |> flip (zip-with sub) [1, 2]
rat-zip-add = zip-with add [0.5, 1.25] [1.5, 0.75]
flt-zip-mul = zip-with mul [2.0e0, 3.0e0] [4.0e0, 5.0e0]

; Polymorphic `std.stream.{ to-sum, to-product }` across Int, Rat, Float, Money, and qualified access
stream-int = collect-raw (sink-both to-sum to-product) [2, 3, 4]
stream-rat = collect (sink-both to-sum to-count) (mapping inc) [0.5, 1.5]
stream-flt = (collect-raw std.stream.to-sum [1.25e0, 2.75e0], collect-raw std.stream.to-product [2.0e0, 3.5e0])
stream-money = collect-raw to-sum [Money { cents = 120 }, Money { cents = 80 }]
stream-empty-rat = (collect-raw to-sum ([] :: List[Rat]), collect-raw to-product ([] :: List[Rat]))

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
    inc-dec-int,
    inc-dec-rat,
    inc-dec-flt,
    (wallet-inc.cents, wallet-dec.cents),
    rat-zip-add,
    flt-zip-mul,
    stream-int,
    stream-rat,
    stream-flt,
    stream-money.cents,
    stream-empty-rat,
    tup-trait-res,
)
"#;

    let res = Host::sandbox(5_000_000)
        .eval_str(src)
        .expect("trait Arith script must succeed");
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
    assert_eq!(
        items[13],
        Data::tuple(vec![Data::Integer(42), Data::Integer(42)])
    );
    assert_eq!(items[14], Data::tuple(vec![rat_data(5, 2), rat_data(5, 2)]));
    assert_eq!(
        items[15],
        Data::tuple(vec![Data::Float(2.5), Data::Float(2.5)])
    );
    assert_eq!(
        items[16],
        Data::tuple(vec![Data::Integer(100), Data::Integer(100)])
    );
    assert_eq!(items[17], Data::list(vec![rat_data(2, 1), rat_data(2, 1)]));
    assert_eq!(
        items[18],
        Data::list(vec![Data::Float(8.0), Data::Float(15.0)])
    );
    assert_eq!(
        items[19],
        Data::tuple(vec![Data::Integer(9), Data::Integer(24)])
    );
    assert_eq!(
        items[20],
        Data::tuple(vec![rat_data(4, 1), Data::Integer(2)])
    );
    assert_eq!(
        items[21],
        Data::tuple(vec![Data::Float(4.0), Data::Float(7.0)])
    );
    assert_eq!(items[22], Data::Integer(200));
    assert_eq!(items[23], Data::tuple(vec![rat_data(0, 1), rat_data(1, 1)]));
    assert_eq!(
        items[24],
        Data::tuple(vec![rat_data(5, 2), Data::string("42")])
    );

    // Verify `trait Arith` resolves cleanly across separate compilation (`ModuleCache`).
    let mut cache = ModuleCache::new();
    let lib_src = "@pub { col-sums, bumped-sum }\ncol-sums = rows -> transpose rows |> map sum\nbumped-sum = xs -> xs |> map inc |> sum\n";
    let main_src = "use math.{ col-sums, bumped-sum }\n(col-sums [[1.5, 2.5], [0.5, 1.5]], bumped-sum [0.5, 1.5])\n";
    let child = Module::from_parts(Source::named(lib_src, "math.kk"), vec![]).with_name("math");
    let root = Module::from_parts(Source::named(main_src, "main.kk"), vec![child]);
    let (closure, _ty) = compile_module_with_prelude_cache(&root, &mut cache)
        .expect("separate compilation with trait Arith must succeed");
    let val = Fiber::init(closure)
        .with_step_budget(5_000_000)
        .eval()
        .expect("separately compiled module using trait Arith must run");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::list(vec![rat_data(2, 1), rat_data(4, 1)]),
            rat_data(4, 1),
        ])
    );

    // Soundness check: a single tuple-destructured closure holding a trait dictionary
    // cannot be called at two incompatible types.
    let bad_poly_pat = "(f, _) = (x -> inc x, 0)\n(f 1, f 1.5)\n";
    assert!(
        Host::sandbox(1_000_000).eval_str(bad_poly_pat).is_err(),
        "tuple-destructured trait closure must stay monomorphic"
    );

    // Mutually recursive / forward-referenced functions calling trait methods (`Arith`,
    // `To-String`) must clamp newly emitted wanted constraints rather than generalizing
    // them away, while unconstrained forward-referenced functions still generalize.
    let fwd_ok = r#"
ping = x -> pong (inc x)
pong = y -> if false do ping y else y end

fmt-a = x -> fmt-b x
fmt-b = y -> if false do fmt-a y else to-string y end

use-id = x -> fwd-id x
fwd-id = x -> x

(ping 41, fmt-a 7, use-id 1, fwd-id "ok")
"#;
    let fwd_val = Host::sandbox(1_000_000)
        .eval_str(fwd_ok)
        .expect("mutually recursive trait functions and polymorphic forward id must succeed");
    assert_eq!(
        fwd_val,
        Data::tuple(vec![
            Data::Integer(42),
            Data::string("7"),
            Data::Integer(1),
            Data::string("ok"),
        ])
    );

    let bad_fwd_poly = r#"
ping = x -> pong (inc x)
pong = y -> if false do ping y else y end
(ping 41, pong 1.5)
"#;
    assert!(
        Host::sandbox(1_000_000).eval_str(bad_fwd_poly).is_err(),
        "forward-referenced trait closure must stay monomorphic across call sites"
    );
}

#[test]
fn wave6_r1_typecheck_false_plain_record_arith_and_sum_fields() {
    let src = "\
record Tally = { sum :: Int, product :: Int, add :: Int, sub :: Int, mul :: Int, zero :: Int, one :: Int, inc :: Int, dec :: Int }
r = Tally { sum = 11, product = 22, add = 1, sub = 2, mul = 3, zero = 0, one = 1, inc = 5, dec = 4 }
m = mod do
  @pub { sum, product, add }
  sum = 33
  product = 44
  add = 55
end
add = a b -> a + b
inc = x -> x + 1
self-app = x -> x x
(r.sum, r.product, r.add, m.sum, m.product, m.add, add 2 3, inc 9)
";
    let val = Host::new()
        .with_typecheck(false)
        .eval_str(src)
        .expect("typecheck(false) script shadowing/accessing Arith field names must succeed");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::Integer(11),
            Data::Integer(22),
            Data::Integer(1),
            Data::Integer(33),
            Data::Integer(44),
            Data::Integer(55),
            Data::Integer(5),
            Data::Integer(10),
        ])
    );
}

#[test]
fn regex_replace_with_and_std_fmt_transfer_case() {
    let src = r#"
use std.fmt.{ transfer-case }

; 1. Pure callback replacement + Raku `:ii` / `:samecase` approximation.
out1 = "The Cat saw a CAT, a cat, and a cAt."
    |> regex-replace-with /:i cat/ (m -> transfer-case m.text "dog")
assert-eq out1 "The Dog saw a DOG, a dog, and a dOg."

; 2. Transfer-case edge cases: empty, uncased, longer tail extension, mixed-case, Unicode.
assert-eq (transfer-case "" "Foo") "Foo"
assert-eq (transfer-case "CAT" "") ""
assert-eq (transfer-case "123" "Foo") "Foo"
assert-eq (transfer-case "CAT" "elephant") "ELEPHANT"
assert-eq (transfer-case "cat" "ELEPHANT") "elephant"
assert-eq (transfer-case "Cat" "ELEPHANT") "Elephant"
assert-eq (transfer-case "Ab-Cd" "xy-zw") "Xy-Zw"
assert-eq (transfer-case "abC" "wxyz") "wxYZ"
assert-eq (transfer-case "Éclair" "über") "Über"

; 3. Capture access (`m.captures`, `m.pos`), `<( ... )>` capture-marker spans, and no-match fast path.
out2 = "x=10, y=20"
    |> regex-replace-with /$<k>=<ident> '=' $<v>=<digit>+/ (m -> "${map-get-or 'k' '' m.captures}:${to-string (unwrap (parse-int (map-get-or 'v' '0' m.captures)) * 2)}")
assert-eq out2 "x:20, y:40"

out3 = "foo=1 bar=2"
    |> regex-replace-with /<ident> '=' <( <digit>+ )>/ (m -> "[${m.text}]")
assert-eq out3 "foo=[1] bar=[2]"

assert-eq (regex-replace-with /zzz/ (_ -> "X") "unchanged") "unchanged"

; 4. Effect-polymorphic callback using pure algebraic `run-state` (`can State-Get, State-Put`).
(numbered, final-count) = run-state 0 (
    -> "a b c" |> regex-replace-with /<alpha>+/ (
        m -> do
            n = get-state () + 1
            put-state n
            "${m.text}${to-string n}"
        end
    )
)
assert-eq numbered "a1 b2 c3"
assert-eq final-count 3

; 5. Zero-width matches (boundary / empty-string insertion) match `regex-replace` semantics.
assert-eq
    (regex-replace-with /^/ (_ -> "> ") "hello")
    (regex-replace /^/ "> " "hello")
assert-eq
    (regex-replace-with /<?before <upper>>/ (_ -> "-") "fooBarBaz")
    "foo-Bar-Baz"

(out1, out2, out3, numbered)
"#;
    let val = Host::new()
        .eval_str(src)
        .expect("regex-replace-with and std.fmt.transfer-case must evaluate cleanly");
    assert_eq!(
        val,
        Data::tuple(vec![
            Data::string("The Dog saw a DOG, a dog, and a dOg."),
            Data::string("x:20, y:40"),
            Data::string("foo=[1] bar=[2]"),
            Data::string("a1 b2 c3"),
        ])
    );
}
