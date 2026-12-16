//! Comprehensive regression suite for Wave 5 Raku completeness:
//! UTF-8/grapheme/Unicode builtins, strict `str-concat`, `~~` typed smartmatch,
//! callable `Regex`, nested `where` contracts & `:use-value` chain re-verification,
//! inline `where` guards & `==` match-guard narrowing, and Raku S05 regex/grammar
//! features (`proto`/`multi :sym<...>`, lookbehind, inline adverbs, `<( ... )>`,
//! `\B`/`\N`/`\R`/`<<`/`>>`, capture expansion in `regex-replace`, `alias`,
//! `captures-all`, cached left-recursion, and `std.grammar` helpers).

use kikkoscript::{compile_with_prelude_checked, Data, Host, Source};

fn eval(src: &str) -> Data {
    Host::sandbox(5_000_000)
        .with_memory_budget(16 * 1024 * 1024)
        .eval_str(src)
        .unwrap_or_else(|e| panic!("expected success, got error: {}\nsource:\n{}", e, src))
}

#[test]
fn wave5_utf8_grapheme_display_width_unicode_and_radix_builtins() {
    let out = eval(
        r#"
s = "a\u{0301}👨‍👩‍👧‍👦🇺🇸z"
b-len = str-byte-len s
g-len = str-grapheme-len s
g1 = str-grapheme-at 1 s
g-neg = str-grapheme-at (-1) s
g-oob = str-grapheme-at 99 s
g-slice = str-grapheme-slice 1 3 s
w-ansi = str-display-width "\x1B[31m日本👨‍👩‍👧‍👦\x1B[0m"
clean = str-scrub-ansi "\x1B[1;32mhello\x1B[0m\x1B]0;title\x07"
idx-hit = str-index-of "日" "ab日本"
idx-miss = str-index-of "x" "ab日本"
ts = str-trim-start "  hi  "
te = str-trim-end "  hi  "
cps = str-codepoints "A🦀"
from-ok = str-from-codepoints [65, 129408]
from-err = str-from-codepoints [0xD800]
folded = str-fold-case "Straße ﬁle"
lines = str-lines "one\r\ntwo\nthree"
words = str-words "  alpha\tbeta\r\ngamma\u{00A0}delta  "
rep = str-repeat 3 "ab"
hex-pos = int-to-hex 255
hex-neg = int-to-hex (-255)
parsed-hex = parse-int-radix 16 "ff"
parsed-neg = parse-int-radix 16 "-ff"
parsed-bin = parse-int-radix 2 "10110"
parsed-bad = parse-int-radix 40 "10"

assert-eq (b-len > 20) True
assert-eq g-len 4
assert-eq g1 (Some "👨‍👩‍👧‍👦")
assert-eq g-neg None
assert-eq g-oob None
assert-eq g-slice "👨‍👩‍👧‍👦🇺🇸"
assert-eq w-ansi 6
assert-eq clean "hello"
assert-eq idx-hit (Some 2)
assert-eq idx-miss None
assert-eq ts "hi  "
assert-eq te "  hi"
assert-eq cps [65, 129408]
assert-eq from-ok (Ok "A🦀")
assert-eq (is-err from-err) True
assert-eq folded "strasse file"
assert-eq lines ["one", "two", "three"]
assert-eq words ["alpha", "beta", "gamma", "delta"]
assert-eq rep "ababab"
assert-eq hex-pos "ff"
assert-eq hex-neg "-ff"
assert-eq parsed-hex (Ok 255)
assert-eq parsed-neg (Ok (-255))
assert-eq parsed-bin (Ok 22)
assert-eq (is-err parsed-bad) True
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));

    // `str-repeat` must enforce the fiber memory budget BEFORE allocating.
    let err = Host::sandbox(1_000_000)
        .with_memory_budget(32 * 1024)
        .eval_str(r#"str-repeat 1000000 "abcdef""#)
        .expect_err("giant str-repeat must hit memory budget");
    assert!(
        err.to_string().contains("Resource") || err.to_string().contains("memory"),
        "expected Resource trace, got: {}",
        err
    );
}

#[test]
fn wave5_raku_str_concat_smartmatch_and_callable_regex() {
    let out = eval(
        r#"
; Strict single-pass `str-concat :: [String] -> String` + string `+` + interpolation
msg = str-concat ["count=", to-string (1 + 2), " ok=", to-string True, " tag=", to-string :ready]
assert-eq msg "count=3 ok=True tag=:ready"
assert-eq (str-concat ["hi-", "42"]) "hi-42"

; Smartmatch `~~` across Regex, Predicate (pure & effectful), Set, Map, and equality
assert-eq ("hello-123" ~~ /<ident> '-' <digit>+/) True
assert-eq ("hello" ~~ /^ <digit>+ $/) False
assert-eq (42 ~~ (n -> n > 10 and n % 2 == 0)) True
assert-eq (7 ~~ (n -> n > 10)) False

allowed = #{:dev, :staging, :prod}
assert-eq (:prod ~~ allowed) True
assert-eq (:local ~~ allowed) False

cfg = { :host "127.0.0.1", :port "8080" }
assert-eq (:host ~~ cfg) True
assert-eq (:tls ~~ cfg) False

assert-eq (42 ~~ 42) True
assert-eq (42 ~~ 99) False
assert-eq ("a" + "b" ~~ "ab") True

; Effectful predicate on RHS of `~~`
effect Threshold
check-thresh = x -> x ~~ (n -> n >= Threshold ())
eff-res = handle do
    check-thresh 50
end with k do
    | Threshold () -> k.resume 25
end
assert-eq eff-res True

; First-class callable Regex (`Regex <: String -> Bool`)
assert-eq (/^ 'foo' / "foobar") True
assert-eq (/^ 'foo' / "barfoo") False
xs = ["foo1", "bar2", "foo3", "baz"]
assert-eq (filter /^ 'foo' / xs) ["foo1", "foo3"]
assert-eq (xs |> any /'baz'/) True
assert-eq (xs |> all /<alpha>+/) True
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));

    // Type soundness: `42 ~~ /foo/` must be rejected statically.
    assert!(
        compile_with_prelude_checked(Source::source("42 ~~ /'foo'/")).is_err(),
        "42 ~~ /'foo'/ must fail static type checking"
    );
    // Type soundness: RHS predicate returning non-Bool must be rejected statically.
    assert!(
        compile_with_prelude_checked(Source::source("42 ~~ (x -> x + 1)")).is_err(),
        "42 ~~ (x -> x + 1) must fail static type checking"
    );
    // Type soundness: calling a Regex on an Int must be rejected statically.
    assert!(
        compile_with_prelude_checked(Source::source("/'foo'/ 42")).is_err(),
        "/'foo'/ 42 must fail static type checking"
    );
}

#[test]
fn wave5_nested_where_contracts_inline_where_guards_and_eq_match_narrowing() {
    let out = eval(
        r#"
; Nested `where` contracts (`Pos-Even` refines `Even` which refines `Int`)
type Even = Int where (n -> n % 2 == 0)
type Pos-Even = Even where (n -> n > 0)

ok-val :: Pos-Even = 8
assert-eq ok-val 8

; `:use-value` recovery with a valid positive even replacement succeeds
recovered :: Pos-Even = do
    on-raise err do
        | :std/contract-failed _ -> err.restart :use-value 12
    end
    (-4) :: Pos-Even
end
assert-eq recovered 12

; `:use-value` attempting to smuggle an ODD positive value (3) when `Pos-Even`
; fails on `-2` MUST fail re-verification against the base `Even` contract
smuggled-caught = do
    on-raise err do
        | :std/contract-failed info -> err.try-restart :use-value 3 info.contract
    end
    (-2) :: Pos-Even
    "escaped"
end
assert-eq smuggled-caught "Even"

; Multi-clause function definitions with Raku/Nickel-inspired inline `where` guards
classify n where n < 0 = :neg
classify 0             = :zero
classify _             = :pos

assert-eq (classify (-5)) :neg
assert-eq (classify 0) :zero
assert-eq (classify 9) :pos

; `match` arms with `where` guards
grade = score -> match score do
    | s where s >= 90 -> "A"
    | s where s >= 80 -> "B"
    | _               -> "C"
end
assert-eq (grade 95) "A"
assert-eq (grade 82) "B"
assert-eq (grade 70) "C"

; Singleton `==` / `!=` guard narrowing inside `match` arms
handle-tag :: Option (:ok | :err) -> :ok
handle-tag = opt -> match opt do
    | Some x if x == :ok -> x
    | _                  -> :ok
end
assert-eq (handle-tag (Some :ok)) :ok
assert-eq (handle-tag (Some :err)) :ok

pick-exact :: ("GET" | "POST") -> ("GET" | Int)
pick-exact = m -> match m do
    | x where x == "GET" -> x
    | _                  -> 405
end
assert-eq (pick-exact "GET") "GET"
assert-eq (pick-exact "POST") 405
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));
}

#[test]
fn wave5_raku_s05_unicode_lookbehind_adverbs_capture_markers_escapes_and_replace() {
    let out = eval(
        r#"
; 1. Unicode `<digit>` (\p{Nd}), `<punct>`, `<blank>` vs `:a` ASCII strictness
assert-eq ("٠١٢" ~~ /^ <digit>+ $/) True
assert-eq ("１２３" ~~ /^ <digit>+ $/) True
assert-eq ("٠١٢" ~~ /:a ^ <digit>+ $/) False
assert-eq ("—" ~~ /^ <punct> $/) True
assert-eq ("。" ~~ /^ <punct> $/) True
assert-eq ("—" ~~ /:a ^ <punct> $/) False
assert-eq ("\u{3000}" ~~ /^ <blank> $/) True
assert-eq ("\u{3000}" ~~ /:a ^ <blank> $/) False

; 2. Multi-scalar Unicode `:i` case folding
assert-eq ("Straße" ~~ /:i 'strasse'/) True
assert-eq ("STRASSE" ~~ /:i 'Straße'/) True
assert-eq ("ﬁle" ~~ /:i 'FILE'/) True

; 3. Lookbehind `<?after ...>` and `<!after ...>`
m-lb = regex-match /<?after 'foo='> <digit>+/ "bar=1 foo=42 baz=9"
assert-eq (match m-lb do | Some m -> m.text | None -> "" end) "42"
m-nlb = regex-match /<!after 'no-'> 'run'/ "no-run do-run"
assert-eq (match m-nlb do | Some m -> m.start | None -> -1 end) 10

; 4. Inline group adverbs `[:i ...]`, `[:!i ...]`, `[:s ...]`, `[:a ...]`
assert-eq ("ABCdef" ~~ /^ [:i 'abc'] 'def' $/) True
assert-eq ("ABCDEF" ~~ /^ [:i 'abc'] 'def' $/) False
assert-eq ("AbCdef" ~~ /:i ^ 'abc' [:!i 'def'] $/) True
assert-eq ("AbCDEF" ~~ /:i ^ 'abc' [:!i 'def'] $/) False
assert-eq ("a   b" ~~ /^ [:s 'a' 'b'] $/) True

; 5. Capture markers `<( ... )>` in regex-match and regex-replace
m-cap = regex-match /'[' <( <digit>+ )> ']'/ "id=[9001]"
assert-eq (match m-cap do | Some m -> (m.text, m.start, m.end) | None -> ("", 0, 0) end) ("9001", 4, 8)
rep-cap = regex-replace /'[' <( <digit>+ )> ']'/ "X" "a=[1] b=[22]"
assert-eq rep-cap "a=[X] b=[X]"

; 6. Escapes `\B`, `\N`, `\R`, and Raku word boundaries `<<` / `>>`
assert-eq ("foobar" ~~ /'foo' \B 'bar'/) True
assert-eq ("foo bar" ~~ /'foo' \B/) False
assert-eq ("a\r\nb" ~~ /^ \N \R \N $/) True
assert-eq ("hello world" ~~ /<< 'world' >>/) True
assert-eq ("helloworld" ~~ /<< 'world' >>/) False

; 7. Capture expansion `$0`, `$1`, `$<name>`, `$$` in `regex-replace`
swapped = regex-replace /(<alpha>+) '=' (<digit>+)/ "$1:$0 ($$)" "a=1 b=22"
assert-eq swapped "1:a ($) 22:b ($)"
named-rep = regex-replace /$<k>=<ident> ':' $<v>=<digit>+/ "$<v>->$<k>" "port:8080"
assert-eq named-rep "8080->port"
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));

    // Capture expansion in `regex-replace` must respect memory budget on amplification.
    let err = Host::sandbox(2_000_000)
        .with_memory_budget(32 * 1024)
        .eval_str(
            r#"
s = str-repeat 5000 "a"
regex-replace /(<alpha>+)/ "$0$0$0$0$0$0$0$0" s
"#,
        )
        .expect_err("capture expansion amplification must hit memory budget");
    assert!(
        err.to_string().contains("Resource") || err.to_string().contains("memory"),
        "expected Resource trace, got: {}",
        err
    );
}

#[test]
fn wave5_raku_proto_multi_sym_aliases_captures_all_and_cached_lr() {
    let out = eval(
        r#"
use std.grammar.{ default-opts, parse-with-opts, reduce-tree }

; 1. `proto` / `multi` `:sym<...>` dispatch + `include` inheritance
grammar Base-Expr do
    proto token term { <*> }
    multi token term:sym<num>  { <digit>+ }
    multi token term:sym<true> { <sym> }
    multi token term:sym<id>   { <ident> }
    rule top { ^ <term> $ }
end

grammar Ext-Expr do
    include Base-Expr
    multi token term:sym<hex> { '0x' <xdigit>+ }
end

match grammar-parse-result Ext-Expr "top" "0xFF" do
    | Ok (Parse-Node root) -> match root.children do
        | [Parse-Node term-node] -> match term-node.children do
            | [Parse-Node sym-node] -> assert-eq sym-node.rule "term:sym<hex>"
            | _                     -> assert False "expected single proto dispatch child"
        end
        | _ -> assert False "expected term child"
    end
    | Err e -> assert False ("expected hex match, got: " + e.message)
end

; `<sym>` captures the literal symbol text `"true"`
match grammar-parse-result Ext-Expr "top" "true" do
    | Ok (Parse-Node root) -> match root.children do
        | [Parse-Node term-node] -> match term-node.children do
            | [Parse-Node sym-node] -> do
                assert-eq sym-node.rule "term:sym<true>"
                assert-eq (map-get "sym" sym-node.captures) (Some "true")
            end
            | _ -> assert False "expected sym child"
        end
        | _ -> assert False "expected term child"
    end
    | Err e -> assert False ("expected true match, got: " + e.message)
end

; 2. `Span-Node.alias` / `Parse-Node.alias`, `captures-all`, `ctx.made` alias keys,
;    `reduce-tree`, and `parse-with-opts`
grammar Add-G do
    token num { <digit>+ }
    rule add  { ^ $<lhs>=<num> '+' $<rhs>=<num> $ }
    rule list { ^ [ $<item>=<num> ]+ % ',' $ }
end

record Add-Acts = {
    num :: Action-Ctx Int -> Int,
    add :: Action-Ctx Int -> Int,
}

match grammar-parse-result Add-G "add" "12 + 30" do
    | Ok root -> do
        match root do
            | Parse-Node info -> match info.children do
                | [Parse-Node a, Parse-Node b] -> do
                    assert-eq a.alias (Some "lhs")
                    assert-eq b.alias (Some "rhs")
                end
                | _ -> assert False "expected 2 children"
            end
        end
        val = reduce-tree (Add-Acts {
            num = ctx -> match parse-int ctx.text do | Ok n -> n | Err _ -> 0 end,
            add = ctx -> do
                l = match map-get "lhs" ctx.made do | Some [n] -> n | _ -> 0 end
                r = match map-get "rhs" ctx.made do | Some [n] -> n | _ -> 0 end
                l * 100 + r
            end,
        }) (_ -> 0) root
        assert-eq val 1230
    end
    | Err e -> assert False e.message
end

match grammar-parse-result Add-G "list" "1, 22, 333" do
    | Ok (Parse-Node info) -> assert-eq (map-get "item" info.captures-all) (Some ["1", "22", "333"])
    | Err e                -> assert False e.message
end

opt-res = parse-with-opts default-opts Add-G "add" (Add-Acts {
    num = ctx -> match parse-int ctx.text do | Ok n -> n | Err _ -> 0 end,
    add = ctx -> match map-get "num" ctx.made do | Some [a, b] -> a + b | _ -> 0 end,
}) (_ -> 0) "10 + 5"
assert-eq opt-res (Ok 15)

; 3. Cached left-recursion check: 150 parses of a 10-rule grammar fit in a modest step budget
grammar Multi-G do
    token r1 { 'a' }
    token r2 { <r1> | 'b' }
    token r3 { <r2> | 'c' }
    token r4 { <r3> | 'd' }
    token r5 { <r4> | 'e' }
    rule top { ^ <r5> $ }
end
loop-parse = (n, acc) -> if n <= 0 then
    acc
else
    match grammar-parse-spans Multi-G "top" "a" do
        | Ok _  -> loop-parse (n - 1, acc + 1)
        | Err _ -> acc
    end
assert-eq (loop-parse (150, 0)) 150
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));
}

#[test]
fn wave8_grammar_composite_char_class_subtraction_with_quote() {
    let out = eval(
        r#"
grammar Nix-Str do
    token:a str { '"' <[\x20..\x7E] - ["\\$]>* '"' }
    rule:a  top { ^ <str> $ }
end

match grammar-parse-spans Nix-Str "top" "\"hello world\"" do
    | Ok _  -> :ok
    | Err _ -> :err
end
"#,
    );
    assert_eq!(out, Data::keyword("ok"));
}

#[test]
fn wave_a_std_fmt_show_std_pred_accepts_and_no_infix_tilde() {
    // 1. Infix `~` is removed and must not parse as a string concat operator.
    assert!(
        compile_with_prelude_checked(Source::source("\"a\" ~ \"b\"")).is_err(),
        "infix `~` must be rejected after removal"
    );
    // 2. Strict `str-concat :: [String] -> String` rejects non-string elements statically.
    assert!(
        compile_with_prelude_checked(Source::source("str-concat [\"a\", 1]")).is_err(),
        "str-concat must reject non-string list elements"
    );

    // 3. `std.fmt` (`Show` trait + user nominal record impl + formatting builders)
    //    and `std.pred` (multi-parameter `Accepts`, trait-backed `~~`, and predicate combinators).
    let out = eval(
        r#"
use std.fmt.{ Show, show, show-join, show-concat, fmt-concat, fmt-lines, fmt-bracket, fmt-kv, fmt-indent, fmt-pad-left, fmt-pad-right }
use std.pred.{ Accepts, accepts, matches, in-range, eq-to, not-eq, one-of, pred-and, pred-or, pred-not, pred-all, pred-any, by }

; Custom nominal record implementing `Show`
record Endpoint = { host :: String, port :: Int }
impl Show for Endpoint do
    show = ep -> str-concat [ep.host, ":", show ep.port]
end

ep = Endpoint { host = "api.local", port = 443 }
assert-eq (show ep) "api.local:443"
assert-eq (show [1, 2, 3]) "[1, 2, 3]"
assert-eq (show (Some 42), show (Ok ep :: Result Endpoint String)) ("Some(42)", "Ok(api.local:443)")
assert-eq (show-join ", " [ep, Endpoint { host = "db.local", port = 5432 }]) "api.local:443, db.local:5432"
assert-eq (show-concat [1, 2, 3]) "123"
assert-eq (fmt-kv "endpoint" ep) "endpoint = api.local:443"
assert-eq (fmt-bracket "<" ">" "ok") "<ok>"
assert-eq (fmt-indent 2 (fmt-lines ["a", "", "b"])) "  a\n\n  b"
assert-eq (fmt-pad-left 4 "7", fmt-pad-right 4 "7") ("   7", "7   ")
assert-eq (fmt-concat ["x", "y", "z"]) "xyz"

; Built-in `Accepts` impls via `matches` and `~~`
assert-eq (matches /^ 'api' / "api.local") True
assert-eq (matches #{:prod, :staging} :prod) True
assert-eq (matches { :host "a" } :host) True
assert-eq (matches (in-range 80 443) 443) True
assert-eq (443 ~~ (in-range 80 443)) True
assert-eq (8080 ~~ (in-range 80 443)) False

; Unique-candidate inference: `check-port` infers `Int -> Bool` from `in-range`
check-port = p -> p ~~ (in-range 1 1024)
assert-eq ([80, 443, 8080] |> filter check-port) [80, 443]

; User-defined nominal pattern record implementing multi-parameter `Accepts`
record Prefix-Pat = { prefix :: String }
impl Accepts for (Prefix-Pat, String) do
    accepts = pat s -> str-starts-with pat.prefix s
end

p-api = Prefix-Pat { prefix = "api." }
assert-eq ("api.v1" ~~ p-api, "web.v1" ~~ p-api) (True, False)
assert-eq (["api.a", "web.b", "api.c"] |> filter (matches p-api)) ["api.a", "api.c"]

; Effectful custom `Accepts` implementation (`can Threshold`)
effect Min-Port
record Above-Min = { offset :: Int }
impl Accepts for (Above-Min, Int) can Min-Port do
    accepts = pat n -> n >= (Min-Port () + pat.offset)
end
eff-match = do
    on-effect k do | Min-Port () -> k.resume 1000 end
    (1050 ~~ Above-Min { offset = 20 }, 1010 ~~ Above-Min { offset = 20 })
end
assert-eq eff-match (True, False)

; Composable predicate combinators (`by`, `pred-and`, `pred-or`, `pred-not`, `pred-all`, `pred-any`, `eq-to`, `not-eq`, `one-of`)
is-prod-api = pred-and (by .host (matches p-api)) (by .port (matches (in-range 80 443)))
eps = [
    Endpoint { host = "api.edge", port = 443 },
    Endpoint { host = "api.dev", port = 8080 },
    Endpoint { host = "web.edge", port = 443 },
]
assert-eq (eps |> filter is-prod-api |> map .host) ["api.edge"]
assert-eq (pred-or (eq-to 1) (eq-to 3) 3, pred-not (eq-to 2) 3, one-of [:a, :b] :b) (True, True, True)
assert-eq (pred-all [not-eq 0, matches (in-range 1 10)] 5, pred-any [eq-to 9, eq-to 5] 5) (True, True)
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));
}
