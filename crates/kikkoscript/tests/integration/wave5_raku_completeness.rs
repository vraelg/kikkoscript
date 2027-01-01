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
g-len = str-len s
g1 = str-grapheme-at 1 s
g-neg = str-grapheme-at (-1) s
g-oob = str-grapheme-at 99 s
g-slice = str-slice 1 3 s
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

assert-eq (b-len > 20) true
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
assert-eq (is-err from-err) true
assert-eq folded "strasse file"
assert-eq lines ["one", "two", "three"]
assert-eq words ["alpha", "beta", "gamma", "delta"]
assert-eq rep "ababab"
assert-eq hex-pos "ff"
assert-eq hex-neg "-ff"
assert-eq parsed-hex (Ok 255)
assert-eq parsed-neg (Ok (-255))
assert-eq parsed-bin (Ok 22)
assert-eq (is-err parsed-bad) true
;; Pure `.kk` `int-to-hex` handles 0, negative boundaries, and `i64::MIN` safely.
assert-eq (int-to-hex 0, int-to-hex (-16), int-to-hex (-9223372036854775807 - 1)) ("0", "-10", "-8000000000000000")
;; Elixir-style grapheme-first `str-len`, `str-slice`, `str-index-of`, `str-at`, `str-reverse`, `str-to-bytes`.
assert-eq (str-len "e\u{0301}", str-scalar-len "e\u{0301}", str-byte-len "e\u{0301}") (1, 2, 3)
assert-eq (str-slice 0 1 "e\u{0301}x", str-scalar-slice 0 1 "e\u{0301}x") ("e\u{0301}", "e")
assert-eq (str-index-of "e" "e\u{0301}", str-index-of "=" "cafe\u{0301}=1") (None, Some 4)
assert-eq (str-at 0 "👨‍👩‍👧‍👦x", str-reverse "e\u{0301}a") (Some "👨‍👩‍👧‍👦", "ae\u{0301}")
assert-eq (bytes-len (str-to-bytes "Hi")) 2

;; Explicit Unicode 17.0 normalization, canonical equality/ordering, §3.13 caseless fold, and Raku S05 NFC/grapheme regex parity.
assert-eq (str-nfc "e\u{0301}") "\u{00E9}"
assert-eq (str-nfd "\u{00E9}") "e\u{0301}"
assert-eq (str-nfkc "\u{FB01}le") "file"
assert-eq (str-nfkd "\u{212B}") "A\u{030A}"
assert-eq (str-is-nfc "\u{00E9}", str-is-nfc "e\u{0301}", str-is-nfc "\u{0F73}") (true, false, false)
assert-eq (str-canon-eq "caf\u{00E9}" "cafe\u{0301}", str-canon-eq "e" "e\u{0301}") (true, false)
assert-eq (str-canon-cmp "caf\u{00E9}" "cafe\u{0301}") 0
assert-eq (str-fold-case "\u{0390}" == str-fold-case "\u{03AA}\u{0301}") true
assert-eq (str-fold-case "\u{1F80}" == str-fold-case "\u{03B1}\u{0345}\u{0313}") true
assert-eq (std.ord.nfc-ops.eq "caf\u{00E9}" "cafe\u{0301}") true
assert-eq (std.ord.nfc-ops.sort ["b", "e\u{0301}", "a"]) ["a", "b", "e\u{0301}"]
assert-eq ("cafe\u{0301}" ~~ /'caf\x[00E9]'/) true
assert-eq ("e\u{0301}" ~~ /'e'/) false
assert-eq ("\u{03AA}\u{0301}" ~~ /:i '\x[0390]'/) true
assert-eq (regex-match /^ . $ / "e\u{0301}" |> map-option .text) (Some "e\u{0301}")
assert-eq (regex-match /^ <[\x[AC00]..\x[D7A3]]> $ / "\u{1100}\u{1161}" |> map-option .text) (Some "\u{1100}\u{1161}")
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
;; Strict single-pass `str-concat :: [String] -> String` + string `~` + interpolation
msg = str-concat ["count=", to-string (1 + 2), " ok=", to-string true, " tag=", to-string :ready]
assert-eq msg "count=3 ok=true tag=:ready"
assert-eq (str-concat ["hi-", "42"]) "hi-42"

;; Smartmatch `~~` across Regex, Predicate (pure & effectful), Set, Map, and equality
assert-eq ("hello-123" ~~ /<ident> '-' <digit>+/) true
assert-eq ("hello" ~~ /^ <digit>+ $/) false
assert-eq (42 ~~ (n -> n > 10 and n mod 2 == 0)) true
assert-eq (7 ~~ (n -> n > 10)) false

allowed = #{:dev, :staging, :prod}
assert-eq (:prod ~~ allowed) true
assert-eq (:local ~~ allowed) false

cfg = { :host "127.0.0.1", :port "8080" }
assert-eq (:host ~~ cfg) true
assert-eq (:tls ~~ cfg) false

assert-eq (42 ~~ 42) true
assert-eq (42 ~~ 99) false
assert-eq ("a" ~ "b" ~~ "ab") true

;; Effectful predicate on RHS of `~~`
effect Threshold
check-thresh = x -> x ~~ (n -> n >= Threshold ())
eff-res = handle do
    check-thresh 50
end with k do
    | Threshold () -> k.resume 25
end
assert-eq eff-res true

;; First-class callable Regex (`Regex <: String -> Bool`)
assert-eq (/^ 'foo' / "foobar") true
assert-eq (/^ 'foo' / "barfoo") false
xs = ["foo1", "bar2", "foo3", "baz"]
assert-eq (filter /^ 'foo' / xs) ["foo1", "foo3"]
assert-eq (xs |> any /'baz'/) true
assert-eq (xs |> all /<alpha>+/) true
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
;; Nested `where` contracts (`Pos-Even` refines `Even` which refines `Int`)
type Even = Int where (n -> n mod 2 == 0)
type Pos-Even = Even where (n -> n > 0)

ok-val :: Pos-Even = 8
assert-eq ok-val 8

;; `:use-value` recovery with a valid positive even replacement succeeds
recovered :: Pos-Even = do
    on-raise err do
        | :std/contract-failed _ -> err.restart :use-value 12
    end
    (-4) :: Pos-Even
end
assert-eq recovered 12

;; `:use-value` attempting to smuggle an ODD positive value (3) when `Pos-Even`
;; fails on `-2` MUST fail re-verification against the base `Even` contract
smuggled-caught = do
    on-raise err do
        | :std/contract-failed info if is-record info -> do
            cname = match map-get "contract" (record-to-map info) do
                | Some contract if is-string contract -> contract
                | _                                   -> ""
            end
            err.try-restart :use-value 3 cname
        end
    end
    (-2) :: Pos-Even
    "escaped"
end
assert-eq smuggled-caught "Even"

;; Multi-clause function definitions with Raku/Nickel-inspired inline `where` guards
classify n where n < 0 = :neg
classify 0             = :zero
classify _             = :pos

assert-eq (classify (-5)) :neg
assert-eq (classify 0) :zero
assert-eq (classify 9) :pos

;; `match` arms with `where` guards
grade = score -> match score do
    | s where s >= 90 -> "A"
    | s where s >= 80 -> "B"
    | _               -> "C"
end
assert-eq (grade 95) "A"
assert-eq (grade 82) "B"
assert-eq (grade 70) "C"

;; Singleton `==` / `!=` guard narrowing inside `match` arms
handle-tag :: Option[:ok | :err] -> :ok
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
;; 1. Unicode `<digit>` (\p{Nd}), `<punct>`, `<blank>` vs `:a` ASCII strictness
assert-eq ("٠١٢" ~~ /^ <digit>+ $/) true
assert-eq ("１２３" ~~ /^ <digit>+ $/) true
assert-eq ("٠١٢" ~~ /:a ^ <digit>+ $/) false
assert-eq ("—" ~~ /^ <punct> $/) true
assert-eq ("。" ~~ /^ <punct> $/) true
assert-eq ("—" ~~ /:a ^ <punct> $/) false
assert-eq ("\u{3000}" ~~ /^ <blank> $/) true
assert-eq ("\u{3000}" ~~ /:a ^ <blank> $/) false

;; 2. Multi-scalar Unicode `:i` case folding
assert-eq ("Straße" ~~ /:i 'strasse'/) true
assert-eq ("STRASSE" ~~ /:i 'Straße'/) true
assert-eq ("ﬁle" ~~ /:i 'FILE'/) true

;; 3. Lookbehind `<?after ...>` and `<!after ...>`
m-lb = regex-match /<?after 'foo='> <digit>+/ "bar=1 foo=42 baz=9"
assert-eq (match m-lb do | Some m -> m.text | None -> "" end) "42"
m-nlb = regex-match /<!after 'no-'> 'run'/ "no-run do-run"
assert-eq (match m-nlb do | Some m -> m.start | None -> -1 end) 10

;; 4. Inline group adverbs `[:i ...]`, `[:!i ...]`, `[:s ...]`, `[:a ...]`
assert-eq ("ABCdef" ~~ /^ [:i 'abc'] 'def' $/) true
assert-eq ("ABCDEF" ~~ /^ [:i 'abc'] 'def' $/) false
assert-eq ("AbCdef" ~~ /:i ^ 'abc' [:!i 'def'] $/) true
assert-eq ("AbCDEF" ~~ /:i ^ 'abc' [:!i 'def'] $/) false
assert-eq ("a   b" ~~ /^ [:s 'a' 'b'] $/) true

;; 5. Capture markers `<( ... )>` in regex-match and regex-replace
m-cap = regex-match /'[' <( <digit>+ )> ']'/ "id=[9001]"
assert-eq (match m-cap do | Some m -> (m.text, m.start, m.end) | None -> ("", 0, 0) end) ("9001", 4, 8)
rep-cap = regex-replace /'[' <( <digit>+ )> ']'/ "X" "a=[1] b=[22]"
assert-eq rep-cap "a=[X] b=[X]"

;; 6. Escapes `\B`, `\N`, `\R`, and Raku word boundaries `<<` / `>>`
assert-eq ("foobar" ~~ /'foo' \B 'bar'/) true
assert-eq ("foo bar" ~~ /'foo' \B/) false
assert-eq ("a\r\nb" ~~ /^ \N \R \N $/) true
assert-eq ("hello world" ~~ /<< 'world' >>/) true
assert-eq ("helloworld" ~~ /<< 'world' >>/) false

;; 7. Capture expansion `$0`, `$1`, `$<name>`, `$$` in `regex-replace`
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

;; 1. `proto` / `multi` `:sym<...>` dispatch + `..Base` spread composition
grammar Base-Expr do
    proto token term { <*> }
    multi token term:sym<num>  { <digit>+ }
    multi token term:sym<true> { <sym> }
    multi token term:sym<id>   { <ident> }
    rule top { ^ <term> $ }
end

grammar Ext-Expr do
    ..Base-Expr
    multi token term:sym<hex> { '0x' <xdigit>+ }
end

match grammar-parse-result Ext-Expr "top" "0xFF" do
    | Ok (Parse-Node root) -> match root.children do
        | [Parse-Node term-node] -> match term-node.children do
            | [Parse-Node sym-node] -> assert-eq sym-node.rule "term:sym<hex>"
            | _                     -> assert false "expected single proto dispatch child"
        end
        | _ -> assert false "expected term child"
    end
    | Err e -> assert false ("expected hex match, got: " ~ e.message)
end

;; `<sym>` captures the literal symbol text `"true"`
match grammar-parse-result Ext-Expr "top" "true" do
    | Ok (Parse-Node root) -> match root.children do
        | [Parse-Node term-node] -> match term-node.children do
            | [Parse-Node sym-node] -> do
                assert-eq sym-node.rule "term:sym<true>"
                assert-eq (map-get "sym" sym-node.captures) (Some "true")
            end
            | _ -> assert false "expected sym child"
        end
        | _ -> assert false "expected term child"
    end
    | Err e -> assert false ("expected true match, got: " ~ e.message)
end

;; 2. `Span-Node.alias` / `Parse-Node.alias`, `captures-all`, `ctx.made` alias keys,
;;    `reduce-tree`, and `parse-with-opts`
grammar Add-G do
    token num { <digit>+ }
    rule add  { ^ $<lhs>=<num> '+' $<rhs>=<num> $ }
    rule list { ^ [ $<item>=<num> ]+ % ',' $ }
end

record Add-Acts = {
    num :: Action-Ctx[Int] -> Int,
    add :: Action-Ctx[Int] -> Int,
}

match grammar-parse-result Add-G "add" "12 + 30" do
    | Ok root -> do
        match root do
            | Parse-Node info -> match info.children do
                | [Parse-Node a, Parse-Node b] -> do
                    assert-eq a.alias (Some "lhs")
                    assert-eq b.alias (Some "rhs")
                end
                | _ -> assert false "expected 2 children"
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
    | Err e -> assert false e.message
end

match grammar-parse-result Add-G "list" "1, 22, 333" do
    | Ok (Parse-Node info) -> assert-eq (map-get "item" info.captures-all) (Some ["1", "22", "333"])
    | Err e                -> assert false e.message
end

opt-res = parse-with-opts default-opts Add-G "add" (Add-Acts {
    num = ctx -> match parse-int ctx.text do | Ok n -> n | Err _ -> 0 end,
    add = ctx -> match map-get "num" ctx.made do | Some [a, b] -> a + b | _ -> 0 end,
}) (_ -> 0) "10 + 5"
assert-eq opt-res (Ok 15)

;; 3. Cached left-recursion check: 150 parses of a 10-rule grammar fit in a modest step budget
grammar Multi-G do
    token r1 { 'a' }
    token r2 { <r1> | 'b' }
    token r3 { <r2> | 'c' }
    token r4 { <r3> | 'd' }
    token r5 { <r4> | 'e' }
    rule top { ^ <r5> $ }
end
loop-parse = (n, acc) -> if n <= 0 do
    acc
else
    match grammar-parse-spans Multi-G "top" "a" do
        | Ok _  -> loop-parse (n - 1, acc + 1)
        | Err _ -> acc
    end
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
    flags #{:a}
    token str { '"' <[\x20..\x7E] - ["\\$]>* '"' }
    rule  top { ^ <str> $ }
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
    // 1. Binary `~` concatenates `String -> String -> String` only.
    assert_eq!(eval("\"a\" ~ \"b\""), Data::string("ab"));
    // Non-String operands to `~` must fail static type checking.
    for bad_tilde in ["1 ~ 2", "\"a\" ~ 1", "[1] ~ [2]", "true ~ \"x\""] {
        assert!(
            compile_with_prelude_checked(Source::source(bad_tilde)).is_err(),
            "non-String binary `~` must be rejected statically: {}",
            bad_tilde
        );
    }
    // Unary `~x` is rejected with a clear migration diagnostic.
    for unary_tilde in ["~42", "~\"hi\"", "x = 1\n~x"] {
        let err = compile_with_prelude_checked(Source::source(unary_tilde))
            .expect_err("unary `~` must be rejected");
        assert!(
            err.to_string().contains("no unary `~`"),
            "expected unary `~` diagnostic for `{}`, got:\n{}",
            unary_tilde,
            err
        );
    }
    // 2. Strict `str-concat :: [String] -> String` rejects non-string elements statically.
    assert!(
        compile_with_prelude_checked(Source::source("str-concat [\"a\", 1]")).is_err(),
        "str-concat must reject non-string list elements"
    );

    // 3. Prelude `To-String` (`to-string`) and universal `inspect` work without importing `std.fmt`.
    let prelude_out = eval(
        r#"
record Port-Pair = { host :: String, port :: Int }
impl To-String for Port-Pair do
    to-string = p -> p.host ~ ":" ~ to-string p.port
end
record Opaque-Box = { n :: Int }

pp = Port-Pair { host = "core.local", port = 80 }
assert-eq (to-string pp) "core.local:80"
assert-eq (to-string true, to-string false) ("true", "false")
assert-eq (inspect "hi", inspect true, inspect [1, 2]) ("\"hi\"", "true", "[1, 2]")
assert-eq (str-contains "99" (inspect (Opaque-Box { n = 99 }))) true
:ok
"#,
    );
    assert_eq!(prelude_out, Data::keyword("ok"));

    // 4. `std.fmt` (`To-String` re-export + `join`/`concat`/`kv` builders)
    //    and `std.pred` (multi-parameter `Accepts`, trait-backed `~~`, and predicate combinators).
    let out = eval(
        r#"
use std.fmt.{ To-String, to-string, join, concat, join-lines, bracket, kv, indent, pad-left, pad-right }
use std.pred.{ Accepts, accepts, matches, in-range, eq-to, not-eq, one-of, both, either, complement, all-of, any-of, by }

;; Custom nominal record implementing `To-String`
record Endpoint = { host :: String, port :: Int }
impl To-String for Endpoint do
    to-string = ep -> ep.host ~ ":" ~ to-string ep.port
end

ep = Endpoint { host = "api.local", port = 443 }
assert-eq (to-string ep) "api.local:443"
assert-eq (to-string [1, 2, 3]) "[1, 2, 3]"
assert-eq (to-string (Some 42), to-string (Ok ep :: Result[Endpoint, String])) ("Some 42", "Ok api.local:443")
assert-eq (join ", " [ep, Endpoint { host = "db.local", port = 5432 }]) "api.local:443, db.local:5432"
assert-eq (concat [1, 2, 3]) "123"
assert-eq (kv "endpoint" ep) "endpoint = api.local:443"
assert-eq (bracket "<" ">" "ok") "<ok>"
assert-eq (indent 2 (join-lines ["a", "", "b"])) "  a\n\n  b"
assert-eq (pad-left 4 "7", pad-right 4 "7") ("   7", "7   ")
assert-eq (concat ["x", "y", "z"]) "xyz"

;; Built-in `Accepts` impls via `matches` and `~~`
assert-eq (matches /^ 'api' / "api.local") true
assert-eq (matches #{:prod, :staging} :prod) true
assert-eq (matches { :host "a" } :host) true
assert-eq (matches (in-range 80 443) 443) true
assert-eq (443 ~~ (in-range 80 443)) true
assert-eq (8080 ~~ (in-range 80 443)) false

;; Unique-candidate inference: `check-port` infers `Int -> Bool` from `in-range`
check-port = p -> p ~~ (in-range 1 1024)
assert-eq ([80, 443, 8080] |> filter check-port) [80, 443]

;; User-defined nominal pattern record implementing multi-parameter `Accepts`
record Prefix-Pat = { prefix :: String }
impl Accepts for [Prefix-Pat, String] do
    accepts = pat s -> str-starts-with pat.prefix s
end

p-api = Prefix-Pat { prefix = "api." }
assert-eq ("api.v1" ~~ p-api, "web.v1" ~~ p-api) (true, false)
assert-eq (["api.a", "web.b", "api.c"] |> filter (matches p-api)) ["api.a", "api.c"]

;; Effectful custom `Accepts` implementation (`can Min-Port`)
effect Min-Port
record Above-Min = { offset :: Int }
impl Accepts for [Above-Min, Int] can Min-Port do
    accepts = pat n -> n >= (Min-Port () + pat.offset)
end
eff-match = do
    on-effect k do | Min-Port () -> k.resume 1000 end
    (1050 ~~ Above-Min { offset = 20 }, 1010 ~~ Above-Min { offset = 20 })
end
assert-eq eff-match (true, false)

;; Composable predicate combinators (`by`, `both`, `either`, `complement`, `all-of`, `any-of`, `eq-to`, `not-eq`, `one-of`)
is-prod-api = both (by .host (matches p-api)) (by .port (matches (in-range 80 443)))
eps = [
    Endpoint { host = "api.edge", port = 443 },
    Endpoint { host = "api.dev", port = 8080 },
    Endpoint { host = "web.edge", port = 443 },
]
assert-eq (eps |> filter is-prod-api |> map .host) ["api.edge"]
assert-eq (either (eq-to 1) (eq-to 3) 3, complement (eq-to 2) 3, one-of [:a, :b] :b) (true, true, true)
assert-eq (all-of [not-eq 0, matches (in-range 1 10)] 5, any-of [eq-to 9, eq-to 5] 5) (true, true)
:ok
"#,
    );
    assert_eq!(out, Data::keyword("ok"));
}

#[test]
fn typed_heterogeneous_grammar_actions_and_static_checks() {
    // 1. Heterogeneous return types (`num :: Int`, `op :: String`, `pair :: Int`,
    //    `opt-pair :: (Int, Option Int)`, `nums :: Int`), exact static
    //    cardinality (`T` vs `Option T` vs `[T]`), `..Base` spread composition,
    //    and unquoted `proto`/`multi` `:sym<...>` / `:sym('...')` auto-dispatch.
    let src = r#"
grammar Lex-Base do
    flags #{:a}
    token ws  { <[\ \t]>* }
    token num { <digit>+ }
    token op  { '+' | '-' }
end

grammar Calc do
    flags #{:a}
    ..Lex-Base
    rule pair     { $<lhs>=<num> <op> $<rhs>=<num> }
    rule opt-pair { $<first>=<num> [ ',' $<second>=<num> ]? }
    rule nums     { <num>+ % ',' }
    proto token lit { <*> }
    multi token lit:sym<int> { <digit>+ }
    multi token lit:sym<kw>  { 'true' | 'false' }
    multi token lit:sym('->') { <sym> }
    rule top-lit  { <lit> }
end

type Lit-Val =
    | L-Int Int
    | L-Bool Bool
    | L-Arrow

actions Eval for Calc do
    num = ctx -> unwrap-or 0 (parse-int ctx.text)
    ;; `op` omitted intentionally: defaults cleanly to `String` (`ctx.text`).
    pair = ctx -> if ctx.op == "+" do ctx.lhs + ctx.rhs else ctx.lhs - ctx.rhs end
    opt-pair = ctx -> (ctx.first, ctx.second)
    nums = ctx -> sum ctx.num
    lit:sym<int> = ctx -> L-Int (unwrap-or 0 (parse-int ctx.text))
    lit:sym<kw> = ctx -> L-Bool (ctx.text == "true")
    lit:sym('->') = _ -> L-Arrow
    top-lit = ctx -> ctx.lit
end

;; Notice `actions` remains a normal variable name outside `actions Name for G do ... end`.
actions = 99
assert-eq actions 99

assert-eq (Eval.parse.pair "10 + 32") (Ok 42)
assert-eq (Eval.parse.pair "50 - 8") (Ok 42)
assert-eq (Eval.parse.opt-pair "7") (Ok (7, None))
assert-eq (Eval.parse.opt-pair "7, 9") (Ok (7, Some 9))
assert-eq (Eval.parse.nums "1, 2, 3, 4") (Ok 10)
assert-eq (Eval.parse.top-lit "42") (Ok (L-Int 42))
assert-eq (Eval.parse.top-lit "true") (Ok (L-Bool true))
assert-eq (Eval.parse.top-lit "->") (Ok L-Arrow)

;; Also works via `Eval.reduce.<rule>` on an existing `Parse-Node`.
node = unwrap (grammar-parse-tree Calc "pair" "20 + 22")
assert-eq (Eval.reduce.pair node) (Ok 42)

;; Multiple independent action sets on the same grammar (`Eval` vs `Fmt`).
actions Fmt for Calc do
    pair = ctx -> "(" ~ ctx.captures.lhs ~ " " ~ ctx.op ~ " " ~ ctx.captures.rhs ~ ")"
end
assert-eq (Fmt.parse.pair "3 + 4") (Ok "(3 + 4)")

;; Mutually recursive heterogeneous grammar (`expr` <-> `factor`).
grammar Arith do
    flags #{:a}
    token ws     { <[\ \t]>* }
    token num    { <digit>+ }
    rule  factor { <num> | '(' ~ ')' <expr> }
    rule  expr   { <factor>+ % '+' }
end

actions Arith-Eval for Arith do
    num    = ctx -> unwrap-or 0 (parse-int ctx.text)
    factor = ctx -> match ctx.num do
        | Some n -> n
        | None   -> unwrap-or 0 ctx.expr
    end
    expr   = ctx -> sum ctx.factor
end
assert-eq (Arith-Eval.parse.expr "1 + (2 + 3) + 4") (Ok 10)

;; Dynamic `std.grammar` convenience accessors (`action-one`, `action-all`, `action-cap`).
use std.grammar.{ action-one, action-all, action-cap, parse-with-result-map }
dyn-res = parse-with-result-map Calc "pair" {
    "num"  (ctx -> ctx.text),
    "op"   (ctx -> ctx.text),
    "pair" (ctx ->
        (unwrap-or "" (action-one "lhs" ctx))
        ~ "|"
        ~ (str-join "," (action-all "num" ctx))
        ~ "|"
        ~ (unwrap-or "" (action-cap "rhs" ctx))),
} (ctx -> ctx.text) "5 + 6"
assert-eq dyn-res (Ok "5|5,6|6")
:ok
"#;
    let out = eval(src);
    assert_eq!(out, Data::keyword("ok"));

    // Formatter preserves `..Lex-Base` and unquoted `lit:sym<int>` / `lit:sym('->')` idempotently.
    let fmt1 = kikkoscript::format::format_source(src).expect("format grammar spread + actions");
    let fmt2 = kikkoscript::format::format_source(&fmt1).expect("idempotent re-format");
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("..Lex-Base"));
    assert!(fmt1.contains("lit:sym<int> ="));
    assert!(fmt1.contains("lit:sym('->') ="));

    // Quoted LHS string keys in `actions` are rejected in favor of unquoted `:sym<...>`.
    assert!(
        kikkoscript::Host::new()
            .eval_str(
                r#"
grammar G do
    flags #{:a}
    proto token lit { <*> }
    multi token lit:sym<int> { <digit>+ }
end
actions A for G do
    'lit:sym<int>' = ctx -> ctx.text
end
A
"#,
            )
            .is_err(),
        "quoted string LHS must be rejected in `actions` blocks"
    );

    // 2. Compile-time typo check: misspelling a child field on `ctx` fails statically.
    let typo_field_err = kikkoscript::Host::new()
        .eval_str(
            r#"
grammar G do
    flags #{:a}
    token num { <digit>+ }
    rule pair { $<lhs>=<num> '+' $<rhs>=<num> }
end
actions A for G do
    num  = ctx -> unwrap-or 0 (parse-int ctx.text)
    pair = ctx -> ctx.lhss + ctx.rhs
end
A.parse.pair "1 + 2"
"#,
        )
        .expect_err("misspelled ctx.lhss must fail typechecking");
    let msg = format!("{:?}", typo_field_err);
    assert!(
        msg.contains("lhss"),
        "expected missing-field error mentioning `lhss`, got: {}",
        msg
    );

    // 3. Compile-time rule-name check: declaring an unknown rule action fails at parse time.
    let typo_rule_err = kikkoscript::Host::new()
        .eval_str(
            r#"
grammar G do
    flags #{:a}
    token num { <digit>+ }
end
actions A for G do
    numm = ctx -> ctx.text
end
A
"#,
        )
        .expect_err("unknown rule action `numm` must fail compile time");
    let msg2 = format!("{:?}", typo_rule_err);
    assert!(
        msg2.contains("Unknown grammar rule `numm`"),
        "expected unknown-rule error, got: {}",
        msg2
    );

    // 4. Compile-time heterogeneous type-mismatch check (`num :: Int` used as `String`).
    let type_err = kikkoscript::Host::new()
        .eval_str(
            r#"
grammar G do
    flags #{:a}
    token num { <digit>+ }
    rule pair { $<lhs>=<num> '+' $<rhs>=<num> }
end
actions A for G do
    num  = ctx -> unwrap-or 0 (parse-int ctx.text)
    pair = ctx -> str-len ctx.lhs
end
A.parse.pair "1 + 2"
"#,
        )
        .expect_err("passing Int `ctx.lhs` to `str-len` must fail statically");
    let msg3 = format!("{:?}", type_err);
    assert!(
        msg3.contains("String") || msg3.contains("Int"),
        "expected type mismatch error, got: {}",
        msg3
    );
}

#[test]
fn actions_sym_lexer_isolation_and_edge_cases() {
    // 1. Positive end-to-end matrix: operator `:sym<...>` / `:sym('...')` (including
    //    `>`, `->`, `>=`, `==`, escaped single quote), multi-line action bodies with
    //    nested `do ... end` and `match ... do ... end`, rule named `end`, continuation
    //    lines containing `:sym` without `=` and `==` comparisons, and `actions` used
    //    as an ordinary variable/parameter/call argument outside `actions` blocks.
    let src = r#"
grammar Op-Lang do
    flags #{:a}
    token ws { <[\ \t]>* }
    proto token op { <*> }
    multi token op:sym<+>      { <sym> }
    multi token op:sym<==>     { <sym> }
    multi token op:sym('->')   { <sym> }
    multi token op:sym('>=')   { <sym> }
    multi token op:sym('>')    { <sym> }
    multi token op:sym('a\'b') { <sym> }
    token end { 'END' }
    rule top { <op> $<tail>=<end> }
end

;; `actions` as ordinary local binding, parameter, and call argument (`f actions a for b do ... end`).
call-like-actions = a b c d body -> (a, b, c, d, body)
actions = 10
for = 20
call-res = call-like-actions actions 1 for 2 do
    x = 3
    x + 4
end

helper-fn = tag s -> (tag, s)

actions Op-Eval for Op-Lang do
    op:sym<+> = ctx ->
        do
            x = ctx.text
            if x == "+" do "plus" else "other" end
        end
    op:sym<==> = ctx -> match ctx.text do
        | "==" -> "eq"
        | _    -> "bad"
    end
    op:sym('->') = _ -> "arrow"
    op:sym('>=') = _ -> "ge"
    op:sym('>')  = _ -> "gt"
    op:sym('a\'b') = ctx -> do
        ;; Continuation line mentioning `:sym` without `=` must NOT trigger `:sym` LHS lexing.
        pair = (helper-fn
            :sym
            ctx.text)
        match pair do
            | (:sym, s) -> "quoted:" ~ s
            | _         -> "bad"
        end
    end
    end = ctx -> ctx.text
    top = ctx -> ctx.op ~ "|" ~ ctx.tail
end

assert-eq call-res (10, 1, 20, 2, 7)
assert-eq (Op-Eval.parse.top "+ END") (Ok "plus|END")
assert-eq (Op-Eval.parse.top "== END") (Ok "eq|END")
assert-eq (Op-Eval.parse.top "-> END") (Ok "arrow|END")
assert-eq (Op-Eval.parse.top ">= END") (Ok "ge|END")
assert-eq (Op-Eval.parse.top "> END") (Ok "gt|END")
assert-eq (Op-Eval.parse.top "a'b END") (Ok "quoted:a'b|END")
:ok
"#;
    let out = eval(src);
    assert_eq!(out, Data::keyword("ok"));

    let fmt1 = kikkoscript::format::format_source(src).expect("format operator :sym actions");
    let fmt2 = kikkoscript::format::format_source(&fmt1).expect("idempotent re-format");
    assert_eq!(fmt1, fmt2);
    assert!(fmt1.contains("op:sym('->') ="));
    assert!(fmt1.contains("op:sym('>=') ="));
    assert!(fmt1.contains("op:sym('>') ="));

    // 2. Continuation line inside an `actions` block containing `:sym` without `=`
    //    must NOT be mislexed as an action `:sym` LHS token (it lexes as normal tokens).
    let cont_src = r#"
grammar G do
    flags #{:a}
    token a { 'a' }
end
check-tag = k -> k == :sym
actions A for G do
    a = ctx ->
        (check-tag
            :sym)
end
assert-eq (A.parse.a "a") (Ok true)
:ok
"#;
    assert_eq!(eval(cont_src), Data::keyword("ok"));

    // 3. Outside `actions`, `lit:sym<int> = 1` must NEVER lex as a single `:sym<int>` identifier.
    let outside_err = kikkoscript::Host::new()
        .eval_str("lit:sym<int> = 1\nlit")
        .expect_err("`lit:sym<int> = 1` outside actions must not lex as a single identifier");
    let _ = format!("{:?}", outside_err);

    // 4. Negative matrix: malformed `:sym` variants inside `actions` produce crisp syntax errors.
    let malformed_cases = [
        (
            "empty angle :sym<>",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym<> = ctx -> ctx.text\nend\nA",
            "Empty `:sym<>`",
        ),
        (
            "empty single-quoted :sym('')",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym('') = ctx -> ctx.text\nend\nA",
            "Empty `:sym('')`",
        ),
        (
            "double-quoted :sym(\"int\")",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym(\"int\") = ctx -> ctx.text\nend\nA",
            "single-quoted raw string literal",
        ),
        (
            "unterminated angle :sym<int",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym<int = ctx -> ctx.text\nend\nA",
            "Unterminated `:sym<...>`",
        ),
        (
            "unterminated quoted :sym('int",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym('int = ctx -> ctx.text\nend\nA",
            "Unterminated `:sym('...')`",
        ),
        (
            "newline inside :sym('a\\nb')",
            "grammar G do\n    flags #{:a}\n    proto token lit { <*> }\n    multi token lit:sym<int> { '1' }\nend\nactions A for G do\n    lit:sym('a\nb') = ctx -> ctx.text\nend\nA",
            "newlines are not allowed",
        ),
    ];
    for (label, bad_src, expected_sub) in malformed_cases {
        let err = kikkoscript::Host::new()
            .eval_str(bad_src)
            .expect_err(label);
        let msg = format!("{:?}", err);
        assert!(
            msg.contains(expected_sub),
            "case `{}`: expected `{}` in error, got: {}",
            label,
            expected_sub,
            msg
        );
    }
}
