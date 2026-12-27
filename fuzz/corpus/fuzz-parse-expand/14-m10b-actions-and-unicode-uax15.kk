use std.ord.{ compare-str-nfc }

grammar Lex-Base do
    flags #{:a}
    token ws { <[\ \t]>* }
    token num { <digit>+ }
end

grammar Calc-G do
    flags #{:a}
    ..Lex-Base
    proto token term { <*> }
    multi token term:sym<int> { <digit>+ }
    multi token term:sym('->') { '->' }
    rule TOP { <term> }
end

actions Calc-Eval for Calc-G do
    term:sym<int> = ctx -> result-or 0 (parse-int ctx.text)
    term:sym('->') = _ -> -1
    TOP = ctx -> ctx.term
end

decomposed = "e\u{0301}"
composed = "\u{00E9}"
nfd-s = str-nfd composed
nfc-s = str-nfc decomposed
nfkc-s = str-nfkc "\u{FB01}"
nfkd-s = str-nfkd "\u{FB01}"
crlf = "a\r\nb"
(
    Calc-Eval.parse.TOP "42",
    Calc-Eval.parse.TOP "->",
    str-is-nfc composed,
    str-is-nfc decomposed,
    nfc-s == composed,
    nfd-s == decomposed,
    nfkc-s,
    nfkd-s,
    str-canon-eq decomposed composed,
    str-canon-cmp decomposed composed,
    compare-str-nfc decomposed composed,
    str-fold-case "Straße" == str-fold-case "STRASSE",
    str-len crlf,
    str-at 1 crlf,
    str-slice 0 2 crlf,
    str-index-of "\r\n" crlf,
    is-some (regex-match /'é'/ decomposed),
    is-none (regex-match /:a 'é'/ decomposed),
)
