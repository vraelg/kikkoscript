record Step-Span = { do :: Int, end :: Int }

grammar Kw-G do
    proto token kw { <*> }
    multi token kw:sym<do> { 'do' }
    multi token kw:sym('end') { 'end' }
    rule TOP { <kw> }
end

actions Kw-Act for Kw-G do
    kw:sym<do> = _ -> 1
    kw:sym('end') = _ -> 2
    TOP = ctx -> ctx.kw
end

do = 1_000
end = 2_000
sp = Step-Span { do, end }
Step-Span { do = d, end = e } = sp

nested = (((1, 2), 3), 4)
tail-check = xs -> match xs do
    | [first, ..] -> first
    | [] -> 0
end

(
    Kw-Act.parse.TOP "do",
    Kw-Act.parse.TOP "end",
    d,
    e,
    sp.do,
    sp.end,
    nested.0.0.1,
    tail-check [42, 99],
)
