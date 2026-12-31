mut trace = []

inner-val = do
    defer (trace := trace ++ ["outer"])
    v = do
        defer (trace := trace ++ ["inner-a"])
        defer (trace := trace ++ ["inner-b"])
        10 + 5
    end
    trace := trace ++ ["mid"]
    v * 2
end

trunc-rems = (-7 rem 3, 7 rem -3, (-7 / 3) * 3 + (-7 rem 3), -7 mod 3)
euclid-vals = (div-euclid -7 3, rem-euclid -7 3, div-euclid 7 -3, rem-euclid 7 -3)

nan-v = sqrt (-1.0e0)
inf-v = 1.0e308 * 10.0e0
ninf-v = -1.0e308 * 10.0e0
float-checks = (
    is-nan nan-v,
    is-inf inf-v,
    is-inf ninf-v,
    is-finite 1.5e0,
    ninf-v < 0.0e0,
    inf-v < nan-v,
    nan-v == nan-v,
)

rat-strs = (to-string (rat 1 4), to-string (rat 1 3), to-string (rat -5 2))

utf8-s = "a\u{00E9}z"
opt-ok = str-byte-slice-opt 0 3 utf8-s
opt-bad = str-byte-slice-opt 0 2 utf8-s
recov = handle (str-byte-slice 0 2 utf8-s) with err do
    | raise :std/invalid-utf8-boundary _ -> err.restart :use-value "fallback"
end

record Over-Rec = { a :: Int, c :: Int }
record Base-Rec = { a :: Int, b :: Int }

res-helpers = (
    result-or 99 (Err "no"),
    Some 5 |> ok-or "missing",
    None |> ok-or "missing" |> map-err (e -> "err:" ~ e),
    record-merge (Over-Rec { a = 2, c = 3 }) (Base-Rec { a = 1, b = 10 }),
)

(inner-val, trace, trunc-rems, euclid-vals, float-checks, rat-strs, opt-ok, opt-bad, recov, res-helpers)
