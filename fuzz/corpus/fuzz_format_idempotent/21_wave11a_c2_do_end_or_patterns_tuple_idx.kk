type Box[a] = | Box a
type Tok = | Tok-Plus | Tok-Minus | Tok-Num Int
record Point = { name :: String, coords :: (Int, Int) }

classify (1 | 2) = :small
classify _ = :other

tok-kind = t -> match t do
    | Tok-Plus
    | Tok-Minus -> :additive
    | Tok-Num _ -> :num
end

pick-val = r -> match r do
    | Ok x
    | Err x if x > 0 -> x
    | _ -> 0
end

pairs = [(10, "a"), (20, "b")]
nested = [((1, 2), 3), ((4, 5), 6)]
pts = [Point { name = "p1", coords = (7, 8) }, Point { name = "p2", coords = (9, 10) }]

flag-ok = xs -> match xs do
    | ["-h" | "--help", ..] -> true
    | _ -> false
end

res-ok = res -> when-match (Ok 1 | Ok 2) = res do
    100
else
    0
end

branch = if flag-ok ["--help", "x"] do
    (pairs |> map .0, nested |> map .0.1, pts |> map .coords.1)
else
    ([], [], [])
end

(
    branch,
    classify 2,
    tok-kind Tok-Minus,
    pick-val (Err 42),
    res-ok (Ok 2),
    Box 7,
)
