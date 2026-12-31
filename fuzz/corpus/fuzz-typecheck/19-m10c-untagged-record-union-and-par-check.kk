use std.ord.{ compare-str-nfc, make-ops }

record Metric-A = { score :: Int, name :: String }
record Metric-B = { weight :: Float }

get-score :: r has { score :: Int } => r -> Int
get-score = r -> r.score

handle-union :: (Metric-A | Metric-B | String) -> Int
handle-union = x -> match x do
    | Metric-A { score, name } -> score + str-len name
    | Metric-B { weight } -> if weight > 0.0e0 do 1 else 0 end
    | s -> str-len s
end

check-any-rec :: (Metric-A | Int) -> Int
check-any-rec = v -> match v do
    | Metric-A { .. } -> 1
    | n -> n * 2
end

nfc-spec = module do
    @pub { compare }
    compare = compare-str-nfc
end
nfc-ord = make-ops nfc-spec
sorted = nfc-ord.sort ["z", "e\u{0301}", "a", "\u{00E9}"]
(
    get-score (Metric-A { score = 42, name = "ok" }),
    handle-union (Metric-A { score = 10, name = "hi" }),
    handle-union (Metric-B { weight = 7.0 }),
    handle-union "abc",
    check-any-rec (Metric-A { score = 1, name = "a" }),
    check-any-rec 5,
    is-record (Metric-A { score = 1, name = "a" }),
    is-record 42,
    nfc-ord.eq "e\u{0301}" "\u{00E9}",
    count sorted,
)
