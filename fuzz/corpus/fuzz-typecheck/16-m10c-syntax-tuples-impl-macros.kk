trait Combine[a] = do
    comb :: a -> a -> a
    tag-of :: a -> String
end

type Val-Box =
    | Empty
    | Full Int

impl Combine for Val-Box = do
    comb (Empty) b = b
    comb a Empty = a
    comb (Full x) (Full y) = Full (x + y)
    tag-of Empty = "empty"
    tag-of (Full n) if n > 0 = "pos"
    tag-of (Full _) = "nonpos"
end

helper-mod = module do
    @pub { bump-twice, pub-val }
    secret-add = x -> x + 2
    pub-val = 1_000
    macro bump-twice = [x] -> quote (secret-add (secret-add $x))
end

use helper-mod.{ bump-twice, pub-val }

head-or-zero = xs -> match xs do
    | [a, ..] -> a
    | [] -> 0
end

add-opt (Some x) y = x + y
add-opt (None) y = y

pair = (1_000_000, "ok")
nested = ((0xFF_00, 0b1010_0101), 3.14_15)
first-of :: (Int, String) -> Int
first-of = .0

mut acc = 0
if true do acc := acc + 5 else acc := acc + 99 end
_ = map (x -> acc := acc + x) [1, 2, 3]

(
    comb (Full 3) (Full 4),
    tag-of Empty,
    tag-of (Full 2),
    bump-twice 10,
    pub-val,
    head-or-zero [9, 8, 7],
    add-opt None 7,
    pair.0,
    nested.0.1,
    first-of pair,
    acc,
)
