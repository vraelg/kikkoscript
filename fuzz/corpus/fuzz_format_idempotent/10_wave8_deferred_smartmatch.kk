use std.pred.{ Accepts }
match-all = xs pats -> zip-with (a b -> a ~~ b) xs pats
r1 = match-all ["foo123", "bar"] [/<alpha>+<digit>+/, /bar/]
r2 = match-all [1, 2, 3] [#{1, 3}, #{1, 3}, #{1, 3}]
r3 = match-all [4, 7] [(x -> x > 2), (x -> x < 5)]
(r1, r2, r3)
