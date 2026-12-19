use std.spec.{ is-valid, pred }
xs = [1, 2, 3]
ys = [10, 20, 30]
paired = zip-with (a b -> a + b) xs ys
m = deep-merge { :a { :x 1 }, :b 2 } { :a { :y 3 } }
pipe-res = Some 5 |?> (x -> Some (x + 1)) |?> (x -> Some (x * 2))
when-res = when-pipe 10 do
    | true -> (x -> x + 5)
    | false -> (x -> x * 99)
end
sp = pred :test/range "in range" (n -> n >= 1 and n <= 10)
spec-ok = is-valid sp 7
(paired, m, pipe-res, when-res, spec-ok)
