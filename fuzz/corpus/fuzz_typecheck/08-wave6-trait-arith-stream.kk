use std.stream.{ collect, to-sum, to-product }
ints = [1, 2, 3, 4]
rats = [0.5, 1.5, 2.0]
(sum ints, product ints, sum rats, inc 9, dec 9, collect to-sum (s -> s) ints, collect to-product (s -> s) ints)
