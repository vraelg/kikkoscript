# action: run
# outcome: success
# expect: True

b = False -> True

# is the same as (x, y) = (a, (b.c))
# not (x, y) = ((a, b) . c)
x, y = "Hello", False |> b

y
