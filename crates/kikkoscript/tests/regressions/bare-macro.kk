# action: run
# outcome: success
# expect: 14.0

add-three = x y z -> x + y + z

syntax 'pi { 3.5 }

# TODO: should `add-three pi 7 pi` be valid?
add-three (pi) 7.0 (pi)
