# action: run
# outcome: success
# expect: 3.14

mut pi = 2.7

update_a = () -> () -> { pi := 3.14 }

updater = update_a ()
updater ()

pi
