# action: run
# outcome: success
# expect: 3.14

mut pi = 2.7

update-pi = () -> () -> { pi := 3.14 }

updater = update-pi ()
updater ()

pi
