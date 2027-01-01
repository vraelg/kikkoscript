;; action: run
;; outcome: success
;; expect: 3.14

mut pi = 2.7

update-pi = -> -> do pi := 3.14 end

updater = update-pi ()
updater ()

pi
