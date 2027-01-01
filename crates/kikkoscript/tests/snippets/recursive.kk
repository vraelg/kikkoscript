;; action: run
;; outcome: success
;; expect: 0

foo = 0
x = () -> bar foo
bar = n -> n
x ()
