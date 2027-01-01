;; action: run
;; outcome: success
;; expect: (2.0, 3.0, 5.0)

mut last = 0.0

tuple = (
    do
        last := 1.0
        3.0
    end,
    do
        last := 2.0
        5.0
    end, ;; last should be 2.0
)

three, five = tuple

(last, three, five)
