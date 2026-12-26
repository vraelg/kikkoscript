effect Ask
mut log = []
res = handle do
    defer (log := log ++ ["done"])
    n = Ask ()
    if n < 0 do raise (:err/neg, n) else n + 1 end
end with k do
    | Ask () -> k.resume 41
    | raise (:err/neg, v) -> k.resume (0 - v)
end
(res, log)
