classify :: (Int | String | Bool) -> Int
classify = x -> match x do
    | true -> 1
    | false -> 0
    | n if is-int n -> n + 10
    | s -> str-len s
end
(classify true, classify false, classify 5, classify "kikko")
