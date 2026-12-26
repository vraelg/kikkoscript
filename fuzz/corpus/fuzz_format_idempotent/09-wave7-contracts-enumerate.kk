record Port = { num :: Int } where p -> p.num > 0 and p.num < 65536
p = handle (Port { num = 8080 }) with do
    | raise _ -> Port { num = 80 }
end
(p.num, enumerate ["a", "b", "c"], parse-rat "3/4")
