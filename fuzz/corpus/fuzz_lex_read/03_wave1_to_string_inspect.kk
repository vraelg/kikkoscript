record Box = { label :: String, val :: Int }
impl To-String for Box = do
    to-string = b -> b.label ~ ":" ~ (to-string b.val)
end
b = Box { label = "ok", val = 42 }
(to-string b, inspect b, "box=${b}")
