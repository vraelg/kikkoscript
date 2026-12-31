record Byte-Span = {
    start :: Int,
    end :: Int,
}

record Tag-Rec = { label :: String }

vault = module do
    @pub { Secret, make-secret, open-secret }
    opaque record Secret = { raw :: String }
    make-secret = s -> Secret { raw = s }
    open-secret :: Secret -> String
    open-secret = sec -> sec.raw
end

type Shape =
    | Circle { radius :: Float }
    | Rect { width :: Float, height :: Float }

touch-span :: r has { start :: Int } => r -> r
touch-span = r -> do
    _ = r.start
    r
end

classify :: (Byte-Span | Tag-Rec | Int) -> Int
classify = v -> match v do
    | Byte-Span { start, end = stop } -> stop - start
    | Tag-Rec { label } -> str-len label
    | n -> n * 2
end

area :: Shape -> Float
area = s -> match s do
    | Circle { radius } -> 3.0 * radius * radius
    | Rect { width, height } -> width * height
end

start = 10
end = 25
sp = touch-span (Byte-Span { start, end })
sec = vault.make-secret "sealed"
(
    sp.start,
    sp.end,
    vault.open-secret sec,
    classify sp,
    classify (Tag-Rec { label = "kikko" }),
    classify 7,
    area (Circle { radius = 2.0 }),
    area (Rect { width = 3.0, height = 4.0 }),
)
