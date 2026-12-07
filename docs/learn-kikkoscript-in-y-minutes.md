# Learn KikkoScript in Y Minutes

KikkoScript (`.kk`) is a small, immutable-by-default functional programming
language designed to embed cleanly in Rust (`#![forbid(unsafe_code)]`,
`#![no_std] + alloc`, zero external runtime dependencies) and run standalone
via the `kk` CLI.

It blends ML-style static type inference and pattern matching, Clojure-style
immutable data and open protocols, hygienic token-tree macros, single-stack
algebraic effects, Common Lisp conditions & restarts, and library-level
Trio-style structured concurrency.

> **This entire tutorial is live-tested.** Every ```` ```kk ```` block below is
> statically type-checked and executed directly by KikkoScript's built-in
> zero-dependency doctest runner:
>
> ```bash
> kk test docs/learn-kikkoscript-in-y-minutes.md
> ```
>
> You can also put fenced ```` ```kk ```` blocks inside `##` doc-comments in any
> `.kk` source file and run `kk test path/to/file.kk` (or `kk test` in a package).
> Supported fence tags: `kk` (HM), `kk,union` (`Simple-Sub`), `kk,hybrid`
> (Dotty-style Hybrid B), `kk,no_run`, `kk,compile_fail`, `kk,should_fail`,
> and `kk,ignore`.

---

## 1. Comments, Naming, Bindings, and Explicit Mutability

KikkoScript uses universal **`kebab-case`** for values, functions, modules, and
record keys, and **`Title-Kebab`** for types, nominal labels, effects, and
protocols. Bindings are **immutable by default**; opt into local mutation
explicitly with `mut` and `:=`.

```kk
# Single-line comments start with `#`.
## Doc-comments start with `##` and can embed runnable ```kk``` doctests.

# Immutable bindings (no `let` keyword needed)
answer = 42
service-name = "kikko-edge"

# Lexical shadowing creates a new binding without mutating the old one
version = 1
read-old = () -> version
version = 2
assert-eq (read-old (), 1)
assert-eq (version, 2)

# Explicit local mutation requires `mut` at declaration and `:=` to update
mut counter = 0
counter := counter + 1
counter := counter + 1
assert-eq (counter, 2)

# Mutable destructuring works too (handy for swaps)
mut (left, right) = (10, 20)
(left, right) := (right, left)
assert-eq ((left, right), (20, 10))
```

Attempting to mutate an immutable binding is caught at **compile time**:

```kk,compile_fail
x = 1
x := 2
```

---

## 2. Numbers (`Int`, `Float`, Exact `Rat`), Booleans & Logic Macros

KikkoScript ships three numeric types: 64-bit signed `Int`, IEEE-754 `Float`,
and exact reduced rational numbers (`Rat`) with zero floating-point drift.

```kk
# Integers (decimal and hexadecimal) & bitwise ops
dec-val = 42
hex-val = 0xff
assert-eq (dec-val + hex-val, 297)
assert-eq (bit-and (12, 10), 8)
assert-eq (bit-shl (1, 4), 16)

# Floats (including scientific notation) & standard math
pi-approx = 3.14159
tiny = 1.5e-2
assert-eq (tiny, 0.015)
assert-eq (round (sqrt 81.0), 9)
assert-eq (clamp (150, 0, 100), 100)

# Exact rationals (`Rat`): Raku-style decimals (`0.1`) default to exact `Rat`
# while unifying seamlessly with `Float` inside float APIs (`sqrt 81.0`).
# Clojure-style ratio literals (`1/10`, `2/3`) handle non-terminating fractions.
assert-eq (0.1 + 0.2, 0.3)
assert-eq (1/10 + 2/10, 3/10)
assert-eq (0.1, 1/10)
assert-eq (2/3 ** (-2/1), 9/4)
assert-eq (7/4 % 1/2, 1/4)

# Booleans and short-circuiting prelude macros (`and`, `or`, `when`, `unless`, `if-not`)
# Note: `1 / 0` is never evaluated in the short-circuited branches below.
# (Wrap prefix macro calls in parens when nesting inside tuples/arguments.)
assert-eq ((and False (1 / 0 == 0)), False)
assert-eq ((or True (1 / 0 == 0)), True)
assert-eq ((if-not (is-zero 0) { "no" } { "yes" }), "yes")

# `when` and `unless` are unit-returning statement macros (like `if` without `else`)
mut hits = 0
when True { hits := hits + 1 }
unless False { hits := hits + 1 }
assert-eq (hits, 2)
```

---

## 3. Strings, Interpolation, Raku Quoting, Shell Effects & UTF-8 Layers

Strings are UTF-8 by construction and support:
- **Recursive `#{expr}` and custom-delimiter `#{= expr =}` / `#{== expr ==}` interpolation** (any expression — including nested interpolated strings or records containing `}` — is evaluated and formatted via `to-string`),
- **Raku-style indented heredocs**: raw `Q:to/DELIM/` and interpolated `QQ:to/DELIM/` (arbitrary closing delimiter word; strips the closing delimiter's exact leading indentation; requires zero quote escaping),
- **Raku-style balanced & custom-delimiter quoting**: raw `Q{...}`, `Q(...)`, `Q<...>`, and arbitrary-delimiter `Q{={...}=}` / `Q{=={...}==}` (plus interpolated `QQ{...}`, `QQ(...)`, `QQ<...>`, `QQ{={...}=}` congruent with `#{= expr =}`),
- **Capability-gated shell quoting**: raw `Qx{...}` and injection-safe interpolated `QQx{...}` (desugars to the algebraic effect `Exec-Shell`, staying sealed in `Host::sandbox`, trivially mockable via `handle`, and auto-quoting every `#{...}` splice against shell injection),
- **Explicit UTF-8 access layers**: raw bytes (`str-bytes`), Unicode scalar values (`str-scalars`), and full `no_std` UAX #29 grapheme clusters (`str-graphemes`).

```kk
name = "Kikko"
port = 8080

# Recursive `#{expr}` and custom-delimiter `#{= expr =}` / `#{== expr ==}` interpolation
banner = "Hello, #{name}. Port=#{port + 1}, tag=#{if port > 8000 { "hi-#{name}" } else { "lo" }}"
assert-eq (banner, "Hello, Kikko. Port=8081, tag=hi-Kikko")

custom-delim = "rec=#{= ({ x: 40 }).x + 2 =}, raw=#{== "a=}b" ==}"
assert-eq (custom-delim, "rec=42, raw=a=}b")

# Escape interpolation with `\#{...}`, plus `\xHH` and `\u{...}` escapes
literal = "raw \#{not-interpolated}"
assert-eq (literal, "raw #" + "{not-interpolated}")
assert-eq ("\x41\u{1F600}", "A😀")

# Raku-style indented raw heredoc (`Q:to/DELIM/` — use any delimiter word)
config-toml = Q:to/TOML/
    [server]
    host = "127.0.0.1"
      # Relative indentation beyond `TOML` is preserved.
    port = 8080
    template = "#{kept-verbatim}"
    TOML

expected-toml = "[server]\nhost = \"127.0.0.1\"\n  # Relative indentation beyond `TOML` is preserved.\nport = 8080\ntemplate = \"\#{kept-verbatim}\""
assert-eq (config-toml, expected-toml)

# Raku-style indented interpolated heredoc (`QQ:to/DELIM/` — dedented, quotes unescaped)
rendered-conf = QQ:to/CONF/
    [server]
    host = "#{name}"
      port = #{port + 1}
    CONF
assert-eq (rendered-conf, "[server]\nhost = \"Kikko\"\n  port = 8081")

# Raku balanced delimiters (`Q{...}`, `Q(...)`, `Q<...>`) and custom `Q{={...}=}`
balanced-raw = Q{ json { "host": "kikko" } and #{verbatim} }
assert-eq (balanced-raw, " json { \"host\": \"kikko\" } and \#{verbatim} ")
assert-eq (Q(nested (parens)), "nested (parens)")
assert-eq (Q<tag <inner>>, "tag <inner>")

custom-raw = Q{=={
quotes "work" and {={nested}=} stays raw, #{verbatim}
}==}
assert-eq (custom-raw, "quotes \"work\" and {={nested}=} stays raw, \#{verbatim}\n")

custom-interp = QQ{={
"#{name}": #{= ({ p: port }).p =}
}=}
assert-eq (custom-interp, "\"Kikko\": 8080\n")

# Capability-gated `Qx{...}` / `QQx{...}` shell effects (mockable cleanly via `handle`)
user-arg = "a'b; rm -rf /"
mocked-out = handle {
    a = Qx{ git rev-parse --short HEAD }
    b = QQx{ echo #{user-arg} }
    (a, b)
} {
    | Exec-Shell cmd -> resume ("ran:" + cmd)
}
assert-eq (mocked-out, ("ran: git rev-parse --short HEAD ", "ran: echo 'a'\\''b; rm -rf /' "))

# Explicit UTF-8 layers: bytes vs. Unicode scalars vs. UAX #29 graphemes
family = "👨‍👩‍👧‍👦"
flags = "🇺🇸🇫🇷"
accented = "e\u{0301}"

assert-eq (count (str-bytes "Hi"), 2)
assert-eq (count (str-scalars family), 7)    # 4 emoji + 3 ZWJ joiners
assert-eq (count (str-graphemes family), 1)  # 1 visual grapheme cluster
assert-eq (count (str-graphemes flags), 2)   # 2 regional-indicator flags
assert-eq (count (str-scalars accented), 2)
assert-eq (count (str-graphemes accented), 1)

# Handy string utilities
assert-eq (str-words "  foo\tbar\nbaz  ", ["foo", "bar", "baz"])
assert-eq (str-join (" | ", str-split ("a,b,c", ",")), "a | b | c")
```

---

## 4. Immutable Collections, `Bytes`, `F64Array`, and `select-map`

All built-in collections are immutable value types with structural equality
(`==`), copy-on-write sharing, and static last-use **Vaporization** (in-place
reuse when the previous binding is dead).

```kk
# Tuples (fixed-arity, heterogeneous)
pair = ("kikko", 2026)
(lang, year) = pair
assert-eq (lang, "kikko")
assert-eq (year, 2026)

# Lists (immutable, O(1) tail slicing on `[head, ..tail]` traversal)
nums = range (1, 6)
evens-doubled = map (n -> n * 2, filter (is-even, nums))
assert-eq (evens-doubled, [4, 8])
assert-eq (sum nums, 15)
assert-eq (zip (take (2, nums), drop (3, nums)), [(1, 4), (2, 5)])
assert-eq (interpose (0, [1, 2, 3]), [1, 0, 2, 0, 3])

# Persistent ordered Maps and Sets
m = map-from [("host", "localhost"), ("port", "8080")]
m2 = map-assoc (m, "tls", "true")
assert-eq (map-get (m, "tls"), None)            # original `m` is untouched
assert-eq (map-get (m2, "tls"), Some "true")

s1 = set-from [1, 2, 3]
s2 = set-from [3, 4, 5]
assert-eq (set-to-list (set-union (s1, s2)), [1, 2, 3, 4, 5])
assert-eq (set-to-list (set-intersect (s1, s2)), [3])

# Data-driven boundary selector (`select-map`, inspired by Clojure 1.13)
schema = {
    required: ["host", "db"],
    defaults: map-from [("port", "5432"), ("tls", "true")],
}
incoming = map-from [("host", "db.local"), ("extra", "ignored")]
sel = select-map (schema, incoming)
assert-eq (map-get (sel.selected, "host"), Some "db.local")
assert-eq (map-get (sel.selected, "port"), Some "5432")
assert-eq (sel.missing, ["db"])
assert-eq (map-keys sel.excess, ["extra"])

# Immutable binary `Bytes` (big-endian framing, hex, XOR, UTF-8)
frame = bytes-write-u32-be 0x12345678 + bytes-from-str "hi"
assert-eq (bytes-read-u32-be (frame, 0), Some 0x12345678)
assert-eq (bytes-to-str (bytes-slice (frame, 4, 6)), Ok "hi")
assert-eq (bytes-to-hex (bytes-from-list [0xde, 0xad]), "dead")

# Dense contiguous `F64Array` for numerical kernels
v1: F64Array = f64-from-list [1.0, 2.0, 3.0]
v2 = f64-scale (2.0, v1)
assert-eq (f64-dot (v1, v2), 28.0)
assert-eq (f64-sum (f64-add (v1, v2)), 18.0)
```

---

## 5. Open Structural Records, Polymorphic Extension & Punning

Records are open structural maps with zero boilerplate declarations. You can
both override existing fields and attach brand-new fields (`{ ..cfg, k: v }`)
polymorphically, preserving all untouched fields through pipelines.

```kk
# Record literals, field punning (`{ host, port }`), and dot access
host = "kikko.local"
port = 80
base = { host, port, workers: 4 }
assert-eq (base.host, "kikko.local")

# Polymorphic record pipeline stages: override `port`, add `tls` / `metrics` / `firewall`
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-metrics = cfg -> { ..cfg, metrics: "/metrics" }
with-firewall = cfg -> { ..cfg, firewall: if cfg.tls { [cfg.port] } else { [80] } }

final-cfg = base |> with-tls |> with-metrics |> with-firewall

# Untouched fields (`host`, `workers`) survive all three polymorphic stages.
assert-eq (final-cfg.host, "kikko.local")
assert-eq (final-cfg.workers, 4)
assert-eq (final-cfg.port, 443)
assert-eq (final-cfg.firewall, [443])

# Field-type shadowing also works cleanly
retype-port = r -> { ..r, port: to-string r.port }
assert-eq ((retype-port base).port, "80")

# Record <-> Map bridges (for homogeneous records in HM)
env-rec = { host: "db.local", user: "admin" }
assert-eq (record-keys env-rec, ["host", "user"])
assert-eq (record-has (env-rec, "host"), True)
assert-eq (map-get (record-to-map env-rec, "user"), Some "admin")
```

In HM mode (`--types=hm`), calling `record-to-map` on a heterogeneous record is
caught statically (in `--types=union`, it infers `Map String (Int | String)`):

```kk,compile_fail
record-to-map { host: "localhost", port: 5432 }
```

---

## 6. Functions, Pipelines (`|>`), Recursion & Optional Type Annotations

Type annotations are **100% optional** — the compiler infers full polymorphic
types, record rows, and effect rows automatically. Add annotations whenever you
want self-documenting signatures or stricter API boundaries.

```kk
# Single-argument and tuple-argument lambdas
double = x -> x * 2
add = (a, b) -> a + b

# Multi-statement blocks evaluate to their final expression
clamp-double = n -> {
    clamped = clamp (n, 0, 50)
    double clamped
}

# Data-first pipelines with `|>`
piped = 15 |> clamp-double |> inc
assert-eq (piped, 31)

# Tail-recursive functions run in constant stack space (TCO)
fact: (Int -> Int) = n -> {
    go = (k, acc) -> if k <= 1 { acc } else { go (k - 1, acc * k) }
    go (n, 1)
}
assert-eq (fact 6, 720)

# Optional inline annotations: primitives, generics, open records, higher-order, effects
swap-pair = (x: a, y: b) -> (y, x): (b, a)
greet = (user: { name: String, .. }) -> "Hi, #{user.name}"
apply-twice = (f: (Int -> Int), n: Int) -> f (f n)
safe-run = (f: (() -> Int / Condition)) -> with-default (0, f)

assert-eq (swap-pair (1, "a"), ("a", 1))
assert-eq (greet { name: "Ada", role: "admin" }, "Hi, Ada")
assert-eq (apply-twice (double, 3), 12)
assert-eq (safe-run (() -> head []), 0)
```

---

## 7. Pattern Matching, Guards, Nominal Labels & `type` ADTs

KikkoScript offers both **open nominal labels** (zero-boilerplate tags like
`Some`, `None`, `Ok`, `Err`, `Point (x, y)`) and **closed algebraic data types**
(`type`) checked for exhaustiveness and unreachable arms via Maranget's
decision-matrix algorithm.

```kk
# Closed recursive ADT
type Expr =
    | Num Int
    | Add (Expr, Expr)
    | Mul (Expr, Expr)

eval-expr = e -> match e {
    | Num n       -> n
    | Add (a, b)  -> eval-expr a + eval-expr b
    | Mul (a, b)  -> eval-expr a * eval-expr b
}

assert-eq (eval-expr (Mul (Num 6, Add (Num 3, Num 4))), 42)

# Pattern guards (`| pat if cond -> ...`), record destructuring, and list patterns
classify = item -> match item {
    | { score: s } if s >= 90 -> "gold"
    | { score: s } if s >= 70 -> "silver"
    | _                       -> "bronze"
}
assert-eq (classify { score: 95, id: 1 }, "gold")
assert-eq (classify { score: 72, id: 2 }, "silver")

# Open nominal labels work anywhere without pre-declaration
describe-opt = opt -> match opt {
    | Some n if n > 0 -> "positive:#{n}"
    | Some n          -> "non-positive:#{n}"
    | None            -> "empty"
}
assert-eq (describe-opt (Some 7), "positive:7")
assert-eq (describe-opt None, "empty")
```

Missing an ADT constructor (or relying on a guarded catch-all alone) is a
compile-time exhaustiveness error:

```kk,compile_fail
type Color =
    | Red
    | Green
    | Blue

name-of = c -> match c {
    | Red   -> "red"
    | Green -> "green"
}
name-of Red
```

---

## 8. Modules (`mod` / `use`) and Open Protocols (`protocol` / `extend` / `seal-protocol`)

### Modules (`mod` and `use`)

`mod { ... }` creates a first-class lexical namespace (which compiles to a
record of its top-level bindings, types, effects, protocols, and macros). In a
multi-file package, every sibling `.kk` file under `src/` is automatically a
module you can import with `use`.

### Open Protocols (`protocol`, `extend`, `seal-protocol`)

Inspired by Clojure protocols, `protocol` solves the Expression Problem:
any module can extend *existing* types (primitives, lists, records, ADTs, open
nominal labels, or a wildcard `Any` fallback) with *new* protocols without
modifying the original type definition. Call `seal-protocol` after bootstrap to
lock a protocol against post-init monkey-patching (raising a recoverable
`Protocol-Sealed` condition on any later `extend`).

```kk
# Inline module exporting both a protocol and default implementations
fmt-mod = mod {
    protocol Describe = {
        describe: a -> String
    }

    extend Int with Describe {
        describe = n -> "Int(#{n})"
    }

    extend String with Describe {
        describe = s -> "Str(#{s})"
    }
}

# Selective import from a module
use fmt-mod.{Describe, describe}

# Extend a brand-new recursive ADT with the imported protocol
type Tree a =
    | Leaf a
    | Branch [Tree a]

extend Tree with Describe {
    describe = node -> match node {
        | Leaf v      -> "Leaf(#{v})"
        | Branch kids -> "Branch[" + str-join (", ", map (describe, kids)) + "]"
    }
}

assert-eq (describe 42, "Int(42)")
assert-eq (describe "kikko", "Str(kikko)")
assert-eq (describe (Branch [Leaf 1, Branch [Leaf 2, Leaf 3]]), "Branch[Leaf(1), Branch[Leaf(2), Leaf(3)]]")

# Missing protocol implementations raise a recoverable `Protocol-Not-Implemented` condition.
# Bare decimal `3.5` defaults to exact `Rat`; scientific `3.5e0` is `Float`.
recovered-rat = handle (describe 3.5) {
    | Protocol-Not-Implemented { protocol: p, method: m, tag: t } ->
        resume "#{p}.#{m}:#{t}"
}
assert-eq (recovered-rat, "Describe.describe:Rat")

recovered-float = handle (describe 3.5e0) {
    | Protocol-Not-Implemented { protocol: p, method: m, tag: t } ->
        resume "#{p}.#{m}:#{t}"
}
assert-eq (recovered-float, "Describe.describe:Float")

# Seal a protocol after initialization to forbid runtime monkey-patching
protocol Tag-Of = {
    tag-of: a -> String
}
extend Int with Tag-Of {
    tag-of = _ -> "int"
}
extend Any with Tag-Of {
    tag-of = _ -> "other"
}
seal-protocol Tag-Of

assert-eq (tag-of 7, "int")
assert-eq (tag-of "hi", "other")

sealed-msg = handle {
    extend Bool with Tag-Of {
        tag-of = _ -> "bool"
    }
    "unexpected"
} {
    | Protocol-Sealed { protocol: p } -> "sealed:#{p}"
}
assert-eq (sealed-msg, "sealed:Tag-Of")
```

---

## 9. Hygienic Token-Tree Macros (`macro` & `quote`)

KikkoScript's compiler runs `lex -> read -> expand -> parse -> typecheck`.
Macros run as pure compile-time KikkoScript functions over token trees
*before* parsing and type-checking, with `quote { ... }`, `$var` unquoting,
`..$list` splicing, and **automatic hygiene** so macro-local variables never
capture caller variables.

```kk
# Hygienic macro: `tmp` inside `quote` never collides with the caller's `tmp`.
macro add-ten-via-tmp = [expr] -> quote {
    tmp = $expr
    tmp + 10
}

# Token splicing with `..$args`
macro call-with = [fn-tok, ..args] -> quote {
    $fn-tok ..$args
}

tmp = 32
assert-eq ((add-ten-via-tmp tmp), 42)
assert-eq (tmp, 32)
assert-eq ((call-with inc 41), 42)
```

---

## 10. Single-Stack Segmented Continuations & Algebraic Effects (`effect`, `handle`, `resume`)

KikkoScript implements **delimited algebraic effects** over single-stack
segmented continuation frames (`vm/fiber/`):

1. `effect Name` creates a **generative** nominal effect token (two modules
   defining `effect Read` get completely isolated IDs).
2. Performing `Name payload` suspends execution up to the nearest enclosing
   `handle` matching `Name`.
3. Inside the handler arm, `resume value` continues the suspended computation
   at the exact point where `Name` was invoked, returning `value` as the
   result of the effect call. Omitting `resume` aborts cleanly (running any
   inner `defer`s LIFO).

```kk
# 1. Dependency injection / capability mocking via effects
effect Ask-Config

build-url = () -> {
    host = Ask-Config "host"
    port = Ask-Config "port"
    "https://#{host}:#{port}"
}

url = handle (build-url ()) {
    | Ask-Config "host" -> resume "api.kikko.dev"
    | Ask-Config "port" -> resume "443"
    | Ask-Config _      -> resume "unknown"
}
assert-eq (url, "https://api.kikko.dev:443")

# 2. Generative isolation: `m1.Read` and `m2.Read` never collide.
m1 = mod {
    effect Read
    get = () -> Read ()
}
m2 = mod {
    effect Read
    get = () -> Read ()
}

sum-both = handle {
    handle (m1.get () + m2.get ()) {
        | m1.Read () -> resume 10
    }
} {
    | m2.Read () -> resume 32
}
assert-eq (sum-both, 42)

# 3. Pure zero-`mut` stateful computation via prelude's `run-state`
#    (implemented in 8 lines of pure KikkoScript using `handle` + `resume`).
(total, final-state) = run-state (10, () -> {
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
})
assert-eq (total, 40)
assert-eq (final-state, 31)

# 4. Build your own lazy generator/collector in 6 lines with `effect Yield`.
effect Yield

emit-range = (lo, hi) -> when (lo < hi) {
    Yield lo
    emit-range (lo + 1, hi)
}

collect-yields = thunk -> {
    mut items = []
    handle (thunk ()) {
        | Yield v -> {
            items := [..items, v]
            resume ()
        }
    }
    items
}

assert-eq (collect-yields (() -> emit-range (1, 5)), [1, 2, 3, 4])
```

---

## 11. Common Lisp-Style Conditions, Restarts & LIFO `defer` Cleanups

Exceptions destroy the call stack before the caller ever sees the error.
KikkoScript instead pairs **Common Lisp conditions & restarts** with algebraic
effects:

- Low-level code exposes named recovery strategies with `restart (...) { | name arg -> ... }`
  and signals problems with `raise (...)` (serious) or `warn (...)` (advisory).
- High-level callers decide *policy* via `handle`: call `invoke-restart ("name", val)`
  to recover in place without unwinding the entire workflow, `resume val` to
  continue, `decline ()` to delegate to an outer handler, or return a fallback value.
- `defer expr` guarantees **LIFO cleanup** on normal return, aborting `handle`
  arms, `invoke-restart`, and runtime errors.

```kk
# Low-level parser offers two recovery restarts: `use-value` and `skip`
parse-port = raw -> restart (match parse-int raw {
    | Ok n  -> n
    | Err _ -> raise (Invalid-Port { raw: raw })
}) {
    | use-value fallback -> fallback
    | skip _             -> -1
}

# Caller 1: recover bad entries with a default port while keeping the list intact
ports-defaulted = handle (map (parse-port, ["80", "oops", "443"])) {
    | Invalid-Port _ -> if has-restart "use-value" {
        invoke-restart ("use-value", 8080)
    } else {
        decline ()
    }
}
assert-eq (ports-defaulted, [80, 8080, 443])

# Caller 2: choose the `skip` restart instead, then filter out skipped entries
ports-skipped = filter (
    p -> p >= 0,
    handle (map (parse-port, ["80", "oops", "443"])) {
        | Invalid-Port _ -> invoke-restart "skip"
    },
)
assert-eq (ports-skipped, [80, 443])

# Built-in prelude condition combinators (`with-default`, `try-condition`, `collect-warnings`)
assert-eq (with-default (99, () -> head []), 99)
assert-eq (is-err (try-condition (() -> unwrap None)), True)

(val, warnings) = collect-warnings (() -> {
    warn (Deprecated "old-flag-a")
    warn (Deprecated "old-flag-b")
    123
})
assert-eq (val, 123)
assert-eq (count warnings, 2)

# LIFO `defer` cleanups run on normal return, aborted handlers, and restarts.
mut log = []

work = () -> {
    defer (log := [..log, "close-db"])
    defer (log := [..log, "close-tx"])
    log := [..log, "query"]
    "done"
}
assert-eq (work (), "done")
assert-eq (log, ["query", "close-tx", "close-db"])

# Aborting a handler arm still unwinds inner `defer`s in LIFO order.
mut abort-log = []
caught = handle {
    defer (abort-log := [..abort-log, "outer-defer"])
    inner = () -> {
        defer (abort-log := [..abort-log, "inner-defer"])
        raise (Stop-Now "halted")
        abort-log := [..abort-log, "unreachable"]
        "unreachable"
    }
    inner ()
} {
    | Stop-Now msg -> msg
}
assert-eq (caught, "halted")
assert-eq (abort-log, ["inner-defer", "outer-defer"])
```

---

## 12. Structured Concurrency (Zero New VM Opcodes)

KikkoScript's Trio-style structured concurrency (`scope`, `fork`, `await`,
`yield`, `cancel-task`, `race`, bounded `make-queue`) lives **100% in pure
KikkoScript** inside `std.concurrency` (imported lazily on demand via
`use std.concurrency.{..}` so non-concurrent scripts stay lean), powered by
segmented continuations, real parked waiter signals (zero busy-polling), and
LIFO `defer` cleanup:

- **Nursery lifetime guarantee**: no forked task can ever outlive its `scope`.
- **Heterogeneous typed tasks**: sibling tasks inside the same `scope` can return completely different types.
- **Structured cancellation**: if any task raises an unhandled condition (or loses a `race`), all sibling tasks are cooperatively cancelled and their `defer` cleanups fire in LIFO order.
- **Real deadlock detection**: mutual `await` or empty-queue cycles raise `Scope-Deadlock` cleanly after tearing down `defer`s.

```kk
use std.concurrency.{..}

# 1. Heterogeneous typed `fork` / `await` + deterministic `yield` interleaving
mut steps = []
(n, msg) = scope (s -> {
    t-num = fork (s, () -> {
        steps := [..steps, "A1"]
        yield s
        steps := [..steps, "A2"]
        40 + 2
    })
    t-str = fork (s, () -> {
        steps := [..steps, "B1"]
        yield s
        steps := [..steps, "B2"]
        "ready"
    })
    (await (s, t-num), await (s, t-str))
})
assert-eq ((n, msg), (42, "ready"))
assert-eq (steps, ["A1", "B1", "A2", "B2"])

# 2. Nursery lifetime guarantee: child finishes before `scope` exits even without `await`.
mut bg-finished = False
scope-val = scope (s -> {
    _ = fork (s, () -> {
        yield s
        bg-finished := True
        ()
    })
    "parent-returned"
})
assert-eq (scope-val, "parent-returned")
assert-eq (bg-finished, True)

# 3. `race`: faster branch wins; slower branch is cancelled and runs its `defer`s LIFO.
mut loser-log = []
winner = race (
    s -> {
        defer (loser-log := [..loser-log, "slow-1"])
        defer (loser-log := [..loser-log, "slow-2"])
        yield s
        yield s
        yield s
        loser-log := [..loser-log, "unreachable"]
        "slow"
    },
    s -> {
        yield s
        "fast"
    },
)
assert-eq (winner, "fast")
assert-eq (loser-log, ["slow-2", "slow-1"])

# 4. Bounded backpressure queue (`make-queue (s, capacity)`)
received = scope (s -> {
    q = make-queue (s, 2)
    _ = fork (s, () -> {
        q.send 10
        q.send 20
        q.send 30
        q.close ()
    })
    reader = fork (s, () -> {
        drain = acc -> match q.recv () {
            | Some item -> drain [..acc, item]
            | None      -> acc
        }
        drain []
    })
    await (s, reader)
})
assert-eq (received, [10, 20, 30])

# 5. Real deadlock detection (zero busy-polling)
deadlocked = handle (scope (s -> {
    q = make-queue (s, 1)
    _ = q.recv ()
    False
})) {
    | Scope-Deadlock _ -> True
}
assert-eq (deadlocked, True)
```

> **Multi-core CPU fan-out from Rust**: `scope` gives deterministic single-fiber
> cooperative concurrency inside KikkoScript. For true multi-core parallel CPU
> fan-out over pure KikkoScript closures, the Rust host provides bounded
> `Host::par_call(&callable, inputs)` (see Section 14).

---

## 13. Three Static Type-Checker Modes: HM, Hybrid A (`--types=union`), and Hybrid B (`--types=hybrid`)

KikkoScript ships **three** static type-checker configurations over the exact same IR:

- `kk check --types=hm` (default): **Hindley-Milner + Leijen Scoped Labels + Koka Effect Rows**. Guarantees principal types and rejects accidental branch mismatches immediately.
- `kk check --types=union [--strict-exports]` (**Hybrid A**): **Polar Algebraic Subtyping (`Simple-Sub`) + polar `RecordOverlay` + occurrence typing**. Infers commutative, idempotent set-theoretic unions (`A | B`), heterogeneous lists/maps, and flow-sensitive type narrowing (`is-int`, `is-string`, `is-list`, ...). Pass `--strict-exports` to require explicit annotations on exported unions.
- `kk check --types=hybrid` (**Hybrid B — Dotty-style**): **Strict HM inference by default** (so accidental unannotated mismatches fail immediately) **plus explicit opt-in `(A | B)` union annotations**, bidirectional container checking, and exhaustive `if` / `match` occurrence typing.

```kk,union
# Hybrid A (`--types=union`): inferred unions, heterogeneous collections, and occurrence typing
pick = flag -> if flag { 42 } else { "fallback" }

mixed-list = [1, "two", True]
mixed-map = record-to-map { host: "kikko.local", port: 8080 }

# Narrow an `Int | String` union safely with `is-int` / `is-string`
to-len = x -> if is-int x {
    x + 1
} else if is-string x {
    str-len x
} else {
    0
}

assert-eq (to-len (pick True), 43)
assert-eq (to-len (pick False), 8)
assert-eq (count mixed-list, 3)
assert-eq (map-has (mixed-map, "port"), True)
```

```kk,hybrid
# Hybrid B (`--types=hybrid`): Dotty-style explicit opt-in unions + exhaustive match narrowing
type Tag-Input = String | [String]

normalize-tags = (raw: Tag-Input) -> match raw {
    | s if is-string s -> [str-lower (str-trim s)]
    | ts if is-list ts -> map (t -> str-lower (str-trim t), ts)
}

assert-eq (normalize-tags "  Kikko ", ["kikko"])
assert-eq (normalize-tags [" Nix ", "Rust"], ["nix", "rust"])
```

Even in `--types=union` and `--types=hybrid`, using an un-narrowed `Int | String`
where only numbers are allowed is **soundly rejected** at compile time (with
dual-span provenance showing where `String` originated):

```kk,union,compile_fail
pick = flag -> if flag { 42 } else { "oops" }
(pick False) + 1
```

---

## 14. Embedding KikkoScript in Rust (`Host` API) & CLI Cheat Sheet

### Inline Rust Functions, `HostModule`, Static FFI Typing & `#[derive(Inject)]`

Every `with_fn` and `HostModule` entry registers its exact KikkoScript type via
`Inject::ty()`, so calling a Rust host function with the wrong argument type or
accessing a nonexistent module field fails at **compile time** (`HostError::Syntax`),
before the VM ever runs.

```rust
use kikkoscript::{Host, HostModule, Inject};

#[derive(Debug, PartialEq, Inject)]
struct UserRecord {
    user_name: String, // automatically kebab-cased to `user-name` in KikkoScript
    login_count: i64,  // automatically kebab-cased to `login-count`
}

let metrics = HostModule::new("metrics")
    .with_fn("inc", |(name, n): (String, i64)| Ok((name, n + 1)))
    .with_value("version", 3_i64);

let mut host = Host::sandbox(200_000) // step budget + memory/frame guardrails
    .with_fn("slugify", |s: String| Ok(s.to_lowercase()))
    .with_module(metrics);

let slug: String = host.eval_str_as(r#"slugify "HELLO""#)?;
let pair: (String, i64) = host.eval_str_as(r#"metrics.inc ("hits", metrics.version)"#)?;
let user: UserRecord = host.eval_str_as(r#"{ user-name: "ada", login-count: 7 }"#)?;
```

### Typed Effects (`#[derive(Effect)]`), Async Execution, Replay & `par_call`

```rust
use kikkoscript::{Data, Effect, Host, ResumeSignal, Source};

#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Fetch-Pkg")]
struct FetchPkg {
    pkg_name: String,
    max_retries: i64,
}

// 1. Sandboxed typed effect handling + deterministic effect recording
let mut host = Host::sandbox(100_000)
    .with_seed(42)
    .on_effect::<FetchPkg, String, _>(|req| {
        Ok(format!("nix://{}?retries={}", req.pkg_name, req.max_retries))
    });

let script = r#"
effect Fetch-Pkg
Fetch-Pkg { pkg-name: "kikko-core", max-retries: 2 }
"#;
let (url, trace) = host.eval_str_recorded(script)?;

// Replay deterministically offline without invoking live handlers.
let replayed = Host::sandbox(100_000).replay_str(script, &trace)?;
assert_eq!(url, replayed);

// 2. Runtime-agnostic async effects (works with Tokio, smol, futures, or bare poll)
let closure = host.compile_source(Source::source("effect Fetch\nFetch \"https://example.com\""))?;
let _res = host.run_closure_async(closure, |_eff| async move {
    // Handle `eff` asynchronously; returning `Err` or `None` drains inner `defer`s LIFO.
    Some(Ok(ResumeSignal::Value(Data::string("200 OK"))))
}).await;

// 3. Multi-core CPU fan-out across a bounded worker pool
let upper = host.eval_str("str-upper")?;
let outputs: Vec<String> = host.par_call(&upper, vec!["a".into(), "b".into(), "c".into()])?;
```

### `kk` CLI Cheat Sheet

| Command | Purpose |
|---|---|
| `kk new <dir>` | Scaffold a new Umibudo package (`Umibudo.toml` + `src/main.kk`) |
| `kk run [PATH]` | Compile and run a `.kk` file or package |
| `kk check [--types=hm\|union\|hybrid] [--strict-exports] [--json] [PATH]` | Statically type-check (human or AI-friendly JSON diagnostics) |
| `kk test [PATH]` | Run `.kk` tests, `##` doc-comment doctests, or Markdown `.md` doctests |
| `kk fmt [--check] [PATH]` | Canonical source formatter |
| `kk repl` | Interactive `Session` REPL with `:type` and live condition/restart debugger |
