# Learn KikkoScript in Y Minutes

KikkoScript (`.kk`) is an embeddable, immutable-by-default functional language
written in `#![forbid(unsafe_code)]`, `#![no_std] + alloc` Rust with zero
external runtime dependencies. It pairs an **ML** core (type inference, pattern
matching, curried pipelines, algebraic data types) with **Clojure** open
immutable data, **Raku** exact rationals and grammars, **Scala 3 (Dotty)**
opt-in unions, **Nickel** boundary contracts, **Common Lisp** conditions &
restarts, **Koka** algebraic effects, and **Trio**-style structured concurrency.

Every ```` ```kk ```` block below is executed as a live doctest:

```bash
kk test docs/learn-kikkoscript-in-y-minutes.md
```

---

## 1. Comments, Numbers, Booleans & Strings

```kk
; Line comments start with `;` (trailing) or `;;` (standalone).
; Doc-comments start with `;;;` (declaration) or `;;;;` (file/module header).
; Values and record keys use `kebab-case`; types, labels, and effects use `Title-Kebab`.

; Numbers: 64-bit `Int`, IEEE-754 `Float`, and Raku-inspired exact `Rat`.
; Decimal literals (`0.1`) default to exact `Rat` and unify with `Float` APIs.
assert-eq (40 + 2) 42
assert-eq (0.1 + 0.2) 0.3
assert-eq (round (sqrt 81.0)) 9

; `/` on `Int` is truncating integer division (`0`) so `/` stays unambiguous in
; infix math. Use `rat n d` or decimal `Rat` for exact rational division:
assert-eq (1 / 3 + 1 / 6) 0
assert-eq (rat 1 3 + rat 1 6) 0.5
assert-eq (1.0 / 3.0 + 1.0 / 6.0) 0.5

; Booleans and built-in short-circuiting infix `and` / `or`
assert-eq (False and (1 / 0 == 0)) False
assert-eq (True or (1 / 0 == 0)) True

; Strings: `"..."` supports recursive `#{expr}` / `#{= expr =}` interpolation,
; plus `\xHH` and `\u{...}` escapes.
; Raku-style `'...'` is verbatim (zero interpolation; only `\'` and `\\` escape).
host = 'kikko'
port = 8080
assert-eq "#{host}:#{port + 1}" 'kikko:8081'
assert-eq "v=#{= ({ n: 40 }).n + 2 =}" 'v=42'
assert-eq 'don\'t interpolate #{host} or \n' "don't interpolate \#{host} or \\n"

; Raku-style quoting: indented raw `q:to/DELIM/` and interpolated `qq:to/DELIM/`
; strip the closing delimiter's leading indentation.
conf = qq:to/CONF/
    host = "#{host}"
      port = #{port}
    CONF
assert-eq conf "host = \"kikko\"\n  port = 8080"

; Balanced `q{...}` / `q(...)` / `q<...>` and arbitrary `q{={...}=}` delimiters
; work uniformly across `q`, `qq`, `qx`, `qqx`, and `rx`.
assert-eq q{={ "raw" {nested} #{verbatim} }=} " \"raw\" {nested} \#{verbatim} "

; Explicit UTF-8 layers (no ambiguous `.len()`): bytes, scalars, UAX #29 graphemes.
family = "👨‍👩‍👧‍👦"
assert-eq (count (str-scalars family), count (str-graphemes family)) (7, 1)
```

---

## 2. Bindings, Immutability, Control Flow & Blocks

Everything is an expression. Bindings are immutable by default (no `let`
keyword), and local mutation must be opt-in with `mut` and `:=`.

```kk
; Immutable binding (shadowing creates a new lexical binding)
greeting = 'hello'
greeting = "#{greeting}, world"
assert-eq greeting 'hello, world'

; Explicit local mutability (`mut` + `:=`), including destructuring swaps
mut retries = 0
retries := retries + 1
mut (lo, hi) = (10, 20)
(lo, hi) := (hi, lo)
assert-eq (retries, lo, hi) (1, 20, 10)

; ML-style `if ... then ... else ...` plus prelude helpers (`when`, `unless`, `if-not`)
label = if retries > 0 then 'retried' else 'first-try'
assert-eq label 'retried'
assert-eq (if-not (retries == 0) 'has-retries' 'none') 'has-retries'

; Blocks `{ ... }` evaluate statements sequentially and return the final expression
total = {
    base = 10
    bonus = base * 3
    base + bonus + 2
}
assert-eq total 42
```

Mutating an immutable binding fails at compile time:

```kk,compile_fail
x = 1
x := 2
```

---

## 3. Functions, Type Annotations, ML Currying & Pure `|>` Pipelines

KikkoScript follows **ML-style currying** (`a b -> body`) with **data-last**
argument order, so partial application feeds pure `|>` pipelines
(`x |> f` === `f x`) with zero placeholder clutter.

Type annotations are **always optional** — the compiler infers full types and
side effects automatically — but writing them on public helpers turns a
signature into compiler-checked documentation. Annotated function arrows are
**pure by default**, and effectful functions declare what they can do with `can`:

- `A -> B` — takes `A`, returns `B`, and is **strictly pure** (zero effects).
- `A -> B can Eff` — takes `A`, returns `B`, and may perform `Eff`.
- `A -> B can (Eff-A, raise Err-B, ..e)` — performs `Eff-A`, may raise `Err-B`, plus any caller effects `e`.

```kk
; Identical functions without vs. with explicit type annotations.
; `.active` and `.name` are field-accessor sections (shorthand for `u -> u.active`).
; Unannotated (inferred automatically):
add = a b -> a + b
active-names = users -> users |> filter .active |> map .name

; Annotated (identical implementation, now self-documenting and compiler-enforced):
; `{ active: Bool, name: String, .. }` accepts any record with at least those two fields.
; No `can` clause means strictly pure by default.
add-int: Int -> Int -> Int = a b -> a + b
active-names-typed: [{ active: Bool, name: String, .. }] -> [String] =
    users -> users |> filter .active |> map .name

add-ten = add 10
assert-eq (add-ten 32, add-int 10 32) (42, 42)
assert-eq (active-names [{ name: 'Ada', active: True }, { name: 'Bob', active: False }]) ['Ada']
assert-eq (active-names-typed [{ name: 'Ada', active: True, role: 'admin' }]) ['Ada']

; Multi-parameter currying & partial application
linear = m b x -> b + m * x
scale-ten = linear 10 0
assert-eq (scale-ten 4) 40

; Pure curried data-last `|>` pipelines (`x |> f` === `f x`)
score = range 1 7
    |> filter is-even
    |> map scale-ten
    |> take 2
    |> reduce (acc n -> acc + n) 0
assert-eq score 60

slug = '  Hello World  '
    |> str-trim
    |> str-lower
    |> str-split ' '
    |> str-join '-'
assert-eq slug 'hello-world'

; `do { ... }` is concise sugar for a zero-argument thunk `() -> { ... }`
lazy-answer = do { 6 * 7 }
assert-eq (lazy-answer ()) 42
```

---

## 4. Lists, Tuples, Open Records (`..rest`), Maps & Sets

KikkoScript gives each data shape its own type: ordered lists (`[1, 2, 3]`),
fixed-size tuples (`(1, 'a')`), open records with named fields
(`{ host: 'db', port: 5432 }`), key-value maps (`Map`), and unique sets (`Set`).
Every collection is immutable — updating one returns a new value and never
silently mutates someone else's copy. When the compiler proves nobody else will
read the old copy again, it automatically reuses the memory in place, so
immutable code stays fast without extra copies.

```kk
; Lists (O(1) slices) and tuples
[first-item, ..tail-items] = [10, 20, 30]
assert-eq (first-item, tail-items, nth 1 tail-items) (10, [20, 30], 30)

; Open structural records (no struct declaration required).
; `{ ..r, k: v }` extends or overrides fields polymorphically (Leijen Scoped Labels).
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-fw = cfg -> { ..cfg, open: if cfg.tls then [cfg.port] else [80] }

host = 'kikko.local'
prod = { host, port: 80, workers: 4 } |> with-tls |> with-fw
assert-eq (prod.host, prod.workers, prod.open) ('kikko.local', 4, [443])

; Row-polymorphic record rest-capture (`{ field, ..rest }`) & whole-pattern `@` aliases:
; `strip-secret` strips `secret` statically via Rémy lacks constraints; `whole @ { ... }`
; binds both the full value and its destructured fields in one step.
strip-secret = { secret, ..rest } -> rest
redact = { secret, ..rest } -> { ..rest, secret: 'REDACTED' }
cfg @ { host: h, ..without-host } = { host: 'db.local', port: 5432, tls: True }

public-cfg = strip-secret { secret: 'tok-99', host: 'db.local', port: 5432 }
redacted = redact { secret: 12345, host: 'api.local' }
assert-eq (public-cfg.host, public-cfg.port, record-keys public-cfg) ('db.local', 5432, ['host', 'port'])
assert-eq (redacted.secret, redacted.host) ('REDACTED', 'api.local')
assert-eq (cfg.host, h, without-host.port) ('db.local', 'db.local', 5432)

; Persistent ordered `Map` and `Set`, plus data-driven `select-map`
schema = {
    required: ['host', 'db'],
    defaults: map-from [('port', '5432')],
}
sel = map-from [('host', 'db.local'), ('extra', 'ignored')]
    |> select-map schema
assert-eq (sel.selected |> map-get 'port' |> unwrap-or '') '5432'
assert-eq sel.missing ['db']
assert-eq (map-keys sel.excess) ['extra']

; Record <-> Map bridge (statically requires homogeneous values unless union-typed)
env-map = record-to-map { host: 'db.local', user: 'admin' }
assert-eq (map-get 'user' env-map) (Some 'admin')
```

Because `{ secret, ..rest }` records statically that `rest` no longer has a
`secret` field, accidentally trying to read `.secret` from the returned record
is caught at compile time instead of crashing at runtime (to keep the field
under a safe value, return `{ ..rest, secret: 'REDACTED' }` as shown above):

```kk,compile_fail
strip-secret = { secret, ..rest } -> rest
public-cfg = strip-secret { secret: 'tok', host: 'db.local' }
; Compile error: `public-cfg` has type `{ host: String }` and is missing field `secret`
public-cfg.secret
```

Similarly, a `Map String v` requires all values to share one type `v`. Calling
`record-to-map` on a record mixing `String` and `Int` fails at compile time
unless you opt into an explicit union value type like `Map String (Int | String)`
(covered in Section 6):

```kk,compile_fail
; Compile error: `host` is `String` while `port` is `Int`, so `Map String v` cannot unify `v`
bad-map = record-to-map { host: 'localhost', port: 5432 }
bad-map
```

---

## 5. Pattern Matching, Closed ADTs, Modules & Static Traits

Like OCaml and Rust, KikkoScript requires every data constructor to belong to a
declared **closed algebraic data type** (`type`, checked exhaustively via
Maranget's algorithm), eliminating typo bugs statically. Standard ADTs (`Option`,
`Result`, `Tcp-Read`, `Token-Tree`, `Parse-Node`, `Span-Node`) are declared in
`prelude.kk`. Polymorphism uses either explicit records of functions or
lexically scoped **static single-parameter traits** (`trait` / `impl`,
elaborated at compile time into immutable dictionaries — zero runtime dispatch
tables):

```kk
; Closed recursive ADT + exhaustive `match`
type Expr =
    | Num Int
    | Add (Expr, Expr)
    | Mul (Expr, Expr)

eval = e -> match e {
    | Num n      -> n
    | Add (a, b) -> eval a + eval b
    | Mul (a, b) -> eval a * eval b
}
assert-eq (eval (Mul (Num 6, Add (Num 3, Num 4)))) 42

; Modules (`mod` / `use`) and static single-parameter traits (`trait` / `impl`)
fmt = mod {
    trait Show a { show: a -> String }
    impl Show for Int { show = n -> "Int(#{n})" }
    impl Show for String { show = s -> "Str(#{s})" }
}
use fmt.{ Show, show }

impl Show for [a] where Show a {
    show = xs -> "[" + str-join ', ' (map show xs) + "]"
}

; Explicit constrained signatures (`Show a => ...`) are optional
shout: (Show a => a -> String) = x -> str-upper (show x)
assert-eq (shout [1, 2]) '[INT(1), INT(2)]'

; Or pass a plain record-of-functions dictionary explicitly (zero trait machinery)
wrap-with = dict x -> "<#{dict.render x}>"
assert-eq (wrap-with { render: n -> "v=#{n}" } 7) '<v=7>'
```

Omitting an ADT constructor in `match` is a compile-time exhaustiveness error:

```kk,compile_fail
type Color = | Red | Green | Blue
name = c -> match c { | Red -> "r" | Green -> "g" }
name Red
```

---

## 6. Opt-In Union Types & Occurrence Typing (Hybrid B)

Rust requires wrapping heterogeneous values in a nominal `enum` (`Val::Int(443)`).
Clojure skips wrappers and puts raw values straight into open maps. KikkoScript
takes **Scala 3 (Dotty)'s** middle path (**Hybrid B**):

- Unannotated code stays **strict Hindley-Milner** (accidental `if c then 443 else "8080"` fails immediately).
- Annotating a union `A | B` opts into **untagged set-theoretic unions** (open heterogeneous data without wrapper enums), narrowed safely via flow-sensitive `is-*` occurrence typing and Castagna subtraction.

```kk
; Heterogeneous config map with zero nominal wrapper boilerplate
type Fact-Val = Bool | Int | String | [String]

; Bidirectional checking lifts a heterogeneous record straight into `Map String Fact-Val`
cfg: Map String Fact-Val = record-to-map {
    host: 'kikko.local',
    port: 443,
    tls: True,
    tags: ['nix', 'edge'],
}

; Flow-sensitive narrowing (`is-*`, `not`, `and`) + Castagna structural subtraction:
; no dummy `_` catch-all needed because the checker proves every union member is handled.
render-fact = (v: Fact-Val) -> match v {
    | True             -> 'true'
    | False            -> 'false'
    | [..xs]           -> str-join ',' xs
    | n if is-int n    -> to-string n
    | s if is-string s -> s
}

assert-eq (cfg |> map-get 'port' |> map-option render-fact) (Some '443')
assert-eq (cfg |> map-get 'tags' |> map-option render-fact) (Some 'nix,edge')

; Conjunctive `and` / `not` occurrence narrowing in `if`
score-val = (x: Int | String) ->
    if is-string x and str-len x > 0 then str-len x
    else if not (is-string x) then x + 1
    else 0
assert-eq (score-val 'kikko', score-val 41, score-val '') (5, 42, 0)
```

Accidental unannotated branch mismatches and un-narrowed union ops are rejected statically:

```kk,compile_fail
bad = flag -> if flag then 443 else "8080"
bad
```

```kk,compile_fail
pick: (Bool -> Int | String) = flag -> if flag then 42 else "oops"
(pick False) + 1
```

---

## 7. Boundary Contracts (`where`), `opaque type` & `[&]` Intersections

**Nickel** attaches runtime contracts to data schemas; **Raku** defines refined
subsets (`subset Port of Int where 1..65535`). KikkoScript's `where` contracts
pair with `opaque type` module sealing and lower to recoverable
`Contract-Failed` conditions (with a `Use-Value` restart and zero new VM opcodes):

```kk
; Like Raku `subset Port of Int where 1..65535`, sealed inside a module:
; validated once at `make`, so external consumers stay strictly pure (`Port -> Int`).
; Annotated arrows are pure by default; `can Condition` marks the validation boundary.
net = mod {
    opaque type Port = Int where n -> n >= 1 and n <= 65535
    ; Takes an Int, validates the `where` range contract to produce a sealed Port,
    ; and may raise `Condition` (`Contract-Failed`) if `n` is out of range.
    make: Int -> Port can Condition = n -> n
    ; Takes an already-validated Port and unwraps its Int; no `can` guarantees zero effects.
    raw: Port -> Int = p -> p + 0
}
use net.{ make, raw }

fmt-port: Port -> String = p -> ":#{raw p}"
assert-eq (fmt-port (make 8080)) ':8080'

; Regex contracts (`where rx{...}`) + recoverable `Use-Value` restart
type Zip = String where rx{ ^ \d ** 5 $ }

recovered = {
    on-raise err {
        | Contract-Failed { contract } ->
            err.restart (Use-Value (if contract == 'Zip' then '00000' else ''))
    }
    z: Zip = 'not-a-zip'
    z
}
assert-eq recovered '00000'
```

Forging a sealed `opaque type` outside its defining module fails at compile time:

```kk,compile_fail
ids = mod {
    opaque type User-Id = | User-Id Int
    make = (n: Int) -> User-Id n
}
User-Id 99
```

For precise lookup tables (similar to Raku `multi sub` literal overloads),
explicit signatures also support singleton literals, `not A` negation, and
Raku-style `[&]` intersection reductions — every branch in the `[&]` type maps
1-to-1 to a branch in `match`:

```kk
default-port: (
    [&]
    ('http' -> 80)
    ('https' -> 443)
    ('ssh' -> 22)
    ((String & not 'http' & not 'https' & not 'ssh') -> 8080)
) = scheme -> match scheme {
    | 'http'  -> 80
    | 'https' -> 443
    | 'ssh'   -> 22
    | _       -> 8080
}

p-http: 80    = default-port 'http'
p-https: 443  = default-port 'https'
p-other: 8080 = default-port 'grpc'
assert-eq (p-http, p-https, p-other) (80, 443, 8080)
```

Dropping an arm so `'https'` silently falls through to `_ -> 8080` violates the
`('https' -> 443)` contract and is rejected at compile time with multi-span
diagnostics:

```kk,compile_fail
default-port: (
    [&]
    ('http' -> 80)
    ('https' -> 443)
    ((String & not 'http' & not 'https') -> 8080)
) = scheme -> match scheme {
    | 'http' -> 80
    | _      -> 8080
}
```

---

## 8. Algebraic Effects (`effect`, `on-effect`, `handler`, `qx`)

Algebraic effects are the heart of KikkoScript — they replace ambient IO,
global mutable state, dependency injection frameworks, and `async` coloring with
one mechanism: **a typed, resumable exception**.

1. `effect Name` declares a **generative** effect operation (two modules defining `effect Read` get isolated IDs).
2. Calling `Name payload` suspends the current call stack up to the nearest enclosing `on-effect [k] { ... }` or `handle <expr> with [k] { ... }` matching `Name`.
3. Binding `k` exposes an explicit capability record `{ resume, restart, try-restart, has-restart, restarts, decline }`. Calling **`k.resume value`** jumps right back into the suspended call site with `value`; omitting it aborts cleanly and unwinds inner `defer`s LIFO.
4. **`handler [k] { ... }`** builds a first-class reusable handler value (`(() -> a can (Handled, ..e)) -> a can e`) that composes with `do { ... }` thunks, `|>`, and `then-handle`.
5. The type checker tracks every unhandled effect in the function's **effect row** (`() -> String can Ask-Config` vs. pure `() -> String`). Handling an effect removes it from the row. Reusable effect groups can be named structurally with `effect Net-IO = (Tcp-Open, Tcp-Write, Tcp-Close)`.

```kk
; 1. Dependency injection & capability mocking:
; Use `on-effect k { ... }` at the top of a block for one-off handling, or
; `handler k { ... }` when you want a reusable first-class handler value for `|>`.
effect Ask-Config

build-url: () -> String can Ask-Config = do {
    host = Ask-Config 'host'
    port = Ask-Config 'port'
    "https://#{host}:#{port}"
}

with-prod-cfg = handler k {
    | Ask-Config 'host' -> k.resume 'api.kikko.dev'
    | Ask-Config 'port' -> k.resume '443'
    | Ask-Config _      -> k.resume 'unknown'
}
assert-eq (build-url |> with-prod-cfg) 'https://api.kikko.dev:443'

; 2. Generative isolation: `m1.Read` and `m2.Read` never collide
m1 = mod {
    effect Read
    get = () -> Read ()
}
m2 = mod {
    effect Read
    get = () -> Read ()
}

both = {
    on-effect k { | m2.Read () -> k.resume 32 }
    on-effect k { | m1.Read () -> k.resume 10 }
    m1.get () + m2.get ()
}
assert-eq both 42

; 3. Pure state with zero `mut` via prelude's `run-state` + `do { ... }` thunk
(total, final-state) = run-state 10 do {
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
}
assert-eq (total, final-state) (40, 31)

; 4. Shell quoting (`qx`, `qqx`) desugars to the `Exec-Shell` effect — sealed by
; default in `Host::sandbox`, trivially mockable via `on-effect`, and auto-quoting `#{...}`
arg = "a'b; echo injected"
cmd = {
    on-effect k { | Exec-Shell s -> k.resume s }
    qqx{ echo #{arg} }
}
assert-eq cmd " echo 'a'\\''b; echo injected' "
```

---

## 9. Common Lisp Conditions, Restarts & `defer` (`on-restart`, `on-raise`)

Exceptions unwind the stack *before* the caller can inspect the problem.
Like **Common Lisp** (`restart-case` / `handler-bind`), KikkoScript separates
low-level **mechanism** (`on-restart { | Name ... }` offers nominal
`Title-Kebab` recovery strategies; `raise` and advisory `warn` signal problems
tracked individually in the effect row as `<raise Label>` / `<warn Label>`) from
high-level **policy** (`on-raise [err] { | ... }` at the top of a `{ ... }` block
chooses `err.restart`, `err.try-restart`, `err.decline ()`, or direct abort,
with full `if` guard support and zero wrapper nesting).
Like **Go**, `defer` runs cleanups in LIFO order — even when a handler aborts
or invokes a restart:

```kk
; Low-level parser declares recovery mechanisms flat at the top of its block.
; Multiple conditions list as `can raise (Empty-Input, Invalid-Port)`,
; or `can (raise Invalid-Port, ..e)` when polymorphic over additional outer effects.
parse-port: String -> Int can raise Invalid-Port = raw -> {
    on-restart {
        | Use-Value fallback -> fallback
        | Skip               -> -1
    }
    match parse-int raw {
        | Ok n  -> n
        | Err _ -> raise (Invalid-Port { raw })
    }
}

; Policy 1: patch bad entries in place without unwinding `map`
defaulted = {
    on-raise err {
        | Invalid-Port _ -> err.try-restart (Use-Value 8080) []
    }
    map parse-port ['80', 'oops', '443']
}
assert-eq defaulted [80, 8080, 443]

; Policy 2: skip bad entries with a nullary nominal restart, then filter sentinels
skipped = {
    on-raise err {
        | Invalid-Port _ -> err.restart Skip
    }
    map parse-port ['80', 'oops', '443']
} |> filter (p -> p >= 0)
assert-eq skipped [80, 443]

; Prelude handler + `do { ... }` thunk + LIFO `defer` on abort
assert-eq (do { first [] } |> with-default 99) 99

mut log = []
caught = {
    on-raise {
        | Stop msg -> msg
    }
    defer (log := [..log, 'outer'])
    inner = do {
        defer (log := [..log, 'inner'])
        raise (Stop 'halted')
        'unreachable'
    }
    inner ()
}
assert-eq (caught, log) ('halted', ['inner', 'outer'])
```

---

## 10. Structured Concurrency (`std.concurrency`, Zero New VM Opcodes)

KikkoScript's `std.concurrency` (inspired by Python's **Trio** nurseries and
written 100% in pure `.kk` on top of algebraic effects) scopes every task to a
lexical `scope`:

- No child task can outlive `scope`.
- Tasks inside the same `scope` can return different types.
- Sibling failure or losing a `race` cancels peers cooperatively and runs their `defer`s LIFO.
- Mutual `await` or empty-queue waits raise `Scope-Deadlock` instead of hanging.

```kk
use std.concurrency.{ scope, fork, await, yield, race, make-queue }

; Heterogeneous typed `fork` / `await`
(n, msg) = scope (s -> {
    t-num = fork s do {
        yield s
        40 + 2
    }
    t-str = fork s do {
        yield s
        'ready'
    }
    (await s t-num, await s t-str)
})
assert-eq (n, msg) (42, 'ready')

; `race`: faster branch wins; loser is cancelled and runs its `defer`s LIFO
mut cleanup = []
winner = race (s -> {
    defer (cleanup := [..cleanup, 'closed'])
    yield s
    yield s
    'slow'
}) (s -> {
    yield s
    'fast'
})
assert-eq (winner, cleanup) ('fast', ['closed'])

; Bounded backpressure queue + real deadlock detection
items = scope (s -> {
    q = make-queue s 2
    _ = fork s do {
        q.send 10
        q.send 20
        q.close ()
    }
    reader = fork s do {
        drain = acc -> match q.recv () { | Some v -> drain [..acc, v] | None -> acc }
        drain []
    }
    await s reader
})
assert-eq items [10, 20]
```

---

## 11. Hygienic Macros & Raku Grammars

Two more facilities are built straight into the language when you need DSLs or
structured text parsing:

```kk
; Hygienic token-tree macros (`lex -> read -> expand -> parse -> typecheck`):
; `tmp` inside `quote` never captures the caller's `tmp`, `..$args` splices tokens,
; and free helper references inside module macros auto-qualify like Clojure.
macro add-ten = [expr] -> quote {
    tmp = $expr
    tmp + 10
}
tmp = 32
assert-eq (add-ten tmp) 42
assert-eq tmp 32
```

```kk
; Zero-dep Raku regexes (`rx:rule:a{}` / `rx:token:a{}` ratchet + sigspace +
; strict ASCII, S05 LTM `|` vs. `||`, `::` cuts, custom `<ws>`, parameterized
; rules), multi-mixin grammars via `{ ..base, ..mixin, ... }`, and pure `Actions`.
base = { pair: rx:rule:a{ $<k>=<ident> '=' :: $<v>=<digit>+ }, top: rx:rule:a{ ^ <pair>+ $ } }
hdr-mixin = { hdr: rx:rule:a{ '[' $<name>=<ident> ']' } }
ini = { ..base, ..hdr-mixin, top: rx:rule:a{ ^ <hdr> <pair>+ $ } }

actions = {
    pair: ctx -> (ctx.captures |> map-get 'k' |> unwrap-or '') + '=' + (ctx.captures |> map-get 'v' |> unwrap-or ''),
    hdr: ctx -> '[' + (ctx.captures |> map-get 'name' |> unwrap-or '') + ']',
    top: ctx -> ctx.children-made |> map ((_, v) -> v) |> str-join ' ',
}
parsed = "[net]\nport = 443" |> grammar-parse-with-result ini 'top' actions (_ -> '')
assert-eq parsed (Ok '[net] port=443')
```

---

## 12. Embedding in Rust & Comparing with Lua

Once you know the language, if you are already familiar with embedding Lua via
`mlua`, here is how KikkoScript's Rust host API maps onto those concepts
(`Inject::ty()`, `#[derive(Effect)]`, `Host::sandbox`, and `.on_condition`):

| Concept | Lua (`mlua`) | KikkoScript (`kikkoscript`) |
|---|---|---|
| Comments | `-- line`, `--[[ block ]]` | `;` / `;;` line, `;;;` / `;;;;` doc-comment |
| Bindings | `local x = 1` (mutable by default) | `x = 1` (immutable), `mut x = 1` and `x := 2` |
| Indexing | 1-based (`t[1]`) | 0-based (`nth 0 xs`) |
| Tables vs. Data | One mutable `table` for arrays + maps | Distinct immutable `[a]`, `{ k: v }`, `Map k v`, `Set a` |
| Nil / Errors | `nil`, `error()`, `pcall()` (stack unwound) | `Some`/`None`, `Ok`/`Err`, `raise`/`on-restart`/`on-raise` |
| Sandbox Model | `Lua::new()` then strip `os`/`io`/`debug` | `Host::sandbox(steps)` starts sealed; grant effects explicitly |
| Rust FFI Typing | Runtime `FromLua` checks | Compile-time `Inject::ty()` + `#[derive(Effect)]` checks |

```rust
use kikkoscript::{Data, Effect, Host, Inject, ResumeSignal};

#[derive(Debug, PartialEq, Inject)]
struct ServiceSpec {
    service_name: String, // automatically kebab-cased to `service-name` in `.kk`
    listen_port: i64,     // automatically kebab-cased to `listen-port`
    secret_uri: String,   // automatically kebab-cased to `secret-uri`
}

#[derive(Effect, Debug, Clone)]
#[effect(name = "Fetch-Secret")]
struct FetchSecret {
    key_name: String,
}

pub fn eval_policy(script: &str, strict_prod: bool) -> Result<ServiceSpec, kikkoscript::HostError> {
    let mut host = Host::sandbox(200_000) // step + frame + 16 MiB memory budgets; zero ambient IO
        .with_fn("slugify", |s: String| Ok(s.to_lowercase()))
        .on_effect::<FetchSecret, String, _>(|req| Ok(format!("vault://{}", req.key_name)))
        .on_warning(|eff| {
            eprintln!("script warning: {:?}", eff.data());
            Ok(ResumeSignal::Value(Data::Unit))
        })
        // Rust host crate hooks directly into KikkoScript's condition & restart protocol:
        // when a `where` contract or `first []` raises a condition offering `Use-Value`,
        // dev mode patches the port in place without unwinding the script; prod aborts.
        .on_condition(move |eff| {
            if !strict_prod && eff.restarts().iter().any(|r| r == "Use-Value") {
                Some(Ok(ResumeSignal::InvokeRestart(
                    "Use-Value".into(),
                    Data::Integer(8080),
                )))
            } else {
                None
            }
        });

    host.eval_str_as(script)
}
```

The embedded script stays pure, declarative, and completely unaware of whether
dev mode or prod mode is driving its restarts:

```kk,ignore
effect Fetch-Secret
type Port = Int where n -> n >= 1 and n <= 65535

; In dev (`strict_prod = false`), Rust's `.on_condition` catches `Contract-Failed`
; and invokes `Use-Value 8080` in place; in prod, this aborts cleanly.
port: Port = 99999
token = Fetch-Secret { key-name: "edge-api" }
{ service-name: slugify "Edge-Gateway", listen-port: port, secret-uri: token }
```

`Host` also supports `HostModule` namespaces, deterministic effect recording &
offline replay (`eval_str_recorded` / `replay_str`), runtime-agnostic async
effects (`run_closure_async`), bounded multi-core fan-out (`par_call` /
`par_call_with_threads` / `with_max_parallel_threads`), and opt-in script-side
parallelism (`with_par()` backing `std.par`).

> **Determinism & Replay Safety (`Host::with_fn` & `UserData`)**:
> Treat `Host::with_fn` / `Host::with_raw_fn` like Rust's `unsafe` boundary for
> determinism: inline native callbacks bypass static effect rows and
> `EffectTrace`, so only register pure, deterministic functions there (route IO,
> time, randomness, or mutable host state through `Host::on_effect`). Likewise,
> traces holding opaque `UserData` handles (such as `with_tcp_allowlist`
> sockets) replay cleanly in-process via `replay_str`, but cannot be serialized
> across separate OS processes.

See [`docs/embedding-rust.md`](./embedding-rust.md) for the complete host guide.

---

## 13. KikkoScript vs. Rust (Side-by-Side Reference)

In the spirit of Andreas Rossberg's classic SML vs. OCaml guide — Rust is the
systems host; KikkoScript is the sandboxed functional guest:

| Dimension | Rust | KikkoScript |
|---|---|---|
| **Primary Role** | Ahead-of-time systems host language | `#![no_std]` embeddable scripting & policy guest |
| **Memory & Safety** | Affine ownership, borrow checker, explicit `unsafe` escape hatch | `#![forbid(unsafe_code)]`; immutable CoW `Arc` + static last-use Vaporization (`Opcode::Move`) |
| **Bindings & Mutability** | `let x = 1;`, `let mut y = 2; y = 3;` | `x = 1`, `mut y = 2`, `y := 3` |
| **Numbers** | `i8..i128`, `u8..u128`, `f32`, `f64` | 64-bit `Int`, wrapping `u64-*`, `Float`, exact 128-bit `Rat` (`0.1 + 0.2 == 0.3`) |
| **Type Inference** | Local Hindley-Milner; function signatures require explicit types | Global HM + Leijen/Rémy open rows + Koka effect rows; all annotations optional |
| **Records / Structs** | Nominal `struct User { ... }` (closed) | Structural open `{ host: "a", .. }` with spread `{ ..r, k: v }` and rest-capture `{ k, ..rest }` |
| **Sum Types & Unions** | Nominal closed `enum` (`Val::Int(i64)`) | Mandatory declared `type` ADTs (`Option`/`Result` in prelude) + opt-in untagged `A \| B` unions + `[&]` intersections |
| **Refinement / Validation** | Newtype wrappers + smart constructors | `opaque type` + Nickel/Raku `where` boundary contracts (predicates or `rx{...}`) |
| **Error Handling** | `Result<T, E>` + `?`, panics for unrecoverable bugs | `Option`/`Result` + Common Lisp `raise`/`warn`/`on-restart`/`on-raise` (row-typed `<raise Label>`) |
| **Side Effects & IO** | Ambient via `std` (untracked in types) | Zero ambient IO; generative `effect` + `on-effect`/`handle`/`handler` tracked in pure-by-default effect rows (`A -> B` vs. `A -> B can Eff`) |
| **Polymorphism** | Multi-param `trait`, associated types, global coherence + orphan rules | First-class records of functions + lexical static single-parameter `trait`/`impl` |
| **Modules & Sealing** | Compile-time `mod` / `pub` / `use` crate graph; private struct fields | First-class `mod { ... }` records + `use`; `opaque type` seals representation across module boundaries |
| **Concurrency** | `std::thread`, `Send`/`Sync`, `async`/`await` + external executor (`tokio`, `smol`) | `Send` fibers + pure-`.kk` `std.concurrency` (`scope`/`fork`/`await`/`race`/`make-queue`) + host `par_call` |
| **Macros** | `macro_rules!` + external proc-macro crates | Pure compile-time token-tree `macro` + hygienic `quote` (`$x`, `..$xs`) |
| **Strings & Regex** | `&str`/`String` (UTF-8); regex via external `regex` crate | Explicit `str-bytes`/`str-scalars`/`str-graphemes` (UAX #29); built-in Raku `rx{}` + record grammars |
| **Resource Sandboxing** | OS processes / cgroups / WASM | Built-in VM `step_budget`, `max_frames`, `memory_budget`, jailed `Host` capabilities |

---

## Where to Go Next

- **Standard API & Conditions**: [`docs/api.md`](./api.md) (every built-in, prelude function, condition, restart, and `std` module)
- **Language Reference**: [`docs/reference.md`](./reference.md) (normative grammar, precedence, effects, stdlib)
- **Rust Embedder's Guide**: [`docs/embedding-rust.md`](./embedding-rust.md) (`Host`, `Inject`, `Effect`, replay, async, `par_call`)
- **Stability Contract**: [`docs/stability.md`](./stability.md) (SemVer, editions, bytecode versioning, MSRV)
- **Style & Naming**: [`docs/style-guide.md`](./style-guide.md) (kebab-case, Title-Kebab, ML Curried Data-Last)
- **Type System Spec**: [`docs/bidirectional-types.md`](./bidirectional-types.md) (1-page Hybrid B & Castagna reference)
- **Standard Prelude**: [`crates/kikkoscript/src/prelude.kk`](../crates/kikkoscript/src/prelude.kk) (zero-`mut`, pure `.kk`)
- **CLI**: `kk new`, `kk run`, `kk check --json`, `kk test`, `kk fmt`, `kk doc`, `kk repl`, `kk lsp`, `kk debug-grammar`, `kk fetch`, `kk lock`
