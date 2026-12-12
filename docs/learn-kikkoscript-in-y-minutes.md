# Learn KikkoScript in Y Minutes

KikkoScript (`.kk`) is an embeddable, immutable-by-default functional language
written in `#![forbid(unsafe_code)]`, `#![no_std] + alloc` Rust with zero
external runtime dependencies. It pairs an **ML** core (type inference, pattern
matching, algebraic data types) with **Clojure** open immutable data, **Raku**
exact rationals and grammars, **Scala 3 (Dotty)** opt-in unions, **Nickel**
boundary contracts, **Common Lisp** conditions & restarts, **Koka** algebraic
effects, and **Go/Trio**-style structured concurrency.

Every ```` ```kk ```` block below is live-tested:

```bash
kk test docs/learn-kikkoscript-in-y-minutes.md
```

---

## 1. Coming from Lua (Why Embed `.kk` Instead of `mlua`)

If you embed Lua in a Rust application, most concepts map cleanly — with static
type inference, immutable data, and capability sandboxing built in:

| Concept | Lua | KikkoScript |
|---|---|---|
| Comments | `-- line`, `--[[ block ]]` | `# line`, `## doc-comment` |
| Bindings | `local x = 1` (mutable by default) | `x = 1` (immutable); `mut x = 1; x := 2` |
| Indexing | 1-based (`t[1]`) | 0-based (`nth 0 xs`) |
| Tables vs. Data | One mutable `table` for arrays + maps | Distinct immutable `[a]`, `{ k: v }`, `Map k v`, `Set a` |
| Nil / Errors | `nil`, `error()`, `pcall()` | `Some`/`None`, `Ok`/`Err`, `raise`/`restart`/`handle` |
| Embedding Sandbox | `Lua::new()` then strip `os`/`io`/`debug` | `Host::sandbox(steps)` starts sealed; grant effects explicitly |
| Rust FFI Typing | Runtime `FromLua` checks | Compile-time `Inject::ty()` + `#[derive(Effect)]` checks |

```lua
-- Lua: mutable table, 1-based loop, runtime nil/type errors
local function active_names(users)
    local out = {}
    for i = 1, #users do
        if users[i].active then out[#out + 1] = users[i].name end
    end
    return out
end
```

```kk
# KikkoScript: immutable data, curried pipelines, inferred `{ active: Bool, name: a, .. }`
active-names = users -> users |> filter (u -> u.active) |> map (u -> u.name)
assert-eq (active-names [{ name: 'Ada', active: True }, { name: 'Bob', active: False }]) ['Ada']
```

---

## 2. Bindings, Numbers (Raku `Rat`), Strings & Quoting

```kk
# Comments start with `#` (not Lua's `--`). `##` starts a doc-comment.
# Values/keys use `kebab-case`; types, labels, and effects use `Title-Kebab`.

# Bindings are immutable by default (no `let` or `local` keyword).
port = 8080
mut retries = 0
retries := retries + 1
mut (lo, hi) = (10, 20)
(lo, hi) := (hi, lo)
assert-eq (retries, lo, hi) (1, 20, 10)

# Numbers: 64-bit `Int`, IEEE-754 `Float`, and Raku-inspired exact `Rat`.
# Decimal literals (`0.1`) default to exact `Rat` and unify with `Float` APIs.
assert-eq (0.1 + 0.2) 0.3
assert-eq (round (sqrt 81.0)) 9

# Unlike Raku (`1/3 + 1/6`), `/` on `Int` is truncating integer division (`0`)
# so `/` stays unambiguous in infix math. Use `rat n d` or decimal `Rat`:
assert-eq (1 / 3 + 1 / 6) 0
assert-eq (rat 1 3 + rat 1 6) 0.5
assert-eq (1.0 / 3.0 + 1.0 / 6.0) 0.5

# Booleans, short-circuiting infix `and` / `or`, and prelude control macros (`when`, `unless`, `if-not`).
assert-eq (False and (1 / 0 == 0)) False
assert-eq (True or (1 / 0 == 0)) True
assert-eq (if-not (is-zero 0) 'no' 'yes') 'yes'

# Strings: `"..."` supports recursive `#{expr}` / `#{= expr =}` interpolation, `\xHH`, `\u{...}`.
# Raku-style `'...'` is verbatim (zero interpolation; only `\'` and `\\` escape).
host = 'kikko'
assert-eq "#{host}:#{port + 1}" 'kikko:8081'
assert-eq "v=#{= ({ n: 40 }).n + 2 =}" 'v=42'
assert-eq 'don\'t interpolate #{host} or \n' "don't interpolate \#{host} or \\n"

# Raku-style quoting: indented raw `Q:to/DELIM/` and interpolated `QQ:to/DELIM/`
# strip the closing delimiter's leading indentation.
conf = QQ:to/CONF/
    host = "#{host}"
      port = #{port}
    CONF
assert-eq conf "host = \"kikko\"\n  port = 8080"

# Balanced `Q{...}` / `Q(...)` / `Q<...>` and arbitrary `Q{={...}=}` delimiters
# work uniformly across `Q`, `QQ`, `Qx`, `QQx`, and `Qr`.
assert-eq Q{={ "raw" {nested} #{verbatim} }=} " \"raw\" {nested} \#{verbatim} "

# Shell quoting (`Qx`, `QQx`) desugars to the `Exec-Shell` effect (sealed in
# `Host::sandbox`, trivially mockable via `handle`, auto-quoting `#{...}` splices).
arg = "a'b; echo injected"
cmd = handle (QQx{ echo #{arg} }) with k { | Exec-Shell s -> k.resume s }
assert-eq cmd " echo 'a'\\''b; echo injected' "

# Explicit UTF-8 layers (no ambiguous `.len()`): bytes, scalars, UAX #29 graphemes.
family = "👨‍👩‍👧‍👦"
assert-eq (count (str-scalars family), count (str-graphemes family)) (7, 1)
```

Mutating an immutable binding fails at compile time:

```kk,compile_fail
x = 1
x := 2
```

---

## 3. Open Records, Curried ML Functions & Zero-Noise `|>` Pipelines

Clojure gives you open maps and `->`/`->>` threading; OCaml, Haskell, and Elm
give you **ML-style currying** (`a b -> body`) with **data-last** argument
order so partial application feeds pure `|>` pipelines (`x |> f` === `f x`)
with zero placeholder clutter. KikkoScript pairs that ML core with **Leijen
Scoped Labels** for open records and ML-style `if ... then ... else ...`
conditionals:

```kk
# Open structural records (no struct declaration needed).
# `{ ..r, k: v }` extends or overrides polymorphically, compiled via static
# last-use Vaporization (`Opcode::Move`) to mutate in place when uniquely owned.
with-tls = cfg -> { ..cfg, tls: True, port: 443 }
with-fw = cfg -> { ..cfg, open: if cfg.tls then [cfg.port] else [80] }

host = 'kikko.local'
prod = { host, port: 80, workers: 4 } |> with-tls |> with-fw
assert-eq (prod.host, prod.workers, prod.open) ('kikko.local', 4, [443])

# Multi-parameter curried lambdas (`a b -> ...`) & first-class partial application.
linear = m b x -> b + m * x
scale-ten = linear 10 0
assert-eq (scale-ten 4) 40

# Immutable lists + pure curried data-last `|>` pipelines (`x |> f` === `f x`).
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

# Persistent ordered `Map` and `Set`, plus Clojure 1.13-style `select-map`.
schema = {
    required: ['host', 'db'],
    defaults: map-from [('port', '5432')],
}
sel = map-from [('host', 'db.local'), ('extra', 'ignored')]
    |> select-map schema
assert-eq (sel.selected |> map-get 'port' |> unwrap-or '') '5432'
assert-eq sel.missing ['db']
assert-eq (map-keys sel.excess) ['extra']

# Record <-> Map bridge (statically requires homogeneous values unless union-typed).
env-map = record-to-map { host: 'db.local', user: 'admin' }
assert-eq (map-get 'user' env-map) (Some 'admin')
```

Calling `record-to-map` on a heterogeneous record without an explicit union type
is caught statically:

```kk,compile_fail
record-to-map { host: "localhost", port: 5432 }
```

---

## 4. Pattern Matching, Closed ADTs, Modules & Static Traits (ML / Rust)

Like OCaml, KikkoScript offers both **closed algebraic data types** (`type`,
checked exhaustively via Maranget's algorithm) and **open nominal tags**
(`Some`, `None`, `Ok`, `Err` — usable anywhere with zero pre-declaration).
Polymorphism uses either explicit records of functions or lexically scoped
**static single-parameter traits** (`trait` / `impl`, elaborated at compile time
into immutable dictionaries — zero runtime dispatch tables):

```kk
# Closed recursive ADT + pattern guards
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

# Modules (`mod` / `use`) and static single-parameter traits (`trait` / `impl`)
fmt = mod {
    trait Show a = { show: a -> String }
    impl Show Int = { show = n -> "Int(#{n})" }
    impl Show String = { show = s -> "Str(#{s})" }
}
use fmt.{ Show, show }

impl Show a => Show [a] = {
    show = xs -> "[" + str-join ', ' (map show xs) + "]"
}

# Explicit constrained signatures (`Show a => ...`) are optional
shout: (Show a => a -> String) = x -> str-upper (show x)
assert-eq (shout [1, 2]) '[INT(1), INT(2)]'

# Or pass a plain record-of-functions dictionary explicitly (zero trait machinery)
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

## 5. Opt-In Union Types & Open Data (Rust vs. Scala 3 / Dotty + Clojure)

Rust requires wrapping heterogeneous values in a nominal `enum` (`Val::Int(443)`).
Clojure skips wrappers and puts raw values straight into open maps. KikkoScript
takes **Scala 3 (Dotty)'s** middle path (**Hybrid B**):

- Unannotated code stays **strict Hindley-Milner** (accidental `if c then 443 else "8080"` fails immediately).
- Annotating a union `A | B` opts into **untagged set-theoretic unions** (Rich Hickey-style open heterogeneous data without wrapper enums), narrowed safely via flow-sensitive `is-*` occurrence typing and Castagna subtraction.

```kk
# Rich Hickey-style heterogeneous config map with zero nominal wrapper boilerplate
type Fact-Val = Bool | Int | String | [String]

# Bidirectional checking lifts a heterogeneous record straight into `Map String Fact-Val`
cfg: Map String Fact-Val = record-to-map {
    host: 'kikko.local',
    port: 443,
    tls: True,
    tags: ['nix', 'edge'],
}

# Flow-sensitive narrowing (`is-*`, `not`, `and`) + Castagna structural subtraction:
# no dummy `_` catch-all needed because the checker proves every union member is handled.
render-fact = (v: Fact-Val) -> match v {
    | True             -> 'true'
    | False            -> 'false'
    | [..xs]           -> str-join ',' xs
    | n if is-int n    -> to-string n
    | s if is-string s -> s
}

assert-eq (cfg |> map-get 'port' |> map-option render-fact) (Some '443')
assert-eq (cfg |> map-get 'tags' |> map-option render-fact) (Some 'nix,edge')

# Conjunctive `and` / `not` occurrence narrowing in `if`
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

## 6. Boundary Contracts (`where`), `opaque type` & Raku `[&]` Intersections

**Nickel** attaches runtime contracts to data schemas; **Raku** defines refined
subsets (`subset Port of Int where 1..65535`). KikkoScript's `where` contracts
pair with `opaque type` module sealing and lower to recoverable
`Contract-Failed` conditions (with a `Use-Value` restart and zero new VM opcodes):

```kk
# Like Raku `subset Port of Int where 1..65535`, sealed inside a module:
# validated once at `make`, so external consumers stay pure `/ {}`.
net = mod {
    opaque type Port = Int where n -> n >= 1 and n <= 65535
    make: (Int -> Port / <Condition>) = n -> n
    raw: (Port -> Int / {}) = p -> p + 0
}
use net.{ make, raw }

fmt-port: (Port -> String / {}) = p -> ":#{raw p}"
assert-eq (fmt-port (make 8080)) ':8080'

# Regex contracts (`where Qr{...}`) + recoverable `Use-Value` restart
type Zip = String where Qr{ ^ \d ** 5 $ }

recovered = handle {
    z: Zip = 'not-a-zip'
    z
} with k {
    | raise Contract-Failed { contract } ->
        k.restart (Use-Value (if contract == 'Zip' then '00000' else ''))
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

For precise dispatch tables (reminiscent of Raku `multi` subs), explicit
signatures also support singleton literals, `not A` negation, and Raku-style
`[&]` intersection reductions — about as far off the beaten path as you will
ever need to go:

```kk
is-a: ([&] ("a" -> True) ((String & not "a") -> False) (0 -> False) (Int & not 0 -> True)) = s ->
    match s {
        | 'a'           -> True
        | n if is-int n -> n != 0
        | _             -> False
    }

t: True  = is-a 'a'
f: False = is-a 0
nz: True = is-a 42
assert-eq (t, f, nz) (True, False, True)
```

Violating any intersection arm (e.g., letting `Int & not 0` fall through to
`| _ -> False`) is rejected statically with multi-span diagnostics:

```kk,compile_fail
is-a: ([&] ("a" -> True) ((String & not "a") -> False) (0 -> False) (Int & not 0 -> True)) = s ->
    match s {
        | "a" -> True
        | _   -> False
    }
```

---

## 7. Algebraic Effects (`effect`, `handle ... with k`, `handler`, `do`)

Algebraic effects are the heart of KikkoScript — they replace ambient IO,
global mutable state, dependency injection frameworks, and `async` coloring with
one mechanism: **a typed, resumable exception**.

1. `effect Name` declares a **generative** effect operation (two modules defining `effect Read` get isolated IDs).
2. Calling `Name payload` suspends the current call stack up to the nearest enclosing `handle <expr> with [k] { ... }` matching `Name`.
3. Binding `with k` exposes an explicit capability record `{ resume, restart, has-restart, restarts, decline }` (no invisible magic identifiers; omit `k` when aborting directly). Calling **`k.resume value`** jumps right back into the suspended call site with `value`; omitting it aborts cleanly and unwinds inner `defer`s LIFO.
4. **`handler [k] { ... }`** builds a first-class reusable handler value (`(() -> a / <Handled | e>) -> a / e`) that composes with **`do { ... }`** thunks (`() -> { ... }`), `|>`, and `then-handle`.
5. The type checker tracks every unhandled effect in the function's **effect row** (`() -> String / <Ask-Config>` vs. pure `/ {}`). Handling an effect removes it from the row.

```kk
# 1. Dependency injection & capability mocking (first-class composable `handler`)
effect Ask-Config

build-url: (() -> String / <Ask-Config>) = do {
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

# 2. Generative isolation: `m1.Read` and `m2.Read` never collide
m1 = mod { effect Read; get = () -> Read () }
m2 = mod { effect Read; get = () -> Read () }

both = handle {
    handle (m1.get () + m2.get ()) with k { | m1.Read () -> k.resume 10 }
} with k {
    | m2.Read () -> k.resume 32
}
assert-eq both 42

# 3. Pure state with zero `mut` via prelude's `run-state` + `do { ... }` thunk
(total, final-state) = run-state 10 do {
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
}
assert-eq (total, final-state) (40, 31)
```

---

## 8. Common Lisp Conditions, Restarts & Top-of-Block Phasers (`on-restart`, `on-raise`, `defer`)

Exceptions unwind the stack *before* the caller can inspect the problem.
Like **Common Lisp** (`restart-case` / `handler-bind`), KikkoScript separates
low-level **mechanism** (`on-restart { | Name ... }` offers nominal
`Title-Kebab` recovery strategies; `raise` and advisory `warn` signal problems
tracked individually in the effect row as `<raise Label>` / `<warn Label>`) from
high-level **policy** (`on-raise [err] { | ... }` at the top of a `{ ... }` block
chooses `err.restart`, `err.try-restart`, `err.decline ()`, or direct abort,
with full `if` guard support and zero extra wrapper nesting).
Like **Go**, `defer` runs cleanups in LIFO order — even when a handler aborts
or invokes a restart:

```kk
# Low-level parser declares recovery mechanisms flat at the top of its block
parse-port: (String -> Int / <raise Invalid-Port>) = raw -> {
    on-restart {
        | Use-Value fallback -> fallback
        | Skip               -> -1
    }
    match parse-int raw {
        | Ok n  -> n
        | Err _ -> raise (Invalid-Port { raw })
    }
}

# Policy 1: patch bad entries in place without unwinding `map`
defaulted = {
    on-raise err {
        | Invalid-Port _ -> err.try-restart (Use-Value 8080) []
    }
    map parse-port ['80', 'oops', '443']
}
assert-eq defaulted [80, 8080, 443]

# Policy 2: skip bad entries with a nullary nominal restart, then filter sentinels
skipped = {
    on-raise err {
        | Invalid-Port _ -> err.restart Skip
    }
    map parse-port ['80', 'oops', '443']
} |> filter (p -> p >= 0)
assert-eq skipped [80, 443]

# Prelude handler + `do { ... }` thunk + LIFO `defer` on abort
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

## 9. Structured Concurrency (Go vs. Trio, Zero New VM Opcodes)

Go's `go fn()` lets goroutines outlive their caller and leak silently.
KikkoScript's `std.concurrency` (inspired by Python's **Trio** nurseries and
written 100% in pure `.kk` on top of algebraic effects) scopes every task to a
lexical `scope`:

- No child task can outlive `scope`.
- Tasks inside the same `scope` can return different types.
- Sibling failure or losing a `race` cancels peers cooperatively and runs their `defer`s LIFO.
- Mutual `await` or empty-queue waits raise `Scope-Deadlock` instead of hanging.

```kk
use std.concurrency.{ scope, fork, await, yield, race, make-queue }

# Heterogeneous typed `fork` / `await` (Go requires untyped `go` + manual channels/WaitGroup)
(n, msg) = scope (s -> {
    t-num = fork s do { yield s; 40 + 2 }
    t-str = fork s do { yield s; 'ready' }
    (await s t-num, await s t-str)
})
assert-eq (n, msg) (42, 'ready')

# `race`: faster branch wins; loser is cancelled and runs its `defer`s LIFO
mut cleanup = []
winner = race (s -> { defer (cleanup := [..cleanup, 'closed']); yield s; yield s; 'slow' }) (s -> { yield s; 'fast' })
assert-eq (winner, cleanup) ('fast', ['closed'])

# Bounded backpressure queue (like Go's `make(chan int, 2)`) + real deadlock detection
items = scope (s -> {
    q = make-queue s 2
    _ = fork s do { q.send 10; q.send 20; q.close () }
    reader = fork s do {
        drain = acc -> match q.recv () { | Some v -> drain [..acc, v] | None -> acc }
        drain []
    }
    await s reader
})
assert-eq items [10, 20]
```

---

## 10. Hygienic Macros & Raku Grammars (Quick Taste)

Two more pieces worth knowing exist when you dig deeper:

```kk
# Hygienic token-tree macros (`lex -> read -> expand -> parse -> typecheck`):
# `tmp` inside `quote` never captures the caller's `tmp`, `..$args` splices tokens,
# and free helper references inside module macros auto-qualify like Clojure.
macro add-ten = [expr] -> quote {
    tmp = $expr
    tmp + 10
}
tmp = 32
assert-eq (add-ten tmp) 42
assert-eq tmp 32
```

```kk
# Zero-dep Raku regexes (`Qr:s{}` sigspace + S05 LTM `|` vs. ordered `||`) and
# composable record grammars inherited via `{ ..base, ... }` + pure `Actions`.
base = { pair: Qr:s{ $<k>=<ident> '=' $<v>=<digit>+ }, top: Qr:s{ ^ <pair>+ $ } }
ini = { ..base, hdr: Qr:s{ '[' $<name>=<ident> ']' }, top: Qr:s{ ^ <hdr> <pair>+ $ } }

actions = {
    pair: ctx -> (ctx.captures |> map-get 'k' |> unwrap-or '') + '=' + (ctx.captures |> map-get 'v' |> unwrap-or ''),
    hdr: ctx -> '[' + (ctx.captures |> map-get 'name' |> unwrap-or '') + ']',
    top: ctx -> ((ctx.made |> map-get 'hdr' |> unwrap-or []) + (ctx.made |> map-get 'pair' |> unwrap-or [])) |> str-join ' ',
}
parsed = "[net]\nport = 443" |> grammar-parse-with ini 'top' actions (_ -> '')
assert-eq parsed (Some '[net] port=443')
```

---

## 11. Embedding in a Rust Crate (Replacing `mlua` + Hooking Conditions)

With `mlua`, a script error unwinds the Lua stack before your Rust code sees it,
and FFI types are checked at runtime:

```rust
// Typical `mlua` flow: dynamic tables, manual sandboxing, stack unwound on error.
let lua = mlua::Lua::new();
lua.globals().set("slugify", lua.create_function(|_, s: String| Ok(s.to_lowercase()))?)?;
let res: mlua::Result<i64> = lua.load(script).eval(); // stack is already gone on Err
```

With `kikkoscript`, your Rust crate binds statically typed functions and effects,
runs scripts inside a sealed `Host::sandbox`, and **hooks directly into
KikkoScript's condition & restart system** via `.on_condition` — deciding policy
in Rust while the script's stack is still live:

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

The script stays pure, declarative, and completely unaware of whether dev mode
or prod mode is driving its restarts:

```kk,ignore
effect Fetch-Secret
type Port = Int where n -> n >= 1 and n <= 65535

# In dev (`strict_prod = false`), Rust's `.on_condition` catches `Contract-Failed`
# and invokes `Use-Value 8080` in place; in prod, this aborts cleanly.
port: Port = 99999
token = Fetch-Secret { key-name: "edge-api" }
{ service-name: slugify "Edge-Gateway", listen-port: port, secret-uri: token }
```

`Host` also supports `HostModule` namespaces, deterministic effect recording &
offline replay (`eval_str_recorded` / `replay_str`), runtime-agnostic async
effects (`run_closure_async`), and multi-core fan-out (`par_call`).

---

## 12. KikkoScript vs. Rust (Side-by-Side Reference)

In the spirit of Andreas Rossberg's classic SML vs. OCaml guide — Rust is the
systems host; KikkoScript is the sandboxed functional guest:

| Dimension | Rust | KikkoScript |
|---|---|---|
| **Primary Role** | Ahead-of-time systems host language | `#![no_std]` embeddable scripting & policy guest |
| **Memory & Safety** | Affine ownership, borrow checker, explicit `unsafe` escape hatch | `#![forbid(unsafe_code)]`; immutable CoW `Arc` + static last-use Vaporization (`Opcode::Move`) |
| **Bindings & Mutability** | `let x = 1;`, `let mut y = 2; y = 3;` | `x = 1`, `mut y = 2`, `y := 3` |
| **Numbers** | `i8..i128`, `u8..u128`, `f32`, `f64` | 64-bit `Int`, wrapping `u64-*`, `Float`, exact 128-bit `Rat` (`0.1 + 0.2 == 0.3`) |
| **Type Inference** | Local Hindley-Milner; function signatures require explicit types | Global HM + Leijen open rows + Koka effect rows; all annotations optional |
| **Records / Structs** | Nominal `struct User { ... }` (closed) | Structural open `{ host: "a", .. }` (polymorphic spread `{ ..r, k: v }`) |
| **Sum Types & Unions** | Nominal closed `enum` (`Val::Int(i64)`) | Closed `type` ADTs + open nominal tags (`Some`/`Ok`) + opt-in untagged `A \| B` unions + `[&]` intersections |
| **Refinement / Validation** | Newtype wrappers + smart constructors | `opaque type` + Nickel/Raku `where` boundary contracts (predicates or `Qr{...}`) |
| **Error Handling** | `Result<T, E>` + `?`, panics for unrecoverable bugs | `Option`/`Result` + Common Lisp `raise`/`warn`/`restart ... with`/`handle ... with` (row-typed `<raise Label>`) |
| **Side Effects & IO** | Ambient via `std` (untracked in types) | Zero ambient IO; generative `effect` + `handle ... with k` / first-class `handler` tracked in effect rows (`/ {}` vs. `/ <Eff>`) |
| **Polymorphism** | Multi-param `trait`, associated types, global coherence + orphan rules | First-class records of functions + lexical static single-parameter `trait`/`impl` |
| **Modules & Sealing** | Compile-time `mod` / `pub` / `use` crate graph; private struct fields | First-class `mod { ... }` records + `use`; `opaque type` seals representation across module boundaries |
| **Concurrency** | `std::thread`, `Send`/`Sync`, `async`/`await` + external executor (`tokio`, `smol`) | `Send` fibers + pure-`.kk` `std.concurrency` (`scope`/`fork`/`await`/`race`/`make-queue`) + host `par_call` |
| **Macros** | `macro_rules!` + external proc-macro crates | Pure compile-time token-tree `macro` + hygienic `quote` (`$x`, `..$xs`) |
| **Strings & Regex** | `&str`/`String` (UTF-8); regex via external `regex` crate | Explicit `str-bytes`/`str-scalars`/`str-graphemes` (UAX #29); built-in Raku `Qr{}` + record grammars |
| **Resource Sandboxing** | OS processes / cgroups / WASM | Built-in VM `step_budget`, `max_frames`, `memory_budget`, jailed `Host` capabilities |

---

## Where to Go Next

- **Style & Naming**: [`docs/style-guide.md`](./style-guide.md) (kebab-case, Title-Kebab, ML Curried Data-Last)
- **Type System Spec**: [`docs/bidirectional-types.md`](./bidirectional-types.md) (1-page Hybrid B & Castagna reference)
- **Standard Prelude**: [`crates/kikkoscript/src/prelude.kk`](../crates/kikkoscript/src/prelude.kk) (zero-`mut`, pure `.kk`)
- **Binary & Numerical Primitives**: `Bytes`, `F64Array`, and `u64-*` wrapping arithmetic
- **CLI**: `kk new`, `kk run`, `kk check --json`, `kk test`, `kk fmt`, `kk repl` (live restart debugger), `kk debug-grammar` (TUI grammar stepper)
