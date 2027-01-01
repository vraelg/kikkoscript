# Learn KikkoScript in Y Minutes

KikkoScript (`.kk`) is an embeddable, immutable-by-default functional language
written in `#![forbid(unsafe_code)]`, `#![no_std] + alloc` Rust with zero
external runtime dependencies. It pairs an **ML** core (type inference, pattern
matching, curried pipelines, algebraic data types, nominal records) with
**Clojure** `:keywords` and persistent maps, **Raku** exact rationals and
`grammar` blocks, **Scala 3 (Dotty)** opt-in unions, **Nickel** boundary
contracts, **Common Lisp** conditions & restarts, **Koka** algebraic effects,
and **Trio**-style structured concurrency.

Every ```` ```kk ```` block below is executed as a live doctest:

```bash
kk test docs/learn-kikkoscript-in-y-minutes.md
```

---

## 1. Comments, `#_` Discard, Numbers, Booleans, Strict Operators, Keywords & Strings

```kk
;; Line comments start with `;;` uniformly — including inside `/regex/` literals,
;; `grammar` blocks, and `.ii` documents (quote literal `;` inside regexes/grammars
;; as `';'`, `\;`, or `<[;]>`). Single `;` separates statements on one line (`x = 1; y = 2`).
;; Doc-comments start with `;;;` (declaration) or `;;;;` (file/module header).
;; Clojure-style `#_` structurally discards the immediately following balanced form
;; (in expressions, lists, maps, sets, or blocks) and stacks as `#_#_`.
;; Values and record fields use `kebab-case`; types, records, labels, grammars,
;; and effects use `Title-Kebab`; keywords use `:kebab-case` or `:ns/name`.

assert-eq [1, #_ 999, 2, #_#_ 'drop-a' 'drop-b' 3] [1, 2, 3]

;; Numbers: 64-bit `Int`, IEEE-754 `Float`, and Raku-inspired exact `Rat`.
;; Decimal literals (`0.1`) default to exact `Rat` and coerce to `Float` when
;; required; scientific notation (`1.5e2`) produces an explicit `Float`.
assert-eq (40 + 2) 42
assert-eq (0.1 + 0.2, is-rat 0.1, is-float 1.5e2) (0.3, true, true)
assert-eq (round (sqrt 81.0)) 9

;; `/` on `Int` is truncating integer division (`0`) so `/` stays unambiguous in
;; infix math. Use `rat n d` or decimal `Rat` for exact rational division:
assert-eq (1 / 3 + 1 / 6) 0
assert-eq (rat 1 3 + rat 1 6) 0.5
assert-eq (1.0 / 3.0 + 1.0 / 6.0) 0.5

;; Strict, non-automagic operator roles & whitespace-sensitive spacing:
;; - `+` and `-` (binary and unary `+x`/`-x`) are strictly numeric (`Num[a] =>`).
;; - Prefix unary `-x`, `+x`, and `.field` attach tightly to their operand and
;;   bind at `Prec::Field` (tighter than calls and `**`):
;;   `add -5 +3` -> `(add (-5)) (+3)`, `-2 ** 2 == 4`, `-(2 ** 2) == -4`.
;; - `~` is strictly binary `String -> String -> String` (no unary `~`, no auto-coercion).
;; - `++` is strictly binary sequence concatenation (`List[a] ++ List[a]`, `Bytes ++ Bytes`).
;; - Purely binary ops accept symmetric spacing (`a ~ b` or `a~b`, multiline `a ~\n b`)
;;   and reject asymmetric spacing typos (`a ~b`, `a~ b`, `a* b`).
sum-two = a b -> a + b
assert-eq (sum-two -5 +3, -2 ** 2, -(2 ** 2)) (-2, 4, -4)
assert-eq ('kikko' ~ '-' ~ 'script', 'a'~'b') ('kikko-script', 'ab')
assert-eq ([1, 2] ++ [3, 4], bytes-from-str 'hi' ++ bytes-from-str 'ok' |> bytes-to-hex) ([1, 2, 3, 4], '68696f6b')

;; Lowercase booleans (`true` / `false`; type `Bool` stays capitalized) and
;; built-in short-circuiting infix `and` / `or`
assert-eq (false and (1 / 0 == 0)) false
assert-eq (true or (1 / 0 == 0)) true

;; First-class interned `:keyword`, bare dotted `:net.tls`, and namespaced `:ns/name` atoms
;; (`is-keyword`, `keyword-ns`, `keyword-name`, `keyword-from`, `keyword-qualify`, `std.map.qualify-keys`)
assert-eq (is-keyword :prod, keyword-ns :prod, keyword-name :prod) (true, None, 'prod')
assert-eq (keyword-ns :net.tls, keyword-name :net.tls) (None, 'net.tls')
assert-eq (keyword-ns :net.tls/verify, keyword-name :net.tls/verify) (Some 'net.tls', 'verify')
assert-eq (keyword-from (Some 'net.tls') 'verify', keyword-qualify :net.tls :verify) (Ok :net.tls/verify, Ok :net.tls/verify)
assert-eq (std.map.qualify-keys :net.tls { :host 'db', :cipher/suite 'aes' }) (Ok { :net.tls/host 'db', :net.tls.cipher/suite 'aes' })

;; Strings: `"..."` supports recursive `${expr}` / `${= expr =}` interpolation,
;; lowering via single-pass `str-concat` + prelude's static `To-String` trait (`to-string`),
;; plus `\xHH` and `\u{...}` escapes. Escape literal `${` as `\${`; bare `$5` stays literal.
;; Raku-style `'...'` is verbatim (zero interpolation; only `\'` and `\\` escape).
;; Universal bounded DAG-safe diagnostic rendering uses `inspect :: a -> String`.
host = 'kikko'
port = 8080
assert-eq "${host}:${port + 1}" 'kikko:8081'
assert-eq (to-string 42, inspect 'hi', inspect [1, 2]) ('42', "\"hi\"", '[1, 2]')
assert-eq "price: $5, #tag" 'price: $5, #tag'
assert-eq "v=${= :n { :n 42 } |> option-or 0 =}" 'v=42'
assert-eq 'don\'t interpolate ${host} or \n' "don't interpolate \${host} or \\n"

;; Janet/Raku multi-quote strings (`N >= 3` quotes) auto-dedent by the closing
;; delimiter's leading indentation: `"""..."""` interpolates `${expr}`, while
;; `'''...'''` / `''''...''''` are strictly verbatim (zero escapes).
conf = """
    host = "${host}"
      port = ${port}
    """
assert-eq conf "host = \"kikko\"\n  port = 8080"

raw = ''''
    "raw" {nested} ${verbatim} '''triple'''
    ''''
assert-eq raw "\"raw\" {nested} \${verbatim} '''triple'''"

;; Explicit UTF-8 layers (no ambiguous `.len()`): bytes, scalars, UAX #29 graphemes.
family = "👨‍👩‍👧‍👦"
assert-eq (count (str-scalars family), count (str-graphemes family)) (7, 1)
```

Using `+` on non-numeric types (strings or lists) fails at compile time with an explicit hint to use `~` or `++`:

```kk,compile_fail
"hello " + "world"
```

---

## 2. Bindings, Immutability, Control Flow & `do ... end` Blocks

Everything is an expression. Bindings are immutable by default (no `let`
keyword), and local mutation must be opt-in with `mut` and `:=`. All code
blocks use `do ... end`, leaving bare `{ ... }` exclusively for persistent
`Map` literals.

```kk
;; Immutable binding (shadowing creates a new lexical binding)
greeting = 'hello'
greeting = "${greeting}, world"
assert-eq greeting 'hello, world'

;; Explicit local mutability (`mut` + `:=`), including destructuring swaps
mut retries = 0
retries := retries + 1
mut (lo, hi) = (10, 20)
(lo, hi) := (hi, lo)
assert-eq (retries, lo, hi) (1, 20, 10)

;; Elixir-style `if ... do ... [else ...] end` plus prelude macros
;; (`when`, `unless`, `if-not`, `if-let`, `when-match`, `when-pipe`, `some-pipe`, `comment`)
label = if retries > 0 do 'retried' else 'first-try' end
assert-eq label 'retried'
assert-eq (if-not (retries == 0) 'has-retries' 'none') 'has-retries'
assert-eq (if-let n = Some 10 do n + 5 else 0 end) 15
assert-eq (when-match Ok v = Ok 7 do v * 2 else 0 end) 14
assert-eq (comment do ignored-scratch-code 1 + 'x' end) ()
when (retries > 0) do
    retries := retries + 1
end
assert-eq retries 2

;; Short-circuiting optional pipelines (`|?>` and `some-pipe`), conditional pipelines (`when-pipe`),
;; polymorphic `into`, and `tap` (`warn :tap/value`)
assert-eq ({ :db { :host 'kikko.local' } } |> :db |?> :host) (Some 'kikko.local')
assert-eq (when-pipe [1, 2, 3, 4] do | true -> filter is-even | true -> map inc end) [3, 5]
assert-eq ([1, 2, 1] |> into #{}, frequencies [:a, :b, :a]) (#{1, 2}, { :a 2, :b 1 })

;; Multi-branch `cond do | ... | else -> ... end` flattens boolean chains
tier-label = n -> cond do
    | n < 10  -> :low
    | n < 100 -> :mid
    | else    -> :high
end
assert-eq (tier-label 5, tier-label 42, tier-label 500) (:low, :mid, :high)

;; `do ... end` blocks evaluate statements sequentially (separated by newlines or `;`)
;; and return the final expression
total = do
    base = 10; bonus = base * 3
    base + bonus + 2
end
assert-eq total 42
```

Mutating an immutable binding fails at compile time:

```kk,compile_fail
x = 1
x := 2
```

---

## 3. Functions, Standalone `::` Signatures, Multi-Clause Equations & Pure `|>` Pipelines

KikkoScript follows **ML-style currying** (`a b -> body`) with **data-last**
argument order, so partial application feeds pure `|>` pipelines
(`x |> f` === `f x`) with zero placeholder clutter.

Type annotations use `::` and are **always optional** — the compiler infers
full types and side effects automatically — but placing a standalone signature
line `name :: A -> B can Eff` directly above `[mut] name = ...` turns a
declaration into compiler-checked documentation. Annotated function arrows are
**pure by default**, and effectful functions declare what they can do with `can`:

- `A -> B` — takes `A`, returns `B`, and is **strictly pure** (zero effects).
- `A -> B can Eff` — takes `A`, returns `B`, and may perform `Eff`.
- `A -> B can (Eff-A, raise :err/bad, ..e)` — performs `Eff-A`, may raise `:err/bad`, plus any caller effects `e`.

```kk
;; Declare a nominal record for structured user values
record User = {
    name :: String,
    active :: Bool,
    role :: String,
}

;; Identical functions without vs. with explicit `::` type signatures.
;; `.active` and `.name` are field-accessor sections (shorthand for `u -> u.active`).
;; Unannotated (inferred automatically):
add-nums = a b -> a + b
active-names = users -> users |> filter .active |> map .name

;; Standalone `::` signatures directly above `name = ...` (no outer parens needed):
;; `{ active :: Bool, name :: String, .. }` accepts any non-opaque record with those fields.
;; No `can` clause means strictly pure by default.
add-int :: Int -> Int -> Int
add-int = a b -> a + b

active-names-typed :: List[{ active :: Bool, name :: String, .. }] -> List[String]
active-names-typed = users -> users |> filter .active |> map .name

add-ten = add-nums 10
ada = User { name = 'Ada', active = true, role = 'admin' }
bob = User { name = 'Bob', active = false, role = 'guest' }
assert-eq (add-ten 32, add-int 10 32, add-nums -5 +3) (42, 42, -2)
assert-eq (active-names [ada, bob]) ['Ada']
assert-eq (active-names-typed [ada]) ['Ada']

;; Inline parameter annotation (`n :: Int -> ...`)
double-int = n :: Int -> n * 2
assert-eq (double-int 21) 42

;; Multi-parameter currying & partial application
linear = m b x -> b + m * x
scale-ten = linear 10 0
assert-eq (scale-ten 4) 40

;; Pure curried data-last `|>` pipelines (`x |> f` === `f x`)
;; Reduce explicitly with `reduce`, or use polymorphic `sum` (`trait Arith`: `Int`, `Rat`, `Float`)
score = range 1 7
    |> filter is-even
    |> map scale-ten
    |> take 2
    |> reduce (acc n -> acc + n) 0
score-sum = range 1 7 |> filter is-even |> map scale-ten |> take 2 |> sum
assert-eq (score, score-sum) (60, 60)

slug = '  Hello World  '
    |> str-trim
    |> str-lower
    |> str-split ' '
    |> str-join '-'
assert-eq slug 'hello-world'

;; Multi-clause and guarded function equations (adjacent clauses group automatically)
fact :: Int -> Int
fact 0 = 1
fact n = n * fact (n - 1)

classify-num n if n < 0 = :negative
classify-num 0          = :zero
classify-num _          = :positive
assert-eq (fact 5, classify-num -3, classify-num 0, classify-num +7) (120, :negative, :zero, :positive)

;; Concise `#(match % do ... end)` placeholder lambda directly inside pipelines
unwrapped = [Some 10, None, Some 32] |> map #(match % do
    | Some n -> n
    | None   -> 0
end)
assert-eq unwrapped [10, 0, 32]

;; `-> expr` and `-> do ... end` are concise shorthand for zero-argument thunks `() -> ...`
lazy-answer = -> 6 * 7
lazy-block = -> do
    half = 21
    half * 2
end
assert-eq (lazy-answer (), lazy-block ()) (42, 42)
```

---

## 4. Lists, Tuples, Nominal `record`s, `:keywords`, `{ :k v }` Maps & `#{...}` Sets

KikkoScript gives each data shape its own distinct type: ordered lists
(`[1, 2, 3]`, with commas optional across newlines and concatenation via `++`),
fixed-size tuples (`(1,)` for 1-element tuples, `(1, 'a')` for pairs), declared nominal records
(`record Server-Cfg = { host :: String, port :: Int }`), first-class interned
`:keyword` and `:ns/name` atoms (`:host`, `:db/host`), bare `{ ... }`
persistent `Map` literals, and
`#{...}` persistent `Set` literals (`#{:dev, :prod}`, with compile-time
duplicate-literal detection and direct callable membership predicates). Every
collection is immutable — updating one returns a new value and never silently
mutates someone else's copy. When the compiler proves nobody else will read the
old copy again, it automatically reuses the memory in place (Perceus FBIP), so
immutable code stays fast without extra copies.

```kk
;; Lists (O(1) slices, commas optional across newlines, concatenated with `++`) and tuples
nums = [
    10
    20
    30
]
[first-item, ..tail-items] = nums
single-tuple = (42,)
assert-eq (first-item, tail-items, nth 1 tail-items, nums ++ [40], single-tuple.0) (10, [20, 30], 30, [10, 20, 30, 40], 42)

;; Declared nominal records: constant field defaults, explicit `, ..` opt-in,
;; field punning, FBIP update, and `.field` access.
record Server-Cfg = {
    host :: String,
    port :: Int = 80,
    tls :: Bool = false,
    workers :: Int = 4,
}

with-tls = cfg -> Server-Cfg { ..cfg, tls = true, port = 443 }

host = 'kikko.local'
;; Omitting defaulted fields requires explicit trailing `, ..` (closed construction
;; without `, ..` always checks every field explicitly).
base-cfg = Server-Cfg { host, .. }
prod = base-cfg |> with-tls
assert-eq (prod.host, prod.port, prod.tls, prod.workers) ('kikko.local', 443, true, 4)

;; Record destructuring (`Name { field, .. }`) & postfix whole-pattern `as` aliases:
;; `Name { host, .. } as cfg` binds both the full value and its destructured fields
;; in one step; use `{ :key val }` maps with `map-dissoc` when stripping arbitrary keys.
record Secret-Cfg = {
    secret :: String,
    host :: String,
    port :: Int,
}

redact = cfg -> Secret-Cfg { ..cfg, secret = 'REDACTED' }
Server-Cfg { host = h, port = p, .. } as cfg = prod

redacted = redact (Secret-Cfg { secret = 'tok-99', host = 'api.local', port = 443 })
assert-eq (redacted.secret, redacted.host) ('REDACTED', 'api.local')
assert-eq (cfg.host, h, p) ('kikko.local', 'kikko.local', 443)

;; First-class `:keyword` atoms and bare `{ ... }` persistent `Map` literals
;; (commas inline, optional across newlines, spread via `{ ..base, :k v }`).
defaults = {
    :host 'db.local'
    :port '5432'
}
overridden = { ..defaults, :port '6432', :user 'admin' }
;; Namespaced keyword keys in a persistent map (plus `#(...)` placeholder lambda)
db-map = { :db/host 'pg.local', :db/port '5432', :net/region 'us-east', :env 'prod' }
assert-eq (:db/host db-map, :net/region db-map, :env db-map) (Some 'pg.local', Some 'us-east', Some 'prod')
assert-eq ([1, 2, 3] |> map #(% + 1)) [2, 3, 4]
;; Keywords are callable pure lookup functions (`:key m -> Option[v]`)
assert-eq (:port overridden, :missing overridden) (Some '6432', None)
assert-eq ([defaults, overridden] |> map :port) [Some '5432', Some '6432']

;; Data-driven `select` from `std.map` with `Map-Select-Spec`
use std.map.{ select }
schema = Map-Select-Spec {
    required = [:host, :db],
    defaults = { :port '5432' },
}
sel = { :host 'db.local', :extra 'ignored' }
    |> select schema
assert-eq (:port sel.selected |> option-or '') '5432'
assert-eq sel.missing [:db]
assert-eq (map-keys sel.excess) [:extra]

;; `#{...}` set literals (spread via `#{ ..base, x }`, newline-optional commas,
;; compile-time duplicate-literal detection) and callable `Set[a] :: a -> Bool` predicates
base-envs = #{:dev, :staging}
allowed-envs = #{ ..base-envs, :prod }
assert-eq ([:dev, :qa, :prod] |> filter allowed-envs) [:dev, :prod]
assert-eq (#{1, 2, 3} 2, #{1, 2, 3} 9) (true, false)

;; Record <-> Map bridge (statically requires homogeneous values unless union-typed)
record Db-Env = { host :: String, user :: String }
env-map = record-to-map (Db-Env { host = 'db.local', user = 'admin' })
assert-eq (map-get 'user' env-map) (Some 'admin')
```

Duplicate literals inside `#{...}` sets (such as `#{:prod, :prod}` or `#{1, +1}`) are rejected at compile time:

```kk,compile_fail
#{:prod, :prod}
```

Nominal `record` patterns support `Name { field, .. }` discard only — binding a
structural rest record (`..rest`) is rejected at compile time so declared domain
records keep a closed, explicit identity (use open `{ :k v }` maps with
`map-dissoc` when stripping keys dynamically, or `Secret-Cfg { ..cfg, secret = 'REDACTED' }`
to overwrite a field safely). Unread punned fields such as `Secret-Cfg { secret, host } -> host`
also emit a static unused-variable warning in `kk check` and `kk lsp` guiding
you to write `Secret-Cfg { secret = _, host } -> host`:

```kk,compile_fail
record Secret-Cfg = { secret :: String, host :: String }
;; Compile error: nominal record patterns allow `..` discard only, not `..rest`
strip-secret = (Secret-Cfg { secret = _, ..rest }) -> rest
strip-secret (Secret-Cfg { secret = 'tok', host = 'db.local' })
```

Similarly, a `Map[Keyword, v]` requires all values to share one type `v`. Writing
a bare map literal (or calling `record-to-map`) that mixes `String` and `Int`
fails at compile time unless you opt into an explicit union value type like
`Map[Keyword, Int | String]` (covered in Section 6):

```kk,compile_fail
;; Compile error: `:host` is `String` while `:port` is `Int`, so `Map[Keyword, v]` cannot unify `v`
bad-map = { :host 'localhost', :port 5432 }
bad-map
```

---

## 5. Pattern Matching, Closed ADTs, `@pub` Modules & Static Traits

Like OCaml and Rust, KikkoScript requires every data constructor to belong to a
declared **closed algebraic data type** (`type`, checked exhaustively via
Maranget's algorithm), eliminating typo bugs statically. Core ADTs (`Option`,
`Result`, `Token-Tree`) and condition records (`Contract-Fail`, etc.) live in
`prelude.kk`, while domain types (`Tcp-*`, `Parse-Node`/`Grammar-Opts`,
`Map-Select-*`) live in on-demand `std.net`, `std.grammar`, and `std.map`.

File modules follow a **private-by-default** Rust-native disk layout (`src/lib.kk`
for library exports, `src/main.kk` for binary entrypoints, `src/net.kk` +
`src/net/http.kk` or `src/net/mod.kk` for submodules) with **zero ambient sibling
injection**: every sibling file or package requires an explicit `use db`,
`use net.http as web`, `use db.{ fetch-user, User }`, or `use db.{..}`, and
files export only what they explicitly list in `@pub { Name, local as exported }`
or `@pub use ...` (zero bare `pub` keywords scattered across declarations).
Inline `module do ... end` expressions remain available for value-level functors
(`std.ord.make-ops`) and single-file opaque vaults; like file modules, inline
`module do ... end` blocks are private by default and export only what they list in
`@pub { ... }` or `@pub use ...`.

Polymorphism uses either explicit records of functions or lexically scoped
**static single-parameter traits** (`trait` / `impl`, elaborated at compile
time into immutable dictionaries — zero runtime dispatch tables):

```kk
;; Closed recursive ADT + exhaustive `match`
type Expr =
    | Num Int
    | Add (Expr, Expr)
    | Mul (Expr, Expr)

eval = expr -> match expr do
    | Num n      -> n
    | Add (a, b) -> eval a + eval b
    | Mul (a, b) -> eval a * eval b
end
assert-eq (eval (Mul (Num 6, Add (Num 3, Num 4)))) 42

;; Explicit `@pub` encapsulation inside `module do ... end` + `use ... as ...` + static traits
fmt-demo = module do
    @pub { Describe, describe, bracket }

    ;; Private helper: inaccessible to importers outside `fmt-demo`
    wrap-pair = l r s -> "${l}${s}${r}"

    trait Describe[a] = do
        describe :: a -> String
    end
    impl Describe for Int do
        describe = n -> "Int(${n})"
    end
    impl Describe for String do
        describe = s -> "Str(${s})"
    end
    bracket = s -> wrap-pair '[' ']' s
end
use fmt-demo.{ Describe, describe, bracket as wrap-brackets }

impl Describe for List[a] where Describe[a] do
    describe = xs -> wrap-brackets (str-join ', ' (map describe xs))
end

;; Standalone constrained signatures (`Describe[a] => ...`) are optional
shout :: Describe[a] => a -> String
shout = x -> str-upper (describe x)
assert-eq (shout [1, 2]) '[INT(1), INT(2)]'

;; Implementing prelude's `To-String` powers `"${expr}"` interpolation, `std.io`, and `std.fmt`
;; (while sealed `opaque` types refuse interpolation unless they implement `To-String`)
record Tag = { label :: String }
impl To-String for Tag do
    to-string = t -> "#${t.label}"
end
assert-eq "tag=${Tag { label = 'edge' }}" 'tag=#edge'

;; Or pass a plain record-of-functions dictionary explicitly (zero trait machinery)
record Renderer[a] = { render :: a -> String }
wrap-with = dict x -> "<${dict.render x}>"
assert-eq (wrap-with (Renderer { render = n -> "v=${n}" }) 7) '<v=7>'
```

Omitting an ADT constructor in `match` is a compile-time exhaustiveness error:

```kk,compile_fail
type Color = | Red | Green | Blue
name = c -> match c do | Red -> "r" | Green -> "g" end
name Red
```

---

## 6. Opt-In Union Types, Singleton `:keywords` & Occurrence Typing (Hybrid B)

Rust requires wrapping heterogeneous values in a nominal `enum` (`Val::Int(443)`).
Clojure skips wrappers and puts raw values straight into open maps. KikkoScript
takes **Scala 3 (Dotty)'s** middle path (**Hybrid B**):

- Unannotated code stays **strict Hindley-Milner** (accidental `if c do 443 else "8080" end` fails immediately).
- Annotating a union `A | B` opts into **untagged set-theoretic unions** (open heterogeneous maps without wrapper enums), narrowed safely via flow-sensitive `is-*` occurrence typing and Castagna subtraction.
- Singleton `:keyword` unions (`:prod | :dev`) also check exhaustively with zero wildcard boilerplate.

```kk
;; Heterogeneous config map with zero nominal wrapper boilerplate
type Fact-Val = Bool | Int | String | List[String]

;; Bidirectional checking lifts bare `{ :k v }` straight into `Map[Keyword, Fact-Val]`
cfg :: Map[Keyword, Fact-Val] = {
    :host 'kikko.local'
    :port 443
    :tls true
    :tags ['nix', 'edge']
}

;; Flow-sensitive narrowing (`is-*`, `not`, `and`) + Castagna structural subtraction:
;; no dummy `_` catch-all needed because the checker proves every union member is handled.
render-fact = (v :: Fact-Val) -> match v do
    | true             -> 'true'
    | false            -> 'false'
    | [..xs]           -> str-join ',' xs
    | n if is-int n    -> to-string n
    | s if is-string s -> s
end

assert-eq (:port cfg |> map-option render-fact) (Some '443')
assert-eq (:tags cfg |> map-option render-fact) (Some 'nix,edge')

;; Exhaustive singleton `:keyword` unions (`:prod | :dev` needs no wildcard arm)
type Env-Tier = :prod | :dev

tier-port :: Env-Tier -> Int
tier-port = env -> match env do
    | :prod -> 443
    | :dev  -> 8080
end
assert-eq (tier-port :prod, tier-port :dev) (443, 8080)

;; Conjunctive `and` / `not` occurrence narrowing in `if`
score-val = (x :: Int | String) ->
    if is-string x and str-len x > 0 do
        str-len x
    else if not (is-string x) do
        x + 1
    else
        0
    end
assert-eq (score-val 'kikko', score-val 41, score-val '') (5, 42, 0)
```

Accidental unannotated branch mismatches and un-narrowed union ops are rejected statically:

```kk,compile_fail
bad = flag -> if flag do 443 else "8080" end
bad
```

```kk,compile_fail
pick :: Bool -> Int | String
pick = flag -> if flag do 42 else "oops" end
(pick false) + 1
```

---

## 7. Values, Not Places: Open Maps, Qualified Keywords, Callable Sets & `std.stream`

When modeling configuration trees, telemetry events, or multi-domain state that
evolves independently across subsystems, baking everything into rigid closed
classes couples unrelated parts of your program together. KikkoScript pairs
**values-first, open-data ergonomics** with full static type checking and zero
intermediate list allocations across six orthogonal pieces:

1. **Immutable snapshots & `Eq`-gated value equality (`==` / `!=`)**: Updating a map, set, or list returns a brand-new value while leaving earlier snapshots intact; `==` and `!=` are gated statically by prelude `trait Eq` (honoring custom `impl Eq` while lowering canonical built-ins and non-opaque structural values directly to structural equality, and rejecting closures, `Secret-Bytes`, and sealed `opaque` types without an exported `impl Eq`).
2. **Namespaced `:ns/name` keywords** (`:svc/name`, `:net.tls/mode`, `:http/port`, `:audit/owner`): Multiple subsystems can share a flat open map without key collisions, inspect namespaces via `keyword-ns` / `keyword-name`, and call any keyword directly as a map lookup (`:svc/env svc -> Option[v]`).
3. **Open persistent `{ :ns/key val }` maps + Hybrid B unions**: `Map[Keyword, String | Int | Keyword]` holds heterogeneous domain facts without wrapper-enum boilerplate while still checking every branch statically via occurrence typing (`is-keyword`, `is-int`, `is-string`).
4. **Nominal-to-open bridge (`record-keys`, `record-has`, `record-to-map`)**: Keep closed nominal `record`s where invariants are fixed, and lift them into open persistent maps at serialization, audit, or schema-checking boundaries.
5. **Data-driven boundary schemas & nested paths (`std.map`)**: Selection specs (`Map-Select-Spec`) are plain first-class values passed to `select` (strict allowlist + defaults + `missing` + `excess`) or `select-all` (open-world accretion: keeps unknown downstream keys while filling defaults and listing `missing` required keys), alongside `get-in`, `assoc-in`, and `update-in`.
6. **Callable `#{...}` sets (`Set[a] <: a -> Bool`) & single-pass `std.stream` transducers**: Sets plug directly into `filter` and `std.stream.filtering` as predicates; `std.stream` composes `filtering`, `keeping`, `mapping`, `deduping`, and `taking` into one zero-allocation push-fold pass — and `sink-both` + `sink-map` compute multiple aggregates in that same pass, reusable over both lists and `std.concurrency` queues (`collect-queue`).

```kk
use std.map.{ select, select-all, get-in, assoc-in, update-in }
use std.stream.{
    collect, collect-raw, then-flow, filtering, mapping, deduping, taking,
    sink-both, sink-map, to-list, to-sum, to-product, to-count
}

type Svc-Val = String | Int | Keyword
type Svc = Map[Keyword, Svc-Val]

;; 1. Immutable snapshots + domain-qualified `:ns/name` keywords
base-svc :: Svc = {
    :svc/name   'edge-api'
    :svc/env    :env/prod
    :http/port  443
    :svc/weight 50
}
;; Persistent update returns a new value; `base-svc` stays untouched
staged-svc :: Svc = base-svc
    |> map-assoc :svc/env (:env/staging :: Svc-Val)
    |> map-assoc :http/port (8443 :: Svc-Val)
    |> map-dissoc :svc/weight
assert-eq (:svc/env base-svc, :svc/env staged-svc) (Some :env/prod, Some :env/staging)
assert-eq (map-has :svc/weight base-svc, map-has :svc/weight staged-svc) (true, false)
;; Structural value equality: independently built maps with the same entries are `==`
expected-staged :: Svc = { :svc/name 'edge-api', :svc/env :env/staging, :http/port 8443 }
assert-eq staged-svc expected-staged

;; 2. Nominal-to-open bridge: closed typed `record` lifted cleanly into an open `Map`
record Endpoint = { host :: String, port :: Int, tls :: Bool }
ep = Endpoint { host = 'api.internal', port = 443, tls = true }
ep-map :: Map[String, String | Int | Bool] = record-to-map ep
assert-eq (record-has 'tls' ep, count (record-keys ep), map-get 'port' ep-map) (true, 3, Some 443)

;; 3. Open persistent maps + callable `#{...}` sets + single-pass `std.stream` transducers
services :: List[Svc] = [
    base-svc
    { :svc/name 'canary',   :svc/env :env/staging, :http/port 8443, :svc/weight 20 }
    { :svc/name 'canary',   :svc/env :env/staging, :http/port 8443, :svc/weight 20 }
    { :svc/name 'sandbox',  :svc/env :env/dev,     :http/port 8080, :svc/weight 10 }
    { :svc/name 'billing',  :svc/env :env/prod,    :http/port 9443, :svc/weight 30 }
]

;; Callable `#{...}` set used directly as a membership predicate (`Set[a] <: a -> Bool`)
live-envs = #{:env/prod, :env/staging}
is-live = (svc :: Svc) -> match :svc/env svc do
    | Some env if is-keyword env -> live-envs env
    | _                          -> false
end

service-weight = (svc :: Svc) -> match :svc/weight svc do
    | Some w if is-int w -> w
    | _                  -> 0
end

service-label = (svc :: Svc) -> match :svc/name svc do
    | Some name if is-string name -> name
    | _                           -> 'unknown'
end

;; Single-pass fused push-fold pipeline: drop non-live entries, collapse adjacent
;; duplicates, cap at 3 entries, and compute names + `(total-weight, count)` in ONE pass
live-flow = filtering is-live |> then-flow deduping |> then-flow (taking 3)
stats-sink = sink-both (mapping service-weight to-sum) to-count
    |> sink-map ((total, n) -> (total, if n == 0 do 0 else total / n end))
dual-sink = sink-both (mapping service-label to-list) stats-sink
(live-names, (total-weight, avg-weight)) = services |> collect dual-sink live-flow
assert-eq (live-names, total-weight, avg-weight) (['edge-api', 'canary', 'billing'], 100, 33)
;; `to-sum` and `to-product` are polymorphic over `trait Arith` (`Int`, `Rat`, `Float`, custom impls)
assert-eq (collect-raw (sink-both to-sum to-product) [1.5, 2.0]) (3.5, 3.0)

;; 4. Nested persistent path reads and updates via `std.map`
type Leaf = String | Int
cluster :: Map[Keyword, Map[Keyword, Leaf]] = {
    :net/ingress { :net.tls/mode 'strict', :http/port 443 }
    :db/primary  { :db/host 'pg.internal', :db/pool 16 }
}
bumped = cluster
    |> assoc-in [:net/ingress, :net.tls/mode] 'mutual-tls'
    |> update-in [:db/primary, :db/pool] 8 #(match % do
        | n if is-int n -> n * 2
        | _             -> 8
    end)

;; Original `cluster` snapshot is unaffected while `bumped` carries both updates
assert-eq (get-in [:net/ingress, :net.tls/mode] cluster) (Some 'strict')
assert-eq (get-in [:net/ingress, :net.tls/mode] bumped) (Some 'mutual-tls')
assert-eq (get-in [:db/primary, :db/pool] bumped) (Some 32)
assert-eq (keyword-ns :net.tls/mode, keyword-name :net.tls/mode) (Some 'net.tls', 'mode')

;; 5. Data-driven boundary schemas: strict (`select`) vs. open-world (`select-all`)
ingress-schema = Map-Select-Spec {
    required = [:net.tls/mode]
    defaults = { :http/retries '3' }
}
raw-ingress = { :net.tls/mode 'strict', :audit/owner 'platform' }

;; Strict allowlist: tracks unexpected `:audit/owner` in `excess`
strict-res = select ingress-schema raw-ingress
assert-eq (:http/retries strict-res.selected, strict-res.missing, map-keys strict-res.excess) (Some '3', [], [:audit/owner])

;; Open-world accretion: fills defaults and checks required keys while preserving
;; `:audit/owner` untouched for downstream consumers
open-res = select-all ingress-schema raw-ingress
assert-eq (:http/retries open-res.selected, :audit/owner open-res.selected, open-res.missing) (Some '3', Some 'platform', [])
```

---

## 8. Boundary Contracts (`where`), `opaque type` / `opaque record` & Castagna Intersections

**Nickel** attaches runtime contracts to data schemas; **Raku** defines refined
subsets (`subset Port of Int where 1..65535`). KikkoScript's `where` contracts
work on both `type` aliases and declared `record`s, pair with `opaque type` /
`opaque record` module sealing, and lower to recoverable `:std/contract-failed`
conditions (carrying `Contract-Fail { contract, value }` with a `:use-value`
restart and zero new VM opcodes):

```kk
;; Like Raku `subset Port of Int where 1..65535`, sealed inside a module:
;; validated once at `make`, so external consumers stay strictly pure (`Port -> Int`).
;; Annotated arrows are pure by default; `can Condition` marks the validation boundary.
net = module do
    @pub { Port, make, raw }
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535

    ;;; Takes an Int, validates the `where` range contract to produce a sealed Port,
    ;;; and may raise `Condition` (`:std/contract-failed`) if `n` is out of range.
    make :: Int -> Port can Condition
    make = n -> Port { value = n }

    ;;; Takes an already-validated Port and reads its Int; no `can` guarantees zero effects.
    raw :: Port -> Int
    raw = p -> p.value
end
use net.{ Port, make, raw }

fmt-port :: Port -> String
fmt-port = p -> ":${raw p}"
assert-eq (fmt-port (make 8080)) ':8080'

;; Nominal record boundary contract (`record ... where pred`)
record Port-Range = { lo :: Int, hi :: Int } where r -> r.lo <= r.hi
valid-range = Port-Range { lo = 8000, hi = 9000 }
assert-eq (valid-range.lo, valid-range.hi) (8000, 9000)

;; Ad-hoc regex contracts (`where /.../`) + recoverable `:use-value` restart
type Zip = String where /^ \d ** 5 $/

recovered = do
    on-raise err do
        | :std/contract-failed info if is-record info ->
            err.restart :use-value (match map-get 'contract' (record-to-map info) do
                | Some 'Zip' -> '00000'
                | _          -> ''
            end)
    end
    z :: Zip = 'not-a-zip'
    z
end
assert-eq recovered '00000'
```

Forging a sealed `opaque type` (or `opaque record`) outside its defining module
fails at compile time:

```kk,compile_fail
ids = module do
    @pub { User-Id, make }
    opaque type User-Id = | User-Id Int
    make = (n :: Int) -> User-Id n
end
use ids.{ User-Id }
User-Id 99
```

For precise lookup tables (similar to Raku `multi sub` literal overloads),
functions support zero-duplication **`name :: multi`** Castagna multi-dispatch
blocks (synthesizing the exact intersection signature directly from the `| pat -> body`
arms, with optional recited `name | pat -> body` layout selectable via `[fmt] multi-recite-name`
in `Umibudo.toml`) as well as **adjacent stacked `name :: ...` overload declarations**
with singleton literals (`:http`, `'http'`, `80`) and `not A` negation:

```kk
default-port :: multi
    | :http -> 80
    | :https -> 443
    | :ssh -> 22
    | (_ :: Keyword) -> 8080

p-http :: 80    = default-port :http
p-https :: 443  = default-port :https
p-other :: 8080 = default-port :grpc
assert-eq (p-http, p-https, p-other) (80, 443, 8080)
```

With explicit stacked signatures, dropping an arm so `:https` silently falls
through to `_ -> 8080` violates the `:https -> 443` contract and is rejected at
compile time with multi-span diagnostics:

```kk,compile_fail
default-port :: :http -> 80
default-port :: :https -> 443
default-port :: (Keyword & not :http & not :https) -> 8080
default-port = scheme -> match scheme do
    | :http -> 80
    | _     -> 8080
end
```

---

## 9. Algebraic Effects (`effect`, `on-effect`, `handler`, Shell-Free `std.os.cmd`)

Algebraic effects are the heart of KikkoScript — they replace ambient IO,
global mutable state, dependency injection frameworks, and `async` coloring with
one mechanism: **a typed, resumable exception**.

1. `effect Name` declares a **generative** effect operation (two modules defining `effect Read` get isolated IDs).
2. Calling `Name payload` suspends the current call stack up to the nearest enclosing `on-effect [k] do ... end` or `handle <expr> with [k] do ... end` matching `Name`.
3. Binding `k` exposes an explicit capability record `{ resume, restart, try-restart, has-restart, restarts, decline }`. Calling **`k.resume value`** jumps right back into the suspended call site with `value`; omitting it aborts cleanly and unwinds inner `defer`s LIFO.
4. **`handler [k] do ... end`** builds a first-class reusable handler value (`(() -> a can (Handled, ..e)) -> a can e`) that composes with `-> do ... end` thunks, `|>`, and `then-handle`.
5. The type checker tracks every unhandled effect in the function's **effect row** (`() -> String can Ask-Config` vs. pure `() -> String`). Handling an effect removes it from the row. Reusable effect groups can be named structurally with `effect Net-IO = (Tcp-Open, Tcp-Write, Tcp-Close)`.
6. **Shell-free subprocess macros (`std.os.cmd` / `std.os.cmd-in`)** expand directly to `Exec-Proc (Proc-Req { argv = [...], cwd = ..., stdin = Stdin-Bytes (bytes-empty ()), env = None, timeout-ms = None })` — converting each list element via static `To-String` (preserving `..spread` lists), using zero `/bin/sh -c`, sealed by default in `Host::sandbox`, and mockable via `on-effect`.

```kk
;; 1. Dependency injection & capability mocking:
;; Use `on-effect k do ... end` at the top of a block for one-off handling, or
;; `handler k do ... end` when you want a reusable first-class handler value for `|>`.
effect Ask-Config

build-url :: () -> String can Ask-Config
build-url = -> do
    host = Ask-Config :host
    port = Ask-Config :port
    "https://${host}:${port}"
end

with-prod-cfg = handler k do
    | Ask-Config :host -> k.resume 'api.kikko.dev'
    | Ask-Config :port -> k.resume '443'
    | Ask-Config _     -> k.resume 'unknown'
end
assert-eq (build-url |> with-prod-cfg) 'https://api.kikko.dev:443'

;; 2. Generative isolation: `m1.Read` and `m2.Read` never collide
m1 = module do
    @pub { Read, get }
    effect Read
    get = -> Read ()
end
m2 = module do
    @pub { Read, get }
    effect Read
    get = -> Read ()
end

both = do
    on-effect k do | m2.Read () -> k.resume 32 end
    on-effect k do | m1.Read () -> k.resume 10 end
    m1.get () + m2.get ()
end
assert-eq both 42

;; 3. Pure state with zero `mut` via prelude's `run-state` + `(-> do ... end)` thunk
(total, final-state) = run-state 10 (-> do
    a = get-state ()
    modify-state (s -> s * 3)
    b = get-state ()
    put-state (b + 1)
    a + b
end)
assert-eq (total, final-state) (40, 31)

;; 4. Hygienic shell-free subprocesses (`std.os.cmd` / `std.os.cmd-in`) expand directly
;; to `Exec-Proc (Proc-Req { argv, cwd, ... })`: zero `/bin/sh -c`, sealed by default
;; in `Host::sandbox`, mockable via `on-effect`, and immune to shell injection.
use std.os.{ cmd, cmd-in }
arg = "a'b; echo injected"
cwd-to-opt = cwd -> match cwd do
    | Some (Cwd-Path p) -> Some p
    | _ -> None
end
captured = do
    on-effect do
        | Exec-Proc req -> (req.argv, cwd-to-opt req.cwd)
    end
    _ = cmd ['echo', arg, 42]
    ([], None)
end
captured-in = do
    on-effect do
        | Exec-Proc req -> (req.argv, cwd-to-opt req.cwd)
    end
    _ = cmd-in '/tmp' ['ls', '-la']
    ([], None)
end
assert-eq captured (['echo', "a'b; echo injected", '42'], None)
assert-eq captured-in (['ls', '-la'], Some '/tmp')
```

---

## 10. Common Lisp Conditions, Restarts & `defer` (`on-restart`, `on-raise`)

Exceptions unwind the stack *before* the caller can inspect the problem.
Like **Common Lisp** (`restart-case` / `handler-bind`), KikkoScript separates
low-level **mechanism** (`on-restart do | :name ... end` offers `:keyword`
recovery strategies; `raise :ns/name payload` and advisory `warn :ns/name payload`
signal first-class `(:tag, payload)` conditions tracked individually in the effect
row as `can raise :ns/name` / `can warn :ns/name`) from high-level **policy**
(`on-raise [err] do | ... end` at the top of a `do ... end` block chooses
`err.restart`, `err.try-restart`, `err.decline ()`, or direct abort, with full
`if` guard support and zero wrapper nesting).
Like **Go**, `defer` runs cleanups in LIFO order — even when a handler aborts
or invokes a restart:

```kk
;; Low-level parser declares recovery mechanisms flat at the top of its block.
;; Multiple conditions list as `can raise (:net/empty-input, :net/invalid-port)`,
;; or `can (raise :net/invalid-port, ..e)` when polymorphic over additional outer effects.
parse-port :: String -> Int can raise :net/invalid-port
parse-port = raw -> do
    on-restart do
        | :use-value fallback -> if is-int fallback do fallback else -1 end
        | :skip               -> -1
    end
    match parse-int raw do
        | Ok n  -> n
        | Err _ -> raise :net/invalid-port { :raw raw }
    end
end

;; Policy 1: patch bad entries in place without unwinding `map`
defaulted = do
    on-raise err do
        | :net/invalid-port _ -> err.try-restart :use-value 8080 []
    end
    map parse-port ['80', 'oops', '443']
end
assert-eq defaulted [80, 8080, 443]

;; Policy 2: skip bad entries with a `:skip` restart, then filter sentinels
skipped = do
    on-raise err do
        | :net/invalid-port _ -> err.restart :skip ()
    end
    map parse-port ['80', 'oops', '443']
end |> filter (p -> p >= 0)
assert-eq skipped [80, 443]

;; Prelude handler + `(-> ...)` thunk + LIFO `defer` on abort
assert-eq ((-> first []) |> with-default 99) 99

mut log = []
caught = do
    on-raise do
        | :demo/stop msg -> if is-string msg do msg else '' end
    end
    defer do log := [..log, 'outer'] end
    inner = -> do
        defer do log := [..log, 'inner'] end
        raise :demo/stop 'halted'
        'unreachable'
    end
    inner ()
end
assert-eq (caught, log) ('halted', ['inner', 'outer'])
```

---

## 11. Structured Concurrency (`std.concurrency`, Zero New VM Opcodes)

KikkoScript's `std.concurrency` (inspired by Python's **Trio** nurseries and
written 100% in pure `.kk` on top of algebraic effects) scopes every task to a
lexical `scope`:

- No child task can outlive `scope`.
- Tasks inside the same `scope` can return different types.
- Sibling failure or losing a `race` cancels peers cooperatively and runs their `defer`s LIFO.
- Mutual `await` or empty-queue waits raise `:std/scope-deadlock` instead of hanging.

```kk
use std.concurrency.{ scope, fork, await, yield, race, make-queue }

;; Heterogeneous typed `fork` / `await`
(n, msg) = scope (s -> do
    t-num = fork s (-> do
        yield s
        40 + 2
    end)
    t-str = fork s (-> do
        yield s
        'ready'
    end)
    (await s t-num, await s t-str)
end)
assert-eq (n, msg) (42, 'ready')

;; `race`: faster branch wins; loser is cancelled and runs its `defer`s LIFO
mut cleanup = []
winner = race (s -> do
    defer do cleanup := [..cleanup, 'closed'] end
    yield s
    yield s
    'slow'
end) (s -> do
    yield s
    'fast'
end)
assert-eq (winner, cleanup) ('fast', ['closed'])

;; Bounded backpressure queue + real deadlock detection
items = scope (s -> do
    q = make-queue s 2
    _ = fork s (-> do
        q.send 10
        q.send 20
        q.close ()
    end)
    reader = fork s (-> do
        drain = acc -> match q.recv () do | Some v -> drain [..acc, v] | None -> acc end
        drain []
    end)
    await s reader
end)
assert-eq items [10, 20]
```

---

## 12. Hygienic Macros, Raku `grammar` Blocks & Ad-Hoc `/regex/`

Two more facilities are built straight into the language when you need DSLs or
structured text parsing:

```kk
;; Hygienic token-tree macros (`lex -> read -> expand -> parse -> typecheck`):
;; `tmp` inside `quote do ... end` never captures the caller's `tmp`, `..$args` splices
;; tokens, and free helper references inside module macros auto-qualify like Clojure.
macro add-ten = [expr] -> quote do
    tmp = $expr
    tmp + 10
end
tmp = 32
assert-eq (add-ten tmp) 42
assert-eq tmp 32
```

```kk
;; Ad-hoc Raku `/regex/` literals (with inline `:adverbs`, `;;` line comments, and
;; `'...'` literals avoiding `\/` escapes; quote literal `;` as `';'`, `\;`, or `<[;]>`).
;; Ruby whitespace disambiguation keeps `a / b` division distinct from `regex-match /pat/ s`.
assert-eq (regex-match /:i cat ;; case-insensitive/ 'CAT' |> map-option .text) (Some 'CAT')
assert-eq (regex-match /^'/nix/store/' <[a..z0..9]>+/ '/nix/store/abc123' |> map-option .text) (Some '/nix/store/abc123')
;; Raku S05 conjunction (`&` declarative, `&&` sequential) and goal matching (`~`)
assert-eq ('abc12' ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/) true

;; Zero-dep Raku `grammar Name do ... end` blocks (`token` = ratchet, `rule` = ratchet + sigspace,
;; `regex` = backtracking, `flags #{:a}` grammar-level strict ASCII, in-body `:a`/`:!a`/`:i`/`:!i`
;; modifiers, `;;` line comments, S05 LTM `|` vs. `||`, conjunction `&` vs. `&&`, goal matching `~`,
;; `::` cuts, custom `<ws>`, parameterized rules), `..Base` spread composition, `Name.rule`
;; exports, and pure `Actions`.
grammar Base-Ini do
    flags #{:a}

    rule pair {
        ;; Match `key = digits` with cut after `=`
        $<k>=<ident> '=' :: $<v>=<digit>+
    }
    token prose { :!a <alpha>+ }
    rule top  { ^ <pair>+ $ }
end

grammar Hdr-Mixin do
    flags #{:a}

    rule hdr { '[' ~ ']' $<name>=<ident> }
end

grammar Ini do
    flags #{:a}

    ..Base-Ini
    ..Hdr-Mixin
    rule top { ^ <hdr> <pair>+ $ }
end

assert-eq (regex-match Ini.hdr '[net]' |> map-option .text) (Some '[net]')

record Ini-Actions = {
    pair :: Action-Ctx[String] -> String,
    hdr :: Action-Ctx[String] -> String,
    top :: Action-Ctx[String] -> String,
}

actions = Ini-Actions {
    pair = ctx -> (ctx.captures |> map-get 'k' |> option-or '') ~ '=' ~ (ctx.captures |> map-get 'v' |> option-or ''),
    hdr = ctx -> '[' ~ (ctx.captures |> map-get 'name' |> option-or '') ~ ']',
    top = ctx -> ctx.children-made |> map .1 |> str-join ' ',
}
use std.grammar.{ parse-with-result }
parsed = "[net]\nport = 443" |> parse-with-result Ini 'top' actions (_ -> '')
assert-eq parsed (Ok '[net] port=443')
```

See [Language Reference — Differences From Raku](./reference.md#differences-from-raku) for a full list of intentional differences between KikkoScript's lex-time S05 subset and full Raku (no runtime interpolation or embedded code blocks, `;;` comments, pure record grammars + post-parse `Actions`, bounded ReDoS limits).

---

## 13. Embedding in Rust & Comparing with Lua

Once you know the language, if you are already familiar with embedding Lua via
`mlua`, here is how KikkoScript's Rust host API maps onto those concepts
(`Inject::ty()`, `#[derive(Effect)]`, `Host::sandbox`, and `.on_condition`):

| Concept | Lua (`mlua`) | KikkoScript (`kikkoscript`) |
|---|---|---|
| Comments | `-- line`, `--[[ block ]]` | `;;` line (including inside `/regex/`, `grammar`, and `.ii`), `;;;` / `;;;;` doc-comment, `#_` discard |
| Bindings | `local x = 1` (mutable by default) | `x = 1` (immutable), `mut x = 1` and `x := 2` |
| Blocks | `do ... end`, `function ... end` | `do ... end` everywhere; `-> do ... end` thunks |
| Indexing | 1-based (`t[1]`) | 0-based (`list-get 0 xs`, raising `nth 0 xs`) |
| Tables vs. Data | One mutable `table` for arrays + maps | Distinct immutable `List[a]`, `record Name = { ... }`, `{ :k v }` `Map`, `#{...}` `Set`, `:keyword` |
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
        // when a scalar `where` contract raises a condition offering `:use-value`,
        // dev mode patches the port in place without unwinding the script; prod aborts.
        .on_condition(move |eff| {
            if !strict_prod && eff.restarts().iter().any(|r| r == "use-value") {
                Some(Ok(ResumeSignal::InvokeRestart(
                    "use-value".into(),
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
record Secret-Req = { key-name :: String }
record Service-Spec = {
    service-name :: String,
    listen-port :: Int,
    secret-uri :: String,
}

;; In dev (`strict_prod = false`), Rust's `.on_condition` catches `:std/contract-failed`
;; and invokes `:use-value 8080` in place; in prod, this aborts cleanly.
port :: Port = 99999
token = Fetch-Secret (Secret-Req { key-name = "edge-api" })
Service-Spec { service-name = slugify "Edge-Gateway", listen-port = port, secret-uri = token }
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

See [`docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`](./learn-kikkoscript-rust-ffi-in-y-minutes.md) for the hands-on Rust FFI & conditions tie-in mini-tutorial, and [`docs/embedding-rust.md`](./embedding-rust.md) for the complete host reference.

---

## 14. KikkoScript vs. Rust (Side-by-Side Reference)

In the spirit of Andreas Rossberg's classic SML vs. OCaml guide — Rust is the
systems host; KikkoScript is the sandboxed functional guest:

| Dimension | Rust | KikkoScript |
|---|---|---|
| **Primary Role** | Ahead-of-time systems host language | `#![no_std]` embeddable scripting & policy guest |
| **Memory & Safety** | Affine ownership, borrow checker, explicit `unsafe` escape hatch | `#![forbid(unsafe_code)]`; immutable CoW `Arc` + static last-use Vaporization (`Opcode::Move`) |
| **Bindings & Mutability** | `let x = 1;`, `let mut y = 2; y = 3;` | `x = 1`, `mut y = 2`, `y := 3` |
| **Numbers** | `i8..i128`, `u8..u128`, `f32`, `f64` | 64-bit `Int`, wrapping `u64-*`, `Float`, exact 128-bit `Rat` (`0.1 + 0.2 == 0.3`) |
| **Type Inference** | Local Hindley-Milner; function signatures require explicit types | Global HM + Leijen/Rémy open rows + Koka effect rows; optional standalone `::` signatures |
| **Records / Maps** | Nominal `struct User { ... }` (closed) + `BTreeMap` | Declared nominal `record Name = { f :: T = default, ... }` with explicit `Name { f = v, .. }` default fill, FBIP `Name { ..r, k = v }`, and `Name { k, .. }` patterns, plus `:ns/name` keywords, `#{...}` sets (duplicate-literal checked), `{ :k v }` persistent `Map`s, and `#_` discard |
| **Sum Types & Unions** | Nominal closed `enum` (`Val::Int(i64)`) | Mandatory declared `type` ADTs (`Option`/`Result` in prelude) + opt-in untagged `A \| B` unions (with optional leading `\|`) + `:prod \| :dev` singletons + stacked `::` & `multi` intersections |
| **Refinement / Validation** | Newtype wrappers + smart constructors | `opaque type` / `opaque record` + Nickel/Raku `where` boundary contracts (predicates or `/regex/`) |
| **Error Handling** | `Result<T, E>` + `?`, panics for unrecoverable bugs | `Option`/`Result` + Common Lisp `raise`/`warn`/`on-restart`/`on-raise` (`:ns/name` conditions, `:keyword` restarts, row-typed `can raise :tag`) |
| **Side Effects & IO** | Ambient via `std` (untracked in types) | Zero ambient IO; generative `effect` + `on-effect`/`handle`/`handler` tracked in pure-by-default effect rows (`A -> B` vs. `A -> B can Eff`) + shell-free `std.os.cmd` / `cmd-in` / `exec-proc` |
| **Polymorphism** | Multi-param `trait`, associated types, global coherence + orphan rules | First-class records of functions + lexical static single- and multi-parameter `trait`/`impl` with effect-row capture |
| **Modules & Sealing** | Compile-time `mod` / `pub` / `use` crate graph; private struct fields | Private-by-default `.kk` files with `@pub { ... }` / `@pub use ...`, Rust-native `src/lib.kk` + `src/net.kk`/`src/net/http.kk`, zero ambient siblings, explicit `use`, plus inline `module do ... end` for functors and single-file `opaque` vaults |
| **Concurrency** | `std::thread`, `Send`/`Sync`, `async`/`await` + external executor (`tokio`, `smol`) | `Send` fibers + pure-`.kk` `std.concurrency` (`scope`/`fork`/`await`/`race`/`make-queue`) + `std.supervisor` + host `par_call` |
| **Macros** | `macro_rules!` + external proc-macro crates | Pure compile-time token-tree `macro` + hygienic `quote do ... end` (`$x`, `..$xs`) |
| **Strings & Regex** | `&str`/`String` (UTF-8); regex via external `regex` crate | `"""`/`'''` multi-quote dedenting, `${expr}` / `${= expr =}` interpolation via prelude `To-String` (`to-string`), strict `~` (strings) / `++` (sequences) / `+`,`-` (numeric) with whitespace-sensitive spacing, `str-concat`, universal `inspect`, `std.fmt` builders, trait-extensible `~~` & `std.pred` (`Accepts`), Unicode 17.0 `str-graphemes`/`str-display-width`; callable `/regex/` (`;;` comments, `Regex <: String -> Bool`) + `grammar Name do ... end` |
| **CLI, TUI & Packaging** | `clap` / `ratatui` / `cargo build` | `#!` shebangs, on-demand `std.io`/`std.cli`/`std.term`/`std.path`, and `kk build` standalone verified `.kkb` v2 executables |
| **Resource Sandboxing** | OS processes / cgroups / WASM | Built-in VM `step_budget`, `max_frames`, `memory_budget`, jailed `Host` capabilities |

---

## Where to Go Next

- **Architecture & Invariants**: [`ARCHITECTURE.md`](../ARCHITECTURE.md) (crate DAG, compiler pipeline, layout and safety invariants)
- **Standard API & Conditions**: [`docs/api.md`](./api.md) (every built-in, prelude function, condition, restart, and all 19 on-demand `std.*` modules, including `std.crypto`)
- **Language Reference**: [`docs/reference.md`](./reference.md) (normative grammar, precedence, effects, stdlib, `kk run`, `kk build`, and Umibudo workspaces)
- **Rust FFI & Conditions Mini-Tutorial**: [`docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`](./learn-kikkoscript-rust-ffi-in-y-minutes.md) (data-only `kikkoscript-common` derives, `HostModule`, crate tie-in with KikkoScript conditions & restarts, async supervision)
- **Rust Embedder's Guide**: [`docs/embedding-rust.md`](./embedding-rust.md) (`Host`, `CompileConfig`, `SandboxConfig`, `Inject`, `Effect`, `.kkb` v2 bytecode, `kikkoscript::ii`, `kikkoscript::json`, replay, async, `par_call`)
- **Stability Contract**: [`docs/stability.md`](./stability.md) (SemVer, editions, `.kkb` v2 bytecode versioning, MSRV `1.82`)
- **Style & Naming**: [`docs/style-guide.md`](./style-guide.md) (kebab-case, Title-Kebab, `:keywords`, ML Curried Data-Last)
- **Type System Spec**: [`docs/bidirectional-types.md`](./bidirectional-types.md) (1-page Hybrid B & Castagna reference)
- **Standard Prelude**: [`crates/kikkoscript/src/prelude.kk`](../crates/kikkoscript/src/prelude.kk) (zero-`mut`, pure `.kk`)
- **CLI**: `kk new`, `kk init`, `kk add`, `kk update`, `kk tree`, `kk clean`, `kk run`, `kk build`, `kk check --json`, `kk test`, `kk fmt`, `kk doc`, `kk repl`, `kk lsp`, `kk debug-grammar`, `kk fetch`, `kk lock`
