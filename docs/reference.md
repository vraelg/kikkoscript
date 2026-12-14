# KikkoScript Language Reference

This manual is the concise, normative reference for KikkoScript syntax, static semantics, effects, macros, and core libraries. Every `kk` fenced block in this document is executed as a live doctest via `kk test docs/reference.md`. For the complete catalog of built-ins, prelude functions, `std` modules, and built-in conditions/restarts, see [`docs/api.md`](./api.md).

## 1. Lexical Structure

- **Comments**: Line comments follow standard Lisp semicolon conventions: `;` for trailing end-of-line comments and `;;` for ordinary standalone line comments (keeping `#` completely free outside strings). Documentation comments use `;;;` (attached to the following declaration) and `;;;;` (file/module-level header comments); both may contain fenced `kk` doctests executed by `kk test`, are extracted alongside inferred/annotated signatures into Markdown by `kk doc`, and appear in `kk lsp` hovers and signature help.
- **Identifiers**: Lowercase or Unicode kebab-case (`parse-json`, `user-id`, `π`). Internal hyphens are part of an identifier when bordered by identifier characters (`a-b` is one identifier; `a - b` is subtraction).
- **Nominal Labels & Type Names**: `Title-Kebab` identifiers beginning with an uppercase letter (`Ok`, `Err`, `Use-Value`, `Empty-List`, `Int`, `String`).
- **Numbers**:
  - Signed 64-bit integers (`42`, `1_000_000`, `0xff`, `0b1010`, `0o755`)
  - Exact decimal rationals (`0.1`, `19.99`, `1/3` via exact arithmetic; default to `Rat`, or lower to IEEE-754 `Float` when constrained by a `Float` annotation or `Float` operand)
  - Explicit IEEE-754 floats (`1.5e2`, `to-float 3`)
- **Strings & Raku Quotes**:
  - Double-quoted strings `"hello #{name}"` support backslash escapes (`\n`, `\r`, `\t`, `\\`, `\"`, `\u{...}`) and `#{expr}` or `#{= expr =}` interpolation.
  - Single-quoted strings `'raw text'` disable interpolation (`\'` and `\\` escapes only).
  - Raku quoting forms: `q{...}` (raw balanced), `qq{...}` (interpolated balanced), `q:to/END/` and `qq:to/END/` (de-indented heredocs), `rx{...}` (Raku S05 regex literals), `qx{...}` and `qqx{...}` (capability-gated shell execution via `Exec-Shell`).

```kk
assert-eq (0.1 + 0.2 == 0.3) True
assert-eq "val=#{1 + 2}" "val=3"
assert-eq 'literal #{1 + 2}' "literal \#{1 + 2}"
```

## 2. Operator Precedence and Associativity

Listed from **lowest** to **highest** precedence (matching the Pratt parser in `compiler/parse/mod.rs`):

| Level | Operators | Associativity | Notes |
| --- | --- | --- | --- |
| 1 | `=`, `:=` | Right | Immutable binding (`=`) and explicit mutation (`:=`) |
| 2 | `,` | Right | Tuple construction |
| 3 | `or` | Left | Short-circuiting logical disjunction |
| 4 | `and` | Left | Short-circuiting logical conjunction |
| 5 | `\|>` | Left | Pipeline application (`x \|> f` desugars to `f x`) |
| 6 | `->` | Right | Function abstraction (`x -> body`) |
| 7 | `==`, `!=`, `<`, `<=`, `>`, `>=` | Left | Comparisons (with chained relational support) |
| 8 | `+`, `-` | Left | Addition / string concatenation, subtraction |
| 9 | `*`, `/`, `%` | Left | Multiplication, division, remainder |
| 10 | `**` | Right | Exponentiation |
| 11 | `:` | Right | Type ascription (`expr : Type`) |
| 12 | `\|` (type exprs) | Left | Hybrid B union type (`Int \| String`) |
| 13 | `&` (type exprs) | Left | Castagna intersection / negation (`String & not ""`) |
| 14 | juxtaposition | Left | Function application (`f x y` parses as `(f x) y`) |
| 15 | `.` | Left | Record / module field projection (`rec.field`) |

## 3. Bindings, Mutability, and Evaluation Order

- Evaluation is **strict (call-by-value)** and **left-to-right**.
- Bindings are immutable by default (`x = 10`). Shadowing creates a new lexical binding (`x = x + 1`).
- Explicit local mutability requires `mut` at declaration and `:=` at mutation:

```kk
mut total = 0
total := total + 10
total := total + 32
assert-eq total 42
```

- Blocks `{ ... }` (newline-delimited) evaluate statements sequentially and yield the value of the final expression.
- `defer expr` schedules `expr` to run in LIFO order when the enclosing block exits normally or aborts through an unhandled condition or effect.

## 4. Data Types and Structural Patterns

- **Primitives**: `Unit` (`()`), `Bool` (`True`, `False`), `Int`, `Rat`, `Float`, `String`, `Bytes`, `FloatArray`, `Regex`.
- **Tuples**: `(a, b, c)`.
- **Lists**: `[1, 2, 3]` (O(1) reference-counted slices with Perceus FBIP copy-on-write mutation when uniquely owned).
- **Records**: Open structurally typed key-value maps `{ host: "localhost", port: 8080 }` with punning (`{ host, port }`), functional update (`{ ..cfg, port: 9090 }`), row-polymorphic rest-capture destructuring (`{ secret, ..rest }`, statically enforcing Rémy lacks constraints so extracted fields cannot be projected from `rest`), and prefix field-accessor sections (`.host`, `.db.port`).
- **Maps and Sets**: `Map k v` (`map-empty`, `map-assoc`, `map-get`) and `Set a` (`set-empty`, `set-conj`, `set-has`).
- **Algebraic Data Types (ADTs)**: Every data constructor must belong to a declared `type` with leading `|` arms (`type Shape = | Circle Float | Rect (Float, Float)`), catching typos and mismatched constructors statically. `Option a` (`Some` / `None`), `Result a e` (`Ok` / `Err`), `Tcp-Read`, `Token-Tree`, `Parse-Node`, and `Span-Node` are declared in `prelude.kk`. Open `Title-Kebab` tags remain reserved for condition (`raise`), warning (`warn`), and restart (`on-restart` / `k.restart`) protocols.
- **Pattern Matching & Aliases**: `match expr { | pat [if guard] -> body }`, plus whole-pattern `@` aliases (`cfg @ { host, .. }`, `xs @ [head, ..tail]`) across `=`, `mut`, `:=`, lambdas, and `match` arms. Exhaustiveness is checked statically via Maranget usefulness matrices.

```kk
type Shape =
    | Circle Float
    | Rect (Float, Float)

area = s -> match s {
    | Circle r -> 3.14159 * r * r
    | Rect (w, h) -> w * h
}

strip-secret = { secret, ..rest } -> rest
whole @ { host, ..pub } = { host: 'db.local', port: 5432 }
stripped = strip-secret { secret: 'tok', host: 'db.local', port: 5432 }
ports = [{ port: 80 }, { port: 443 }] |> map .port

assert-eq (area (Rect (3.0, 4.0))) 12.0
assert-eq (whole.host, host, pub.port) ('db.local', 'db.local', 5432)
assert-eq (stripped.host, stripped.port, record-keys stripped, ports) ('db.local', 5432, ['host', 'port'], [80, 443])
```

## 5. Type System (Hybrid B + Castagna)

KikkoScript combines strict Hindley-Milner inference with Rémy row polymorphism, opt-in Dotty-style Hybrid B unions (`A | B`), singleton literal types (`'prod'`, `0`, `True`), Castagna function intersections (`(A -> B) & (C -> D)`), and flow-sensitive occurrence typing inside `if` and `match` branches.

- Unannotated branches unify strictly (`if cond then 1 else "a"` is a compile-time error).
- Annotated union/base return types widen cleanly (`x: Int | String = if cond then 1 else "a"`).
- Type aliases, nominal ADTs, opaque types (`opaque type Token = String`), and `where` boundary contracts (`type Port = Int where p -> p >= 1 and p <= 65535`) enforce invariants across module boundaries.

```kk
type Port = Int where p -> p >= 1 and p <= 65535

tier-port: ('dev' -> 8080) & ('prod' -> 443) = env -> match env {
    | 'dev' -> 8080
    | 'prod' -> 443
}

p: Port = tier-port 'prod'
assert-eq p 443
```

## 6. Static Traits (`trait` / `impl`)

Single-parameter static traits elaborate at compile time into pure records of functions (dictionary passing) with zero runtime reflection. Traits can optionally be parameterized over an effect row (`trait Render a can e`), letting pure and effectful implementations coexist with exact static effect tracking:

```kk
trait Describe a {
    describe: a -> String
}

impl Describe for Int {
    describe = n -> "int:#{n}"
}

impl Describe for [a] where Describe a {
    describe = xs -> "[" + str-join ', ' (map describe xs) + "]"
}

assert-eq (describe [7, 8]) "[int:7, int:8]"

; Effect-parameterized trait: omitting `can` on an `impl` means pure by default.
effect Ask-Prefix
type Tagged = | Tagged String

trait Render a can e {
    render: a -> String can e
}

impl Render for Int {
    render = n -> to-string n
}

impl Render for Tagged can Ask-Prefix {
    render = t -> match t { | Tagged s -> "#{Ask-Prefix ()}:#{s}" }
}

impl Render for [a] can e where Render a can e {
    render = xs -> "[" + str-join ', ' (map render xs) + "]"
}

render-all: Render a can e => [a] -> [String] can e = xs -> map render xs
assert-eq (render-all [1, 2]) ['1', '2']
res = {
    on-effect k { | Ask-Prefix () -> k.resume 'v1' }
    render [Tagged 'ok']
}
assert-eq res '[v1:ok]'
```

## 7. Algebraic Effects, Conditions, and Restarts

- **Effects & Structural Effect Aliases**: Declared with `effect Name : ArgType -> ReturnType` (or `effect Name` for polymorphic host effects). Calling `Name arg` yields to the nearest enclosing `on-effect` / `handle` block or to the Rust `Host`. Reusable effect sets can be grouped with zero runtime overhead via `effect Net-IO = (Tcp-Open, Tcp-Write, Tcp-Close)`. Local generative effects declared inside a block cannot escape unhandled without their handle.
- **Pure-by-Default Effect Rows (`can`)**: Annotated arrows (`A -> B`) are strictly pure by default. Effectful signatures declare what they may perform with `can`: `Int -> Port can Condition`, `String -> Int can raise Invalid-Port`, `String -> Int can raise (Empty-Input, Invalid-Port)`, `String -> Port can (Ask-Config, raise Invalid-Port, ..e)`, or `(a -> b can e) -> [a] -> [b] can e`. Use `kk check --strict-effects` or `Host::with_strict_effects(true)` to require all top-level algebraic effects to be handled or registered on the host.
- **Top-of-Block Declarative Phasers (Canonical Style)**: Placed strictly at the top of an enclosing `{ ... }` block (before regular statements) so the happy path stays flat:
  - `on-restart { | Restart-Name [pat] -> recovery }` installs named recovery strategies without unwinding the stack.
  - `on-raise [err] { | pat [if guard] -> ... }` handles signaled `raise` conditions directly without repeating `raise` on every arm.
  - `on-warn [err] { | pat [if guard] -> ... }` handles advisory `warn` signals (which auto-resume with `()` if unhandled).
  - `on-effect [k] { | Eff-Name [pat] [if guard] -> ... }` handles custom algebraic effects.
  - Binding an explicit handle (`err` / `k`) provides `{ resume, restart, try-restart, has-restart, restarts, decline }`. Calling `err.try-restart (Use-Value v) fallback` invokes `Use-Value` if active on the live restart stack, or returns `fallback` without crashing if not active.
- **Inline Expression Forms**: `handle <expr> with [k] { ... }`, `handler [k] { ... }`, and `restart <expr> with { ... }` remain available when an inline expression form is preferred.

```kk
safe-div = (a, b) -> {
    on-restart {
        | Use-Value v -> v
    }
    if b == 0 then raise (Zero-Div a) else a / b
}

with-fallback = fallback thunk -> {
    on-raise err {
        | Zero-Div _ -> err.try-restart (Use-Value fallback) fallback
    }
    thunk ()
}

assert-eq (with-fallback 0 (do { safe-div (10, 0) })) 0
```

## 8. Modules and Imports (`mod` / `use`)

- `mod { ... }` evaluates to a first-class immutable record of its top-level bindings (plus compile-time macro exports).
- `use path.item`, `use path.{ a, b: alias }`, and `use path.{..}` import runtime bindings and compile-time macros from sibling files, packages, or local `mod` blocks.

```kk
math = mod {
    square = x -> x * x
    cube = x -> x * x * x
}
use math.{ square, cube: c }
assert-eq (square 3 + c 2) 17
```

## 9. Hygienic Macros and Quasiquotation (`macro` / `quote`)

- `macro name = args -> body` executes a pure compile-time KikkoScript function over token trees (`Block`, `List`, `Form`, `Iden`, `Label`, `Op`, `Lit`).
- `quote { ... }` builds hygienic token trees with `$var`, `$(expr)`, and `..$list` splicing.
- Macro-introduced binders are automatically alpha-renamed to prevent variable capture; caller arguments retain their original spans, and every expanded token carries a `MacroOrigin` provenance frame for diagnostics.

```kk
macro swap-pair = [a, b] -> quote { ($b, $a) }
assert-eq (swap-pair 1 2) (2, 1)
```

## 10. Raku S05 Regexes and Composable Record Grammars

- Regex literals `rx{ ... }` support chainable adverbs: `:i` (ignorecase), `:r` / `:token` (non-backtracking ratchet PEG tokens), `:s` (sigspace), `:rule` (ratchet + sigspace), `:a` / `:ascii` (strict ASCII `\d`/`\s`/`\w`/`<alpha>`/`<alnum>`/`<space>`/`<ident>`), and `:m`.
- Supported Raku S05 constructs include:
  - Longest-Token Matching `|` vs. ordered choice `||`, and cut/commit operators `::` (alternation cut) and `:::` (rule cut).
  - Custom `<ws>` and built-in rule overrides: defining `ws` (or `ident`, etc.) inside a grammar record overrides implicit `:s`/`:rule` sigspace and `<ws>` calls throughout the grammar.
  - Character classes, hex/Unicode escapes (`\xHH`, `\x[HHHH]`, `\0`, `\e`, `\f`), and composite set arithmetic (`<alpha + [_ -]>`, `<[\x20..\x7E] - ["\\]>`).
  - Lookaheads and silent/negated calls: `<?before ...>`, `<!before ...>`, `<.rule>` (silent consuming), `<?rule>` / `<!rule>` (zero-width assertions).
  - Pure parameterized rules (`<val('lambda')>`, `$0`, `<?eq($0, 'lambda')>`, `<!eq($0, 'lambda')>`).
  - Multi-mixin grammar inheritance via `{ ..base, ..mixin, rule: rx:rule:a{ ... } }`.
- Pure `Result`-returning parsers (`grammar-parse-result`, `grammar-parse-spans`, `grammar-parse-opts`, `grammar-parse-spans-opts`) track farthest-failure diagnostics (`Parse-Error`: `kind`, `offset`, `line`, `col`, `rule`, `expected`, `found`, `committed`, `message`) with `::` cut priority and configurable `{ max-depth, max-steps, max-bytes }` resource bounds. Post-parse `Actions` run purely via `grammar-parse-with-result`, `grammar-reduce-spans`, and `grammar-walk-with`, and grammars can be stepped interactively via `kk debug-grammar`.

```kk
nix-tokens = {
    ws:    rx:token:a{ [ <[\ \t\n]> | '#' <-[\n\r]>* ]* },
    ident: rx:token:a{ <alpha + [_]> <alnum + [_ -]>* },
}
kv = {
    ..nix-tokens,
    val: rx:token:a{ <digit>+ },
    top: rx:rule:a{ ^ $<k>=<ident> '=' :: $<v>=<val> $ },
}
parsed = grammar-parse-spans kv "top" "# comment\nport = 8080\n"
ok = match parsed {
    | Ok root -> span-capture "# comment\nport = 8080\n" "v" root == Some "8080"
    | Err _   -> False
}
assert-eq ok True
```

## 11. Built-In Prelude and Lazy `std` Modules

- **Always loaded**: `prelude.kk` provides core list/map/set/string/math combinators, `first`, `last`, `map`, `filter`, `fold`, `range`, `assert-eq`, `when`, `unless`, and condition/restart helpers (with zero `mut` bindings).
- **Lazily loaded on reference**:
  - `std.concurrency`: cooperative structured concurrency (`scope`, `fork`, `await`, `cancel-task`, `race`, `yield`) and bounded queues (`make-queue` returning `{ send, recv, close }`).
  - `std.json`: RFC 8259 JSON parser (`parse`), key-sorted serializers (`stringify`, `stringify-pretty`), and typed `Option` accessors (`get-field`, `get-in`, `get-index`, `as-string`, `as-num`, `as-bool`, `as-array`, `as-object`).
  - `std.par`: opt-in host-backed bounded data parallelism (`par-map`, `par-filter`, `par-flat-map`).
  - `std.os`: opt-in host-backed OS, filesystem, CSPRNG, jailed `Dir-Cap`, and shell-free subprocess capabilities (`exec-proc`, `read-file`, `read-bytes`, `lstat`, `csprng-bytes`, `uid`, `umask`, `mktemp-dir`, `dir-read-file`, `dir-read-bytes`, `dir-write-bytes`, `dir-write-bytes-mode`, `dir-lstat`, `dir-list`, `dir-mkdir`, `dir-chmod`, `dir-remove`).

```kk
encoded = match std.json.parse "{\"ok\":true,\"items\":[1,2,3]}" {
    | Ok doc -> std.json.stringify doc
    | Err msg -> msg
}
assert-eq encoded "{\"items\":[1,2,3],\"ok\":true}"
```

## 12. Capability-Gated Host Effects (`std.os`) and `kk run` Confinement

Core KikkoScript runs with zero ambient OS access (`#![forbid(unsafe_code)]`, `#![no_std] + alloc`). Scripts opt into OS resources explicitly via `std.os` and capability-gated effects granted either on Rust [`Host`](embedding-rust.md) or via `kk run` CLI confinement flags (with `--` terminating flag parsing before the script path):

- `--forbid-root`: fails closed if real or effective UID is `0` or UID lookup fails.
- `--forbid-shell`: explicitly forbids `Exec-Shell` (`qx`/`qqx`), rejecting conflicts with `--allow-shell`.
- `--forbid-net`: forbids all `Tcp-*` effects and disables git dependency fetches for offline execution.
- `--allow-exec PROG[,PROG...]`: permits shell-free `std.os.exec-proc` (`{ argv, cwd, stdin: Bytes, env } -> Result Proc-Output Proc-Error`, clean `env_clear()` by default, non-zero exit codes returned as `Ok Proc-Output`) and `Exec` for allowlisted executables only while keeping `Exec-Shell` forbidden.
- `--ro-dir [NAME=]PATH` / `--rw-dir [NAME=]PATH`: validates directory existence at startup and binds jailed read-only or read-write `Dir-Cap` capabilities enforcing ancestor-symlink checks, kernel `O_NOFOLLOW | O_NONBLOCK`, atomic `dir-write-bytes` / `dir-write-bytes-mode` (`0..=0o777` via fd-level `fchmod`, setuid/setgid/sticky forbidden), and fd-level `dir-chmod` refusing symlinks.
- `--allow-csprng`, `--allow-uid`, `--allow-mktemp DIR`: opt-in grants for `/dev/urandom` `std.os.csprng-bytes`, fork-free `std.os.uid`/`std.os.umask`, and atomic `0o700` `std.os.mktemp-dir`.
