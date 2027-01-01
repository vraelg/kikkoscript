# KikkoScript Language Reference

This manual is the concise, normative reference for KikkoScript syntax, static semantics, effects, macros, and core libraries. Every `kk` fenced block in this document is executed as a live doctest via `kk test docs/reference.md`. For the complete catalog of built-ins, prelude functions, `std` modules, and built-in conditions/restarts, see [`docs/api.md`](./api.md).

## 1. Lexical Structure

- **Shebangs (`#!`)**: A Unix shebang on line 1 (such as `#!/usr/bin/env -S kk run`) is recognized as trivia by the lexer and preserved verbatim by `kk fmt`, enabling executable `.kk` scripts.
- **Comments, Statement Separator (`;`), & Structural Discard (`#_`)**: Line comments start with `;;` uniformly everywhere — including inside `/regex/` literals, `grammar` blocks, and `.ii` documents (quote literal `;` inside regexes/grammars as `';'`, `\;`, or `<[;]>`). Single `;` separates statements on the same line (`x = 1; y = 2; x + y`, `do a := 1; b := 2 end`, `"${ x = 1; x + 2 }"`), and is rejected inside expression/collection delimiters (`(...)`, `[...]`, `{...}`, `#{...}`, `#(...)`). Documentation comments use `;;;` (attached to the following declaration) and `;;;;` (file/module-level header comments); both may contain fenced `kk` doctests executed by `kk test`, are extracted alongside inferred/annotated signatures into Markdown by `kk doc`, and appear in `kk lsp` hovers and signature help. Clojure-style `#_` structurally discards the immediately following balanced form (literals, identifiers, `(...)`, `#(...)`, `[...]`, `{...}`, `#{...}`, `do ... end`, attached prefix unary forms, `..spread`, or same-line nominal records `Name { ... }`) in expressions, lists, maps, sets, and blocks, and stacks as `#_#_`.
- **Identifiers & Booleans**: Lowercase or Unicode kebab-case (`parse-json`, `user-id`, `max-retries`, `π`). Internal hyphens are part of an identifier when bordered by identifier characters (`a-b` is one identifier; `a - b` is subtraction). Booleans are lowercase `true` and `false` (type `Bool` stays capitalized).
- **Nominal Labels, Records, Grammars & Type Names**: `Title-Kebab` identifiers beginning with an uppercase letter (`Ok`, `Err`, `Server-Cfg`, `Int`, `String`, `Bool`). Every `Title-Kebab` constructor must belong to a declared `type`, `record`, or `effect`.
- **Keywords & Namespaced Keywords**: First-class interned immutable atoms prefixed with `:` (`:host`, `:prod`, `:dev`, `:exit-code`), supporting bare dotted names (`:net.tls`) and optional dot-separated namespace prefixes separated by a single `/` (`:db/host`, `:net.tls/verify-peer`). Type `Keyword`, inspectable via `is-keyword`, `keyword-ns` (`Keyword -> Option[String]`), and `keyword-name` (`Keyword -> String`, returning the local segment after `/`, or the full dotted name when unqualified), dynamically constructible and composable via `keyword-from` (`Option[String] -> String -> Result[Keyword, String]`), `keyword-qualify` (`Keyword -> Keyword -> Result[Keyword, String]`), and `std.map.qualify-keys`, callable directly as map lookups (`:db/host m -> Option[v]`), and exhaustively checkable as singleton types (`:prod | :dev`).
- **Numbers**:
  - Signed 64-bit integers (`42`, `1_000_000`, `0xFF_FF`, `0b1010_0101`, `0o755`, `0d1_000`), using lowercase radix prefixes (`0x`, `0o`, `0b`, `0d`; each requiring at least one valid digit in that radix). `_` digit separators are permitted inside integer, radix, decimal fractional, and exponent digit sequences without leading `_` at the start of a number (`.` is not consumed as a decimal point when immediately followed by `_`, `.`, or an alphabetic character).
  - Keyword infix `mod` computes the **Euclidean non-negative remainder** across `Int`, `Rat`, and `Float` (`(-7) mod 3 == 2`, `(-7.5) mod 2.0 == 0.5`, `(-7.5e0) mod 2.0e0 == 0.5e0`), while integer `/` and keyword infix `rem` (as well as `Rat` and `Float` `rem`) use **truncating-toward-zero** semantics satisfying `(a / b) * b + (a rem b) == a` on `Int` (`-7 / 2 == -3`, `-7 rem 2 == -1`, `-7.5 rem 2.0 == -1.5`, `-7.5e0 rem 2.0e0 == -1.5e0`). Integer Euclidean quotient and remainder functions are also available as `div-euclid` and `rem-euclid` (`div-euclid -7 2 == -4`, `rem-euclid -7 2 == 1`). All zero divisors signal `:std/zero-div`, and all signed 64-bit `Int` or exact `Rat` arithmetic overflows signal `:std/arithmetic-overflow` (keeping arithmetic operators pure `can ()`).
  - Exact decimal rationals (`0.1`, `1_000.5_0`, `19.99`, or `rat 1 3`; default to exact `Rat`, and coerce to IEEE-754 `Float` when constrained by a `Float` annotation or `Float` operand). `Rat` formats in Raku-congruent decimal notation: terminating decimals print exact digits (`0.1` prints as `0.1`), while non-terminating rationals format to `max(6, digits(den))` rounded decimal places (capped at 64, so `rat 1 3` displays as `0.333333`), whereas `.ii` preserves exact `#rat "1/3"`.
  - Explicit IEEE-754 floats (scientific notation such as `1.5e2`, `1_000e1_0`, or `3.0e-4`, or explicit conversions `int-to-float 3` / `rat-to-float r`). `Float` relational operators (`<`, `<=`, `>`, `>=`), equality (`==`, `!=`), and `min`/`max`/`clamp` use a canonical total order aligned with `std.ord.compare-float` (`-0.0 == 0.0`, canonical `NaN` orders deterministically above `+Inf`); inspect IEEE specials explicitly via `is-nan`, `is-inf`, and `is-finite`.
- **Strings, Unicode 17.0 Defaults, Multi-Quote Dedenting, Ad-Hoc `/regex/`, Formatting & Subprocesses**:
  - Double-quoted strings `"hello ${name}"` support backslash escapes (`\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\$`, `\xHH`, `\u{...}`) and recursive `${expr}` or `${= expr =}` interpolation. Escape literal `${` as `\${`; bare `$5` stays literal. Interpolation lowers in one pre-allocated `str-concat` pass using prelude's static `To-String` trait (`to-string`), respecting custom `impl To-String` and refusing sealed `opaque` types without an explicit `To-String` impl.
  - **Grapheme-first string defaults & Unicode 17.0**: Core string indexing and slicing (`str-len`, `str-slice`, `str-at`, `str-index-of`, `str-index-of-from`, `str-last-index-of`, `str-last-index-of-from`) operate on UAX #29 extended grapheme clusters by default (with O(1) fast paths when `KkStr`'s `is_flat_ascii` flag is set), complemented by zero-copy prefix/suffix/delimiter helpers (`str-strip-prefix`, `str-strip-suffix`, `str-split-once`, `str-rsplit-once`). Scalar-codepoint helpers live under `str-scalars`, `str-scalar-len`, and `str-scalar-slice`; UTF-8 byte offsets use `str-byte-len`, `str-byte-index-of`, `str-byte-index-of-from`, `str-byte-last-index-of`, `str-byte-last-index-of-from`, total non-raising `str-byte-slice-opt :: Int -> Int -> String -> Option[String]`, and recoverable `str-byte-slice` (signaling `:std/invalid-utf8-boundary` with `Byte-Slice-Cond` and a `:use-value` restart on invalid bounds or mid-codepoint offsets). Pure `#![no_std]` Unicode 17.0 UAX #15 normalization and §3.13 full case folding are built in via `str-nfc`, `str-nfd`, `str-nfkc`, `str-nfkd`, `str-is-nfc`, `str-canon-eq`, `str-canon-cmp`, and `str-fold-case`.
  - Multi-quote interpolated strings `"""..."""`, `""""...""""` (`N >= 3`) auto-dedent lines by the closing delimiter's leading indentation and support escapes and `${expr}` / `${= expr =}` interpolation.
  - Single-quoted strings `'raw text'` disable interpolation (`\'` and `\\` escapes only); multi-quote verbatim strings `'''...'''`, `''''...''''` (`N >= 3`) are strictly verbatim with zero escapes and auto-dedent by the closing delimiter's leading indentation.
  - Ad-hoc Raku regex literals `/pattern/` (`/:i cat/`, `/^'/nix/store/' <[a..z0..9]>+/`) use Ruby-style whitespace disambiguation so `a / b` is division while `regex-match /pat/ s` is a regex, and support `;;` line comments (literal `;` quoted as `';'`, `\;`, or `<[;]>`). Regex values are directly callable as predicates (`Regex <: String -> Bool`, e.g. `/:i cat/ 'CAT'` or `filter /^ 'foo' / xs`) and participate in smartmatch (`'CAT' ~~ /:i cat/`).
  - Smartmatch (`~~`) matches a value against a `Regex`, `Set`, `Map` key, predicate function, user-defined `Accepts` trait implementation, or equality value. When the right-hand side is an unresolved type variable (for example inside higher-order calls such as `zip-with (a b -> a ~~ b)`), `~~` defers dispatch until the pattern type is known or generalizes over `Accepts` when `std.pred.Accepts` is in scope, falling back to value equality (`==`) otherwise.
  - Strict non-automagic operator roles: `+` and `-` (binary and unary `+x`/`-x`) are strictly numeric (`Num[a] =>`), `~` is strictly binary string concatenation (`String -> String -> String`; no unary `~`, no automagic coercion), and `++` is strictly binary sequence concatenation (`List[a] ++ List[a] -> List[a]`, `Bytes ++ Bytes -> Bytes`). Formatting uses single-pass `str-concat :: List[String] -> String`, `"${expr}"` interpolation via prelude `trait To-String` (`to-string`), `std.fmt` builders (which re-export `To-String` and `to-string`), and universal bounded DAG-safe `inspect :: a -> String` (quotes strings as `"hi"`, displays record fields, `<fn>` for closures).
  - Shell-free subprocesses use the hygienic `std.os.cmd [...]` and `std.os.cmd-in dir [...]` macros (converting elements via static `To-String`, preserving `..spread` lists, and dispatching directly via `Exec-Proc (Proc-Req { ... })` with zero `/bin/sh -c`) or `std.os.exec-proc` / `std.os.exec`.

```kk
assert-eq (0.1 + 0.2 == 0.3, is-rat 0.1, is-float 1.5e2, 1_000_000, 0xFF_FF) (true, true, true, 1000000, 65535)
assert-eq (-7 / 2, -7 rem 2, -7 mod 2, div-euclid -7 2, rem-euclid -7 2, is-finite 1.5e2) (-3, -1, 1, -4, 1, true)
assert-eq (str-canon-eq "e\u{0301}" "\u{00E9}", str-byte-slice-opt 0 5 "kikkoscript") (true, Some "kikko")
assert-eq (is-keyword :dev, keyword-ns :dev, keyword-name :dev) (true, None, 'dev')
assert-eq (keyword-ns :net.tls, keyword-name :net.tls) (None, 'net.tls')
assert-eq (keyword-ns :net.tls/verify, keyword-name :net.tls/verify) (Some 'net.tls', 'verify')
assert-eq (keyword-from (Some 'net.tls') 'verify', keyword-qualify :net.tls :verify) (Ok :net.tls/verify, Ok :net.tls/verify)
assert-eq (std.map.qualify-keys :net.tls { :host 'db', :cipher/suite 'aes' }) (Ok { :net.tls/host 'db', :net.tls.cipher/suite 'aes' })
assert-eq "val=${1 + 2} ($5)" "val=3 ($5)"
assert-eq ("port=" ~ to-string 443, str-concat ["port=", to-string 443], inspect "hi") ('port=443', 'port=443', "\"hi\"")
assert-eq ('CAT' ~~ /:i cat ;; comment/, (/:i cat/ 'CAT')) (true, true)
assert-eq (do x = 1; y = 2; x + y end) 3
assert-eq ([1, #_ 999, 2] ++ [3], #_#_ 'drop-1' 'drop-2' 42) ([1, 2, 3], 42)
assert-eq 'literal ${1 + 2}' "literal \${1 + 2}"
doc = """
    line-1 = ${1 + 1}
      line-2
    """
assert-eq doc "line-1 = 2\n  line-2"
raw = '''
    keep \n and ${raw}
    '''
assert-eq raw "keep \\n and \${raw}"
```

## 2. Operator Precedence, Associativity & Whitespace-Sensitive Spacing

Listed from **lowest** to **highest** precedence (matching the Pratt parser in `compiler/parse/mod.rs`):

| Level | Operators | Associativity | Notes |
| --- | --- | --- | --- |
| 1 | `=`, `:=` | Right | Immutable binding (`=`) and explicit mutation (`:=`) |
| 2 | `,` | Right | Tuple construction |
| 3 | `or` | Left | Short-circuiting logical disjunction |
| 4 | `and` | Left | Short-circuiting logical conjunction |
| 5 | `\|>`, `\|?>`, `=>` (types) | Left (`\|>`, `\|?>`) / Right (`=>`) | Pipeline application (`x \|> f` desugars to `f x`; curried multi-arg stages like `xs \|> map inc \|> take 3` desugar to `take 3 (map inc xs)`); short-circuiting optional pipeline (`opt \|?> f` applies `f` only to `Some v`, short-circuiting on `None`); trait and `HasFields` constraints (`To-String[a] => ...`, `r has { field :: T } => ...`) |
| 6 | `->` | Right | Function abstraction (`x -> body`) and parameterless thunk (`-> expr`) |
| 7 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `~~` | Left | Comparisons (with chained relational support) and trait-extensible `~~` smartmatch |
| 8 | `+`, `-`, `~`, `++` | Left | Strictly numeric `+`/`-` (`Num[a] =>`), strict string concat `~` (`String -> String -> String`), sequence concat `++` (`List[a]` / `Bytes`) |
| 9 | `*`, `/`, `mod`, `rem`, `can` (types), `has` (types) | Left | Multiplication, truncating division, Euclidean `mod`, truncating `rem`; effect-row clause (`A -> B can Eff`); contextual structural record-field constraint (`r has { field :: T }` before `=>`) |
| 10 | `**` | Right | Exponentiation |
| 11 | `::` | Right | Type ascription (`expr :: Type`) and binding annotations |
| 12 | `\|` (types & patterns) | Left | Hybrid B union type (`Int \| String`) in type expressions; or-pattern alternation (`1 \| 2`, `(A \| B) as x`, `(x :: Int) \| (x :: String)`) in refutable patterns |
| 13 | `&` (type exprs) | Left | Castagna intersection / negation (`String & not ""`) |
| 14 | `as` | Left | Postfix whole-pattern alias (`Server-Cfg { host, .. } as cfg`, `(A \| B) as x`) |
| 15 | juxtaposition | Left | Function application (`f x y` parses as `(f x) y`) |
| 16 | `.`, unary `+`, unary `-` | Left / Prefix | Tight field and tuple-index projection (`rec.field`, `pair.0`, `nested.0.1`), prefix `.field` / `.0` / `.0.1` / `.coords.1` / `.0.name` accessor sections, and prefix unary `+x` / `-x` (`Num[a] => a -> a`, tighter than call and `**`) |

### Operator Spacing Rules

KikkoScript records whitespace adjacency on every operator token (preserved across `quote` macro templates as well):

- **Dual-use unary/binary operators (`-`, `+`, `.`)**:
  - **Spaced both sides or tight both sides** (`a - b`, `a + b`, `1-2`, `1+2`, `rec.field`) -> binary infix (`foo-bar` remains a single kebab-case identifier; `a . b` with spaces is a compile-time syntax error).
  - **Whitespace or open delimiter before, tight after** (`add -5 +3`, `(-5)`, `map .name users`, `-2 ** 2`) -> unary prefix at **`Prec::Field`** (tighter than `Prec::Call` and `**`, so `add -5 +3` parses as `(add (-5)) (+3)`, `map .name users` parses as `(map (r -> r.name)) users`, `-2 ** 2 == 4`, and `-(2 ** 2) == -4`).
  - **Tight before + space after** (`a- b`, `a+ b`, `a. b`) or **spaced unary** (`- x`, `+ x`, `. field`) -> compile-time syntax error with fix-it hint.
- **Purely binary operators** (`~`, `++`, `*`, `/`, `**`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `~~`, `|>`, `|?>`):
  - **Symmetric spacing accepted**: `a op b` (including multiline `a ~\n    b`) or tight `a~b`, `xs++ys`, `2*3`.
  - **Asymmetric spacing rejected**: `a ~b`, `a~ b`, `a ==b`, `a* b` fail at compile time with fix-it hints (and `~x` explicitly reminds you there is no unary `~`).
- **Structural tokens** (`,`, `=`, `:=`, `::`, `->`) keep their natural rules (`a, b` and zero-arg thunk `-> expr`).

```kk
add-two = a b -> a + b
assert-eq (add-two -5 +3, -2 ** 2, -(2 ** 2)) (-2, 4, -4)
assert-eq ("kikko" ~ "-" ~ "script", "a"~"b", [1, 2] ++ [3, 4]) ("kikko-script", "ab", [1, 2, 3, 4])
```

## 3. Bindings, Standalone Signatures, Mutability, and Evaluation Order

- Evaluation is **strict (call-by-value)** and **left-to-right**, including curried multi-argument calls (`f a b c` evaluates `f`, then `a`, then `b`, then `c` before applying, matching source order even when uncurried by the compiler).
- Bindings are immutable by default (`x = 10`). Shadowing an immutable binding creates a new lexical binding (`x = x + 1`), whereas accidentally writing `x = ...` to shadow a live `mut x` in the same scope is rejected statically (use `x := ...` to mutate or choose a distinct name).
- Standalone type signature lines (`name :: A -> B can Eff`) may appear directly above `[mut] name = ...` or above the first clause of a multi-clause function without outer parentheses.
- Adjacent multi-clause and guarded function equations (`fact 0 = 1` / `fact n = n * fact (n - 1)`, `abs-val n if n < 0 = -n` / `abs-val n = n`) group automatically into a curried function + exhaustive `match`.
- Explicit local mutability requires `mut` at declaration and `:=` at mutation. Direct `:=` statements are valid in `if ... do x := 1 else x := 2 end` branches and lambda bodies (`d -> total := total + d`) without wrapping in a nested `do ... end` block.
- All code blocks and conditionals use `do ... end` (delimited by newlines or inline `;`), evaluating statements sequentially and yielding the final expression; `if flag do ... [else if flag2 do ...]* [else ...] end` shares a single closing `end` across the chain and yields `()` when `else` is omitted. Multi-branch boolean dispatch also supports `cond do | test1 -> body1 | test2 -> body2 [| else -> fallback] end`, lowering right-to-left to nested `if` expressions (yielding `()` when `| else -> ...` is omitted; `cond` is contextual and remains usable as a variable name such as `if cond do ... end`).
- Parameterless thunks use `-> expr` or `-> do ... end` (desugaring to `() -> ...`).
- **Non-nested placeholder lambdas (`#(...)`)**: Clojure-style concise anonymous functions `#(% + 1)` and `#(%2 ~ %1)` use `%` (equivalent to `%1`) through `%16` (desugaring to curried `p1 -> ... -> pN -> body`, with `#(42)` desugaring to `() -> 42` and skipped slots such as `#(%2)` binding `_`). Nesting `#(... #(...) ...)` is rejected statically; use explicit `x -> ...` lambdas for nested closures. `%` / `%N` placeholders are only valid in value expressions inside `#(...)` (never in patterns or type annotations).
- `defer expr` (or `defer do ... end`) is **lexically block-scoped**: deferred actions run in LIFO order when the immediately enclosing `do ... end` block exits normally or unwinds through an unhandled condition or effect (not delayed until the enclosing function returns).
- Static tooling (`kk check` and `kk lsp`) emits unused-variable warnings on unread local bindings, unread pattern bindings (including nominal record punning such as `Secret-Cfg { secret, host } -> host`), and unread private bindings inside `@pub` modules; silence intentionally ignored bindings with `_`, `_name`, or `field = _`.

```kk
add-one :: Int -> Int
add-one = n -> n + 1

fact :: Int -> Int
fact 0 = 1
fact n = n * fact (n - 1)

mut total = 0
if true do total := total + 10 else total := 0 end
bump = d -> total := total + d
bump 31
mut log = []
do
    defer log := [..log, :inner]
    log := [..log, :body]
end
log := [..log, :after]
thunk = -> add-one total
assert-eq (thunk (), fact 5, log) (42, 120, [:body, :inner, :after])
```

## 4. Data Types, Nominal Records, Maps, Keywords & Structural Patterns

- **Primitives**: `Unit` (`()`), `Bool` (`true`, `false`), `Int`, `Rat`, `Float`, `String`, `Keyword` (`:host`), `Bytes`, `F64Array`, `Regex`.
- **Tuples**: 1-element tuples `(e1,)` (distinct from parenthesized grouping `(e1)`, with `(p1,)` patterns and `(T,)` types, supporting `Eq`, `Ord`, `To-String`, and Rust `Inject`/`HostReturn` for `(A,)`) and multi-element tuples `(a, b, c)`, supporting direct 0-based positional projections (`single.0`, `pair.0`, `nested.0.1`) and unannotated prefix/lambda projections (`pairs |> map .0`, `nested |> map .0.1`, `users |> map .coords.1`, `items |> map .0.name`, `first = t -> t.0`) resolved automatically whenever the tuple type becomes concrete at the call site. Unresolved polymorphic tuple indices and out-of-bounds indices (such as `.2` on a 2-tuple) are rejected statically at compile time.
- **Lists**: `[1, 2, 3]` (type `List[a]`; newline-optional commas; concatenated with `++`; O(1) reference-counted slices with Perceus FBIP copy-on-write mutation when uniquely owned; default pure O(1) total lookup `list-get :: Int -> List[a] -> Option[a]`, `list-last`, `list-get-or`, O(1) `ListSlice`-backed `list-slice`, and FBIP `list-set` / `list-update` congruent with `map-get` and `str-at`, alongside explicitly effectful O(1) `nth` signaling `:std/index-out-of-bounds`).
- **Declared Nominal Records**: Declared via `[opaque] record Name[[a, ...]] = { field :: Type [= const_default], ... } [where pred]`, constructed with `Name { field = val }` (supporting punning `Name { field }`, including `do` and `end` as record field names and shorthand punning), updated functionally with Perceus FBIP via `Name { ..base, field = val }`, and destructured via `Name { field, field2 = x }` or `Name { field, .. }`. Nominal record construction is **closed by default** (omitting a field without `, ..` is a compile-time error, emitting a hint when all missing fields declare defaults); opt in to declared default field values explicitly with trailing `, ..` (`Name { field = val, .. }`, `Name { field, .. }`, or `Name { .. }`, evaluating explicit user fields left-to-right before pure defaults and still running any `where` contract on `Name`). Default expressions are validated in complete lexical isolation against skolemized generic parameters under `EffectRow::Empty` and must be pure portable constants (primitives except `Regex`, unary `+`/`-` numeric literals, tuples, lists, map/set literals, `bytes-empty ()`, non-opaque contract-free ADT constructors and struct variants, and nested non-opaque contract-free nominal records including nested `Inner { .. }`; free variables, closures, `mut`, arbitrary calls, effects, cycles, opaque types, and `where`-contracted types are rejected, and defaults on `opaque record` declarations are cleared when sealed outside their defining module; `, ..` cannot be combined with `..base` update spread or used on ADT struct variants). Nominal record patterns are likewise **closed by default** (omitting a field without `..` is a compile-time error; `..` explicitly discards remaining fields, while `..rest` structural rest-capture is rejected on nominal records — use `{ :k v }` maps with `map-dissoc` when removing arbitrary keys). Nominal records are **strictly nominal** with respect to each other (two distinct `record` declarations with identical fields do not unify), while non-opaque declared records satisfy structural `HasFields` constraints (`r has { field :: Type } => ...`), open row annotations (`{ field :: Type, .. }`), and prefix field-accessor sections (`.host`, `.db.port`, hoisted to zero-capture constant closures). Structural record merging uses data-last `record-merge override base` (`base |> record-merge override`, matching `map-merge`).
- **Persistent Maps & Sets**: Bare `{ ... }` in value position is exclusively a persistent `Map[k, v]` literal (`{}`, `{ :host "localhost", :port 8080 }`, `{ ..base, :port 9090 }`, commas inline and optional across newlines; qualify keyword keys explicitly as `{ :db/host "db.local", :db/port "5432" }` or dynamically via `std.map.qualify-keys`). Keywords (`:host`, `:db/host`, `:net.tls/verify`) act as pure lookup functions (`:db/host m -> Option[v]`). Sets use `#{...}` literals (`#{}`, `#{1, 2, 3}`, `#{ ..base, 4 }`, newline-optional commas, with compile-time duplicate-literal detection catching forms like `#{:prod, :prod}` or `#{1, +1}`) and act as callable membership predicates (`envs |> filter #{:dev, :prod}`).
- **Algebraic Data Types (ADTs)**: Every data constructor must belong to a declared `type` with leading `|` arms (`type Shape = | Circle Float | Rect (Float, Float)`, generic `type Box[a] = | Box a`, or struct-variant inline closed records `type Shape = | Circle { radius :: Float } | Rect { width :: Float, height :: Float }`, which support Rust-style `Circle { radius = 5.0 }` construction and `| Circle { radius } -> ...` / irrefutable single-variant `Parse-Node { alias, rule, .. } -> ...` destructuring), catching typos and mismatched constructors statically. `Option[a]` (`Some` / `None`), `Result[a, e]` (`Ok` / `Err`), `Ordering` (`LT` / `EQ` / `GT`), `Token-Tree`, and standard condition payload records (`Contract-Fail`, `Op-Cond`, `Index-Cond`, `Cond-Msg`, `Unwrap-Err-Cond`, `Assert-Eq-Cond`, `Byte-Slice-Cond`) are declared in `prelude.kk`; domain types live in their on-demand `std` modules (`Tcp-*` in `std.net`, `Parse-Node`/`Span-Node`/`Parse-Error`/`Grammar-Opts`/`Action-Ctx` in `std.grammar`, `Map-Select-*` in `std.map`). Conditions (`raise`), warnings (`warn`), and restarts (`on-restart` / `err.restart`) use first-class `:keyword` / `:ns/name` tags.
- **Pattern Matching, Or-Patterns & Aliases**: `match expr do | pat [if|where guard] -> body end` (explicit scrutinee required; write `#(match % do ... end)` or `x -> match x do ... end` for lambdas), adjacent multi-clause equations (`f pat [if|where guard] = body`), unnamed list rest patterns (`[head, ..]` and `[..]`), parenthesized nullary constructor patterns (`(None)`), and postfix whole-pattern `as` aliases (`Server-Cfg { host, .. } as cfg`, `[head, ..tail] as xs`) across `=`, `mut`, `:=`, lambdas, and `match` arms. Refutable positions (`match`, `handle`/`on-*`/`restart` payload patterns, parenthesized function clauses, and `when-match`) also support `|` **or-patterns** — same-line (`| 1 | 2 -> :small`), nested (`Some (1 | 2)`, `["-h" | "--help", ..]`, `(1 | 2, "a" | "b")`, `Node { kind = A | B, value = v }`), and stacked cross-line (`| A\n| B -> ...`) — with Rust-style `as` precedence (`(A | B) as x` binds the whole value; `A | B as x` binds only on `B`), parenthesized typed alternatives (`(x :: Int) | (x :: String)` vs. single union-typed `x :: Int | String`), exact binding-set equality across alternatives (joining distinct binder types into a Hybrid B union), and static Maranget exhaustiveness checking.

```kk
type Shape =
    | Circle { radius :: Float }
    | Rect (Float, Float)

area = shape -> match shape do
    | Circle { radius } -> 3.14159 * radius * radius
    | Rect (w, h)       -> w * h
end

record Db-Cfg = { host :: String, port :: Int = 5432 }
record Span-Range = { start :: Int, end :: Int }

Db-Cfg { host, .. } as whole = Db-Cfg { host = 'db.local', .. }
end = 10
span = Span-Range { start = 2, end }
ports = [Db-Cfg { host = 'a', port = 80 }, Db-Cfg { host = 'b', .. }] |> map .port
single = (42,)
pair = (1, ('x', 10))
firsts = [pair, (2, ('y', 20))] |> map .0
inner-nums = [pair, (2, ('y', 20))] |> map .1.1
env = { :db/host 'db.local', :db/port '5432', :mode 'ro' }
pub-env = map-dissoc :db/port env
allowed = #{:dev, :prod}

classify = n -> match n do
    | 1 | 2
    | 3     -> :small
    | _     -> :large
end

band = n -> cond do
    | n < 0  -> :neg
    | n == 0 -> :zero
    | else   -> :pos
end

has-items = match [1, 2, 3] do
    | [x, ..] -> x
    | []      -> 0
end

assert-eq (area (Circle { radius = 1.0 }) > 3.14, area (Rect (3.0, 4.0))) (true, 12.0)
assert-eq (single.0, span.start, span.end, pair.0, pair.1.1, firsts, inner-nums, has-items) (42, 2, 10, 1, 10, [1, 2], [10, 20], 1)
assert-eq (classify 2, classify 3, classify 9, band -1, band 0, band 5) (:small, :small, :large, :neg, :zero, :pos)
assert-eq (whole.host, host, whole.port, :db/port env, :mode env, map-has :db/port pub-env) ('db.local', 'db.local', 5432, Some '5432', Some 'ro', false)
assert-eq (ports, [:dev, :qa, :prod] |> filter allowed) ([80, 5432], [:dev, :prod])
```

## 5. Type System (Hybrid B + Castagna)

KikkoScript combines strict Hindley-Milner inference with Rémy row polymorphism, unified structural `HasFields` constraints, opt-in Dotty-style Hybrid B unions (`A | B`, with optional leading `|` on multi-line unions), singleton literal types (`:prod`, `'prod'`, `0`, `true`), Castagna function intersections (adjacent stacked `name :: ...` overload lines or zero-duplication `name :: multi` dispatch blocks with omitted-name `| pat -> body` arms by default or optional recited `name | pat -> body` arms selectable via `[fmt] multi-recite-name` in `Umibudo.toml`), and flow-sensitive occurrence typing inside `if`, `cond`, and `match` branches.

- Unannotated branches unify strictly (`if flag do 1 else "a" end` is a compile-time error).
- Annotated union/base return types widen cleanly (`x :: Int | String = if flag do 1 else "a" end`).
- **Unified `HasFields` constraints (`r has { field :: T } => ...`)**: Structural record polymorphism preserves the caller's exact concrete nominal record type across function boundaries using `r has { field :: T } => r -> ...` (combinable with traits as `(To-String[a], r has { val :: a }) => r -> String`, or `r has {} => ...` for any non-opaque record). Open record annotations (`{ field :: T, .. }`) desugar to the same unified `HasFields` constraint machinery, while `opaque record` types are rejected by `HasFields` outside their defining module.
- **Untagged record union narrowing**: Matching a union of a record and non-record (or distinct nominal records) emits runtime `IsRecord` guards so `match` and `if is-record x` narrow cleanly without requiring wrapper ADTs.
- Type aliases, nominal ADTs, nominal records, opaque types/records (`opaque type Token = | Token String`, `opaque record Handle = { id :: Int }`), `where` boundary contracts (`type Port = Int where p -> p >= 1 and p <= 65535`, `type Zip = String where /^ \d ** 5 $/`, `record Range = { lo :: Int, hi :: Int } where r -> r.lo <= r.hi`), and singleton equality guard narrowing (`if env == :prod do ... end`) enforce invariants across module boundaries.

```kk
type Port = Int where p -> p >= 1 and p <= 65535
record Svc = { name :: String, port :: Port }

describe-port :: r has { port :: Port } => r -> String
describe-port = r -> "port=" ~ to-string r.port

tier-port :: multi
    | :dev -> 8080
    | :prod -> 443

p :: Port = tier-port :prod
svc = Svc { name = 'api', port = p }
assert-eq (p, describe-port svc) (443, 'port=443')
```

## 6. Static Traits (`trait` / `impl`)

Single- and multi-parameter static traits elaborate at compile time into pure records of functions (dictionary passing) with zero runtime reflection. Every `impl` requires `for`: single-parameter traits implement `impl Trait for Target`, and multi-parameter traits implement `impl Trait for [T1, T2, ...]`. Method bodies inside `impl` blocks support both lambda bindings (`describe = n -> ...`) and multi-clause function equations (`describe 0 = 'zero'` / `describe n = ...`). The standard prelude defines `trait Eq[a] = do eq :: a -> a -> Bool end` (statically gating `==` and `!=`, dispatching custom lexically scoped `impl Eq` while lowering canonical built-ins and non-opaque structural values directly to `Opcode::Equal`, and refusing closures, `Secret-Bytes`, `UserData`, `Regex`, `F64Array`, `Top`, open rows, and sealed `opaque` types without an exported `impl Eq`), `trait Ord[a] = do compare :: a -> a -> Ordering end` (`type Ordering = | LT | EQ | GT`, powering `list-sort`), and `trait To-String[a] = do to-string :: a -> String end` (powering `"${expr}"` interpolation, `std.io`, and `std.fmt`), while `std.pred` defines multi-parameter `trait Accepts[pat, val] can e`. Traits can optionally be parameterized over an effect row (`trait Render[a] can e = do ... end`), letting pure and effectful implementations coexist with exact static effect tracking:

```kk
trait Describe[a] = do
    describe :: a -> String
end

impl Describe for Int do
    describe 0 = 'int:zero'
    describe n = "int:${n}"
end

impl Describe for List[a] where Describe[a] do
    describe = xs -> "[" ~ str-join ', ' (map describe xs) ~ "]"
end

assert-eq (describe [0, 7, 8]) "[int:zero, int:7, int:8]"

;; Effect-parameterized trait: omitting `can` on an `impl` means pure by default.
effect Ask-Prefix
type Tagged = | Tagged String

trait Render[a] can e = do
    render :: a -> String can e
end

impl Render for Int do
    render = n -> to-string n
end

impl Render for Tagged can Ask-Prefix do
    render = t -> match t do | Tagged s -> "${Ask-Prefix ()}:${s}" end
end

impl Render for List[a] can e where Render[a] can e do
    render = xs -> "[" ~ str-join ', ' (map render xs) ~ "]"
end

render-all :: Render[a] can e => List[a] -> List[String] can e
render-all = xs -> map render xs
assert-eq (render-all [1, 2]) ['1', '2']

res = do
    on-effect k do | Ask-Prefix () -> k.resume 'v1' end
    render [Tagged 'ok']
end
assert-eq res '[v1:ok]'
```

## 7. Algebraic Effects, Conditions, and Restarts

- **Effects & Structural Effect Aliases**: Declared with `effect Name` (generative per declaration). Calling `Name arg` yields to the nearest enclosing `on-effect` / `handle` block or to the Rust `Host`. Reusable effect sets can be grouped with zero runtime overhead via `effect Net-IO = (Tcp-Open, Tcp-Write, Tcp-Close)`. Local generative effects declared inside a block cannot escape unhandled without their handle.
- **Pure-by-Default Effect Rows (`can`)**: Annotated arrows (`A -> B`) are strictly pure by default. Effectful signatures declare what they may perform with `can`: `Int -> Port can Condition`, `String -> Int can raise :net/invalid-port`, `String -> Int can raise (:net/empty-input, :net/invalid-port)`, `String -> Port can (Ask-Config, raise :net/invalid-port, ..e)`, or `(a -> b can e) -> List[a] -> List[b] can e`. Use `kk check --strict-effects` or `Host::with_strict_effects(true)` to require all top-level algebraic effects to be handled or registered on the host.
- **Top-of-Block Declarative Phasers (Canonical Style)**: Placed strictly at the top of an enclosing `do ... end` block (before regular statements) so the happy path stays flat:
  - `on-restart do | :restart-name [pat] -> recovery end` installs `:keyword` recovery strategies without unwinding the stack.
  - `on-raise [err] do | :tag [pat] [if guard] -> ... end` handles signaled `raise` conditions directly without repeating `raise` on every arm.
  - `on-warn [w] do | :tag [pat] [if guard] -> ... end` handles advisory `warn` signals (which auto-resume with `()` if unhandled).
  - `on-effect [k] do | Eff-Name [pat] [if guard] -> ... end` handles custom algebraic effects.
  - Binding an explicit handle (`k`) in `on-effect` / `handle` arms provides `{ resume, restart, try-restart, has-restart, restarts, decline }`. In `on-raise` / `| raise` arms, the handle (`err`) intentionally omits `resume` (`{ restart, try-restart, has-restart, restarts, decline }`) for type soundness, and payloads in `on-raise`, `on-warn`, and `on-restart` have top type `not Never` (narrowed safely with runtime predicates such as `is-int` / `is-string` or structural tuple/list destructuring (and `is-record` + `record-to-map` for records)). Calling `err.try-restart :use-value v fallback` invokes `:use-value` if active on the live restart stack, or returns `fallback` without crashing if not active.
- **Inline Expression Forms**: `handle <expr> with [k] do ... end`, `handler [k] do ... end`, and `restart <expr> with do ... end` remain available when an inline expression form is preferred.

```kk
safe-div = (a, b) -> do
    on-restart do
        | :use-value v -> if is-int v do v else 0 end
    end
    if b == 0 do raise :math/zero-div a else a / b end
end

with-fallback = fallback thunk -> do
    on-raise err do
        | :math/zero-div _ -> err.try-restart :use-value fallback fallback
    end
    thunk ()
end

assert-eq (with-fallback 0 (-> safe-div (10, 0))) 0
```

## 8. Modules, `@pub` Encapsulation, and Rust-Native Disk Layout

- **Private-by-Default File Modules (`@pub`)**: Every `.kk` file evaluates top-to-bottom with all bindings, types, records, effects, traits, grammars, and macros **private by default**. Zero bare `pub` modifiers appear on declarations; instead, a module declares its exact public interface with `@pub { Name, local as exported, ... }` and re-exports imported modules or items with `@pub use db` / `@pub use db.{ fetch-user, User }`. Files with no `@pub` directive (such as `src/main.kk` or standalone scripts) execute normally and export an empty module.
- **Rust-Native Hermetic Disk Layout & Umibudo Workspaces**:
  - `src/lib.kk` is a package's library root (the sole export surface visible to external `Umibudo.toml` consumers); `src/main.kk`, `src/bin/<name>.kk`, `src/bin/<name>/main.kk`, and explicit `[[bin]]` entries define binary targets (selected via `--bin <name>` or `[package].default-run`), while `examples/<name>.kk` / `examples/<name>/main.kk` define runnable examples (`--example <name>`).
  - `[workspace]` manifests declare `members = ["crates/*"]` sharing a single workspace `Umibudo.lock`, `.umibudo/deps/` (with `.git` stripped after verified staging and integrity sealed under a pure-Rust full-tree SHA-256 + HMAC-SHA256 `.umibudo-checkout-seal`), and persistent `.umibudo/cache/` (with every `.kkb` and `.ii` check entry HMAC-SHA256 authenticated against a user-private `0o600` cache key before decode/parse), with `-p <pkg>` selecting workspace members across `kk run`, `kk build`, `kk check`, `kk test`, `kk tree`, `kk add`, `kk update`, and `kk doc`.
  - `[dev-dependencies]` are strictly isolated to `kk test`, `--example`, and `kk check --tests` of the top-level package (never exposed to `src/lib.kk`, `src/main.kk`, `src/bin/*`, or transitive dependents). Optional `[host]` and `[effects]` tables document backing Rust crates and algebraic effects for companion `.kk` shims (surfaced in `kk doc` and `kk tree`).
  - Submodules live under `src/` using either Rust 2018 layout (`src/net.kk` + `src/net/http.kk`) or classic directory layout (`src/net/mod.kk` / `src/net/main.kk`); duplicate file/directory module collisions are rejected statically.
  - **Zero ambient sibling injection**: sibling files and external packages are never injected into ambient scope. Every dependency must be explicitly imported via `use db`, `use db as database`, `use net.http as web`, `use db.{ fetch-user, User }`, or `use db.{..}` (`use db.{ fetch-user }` binds only `fetch-user` and does not put `db` in scope).
- **Inline `module do ... end`**: First-class immutable module expressions remain available for **value-level functors** (functions returning a `module do ... end` closing over runtime parameters, such as `std.ord.make-ops`) and **single-file opaque vaults** (`module do @pub { ... }; opaque record ... end`). Inline `module do ... end` blocks are private by default — identical to file modules — exporting only what they list in `@pub { ... }` or `@pub use ...`.

```kk
math = module do
    @pub { square, cube }
    internal-mul = a b -> a * b
    square = x -> internal-mul x x
    cube = x -> internal-mul (square x) x
end
use math.{ square, cube as c }
assert-eq (square 3 + c 2) 17
```

## 9. Hygienic Macros and Quasiquotation (`macro` / `quote`)

- `macro name = args -> body` executes a pure compile-time KikkoScript function over token trees (`Token-Tree`: `Block`, `Brace`, `List`, `Set`, `Form`, `Fn-Form`, `Iden`, `Label`, `Op`, `Op-Prefix`, `Op-Tight`, `Op-Postfix`, `Placeholder`, `Lit` — where `Lit` includes `Keyword` and `Regex`, and operator spacing is preserved through `quote` templates), receiving `Spanned-Token` (`{ item :: Token-Tree, span :: Int }`) nodes and accepting `Token-Node` (`Token-Tree | Spanned-Token`) outputs.
- `quote do ... end` builds hygienic `Block` token trees (`quote { ... }` builds `Brace`, `quote (...)` builds `Form`, `quote [...]` builds `List`) with `$var`, `$(expr)`, and `..$list` splicing.
- Macro-introduced binders are automatically alpha-renamed to prevent variable capture; caller arguments retain their original spans, and every expanded token carries a `MacroOrigin` provenance frame for diagnostics.
- **Lexical shadowing, pipe-RHS expansion, and private macro helpers**: Local value bindings (`x = ...`), lambda parameters, and pattern bindings lexically shadow outer macros of the same name. Macros are also expanded when invoked directly on the right-hand side of a pipeline (`val |> my-macro arg`). Exported module macros may call private helper functions inside their defining module without exposing those helpers publicly: the compiler routes them through private synthetic `<name>#mh` slots that remain hidden from external callers, `kk doc`, and `kk lsp`.

```kk
macro swap-pair = [a, b] -> quote do ($b, $a) end
macro adder = [k] -> quote do x -> x + $k end
assert-eq (swap-pair 1 2, 10 |> adder 5) ((2, 1), 15)
```

## 10. Raku S05 `grammar` Blocks and Ad-Hoc `/regex/`

- **Grammar blocks**: `grammar Name do [flags #{:a, :i}] [..Base] [token|rule|regex name { ... }]+ end` declares a composable grammar record exporting `Name.rule` directly:
  - `token name { ... }` compiles with `:r` (non-backtracking ratchet PEG token).
  - `rule name { ... }` compiles with `:r:s` (ratchet + sigspace).
  - `regex name { ... }` compiles with backtracking enabled.
  - Grammar-level `flags #{...}` (appearing before any rule in the `grammar` block) sets default modifiers across every rule declared in that block using bare flag keywords `:a` / `:ascii` (strict ASCII `\d`/`\s`/`\w`/`<alpha>`/`<alnum>`/`<space>`/`<ident>`) and `:i` / `:ignorecase` (e.g. `flags #{:a}` or `flags #{:a, :i}`).
  - In-body modifiers (`{ :a ... }`, `{ :!a ... }`, `{ :i ... }`, `{ :!i ... }`, `{ :!s ... }`, or scoped groups `[:a ...]`, `[:!a ...]`, `[:i ...]`, `[:!r ...]`) enable or negate flags for an individual rule body or subpattern without affecting sibling rules.
  - `..Base-Grammar` spreads and composes multiple base grammars and mixins cleanly (matching `{ ..base }` and `Record { ..base }`); later rules override earlier ones.
  - Line comments inside `/regex/` literals and `grammar` rule bodies use `;;` (not `#`), matching the rest of KikkoScript; quote a literal `;` as `';'`, `\;`, or `<[;]>`.
- **Ad-hoc `/regex/` literals**: `/pattern/`, `/:a pattern/`, and `/:i:a pattern/` compile inline regexes (with Raku `'...'` string literals inside so `/^'/nix/store/' <[a..z0..9]>+/` needs zero `\/` escapes, and Ruby whitespace rules keeping `a / b` division unambiguous).
- Supported Raku S05 constructs include:
  - Longest-Token Matching `|` vs. ordered choice `||`, declarative conjunction `&` vs. sequential conjunction `&&` (matching the exact same span across all branches, tighter than `|` / `||`), `proto` / `multi` `:sym<...>` and single-quoted raw `:sym('...')` (e.g. `multi token op:sym('->') { <sym> }` for operators containing `>`) LTM rule dispatch, and cut/commit operators `::` (alternation cut) and `:::` (rule cut).
  - Goal matching `~` (`'(' ~ ')' <expr>`, supporting `:sigspace`, right-associative nesting, and parameterized `$open ~ $close`), recording committed expected-closer diagnostics (`FAILGOAL` semantics pointing back to the opening delimiter's line and column) whenever the body matches and the closing goal fails.
  - Custom `<ws>` and built-in rule overrides: defining `ws` (or `ident`, etc.) inside a `grammar` block overrides implicit `:s`/`rule` sigspace and `<ws>` calls throughout the grammar.
  - Leading rule-body and inline scoped modifiers (`{ :a ... }`, `{ :!a ... }`, `[:i ...]`, `[:a ...]`, `[:!a ...]`, `[:s ...]`, `[:!r ...]`), capture markers `<( ... )>` trimming the returned match span, named capture aliases (`$<name>=<atom>`) with within-rule named capture backreferences (`$<name>`), positional captures `(...)` with within-rule `$0`, `$1`, ... capture backreferences (supporting backtracking, `:i` case folding, subrule scoping, `~` goal diagnostics, and Helix `flat_spans` highlighting), `$0` / `$<name>` / `$$` expansion in `regex-replace` templates, and effect-polymorphic callback substitution via `regex-replace-with`.
  - Character classes, `.` matching any UTF-8 scalar including `\n` (with `\N` excluding newlines, `\R` matching logical newlines, and CRLF-aware `$$`), hex/Unicode escapes (`\xHH`, `\x[HHHH]`, `\0`, `\e`, `\f`), and composite set arithmetic (`<alpha + [_ -]>`, `<[\x20..\x7E] - ["\\]>`).
  - Lookaheads, lookbehinds, and silent/negated calls: `<?before ...>`, `<!before ...>`, `<?after ...>`, `<!after ...>`, `<.rule>` / `<.sym>` (silent consuming), `<?rule>` / `<!rule>` / `<?sym>` / `<!sym>` (zero-width assertions).
  - Pure named parameterized rules (`token wrap($open, $close) { $open ~ $close <ident> }`, `<val('lambda')>`, `<hclose($delim)>`, `:i`-aware `<?eq($mode, 'lambda')>` / `<?eq($a, $b)>` / `<!eq(...)>`, parameter forwarding through `proto` `<*>` to `multi` `:sym` variants) and cached left-recursion detection.
- Pure `Result`-returning parsers (`grammar-parse-result`, `grammar-parse-spans`, `grammar-parse-opts`, `grammar-parse-spans-opts`, `grammar-scan-spans`, `grammar-scan-spans-opts`) and bounded tracers (`grammar-trace`, `grammar-trace-opts`) track farthest-failure diagnostics (`Parse-Error`: `kind`, `offset`, `line`, `col`, `rule`, `expected`, `found`, `committed`, `message`) with `~` goal-matching and `::` cut priority and configurable `Grammar-Opts { max-depth, max-steps, max-bytes }` resource bounds (default `std.grammar.default-opts` with uniform `16 MiB` `max-bytes`).
- **Statically typed heterogeneous `actions` blocks**: `actions Name for [mod.]Grammar do rule = ctx -> body ... end` binds a pure, statically checked reducer record (`Name.parse.<rule> :: String -> Result[t, Parse-Error]`, `Name.parse-opts.<rule> :: Grammar-Opts -> String -> Result[t, Parse-Error]`, `Name.reduce.<rule> :: Parse-Node -> Result[t, String]`) with heterogeneous per-rule return types (no sum-type wrapper), compile-time rule-name and field typo checks, static cardinality typing (`T` for unconditional `One`, `Option[T]` for `ZeroOrOne`, `List[T]` for `Many`) on every subrule, alias (`$<lhs>=<num>`), and `ctx.captures.<k>`, inherited `..Base` and cross-module `mod.Grammar` schemas, and symmetrical unquoted `proto`/`multi` `:sym<...>` / `:sym('...')` dispatch (`rule:sym<variant> = ctx -> ...`, `op:sym('->') = ctx -> ...`). Dynamic post-parse `Actions`, span, scanner, and source-location helpers also live in on-demand `std.grammar` (`default-opts`, `span-text`, `span-capture`, `make-line-index`, `offset-to-loc`, `span-to-loc`, `format-span-diagnostic`, `scan-spans`, `scan-spans-opts`, `find-all`, `find-all-opts`, `trace-opts`, `action-one`, `action-all`, `action-cap`, `reduce-tree`, `parse-with`, `parse-with-result`, `parse-with-opts`, `reduce-spans`, `walk-with`, plus string-keyed map reducers `parse-with-map`, `parse-with-result-map`, `parse-with-opts-map`, `reduce-tree-map`, `reduce-spans-map`, `walk-with-map` for runtime grammars), and grammars can be inspected interactively via `kk debug-grammar` (`--input-file`, `--why`, `--profile`, `--sort`, `--trace`, `--flamegraph`, `--dfa-report`, `--explain-dfa`, `--verify-dfa`, `--highlight`, `--json`, `--break`, `--break-fail`, `--ignore`, `--max-steps`, `--max-depth`, conditional `bp` breakpoints, `rf`/`rb`/`rg`/`until` run-until stepping, and `l`/`g`/`w`/`r` views).

```kk
grammar Nix-Tokens do
    flags #{:a}

    token ws {
        ;; Skip ASCII whitespace and Nix `#` line comments
        [ <[\ \t\n]> | '#' <-[\n\r]>* ]*
    }
    token ident { <alpha + [_]> <alnum + [_ -]>* }
    token unicode-word { :!a <alpha>+ }
end

grammar Kv do
    flags #{:a}

    ..Nix-Tokens
    token val { <digit>+ }
    rule  top { ^ $<k>=<ident> '=' :: $<v>=<val> $ }
end

actions Kv-Eval for Kv do
    val = ctx -> parse-int ctx.text |> result-or 0
    top = ctx -> (ctx.k, ctx.v)
end

use std.grammar.{ default-opts, span-capture, make-line-index, offset-to-loc }
parsed = grammar-parse-spans Kv "top" "# comment\nport = 8080\n"
ok = match parsed do
    | Ok root -> span-capture "# comment\nport = 8080\n" "v" root == Some "8080"
    | Err _   -> false
end
idx = make-line-index "# comment\nport = 8080\n"
assert-eq (ok, (offset-to-loc idx 10).line) (true, 2)
assert-eq (Kv-Eval.parse.top "# comment\nport = 8080\n" |> result-or ('', 0)) ('port', 8080)
assert-eq (Kv-Eval.parse-opts.top default-opts "port = 8080" |> result-or ('', 0)) ('port', 8080)
assert-eq (regex-match /:i cat ;; case-insensitive/ 'CAT' |> map-option .text) (Some 'CAT')
assert-eq ('123' ~~ /:a ^ \d+ $/, "caf\u{00E9}" ~~ Nix-Tokens.unicode-word) (true, true)
```

### Differences From Raku

KikkoScript's regex and grammar engine implements a deterministic, `#![no_std]`, zero-unsafe core subset of Raku Synopsis 05 (S05). Developers arriving from Raku should note these concrete differences:

- **No runtime interpolation or embedded code blocks**: Ad-hoc `/regex/` literals and `grammar` rule bodies are compiled statically at lex time into immutable `Regex` constants (`Data::Regex`). Variable/array/hash interpolation (`$var`, `@arr`, `%hash`, `<$subrule>`), embedded code blocks (`{ ... }`), code assertions (`<?{ ... }>`, `<!{ ... }>`), and dynamic pattern interpolation (`<{ ... }>`) are not supported. Runtime pattern construction from strings uses `regex-compile :: String -> Result[Regex, String]` (supporting leading inline `:adverbs` and multiline patterns). Parameterization inside grammars uses explicitly declared named rule parameters (`token hclose($delim) { ^^ <hspace>* $delim $$ }`, `<hclose($delim)>`, `<?eq($mode, 'lit')>` / `<!eq($mode, 'lit')>`) and compile-time `:sym<...>` / `:sym('...')` literal expansion via `<sym>`.
- **Positional `$0`/`$1` and named `$<name>` capture backreferences & S05 static capture numbering**: Within-rule positional captures follow Raku S05 `capnames` static slot numbering (0-based per capture scope, resetting across `|`/`||` branches and resuming at max branch width, isolated across unordered `&` branches, keeping optional skipped slots fixed without shifting `$1` into `$0`, opening a fresh hierarchical child scope inside nested `(...)` groups, and coalescing immediately contiguous quantified runs per NQP `BACKREF`, e.g. `/(\w)+ $0/` matching `"aaaa"` in `"aaaaa"`). Returned `Match.pos` has type `List[Option[String]]`, preserving interior skipped optional slots as `None` (distinct from matched empty `Some ""`) while trimming trailing `None` slots. Positional backreferences validate statically that enough `(...)` groups precede `$N` in the active scope, fail cleanly when an optional or 0-iteration `*` group did not match, work in Helix `flat_spans` highlighting (e.g. Rust raw strings `'r' ('#'*) '"' .*? '"' $0`), and honor `:i`/`:a` case folding (note: Rakudo/NQP compares `BACKREF` case-sensitively even under `:i`, whereas KikkoScript applies `:i` uniformly across literals, `$param`, `$0`, and `$<name>`). Within-rule named capture backreferences (`$<name>` without `=`) match the most recently captured `$<name>=<atom>` slice in the current rule scope (also usable in `~` goals), and `$0`, `$1`, `$<name>`, and `$$` all expand captures in `regex-replace` replacement strings.
- **`;;` line comments instead of `#`**: Comments inside `/regex/` literals and `grammar` bodies begin with `;;`, matching KikkoScript everywhere else. Quote a literal `;` as `';'`, `\;`, or `<[;]>` (unquoted `;` is rejected); unquoted `#` is rejected as unquoted punctuation (quote it as `'#'` or `<[#]>`).
- **Records + pure post-parse `actions` instead of OO grammar classes**: `grammar Name do ... end` evaluates to a plain immutable `Record` of `Regex` values composed via `..Base-Grammar` spread (later rules override earlier ones), with no `is` inheritance, `does` roles, `method`s, `has` state, or inline `{ make ... }` side effects interleaved with backtracking. Semantic actions run purely after parsing via statically typed `actions Name for Grammar do ... end` blocks or dynamic `std.grammar` reducers (`parse-with`, `reduce-tree`, `reduce-spans`, `walk-with`, and `*-map` variants).
- **Delimiters and quoted literals inside patterns**:
  - Ad-hoc regexes use `/pattern/` or `/:adverbs pattern/` only and are single-line (no `rx/.../`, `m/.../`, `s///`, or arbitrary paired delimiters like `rx{...}` / `rx«...»`; `rx`, `m`, `q`, `qq`, `qx`, `qqx` are ordinary identifiers). Multiline rules belong in `grammar` `{ ... }` (or custom `{=...={ ... }=...=}`) bodies.
  - Inside a regex pattern, both `'...'` and `"..."` are **non-interpolating** quoted literals with identical backslash escapes (`\n`, `\r`, `\t`, `\0`, `\e`, `\f`, `\xHH`, `\x[HHHH]`, `\\`, `\'`, `\"`).
- **Flags and modifiers**: Grammar blocks declare default flags with `flags #{...}` accepting `:a`/`:ascii` and `:i`/`:ignorecase`. Inside rule bodies (`{ :a ... }`, `{ :!a ... }`), `[ ... ]` groups (`[:a ...]`, `[:!a ...]`), and `/.../` regex literals (`/:a .../`), supported modifiers are `:i`/`:ignorecase`, `:r`/`:ratchet`/`:token`, `:s`/`:sigspace`, `:rule`, and `:a`/`:ascii` (KikkoScript's explicit ASCII-restriction modifier, which Raku does not define), plus negated forms (`:!i`, `:!r`, `:!s`, `:!a`). Raku match-call and substitution adverbs such as `:g`, `:ov`, `:ex`, `:c`, `:p`, `:nd`, `:m`, `:ii`, `:mm`, and `:Perl5` / `:P5` are not supported as regex adverbs (use `regex-match-at` for `:p`, `regex-match-from` for `:c`, `regex-find-all` / `regex-replace` / `regex-replace-with` for `:g`, `regex-replace-with` + `std.fmt.transfer-case` for `:ii`/`:samecase`, `grammar-*`, or Rust `CompiledGrammar` / `IncrementalHighlighter`).
- **`:sym<...>` / `:sym('...')` multi-dispatch**: `multi` rules require an explicit `:sym<variant>` or single-quoted raw `:sym('variant')` suffix (use `:sym('->')`, `:sym('>=')`, `:sym('>>')`, etc. for variants containing `>`, since Raku French-quote `:sym«...»` delimiters are not supported and double-quoted `:sym("...")` is rejected to keep `:sym` non-interpolating). Both forms canonicalize to the rule key `rule:sym<variant>`. Because grammars are backed by sorted records (`BTreeMap`), exact LTM score ties across `multi` variants break deterministically in lexicographical `:sym` key order rather than source declaration order. Arbitrary signature-based `multi token` dispatch is not supported.
- **Quantifiers, cuts, and left recursion**: Supported quantifiers are `*`, `+`, `?`, `** N`, `** N..M`, `** N..*` (with `?` lazy, `:` ratchet, and `%` / `%%` separators); `^` exclusive range endpoints (`** 1..^5`) and code-driven counts (`** { ... }`) are not supported. Standalone `:` (single-colon commit) and `<commit>` / `<cut>` assertions are not implemented (use `::`, `:::`, or postfix `a+:`). Left-recursive grammar cycles are rejected statically (`:std/grammar-left-recursion`).
- **Unicode, escapes, and anchors**: Default Unicode mode matches on UAX #29 extended grapheme cluster boundaries with Unicode 17.0 NFC canonical equivalence (`.` and `\N` consume full graphemes including `\r\n`, literals/backrefs/character classes honor canonical NFC equivalence, and `:i` uses Unicode §3.13 canonical caseless folding `toNFC(toCasefold(toNFD(x)))`), while `:a` restricts to strict ASCII/scalar mode. Unicode named characters (`\c[...]`), property classes (`<:Lu>`, `<:Script<...>>`, `\p{...}`), octal `\o`, and Unicode guillemet anchors `«` / `»` (use ASCII `<<` / `>>`) are not implemented. Under `:i` without `:a`, `<[...]>` character ranges fold single-scalar mappings only.
- **Bounded sandbox execution**: All regex and grammar matching enforces deterministic step budgets, recursion/CPS depth limits, input byte caps, output/trail allocation caps, and optional lookbehind scan windows (`max_lookbehind_bytes` in Rust `GrammarOptions`) to prevent ReDoS and stack exhaustion.

## 11. Built-In Prelude and On-Demand `std` Modules

- **Always loaded**: `prelude.kk` provides core list/map/set/string/math/option/result/bytes/regex combinators (`count`, `list-reverse`, `first`, `rest`, O(1) `list-get`, `list-last`, `list-get-or`, `list-slice`, FBIP `list-set` / `list-update`, & `nth`, `map`, `filter`, `keep`, `some`, `reduce`, `try-reduce`, `for-each`, `find-index`, `take-while`, `drop-while`, `split-by`, `trait Eq` / `eq` gating `==` and `!=`, `Ordering` (`LT | EQ | GT`) and `trait Ord` / `compare` backing polymorphic `list-sort`, `range`, `enumerate`, `enumerate-from`, `zip`, `zip-with`, `transpose`, `map-zip`, `partition`, `partition-all`, `dedupe`, `distinct`, `frequencies`, `group-by`, `index-by`, `select-keys`, `map-dissoc`, `dissoc-keys`, `rename-keys`, `merge-with`, `update-keys`, `update-vals`, `deep-merge`, `get-in`, `assoc-in`, `update-in`, `set-intersect`, `set-is-subset`, `div-euclid`, `rem-euclid`, `is-nan`, `is-inf`, `is-finite`, pure `parse-rat`, strict-by-default `bytes-from-hex`, grapheme-first string ops including `str-at`, `str-index-of`, `str-index-of-from`, `str-last-index-of`, `str-last-index-of-from`, `str-strip-prefix`, `str-strip-suffix`, `str-split-once`, `str-rsplit-once`, alongside `str-to-bytes`, `str-byte-index-of`, `str-byte-index-of-from`, `str-byte-last-index-of`, `str-byte-last-index-of-from`, `str-scalars`/`str-scalar-len`/`str-scalar-slice`, total `str-byte-slice-opt`, recoverable `str-byte-slice` signaling `:std/invalid-utf8-boundary`, Unicode 17.0 `str-nfc`/`str-nfd`/`str-nfkc`/`str-nfkd`/`str-is-nfc`/`str-canon-eq`/`str-canon-cmp`/`str-fold-case`, `option-or`, `result-or`, data-last `ok-or` & `map-err`, `regex-compile`/`regex-match-at`/`regex-match-from`/`regex-replace-with`, polymorphic `trait Into` / `into`, and polymorphic `trait Arith` with `zero`, `one`, `add`, `sub`, `mul` backing `inc`, `dec`, `sum`, `product`), `assert`, `assert-eq`, `assert-raises`, hygienic control/pipeline macros (`when`, `unless`, `if-not`, `if-let`, `when-match`, `when-pipe`, `some-pipe`, `comment`), diagnostic `tap` (`warn :tap/value`), condition/restart & `State` helpers, `Option`/`Result`/`Token-Tree`/`Spanned-Token`/`Token-Node`, condition payload records (`Contract-Fail`, `Op-Cond`, `Index-Cond`, `Cond-Msg`, `Unwrap-Err-Cond`, `Assert-Eq-Cond`, `Byte-Slice-Cond`), static `trait To-String` (`to-string`), and universal bounded DAG-safe `inspect :: a -> String` with zero `mut` bindings.
- **On-demand stdlib loading (compiled only when referenced; 20 modules)**:
  - `std.ii`: `#![no_std]` inert `.ii` data format parser (`parse`, `parse-with`, `parse-with-strict`, `resolve-tags`, `resolve-tags-strict`), canonical serializers (`stringify`, `stringify-pretty`, plus fallible `try-stringify` and `try-stringify-pretty` returning `Result[String, String]` on invalid identifiers/tags), comment-preserving formatter (`format`, also backing `kk fmt` on `.ii` files), JSON bridge (`from-json`, `to-json`), and typed `Option` accessors (`get-key`, `get-keyword`, `get-field`, `get-index`, `get-in`, `as-bool`, `as-int`, `as-rat`, `as-float`, `as-string`, `as-keyword`, `as-list`, `as-map`, `as-set`, `as-record`, `as-option`, `as-tag`), supporting `;;` comments (rejecting raw NUL and `0x7F`), `true`/`false`, exact `Rat` decimals (`0.1`, `#rat "1/3"`), `'raw'` strings, `"""..."""`/`'''...'''` dedenting heredocs (both single-quoted and double-quoted strings/heredocs uniformly reject raw `< 0x20` control bytes including NUL, ESC, and bare `\r`), `:ns/kw` keywords, `[...]`, `{ :k v }`, `#{...}`, `#_` discard, nominal `Record { k = v }`, `Some`/`None`, and extensible tagged literals (`#inst`, `#uuid`, host-registered tags).
  - `std.spec`: data-driven specification and validation module (`Spec`, `Spec-Problem`, `Spec-Report`, `Keys-Spec`, `pred`, `matching`, `named`, `from-regex`, `one-of`, `in-range`, `and-of`, `all-of`, `or-of`, `option`, `result`, `by`, `prism`, `list-of`, `list-bounded`, `set-of`, `map-of`, `tuple2`, `tuple3`, `keys`, `req-key`, `opt-key`, `closed-keys`, `is-valid`, `explain-data`, `explain-str`, `validate`, `assert-valid`) re-exporting `std.pred.Accepts` and its built-in impls (`~~`) and signaling `:std.spec/invalid`.
  - `std.fmt`: pure zero-`mut` formatting builders (`concat`, `join`, `join-lines`, `bracket`, `kv`, `indent`, `pad-left`, `pad-right`, `pad-left-with`, `pad-right-with`, `int-to-hex-padded`, `transfer-case`), re-exporting prelude's `To-String` trait and `to-string`.
  - `std.pred`: multi-parameter `Accepts` smartmatch protocol (`trait Accepts[pat, val] can e`), `Int-Range`, `in-range`, `matches`, and predicate combinators (`eq-to`, `not-eq`, `one-of`, `both`, `either`, `complement`, `all-of`, `any-of`, `by`).
  - `std.queue`: pure zero-`mut` persistent O(1) amortized two-slice FIFO queue (`opaque record Queue[a]` with exported `impl Eq` and `impl To-String`, plus `empty`, `singleton`, `from-list`, `to-list`, `is-empty`, `count`, `peek`, `push`, `push-all`, `pop`, `filter`), shared internally by `std.concurrency`.
  - `std.concurrency`: cooperative structured concurrency (`scope`, `sub-scope`, `fork`, `await`, `await-all`, `cancel-task`, `race`, `race-all`, `yield`), `Task-Handle`, `Scope-Handle`, and bounded queues (`make-queue` returning `Async-Queue { send, recv, close, try-send, try-recv }`, plus `try-send`/`try-recv` helpers) with isolated `race` loser cancellation.
  - `std.supervisor`: pure zero-`mut` OTP-inspired supervision trees (`supervise`, `supervise-strict`, `default-opts`, `child-spec`) built on `std.concurrency` with `One-For-One`, `One-For-All`, and `Rest-For-One` strategies, `Permanent`/`Transient`/`Temporary` child policies, and sliding-window restart-intensity circuit breaking.
  - `std.json`: `#![no_std]` native RFC 8259 JSON parsers (`parse`, `parse-exact`, plus duplicate-key-rejecting `parse-strict` and `parse-exact-strict`), deterministic key-sorted serializers (`stringify`, `stringify-pretty`, and finite-checked `stringify-strict` / `stringify-pretty-strict` backed by `json-stringify-strict` / `json-stringify-pretty-strict`), static `To-Json` / `From-Json` traits (built-in impls for `Json`, `()`, `Bool`, `Int`, `Float`, `String`, `Option[a]`, `List[a]`, `Map[String, a]`) with drivers (`encode`, `encode-pretty`, `decode`, `decode-strict`), composable `Result`-returning decoders (`field`, `field-opt`, `field-or`, `at`, `decode-list`, `decode-map`, `decode-null`, `decode-bool`, `decode-int`, `decode-num`, `decode-string`), and typed `Option` accessors (`get-field`, `get-index`, `get-in :: List[String | Int] -> Json -> Option[Json]`, `as-string`, `as-int`, `as-num`, `as-bool`, `as-array`, `as-object`).
  - `std.par`: opt-in host-backed bounded data parallelism (`map`, `filter`, `flat-map`) with shared atomic step/memory budgets across worker threads and a 4-way `ParSafetyCheck` runtime validator (`Clean`, `SharedMutOrCont`, `InputTooDeep`, `BudgetExceeded`) that fast-skips shallow primitive-only containers while metering scan work against `step_budget`, deduplicates shared heap graphs and pure recursive `RecGroup` closures via visited sets, walks arguments captured inside partially applied curried `HostFn`s, rejects closures capturing `mut` upvalues, live continuations/handler handles, or impure host functions (`HostFn` where `is_pure()` is `false`), reports a `"Resource"` error when an oversized compound graph exceeds the safety scan node budget (`InputTooDeep`), and reports a `"Budget"` error when safety scanning exceeds the configured step budget (`BudgetExceeded`).
  - `std.io`: standard I/O streams, echo-off password prompts (`read-password` via `effect Read-Password`, and zeroize-on-drop `read-password-secret` returning `Result[Option[Secret-Bytes], String]` via `effect Read-Password-Secret`), TTY queries, clean `defer`-unwinding `exit`, and pure zero-`mut` test capture (`print`, `println`, `eprint`, `eprintln` accepting any `To-String[a]`, plus `flush`, `read-line`, `read-stdin`, `read-stdin-bytes`, `read-password`, `read-password-secret`, `is-tty`, `exit`, `with-io-buffer`).
  - `std.cli`: pure zero-`mut` declarative CLI flag/option/subcommand parser and `--help`/`--version` generator (`Cmd-Spec`/`Cmd-Info` with `subcommand-required :: Bool`, `Flag-Spec`, `Opt-Spec` enforcing `multiple :: Bool`, `Arg-Spec` with `variadic :: Bool`, `Parsed-Cli` with global parent flag/option inheritance across subcommand dispatch — accepted before or after subcommands and shown under `GLOBAL OPTIONS:` in `format-help` — and POSIX `--` positional routing into declared args and `rest`, `Cli-Outcome`, `cmd-spec`, `parse-args`, `parse-os-args`, `format-help`, `has-flag`, `get-opt`, `get-opt-or`, `get-opts`, `get-arg`, `get-int-opt`, `get-enum-opt`, `get-key-val-opts`).
  - `std.term`: capability-gated zero-`mut` terminal & TUI toolkit (`Term-Key`, `Term-Event`, `Dirty-Step` [`No-Redraw | Redraw | Quit`], `size`, `write`, `read-event`, `with-tui`, `with-suspended-tui`, `with-raw-term`, `with-alt-screen`, `with-hidden-cursor`, `run-app`, flicker-free DEC 2026 row-clipped `run-app-dirty` querying `Term-Size ()` once and tracking `Ev-Resize`, ANSI-preserving `truncate-width`, `pad-width-left`, `pad-width-right`, `draw-box`, `render-list`, `render-table`, `render-status-bar`, `render-progress`, `wrap-text`, `vstack`, `hstack`, ANSI styles honoring `NO_COLOR`, and `with-mock-term`).
  - `std.path`: pure zero-`mut` lexical POSIX path utilities (`is-abs`, O(N) `normalize`, `join`, `join-all`, `split`, `dirname`, `basename`, `ext`, `stem`, `with-ext`, `relative`).
  - `std.os`: opt-in host-backed OS, filesystem, clock, env, CSPRNG, jailed `Dir-Cap` (`type Dir-Cap = UserData`), and subprocess capabilities (hygienic `cmd` and `cmd-in` macros, `exec-proc`, `exec-proc-batch` via `effect Exec-Proc-Batch`, `Batch-Opts` + `default-batch-opts` + `exec-proc-batch-opts` with `fail-fast` via `effect Exec-Proc-Batch-Opts`, `default-proc`, `exec-interactive`, `default-interactive-proc`, `exec`, `exec-shell`, `env`, `env-all` via `effect Read-All-Env`, `clock-now`, `clock-monotonic`, `sleep-ms`, `format-utc-iso8601`, `args`, `pid`, `cwd`, `which`, `read-file`, `read-bytes`, `lstat`, `csprng-bytes`, `uid`, `umask`, `mktemp-dir`, `with-temp-dir`, `dir-cap` via `effect Dir-Lookup`, `dir-caps` via `effect Dir-Caps`, `dir-open-sub` via `effect Dir-Open-Sub`, `dir-downgrade-ro` via `effect Dir-Downgrade-Ro`, `dir-path`, `dir-read-file`, `dir-read-bytes`, `dir-sha256-hex` via `effect Dir-Sha256-Hex`, `dir-sha256-bytes` via `effect Dir-Sha256-Bytes`, `Write-Opts` + `default-write-opts` + `default-secret-write-opts`, `dir-write-bytes`, `dir-write-bytes-opts`, `dir-write-secret`, `dir-write-secret-opts` dispatching `Dir-Write-Bytes` or `Dir-Write-Bytes-Sync`, `dir-write-file`, `dir-write-file-opts`, `dir-lstat`, `dir-stat` via `effect Dir-Stat`, `dir-list`, `dir-walk` and `dir-walk-entries` via `effect Dir-Walk-Entries`, `dir-mkdir`, `dir-mkdir-all`, `dir-chmod`, `dir-remove`, `dir-remove-all`, `dir-remove-temp` via `effect Dir-Remove-Temp`, `dir-symlink`, `dir-readlink`, `dir-rename`) with Choice B records and ADTs (`Proc-Cwd` [`Cwd-Path | Cwd-Dir`], `Proc-Stdin` [`Stdin-Bytes Bytes | Stdin-Secret Secret-Bytes`], `Proc-Req` with `cwd :: Option[Proc-Cwd] = None`, `stdin :: Proc-Stdin = Stdin-Bytes (bytes-empty ())`, `env :: Option[Map[String, String]] = None`, and `timeout-ms :: Option[Int] = None` for concise `Proc-Req { argv = [...], .. }` construction, `Batch-Opts` with `max-concurrency = 4` and `fail-fast = false`, `Interactive-Proc-Req` with `cwd :: Option[Proc-Cwd] = None` and `env = None`, `Proc-Output` with `signal`, `Write-Opts` with `mode = None` and `sync = false`, `Fs-Stat` with `uid`/`gid`/`nlink`/`dev`/`ino`/`mtime-ms`, `Os-Uid-Info` with `uid`/`euid`/`svuid`/`fsuid` [`fsuid` is Linux-only / `None` on non-Linux Unix], `Mktemp-Dir`, `Dir-Path`, `Dir-Write-Req`, `Dir-Mode-Req`, `Dir-Symlink-Req`, `Dir-Rename-Req`, `Dir-Walk-Entry`).
  - `std.net`: opt-in host-backed non-blocking binary TCP networking (`Tcp-Open`, `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`, curried `tcp-open`, binary `tcp-write` / `tcp-write-secret` / `tcp-try-read`, UTF-8 `tcp-write-str` / fail-closed `tcp-try-read-str`, `tcp-close`, and `Tcp-Write-Data` [`Tcp-Bytes Bytes | Tcp-Secret Secret-Bytes`], `Tcp-Read` [`Tcp-Data Bytes | Tcp-Eof | Tcp-Would-Block | Tcp-Err String`], `Tcp-Read-Str` [`Tcp-Str-Data String | Tcp-Str-Eof | Tcp-Str-Would-Block | Tcp-Str-Err String`], `Tcp-Target`, `Tcp-Write-Req`, `Tcp-Read-Req`).
  - `std.grammar`: grammar CST, location-index, and scanner types (`Parse-Node`, `Span-Node`, `Parse-Error`, `Grammar-Opts` with uniform `16 MiB` default `max-bytes`, `Line-Index`, `Source-Loc`, `Scan-Span`, `Span-Diagnostic`, `Action-Ctx`, `Span-Action-Ctx`, `Action-Env-Ctx`) and pure helpers (`default-opts`, `span-text`, `span-capture`, `make-line-index`, `offset-to-loc`, `span-to-loc`, `format-span-diagnostic`, `make-span-formatter`, `scan-spans`, `scan-spans-opts`, `find-all`, `find-all-opts`, `trace-opts`, `action-one`, `action-all`, `action-cap`, `reduce-tree`, `parse-with`, `parse-with-result`, `parse-with-opts`, `reduce-spans`, `walk-with`, plus string-keyed map action reducers `reduce-tree-map`, `parse-with-map`, `parse-with-result-map`, `parse-with-opts-map`, `reduce-spans-map`, `walk-with-map`).
  - `std.map`: open-map data selectors (`Map-Select-Spec`, `Map-Selected`, `Map-Selected-All`, `select`, `select-all`), nested-path operations (`get-in`, `assoc-in`, `update-in`, `deep-merge`), and keyword map qualification (`qualify-keys`).
  - `std.stream`: zero-allocation push-fold transducers (`then-flow`, `mapping`, `filtering`, `keeping`, `flat-mapping`, `taking`, `dropping`, `taking-while`, `dropping-while`, `deduping`, `chunking`), composable `Sink` records (`to-list`, `to-set`, `to-map`, `to-map-by`, `to-joined`, `to-sum`, `to-product`, `to-count`, `to-first`, `to-last`, `to-any`, `to-all`, `sink-map`, `sink-both`), and drivers (`collect`, `collect-raw`, `into-list`, `into-set`, `into-map`, `transduce`, `run`, `collect-queue`).
  - `std.ord`: `Ordering`-returning composable comparators (`compare-num`, `compare-int`, `compare-float`, `compare-rat`, `compare-bool`, `compare-str`, `compare-str-nfc`, `compare-keyword`, `compare-by`, `reverse`, `then-compare`, `sort-with`, `sort-by`) and the value-level `make-ops` functor (`lt`, `le`, `gt`, `ge`, `eq`, `min`, `max`, `clamp`, `sort`, `is-sorted`, `min-in`, `max-in`, plus pre-built `int-ops`, `str-ops`, `nfc-ops`, `keyword-ops`).
  - `std.crypto`: pure zero-`mut` `#![no_std]` cryptographic digests, MACs, key derivation, strict RFC 8032 Ed25519 signature verification, constant-time equality, and zeroize-on-drop `Secret-Bytes` wrappers (`sha256`, `sha256-hex`, `hmac-sha256`, `hmac-sha256-secret`, `sha512`, `sha512-hex`, `hmac-sha512`, `hmac-sha512-secret`, `blake2b`, `blake2b-hex`, `blake2b-keyed`, `blake2b-keyed-secret`, `blake3`, `blake3-hex`, `blake3-keyed`, `blake3-keyed-secret`, `blake3-derive-key`, `blake3-derive-key-secret`, `ed25519-verify`, `ct-eq`, `secret-ct-eq`, `secret-from-bytes`, `secret-from-str`, `secret-expose`, `secret-len`).

```kk
encoded = match std.json.parse "{\"ok\":true,\"items\":[1,2,3]}" do
    | Ok doc  -> std.json.stringify doc
    | Err msg -> msg
end
assert-eq encoded "{\"items\":[1,2,3],\"ok\":true}"
ii-doc = unwrap (std.ii.parse "{ :db/host \"127.0.0.1\", :db/timeout 0.1, :env :prod }")
assert-eq (std.ii.get-keyword :db/timeout ii-doc |?> std.ii.as-rat) (Some (rat 1 10))
assert-eq (std.path.join '/etc/kikko' '../kikko/config.kk') '/etc/kikko/config.kk'
assert-eq (list-get 1 [10, 20, 30] |> ok-or 'missing' |> result-or 0) 20
assert-eq ((None :: Option[Int]) |> ok-or 'empty' |> map-err (e -> "err:" ~ e)) (Err 'err:empty')
(io-res, io-out, io-err) = std.io.with-io-buffer ['hello'] (-> do
    line = std.io.read-line () |> option-or ''
    std.io.println ("got:" ~ line)
    std.io.eprint 'warn'
    'done'
end)
assert-eq (io-res, io-out, io-err) ('done', "got:hello\n", 'warn')
```

## 12. Capability-Gated Host Effects (`std.os`), `kk run` Confinement & `kk build`

Core KikkoScript runs with zero ambient OS access (`#![forbid(unsafe_code)]`, `#![no_std] + alloc`). Scripts opt into OS resources explicitly via `std.os` (including hygienic shell-free `std.os.cmd [...]` / `std.os.cmd-in dir [...]` macros and `std.os.exec-proc` / `std.os.exec`), `std.io`, `std.term`, and capability-gated effects granted either on Rust [`Host`](embedding-rust.md) or via `kk run` CLI confinement flags (running `.kk` sources, packages, or `.kkb` bytecode bundles, with `-- ARGS...` forwarding guest arguments to `Os-Args`):

- `--sandbox`: runs with deterministic resource ceilings (`--step-budget` <= `5_000_000`, `--memory-budget` <= 16 MiB, `--max-frames` <= `256`, `--max-io-bytes` <= 4 MiB; higher values are rejected and lower values are honored) and user macros disabled while rejecting all 20 conflicting flags (`--allow-shell`, `--allow-exec`, `--allow-exec-interactive`, `--allow-exec-env`, `--allow-exec-env-override`, `--rw-dir`, `--allow-mktemp`, `--allow-tcp`, `--allow-env`, `--allow-term`, `--allow-csprng`, `--allow-uid`, `--allow-pid`, `--allow-cwd`, `--allow-which`, `--allow-clock`, `--allow-par`, `--max-par-threads`, `--exec-timeout-ms`, and `--cache-dir`; ambient `KK_CACHE_DIR` and `XDG_CACHE_HOME` are ignored under `--sandbox`); read-only `--ro-dir` remains permitted under `--sandbox`.
- `--forbid-root`: fails closed if real, effective, saved, or filesystem UID is `0` or UID lookup fails.
- `--forbid-shell`: explicitly forbids legacy `Exec-Shell`, rejecting conflicts with `--allow-shell` while keeping shell-free `std.os.cmd` / `std.os.cmd-in`, `std.os.exec-proc`, and `std.os.exec-proc-batch` governed by `--allow-exec`.
- `--forbid-net`: forbids all `Tcp-*` effects and disables git dependency fetches for offline execution.
- `--allow-exec PROG[,PROG...]`: permits shell-free `std.os.cmd` / `std.os.cmd-in`, `std.os.exec-proc` (`Exec-Proc`: `Proc-Req { argv, cwd, stdin, env, timeout-ms } -> Result[Proc-Output, Proc-Error]`), bounded concurrent `std.os.exec-proc-batch` (`Exec-Proc-Batch`, capped by `--max-par-threads`), and `Exec` for allowlisted executables only while keeping both `Exec-Shell` and `Exec-Interactive` disabled. Rejects relative executable paths (such as `./tool`), resolves bare names strictly against absolute `PATH` entries with zero `execvp` fallback, uses clean `env_clear()` by default, supports unified `cwd :: Option[Proc-Cwd]` (capability-bearing `Cwd-Dir (cap, rel)` inside pinned `Dir-Cap` roots or policy-confined `Cwd-Path path`), and returns non-zero exits and Unix termination signals in `Ok (Proc-Output { stdout, stderr, exit-code, signal })`.
- `--allow-exec-interactive PROG[,PROG...]`: explicitly grants stdio-inheriting `std.os.exec-interactive` for allowlisted executables (rejecting relative paths), supporting unified `cwd :: Option[Proc-Cwd]` (`Cwd-Path` and capability-bearing `Cwd-Dir`), suspending/restoring active `TermDriver` raw mode, and enforcing host timeouts and env policies.
- `--allow-exec-env KEY[,KEY...]` & `--allow-exec-env-override KEY[,KEY...]`: unified two-tier subprocess environment policy separating read-only host inheritance from explicit guest overrides. `--allow-exec-env` forwards allowlisted host environment variables **read-only** as the subprocess base environment without permitting guest `Proc-Req.env` overrides; `--allow-exec-env-override` explicitly permits guest `Proc-Req.env` overrides for Tier 2 operational keys (such as `CARGO_TARGET_DIR`, `CARGO_HOME`, `RUSTC`, `RUSTFLAGS`, `PATH`, `HOME`, `XDG_*`, `NIX_CONFIG`, `TMPDIR`, `SSL_CERT_*`, `*_PROXY`). Tier 1 code-injection variables (`LD_*`, `DYLD_*`, `GLIBC_TUNABLES`, `RUSTC_WRAPPER`, `CARGO_BUILD_RUSTC_WRAPPER`, `GIT_SSH*`, `PYTHON*`, `NODE_OPTIONS`, `KK_CACHE_DIR`, etc.) are hard-blocked in both modes.
- `--exec-timeout-ms MS`: sets the host wall-clock subprocess timeout in milliseconds for `Exec-Proc`, `Exec-Proc-Batch`, and `Exec-Interactive` on both `kk run` and `kk build`.
- `--ro-dir [NAME=]PATH` / `--rw-dir [NAME=]PATH`: rejects `..` traversal and leaf symlinks, canonicalizes the validated anchor once (tolerating OS ancestor symlinks such as `/tmp -> /private/tmp` or `/var/run -> /run`), and registers jailed read-only or read-write `Dir-Cap` handles acquired via `std.os.dir-cap` (`effect Dir-Lookup`) and enumerated via `std.os.dir-caps` (`effect Dir-Caps`) with zero ambient lexical globals. Supports capability attenuation (`dir-open-sub`, `dir-downgrade-ro`), fail-closed pinned root `(dev, ino)` checks, kernel `O_NOFOLLOW | O_NONBLOCK`, streaming `dir-sha256-hex` / `dir-sha256-bytes` (64 KiB chunks bounded by host `max_hash_bytes` without VM heap loading), atomic `dir-write-bytes` / `dir-write-file` (`0o600` default), `dir-write-secret` (`0o600`, `sync = true` default via `default-secret-write-opts` without materializing plaintext `Bytes`), and `dir-write-bytes-opts` / `dir-write-file-opts` / `dir-write-secret-opts` taking `Write-Opts { mode, sync }` (explicit `0..=0o777` via fd-level `fchmod` with setuid/setgid/sticky forbidden, plus optional `fsync` on temp file and parent directory across `rename`), `dir-lstat` and jailed symlink-following `dir-stat` (returning `Fs-Stat` with `nlink`, `dev`, `ino`, and `mtime-ms`), `dir-list`, non-symlink-following `dir-walk` and single-pass `dir-walk-entries` (both backed by `Dir-Walk-Entries`, depth cap `64`, entry cap `16,384`, cumulative path byte cap `4 MiB`), `dir-mkdir-all` (depth cap `64`), `dir-remove-all`, `dir-remove-temp` (revoking `mktemp-dir` caps and freeing the per-host temp quota), `dir-symlink` (relative targets without `..` only), `dir-readlink`, `dir-rename`, and `dir-chmod` refusing symlinks (including `0o000`..`0o300` modes).
- `--allow-csprng`, `--allow-uid`, `--allow-mktemp DIR`, `--allow-env KEY[,KEY...]`, `--allow-clock`, `--allow-tcp HOST:PORT[,...]`, `--allow-stdin`, `--allow-term`, `--allow-pid`, `--allow-cwd`, `--allow-which`, `--allow-par`, `--max-par-threads N`: granular opt-in grants for `/dev/urandom`, identity/umask (`Os-Uid-Info { uid, euid, svuid, fsuid }` where `fsuid` is Linux-only / `None` on non-Linux Unix, and Linux procfs / FreeBSD `procstat` `umask`), `0o700` staging directories (without widening subprocess CWD roots to `/tmp`), allowlisted environment variables (`Read-Env` and `Read-All-Env` / `std.os.env-all`), wall/monotonic clock + bounded sleep, `(host, port)` TCP endpoints, bounded per-call-locking stdin (plus opt-in echo-off interactive TTY `Read-Password` / `std.io.read-password` and `Read-Password-Secret` / `std.io.read-password-secret` outside `--sandbox`, suspending active raw TUI mode safely), zero-`unsafe` POSIX TUI driver (preserving `OPOST`/`ONLCR`, clean reader shutdown on exit, `-1` blocking timeout, Linux VT F1–F5 & resize detection), process metadata, and bounded multi-core parallelism.
- `--max-io-bytes BYTES`, `--step-budget N`, `--memory-budget BYTES`, `--max-frames N`: deterministic I/O byte caps (wired across stdin, `Dir-Cap` reads/writes, `mktemp-dir`, and subprocess output; default 4 MiB) and VM resource bounds.
- `--cache-dir DIR`, `--no-cache`, `KK_CACHE_DIR`, and `XDG_CACHE_HOME`: control where `kk run`, `kk check`, `kk build`, `kk test`, and `kk clean` store or clear HMAC-authenticated persistent package bytecode caches (`check/` and `kkb/`) so running, testing, or checking an Umibudo package leaves source repositories completely clean (zero `.umibudo/` writes inside the repo). Resolution precedence is: (1) `--no-cache` (disables all cache reads and writes; conflicts with `--cache-dir`), (2) `--cache-dir <DIR>` (namespaced under `<DIR>/<16-hex-repo-hash>`; conflicts with `--no-cache` and `--sandbox`; also hosts the `cache.key` fallback for both bytecode caches and `.umibudo/deps/` git checkout sealing when `$HOME` and `$XDG_CACHE_HOME` are read-only), (3) non-empty `KK_CACHE_DIR` (namespaced under `<KK_CACHE_DIR>/<16-hex-repo-hash>`, also used as a `cache.key` fallback), (4) valid absolute `XDG_CACHE_HOME` (stored under `<XDG_CACHE_HOME>/kikkoscript/umibudo-cache/<16-hex-repo-hash>`), and (5) fallback `<lock_root>/.umibudo/cache/`. Explicit `--cache-dir` and `KK_CACHE_DIR` paths reject empty values, NUL bytes, `..` traversal, leaf symlinks, non-directory files, and relative intermediate symlinks while tolerating OS ancestor symlinks on absolute paths; all cache directory creation and writes enforce symlink-free traversal, `0o700` key directory creation, and `O_NOFOLLOW`.
- **`kk build [OPTS] [PATH]` & Nix `mkKikkoScriptBin`**: compiles a `.kk` script, package, or workspace target (`-p`, `--bin`, `--example`, `--locked`, `--offline`, backed by HMAC-authenticated persistent caching) into a least-privilege standalone self-executing binary (`KKBEXEC2` footer authenticating both `.kkb` v2 bytecode and `.ii` capability policy under a full 256-bit SHA-256 digest + `Lambda::verify_detailed()`, guarded by a patched `.data` `STANDALONE_SENTINEL` so built binaries fail closed with exit 1 if `current_exe()` or trailer verification fails rather than falling back to CLI parsing), a standalone `.kkb` bundle (`--bytecode`, runnable via `kk run app.kkb` under the full confinement flag matrix, with `--sandbox` enforcing untrusted reserved-`EffectId` rejection), or an embeddable Rust source module (`--emit-rust`). Unless `--no-typecheck` is passed, `kk build` statically cross-checks the target's residual top-level `EffectRow` (including linked child module initialization effects and verified against HMAC-authenticated cached check metadata on warm cache hits) against the resolved `BuildCapabilities`, rejecting any capability-disabled OS effect across all modes and rejecting custom or embedder-only effects on standalone and `--emit-rust` targets while keeping runtime defense-in-depth intact. Self-extracting `KKBEXEC2` binaries read their embedded trailer via `std::env::current_exe()`, which fails closed in `/proc`-less Linux sandboxes (`/proc/self/exe` unavailable) and falls back to `argv[0]`/`PATH` on OpenBSD; for `/proc`-less cages and OpenBSD deployments, either compile via `--emit-rust` (or `flake.nix` `lib.${system}.mkKikkoScriptBin { emitRust = true; ... }`, producing an offline static-PIE musl binary with `dontStrip = true; dontPatchELF = true;`, `allowedReferences = []`, and `postFixup` static-PIE ELF verification) or distribute the static `kk` binary alongside a separate `.kkb` file (`kk build --bytecode` + `kk run app.kkb`). `flake.nix` also exports `lib.${system}.mkKikkoScriptBin` for `KKBEXEC2` packaging (setting `dontStrip = true; dontPatchELF = true;` automatically to preserve the authenticated trailer; passing `bin = "<name>"` builds a `[[bin]]` package target with `--bin <name>` and defaults `entry` to `"."`, and `trustManifestCaps = true` explicitly forwards `--trust-manifest-caps` in both `emitRust = true` and `KKBEXEC2` modes) and `checks.${system}.static` verifying static-PIE musl `kikkoscript-static`. Build profiles (`--profile pure|sandbox|cli|script`) default to least-privilege `cli` (no ambient `Exec-Shell`, no ambient `PosixTermDriver`, no ambient process env, no ambient network) with explicit CLI opt-ins (`--forbid-root`, `--allow-term`, `--allow-ro-dir`, `--allow-rw-dir`, `--allow-exec`, `--allow-exec-interactive`, `--allow-exec-env`, `--allow-exec-env-override`, `--exec-timeout-ms`, `--allow-env`, `--allow-tcp`, `--allow-clock`/`--no-clock`, `--allow-mktemp`/`--no-mktemp`, `--allow-shell`, `--allow-par`, `--max-par-threads`, `--max-io-bytes`, `--step-budget`, `--memory-budget`, `--max-frames`). When `--allow-ro-dir` or `--allow-rw-dir` is enabled on a built binary, leading `--ro-dir [NAME=]PATH` and `--rw-dir [NAME=]PATH` flags are peeled, validated, and registered for `std.os.dir-cap` before forwarding remaining arguments (stopping at the first non-dir-cap argument or stripping a single `--`). Security restrictions in `Umibudo.toml` `[build]` or per-`[[bin]]` capability tables (`forbid-root = true`, lowering `max-io-bytes`, disabling clock/mktemp) are always honored; capability escalations (`profile = "script"`, `allow-shell`, `allow-term`, `allow-ro-dir`, `allow-rw-dir`, `allow-exec`, `allow-exec-interactive`, `allow-exec-env`, `allow-exec-env-override`, `exec-timeout-ms`, `allow-env`, `allow-tcp`, `allow-mktemp = true`, `allow-clock = true`, `allow-par`, or raising `max-io-bytes` above 4 MiB) are ignored unless `--trust-manifest-caps` is explicitly passed (forbidden with `--profile pure`). `--profile pure` / `sandbox` disables user macros, skips persistent bytecode cache reads, clamps `step-budget`, `memory-budget`, `max-frames`, and `max-io-bytes` to sandbox ceilings across both standalone trailers and `--emit-rust`, and forbids all OS capability grants while retaining bounded `println`/`args`/`exit`.
- **Per-Package Effect Isolation, Confused Deputy Limits & `Umibudo.lock` Capability Diffing**: Every `[dependencies]` and `[dev-dependencies]` edge in `Umibudo.toml` is **pure and macro-free by default** (`allow-effects = []`, `allow-macros = false`). During dependency resolution, Umibudo runs polarity-aware static effect analysis (`kikkoscript::analyze_package_effects`) across each dependency's initialization effects, exported values, closures, nominal records, ADTs, contracted types, trait `impl`s, re-exported or shadowed effect handles, `Module-Mut`, and exported compile-time macros, while treating polymorphic combinators, contravariant handlers that discharge effects locally via `on-effect`, locally handled custom effects, `Condition`, and `Warning` as pure. Any dependency edge performing or exposing an effect not listed in its `allow-effects = [...]` array — or exporting compile-time macros without explicit `allow-macros = true` — fails closed across `kk check`, `kk run`, `kk test`, `kk build`, `kk fetch`, `kk lock`, `kk tree`, `kk add`, and `kk update` (checked independently on every edge, including diamond dependencies). `allow-effects = []` prevents a dependency from originating, minting, returning in positive position, or smuggling unlisted host capabilities, yet does **not** eliminate Confused Deputy risks when privileged callers pass effectful callbacks or thunks into it: (1) **polymorphic callback amplification** (`helper :: (String -> Int can e) -> Int can e`) lets a pure dependency control arguments, call order, suppression, and invocation count of any caller-supplied callback; and (2) **negative-polarity (contravariant) effect parameters** (`with-hook :: (() -> a can Read-Env) -> a`) let a pure dependency control whether, when, and how often a privileged thunk runs and intercept or spoof `Read-Env` via `on-effect`. Mitigate these by passing only pure callbacks or tightly attenuated single-purpose closures (`std.os.dir-downgrade-ro`, `std.os.dir-open-sub`, allowlisted/rate-limited/idempotent wrappers), keeping raw privileged effects (`Exec-Proc`, `Dir-Write-Bytes`, `Tcp-*`, `Read-Env`) outside untrusted higher-order combinators (validating returned data before performing effects), and pairing static isolation with runtime `Host` / CLI `--sandbox`, `--step-budget`, `--memory-budget`, and `--max-io-bytes` ceilings (see [`SECURITY.md`](../SECURITY.md)). `Umibudo.lock` records each locked package's static `effects = [...]` array and `exports-macros = true` flag (when macros are exported) alongside its SHA-256 checksum (treating legacy entries omitting `effects` as `[]` and omitting `exports-macros` as `false` fail-closed), and `kk update`, `kk lock`, and `kk add` diff old versus new locked effects and macro exports, succeeding on capability shrinkage while printing a `+`/`-` diff (including `+ macro-exports` / `- macro-exports`) and refusing to modify `Umibudo.toml` or `Umibudo.lock` on any effect or macro-export expansion unless `--accept-effect-changes` is passed.
- **Umibudo CLI Ergonomics**: `kk init` (non-destructive package init), `kk add <name> (--path | --git [--rev | --ref]) [--allow-effect NAME]... [--allow-macros] [--accept-effect-changes] [--dev]` (pinning git refs to 40-hex SHAs), `kk update [dep] [--ref] [--accept-effect-changes]`, `kk lock [--accept-effect-changes]`, `kk tree [--dev]`, `kk clean [--deps | --all] [--cache-dir DIR | --no-cache]`, single-file `kk check`/`run`/`build <file.kk>` automatic enclosing `Umibudo.toml` discovery plus `kk check --in-package <dir> <file.kk>`, `kk test [--step-budget N] [--max-frames N] [--json] [--cache-dir DIR | --no-cache] <filter>` (caching compiled `.kkb` test modules, supporting `Write-Err`/`Flush`, and rejecting symlinked test files), `--locked`, and `--offline`.
