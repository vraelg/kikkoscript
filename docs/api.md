# KikkoScript Standard API & Conditions Reference

This reference catalogs every built-in VM primitive, always-loaded `prelude.kk`
combinator, built-in condition and standard restart, and on-demand `std` module
export. To generate matching Markdown documentation from `;;;` / `;;;;` doc comments and
inferred/annotated signatures in your own `.kk` modules, run `kk doc [PATH]`.
Every ```` ```kk ```` block below is live-tested with:

```bash
kk test docs/api.md
```

---

## 1. Built-In Conditions & Standard Restarts

Built-in conditions are signaled with `raise :ns/name payload` (backing first-class
`(:tag, payload)` pairs) and tracked in function effect rows (`can raise :std/empty-list`,
`can Condition`). Handle them flat at the top of any `do ... end` block via
`on-raise [err] do ... end`, and hover or autocomplete them directly via `kk lsp`.

| Tag | Payload Shape | Raised By | Offered Restarts |
|---|---|---|---|
| `:std/contract-failed` | `Contract-Fail { contract :: String, value :: a }` | Any `where` boundary contract failure | `:use-value` |
| `:std/empty-list` | `Op-Cond { op :: String, message :: String }` | `first []`, `rest []` | `:use-value` |
| `:std/index-out-of-bounds` | `Index-Cond { index :: Int, message :: String }` (or `{ op :: String, message :: String }` in byte/f64 builtins) | `nth`, `bytes-set`, `f64-set` | `:use-value` (`nth`) |
| `:std/unwrap-none` | `Cond-Msg { message :: String }` | `unwrap None`, `option-unwrap None` | `:use-value` |
| `:std/unwrap-err` | `Unwrap-Err-Cond { error :: e, message :: String }` | `unwrap (Err reason)`, `ok-unwrap (Err reason)` | `:use-value` |
| `:std/assertion-failed` | `Cond-Msg { message :: String }` or `Assert-Eq-Cond { actual :: a, expected :: a, message :: String }` | `assert`, `assert-eq`, `assert-raises` | `:continue` |
| `:std/zero-div` | `{ dividend :: a, divisor :: a, op :: String, message :: String }` | `/ 0`, `mod 0`, `rem 0`, `rat n 0`, `div-euclid`/`rem-euclid`/`u64-div`/`u64-rem` by `0`, `0.0 ** -n` | — |
| `:std/arithmetic-overflow` | `{ op :: String, message :: String }` | `Int` and `Rat` overflow in `+`, `-`, `*`, `/`, `mod`, `rem`, `**`, unary `-`, `abs`, `div-euclid`, `rem-euclid`, `rat-num`, `rat-den` | — |
| `:std/invalid-float` | `{ op :: String, message :: String }` | `floor`, `ceil`, `round`, `float-to-int` on NaN/Inf/out-of-range | — |
| `:std/invalid-byte` | `{ op :: String, message :: String }` | `bytes-from-list`, `bytes-set`, `bytes-push` outside `0..=255` | — |
| `:std/invalid-range` | `{ op :: String, message :: String }` | `bytes-write-u32-be` outside `0..=4294967295` | — |
| `:std/invalid-length` | `{ op :: String, message :: String }` | `f64-zeros` on negative or oversized length | — |
| `:std/length-mismatch` | `{ op :: String, message :: String }` | `bytes-xor`, `f64-dot`, `f64-add` on unequal lengths | — |
| `:std/match-fail` | `{ message :: String }` | Refutable pattern mismatch at runtime | — |
| `:std/missing-field` | `{ field :: String, message :: String }` | Dynamic record field miss | — |
| `:std/grammar-error` | `{ op :: String, message :: String }` | `grammar-parse*` missing rule or recursion limit | — |
| `:std/grammar-left-recursion` | `{ op :: String, message :: String }` | `grammar-parse*` left-recursive rule cycle | — |
| `:std/scope-deadlock` | `Cond-Msg { message :: String }` | `std.concurrency.scope` circular `await` or empty-queue stall | — |
| `:std/scope-aborted` | `Cond-Msg { message :: String }` | `std.concurrency.scope` sibling abort propagation | — |
| `:std/task-cancelled` | `()` | Awaiting a cancelled task or dual-cancelled `race` | — |
| `:std/queue-closed` | `Cond-Msg { message :: String }` | `q.send` on a closed bounded queue | — |
| `:std.spec/invalid` | `Spec-Report { spec :: Keyword, value :: String, problems :: List[Spec-Problem] }` | `std.spec.assert-valid` on invalid values | — |

**Standard Restart Conventions**:
- `:use-value replacement` — substitutes `replacement` at the signaling site without unwinding (`err.restart :use-value v`).
- `:skip ()` — convention for skipping a bad element in batch parsers (`err.restart :skip ()`).
- `:continue ()` — convention offered by `assert` and `assert-eq` (`err.restart :continue ()`).

```kk
type Port = Int where n -> n >= 1 and n <= 65535

recovered = do
    on-raise err do
        | :std/contract-failed info if is-record info ->
            err.try-restart :use-value (match map-get 'contract' (record-to-map info) do
                | Some 'Port' -> 8080
                | _           -> 1
            end) 0
    end
    p :: Port = 99999
    p
end
assert-eq recovered 8080
assert-eq ((-> first []) |> with-default 42) 42
```

---

## 2. Core Combinators & Control Macros (`prelude.kk`)

- **Control & pipeline macros**: `when cond do ... end`, `unless cond do ... end`, `if-not cond then-expr else-expr`, `if-let pat = opt do ... [else ...] end`, `when-match pat [if guard] = expr do ... [else ...] end`, `when-pipe init do | cond -> fn ... end` (Clojure `cond->>`), `some-pipe opt do step1 ... end` (Clojure `some->>`), `comment do ... end` (compile-time zero-eval block discard).
- **Optional chaining operator (`|?>`)**: Short-circuiting `Option` pipeline at `|>` precedence (`opt |?> f` evaluates `f v` only on `Some v`, short-circuiting to `None` without evaluating `f` on `None`).
- **Diagnostic tap**: `tap val` (`a -> a can warn :tap/value`), emitting an advisory `:tap/value` warning and returning `val` unchanged in `|>` pipelines.
- **Function combinators**: `identity x`, `constantly v _`, `flip f a b`, `not b`, `complement pred x`, `compose f g x`.
- **Arithmetic & numeric helpers (`trait Arith`)**: `zero`, `one`, `add`, `sub`, `mul`, polymorphic `inc n` / `dec n` (`Arith[a] => a -> a`, covering `Int`, `Rat`, `Float`, and custom `impl Arith`), plus integer parity predicates `is-even n` / `is-odd n`.

```kk
assert-eq (compose inc (n -> n * 2) 20) 41
assert-eq (flip sub 3 10) 7
assert-eq (if-not (is-even 3) 'odd' 'even') 'odd'
assert-eq (if-let n = Some 20 do n + 1 else 0 end) 21
assert-eq (when-match Ok v = Ok 7 do v * 6 else 0 end) 42
assert-eq (when-pipe [1, 2, 3, 4] do | true -> filter is-even | true -> map inc end) [3, 5]
assert-eq ({ :db { :host 'kikko.local' } } |> :db |?> :host) (Some 'kikko.local')
assert-eq (comment do unbound-ignored 1 + 'x' end) ()
```

---

## 3. Lists & Sequences (`prelude.kk` + Built-Ins)

All multi-argument list functions follow **ML curried data-last** order so they
plug straight into `|>` pipelines. Binary sequence concatenation uses `++`
(`List[a] ++ List[a] -> List[a]` and `Bytes ++ Bytes -> Bytes`, with FBIP CoW in-place append
when uniquely owned):

| Function | Signature / Role |
|---|---|
| `is-empty` | `List[a] -> Bool` |
| `count` | `List[a] -> Int` |
| `list-reverse` | `List[a] -> List[a]` (O(N)) |
| `first` | `List[a] -> a can raise :std/empty-list` (offers `:use-value`) |
| `rest` | `List[a] -> List[a] can raise :std/empty-list` (offers `:use-value`) |
| `list-get` | `Int -> List[a] -> Option[a]` (O(1) total indexed lookup; default pure lookup congruent with `map-get`, `bytes-get`, `f64-get`, and `str-at`, returning `None` on negative or out-of-bounds indices) |
| `list-last` | `List[a] -> Option[a]` (O(1) total lookup of the final element; returns `None` on `[]`) |
| `list-get-or` | `Int -> a -> List[a] -> a` (O(1) total indexed lookup returning `fallback` when negative or out of bounds) |
| `list-slice` | `Int -> Int -> List[a] -> List[a]` (O(1) clamped `[start, end)` `ListSlice` view when retained, detaching cleanly on mutation) |
| `list-set` | `Int -> a -> List[a] -> Option[List[a]]` (pure total FBIP indexed replacement; O(1) in-place update when uniquely owned, `None` when out of bounds) |
| `list-update` | `Int -> (a -> a can e) -> List[a] -> Option[List[a]] can e` (pure effect-polymorphic FBIP indexed update via `list-get` and `list-set`; `None` when out of bounds) |
| `nth` | `Int -> List[a] -> a can raise :std/index-out-of-bounds` (O(1) explicitly effectful lookup offering `:use-value` restart) |
| `map` | `(a -> b can e) -> List[a] -> List[b] can e` |
| `filter` / `remove` | `(a -> Bool can e) -> List[a] -> List[a] can e` |
| `keep` | `(a -> Option[b] can e) -> List[a] -> List[b] can e` |
| `flat-map` | `(a -> List[b] can e) -> List[a] -> List[b] can e` |
| `concat` | `List[List[a]] -> List[a]` |
| `interpose` | `a -> List[a] -> List[a]` |
| `reduce` / `reduce-right` / `try-reduce` | `(acc -> a -> acc can e) -> acc -> List[a] -> acc can e` (and short-circuiting `Result` fold `try-reduce`) |
| `for-each` | `(a -> b can e) -> List[a] -> () can e` (effectful iteration without allocating a result list) |
| `any` / `all` | `(a -> Bool can e) -> List[a] -> Bool can e` |
| `find` / `find-index` | `(a -> Bool can e) -> List[a] -> Option[a] can e` / `Option[Int] can e` |
| `some` | `(a -> Option[b] can e) -> List[a] -> Option[b] can e` (first `Some`, short-circuiting) |
| `take` / `drop` / `take-while` / `drop-while` | `Int -> List[a] -> List[a]` / `(a -> Bool can e) -> List[a] -> List[a] can e` |
| `split-by` | `(a -> Bool can e) -> List[a] -> (List[a], List[a]) can e` (single-pass predicate partition preserving order) |
| `partition` / `partition-all` | `Int -> List[a] -> List[List[a]]` (fixed-size chunks; `partition` drops trailing partial chunk) |
| `dedupe` / `distinct` | `Eq[a] => List[a] -> List[a]` / `List[a] -> List[a]` (consecutive vs. order-preserving global deduplication) |
| `range` | `Int -> Int -> List[Int]` (`start` inclusive, `end` exclusive) |
| `enumerate` / `enumerate-from` | `List[a] -> List[(Int, a)]` / `Int -> List[a] -> List[(Int, a)]` (single-pass O(N) 0-based or custom-start indexed pairing) |
| `zip` / `zip-with` | `List[a] -> List[b] -> List[(a, b)]` / `(a -> b -> c can e) -> List[a] -> List[b] -> List[c] can e` (positional `(left, right)`; pipe the left list with `flip zip` / `flip (zip-with f)`) |
| `transpose` | `List[List[a]] -> List[List[a]]` (rows to columns, stopping at shortest row) |
| `map-zip` | `List[k] -> List[v] -> Map[k, v]` |
| `frequencies` | `List[a] -> Map[a, Int]` |
| `group-by` / `index-by` | `(a -> k can e) -> List[a] -> Map[k, List[a]] can e` / `Map[k, a] can e` |
| `into` (`trait Into`) | `Into[target, source] => target -> source -> target` (`src \|> into target` across lists, sets, maps, and custom collections) |
| `sum` / `product` (`trait Arith`) | `Arith[a] => List[a] -> a` (built on `zero`/`one`/`add`/`sub`/`mul`; built-in impls for `Int`, `Rat`, `Float`; extensible via `impl Arith for ...`) |
| `eq` (`trait Eq`) | `Eq[a] => a -> a -> Bool` — statically gates `==` and `!=` across built-in impls (`()`, `Bool`, `Int`, `Float`, `Rat`, `String`, `Keyword`, `Bytes`, `Ordering`, `Option[a]`, `Result[a, e]`, `List[a]`, `Set[a]`, `Map[k, v]`), structural records/ADTs/tuples, and custom lexically scoped `impl Eq` (rejecting closures, `Secret-Bytes`, `UserData`, `Regex`, `F64Array`, and sealed `opaque` types without `impl Eq`) |
| `list-sort` (`trait Ord`) / `list-sort-by` | Stable merge sort (`Ord[a] => List[a] -> List[a]` via `compare :: a -> a -> Ordering` with `type Ordering = \| LT \| EQ \| GT` and built-in impls for `()`, `Bool`, `Int`, `Float`, `Rat`, `String`, `Keyword`, `Ordering`, `Bytes`, `Option[a]`, `List[a]`, and `(a, b)` / `(a -> a -> Bool) -> List[a] -> List[a]`) |

**Orthogonal container verb contracts**:
- **Pure total lookups (`Option`)**: `list-get`, `map-get`, `bytes-get`, and `f64-get` are O(1) total lookups returning `Option`, while `str-at` indexes UAX #29 extended grapheme clusters (O(1) on flat ASCII, O(N) on multi-byte Unicode). Reserve `nth` for contracts that explicitly want recoverable `:std/index-out-of-bounds` conditions.
- **Clamped `[start, end)` slicing (`*-slice`)**: `list-slice` and `bytes-slice` return O(1) slice views when retained (detaching on mutation), `f64-slice` returns a dense copy, and `str-slice` clamps grapheme-cluster bounds (use `str-byte-slice-opt` or recoverable `str-byte-slice` for explicit UTF-8 byte offsets).
- **Functional indexed updates (`*-set` / `list-update`)**: `list-set` and `list-update` are pure total FBIP updates returning `Option[List[a]]` (`None` out of bounds, mutating in place in O(1) when uniquely owned), whereas dense-buffer `bytes-set` and `f64-set` are FBIP updates that signal `:std/index-out-of-bounds` (plus `:std/invalid-byte` on `bytes-set` outside `0..=255`).

```kk
xs = range 1 6 |> filter is-odd |> map (n -> n * 10)
assert-eq (xs, sum xs, sum [1.5, 2.5], list-sort [3, 1, 2], list-sort ['b', 'a', 'c']) ([10, 30, 50], 90, 4.0, [1, 2, 3], ['a', 'b', 'c'])
assert-eq (list-last xs, list-get-or 9 0 xs, list-slice 1 3 xs) (Some 50, 0, [30, 50])
assert-eq (xs |> list-set 1 35 |?> list-update 2 inc) (Some [10, 35, 51])
assert-eq (find-index (n -> n > 20) xs, take-while (n -> n < 40) xs, drop-while (n -> n < 30) xs) (Some 1, [10, 30], [30, 50])
assert-eq (split-by is-even [1, 2, 3, 4], try-reduce (acc x -> if x > 0 do Ok (acc + x) else Err 'neg' end) 0 [1, 2, 3]) (([2, 4], [1, 3]), Ok 6)
assert-eq (enumerate ['a', 'b'], enumerate-from 1 ['x', 'y']) ([(0, 'a'), (1, 'b')], [(1, 'x'), (2, 'y')])
assert-eq (transpose [[1, 2], [3, 4]], dedupe [1, 1, 2, 1], distinct [3, 1, 2, 1, 3]) ([[1, 3], [2, 4]], [1, 2, 1], [3, 1, 2])
assert-eq (frequencies [:a, :b, :a], [1, 2, 1] |> into #{}) ({ :a 2, :b 1 }, #{1, 2})
```

---

## 4. `Option` & `Result` Helpers (`prelude.kk`)

- **Predicates**: `is-some`, `is-none`, `is-ok`, `is-err`.
- **Unwrapping & conversion (pure HM)**: `option-or fallback opt`, `result-or fallback res`, `ok-or err opt` (`Option[a] -> Result[a, e]`), `option-unwrap opt` (raises `:std/unwrap-none`), `ok-unwrap res` (raises `:std/unwrap-err`).
- **Unwrapping (polymorphic stacked overloads)**: `unwrap-or fallback val` (accepts `Option[a]` or `Result[a, e]`), `unwrap val` (narrows statically to `can raise :std/unwrap-none` for `Option[a]` and `can raise :std/unwrap-err` for `Result[a, e]`, offering `:use-value`).
- **Mapping & chaining**: `map-option f opt`, `option-and-then f opt`, `map-ok f res`, `map-err f res`, `result-and-then f res`.

```kk
res = Some 20
    |> map-option (n -> n + 1)
    |> option-and-then (n -> Some (n * 2))
    |> option-or 0
assert-eq res 42
```

---

## 5. Nominal Records, `:keywords`, Persistent `Map`, `Set` & Data Selectors

- **Nominal Records**: Declare `[opaque] record Name = { field :: Type [= const_default], ... } [where pred]`, construct strictly with `Name { field = val }` or opt in to constant field defaults explicitly with `Name { field = val, .. }` / `Name { .. }` (pure portable defaults only: primitives except `Regex`, unary `+`/`-` numeric literals, tuples, lists, maps, sets, `bytes-empty ()`, non-opaque contract-free ADT constructors/struct variants, and nested nominal records; cleared on sealed `opaque record`s), update via FBIP `Name { ..base, field = val }`, destructure `Name { field, .. }` (`..` discards remaining fields), and inspect with `record-keys rec`, `record-has key rec`, `record-to-map rec`.
- **Keywords (`Keyword`)**: First-class interned `:keyword`, bare dotted `:net.tls`, and namespaced `:ns/name` literals (`:host`, `:net.tls`, `:db/host`, `:net.tls/verify`), `is-keyword k`, `keyword-ns k` (`Keyword -> Option[String]`), `keyword-name k` (`Keyword -> String`, local segment after `/`, or the full dotted name when unqualified), dynamic constructors `keyword-from ns name` (`Option[String] -> String -> Result[Keyword, String]`) and `keyword-qualify prefix kw` (`Keyword -> Keyword -> Result[Keyword, String]`), and callable map lookup `:key m -> Option[v]`.
- **Persistent `Map[k, v]`**: Bare `{ ... }` map literals (`{}`, `{ :a 1, :b 2 }`, `{ ..base, :c 3 }`, including qualified keyword keys like `{ :app.db/host "localhost", :app.db/port 5432 }`), `map-empty ()`, `map-from pairs`, `map-get key m`, `map-get-or key fallback m`, `map-assoc key val m`, `map-dissoc key m`, `dissoc-keys keys m`, `map-merge overrides base`, `merge-with combine override base`, `deep-merge override base`, `map-has key m`, `map-count m`, `map-keys m`, `map-vals m`, `map-entries m`, `map-update key fallback f m`, `map-filter pred m`, `update-keys f m`, `update-vals f m`, `select-keys keys m`, `rename-keys kmap m`, plus nested path helpers `get-in path m`, `assoc-in path val m`, and `update-in path fallback f m` (also exported alongside schema selectors `select`, `select-all`, `Map-Select-Spec`, `Map-Selected`, `Map-Selected-All`, and keyword-map namespace qualification `qualify-keys` in on-demand `std.map`).
- **Persistent `Set[a]`**: `#{...}` set literals (`#{}`, `#{1, 2, 3}`, `#{ ..base, 4 }`, compile-time duplicate-literal detection rejecting forms like `#{:prod, :prod}` or `#{1, +1}`, callable as `Set[a] :: a -> Bool` membership predicates), `set-empty ()`, `set-from xs`, `set-conj x s`, `set-disj x s`, `set-has x s`, `set-count s`, `set-union a b`, `set-intersect a b`, `set-diff removed base`, `set-to-list s`, `set-is-subset superset candidate`.
- **Structural discard (`#_`)**: Discards the immediately following balanced form in expressions, lists, maps, sets, and blocks (stackable via `#_#_`).

```kk
m = { :cfg/a 1, :cfg/b 2, #_ :ignored #_ 99, :raw 5 } |> map-assoc :cfg/c 3 |> update-vals #(% * 10)
m2 = { ..m, :cfg/d 40 }
s = set-union #{1, 2} #{2, 3}
assert-eq (:cfg/c m |> option-or 0, :raw m, :cfg/d m2, keyword-ns :cfg/c, keyword-name :cfg/c, set-count s, s 2) (30, Some 50, Some 40, Some 'cfg', 'c', 3, true)
assert-eq (keyword-ns :net.tls, keyword-name :net.tls, keyword-from (Some 'net.tls') 'verify', keyword-qualify :net.tls :other/host) (None, 'net.tls', Ok :net.tls/verify, Ok :net.tls.other/host)
```

---

## 6. Strings, UTF-8 Layers, Ad-Hoc `/regex/` & `grammar` Blocks

- **Strings & Formatting (Elixir-style grapheme-first defaults)**: Strict binary string concatenation `~` (`String -> String -> String`; no unary `~`, no automagic coercion), `str-len` (UAX #29 extended grapheme clusters), `str-slice start end s`, `str-at idx s` (`str-grapheme-at`), `str-index-of needle s`, `str-index-of-from needle offset s`, `str-last-index-of needle s`, and `str-last-index-of-from needle offset s` (grapheme-aligned first/last index), `str-strip-prefix prefix s`, `str-strip-suffix suffix s`, `str-split-once delim s`, `str-rsplit-once delim s`, `str-reverse s` (grapheme-preserving), `str-is-empty`, `str-concat` (`List[String] -> String`), `str-split sep s`, `str-join sep xs`, `str-trim s`, `str-trim-start s`, `str-trim-end s`, `str-contains needle s`, `str-starts-with prefix s`, `str-ends-with suffix s`, `str-compare a b`, `str-replace from to s`, `str-upper s`, `str-lower s`, `str-fold-case s`, `str-scrub-ansi s`, `str-lines s`, `str-words s`, `str-repeat count s`.
- **Prelude `trait To-String` (`to-string`) & universal `inspect`**:
  - `trait To-String[a] = do to-string :: a -> String end` lives in `prelude.kk` with built-in impls for `()`, `Bool`, `Int`, `Float`, `Rat`, `String`, `Keyword`, `Bytes`, `Secret-Bytes` (always renders redacted `"#<secret-bytes>"`), `List[a]`, `Option[a]`, `Result[a, e]`, `Set[a]`, `Map[k, v]`, and 2/3/4-tuples. String interpolation (`"${expr}"`), `std.io` (`print`/`println`/`eprint`/`eprintln`), `std.fmt`, and `std.os.cmd` all dispatch statically through `To-String` (respecting custom `impl To-String` and refusing sealed `opaque` types without an explicit impl).
  - `inspect :: a -> String` is the universal bounded, DAG-safe diagnostic/debug formatter (quotes strings as `"hi"`, displays record fields, renders sealed `opaque` records and ADTs as `#<Opaque TypeName>` outside their defining module, redacts `Secret-Bytes` as `#<secret-bytes>`, and renders `<fn>` for closures).
- **Explicit UTF-8 byte, Unicode scalar, UAX #15 normalization & display-width layers**: `str-byte-len s`, `str-byte-index-of needle s`, `str-byte-index-of-from needle offset s`, `str-byte-last-index-of needle s`, and `str-byte-last-index-of-from needle offset s` (O(N) UTF-8 byte substring searches), `str-byte-slice start end s` (raises `:std/invalid-utf8-boundary` with `:use-value` restart on invalid bounds or mid-codepoint splits), `str-byte-slice-opt start end s` (pure `Option[String]`), `str-to-bytes s` (`Bytes`, zero-blowup), `str-bytes s` (`List[Int]`), `str-scalars s` (`List[String]`), `str-scalar-len s`, `str-scalar-slice start end s`, `str-codepoints s` (`List[Int]`), `str-from-codepoints cps` (`Result[String, String]`), `str-graphemes s` (`List[String]`), `str-nfc s`, `str-nfd s`, `str-nfkc s`, `str-nfkd s`, `str-is-nfc s`, `str-canon-eq a b`, `str-canon-cmp a b` (and `str-fold-case s` using Unicode 17.0 §3.13 canonical caseless folding `toNFC(toCasefold(toNFD(x)))`), `str-display-width s` (UAX #11 terminal column width, ANSI-aware).
- **Ad-hoc `/regex/` & Raku `grammar` builtins**: Line comments inside `/regex/` and `grammar` blocks use `;;` (quote literal `;` as `';'`, `\;`, or `<[;]>`). Default Unicode mode is UAX #29 grapheme-atomic and Unicode 17.0 NFC-canonical (`/` matches graphemes for `.`/`\N`, canonical NFC literals, `:i` §3.13 canonical caseless matching, and canonical character classes; `:a` restricts to strict ASCII/scalar mode). `regex-compile pattern` (`String -> Result[Regex, String]`, supporting leading inline adverbs such as `":i:a cat"` and multiline `'''...'''` patterns up to 65,536 bytes), `regex-match rx s` (detailed match `Option`; `rx` is also directly callable as `String -> Bool` via `rx s` or `s ~~ rx`), `regex-match-at rx offset s` (anchored strictly at UTF-8 byte `offset`, preserving full-string anchors/lookbehinds), `regex-match-from rx offset s` (searches forward from UTF-8 byte `offset`, preserving full-string anchors/lookbehinds), `regex-find-all rx s`, `regex-replace rx repl s`, `regex-replace-with rx f s` (pure effect-polymorphic prelude helper applying `f :: Match -> String can e` to each non-overlapping match), `grammar-parse g rule s`, `grammar-parse-tree g rule s`, `grammar-parse-result g rule s`, `grammar-parse-spans g rule s`, `grammar-parse-opts opts g rule s`, `grammar-parse-spans-opts opts g rule s`, `grammar-trace g rule s`, `grammar-trace-opts opts g rule s`, `grammar-scan-spans g rule s`, and `grammar-scan-spans-opts opts g rule s` (all enforcing a uniform `16 MiB` default `max-bytes` cap). Typed heterogeneous `actions Name for [mod.]Grammar do ... end` blocks compile directly to statically typed `Name.parse.<rule>`, `Name.parse-opts.<rule>`, and `Name.reduce.<rule>` reducers; dynamic CST/action/location types (`Parse-Node`, `Span-Node`, `Parse-Error`, `Grammar-Opts`, `Line-Index`, `Source-Loc`, `Scan-Span`, `Span-Diagnostic`, `Action-Ctx`, `Span-Action-Ctx`, `Action-Env-Ctx`) and pure span, line-index, scanner, and `Actions` helpers (`default-opts`, `span-text`, `span-capture`, `make-line-index`, `offset-to-loc`, `span-to-loc`, `format-span-diagnostic`, `make-span-formatter`, `scan-spans`, `scan-spans-opts`, `find-all`, `find-all-opts`, `trace-opts`, `action-one`, `action-all`, `action-cap`, `reduce-tree`, `parse-with`, `parse-with-result`, `parse-with-opts`, `reduce-spans`, `walk-with`, plus `*-map` variants) live in on-demand `std.grammar`.

```kk
assert-eq ('  a,b,c  ' |> str-trim |> str-split ',' |> str-join '-') 'a-b-c'
assert-eq ('hello' ~ ' ' ~ to-string 42, inspect 'hi') ('hello 42', "\"hi\"")
assert-eq (str-len "👨‍👩‍👧‍👦", str-display-width "漢字") (1, 4)
assert-eq (str-index-of 'ko' 'kikko', str-last-index-of 'k' 'kikko', str-byte-index-of 'b' 'a/b/b', str-byte-index-of-from 'b' 3 'a/b/b') (Some 3, Some 3, Some 2, Some 4)
assert-eq (str-strip-prefix 'sha256-' 'sha256-abc', str-strip-suffix '.kk' 'app.kk', str-split-once '=' 'a=b=c', str-rsplit-once '/' 'a/b/c') ('abc', 'app', Some ('a', 'b=c'), Some ('a/b', 'c'))
assert-eq (str-scrub-ansi "\x1b[31mred\x1b[0m") 'red'
assert-eq (regex-match /:i cat ;; ignore case/ 'CAT' |> map-option .text, 'CAT' ~~ /:i cat/) (Some 'CAT', true)
assert-eq (regex-compile ':i:a cat' |> map-ok (rx -> 'CAT' ~~ rx)) (Ok true)
assert-eq (regex-match-at /<?after 'abc '> \d+/ 4 'abc 123' |> map-option .text, regex-match-from /\d+/ 7 'abc 123 def 456' |> map-option .text) (Some '123', Some '456')
assert-eq ('abc12' ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/, 'abcdef' ~~ /^ <[a..z0..9]> ** 4..8 & .* <digit> .* $/) (true, false)
assert-eq (regex-match /'(' ~ ')' <ident>/ '(hello)' |> map-option .text) (Some '(hello)')
```

---

## 7. Numbers, Exact `Rat`, `u64`, `Bytes`, `FloatArray` & Type Predicates

- **Math, strict numeric operators & conversions**: Binary `+`/`-`/`*`/`/`/`mod`/`rem`/`**` (Euclidean `mod` returning non-negative remainders across `Int`, `Rat`, and `Float`; truncating integer `/` and `rem` satisfying `(a / b) * b + (a rem b) == a`; total-order `<`/`<=`/`>`/`>=` on `Float` matching `==`/`!=` with `NaN == NaN` and `NaN > +Inf`; `Int` and `Rat` overflow signals `:std/arithmetic-overflow` while zero divisors signal `:std/zero-div`) and tight prefix unary `+x`/`-x` (strictly `Num[a] =>`; `-2 ** 2 == 4`, `-(2 ** 2) == -4`), `div-euclid`, `rem-euclid`, `is-nan`, `is-inf`, `is-finite`, `abs`, `min`, `max`, `clamp`, `floor`, `ceil`, `round`, `sqrt`, `exp`, `ln`, `sin`, `cos`, `tan`, `int-to-float`, `float-to-int`, `int-to-hex`, `parse-int`, `parse-int-radix radix s`, `parse-float`.
- **Bitwise**: `bit-and`, `bit-or`, `bit-xor`, `bit-not`, `bit-shl`, `bit-shr`.
- **Exact `Rat`**: `rat num den`, `rat-from-int n`, `rat-num r`, `rat-den r`, `rat-to-float r`, `parse-rat s` (pure `String -> Result[Rat, String]` parsing integers, decimals, and `num/den` fractions without `Condition`).
- **Wrapping `u64`**: `u64-add`, `u64-sub`, `u64-mul`, `u64-div`, `u64-rem`, `u64-lt`, `u64-le`, `u64-shr`, `u64-rotl`, `u64-rotr`, `u64-to-string`.
- **Immutable `Bytes`, Zeroize-on-Drop `Secret-Bytes`, Base64 & Crypto**: Concatenation via `++` (`Bytes ++ Bytes -> Bytes`), `bytes-empty`, `bytes-from-list`, `bytes-to-list`, `bytes-from-str`, `bytes-to-str`, `bytes-len`, `bytes-get`, `bytes-set`, `bytes-push`, `bytes-slice`, `bytes-xor`, `bytes-ct-eq` (constant-time equality across equal-length buffers without early exit), `bytes-index-of`, `bytes-index-of-from`, `bytes-last-index-of`, `bytes-last-index-of-from`, `bytes-index-of-byte` (`Int -> Bytes -> Option[Int]`, pure single-byte forward search returning `None` outside `0..=255`), `bytes-last-index-of-byte` (`Int -> Bytes -> Option[Int]`, pure single-byte reverse search returning `None` outside `0..=255`), `bytes-to-hex`, `bytes-from-hex` (`String -> Result[Bytes, String]`, strictly rejecting leading/trailing whitespace and non-hex characters; pipe `str-trim` explicitly if forgiving parsing is desired), `base64-encode` (RFC 4648 standard Base64 with `=` padding), `base64-decode` (strict RFC 4648 `String -> Result[Bytes, String]` rejecting whitespace, malformed padding, and non-canonical trailing bits), big-endian and little-endian binary codecs (`bytes-read-u16-be`, `bytes-write-u16-be`, `bytes-read-u16-le`, `bytes-write-u16-le`, `bytes-read-u32-be`, `bytes-write-u32-be`, `bytes-read-u32-le`, `bytes-write-u32-le`, `bytes-read-u64-be`, `bytes-write-u64-be`, `bytes-read-u64-le`, `bytes-write-u64-le`, `bytes-read-f32-be`, `bytes-write-f32-be`, `bytes-read-f32-le`, `bytes-write-f32-le`, `bytes-read-f64-be`, `bytes-write-f64-be`, `bytes-read-f64-le`, `bytes-write-f64-le`), zeroize-on-drop `Secret-Bytes` (`secret-from-bytes`, `secret-from-str`, `secret-expose`, `secret-len`, `secret-ct-eq`, `is-secret-bytes`; redacted in `to-string` and `inspect`; `==` and `!=` are statically rejected in favor of `secret-ct-eq`), and pure `#![no_std]` crypto primitives (`sha256-bytes`, `sha256-hex`, `hmac-sha256`, `hmac-sha256-secret`, `sha512-bytes`, `sha512-hex`, `hmac-sha512`, `hmac-sha512-secret`, `blake2b-bytes`, `blake2b-hex`, `blake2b-keyed`, `blake2b-keyed-secret`, `blake3-bytes`, `blake3-hex`, `blake3-keyed`, `blake3-keyed-secret`, `blake3-derive-key`, `blake3-derive-key-secret`, `ed25519-verify`, also exposed with ergonomic names in on-demand `std.crypto`).
- **Dense `FloatArray`**: `f64-zeros`, `f64-from-list`, `f64-to-list`, `f64-len`, `f64-get`, `f64-set`, `f64-push`, `f64-slice`, `f64-sum`, `f64-dot`, `f64-add`, `f64-scale`.
- **Runtime type predicates**: flow-sensitive narrowing predicates in `if` & `match` guards (`is-unit`, `is-int`, `is-float`, `is-rat`, `is-bool`, `is-string`, `is-keyword`, `is-list`, `is-record`, `is-map`, `is-set`, `is-bytes`, `is-f64-array`, `is-regex`) plus runtime-only `is-secret-bytes` (`a -> Bool`, without flow-sensitive type narrowing).

```kk
assert-eq (rat 1 3 + rat 1 6, parse-rat '19.99', parse-rat '-3/4', -2 ** 2, -(2 ** 2)) (0.5, Ok (rat 1999 100), Ok (rat (-3) 4), 4, -4)
assert-eq (is-keyword :ok) true
assert-eq (bytes-from-str 'hi' ++ bytes-from-str 'ok' |> bytes-to-hex) '68696f6b'
assert-eq (bytes-index-of-byte 98 (bytes-from-str 'abcb'), bytes-last-index-of-byte 98 (bytes-from-str 'abcb'), bytes-index-of-byte 256 (bytes-from-str 'abcb')) (Some 1, Some 3, None)
assert-eq (bytes-from-hex '6869' |> map-ok bytes-to-str, is-err (bytes-from-hex ' 6869 ')) (Ok (Ok 'hi'), true)
assert-eq (bytes-from-str 'abc' |> sha256-hex) 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
assert-eq (bytes-from-str 'abc' |> sha256-bytes |> bytes-len) 32
assert-eq (base64-encode (bytes-from-str 'foobar'), base64-decode 'Zm9vYmFy' |> map-ok bytes-to-str) ('Zm9vYmFy', Ok (Ok 'foobar'))
assert-eq (is-err (base64-decode 'AB=='), bytes-ct-eq (bytes-from-str 'abc') (bytes-from-str 'abc'), bytes-ct-eq (bytes-from-str 'abc') (bytes-from-str 'abd')) (true, true, false)
assert-eq (hmac-sha256 (bytes-from-str 'Jefe') (bytes-from-str 'what do ya want for nothing?') |> bytes-to-hex) '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843'
assert-eq (f64-dot (f64-from-list [1.0, 2.0]) (f64-from-list [3.0, 4.0])) 11.0
```

---

## 8. Effects, Conditions, State, Macro AST & Testing (`prelude.kk`)

- **Composable handlers**: `with-default fallback thunk`, `try-condition thunk` (returns `Ok v` or `Err cond`), `ignore-warnings thunk`, `strict-warnings thunk`, `collect-warnings thunk` (returns `(val, warnings)`), `then-handle outer inner thunk`.
- **Pure state effect**: `run-state init thunk` (returns `(val, final-state)`), `get-state ()`, `put-state v`, `modify-state f`.
- **Macro token-tree AST**: `Token-Tree` (`Block | Brace | List | Set | Form | Fn-Form | Iden | Label | Op | Op-Prefix | Op-Tight | Op-Postfix | Placeholder | Lit`), `Spanned-Token` (`{ item :: Token-Tree, span :: Int }`), and `Token-Node` (`Token-Tree | Spanned-Token`). The macro expander's `encode_spanned_tree` encodes incoming macro arguments as `{ item :: Token-Tree, span :: Int }` records (`Spanned-Token`) preserving caller provenance spans and spacing-sensitive operator variants (`Op`, `Op-Prefix`, `Op-Tight`, `Op-Postfix`), while macro return values accept either bare `Token-Tree` or `Spanned-Token` (`Token-Node`).
- **Assertions**: `assert cond msg`, `assert-eq actual expected` (`Eq[a] => a -> a -> ()`), `assert-raises thunk msg`.

```kk
(val, st) = run-state 5 (-> do
    modify-state (n -> n * 4)
    get-state ()
end)
assert-eq (val, st) (20, 20)
```

---

## 9. On-Demand `std` Modules (20 Modules)

Individually compiled and cached automatically on first reference with zero startup cost when unused:

- **`std.spec`** (pure zero-`mut` data-driven validation module re-exporting `std.pred.Accepts` and its built-in impls so `matching` works without a separate `use std.pred`, alongside qualified `:ns/name` keywords, structured `explain-data` reports, and `:std.spec/invalid` restarts):
  - Types: `Spec[a] { name, desc, check }`, `Spec-Problem { path, via, pred, val, message }`, `Spec-Report { spec, value, problems }`, `Keys-Spec[v] { req, opt, specs, closed }`.
  - Drivers & `Accepts`: `is-valid spec val` (plus `impl Accepts for [Spec[a], a]` enabling `val ~~ spec` and `matches spec`), `explain-data spec val` (`Option[Spec-Report]`), `explain-str spec val`, `validate spec val` (`Result[a, Spec-Report]`), `assert-valid spec val` (`can raise :std.spec/invalid` with `:use-value` restart).
  - Constructors & combinators: `pred`, `matching` (wraps any `Accepts` matcher), `named`, `from-regex`, `one-of`, `in-range`, `and-of`, `all-of`, `or-of`, `option`, `result`, `by`, `prism`, `list-of`, `list-bounded`, `set-of`, `map-of`, `tuple2`, `tuple3`, `keys`, `req-key`, `opt-key`, `closed-keys`.

- **`std.fmt`** (pure zero-`mut` explicit formatting builders re-exporting prelude `To-String`):
  - Re-exports: `To-String` trait and `to-string :: To-String[a] => a -> String` from `prelude.kk`.
  - Functions: `concat xs` (`To-String[a] => List[a] -> String`), `join sep xs` (`To-String[a] => String -> List[a] -> String`), `join-lines xs` (`List[String] -> String`), `bracket open close body`, `kv key val` (`To-String[a] => String -> a -> String`), `indent spaces text`, `pad-left width text` (display columns, never truncating), `pad-right width text` (display columns, never truncating), `pad-left-with width fill text`, `pad-right-with width fill text`, `int-to-hex-padded width n`, `transfer-case template target` (`String -> String -> String`, transferring ALL-UPPER, all-lower, Title-Case, or mixed per-grapheme casing onto `target`).
- **`std.pred`** (pure zero-`mut` multi-parameter `Accepts` smartmatch protocol & predicate combinators):
  - Trait & range type: `trait Accepts[pat, val] can e = do accepts :: pat -> val -> Bool can e end` (built-in impls for `[Regex, String]`, `[Set[a], a]`, `[Map[k, v], k]`, `[a -> Bool can e, a]`, and `[Int-Range, Int]` — also dispatched directly by `val ~~ pat`), plus `record Int-Range = { lo :: Int, hi :: Int }` and `in-range lo hi`.
  - Combinators: `accepts`, `matches pat val`, `eq-to expected`, `not-eq unexpected`, `one-of allowed`, `both p q`, `either p q`, `complement p`, `all-of preds`, `any-of preds`, `by proj pred`.
- **`std.queue`** (pure zero-`mut` persistent O(1) amortized two-slice FIFO queue, shared internally by `std.concurrency`):
  - Sealed type & traits: `opaque record Queue[a]` (with exported `impl Eq for Queue[a] where Eq[a]` comparing canonical FIFO order across arbitrary internal splits, and `impl To-String for Queue[a] where To-String[a]`).
  - Functions: `empty ()` (`Queue[a]`), `singleton x`, `from-list xs`, `to-list q`, `is-empty q`, `count q`, `peek q` (`Option[a]`), `push x q`, `push-all xs q`, `pop q` (`Option[(a, Queue[a])]`), `filter pred q` (`(a -> Bool can e) -> Queue[a] -> Queue[a] can e`).
- **`std.concurrency`**:
  - `scope (s -> ...)`, `sub-scope parent (s -> ...)` — lexical Trio-style nurseries providing a `Scope-Handle`; waits for all children and propagates cancellation.
  - `fork s thunk` (returns `Task-Handle`), `await s task`, `await-all s tasks`, `cancel-task s task`, `yield s`.
  - `race branch-a branch-b`, `race-all branches` — runs branches concurrently with isolated loser cancellation (firing LIFO `defer`s) and returns the winner.
  - `make-queue s capacity` — bounded backpressure channel returning `Async-Queue { send, recv, close, try-send, try-recv }`, plus `try-send q val` and `try-recv q`.
- **`std.supervisor`** (pure zero-`mut` OTP-inspired supervision trees on top of `std.concurrency`):
  - Types: `Restart-Strategy` (`One-For-One | One-For-All | Rest-For-One`), `Child-Policy` (`Permanent | Transient | Temporary`), `Child-Spec { id, policy, start }`, `Supervisor-Opts { strategy, max-restarts, window-ticks }`, `Child-Outcome[a]` (`Child-Ok a | Child-Failed String | Child-Cancelled`), `Supervisor-Report[a] { restarts, results, intensity-exceeded }`.
  - Functions: `default-opts`, `child-spec id policy start`, `supervise opts specs`, `supervise-strict opts specs`.
- **`std.ii`** (`#![no_std]` native inert `.ii` data format parser, serializer, JSON bridge, and comment-preserving formatter; single-quoted `'...'`/`'''...'''` and double-quoted `"..."`/`"""..."""` literals uniformly reject raw `< 0x20` control bytes including NUL, ESC, and bare `\r`, while `;;` comments reject raw NUL and `0x7F`):
  - Types: `II` (`II-Unit`, `II-Bool`, `II-Int`, `II-Rat`, `II-Float`, `II-Str`, `II-Keyword`, `II-List`, `II-Map`, `II-Set`, `II-Record`, `II-Some`, `II-None`, `II-Tag`).
  - Core, tags & JSON interop: `parse input` (`Result[II, String]`, validates `#inst`/`#uuid`/`#rat`/`#float` and runs any custom tags registered on `Host`), `parse-with handlers input`, `parse-with-strict handlers input`, `resolve-tags handlers val`, `resolve-tags-strict handlers val`, `stringify val`, `stringify-pretty val`, `try-stringify val` / `try-stringify-pretty val` (`II -> Result[String, String]`, returning `Err` cleanly on invalid identifiers, tags, or built-in tag payloads without aborting the fiber), `format input` (`Result[String, String]`, preserves `;;` comments, `#_` discards, and heredocs), `from-json val` (`Json -> II`, losslessly mapping `Json-Null` to `II-None`, `Json-Num` to `II-Float`, and `Json-Obj` keys to `II-Str` map keys), `to-json val` (`II -> Result[Json, String]`, rejecting non-finite `II-Float`, non-string `II-Map` keys, and `.ii`-only variants).
  - Pure typed `Option` accessors: `get-key key doc`, `get-keyword kw doc`, `get-field name doc`, `get-index idx doc`, `get-in path doc`, `as-bool`, `as-int`, `as-rat`, `as-float`, `as-string`, `as-keyword`, `as-list`, `as-map`, `as-set`, `as-record`, `as-option`, `as-tag`.
- **`std.json`** (`#![no_std]` native RFC 8259 parser, deterministic serializer, static `To-Json`/`From-Json` traits, and composable decoders):
  - Parsers: `parse input`, `parse-exact input`, `parse-strict input`, `parse-exact-strict input` — RFC 8259 JSON parsers (`Result[Json, String]`, depth cap 64; `parse-exact` / `parse-exact-strict` preserve exact 64-bit integer tokens as `Json-Int`; `parse-strict` / `parse-exact-strict` reject duplicate object keys at any nesting depth).
  - Serializers: `stringify doc`, `stringify-pretty doc`, `stringify-strict doc` (`json-stringify-strict :: Json -> Result[String, String]`), `stringify-pretty-strict doc` (`json-stringify-pretty-strict :: Json -> Result[String, String]`, both failing closed with `Err` if any `Json-Num` holds non-finite `NaN` or `Inf`) — deterministic key-sorted JSON serializers.
  - Static traits & drivers: `trait To-Json[a] = do to-json :: a -> Json end` and `trait From-Json[a] = do from-json :: Json -> Result[a, String] end` with built-in impls for `Json`, `()`, `Bool`, `Int`, `Float` (widening `Json-Int` cleanly), `String`, `Option[a]`, `List[a]`, and `Map[String, a]`, plus `encode :: To-Json[a] => a -> String`, `encode-pretty :: To-Json[a] => a -> String`, `decode :: From-Json[a] => String -> Result[a, String]` (via `parse-exact`), and `decode-strict :: From-Json[a] => String -> Result[a, String]` (via `parse-exact-strict`).
  - Composable field & structural decoders (`Result[a, String]` with path/field diagnostics): `field key dec doc`, `field-opt key dec doc` (missing or `Json-Null` -> `Ok None`), `field-or key fallback dec doc` (missing or `Json-Null` -> `Ok fallback`), `at path dec doc` (`List[String | Int] -> (Json -> Result[a, String] can e) -> Json -> Result[a, String] can e`), `decode-list dec doc`, `decode-map dec doc`, plus total leaf decoders `decode-null`, `decode-bool`, `decode-int`, `decode-num`, and `decode-string`.
  - Pure typed `Option` accessors: `get-field key doc`, `get-index idx doc`, `get-in path doc` (`List[String | Int] -> Json -> Option[Json]`, navigating mixed object keys and array indices), `as-string doc`, `as-int doc`, `as-num doc`, `as-bool doc`, `as-array doc`, `as-object doc`.
- **`std.par`** (opt-in host capability via `Host::with_par()` or `kk run --allow-par`, sealed by default in `Host::sandbox`, sharing atomic step & memory budgets across workers):
  - `map f xs` — `(a -> b) -> List[a] -> List[b] can Par-Map`; evaluates pure `f` across bounded worker threads in exact input order.
  - `filter pred xs` — `(a -> Bool) -> List[a] -> List[a] can Par-Map`.
  - `flat-map f xs` — `(a -> List[b]) -> List[a] -> List[b] can Par-Map`.
- **`std.io`** (standard I/O streams, echo-off password prompts, TTY queries, clean `defer`-unwinding `exit`, and pure zero-`mut` test harness):
  - Effects: `Write`, `Write-Err`, `Flush`, `Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`, `Read-Password`, `Read-Password-Secret`, `Is-Tty`, `Exit`.
  - Functions: `print`, `println`, `eprint`, `eprintln` (all accepting any `To-String[a] => a -> () can Write` / `Write-Err`), `flush`, `read-line`, `read-stdin`, `read-stdin-bytes`, `read-password prompt` (`String -> Result[Option[String], String] can Read-Password`, suspending active raw TUI mode if engaged, disabling terminal echo via POSIX `stty -echo`, writing `prompt` to stderr, returning `Ok None` on EOF and `Err` when stdin is not a TTY or exceeds the host byte cap), `read-password-secret prompt` (`String -> Result[Option[Secret-Bytes], String] can Read-Password-Secret`, reading directly into a zeroize-on-drop `Secret-Bytes`), `is-tty`, `exit`, `with-io-buffer stdin-lines thunk` (replaying `stdin-lines` across `Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`, `Read-Password`, and `Read-Password-Secret`, returning `(result, stdout, stderr)`).
- **`std.cli`** (pure zero-`mut` declarative CLI parser & help/version generator):
  - Types: `Flag-Spec`, `Opt-Spec` (enforces `multiple :: Bool` so single-value options reject duplicate occurrences), `Arg-Spec` (`variadic :: Bool` rejects unexpected excess positional arguments unless the final `Arg-Spec` sets `variadic = true`), `Cmd-Info` (`subcommand-required :: Bool`, allowing a command to run a default action alongside named subcommands when `false`), `Cmd-Spec` (`Cmd-Spec Cmd-Info`), `Parsed-Cli` (global parent flags and options are inherited across subcommand dispatch — accepted both before and after the subcommand token and displayed under `GLOBAL OPTIONS:` in `format-help` — and POSIX `--` feeds remaining tokens into declared positional arguments, or all of them into a `variadic` argument, overflowing extra tokens into `Parsed-Cli.rest`), `Cli-Outcome` (`Cli-Ok | Cli-Help | Cli-Version | Cli-Err`).
  - Functions: `flag-spec`, `opt-spec`, `arg-spec`, `cmd-spec`, `format-help`, `parse-args`, `parse-os-args`, `has-flag`, `get-opt`, `get-opt-or`, `get-opts`, `get-arg`, `get-int-opt` (`Result[Option[Int], String]`), `get-enum-opt` (`Result[Option[String], String]`), `get-key-val-opts` (`Result[List[(String, String)], String]`, parsing repeatable `KEY=VALUE` entries).
- **`std.term`** (capability-gated zero-`mut` terminal & TUI toolkit with LIFO `defer` cleanup):
  - Types: `Term-Key`, `Term-Event` (`Ev-Key | Ev-Resize | Ev-Timeout | Ev-Eof`), `Dirty-Step[s, r]` (`No-Redraw s | Redraw s | Quit r`).
  - Effects: `Term-Enter-Raw`, `Term-Exit-Raw`, `Term-Enter-Alt`, `Term-Exit-Alt`, `Term-Hide-Cursor`, `Term-Show-Cursor`, `Term-Size`, `Term-Write`, `Term-Read-Event`.
  - Functions: `size`, `write`, `read-event` (`timeout_ms == -1` blocks until an event arrives; `timeout_ms >= 0` waits up to `timeout_ms` ms), `with-raw-term`, `with-alt-screen`, `with-hidden-cursor`, `with-tui`, `with-suspended-tui` (temporarily restores cursor visibility, main screen, and cooked mode around interactive calls and re-enters via `defer`), `no-color-active`, `style-wrap`, `style-bold`, `style-dim`, `style-italic`, `style-underline`, `style-fg`, `style-bg`, `style-reset`, `move-to`, `clear-screen`, `clear-line`, `pad-width-right`, `pad-width-left` (ANSI-safe truncating exact-column-width padding), `truncate-width` (ANSI- and OSC-8-preserving grapheme truncation), `draw-box`, `render-list`, `render-table`, `render-status-bar`, `render-progress`, `wrap-text`, `vstack`, `hstack`, `run-app`, `run-app-dirty` (flicker-free DEC 2026 synchronized-output `\x1B[?2026h`..`\x1B[?2026l` loop using `\x1B[H` + `\x1B[K`/`\x1B[J`, querying `Term-Size ()` once before the loop and updating tracked row height on `Ev-Resize` to clip rendered lines without scrolling, and skipping redraws on `No-Redraw`), `with-mock-term`.
- **`std.path`** (pure zero-`mut` lexical POSIX path manipulation):
  - Functions: `is-abs`, `normalize`, `join`, `join-all`, `split`, `dirname`, `basename`, `ext`, `stem`, `with-ext`, `relative`.
- **`std.os`** (opt-in host-backed OS, filesystem, clock, env, CSPRNG, jailed `Dir-Cap`, and subprocess capabilities; sealed by default unless granted on `Host`, `kk run`, or `kk build`; also auto-loaded by `std.cli` and `Exec-Proc`):
  - Subprocesses: unified `Proc-Cwd` ADT (`Cwd-Path String | Cwd-Dir (Dir-Cap, String)`) shared by `Proc-Req.cwd` and `Interactive-Proc-Req.cwd` (`Option[Proc-Cwd]`), `Proc-Stdin` ADT (`Stdin-Bytes Bytes | Stdin-Secret Secret-Bytes`) for `Proc-Req.stdin` (streaming zeroize-on-drop `Secret-Bytes` directly to child stdin without materializing plaintext `Bytes`), hygienic shell-free macros `cmd [...]` and `cmd-in dir [...]` (converting each element via static `To-String` with `..spread` list support and dispatching directly via `Exec-Proc (Proc-Req { ... })` with zero `/bin/sh -c`), `exec-proc` (`Exec-Proc`, shell-free `Proc-Req { argv, cwd = None, stdin = Stdin-Bytes (bytes-empty ()), env = None, timeout-ms = None } -> Result[Proc-Output, Proc-Error]` supporting concise `Proc-Req { argv = [...], .. }` construction alongside `default-proc`, capability-bearing `Cwd-Dir (cap, rel)` inside a pinned `Dir-Cap` or policy-checked `Cwd-Path path`; clean `env_clear()` by default, separating read-only host-inherited env keys from explicit guest `env` overrides while hard-blocking Tier 1 code-injection keys; non-zero exits and signal terminations return `Ok (Proc-Output { stdout, stderr, exit-code, signal })`), `exec-proc-batch` (`Exec-Proc-Batch`: `Int -> List[Proc-Req] -> List[Result[Proc-Output, Proc-Error]] can Exec-Proc-Batch`, bounded parallel shell-free subprocess execution preserving exact input order and enforcing the same allowlist, cwd, env, timeout, and output budgets as `exec-proc`), `Batch-Opts { max-concurrency = 4, fail-fast = false }` (`Batch-Opts { fail-fast = true, .. }` or `default-batch-opts`) + `exec-proc-batch-opts` (`Exec-Proc-Batch-Opts`: `Batch-Opts -> List[Proc-Req] -> List[Result[Proc-Output, Proc-Error]] can Exec-Proc-Batch-Opts`, cancelling in-flight and queued requests on first failure when `fail-fast = true`), `exec-interactive` (`Exec-Interactive`, `Interactive-Proc-Req { argv, cwd = None, env = None }` supporting `Interactive-Proc-Req { argv = [...], .. }` alongside `default-interactive-proc`, inheriting stdio for `$EDITOR`-style tools, supporting both `Cwd-Path` and `Cwd-Dir`, and suspending/restoring active `TermDriver` raw mode), plus `exec` (`Exec`) and `exec-shell` (`Exec-Shell`).
  - Process, env & time: `env` (`Read-Env`), `env-all` (`Read-All-Env`: `() -> Map[String, String] can Read-All-Env`, returning the host's allowlisted environment variable map), `clock-now` (`Clock-Now`), `clock-monotonic` (`Clock-Monotonic`), `sleep-ms` (`Clock-Sleep`), `format-utc-iso8601` (pure UTC RFC 3339 formatter), `args` (`Os-Args`), `pid` (`Os-Pid`), `cwd` (`Os-Cwd`), `which` (`Os-Which`, searching absolute `PATH` directories only).
  - Jailed reads & `lstat`: `read-file`, `read-bytes`, `lstat` (`Fs-Stat { kind, mode, size, uid, gid, nlink, dev, ino, mtime-ms }` with `Fs-File | Fs-Dir | Fs-Symlink | Fs-Fifo | Fs-Socket | Fs-Char-Dev | Fs-Block-Dev | Fs-Other`, exposing hard-link count `nlink`, device `dev`, inode `ino`, and signed Unix epoch milliseconds `mtime-ms`).
  - Jailed `Dir-Cap` acquisition, attenuation & operations (`type Dir-Cap = UserData`, `Write-Opts { mode :: Option[Int] = None, sync :: Bool = false }` for `Write-Opts { mode = Some 0o644, .. }` or `default-write-opts`, `default-secret-write-opts`, `effect Dir-Lookup`, `effect Dir-Caps`, `effect Dir-Open-Sub`, `effect Dir-Downgrade-Ro`, `effect Dir-Stat`, `effect Dir-Walk-Entries`, `effect Dir-Sha256-Hex`, `effect Dir-Sha256-Bytes`, `effect Dir-Remove-Temp`, `Dir-Path`, `Dir-Write-Req`, `Dir-Mode-Req`, `Dir-Symlink-Req`, `Dir-Rename-Req`, `Dir-Walk-Entry { path, stat }`): `dir-cap name` (`Result[Dir-Cap, String] can Dir-Lookup`, acquiring a registered capability without ambient globals so scripts check, test via `on-effect`, run, and build identically), `dir-caps ()` (`List[String] can Dir-Caps`, returning sorted registered capability names), `dir-open-sub cap rel` (`Result[Dir-Cap, String] can Dir-Open-Sub`, attenuating to an existing real subdirectory while inheriting read/write mode and byte limits), `dir-downgrade-ro cap` (`Result[Dir-Cap, String] can Dir-Downgrade-Ro`, idempotently attenuating a capability to read-only over the same pinned root), `dir-path`, `dir-read-file`, `dir-read-bytes`, `dir-sha256-hex cap rel` (`Result[String, String] can Dir-Sha256-Hex`, streaming 64 KiB chunk FIPS 180-4 SHA-256 hex digest bounded by host `max_hash_bytes` without loading into VM heap memory, rejecting symlinks/FIFOs/devices), `dir-sha256-bytes cap rel` (`Result[Bytes, String] can Dir-Sha256-Bytes`, streaming 32-byte raw SHA-256 digest), `dir-write-bytes` (atomic `0o600`, `can Dir-Write-Bytes`), `dir-write-bytes-opts opts cap rel data` (`can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)`, selecting explicit `0..=0o777` mode via fd-level `fchmod` before `rename` with setuid/setgid/sticky forbidden and optional file + parent-directory `fsync` via `opts.sync`), `dir-write-secret` (atomic `0o600` with `sync = true`, `can Dir-Write-Bytes-Sync`, writing `Secret-Bytes` directly without exposing plaintext `Bytes`), `dir-write-secret-opts opts cap rel secret` (`can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)`), `dir-write-file` (UTF-8 `0o600` convenience wrapper, `can Dir-Write-Bytes`), `dir-write-file-opts opts cap rel text` (`can (Dir-Write-Bytes, Dir-Write-Bytes-Sync)`, UTF-8 atomic write with `Write-Opts`), `dir-lstat` (non-following `Fs-Stat`), `dir-stat` (`Result[Fs-Stat, String] can Dir-Stat`, symlink-following `stat` strictly confined inside the pinned capability root), `dir-list` (sorted, fails closed on non-UTF-8), `dir-walk` (`Result[List[String], String] can Dir-Walk-Entries`, non-symlink-following recursive walk delegating to `dir-walk-entries`, bounded to depth 64 and 16,384 entries returning deterministically sorted `/`-separated paths relative to the walked start directory), `dir-walk-entries` (`Result[List[Dir-Walk-Entry], String] can Dir-Walk-Entries`, single-pass sorted walk pairing each relative path with its symlink-safe `Fs-Stat` metadata), `dir-mkdir`, `dir-mkdir-all`, `dir-chmod` (refuses symlinks; supports non-readable modes such as `0o000`..`0o300`), `dir-remove`, `dir-remove-all` (jailed recursive remove), `dir-remove-temp` (`Dir-Cap -> Result[(), String] can Dir-Remove-Temp`, recursively removing a `mktemp-dir` staging directory, revoking its `Dir-Cap`, and freeing its per-host quota slot), `dir-symlink`, `dir-readlink` (`Result[String, String] can Dir-Readlink`, reading symlink targets without following), `dir-rename` (atomic rename inside jail).
  - Identity, CSPRNG & staging dirs: `csprng-bytes` (`/dev/urandom`, capped 64 KiB), `uid` (`Os-Uid-Info { uid, euid, svuid, fsuid }`; `fsuid` is Linux-only, returning `Some` on Linux and `None` on non-Linux Unix such as BSD/macOS), `umask` (Linux `/proc/self/status`, FreeBSD `procstat`, or custom `Host::with_os_umask`), `mktemp-dir` (atomic `0o700` returning `Mktemp-Dir { path, dir }`), `with-temp-dir prefix f` (`defer`-scoped staging dir wrapper that unconditionally invokes `dir-remove-temp` on return or unwind).
- **`std.net`** (opt-in host-backed non-blocking binary TCP networking via `Host::with_tcp_allowlist` / `Host::with_tcp_host_port_allowlist` / `kk run --allow-tcp`, forbidden under `--forbid-net` / `Host::forbid_net()`):
  - Effects & curried wrappers: `Tcp-Open` (`tcp-open host port`), `Tcp-Write` (binary `tcp-write conn data`, zeroize-on-drop `tcp-write-secret conn secret`, UTF-8 `tcp-write-str conn text`), `Tcp-Try-Read` (binary `tcp-try-read conn max-bytes`, fail-closed UTF-8 `tcp-try-read-str conn max-bytes`), `Tcp-Close` (`tcp-close conn`).
  - Types: `Tcp-Write-Data` (`Tcp-Bytes Bytes | Tcp-Secret Secret-Bytes`), `Tcp-Read` (`Tcp-Data Bytes | Tcp-Eof | Tcp-Would-Block | Tcp-Err String`), `Tcp-Read-Str` (`Tcp-Str-Data String | Tcp-Str-Eof | Tcp-Str-Would-Block | Tcp-Str-Err String`), `Tcp-Target { host, port }`, `Tcp-Write-Req { handle, data :: Tcp-Write-Data }`, `Tcp-Read-Req { handle, max-bytes }`.
- **`std.grammar`** (pure-KikkoScript grammar CST, location-index, scanner, and `Actions` reducers; auto-loaded whenever `std.grammar`, `grammar`, or grammar types/builtins are referenced):
  - Types: `Parse-Node`, `Span-Node`, `Parse-Error`, `Grammar-Opts { max-depth, max-steps, max-bytes }` (uniform `16 MiB` default `max-bytes`), `Line-Index { source, line-starts }`, `Source-Loc { line, col, offset }`, `Scan-Span { rule, depth, start, end }`, `Span-Diagnostic { file, index, span, message }`, `Action-Ctx`, `Span-Action-Ctx`, `Action-Env-Ctx`.
  - Helpers: `default-opts`, `span-text s node`, `span-capture s key node`, `make-line-index src` (O(N) UTF-8 line-start index), `offset-to-loc idx offset` (O(log L) clamped `Source-Loc`), `span-to-loc idx start end` (`(Source-Loc, Source-Loc)`), `format-span-diagnostic diag` (sanitized bounded caret diagnostic taking `Span-Diagnostic`), `make-span-formatter file idx span msg` (curried formatter builder delegating to `format-span-diagnostic`), `scan-spans g rule input` / `scan-spans-opts opts g rule input` (resynchronizing flat-span scanners backed by `grammar-scan-spans` / `grammar-scan-spans-opts`), `find-all g rule input` / `find-all-opts opts g rule input` (top-level `depth == 0` `(Scan-Span, String)` pairs), `trace-opts opts g rule input` (bounded trace backed by `grammar-trace-opts`), `action-one key ctx`, `action-all key ctx`, `action-cap key ctx`, `reduce-tree`, `parse-with`, `parse-with-result`, `parse-with-opts`, `reduce-spans`, `walk-with`, plus string-keyed map action reducers (`reduce-tree-map`, `parse-with-map`, `parse-with-result-map`, `parse-with-opts-map`, `reduce-spans-map`, `walk-with-map`) for uppercase `TOP` and `rule:sym<...>` grammar rules.
- **`std.map`** (pure-KikkoScript open-map selectors, nested-path operations, and keyword-map qualification):
  - Data selection: `Map-Select-Spec { required, defaults }`, `Map-Selected { selected, missing, excess }`, `Map-Selected-All { selected, missing }`, `select spec m`, `select-all spec m`.
  - Keyword qualification: `qualify-keys prefix m` (`Keyword -> Map[Keyword, v] -> Result[Map[Keyword, v], String]`, validating `prefix` even on empty maps and qualifying every key via `keyword-qualify`).
  - Nested paths & deep merge: `get-in path m`, `assoc-in path val m`, `update-in path fallback f m`, `deep-merge override base`.
    - Static key-path list literals (`[]`, `[:a]`, `[:a, :b, :c]`, ...) peel and widen nested `Map` types at arbitrary depth (up to 256) and support partial application (`get-in [:a]`, `assoc-in [:a]`, `update-in [:a]`, `assoc-in [:a] v`); an empty path `[]` returns `Option[Map[k, v]]` for `get-in` and `Map[k, v]` for `assoc-in` / `update-in`.
    - Dynamic (non-literal) `path` arguments are accepted by `get-in` only on concrete closed maps (returning `Option` of the union of reachable depths, including the root map for runtime `[]`), and are rejected statically for `assoc-in` / `update-in`, partial dynamic paths, and bare unapplied references (use `map-get`, `map-assoc`, or `map-update` for dynamic single keys).
- **`std.stream`** (pure zero-allocation push-fold transducers & composable `Sink` records; zero `mut`, zero lazy thunks, works across lists and `std.concurrency` queues):
  - Step & composition: `Stream-Step` (`Continue a | Reduced a`), `reduced`, `is-reduced`, `unreduced`, `then-flow`.
  - Transducers: `mapping`, `filtering`, `keeping`, `flat-mapping`, `taking`, `dropping`, `taking-while`, `dropping-while`, `deduping`, `chunking`.
  - Sinks (`Sink { init, step, complete }`): `to-list`, `to-set`, `to-map`, `to-map-by`, `to-joined`, `to-sum` (`Arith`), `to-product` (`Arith`), `to-count`, `to-first`, `to-last`, `to-any`, `to-all`, `sink-map`, `sink-both` (single-pass dual aggregation with independent early stop).
  - Drivers: `collect`, `collect-raw`, `into-list`, `into-set`, `into-map`, `transduce`, `run`, `collect-queue`.
- **`std.ord`** (comparator combinators & value-level `make-ops` functor using prelude `Ordering` [`LT | EQ | GT`]):
  - Primitive comparators (`a -> a -> Ordering`): `compare-num`, `compare-int`, `compare-float`, `compare-rat`, `compare-bool`, `compare-str`, `compare-str-nfc`, `compare-keyword`.
  - Combinators: `compare-by key-fn cmp`, `reverse cmp`, `then-compare secondary primary`, `sort-with cmp xs`, `sort-by key-fn cmp xs`.
  - Functor (`Ord-Spec { compare }` or any `{ compare :: a -> a -> Ordering can e, .. }` / `r has { compare :: a -> a -> Ordering can e }` `mod`): `make-ops spec` returning `{ compare, lt, le, gt, ge, eq, min, max, clamp, sort, is-sorted, min-in, max-in }`, plus pre-built `int-ops`, `str-ops`, `nfc-ops`, and `keyword-ops`.
- **`std.crypto`** (pure zero-`mut` `#![no_std]` cryptographic digests, MACs, key derivation, strict RFC 8032 Ed25519 signature verification, constant-time equality, and zeroize-on-drop `Secret-Bytes` wrappers):
  - Digests & MACs: `sha256`, `sha256-hex`, `hmac-sha256`, `hmac-sha256-secret`, `sha512`, `sha512-hex`, `hmac-sha512`, `hmac-sha512-secret`, `blake2b out-len data`, `blake2b-hex out-len data`, `blake2b-keyed out-len key data`, `blake2b-keyed-secret out-len key data`, `blake3`, `blake3-hex`, `blake3-keyed key data`, `blake3-keyed-secret key data`, `blake3-derive-key context material`, `blake3-derive-key-secret context material`.
  - Signatures & secrets: `ed25519-verify pubkey sig msg`, `ct-eq a b`, `secret-ct-eq a b`, `secret-from-bytes buf`, `secret-from-str s`, `secret-expose secret`, `secret-len secret`.

```kk
use std.fmt.{ to-string, kv, bracket, join, pad-left-with, int-to-hex-padded, transfer-case }
use std.pred.{ matches, in-range, both, by }
use std.spec.{ pred, matching, all-of, by as spec-by, is-valid, explain-data, assert-valid }
use std.json.{ parse, parse-strict, stringify-strict, stringify-pretty-strict, get-in, as-string }
use std.map.{ get-in as map-get-in, assoc-in, update-in }
use std.stream.{ collect, collect-raw, then-flow, filtering, mapping, taking, sink-both, to-list, to-sum, to-product }
use std.ord.{ compare-str, compare-int, compare-by, then-compare, make-ops, str-ops }
use std.path.{ join as path-join, with-ext }
use std.os.{ format-utc-iso8601 }
use std.grammar.{ make-line-index, offset-to-loc }

assert-eq (kv 'port' 443, bracket '[' ']' (to-string [1, 2]), join ',' [1, 2, 3]) ('port = 443', '[[1, 2]]', '1,2,3')
assert-eq (pad-left-with 4 '0' '7', int-to-hex-padded 4 255) ('0007', '00ff')
assert-eq ('Cat CAT cat' |> regex-replace-with /:i cat/ (m -> transfer-case m.text 'dog')) 'Dog DOG dog'
assert-eq (regex-match /(<alpha>+) '-' $0/ 'foo-foo' |> map-option .text) (Some 'foo-foo')
assert-eq (42 ~~ in-range 1 100, matches (both (matches (in-range 10 50)) is-even) 42) (true, true)

doc = unwrap (parse-strict '{"nodes":{"nixpkgs":{"locked":{"rev":"abc123"}}},"tags":["edge","prod"]}')
assert-eq (is-err (parse-strict '{"a":1,"a":2}')) true
assert-eq (is-ok (parse '{"a":1,"a":2}')) true
rev = doc |> get-in ['nodes', 'nixpkgs', 'locked', 'rev'] |?> as-string |> option-or ''
tag1 = doc |> get-in ['tags', 1] |?> as-string |> option-or ''
assert-eq (rev, tag1) ('abc123', 'prod')

nested :: Map[Keyword, Map[Keyword, Int]] = { :db { :port 5432 } }
nested2 = nested |> assoc-in [:db, :pool] 8 |> update-in [:db, :port] 0 inc
assert-eq (map-get-in [:db, :port] nested2, map-get-in [:db, :pool] nested2) (Some 5433, Some 8)

pipe = filtering is-even |> then-flow (mapping (n -> n * 10)) |> then-flow (taking 3)
assert-eq (collect (sink-both to-list to-sum) pipe (range 1 50)) ([20, 40, 60], 120)
assert-eq (collect-raw (sink-both to-sum to-product) [1.5, 2.0]) (3.5, 3.0)

record Host-Entry = { host :: String, port :: Int }
entry-ops = make-ops (Ord-Spec { compare = compare-by .host compare-str |> then-compare (compare-by .port compare-int) })
ordered = entry-ops.sort [Host-Entry { host = 'b', port = 80 }, Host-Entry { host = 'a', port = 443 }, Host-Entry { host = 'a', port = 80 }]
assert-eq (ordered |> filter (by .port (matches (in-range 100 500))) |> map .port, str-ops.sort ['c', 'a', 'b']) ([443], ['a', 'b', 'c'])
assert-eq (path-join '/var/lib' 'kikko/app.kk' |> with-ext 'kkb', format-utc-iso8601 0) ('/var/lib/kikko/app.kkb', '1970-01-01T00:00:00.000Z')
assert-eq (int-to-hex 255, parse-int-radix 16 'ff') ('ff', Ok 255)

port-spec = matching :net/port 'TCP port' (in-range 1 65535)
entry-spec = all-of :net/entry [spec-by :net/port .port port-spec]
assert-eq (443 ~~ port-spec, is-valid entry-spec (Host-Entry { host = 'a', port = 443 }), is-some (explain-data port-spec 0)) (true, true, true)
assert-eq ((-> assert-valid port-spec (-1)) |> with-default 8080) 8080

ii-bridge = doc |> std.ii.from-json
assert-eq (std.ii.to-json ii-bridge, is-ok (std.ii.try-stringify ii-bridge), is-err (std.ii.try-stringify (II-Record ('bad name', {})))) (Ok doc, true, true)
pretty-doc = unwrap (stringify-pretty-strict doc)
assert-eq (is-ok (stringify-strict doc), str-contains "\n  " pretty-doc, is-err (stringify-pretty-strict (Json-Num (sqrt (-1.0e0))))) (true, true, true)
assert-eq (offset-to-loc (make-line-index "a\nbc") 3).line 2
(pw-res, _, pw-err) = std.io.with-io-buffer ['passphrase'] (-> std.io.read-password 'Pass: ')
assert-eq (pw-res, pw-err) (Ok (Some 'passphrase'), 'Pass: ')

use std.queue.{ empty as q-empty, push as q-push, pop as q-pop, from-list as q-from-list, to-list as q-to-list }
q1 = q-empty () |> q-push 1 |> q-push 2 |> q-push 3
assert-eq (q1 == q-from-list [1, 2, 3], q-to-list q1) (true, [1, 2, 3])
assert-eq (q-pop q1 |> map-option ((h, rest) -> (h, q-to-list rest))) (Some (1, [2, 3]))

use std.json.{ encode, decode, field, field-or, at, decode-string, decode-int }
assert-eq (encode [1, 2, 3], (decode '[1,2,3]' :: Result[List[Int], String])) ('[1,2,3]', Ok [1, 2, 3])
assert-eq (doc |> at ['nodes', 'nixpkgs', 'locked'] (field 'rev' decode-string), doc |> field-or 'missing' 7 decode-int) (Ok 'abc123', Ok 7)
```
