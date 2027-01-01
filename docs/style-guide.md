# KikkoScript Style & Naming Guidelines

KikkoScript marries **Isaac Clayton’s minimal, extensible ML core** with **Rich Hickey’s data-oriented, immutable-by-default Clojure ethos**. This guide defines the canonical naming and style conventions for all `.kk` code across the KikkoScript ecosystem.

---

## 1. Universal `kebab-case` for Values, Functions, Fields, Keywords, Macros, Files, and Directories

Use lowercase `kebab-case` everywhere an identifier or keyword begins with a lowercase letter:

| Construct | Canonical Style | Avoid |
|---|---|---|
| Variables & bindings | `line-count`, `user-record`, `is-ready` | `line_count`, `lineCount` |
| Functions & parameters | `flat-map`, `unwrap-or`, `first-item` | `flat_map`, `flatMap` |
| Record field names | `record Person = { first-name :: String, birth-year :: Int }` | `{ first_name :: String }` |
| Keywords (`:kebab-case`, `:net.tls`, `:ns/name`) | `:first-name`, `:net.tls`, `:db/host`, `:net.tls/verify`, `:prod`, `:dev` | `:first_name`, `:firstName` |
| Macros | `macro do-twice = ...`, `macro if-not = ...` | `macro do_twice` |
| Test functions (`kk test`) | `test-record-update = -> ...` | `test_record_update` |
| Source files, modules & directories | `src/lib.kk`, `src/my-math.kk`, `tests/odd-even.kk`, `fuzz/corpus/fuzz-lex-read/` | `src/my_math.kk`, `fuzz/corpus/fuzz_lex_read/` |

- **Repository filename and directory invariant**: Every `*.kk` file basename must be strictly lowercase ASCII `kebab-case` (`[a-z0-9-]+.kk`, with no underscores, uppercase letters, leading/trailing hyphens, or consecutive hyphens). Every non-Rust file basename and every directory name across the repository must use lowercase ASCII `kebab-case` (`[a-z0-9-]+`, with zero underscores, uppercase letters, leading/trailing hyphens, or consecutive hyphens) unless a language, ecosystem, or tooling convention or technical requirement necessitates otherwise (such as `*.rs`, `*.clj`, `*.java`, `Cargo.toml`, `README.md`, `*.tmLanguage.json`, hidden dot-directories like `.github/`, and `cargo-fuzz`'s hardcoded `fuzz/fuzz_targets/` directory). Enforced in CI by `repo_kebab_case_filename_invariant`.
- **Underscore `_` for wildcards and intentionally unused bindings**: Use `_` in discard patterns (`_ -> ...`, `[_, ..rest] -> ...`, `Secret-Cfg { secret = _, host }`) and a leading `_` prefix (`_unused`) to silence unused-variable warnings in `kk check` and `kk lsp`. Do not use underscores inside multi-word identifiers.
- **Whitespace-sensitive operator spacing & strict operator roles**:
  - Put symmetric spacing around binary operators: spaces on both sides (`x - y`, `a + b`, `s1 ~ s2`, `xs ++ ys`, `a == b`, `a *\n    b`) or tight on both sides (`1+2`, `1-2`, `a~b`, `xs++ys`; internal hyphens between identifier characters still form a single kebab-case identifier `my-var`). Asymmetric binary spacing (`a ~b`, `a~ b`, `a* b`, `a- b`) is a compile-time syntax error.
  - Attach prefix unary `-`, `+`, and `.` directly to their operand with whitespace or an open delimiter before them (`add -5 +3`, `map .name users`, `-2 ** 2 == 4`, `-(2 ** 2) == -4`). Binary field access `.` is always tight (`rec.field`; `rec . field` is a syntax error).
  - Keep operators to their strict roles: `+` and `-` (binary and unary) are strictly numeric (`Num[a] =>`), `~` is strictly `String -> String -> String` (no unary `~`), and `++` is strictly sequence concatenation (`List[a] ++ List[a]`, `Bytes ++ Bytes`).
- **Lowercase booleans**: Boolean values are lowercase `true` and `false`; the `Bool` type name stays capitalized.
- **Uniform `;;` / `;;;` / `;;;;` comments, `;` statement separator, and `#_` structural discard**: Use double-or-more semicolon line comments uniformly across `.kk` files, `/regex/` literals, `grammar` blocks, and `.ii` documents (quote literal `;` inside regexes/grammars as `';'`, `\;`, or `<[;]>`), leaving single `;` as an inline statement separator (`x = 1; y = 2`):
  - `;;;;` — **Module / file header doc comment** at the top of a `.kk` file (extracted by `kk doc`, analogous to Rust `//!`).
  - `;;;` — **Declaration-attached doc comment** directly above a public binding, type, record, trait, effect, or grammar (extracted by `kk doc`, analogous to Rust `///`).
  - `;;` — **Standalone, indented, or trailing end-of-line comment** for non-doc implementation notes, section dividers, or inline explanations (`x = 1 ;; trailing note`). Single `;` never starts a comment.
  - Use `#_` to structurally discard a single form in expressions, lists, maps, sets, or blocks.

---

## 2. `Title-Kebab` for Types, Records, Grammars, Labels, and Effects; `:keyword` for Conditions and Restarts

In ML syntax, leading uppercase distinguishes constructors, types, records, grammars, and algebraic effects from lowercase values, while conditions, warnings, and restarts use first-class `:keyword` / `:ns/name` atoms:

| Construct | Canonical Style | Avoid |
|---|---|---|
| Nominal labels, ADTs & records | `Some`, `None`, `Ok`, `Err`, `Server-Cfg`, `Proc-Req`, `Token-Tree` | `TokenTree`, `TOKEN_TREE` |
| Raku `grammar` blocks | `grammar Ini-Grammar do ... end`, `grammar Nix-Tokens do ... end` | `iniGrammar`, `INI_GRAMMAR` |
| Conditions & warnings | `:std/empty-list`, `:db/timeout`, `:net/bad-port`, `:app/deprecated` | `Empty-List`, `not_found` |
| Restart names | `\| :use-value v -> ...`, `\| :skip -> ...`, `\| :continue -> ...` | `Use-Value`, `use_value`, `useValue` |
| Algebraic effects | `Write`, `Show`, `State-Get`, `State-Put`, `Read-Env`, `Exec-Proc` | `state_get`, `StateGet` |
| Traits | `To-String`, `Accepts`, `Describe` | `to_string`, `toString` |
| Type & effect annotations | `Int`, `Float`, `Bool`, `String`, `Keyword`, `Condition`, `Warning`, `can raise :std/empty-list` | `int`, `str`, `bool` |

By convention, structured conditions pair a namespaced `:ns/name` tag with a **declared nominal record** (or open `{ :key val }` map) carrying a human-readable `message` field:

```kk,ignore
record Not-Found-Info = {
    key :: String,
    message :: String,
}

raise :app/not-found (Not-Found-Info {
    key = target-key,
    message = "Requested key was not present",
})
```

---

## 3. Translating Clojure Naming Semantics to the ML World

Rich Hickey’s Clojure conventions prioritize **clarity, value semantics, and explicitness about state and effects**. Here is how each Clojure convention translates cleanly into KikkoScript’s ML grammar:

| Clojure Convention | KikkoScript (ML Translation) | Rationale |
|---|---|---|
| Keywords, sets, maps & discard (`:db/host`, `#{:dev :prod}`, `#(% + 1)`, `#_form`) | First-class `:keyword`, bare dotted `:net.tls`, and namespaced `:ns/name` atoms (`:db/host`, `:net.tls`, `:prod`), dynamic constructors (`keyword-from`, `keyword-qualify`, `std.map.qualify-keys`), callable lookup (`:db/host cfg -> Option[v]`), `#{...}` callable sets (`envs \|> filter #{:dev, :prod}`) with compile-time duplicate-literal detection, bare `{ ... }` persistent `Map` literals (`{ :db/host "db", :db/port 5432 }`, `{ ..base, :db/port 8443 }`), non-nested `#(...)` placeholder lambdas (`map #(% + 1) xs`, `#(%2 ~ %1)`), `#_` structural expression discard, and `std.map.{ select, get-in, assoc-in, update-in, qualify-keys }` | Code blocks use `do ... end`, leaving bare `{ ... }` exclusively for immutable persistent maps, `#{...}` for callable sets, `#(...)` for non-nested placeholder lambdas, and `#_` for balanced-form discard, while fixed-schema domain records use explicit `record Name = { ... }` declarations. |
| Trailing `?` predicates (`empty?`, `some?`, `even?`, `contains?`) | `is-*` / `has-*` prefixes (`is-empty`, `is-some`, `is-even`, `is-keyword`, `has-restart`) and `all` / `any` | Keeps `?` and `!` free for ML operator syntax (`!=`, future `?` operators) while reading naturally in prefix application (`if is-empty items do ... else ... end`) and avoiding any collision between `some` and the `Some` constructor. |
| Trailing `!` for mutation / side effects (`swap!`, `reset!`) | Grammar-level `mut` / `:=` for local mutation; uppercase `Effect` tags for host IO (`Write`, `State-Put`, `Exec-Proc`) | Mutability and effects are enforced by the compiler and effect-row type system rather than relying only on naming discipline. |
| `*earmuffs*` for dynamic variables (`*out*`, `*state*`) | Algebraic effects (`Write`, `State-Get`, `State-Put`) and `on-effect` / `handle` / `on-restart` scopes | Delimited effect handlers give lexically composable dynamic context with static effect rows and zero hidden global state. |
| Single canonical vocabulary (zero duplicate aliases) | `first`, `rest`, `list-get`, `list-last`, `list-get-or`, `list-slice`, `list-set`, `list-update`, `list-reverse`, `nth`, `count`, `reduce`, `reduce-right`, `try-reduce`, `for-each`, `map`, `filter`, `remove`, `keep`, `some`, `flat-map`, `concat`, `interpose`, `any`, `all`, `find`, `find-index`, `take`, `drop`, `take-while`, `drop-while`, `split-by`, `partition`, `partition-all`, `dedupe`, `distinct`, `zip`, `zip-with`, `transpose`, `map-zip`, `frequencies`, `group-by`, `index-by`, `select-keys`, `map-dissoc`, `dissoc-keys`, `rename-keys`, `merge-with`, `update-keys`, `update-vals`, `deep-merge`, `get-in`, `assoc-in`, `update-in`, `set-intersect`, `into`, `tap`, `identity`, `constantly`, `flip`, `compose`, `complement`, `inc`, `dec` in [prelude.kk](../crates/kikkoscript/src/prelude.kk), plus data-driven `std.spec` validation | One canonical name per concept eliminates alias drift across libraries, docs, and AI-assisted code while combining domain-neutral sequence verbs (`first`/`rest`/`list-get`/`list-last`/`list-slice`/`list-set`/`list-update`/`count`/`nth`/`reduce`) with idiomatic Clojure value/data helpers (`frequencies`/`group-by`/`select-keys`/`deep-merge`/`into`/`std.spec`) and clear ML names (`flat-map`, `any`/`all`, `compose`, `flip`). |
| ML-Style Currying & Curried Data-Last ("Operation First, Subject Last") | `map f xs`, `filter p xs`, `reduce step init xs`, `take n xs`, `list-get i xs`, `nth i xs`, `unwrap-or fb opt`, `map-option f opt`, `std.map.select spec m`, `str-join sep parts`, `f64-scale k arr`, `p0 p1 -> body`, curried internal loops with descriptive verbs (`step` for accumulator/state-machine loops, `walk` for tree/path traversals, `iter` for list/index iteration, `scan` for string/byte/regex scanning, `drain` for queue/buffer draining — e.g. `step = acc rest -> ...` rather than tuple-packed `step = (acc, rest) -> ...`), and polymorphic curried Rust FFI (`Host::with_fn` / `HostModule::with_fn` via `IntoHostFn`) | Every multi-argument builtin, prelude function, internal recursive helper, and Rust host callback is natively curried with its operation/config first and data subject last. Pipelines obey one pure ML law (`x |> f` === `f x`) with concise `#(...)` lambdas (`xs |> map #(% * 2)`) or explicit `x -> ...` lambdas for non-last slots and inline updates. Reserve tuple parameters strictly for genuine data tuples (such as `(idx, item)` from `enumerate-from` or Rust `call_fn_as` entrypoints). |
| Persistent updates `(assoc user :age (inc (:age user)))` | Map spread `{ ..cfg, :port 8443 }` and nominal record FBIP update `User { ..user, age = inc user.age }` | Same immutable value semantics, compiled via static last-use Vaporization (`Opcode::Move` + `Arc::make_mut`) to mutate in place whenever uniquely owned. |

---

## 4. Canonical Type, Control-Flow, Lookup & Pattern Idioms

All `.kk` code, stdlib modules, examples, and documentation follow these canonical syntax and idiom conventions:

- **Bracket generics, `List[a]`, and `impl ... for`**: Parameterize types and traits with square brackets — `Option[a]`, `Result[a, e]`, `List[a]`, `Set[a]`, `Map[k, v]`, `trait Into[target, source]` — and write trait implementations with `impl Trait for Type` (`impl To-String for List[a] where To-String[a] do ... end`, `impl Into for [List[a], Set[a]] do ... end`). Omit redundant parentheses around bracketed generic ADT payloads (`| Slot-Finished Child-Outcome[a]`).
- **Unified `do ... [else ...] end` conditionals and `cond do` chains**: Use `do ... [else ...] end` across `if`, `if-let`, and `when-match` (`if flag do a else b end`, `if-let port = :port cfg do port else 8080 end`, `when-match Ok v = res do v else fallback end`). For multi-branch boolean dispatch (3 or more branches), prefer flat `cond do | test1 -> body1 | test2 -> body2 | else -> fallback end` over deep `else if` ladders (`cond` is contextual and remains usable as a variable name).
- **1-element tuples (`(e1,)`)**: Write 1-element tuple values, patterns, and types with a trailing comma — `(42,)`, `(x,)`, `(Int,)` — keeping grouped `(e1)` distinct from 1-tuples.
- **Castagna `name :: multi` dispatch**: Write singleton and multi-dispatch functions with `name :: multi` and `| pat -> body` arms (omitted-name style is the default formatted layout; optional recited `name | pat -> body` arms are supported and selectable per repository via `[fmt] multi-recite-name = false` / `true` in `Umibudo.toml`).
- **Pattern guards (`if` and `where`) vs. type/record contracts (`where`)**: Both `if` and `where` guards are intentionally supported on `match`, `handle`, `on-effect`, `on-raise`, `on-warn`, and multi-clause function equations as a reading-comprehension aid; `where` is strictly required on `type` and `record` boundary contracts (`type Port = Int where p -> ...`).
- **Explicit-constructor `opaque type` and `opaque record`**: Seal nominal abstractions with an explicit constructor or field schema — `opaque type Box[a] = | Box a` or `opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535`.
- **Total lookup, optional chaining, and ascriptions**: Prefer pure total O(1) `list-get`, `list-last`, `list-get-or`, `list-slice`, FBIP `list-set` / `list-update`, `map-get`, and callable `:keyword` lookups chained with `|?>` (some-pipe) and closed with `option-or` / `result-or` over `|> option-and-then` or raising `nth` (reserve `nth` for recoverable `:std/index-out-of-bounds` contracts). Use inline `:: Type` ascriptions and `_` wildcards whenever explicit type guidance improves clarity.
- **Open structural records (`has` / `..`)**: Express structural record constraints with `r has { field :: T } => ...` or open `{ field :: T, .. }` annotations.
- **Unannotated tuple accessor sections**: Use `.0`, `.0.1`, `.coords.1`, and `.0.name` sections directly in pipelines and higher-order calls identically to `.field` sections (`pairs |> map .0`, `xs |> filter .1 |> map .0`) without wrapper lambdas or extra type annotations.
- **Or-patterns (`|`) over duplicated refutable match arms**: Collapse identical arms with `|` or-patterns — inline (`| A | B -> ...`), nested (`| Ev-Key (Key-Down | Key-Char "j") -> ...`), or stacked across lines (`| A\n| B -> ...`). Follow Rust-style `as` precedence (`(A | B) as x` binds the whole value across both alternatives) and parenthesize typed alternatives (`(x :: Int) | (x :: String)`).

```kk
opaque type Box[a] =
    | Box a

type Child-Outcome[a] =
    | Child-Ok a
    | Child-Cancelled

type Slot[a] =
    | Slot-Empty
    | Slot-Finished Child-Outcome[a]

impl To-String for Box[a] where To-String[a] do
    to-string = b -> match b do
        | Box x -> "Box(" ~ to-string x ~ ")"
    end
end

describe-port :: r has { port :: Int } => r -> String
describe-port = r -> "port=" ~ to-string r.port

record Endpoint = { host :: String, port :: Int }
cfg = { :servers [Endpoint { host = "a", port = 80 }, Endpoint { host = "b", port = 443 }] }
last-port = cfg |> :servers |?> list-last |> map-option describe-port |> option-or "none"

pairs = [("alpha", true), ("beta", false), ("gamma", true)]
active-names = pairs |> filter .1 |> map .0

classify = slot -> match slot do
    | Slot-Empty | Slot-Finished Child-Cancelled -> :inactive
    | Slot-Finished (Child-Ok _)                 -> :ok
end

tier-port :: multi
    | :dev -> 8080
    | :prod -> 443

size-band = n -> cond do
    | n < 10 -> :small
    | n < 100 -> :medium
    | else -> :large
end

single = (42,)

assert-eq (to-string (Box 42), last-port, active-names) ("Box(42)", "port=443", ["alpha", "gamma"])
assert-eq (classify Slot-Empty, classify (Slot-Finished Child-Cancelled), classify (Slot-Finished (Child-Ok 1))) (:inactive, :inactive, :ok)
assert-eq (tier-port :dev, tier-port :prod, size-band 50, single.0) (8080, 443, :medium, 42)
```

---

## 5. Immutability, Conditions, and Readability

- **Prefer immutable `=` bindings and pure transforms**: Reach for `mut` / `:=` only for small, well-contained local accumulators (or use `run-state` / tail-recursive Vaporized loops).
- **Prefer `do ... end` blocks and top-of-block phasers**: Declare recovery mechanisms with `on-restart do ... end` and policies with `on-raise [err] do ... end` / `on-effect [k] do ... end` flat at the top of a `do ... end` block, or compose reusable `handler [k] do ... end` values with `then-handle` and `(-> ...) |> with-default fallback`.
- **Prefer nominal `record`s for fixed domain schemas, bare `{ :k v }` `Map`s for open key-value data**: Declare `record Name = { ... }` (optionally `opaque`, with pure constant field defaults `field :: Type = const_default` and explicit `Name { field = val, .. }` opt-in construction, and/or `where pred`) whenever a value has a fixed set of typed fields, and reserve `{ :k v }` persistent maps for dynamic dictionaries, configuration tables, and keyword-indexed data.
- **Prefer readable domain names over cryptic abbreviations**: Use `items`, `coll`, `acc`, `rest-items`, `fallback`, and `pred` over opaque one-letter names except in short generic combinators (`x -> x`, `f g x -> ...`).
- **Keep `::` signatures optional and intentional**: Let Hindley-Milner + row inference handle local code; add standalone signature lines (`name :: A -> B can Eff` above `name = ...`) or inline parameter annotations (`(user :: { name :: String, .. }) -> String`) at public boundaries, module interfaces, or where you want compiler-checked documentation.
- **Prefer explicit `@pub { ... }` / `@pub use ...` exports and explicit `use`** (`use db`, `use net.http as web`, `use path.{ a, b as alias }`): keep file module exports gathered in one clear `@pub` interface block and reserve inline `module do ... end` for value-level functors and single-file opaque vaults.

---

## 6. Prose, Documentation, and Code Comments: Zero Exclamation Marks

- **Never use exclamation marks in prose, documentation, or code comments.** This is a repository-wide invariant enforced by automated tests.
- Following the Men With Pens principle on writing clarity, clear statements carry their own weight without artificial punctuation emphasis. Use periods, colons, or concrete wording instead.
- This rule applies strictly to natural-language prose and comments; language syntax tokens inside code (such as `!=`, `#![forbid(unsafe_code)]`, Rust macro invocations like `assert!(...)`, or quoted Clojure names like `` `swap!` ``) remain untouched.

---

## 7. Core Grammar Integrity Invariant

- **Warn proactively against grammar proposals that clash with KikkoScript's infix Pratt parser or lexer.** Any proposed surface syntax must fit cleanly into the existing lexer, delimiter reader, macro expander, and Pratt parser without introducing whitespace-sensitive type/value bifurcations (such as Clojure-style `1/10` clashing with infix `/` division), context-dependent keyword ambiguities, or delimiter collisions.
- Before adding syntax, verify whether an orthogonal library constructor (like `rat num den`), a declared `record` or `{ :k v }` map idiom, or a hygienic `macro` solves the problem without mutating core grammar rules.
