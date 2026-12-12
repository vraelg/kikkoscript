# KikkoScript Style & Naming Guidelines

KikkoScript marries **Isaac Clayton’s minimal, extensible ML core** with **Rich Hickey’s data-oriented, immutable-by-default Clojure ethos**. This guide defines the canonical naming and style conventions for all `.kk` code across the KikkoScript ecosystem.

---

## 1. Universal `kebab-case` for Values, Functions, Keys, Macros, and Files

Use lowercase `kebab-case` everywhere an identifier begins with a lowercase letter:

| Construct | Canonical Style | Avoid |
|---|---|---|
| Variables & bindings | `line-count`, `user-record`, `is-ready` | `line_count`, `lineCount` |
| Functions & parameters | `flat-map`, `unwrap-or`, `first-item` | `flat_map`, `flatMap` |
| Record field keys | `{ first-name: "Ada", birth-year: 1815 }` | `{ first_name: "Ada" }` |
| Macros | `macro do-twice = ...`, `macro if-not = ...` | `macro do_twice` |
| Test functions (`kk test`) | `test-record-update = () -> ...` | `test_record_update` |
| Source files & modules | `src/my-math.kk`, `tests/odd-even.kk` | `src/my_math.kk` |

- **Underscore `_` is reserved for wildcard patterns** (`_ -> ...`, `[_, ..rest] -> ...`). Do not use underscores inside multi-word identifiers.
- **Spaces around subtraction `-`**: Because internal hyphens continue identifiers (`my-var`, `utf-8`), always put spaces around binary subtraction (`x - y`, `n - 1`).

---

## 2. `Title-Kebab` (`Pascal-Kebab`) for Nominal Labels, Types, Conditions, Restarts, and Effects

In ML syntax, leading uppercase distinguishes constructors, types, restarts, and algebraic effects from lowercase values. KikkoScript translates Clojure’s hyphenated domain keywords (such as `:list/empty` or `:http/not-found`) into **`Title-Kebab`** nominal labels:

| Construct | Canonical Style | Avoid |
|---|---|---|
| Nominal labels & variants | `Some`, `None`, `Ok`, `Err`, `Token-Tree` | `TokenTree`, `TOKEN_TREE` |
| Conditions & warnings | `Empty-List`, `Not-Found`, `Index-Out-Of-Bounds`, `Assertion-Failed`, `Zero-Div`, `Missing-Field`, `Match-Fail` | `EmptyList`, `not_found` |
| Nominal restart names | `\| Use-Value v -> ...`, `\| Skip-Entry -> ...`, `\| Continue -> ...` | `use-value`, `use_value`, `useValue` |
| Algebraic effects | `Write`, `Show`, `State-Get`, `State-Put`, `Read-Env` | `state_get`, `StateGet` |
| Inline type annotations | `Int`, `Float`, `Bool`, `String`, `Condition`, `Warning`, `<raise Empty-List>` | `int`, `str` |

By convention, structured conditions wrap an **open record** with kebab-cased keys (including a human-readable `message` field):

```kikkoscript
raise (Not-Found {
    key: target-key,
    message: "Requested key was not present",
})
```

---

## 3. Translating Clojure Naming Semantics to the ML World

Rich Hickey’s Clojure conventions prioritize **clarity, value semantics, and explicitness about state and effects**. Here is how each Clojure naming convention translates cleanly into KikkoScript’s ML grammar:

| Clojure Convention | KikkoScript (ML Translation) | Rationale |
|---|---|---|
| Trailing `?` predicates (`empty?`, `some?`, `even?`, `contains?`) | `is-*` / `has-*` prefixes (`is-empty`, `is-some`, `is-even`, `has-restart`) and `all` / `any` | Keeps `?` and `!` free for ML operator syntax (`!=`, future `?` operators) while reading naturally in prefix application (`if is-empty items then ... else ...`) and avoiding any collision between `some` and the `Some` constructor. |
| Trailing `!` for mutation / side effects (`swap!`, `reset!`) | Grammar-level `mut` / `:=` for local mutation; uppercase `Effect` tags for host IO (`Write`, `State-Put`) | Mutability and effects are enforced by the compiler and effect-row type system rather than relying only on naming discipline. |
| `*earmuffs*` for dynamic variables (`*out*`, `*state*`) | Algebraic effects (`Write`, `State-Get`, `State-Put`) and `handle` / `restart` scopes | Delimited effect handlers give lexically composable dynamic context with static effect rows and zero hidden global state. |
| Single canonical vocabulary (zero duplicate aliases) | `first`, `rest`, `nth`, `count`, `reduce`, `reduce-right`, `map`, `filter`, `remove`, `keep`, `flat-map`, `concat`, `interpose`, `any`, `all`, `find`, `take`, `drop`, `identity`, `constantly`, `flip`, `compose`, `complement`, `inc`, `dec` in [prelude.kk](../crates/kikkoscript/src/prelude.kk) | One canonical name per concept eliminates alias drift across libraries, docs, and AI-assisted code while combining domain-neutral sequence verbs (`first`/`rest`/`count`/`nth`/`reduce`) with clear, unambiguous ML/modern names (`flat-map`, `any`/`all`, `compose`, `flip`). |
| ML-Style Currying & Curried Data-Last ("Operation First, Subject Last") | `map f xs`, `filter p xs`, `reduce step init xs`, `take n xs`, `nth i xs`, `unwrap-or fb opt`, `map-option f opt`, `select-map spec m`, `str-join sep parts`, `f64-scale k arr`, `p0 p1 -> body` | Returning to Isaac Clayton's original Passerine ML currying (`a b -> ...`), every multi-argument builtin and prelude function is natively curried with its operation/config first and data subject last. Pipelines obey one pure ML law (`x |> f` === `f x`) with zero placeholders (`xs |> filter is-even |> map inc |> take 2`), using `flip` or explicit lambdas for non-last slots and inline updates. |
| Persistent map updates `(assoc user :age (inc (:age user)))` | Functional record spread updates `{ ..user, age: inc user.age }` | Same open immutable value semantics, compiled via static last-use Vaporization (`Opcode::Move` + `Arc::make_mut`) to mutate in place whenever uniquely owned. |

---

## 4. Immutability, Conditions, and Readability

- **Prefer immutable `=` bindings and pure transforms**: Reach for `mut` / `:=` only for small, well-contained local accumulators (or use `run-state` / tail-recursive Vaporized loops).
- **Prefer conditions + restarts for recoverable failures**: Library functions that can fail recoverably (like `first`, `rest`, `nth`, `unwrap`) should wrap their `raise` in a `restart ... with` block offering a clear nominal `Title-Kebab` recovery protocol (`Use-Value`, `Skip-Entry`, `Continue`), letting callers choose policy via `handle ... with [k]`, reusable `handler [k]` values composed with `then-handle`, or `do { ... } |> with-default fallback`.
- **Prefer readable domain names over cryptic abbreviations**: Use `items`, `coll`, `acc`, `rest-items`, `fallback`, and `pred` over opaque one-letter names except in short generic combinators (`x -> x`, `f g x -> ...`).
- **Keep type annotations optional and intentional**: Let Hindley-Milner + open row inference handle local code; add inline annotations (`(user: { name: String, .. }) -> String`) at public boundaries, module interfaces, or where you want tighter documentation.

---

## 5. Prose, Documentation, and Code Comments: Zero Exclamation Marks

- **Never use exclamation marks in prose, documentation, or code comments.** This is a repository-wide invariant enforced by automated tests.
- Following the Men With Pens principle on writing clarity, clear statements carry their own weight without artificial punctuation emphasis. Use periods, colons, or concrete wording instead.
- This rule applies strictly to natural-language prose and comments; language syntax tokens inside code (such as `!=`, `#![forbid(unsafe_code)]`, Rust macro invocations like `assert!(...)`, or quoted Clojure names like `` `swap!` ``) remain untouched.

---

## 6. Core Grammar Integrity Invariant

- **Warn proactively against grammar proposals that clash with KikkoScript's infix Pratt parser or lexer.** Any proposed surface syntax must fit cleanly into the existing lexer, delimiter reader, macro expander, and Pratt parser without introducing whitespace-sensitive type/value bifurcations (such as Clojure-style `1/10` clashing with infix `/` division), context-dependent keyword ambiguities, or delimiter collisions.
- Before adding syntax, verify whether an orthogonal library constructor (like `rat num den`), a record/map idiom, or a hygienic `macro` solves the problem without mutating core grammar rules.
