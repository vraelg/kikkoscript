# Gate 11a-0 Generic Type Syntax Panel, Congruency Dossier & Core Bloat Audit

**Date**: 2026-12-22
**Base Commit**: `603e30c` (clean `master`, post-Wave 9b and `/grill-me` roadmap refresh)
**Scope**: Strictly read-only investigation by three independent `research` subagents — (1) **Parser & Grammar Congruency Analyst**, (2) **Multi-Tradition Language Design Panel** (9 designer perspectives grounded in all 26 checked-in `.kk` files), and (3) **Core Bloat & Architecture Complexity Auditor**. Zero source files were modified.

---

## 0. Executive Synthesis & Joint Decision Matrix

Running the parser congruency analysis and the 9-designer panel independently produced a sharp, decisive intersection:

| Option | Design Panel Tally | Structural / Parser Verdict | Prod Compiler Footprint | Repo Migration Cost | Joint Verdict |
| :--- | :---: | :--- | ---: | :--- | :--- |
| **(A) `Box a` / `Result Int String`** (keep ML juxtaposition + `[a]` lists) | 3 clear votes (`dtolnay`, `Hickey`, `Clayton`) + Panel fallback winner | **Cleanest mechanically** (0 lexer/reader/macro/formatter churn; retains ML paren tax & `Label ident` shape overlap) | **0 LOC** (0 files) | **0 files** | **RECOMMENDED DEFAULT** (zero risk; pairs cleanly with Wave 11a explicit-constructor `opaque type` + LSP `"typeParameter"`) |
| **(C2) `Box[a]` + `List[a]`** (retire `[a]` list sugar) | 1 clear (`@Araq`), 2nd choice for `dtolnay` | **Cleanest bracketed option** (0 lexer/reader/macro changes; removes `grammar.js` GLR conflict; 1 narrow `Label [` rule in `format.rs`) | **~250–450 LOC** (12–15 files) | **~113 files / ~2,560–2,720 sites** | **VIABLE CLEAN-BREAK ALTERNATIVE** (best choice if you want bracketed generics pre-freeze and accept `[String]` -> `List[String]`) |
| **(C1) `Box[a]` + `[a]`** (keep `[a]` list sugar) | **0/9 (unanimously rejected)** | Clean parser, severe visual stutter (`Spec[[a]]`, `Option[[II]]`, `Map[String, [String]]`) | ~250–450 LOC | ~113 files / ~2,188 sites | **REJECT** (0/9 design support) |
| **(B) `Box<a>` + `[a]`** (angle brackets) | 4 clear + 1 lean (`jonhoo`, `Syme`, `Valim`, `Matz`, `Wall`) — **explicitly conditional on parser containment** | **Structurally hostile across 6 layers** (`OP_CHARS` breaks `>>`/`>=`/`<-`/`<$`, `Reader` `after_op` joins lines ending in `>`, all 5 pre-parse splitters break, `x :: Int < y` collides, `format.rs` fails 5 ways, Tree-sitter pushes toward C `scanner.c`) | **~900–1,600+ LOC** (18–22 files) + permanent complexity tax | ~113 files / ~2,188 sites | **STRUCTURALLY VETOED** (triggers the Design Panel's explicit fallback rule) |

### Why the Two Independent Analyses Collapse to `(A)` vs. `(C2)`
1. **Why `(B) Box<a>` is vetoed despite winning the aesthetic poll**: The Multi-Tradition Design Panel explicitly conditioned its `(B)` recommendation on `(B)` remaining strictly contained inside type-expression parsing with clean spans for `kk fmt`, `kk lsp`, and Tree-sitter — stating directly that if the Congruency Analyst uncovered intractable lexer/reader/expression coupling, the recommendation falls back to `(A)`. The Congruency Analyst found **six independent front-end failures** under `(B)`, including broken `quote` splices (`Box<$t>` lexes `<$`), broken multi-line `Reader` line flushing (`f :: Option<a>\nf = ...` silently merges into one line because `>` sets `after_op = true`), five broken top-level token splitters (directly colliding with Wave 11a Option 2 or-patterns), broken inline comparisons (`x :: Int < y`), five formatter breakages, and Tree-sitter LR(1) conflict pressure toward a C `scanner.c`.
2. **Why `(C1) Box[a]` + `[a]` is dead on arrival**: Every single one of the 9 designers independently flagged `Option[[II]]`, `Spec[[a]]`, and `Map[String, [String]]` as visually misleading or complected.
3. **The real binary choice for your sign-off**:
   - **Keep `(A) Box a` (Recommended)**: Zero compiler/migration cost, preserves `[a]` list types and `[1, 2] :: [Int]` literal symmetry, fits Passerine/ML value calls (`Some x`, `map f xs`), and empirical counts show only **21 nested-paren sites** across all 26 `.kk` files (vs. 238 flat sites). Wave 11a's retirement of constructorless `opaque type` plus LSP `"typeParameter"` tokens removes the original `wrap = x -> x` dark corner cleanly.
   - **Switch to `(C2) Box[a]` + `List[a]` (Clean-Break Alternative)**: Structurally spotless (~250–450 prod LOC, zero lexer/reader/macro changes, removes a Tree-sitter GLR conflict) and eliminates every `(A)` ergonomic cliff (`Option[Int | String]` precedence firewall, `Spec[Option[a]]` vs. `Spec[(a, b)]`, comma-separated `Scope-Handle[sp, yd, ...]`, `opaque type Box[a] = | Box a`, uniform `trait Accepts[pat, val]`). Its sole price is retiring `[a]` list-type sugar (`[String]` -> `List[String]`, `[[Token-Tree]]` -> `List[List[Token-Tree]]`) and migrating ~113 repo files (~2.6k sites).

### Core Bloat Verdict (Summary of Section 3)
Your instinct about bloat is **empirically confirmed and sharply localized**:
- **Lean & healthy**: VM core (`7,934` prod LOC; `12,283` with all builtins; grew only `+1.6%` in Wave 9b), `parse/` (`7,337`), `format.rs` (`929`), `inspect/` (`-888` in Wave 9b), `host/`, `ii/`, `cli/`. Legacy migration shims total only `64` LOC across 8 sites.
- **Actual bloat hotspot**: **72.0% (`+23,276` LOC)** of Wave 9b's `+32,350` prod growth landed inside `compiler/unify/`, nearly doubling it from `24.5k` to **`47,814` prod LOC** (25.9% of the entire workspace; 3.9x the VM + builtins).
- **No standalone repo-wide Simplification Wave is needed**: Pairing a mandatory **Wave 11a Prep Hygiene commit** (`-3,364 to -4,114` prod LOC inside `compiler/unify/` + retiring **all** constructorless `opaque type` aliases *and* `opaque type T = Base where ...` contracts + deleting 64 LOC of legacy migration shims) with **Wave 11b's scheduled retirement of `8,171` LOC `regex/matcher/`** (`-4,200 to -5,700` net LOC) reclaims **`-7,564 to -9,814` prod LOC** (>80% of all actionable debt) before Wave 11a adds ~630–1,050 LOC, dropping total workspace prod LOC from `184,961` to **~175k–177k** while preserving every Wave 9b soundness and fuzz-soak guarantee.

---

## 1. Parser & Grammar Congruency Analysis

### 1.1 Exact Collision Matrix Across KikkoScript's Syntactic Surfaces

| Surface | (A) `Box a` / `Result Int String` | (B) `Box<a>` / `Result<Int, String>` | (C) `Box[a]` / `Result[Int, String]` |
| :--- | :--- | :--- | :--- |
| **Lexer `OP_CHARS` maximal munch** (`lex.rs`: `OP_CHARS`, `lex_op`) | Clean | **Severe**: `>>`, `>>>`, `>=` (`type Box<a>=`), `>->`, `>=>`, `>\|`, `>&`, `>::`, `<-` (`Box<-1>`), `<+`, `<>`, `::<` fuse into single ops | Clean (`[`/`]` are `Token::Open`/`Close(Delim::Square)`) |
| **Lexer `op_spacing_for` boundaries** (`lex.rs::op_spacing_for`) | Clean | **Collision**: `<`/`>` are not spacing boundaries (`Box<-1>` gives `-` `Tight`, breaking unary negative literal singletons) | Clean (`[`/`]` already left/right boundaries) |
| **Lexer `quote` macro splices** (`lex.rs`, `expand.rs::lower_quote_seq`) | Clean | **Broken**: `Box<$t>` lexes `<$` as `Op("<$", Tight)`; `Result<..$ts>` lexes `<..$` | Clean (`Box[$t]`, `Result[..$ts]` lex `$` and `..$` intact) |
| **Lexer `/regex/` lookbehind** (`lex.rs`) | Clean | Hazard if `<...>` ever enters expression position (`f<Int>/2`) | Clean (`]` blocks regex start) |
| **Reader `after_op` line continuation** (`read.rs::block`, `read.rs::list`) | Clean | **Critical break**: `>`/`>>` at EOL sets `after_op = true`, silently merging `f :: Option<a>\nf = ...` and `\| A Option<a>\n\| B` into one line | Clean (`]` is `Token::Close`, resets `after_op = false`) |
| **Reader balanced delims / `#_` / REPL** (`read.rs`, `session.rs::is_balanced_input`) | Clean | Unbalanced (`a < b` forbids placing `<...>` on `Delim` stack) | Clean (`Delim::Square` already balanced everywhere) |
| **5 pre-parse top-level token splitters** (`split_top_level_commas`, `parse_variant_line`, `split_arms_on_bar`, `parse_impl`, `Expander::find_*_macro_end`) | Clean | **All 5 break** on unguarded `,`, `\|`, `->`, `=>`, `where`, `<` inside `<...>` (and directly collide with Wave 11a Option 2 or-patterns) | **All 5 work free** (`TokenTree::List` encapsulates interior tokens) |
| **Inline type ascription `x :: Int < y`** (`parse/mod.rs::parse_infix_is`) | Clean (`Prec::Logic < Prec::Union`) | **Ambiguous/broken**: `<` in type mode must bind above `Prec::Union`, consuming `< y` as a type arg on `Int` | Clean (`<` stays at `Prec::Logic`) |
| **List types `[a]`** (`parse/mod.rs`, `construct/tree.rs::TypeExpr::try_from_ast`) | Clean | Clean (`Result<[Int], String>`) | Zero parser ambiguity (`Result[[Int], String]`), but visual double-bracket density unless unified to `List[a]` (C2) |
| **Prefix type reductions `[&]` / `[|]`** (`parse/mod.rs`) | Clean | Clean | Clean (`[&]` is not preceded by a `Label`) |
| **Tuples, records `{ f :: T }`, open records `{ f :: T, .. }`** | Clean | **Breaks** comma splitting in `parse_type_record_brace` & `parse_record_decl` | Clean |
| **`r has { f :: T } => ...` & trait bounds `(T a, U b) => ...`** | Clean (parens on multi-bounds) | **Breaks** `impl` `=>`/`where` scans (`parse/decls.rs::parse_impl`) | Clean; retires tuple-packed `Into (a, b)` quirk |
| **Unions `A \| B`, intersections `A & B`, `not A`, `can Eff`, `a -> b`** | High paren tax inside args (`Option (A \| B)`) | Low paren tax, but breaks `\|`/`->` splitters in ADTs & `match` | Low paren tax (`Option[A \| B]`, `Option[a -> b]`), zero splitter collision |
| **Generic `type` / `record` / `trait` / `impl` headers** (`parse/decls.rs`) | Clean (`impl Show Option a` drives Tree-sitter conflict) | Breaks `type Box<a>=` (`>=` merge) & multi-line headers (`after_op`) | Clean (`type Result[a, e] = ...`, `impl Show for Option[a]`) |
| **Patterns & `match` arms** (`parse/control.rs`) | Clean | **Breaks** `split_arms_on_bar` and `arrow_pos` on `x :: Result<a -> b, e> -> ...` | Clean (conflict-free with Wave 11a Option 2 or-patterns) |
| **Raku regexes & grammars** (`lex.rs`, `regex/parser.rs`) | Clean (isolated lexer mode) | Clean in lexer (isolated mode); visual overlap with `<rule>` / `:sym<...>` | Clean in lexer (isolated mode); `[...]` in regex is non-capturing group |
| **Formatter `format.rs` (token-only, 1,124 LOC)** | Clean (0 LOC) | **Severe (5 breakages)**: tail-op indent on `>`, spacing around `<`/`>`, `>>` splitting, multi-line indent, fuzz idempotency | **1 narrow seam**: `Label` + `[` (`Some [1, 2]` / `\| List [T]` vs. `Option[Int]`), cleanly solved in ~10–30 LOC |
| **Tree-sitter (`grammar.js`, pure JS) & VS Code** | Clean (2 existing GLR conflicts) | **LR(1) shift/reduce conflict** (`x :: Int < y`), likely needs external C `scanner.c`; no `<`/`>` auto-close | Clean LR(1), zero `scanner.c`, **eliminates** `[$.impl_declaration, $.type_primary]` GLR conflict; native `[`/`]` auto-close |

*Minor Reader note under (C)*: inside `Reader::list()`, a newline immediately followed by `->` inserts a synthetic `,` (for zero-arg thunks `[1\n-> 2]`). Multi-line function types inside `[...]` therefore keep `->` at EOL (`Box[\n Int ->\n String\n]`), matching existing `[Int ->\n String]` behavior.

### 1.2 Concrete Parlay & Reuse Opportunities (Synergies vs. Traps)

#### Angle Brackets `<...>`
- **Explicit type-arg instantiation (`parse::<Int>`) — Syntactic Trap**: `parse<Int> s` collides with `(parse < Int) > s` in expression position, forcing turbofish `::<` (which also fuses in `OP_CHARS`). KK's existing inline ascriptions `(parse s :: Option Int)` already cover this cleanly with zero new syntax.
- **Raku `<rule>` / `:sym<...>` — Superficial Overlap Only**: Dedicated isolated lexer mode (`:sym<...>` already falls back to `:sym('->')` when containing `>`); zero compositional reuse with type arguments.
- **Parameterized `grammar` / `actions` — False Synergy**: KK grammars already support Raku `($param)` rule parameters and compile to runtime records of `Regex` values, not type constructors.

#### Square Brackets `[...]`
- **Genuine Synergy 1 — Macro & Quasiquote Ergonomics**: `[...]` is already `TokenTree::List` (`prelude.kk`), so `quote do Box[$t] end` and `quote do Result[..$args] end` work with full balance checking and splicing and zero new `TokenTree` variants.
- **Genuine Synergy 2 — Uniform Parameterized Headers & Multi-Param Traits**: Unifies `type Result[a, e]`, `record Spec[a]`, `trait Into[target, source]`, `Accepts[pat, val] can e => ...`, and `where To-String[a]`, retiring the tuple-packed `Into (a, b)` workaround (`construct/tree.rs`).
- **Genuine Design Fork — Keeping `[a]` vs. Unifying to `List[a]`**: `BUILTIN_TYPE_NAMES` (`common/ty.rs`) already names `Set` (arity 1) and `Map` (arity 2); `[a]` is the lone bracket-only built-in. Keeping `[a]` creates `Option[[II]]` / `Spec[[a]]` double brackets; unifying to `List[a]` (`(C2)`) makes all containers 100% uniform (`List[a]`, `Set[a]`, `Map[k, v]`) and removes the `| List [Token-Tree]` lookalike at the cost of retiring `[a]` list-type sugar.
- **Syntactic Trap 1 — Value-Level Indexing `xs[i]` / `m[:k]`**: Collides directly with ML space-juxtaposed function application `f [x]` (`xs [0]` already means calling `xs` with a 1-element list, valid on functions, callable sets, and callable keywords). Do NOT parlay `[...]` into indexing.
- **Syntactic Trap 2 — Bare Value-Level Type Instantiation `parse[Int]`**: Same whitespace-sensitive collision with passing a 1-element list `[Int]` to `parse`. Keep value-level type disambiguation on inline `::` ascriptions.

### 1.3 Realistic Repo Migration Cost (Clean Break, Zero External Users)

| Repo Bucket | Total Files | Scope 1: `type`/`record` + Type Apps (Files / Sites) | Scope 2 Add-on: `trait`/`impl`/Bounds (Files / Sites) | Combined Scope 1 + 2 (Files / Sites) | Optional `[a]` -> `List[a]` Add-on |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Stdlib `.kk` code (`crates/kikkoscript/src/*.kk`, 6,711 LOC) | 19 | 18 / 336 | 7 / 65 | 19 / 401 | 97 sites |
| Stdlib `;;;`/`;;;;` doc comments | 19 | (incl.) / +49 | (incl.) / +12 | (incl.) / +61 | — |
| Examples `.kk` (`examples/*.kk`, 1,479 LOC) | 7 | 5 / 14 | 2 / 6 | 5 / 20 | 10 sites |
| Rust FFI Example (`examples/rust-adapter/src/lib.rs`) | 1 | 1 / 1 | 0 / 0 | 1 / 1 | 0 |
| Living Docs (`docs/*.md`, `README.md`, `TODO.md`, `ARCHITECTURE.md`) | 13 | 11 / 139 | 8 / 48 | 11 / 187 | ~60–90 sites |
| Historical Docs (`docs/{adr,audits,epics,logs,upstream}/`) | 24 | Leave untouched | Leave untouched | 0 | 0 |
| Rust Integration Tests (`crates/*/tests/**/*.rs`) | 50 | 27 / 974 | 17 / 366 | 28 / 1,340 | ~150–250 sites |
| Rust Src Unit Tests & Diagnostics (`crates/*/src/**/*.rs`) | 144 | 21 / 74 | 9 / 27 | 23 / 101 | ~40–60 sites |
| Fuzz Corpus Seeds (`fuzz/corpus/**/*`) | 166 | 20 / 60 | 11 / 17 | 26 / 77 | ~15–25 sites |
| **TOTAL REPO MIGRATION** | **~451** | **~103 files / ~1,643 sites** | **~54 files / ~541 sites** | **~113 files / ~2,188 sites** | **~370–530 extra sites** |

*(59% of integration test hits sit in a single file: `wave9_differential_oracles.rs`, ~787 hits.)*

---

## 2. Multi-Tradition Language Design Panel

### 2.1 Empirical Generic-Type Distribution Across All 26 `.kk` Files
Scanning all 671 non-comment declaration and signature lines across `prelude.kk`, 18 `std_*.kk`, and 7 `examples/*.kk`:
- **Single-argument generics** (`Option String`, `Spec a`, `Set String`, `Task-Handle f`): **133 occurrences**.
- **Multi-argument generics** (`Result a e`, `Map String String`, `Map String [String]`, `Coop-Step t e`, `Scope-Handle sp yd wt cn ns pk wk wa ck`, `Queue s r c ts tr`): **105 occurrences**.
- **List types directly nested inside generics** (`Map String [String]`, `Option [II]`, `Spec [a]`, `Result [String] Parse-Error`): **14 occurrences**.
- **True nested-parenthesis generic applications** (`Option (Map String Json)`, `Option (Option II)`, `Spec (Result a e)`, `Map Keyword (Spec v)`, `Map String (II -> Result II String)`): **21 occurrences**.
- **End-user script density** (`examples/kikko-fleet-tui.kk`, 280 lines): 3 nominal records (`[Host-Telemetry]`) and 1 top-level `::` signature; 100% of internal helpers and lambdas are inferred.

### 2.2 Real KikkoScript Side-by-Side Showcases

#### Showcase 1 — Core ADTs, `Token-Tree` & `[&]` Intersections (`prelude.kk`)
```kk
; (A) ML Juxtaposition (current)
type Option a = | Some a | None
type Result a e = | Ok a | Err e
type Token-Tree = | Block [[Token-Tree]] | List [Token-Tree] | Form [Token-Tree] | Iden String
unwrap-or :: a -> ([&] (Option a -> a) (Result a e -> a))

; (B) Angle Brackets (`[a]` preserved)
type Option<a> = | Some a | None
type Result<a, e> = | Ok a | Err e
type Token-Tree = | Block [[Token-Tree]] | List [Token-Tree] | Form [Token-Tree] | Iden String
unwrap-or :: a -> ([&] (Option<a> -> a) (Result<a, e> -> a))

; (C2) Square Brackets + `List[a]` (retiring `[a]` to eliminate `Option[[II]]` / `Spec[[a]]`)
type Option[a] = | Some a | None
type Result[a, e] = | Ok a | Err e
type Token-Tree = | Block List[List[Token-Tree]] | List List[Token-Tree] | Form List[Token-Tree] | Iden String
unwrap-or :: a -> ([&] (Option[a] -> a) (Result[a, e] -> a))
```

#### Showcase 2 — Multi-Parameter Records & Effectful Recursive ADTs (`std_concurrency.kk`)
```kk
; (A) ML Juxtaposition
record Scope-Handle sp yd wt cn ns pk wk wa ck = { ... }
type Coop-Step t e =
    | Coop-Step-Yield (Coop-Sig -> Coop-Step t e can Coop-Protocol)
    | Coop-Step-Fork (t, Coop-Fork-Res -> Coop-Step t e can Coop-Protocol)

; (B) Angle Brackets
record Scope-Handle<sp, yd, wt, cn, ns, pk, wk, wa, ck> = { ... }
type Coop-Step<t, e> =
    | Coop-Step-Yield (Coop-Sig -> Coop-Step<t, e> can Coop-Protocol)
    | Coop-Step-Fork (t, Coop-Fork-Res -> Coop-Step<t, e> can Coop-Protocol)

; (C2) Square Brackets + `List[a]`
record Scope-Handle[sp, yd, wt, cn, ns, pk, wk, wa, ck] = { ... }
type Coop-Step[t, e] =
    | Coop-Step-Yield (Coop-Sig -> Coop-Step[t, e] can Coop-Protocol)
    | Coop-Step-Fork (t, Coop-Fork-Res -> Coop-Step[t, e] can Coop-Protocol)
```

#### Showcase 3 — Consumer Signatures, Traits, `HasFields`, Unions & Nested Generics (`std_cli.kk`, `std_spec.kk`, `std_ii.kk`)
```kk
; (A) ML Juxtaposition
coll-of :: Keyword -> Spec a -> Spec [a]
as-list :: II -> Option [II]
as-object :: Json -> Option (Map String Json)
spec-result :: Spec a -> Spec e -> Spec (Result a e)
tuple2 :: Keyword -> Spec a -> Spec b -> Spec (a, b)
cfg-val :: Map Keyword (String | Int | Keyword)
fetch-host :: (To-String a, r has { host :: String, retries :: Int }) =>
    r -> Map String (Result (Option a) [String]) -> Result (Option Int) String can (Net-Read, raise :net/timeout, ..e)

; (B) Angle Brackets (`[a]` preserved)
coll-of :: Keyword -> Spec<a> -> Spec<[a]>
as-list :: II -> Option<[II]>
as-object :: Json -> Option<Map<String, Json>>
spec-result :: Spec<a> -> Spec<e> -> Spec<Result<a, e>>
tuple2 :: Keyword -> Spec<a> -> Spec<b> -> Spec<(a, b)>
cfg-val :: Map<Keyword, String | Int | Keyword>
fetch-host :: (To-String<a>, r has { host :: String, retries :: Int }) =>
    r -> Map<String, Result<Option<a>, [String]>> -> Result<Option<Int>, String> can (Net-Read, raise :net/timeout, ..e)

; (C1 — rejected 0/9 for `[[` stutter) vs. (C2 — `List[a]`)
coll-of :: Keyword -> Spec[a] -> Spec[[a]]            ; (C2): Spec[List[a]]
as-list :: II -> Option[[II]]                         ; (C2): Option[List[II]]
as-object :: Json -> Option[Map[String, Json]]
spec-result :: Spec[a] -> Spec[e] -> Spec[Result[a, e]]
tuple2 :: Keyword -> Spec[a] -> Spec[b] -> Spec[(a, b)]
cfg-val :: Map[Keyword, String | Int | Keyword]
fetch-host :: (To-String[a], r has { host :: String, retries :: Int }) =>
    r -> Map[String, Result[Option[a], List[String]]] -> Result[Option[Int], String] can (Net-Read, raise :net/timeout, ..e)
```

#### Showcase 4 — Explicit-Constructor `opaque type`, `record`, `trait` & `impl`
```kk
; (A) ML Juxtaposition
opaque type Box a = | Box a
trait Accepts pat val can e = do accepts :: pat -> val -> Bool can e end
impl To-String for Result a e where (To-String a, To-String e) do ... end

; (B) Angle Brackets
opaque type Box<a> = | Box a
trait Accepts<pat, val> can e = do accepts :: pat -> val -> Bool can e end
impl To-String for Result<a, e> where (To-String<a>, To-String<e>) do ... end

; (C2) Square Brackets + `List[a]`
opaque type Box[a] = | Box a
trait Accepts[pat, val] can e = do accepts :: pat -> val -> Bool can e end
impl To-String for Result[a, e] where (To-String[a], To-String[e]) do ... end
```

### 2.3 Summary of All 9 Designer Perspectives

| Perspective | Preference | Core Technical Argument |
| :--- | :--- | :--- |
| **Jon Gjengset (`jonhoo`)** | `(B) Box<a>` | Best cold-read clarity for Rustaceans; eliminates mental arity tables, `Spec (Option a)` vs. `Spec (a, b)` paren overloading, and `opaque type Box a = \| Box a` visual identity; KK avoids Rust's expression-level turbofish pain. |
| **David Tolnay (`dtolnay`)** | `(A) Box a` *(2nd: `(C2)`)* | `<...>` creates unbalanced `TokenTree` leaves, greedy `>>`/`>=`/`<$>` operator fusion, and macro parser complexity; `(A)` keeps zero-hack `Sugar::Form` determinism; if bracketed, only `(C2)` is structurally sound. |
| **Rich Hickey** | `(A) Box a` | `[...]` already means list values, list patterns, list types, and `[&]` reductions; adding `Box[a]` complects `[...]`, while `(C2)` breaks `[1, 2]` <-> `[Int]` symmetry; only 21/259 generic sites in KK need grouping parens. |
| **Isaac Clayton** | `(A) Box a` | Preserves Passerine functional scripting minimalism and cultural unity between `Ok (Some 42)` and `Result (Option Int) String`; concedes multi-param records (`Scope-Handle`) and effects get crowded at the extreme 5%. |
| **Andreas Rumpf (`@Araq`)** | `(C2) Box[a]` + `List[a]` | Rejects `<...>` for operator purity (`>>`, `>=`, `\|>`) and rejects `(C1)` immediately for `Spec[[a]]` / `Option[[II]]`; `(C2)` unifies every container (`List[a]`, `Set[a]`, `Map[k, v]`) cleanly over balanced `Delim::Square`. |
| **Don Syme** | `(B) Box<a>` (single syntax) | 20 years of F# show curried ML calls + `<...>` types pair naturally; KK avoids F#'s `'a` apostrophe noise and `>>` composition clashes; emphatic warning never to allow dual syntax. |
| **Larry Wall** | Conditional lean `(B) Box<a>` | Raku chose `[T]` because `<...>` was already word-quoting/hash-indexing and arrays used `@`, not `[T]`. Applying Raku's real principles (Huffman coding + silhouette separation) to KK's token budget rejects `(C1)` (`[[`) and `(C2)` (`List[...]` 5-char tax on the hottest type). |
| **José Valim** | `(B) Box<a>` | Decisive set-theoretic argument: under `(A)`, `Option Int \| String` silently parses as `(Option Int) \| String`, whereas bracketed args act as precedence firewalls (`Option<Int \| String>`, `Map<Keyword, String \| Int \| Keyword>`) matching `[Keyword \| Int \| String]`. |
| **Yukihiro Matsumoto (`Matz`)** | Mild lean `(B) Box<a>` | Respects `(A)`'s quietness on simple signatures, rejects `(C1)` (`Option[[II]]`) on POLS, and notes HM inference keeps angle brackets out of `do ... end` bodies while making records, docs, and hovers universally recognizable. |

*Key synthesis takeaway*: All four ergonomic arguments raised by `jonhoo`, `Syme`, `Valim`, `Wall`, and `Matz` (set-theoretic precedence firewall `Option[Int | String]`, `Spec[Option[a]]` vs. `Spec[(a, b)]`, `opaque type Box[a] = | Box a`, comma-separated `Scope-Handle[sp, yd, ...]`) are satisfied **equally well** by `(C2) Box[a]` + `List[a]` as by `(B) Box<a>` — without any of `(B)`'s six front-end structural breaks — at the exact tradeoff of replacing `[a]` list-type sugar with `List[a]`. Conversely, keeping `(A) Box a` avoids that `[a]` -> `List[a]` tax and every migration cost.

---

## 3. Core Bloat & Architecture Complexity Audit

### 3.1 Exact Codebase LOC Census (`603e30c`)

Measured with a comment/string/brace-aware Rust splitter verified to the single line against `wc -l` (`crates/**/*.rs` = `260,069` lines):

| Crate | Prod `.rs` | Inline `#[cfg(test)]` | External `tests/` | `.kk` Stdlib | Benches | Grand Total |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `kikkoscript-common` | 36,533 | 5,119 | 0 | 0 | 0 | 41,652 |
| `kikkoscript-derive` | 2,734 | 0 | 449 | 0 | 0 | 3,183 |
| `kikkoscript` | 129,156 | 1,546 | 57,003 | 6,711 (+203 test) | 661 | 195,280 |
| `kikkoscript-cli` | 16,538 | 5,120 | 5,210 | 0 | 0 | 26,868 |
| **Total Workspace** | **184,961** | **11,785** | **62,662** | **6,914** | **661** | **266,983** |

Major production `.rs` subsystems:
- **`compiler/unify/` (12 files)**: **`47,814` prod LOC** (**25.9%** of workspace; `34,893` core + `12,921` `hybrid/` — **3.9x** larger than the entire VM + builtins).
- `compiler/` other (15 files): `25,901` (14.0%).
- `kikkoscript-cli/src/` (19 files): `16,538` (8.9%).
- `common` core (`data`/`ty`/`lambda`/etc., 18 files): `14,883` (8.0%).
- `inspect/` (8 files): `9,417` (5.1%).
- `host/` & `host_{os,term}` (12 files): `9,043` (4.9%).
- `common/regex/` non-matcher (10 files): `8,194` (4.4%).
- **`common/regex/matcher/` (4 files — Wave 11b retirement target)**: **`8,171`** (4.4%).
- **`vm/` core + builtins** (17 files, excl. `json.rs` 1,164): **`12,283`** (`7,934` core + `4,349` builtins; 6.7%).
- `compiler/parse/` (4 files): `7,337` (4.0%); `common/unicode/`: `5,285` (incl. `2,815` static tables); `ii/`: `5,165`; `construct/`: `3,454`; `derive/`: `2,734`; `format.rs`: `929`.

### 3.2 Historical Growth Attribution (`85c14dd` -> `8703483` -> `fd9c20c` -> `1414365`)

| Window | Prod `.rs` Delta | Test `.rs` Delta | Key Production Drivers |
| :--- | ---: | ---: | :--- |
| **Wave 10 (`85c14dd`) -> Milestone 10c (`8703483`)** *(36 feature/DWIM commits)* | **+17,569** (+13.1%) | +5,301 | `common/unicode/` +4,826, `regex/` non-matcher +3,729, `compiler/` other +2,757, `unify/` +2,183 (+9.8%), `regex/matcher/` +1,661, `vm/` **-924** |
| **Milestone 10c (`8703483`) -> Wave 8b (`fd9c20c`)** | **+750** (+0.5%) | +1,676 | `inspect/` +732 (LSP/doc lockstep) |
| **Wave 8b (`fd9c20c`) -> Wave 9b (`1414365`)** *(24 audit & fuzz rounds)* | **+32,350** (+21.2%) | +20,722 | **`compiler/unify/` +23,276 (+94.9%, 72.0% of ALL prod growth)**, `regex/matcher/` +2,775 (+51.4%, Wave 11b delete), `compiler/` other +2,578, `construct/tree.rs` +1,451 (iterative `Drop`), `vm/` **+207** (+1.6%), `inspect/` **-888** (-8.6%) |

### 3.3 Concrete Bloat & Duplication Clusters Found

1. **Copy-pasted `Ty` DAG predicate walkers (`1,502 LOC` across 13 walkers -> `-1,000 to -1,200` LOC)**:
   - `traits.rs` alone contains four character-for-character identical walkers (`ty_has_var_below_idx_inner`, `ty_mentions_var_inner`, `ty_mentions_any_var_in_set_inner`, `ty_has_unbound_var_inner`, 465 LOC) differing only in the `TyVarId` predicate, plus nine more full-`Ty` walkers across `unify/mod.rs`, `hybrid/mod.rs`, `hybrid/subtype.rs`, `traits.rs`, and `infer.rs` (`open_covariant_closed_effects` grew from 60 -> 711 LOC by nesting 7 private helpers). A single `unify/walk.rs` (`Unifier::visit_ty_dag` + `visit_portable_ty`) removes ~1,000–1,200 prod LOC with zero semantic change.
2. **Constructorless `opaque type` aliases AND contracts (`3,675 LOC` shadow-rep evaluator -> `-900 to -1,300` LOC)**:
   - **Critical scope insight**: every unseal/representation-expansion branch in `decls.rs`, `hybrid/subtype.rs`, and `hybrid/narrow.rs` matches `TypeDef::Alias { .. } | TypeDef::Contract { .. }` together.
   - Retiring *only* `opaque type T = Base` while keeping constructorless `opaque type T = Base where pred` saves only `~130–200` LOC.
   - Retiring **all constructorless `opaque type` declarations** (both `opaque type T = Base` and `opaque type T = Base where pred`, requiring explicit `opaque type T = | T Base` or `opaque record R = { ... } where ...`, while keeping transparent `type T = Base [where ...]`) deletes **`~900–1,300` prod LOC** cleanly with zero breakage across `prelude.kk`, all 18 `std_*.kk`, and all 7 `examples/*.kk`.
3. **Intra-file copy-paste twins & dead parameter (`~1,850 LOC` raw -> `-850 to -900` LOC)**:
   - `unify/mod.rs`: `resolve_ty_bounded_inner` (219) and `resolve_ty_export_inner` (212) (~200 LOC saved).
   - `unify/decls.rs`: `validate_nominal_type_expr_closed` (237) and `validate_nominal_portable_type_expr_closed` (259, carrying a dead always-empty `bound_local: &mut HashSet<u32>`) (~240 LOC saved).
   - `unify/solve.rs`: `occurs_and_adjust_ty_inner` (433) and `occurs_row_in_ty_inner` (464) (~450 LOC saved).
4. **Duplicated cost & budget counters (`1,225 LOC` in `unify/` -> `-550 to -650` LOC)**:
   - Three identical string-weighted `Ty` counters (`common/ty.rs::ty_node_count_capped`, `unify/mod.rs::ty_instantiate_cost_capped`, `interface_bridge.rs::ty_export_cost_capped`), two sibling `PortableTypeExpr`/`TypeDef`/`TraitDef`/`ImplDef` cost copies (`decls.rs` 232 LOC vs. `interface_bridge.rs` 341 LOC), three verbatim `1 + s.len() / 64` helpers, and five budget-debit wrappers consolidate cleanly into `unify/cost.rs`.
5. **Legacy migration-hint error shims (`64` LOC across 8 sites -> `-64` LOC)**:
   - `True`/`False` hints (5 sites, 50 LOC: `infer.rs` x2, `infer_effects.rs`, `decls.rs` x2), backtick removal hint (`lex.rs`, 6 LOC), legacy `/` effect-row hint (`parse/mod.rs`, 4 LOC), and legacy `can {}` hint (`parse/mod.rs`, 4 LOC). All cleanly removable since KK has no external users.
6. **`common/regex/matcher/` (`8,171` prod LOC, already slated for Wave 11b retirement -> `-4,200 to -5,700` net LOC)**:
   - Eliminates `matcher/ltm.rs` (`3,102` LOC; `+2,245` in Wave 9b), `engine.rs` (`2,767`), `mod.rs` (`1,670`), `quant.rs` (`632`), 3 of the workspace's top 15 largest functions, and 12 `too_many_arguments` suppressions.

*(Frozen soundness code NOT recommended for deletion: the ~4,043 LOC local-effect escape & skolem analyzer across `decls.rs`/`traits.rs`/`mod.rs`/`solve.rs`, and the explicit-stack / iterative-`Drop` stack-safety defenses in `desugar.rs` and `construct/tree.rs`. Optional 0-LOC readability splits: move local-effect escape analysis out of 7.3k-LOC `decls.rs` into `unify/escape.rs`, and split 4.6k-LOC `expand.rs` into submodules.)*

### 3.4 Recoverable Cleanup Summary (Targeted Prep + Wave 11b vs. Separate Simplification Wave)

A standalone repo-wide Simplification Wave is **not warranted** because the VM, parser, formatter, `inspect/`, `host/`, `ii/`, and `cli/` are healthy. Folding a **Wave 11a Prep Hygiene commit** right ahead of Wave 11a features, combined with Wave 11b's scheduled cutover, captures >80% of all actionable debt:

| Cleanup Item | Wave | Est. Net Prod LOC |
| :--- | :--- | ---: |
| Delete `common/regex/matcher/` (8,171 -> ~2.5k–4.0k VM+DFA) | Wave 11b (locked) | **-4,200 to -5,700** |
| Consolidate 13 `Ty` predicate walkers into `unify/walk.rs` | Wave 11a (prep) | **-1,000 to -1,200** |
| Retire **all** constructorless `opaque type` aliases & contracts (zero migration hints) | Wave 11a | **-900 to -1,300** |
| Merge 3 intra-file `unify/` twins + remove dead `bound_local` | Wave 11a (prep) | **-850 to -900** |
| Consolidate 5 cost/budget surfaces into `unify/cost.rs` | Wave 11a (prep) | **-550 to -650** |
| Delete 8 legacy migration-hint shims (`True`/`False`, backticks, `/`, `can {}`) | Wave 11a (prep) | **-64** |
| **Total Recoverable Cleanup** | **Waves 11a + 11b** | **-7,564 to -9,814** |

---

## 4. Sign-Off Decisions Needed Before Wave 11a Coding

1. **Gate 11a-0 Generic Type Syntax**:
   - **(Recommended) Keep `(A) Box a` / `Result Int String`** (0 compiler/migration cost; preserves `[a]` lists; pairs with explicit-constructor `opaque type` + LSP `"typeParameter"`), **OR**
   - **Switch to `(C2) Box[a]` + `List[a]`** (~250–450 prod LOC + ~113 repo files; structurally spotless bracketed generics, retiring `[a]` list-type sugar).
   *(Both `(B) Box<a>` and `(C1) Box[a]` + `[a]` are recommended for rejection.)*
2. **Wave 11a `opaque type` Scope**: Confirm retiring **both** constructorless `opaque type T = Base` AND constructorless `opaque type T = Base where pred` (requiring `opaque type T = | T Base` or `opaque record R = { ... } where ...`, keeping transparent `type T = Base [where ...]`), capturing `-900 to -1,300` prod LOC with zero stdlib/example breakage and zero migration hints.
3. **Wave 11a Prep Hygiene Commit**: Confirm running the ~`-2,464 to -2,814` LOC `compiler/unify/` deduplication + legacy migration-shim deletion as the opening commit of Wave 11a (before adding Option 2 or-patterns and `TupleIndexConstraint`), rather than scheduling a separate repo-wide Simplification Wave.
