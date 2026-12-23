# Wave 11a Pass 3 Followup Panel: Full-Holm Congruency & Constructive Review

**Date**: 2026-12-22
**Reviewed Commit**: `c570de4` (surface/stdlib/docs/examples identical through final Audit Round 18 dual `PASS` at `9eef0a2`; full Wave 11a code range `bbf72ff..9eef0a2`)
**Anchor Dossier**: `docs/logs/2026-12-22-gate11a0-generic-type-syntax-dossier.md` and Gate 11a-0 Full-Holm sign-off (`TODO.md::Tier 2`)
**Scope**: Strictly read-only post-implementation review across all 19 stdlib `.kk` modules (`crates/kikkoscript/src/prelude.kk`, 18 `std_*.kk`), all 7 consumer examples (`examples/*.kk`), the standalone Rust FFI crate (`examples/rust-adapter/src/lib.rs`), living documentation (`docs/reference.md`, `docs/style-guide.md`, `docs/api.md`), Tree-sitter grammar (`editors/tree-sitter-kikkoscript/grammar.js`), formatter (`crates/kikkoscript/src/format.rs`), compiler subsystems (`parse/`, `expand.rs`, `unify/`, `exhaust.rs`, `compile.rs`), and CLI/LSP (`repl.rs`, `session.rs`, `inspect/semantic.rs`). Zero files were modified.

**Panel Roster (Reconvenes Gate 11a-0 Exact 8)**:
1. **Larry Wall** (Perl / Raku)
2. **Nils M Holm** (mLite / Scheme 9)
3. **Mark Tarver** (Shen / Qi / KLambda)
4. **John McCarthy** (Lisp)
5. **Robin Milner** (ML / LCF)
6. **Ken Iverson** (APL / J)
7. **Niklaus Wirth** (Pascal / Modula-2 / Oberon)
8. **Guy Steele** (Scheme / Common Lisp / Fortress)

---

## 1. Executive Summary & Wave 11a Congruence Verdict

**Overall Panel Verdict: CONGRUENT CORE ACHIEVED (8/8 Sign-Off on Surface Grammar Freeze, With Targeted Pre-`Edition 2026` Library/Formatter Polish Recommended)**

Wave 11a (`bbf72ff..9eef0a2`, 149 files changed across compiler, stdlib, examples, tooling, tests, and fuzz seeds) delivered a remarkably coherent surface language. Across all 26 checked-in `.kk` files, switching to `(C2) Box[a]` + `List[a]` + mandatory `impl ... for`, unifying `if` / `if-let` / `when-match` onto `do ... [else ...] end`, retiring constructorless `opaque type` aliases and contracts, replacing four hand-rolled O(N) list indexers with O(1) `list-get`, and landing deferred `.0`/`.0.1` tuple sections plus Option 2 `|` or-patterns with zero new `.kkb` bytecode opcodes validates the Gate 11a-0 Full-Holm bet.

Crucially, empirical inspection of `examples/*.kk` and `crates/kikkoscript/src/std_*.kk` confirms that **omitting `?.`, `xs.[i]`, and `parse@[T]` caused zero expressiveness collapse**. Every optional-navigation and indexing need in real KikkoScript programs is already expressible via `list-get`, `map-get`, callable `:keyword`, `|?>`, `option-or`, and inline `:: Type` ascriptions.

At the same time, reading the actual post-Wave-11a codebase surfaced **two honest architectural warnings** and **four concrete micro-incongruencies** that deserve action before `Edition 2026` freezes:

1. **Honest LOC & Complexity Accounting (`bbf72ff..9eef0a2`)**: Pass 1 (`unify/walk.rs`, `unify/cost.rs`, legacy shim deletion: `-2,884` net Rust `src/` LOC) and Pass 2a (retiring constructorless `opaque type`: `-1,423` net LOC) reclaimed **`-4,307` net LOC**, beating Gate 11a-0 estimates. `(C2)` itself cost a tiny **`+258` net LOC** and deleted two Tree-sitter GLR conflicts. However, 17 rounds of red-team DoS hardening (18-round dual `PASS` audit) on Option 2 `Pat::Or` exhaustiveness and Castagna narrowing (`6f8afc3..9eef0a2`) added **`+7,014` net LOC** in `crates/*/src/**/*.rs` (putting total Wave 11a `src/` delta at **`+7,977` net LOC** including inline unit tests; `compiler/unify/` + `compiler/exhaust.rs` sit at `51,183` lines, and `format.rs` more than doubled from `929` to `2,143` prod LOC). Wave 11b's scheduled retirement of `common/regex/matcher/` (`-4.2k..-5.7k` net LOC) remains essential to bring the workspace back below its pre-Wave-11a baseline.
2. **Zero Dogfooding Sweep of Pass 2d2 and `|?>`**: Because `(C2)` and `do ... end` were migrated across all 26 `.kk` files before Pass 2d2 landed, the checked-in stdlib and examples currently contain **zero** uses of `|` or-patterns, **zero** uses of `.0`/`.0.1` tuple sections, **zero** uses of `|?>`, and **zero** uses of `if-let`/`when-match` outside `prelude.kk` macro definitions — leaving 15 `|> option-and-then` sites and 10+ duplicated `match` arm sites untouched.
3. **Real Formatter Bug on Nested ADTs**: `crates/kikkoscript/src/format.rs::should_continuation_indent` gates `|` variant continuation indentation on `delim_stack.is_empty()` instead of `TypeMode::TypeDeclBody`, causing every `type` / `opaque type` declared inside a `mod do ... end` or function `do ... end` block (`std_concurrency.kk::Coop-Sig`, `Coop-Fork-Res`, `Task-State`, `Coop-Step`; `std_supervisor.kk::Child-Slot`) to mis-indent all variants after the first.
4. **Remaining Container Verb & Macro Asymmetries**: `List` still lacks O(1) `list-last`, `list-slice`, and `list-set` (forcing O(N) `reverse` in `std_cli.kk::get-opt` and `examples/kikko-fleet-tui.kk::run-headless-demo`, and a hand-rolled `list-set-at` in `std_supervisor.kk::list-set-at`); `std_json.kk::get-in` only accepts `List[String]` (unlike `std_ii.kk::get-in`); `prelude.kk::map-map` contradicts its docstring and duplicates `prelude.kk::update-vals`; and `prelude.kk::if-let` / `when-match` duplicate ~80 lines of token-scanning helpers because prelude macros cannot share private compile-time helpers and `prelude.kk::Token-Tree` diverges from `compiler/expand.rs::encode_spanned_tree`.

### Wave 11a Pillar Scorecard

| Wave 11a Pillar | Net Rust `src/` Delta | Grade | Empirical Evidence & Verdict |
| :--- | :---: | :---: | :--- |
| **Pass 1: `unify/` Prep Hygiene & Legacy Shim Removal** (`2879c7e`) | `-2,884` | **A** | Consolidated 19 DAG walkers into `compiler/unify/walk.rs::{visit_ty_dag, visit_portable_ty}` and 5 cost surfaces into `compiler/unify/cost.rs::ty_cost_capped`; deleted all 8 legacy migration shims cleanly. |
| **Pass 2a: Option A Explicit `opaque type` / `opaque record`** (`5eb24b1`) | `-1,423` | **A+** | Retired all constructorless `opaque type` aliases and contracts with zero migration hints; `std_concurrency.kk::{Scope-Token, Coop-Sig, Coop-Fork-Res}` read unambiguously as nominal vaults. |
| **Pass 2b: `(C2)` `Box[a]` + `List[a]` + Mandatory `impl ... for`** (`db92b1b`) | `+258` | **A+** | Best cost-to-clarity win of the entire wave. Zero lexer/reader/macro churn; retired `[$.impl_declaration, $.type_primary]` and `[$.type_record]` GLR conflicts in `editors/tree-sitter-kikkoscript/grammar.js`; eliminated `Spec[[a]]` and ML union precedence traps across `std_spec.kk`, `std_pred.kk`, `std_cli.kk`, `prelude.kk`. One minor leftover paren in `std_supervisor.kk::Child-Slot`. |
| **Pass 2c: Option I `do ... [else ...] end` (Retiring `then`)** (`3c5763e`) | `+815` | **A** | Unifies `if`, `if-let`, `when-match`, `match`, `mod`, `grammar`, `actions`, `trait`, `impl` under one `do ... end` delimiter family. Single-`end` `else if` chains in `std_fmt.kk::transfer-case` and `std_path.kk::with-ext` read cleanly. Tradeoff: swapped 2 old Tree-sitter conflicts for `[$._if_body, $.block]` and `[$.assignment, $._if_body]`, and expanded `prelude.kk::{if-let, when-match}` macro boilerplate. |
| **Pass 2d1: Full Holm Indexing (`list-get`), REPL `f :: T`, LSP `"typeParameter"`, Collision Audit** (`3fec795`) | `+1,092` | **A-** | Eliminated all 4 private O(N) list indexers across `std_cli.kk`, `std_ii.kk`, `std_json.kk`, and `std_supervisor.kk`; fixed 7 parser + 4 Tree-sitter collisions (`parse/mod.rs::{is_valid_standalone_sig_type, is_record_decl_start, is_disallowed_pub_prefix}`); buffered standalone REPL signatures via `session.rs::Session::needs_signature_continuation`; added `"typeParameter"` to `inspect/semantic.rs::SEMANTIC_TOKEN_TYPES`; typed `std_io.kk::exit`. Minor deduction for missing O(1) `list-last`/`list-slice`/`list-set` and `str-at` vs `*-get` naming seam. |
| **Pass 2d2: Deferred `.0`/`.0.1` Tuple Sections** (`6f8afc3`) | *(incl. in `+1,744`)* | **A** | `compiler/unify/traits.rs::DeferredTupleIndex` makes `.0`, `.0.1`, `.coords.1`, `.0.name` symmetrical with `.field` sections with full static bounds checking. Zero dogfooding yet in `std_par.kk::par-filter` or `std_path.kk::{dirname, basename}`. |
| **Pass 2d2 + Audit R1–R18: Option 2 Pattern `|` Or-Patterns** (`6f8afc3..9eef0a2`) | `+1,744` + `+7,014` audit | **B+** | Surface design is spotless (same-line, nested, stacked cross-line, Rust-style `(A | B) as x`, zero new `.kkb` opcodes via `compile.rs::destructure_fallible_or`, lazy `Arc`-shared `exhaust.rs::Pat::Or`). Grade tempered by the `+7.0k` hardening tail (including inline tests) in `exhaust.rs` and `hybrid/narrow.rs`, `format.rs` doubling to `2,143` prod LOC, and zero dogfooding yet in `std_*.kk` / `examples/*.kk`. |

---

## 2. Empirical Code Walkthrough (Real Post-Wave-11a Excerpts)

### 2.1 Where Wave 11a Sings

#### 1. `(C2)` Bracket Generics + `List[a]` + Set-Theoretic Precedence Firewalls (`crates/kikkoscript/src/std_spec.kk::Spec`, `std_spec.kk::spec-result`, `std_spec.kk::tuple2`)
Under ML juxtaposition `(A)`, union elements inside generic containers and tuple-argument specs fought grouping parentheses; under `(C1)`, list types stuttered as `Spec[[a]]`. Under `(C2)`, every type constructor in `std_spec.kk` has identical, self-delimiting arity and clean union precedence:

```kk
record Spec[a] = {
    name :: Keyword,
    desc :: String,
    check :: List[Keyword | Int | String] -> List[Keyword] -> a -> List[Spec-Problem],
}

matching :: Accepts[pat, a] can () => Keyword -> String -> pat -> Spec[a]
spec-option :: Spec[a] -> Spec[Option[a]]
spec-result :: Spec[a] -> Spec[e] -> Spec[Result[a, e]]
coll-of :: Keyword -> Spec[a] -> Spec[List[a]]
map-of :: Keyword -> Spec[k] -> Spec[v] -> Spec[Map[k, v]]
tuple2 :: Keyword -> Spec[a] -> Spec[b] -> Spec[(a, b)]
```

#### 2. Uniform Multi-Parameter `trait` & Mandatory `impl ... for` (`crates/kikkoscript/src/prelude.kk::Into`, `crates/kikkoscript/src/std_pred.kk::Accepts`)
Mandatory `for` plus `[T1, T2]` multi-parameter targets eliminated both the old tuple-packed `Into (a, b)` ambiguity and the Tree-sitter `[$.impl_declaration, $.type_primary]` GLR conflict:

```kk
trait Into[target, source] = do
    into :: target -> source -> target
end

impl Into for [List[(k, v)], Map[k, v]] do
    into = target source -> target ++ map-entries source
end

trait Accepts[pat, val] can e = do
    accepts :: pat -> val -> Bool can e
end

impl Accepts for [a -> Bool can e, a] can e do
    accepts = p x -> p x
end
```

#### 3. Option I `do ... [else ...] end` Block Symmetry (`crates/kikkoscript/src/std_path.kk::with-ext`, `crates/kikkoscript/src/std_cli.kk::finalize-parsed`)
Retiring `then` brought every control form (`if`, `if-let`, `when-match`, `match`, `mod`, `handle`) under one visual grammar with single-`end` `else if` chains and multi-statement branches requiring no nested `do ... end`:

```kk
suffix = if str-is-empty new-ext do
    ""
else if str-starts-with "." new-ext do
    new-ext
else
    "." ~ new-ext
end
```

And in `examples/rust-adapter/src/lib.rs::policy_engine::eval_nominal_envelope`, Rust and KikkoScript sit side by side with zero cognitive friction:

```kk
record Audit-Envelope[a] = {
    actor :: String,
    payload :: a,
}

verdict = if incoming.port == 443 and incoming.max-cpu <= 4.0 do
    Verdict-Allow "approved:${incoming.host}"
else
    Verdict-Deny (Deny-Detail { reason = "port-or-cpu", code = 403 })
end
```

#### 4. Full Holm O(1) `list-get` Congruency Across Stdlib (`crates/kikkoscript/src/std_cli.kk::get-arg`, `std_json.kk::get-index`, `std_ii.kk::get-index`, `std_supervisor.kk::supervise`)
All four private O(N) list-walking helpers vanished in Pass 2d1, leaving one pure, total, curried verb congruent with `map-get`, `bytes-get`, and `f64-get`:

```kk
; std_cli.kk::get-arg
get-arg :: Int -> Parsed-Cli -> Option[String]
get-arg = idx parsed -> list-get idx parsed.args

; std_json.kk::get-index
get-index :: Int -> Json -> Option[Json]
get-index = idx val -> match val do
    | Json-Arr xs -> list-get idx xs
    | _ -> None
end

; std_supervisor.kk::supervise
match list-get idx slots do
    | Some (Slot-Running (cur-gen, _)) if cur-gen == ev-gen -> do ... end
    | _ -> loop (slots, next-gen, tick, restart-ticks, total-restarts)
end
```

#### 5. Explicit-Constructor `opaque type` & Combined Wave 11a Idioms (`crates/kikkoscript/src/std_concurrency.kk::Scope-Token`, `fuzz/corpus/fuzz_typecheck/21_wave11a_c2_do_end_or_patterns_tuple_idx.kk`)
With constructorless opaque aliases retired, capability sealing reads as an explicit nominal constructor (`opaque type Scope-Token = | Scope-Token (Int -> () can ())`), and the combined Wave 11a fuzz seed demonstrates how cleanly `(C2)`, `do ... else ... end`, `.0`/`.0.1`/`.coords.1`, and `|` or-patterns compose together:

```kk
tok-kind = t -> match t do
    | Tok-Plus
    | Tok-Minus -> :additive
    | Tok-Num _ -> :num
end

flag-ok = xs -> match xs do
    | ["-h" | "--help", ..] -> true
    | _ -> false
end

branch = if flag-ok ["--help", "x"] do
    (pairs |> map .0, nested |> map .0.1, pts |> map .coords.1)
else
    ([], [], [])
end
```

---

### 2.2 Genuine Remaining Rough Edges & Micro-Incongruencies Found in Real Files

#### Rough Edge 1: Formatter Dedent Bug on Nested ADTs (`crates/kikkoscript/src/format.rs::should_continuation_indent`)
In `crates/kikkoscript/src/std_concurrency.kk::{Coop-Sig, Coop-Fork-Res, Task-State, Coop-Step}` and `crates/kikkoscript/src/std_supervisor.kk::Child-Slot`, every `type` or `opaque type` declared inside an indented `mod do ... end` or function `do ... end` block loses its 4-space continuation indent after the first `|` arm:

```kk
; Verbatim from crates/kikkoscript/src/std_concurrency.kk::Coop-Sig
        opaque type Coop-Sig =
            | Coop-Continue
        | Coop-Abort
        | Coop-Foreign

; Verbatim from crates/kikkoscript/src/std_supervisor.kk::Child-Slot
        type Child-Slot[h, a] =
            | Slot-Running (Int, h)
        | Slot-Finished (Child-Outcome[a])
```

Root cause directly verified in `crates/kikkoscript/src/format.rs::should_continuation_indent`: the leading-`|` continuation branch checks `delim_stack.is_empty()` instead of `type_mode == TypeMode::TypeDeclBody`. Also note the leftover pre-`(C2)` grouping parens in `| Slot-Finished (Child-Outcome[a])` (under `(C2)`, `| Slot-Finished Child-Outcome[a]` requires no parens) and a minor binary-`~` continuation dedent in `crates/kikkoscript/src/std_spec.kk::explain-str`.

#### Rough Edge 2: Zero Dogfooding of Pass 2d2 (`.0`/`.1`, `|` Or-Patterns) and `|?>` Across All 26 `.kk` Files
Scanning every `.kk` file in `crates/kikkoscript/src/` and `examples/` finds **0** uses of `.0`/`.1` sections, **0** uses of `|` or-patterns, **0** uses of `|?>`, and **0** uses of `if-let`/`when-match`. Real verbatim sites waiting for cleanup include:

```kk
; crates/kikkoscript/src/std_par.kk::par-filter
zip xs flags
    |> filter (pair -> match pair do | (_, keep) -> keep end)
    |> map (pair -> match pair do | (item, _) -> item end)
; With Wave 11a tuple sections: `zip xs flags |> filter .1 |> map .0`

; examples/kikko-fleet-tui.kk::run-fleet-tui-with-queue
| Ev-Key Key-Down -> Some (Tui-Model { ..model, selected = min max-idx (model.selected + 1) })
| Ev-Key (Key-Char "j") -> Some (Tui-Model { ..model, selected = min max-idx (model.selected + 1) })
| Ev-Key Key-Up -> Some (Tui-Model { ..model, selected = max 0 (model.selected - 1) })
| Ev-Key (Key-Char "k") -> Some (Tui-Model { ..model, selected = max 0 (model.selected - 1) })
...
| Ev-Key (Key-Char "q") -> None
| Ev-Key Key-Esc -> None
| Ev-Eof -> None

; crates/kikkoscript/src/std_cli.kk::parse-with-path
| ["-h", .._] -> Cli-Help (format-help spec)
| ["--help", .._] -> Cli-Help (format-help spec)

; examples/kikko-nixos-policy.kk::decode-host (repeated 7 times; 5 more in examples/kk-linter.kk::parse-lint-config)
name = get-kw :kikko/name node |> option-and-then as-string |> option-or ""
tier = get-kw :kikko/tier node |> option-and-then as-keyword |> option-or :tier/invalid
; With existing `|?>`: `name = get-kw :kikko/name node |?> as-string |> option-or ""`
```

Similar uncollapsed arm duplicates appear in `crates/kikkoscript/src/std_supervisor.kk::should-restart`, `crates/kikkoscript/src/std_path.kk::collapse-segments`, `crates/kikkoscript/src/std_stream.kk::{unreduced, sink-both}`, `crates/kikkoscript/src/std_term.kk::with-mock-term`, and `crates/kikkoscript/src/prelude.kk::unwrap-or`.

#### Rough Edge 3: Container Lookup, Slicing, Update, and `get-in` Asymmetries
Comparing `crates/kikkoscript/src/compiler/unify/builtins_ty.rs::Unifier::infer_builtin` with `prelude.kk` and `std_*.kk` reveals a genuine verb-table irregularity:

| Container | Total Lookup | Raising Lookup | Last | Length | Slice | Update at Key/Idx | Nested `get-in` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `List[a]` | `list-get` (O(1)) | `nth`, `first`, `rest` | *missing* (forces O(N) `reverse`) | `count` / `list-len` | *missing* (forces `drop`+`take`) | *missing* (hand-rolled in `std_supervisor.kk::list-set-at`) | *none* |
| `Map[k, v]` | `map-get`, `:kw` | *none* (`map-get-or`) | n/a | `map-count` | n/a | `map-assoc`, `map-dissoc`, `map-update` | `get-in` (`Map` only) |
| `Set[a]` | `set-has`, callable set | n/a | n/a | `set-count` | n/a | `set-conj`, `set-disj` | n/a |
| `String` | `str-at` (not `str-get`) | `str-byte-slice` | *missing* | `str-len` / `str-byte-len` / `str-scalar-len` | `str-slice` / `str-scalar-slice` / `str-byte-slice-opt` | immutable | n/a |
| `Bytes` | `bytes-get` (O(1)) | *none* | *missing* | `bytes-len` | `bytes-slice` | `bytes-set` (raising), `bytes-push` | n/a |
| `F64Array` | `f64-get` (O(1)) | *none* | *missing* | `f64-len` | `f64-slice` | `f64-set` (raising), `f64-push` | n/a |
| `Json` | `get-field`, `get-index` | *none* | *none* | *none* | *none* | *none* | `get-in :: List[String]` (objects only) |
| `II` | `get-key`, `get-kw`, `get-field`, `get-index` | *none* | *none* | *none* | *none* | *none* | `get-in :: List[II]` (maps, records, lists) |

Two concrete real-file consequences observed directly in the repo:
- Both `crates/kikkoscript/src/std_cli.kk::get-opt` and `examples/kikko-fleet-tui.kk::run-headless-demo` reverse an entire list in O(N) (`match reverse frames do | [f, .._] -> f | [] -> "" end`) solely to read its last element, even though `List` supports O(1) `list-get (count xs - 1) xs`.
- `crates/kikkoscript/src/std_supervisor.kk::list-set-at` hand-rolls an O(N) list element replacement using `[val] ++ acc` (allocating a 1-element list per step instead of `[val, ..acc]`) because `prelude.kk` offers neither `list-set` nor `list-update`.

#### Rough Edge 4: Macro Boilerplate Duplication & `Token-Tree` Representation Split
`crates/kikkoscript/src/prelude.kk::if-let` and `crates/kikkoscript/src/prelude.kk::when-match` duplicate ~80 lines of verbatim token-tree helpers (`is-eq`, `split-eq`, `split-last`, `is-dot`, `has-top-else`, `split-line-else`, `split-else-lines`), and `prelude.kk::when-pipe` / `some-pipe` duplicate `split-last` / `split-bars`. Worse, `prelude.kk::Token-Tree` declares four operator variants (`Op`, `Op-Prefix`, `Op-Tight`, `Op-Postfix`), yet `crates/kikkoscript/src/compiler/expand.rs::encode_spanned_tree` passes `{ item = Op s, span, spacing }` records to macro closures and never constructs `Op-Prefix`/`Op-Tight`/`Op-Postfix` on input — forcing `prelude.kk::if-let` to write four defensive `match` arms (`| Op "=" -> true | Op-Tight "=" -> true | Op-Prefix "=" -> true | Op-Postfix "=" -> true`) that could not be factored into a shared helper.

#### Rough Edge 5: Minor Stale Code & Documentation Artifacts
- **Actual bug/duplication in `crates/kikkoscript/src/prelude.kk::map-map`**: Its docstring states `Maps transform key value over every value in coll, preserving keys`, yet its body is `map-from (map ((key, value) -> (key, transform value)) (map-entries coll))` — passing only `value`, making it character-for-character identical to `crates/kikkoscript/src/prelude.kk::update-vals`.
- **Stale row-variable syntax in docstrings**: `crates/kikkoscript/src/std_ord.kk::make-ops`, `crates/kikkoscript/src/std_stream.kk::collect-queue`, and `docs/api.md` still document open records with retired `{ field :: T | r }` row syntax instead of `r has { field :: T }` or `{ field :: T, .. }`.
- **Redundant wording after `[a]` -> `List[a]`**: `crates/kikkoscript/src/std_json.kk::as-array`, `std_ii.kk::as-list`, and `std_stream.kk::into-list` read ``Extracts a `List[Json]` list`` / ``into a `List[a]` list``.
- **Alias bloat in older lazy modules**: `crates/kikkoscript/src/std_path.kk` exports 11 paired duplicates (`is-abs`/`path-is-abs` through `relative`/`path-relative`), and `crates/kikkoscript/src/std_grammar.kk` exports 11 paired `grammar-*` / short aliases, contradicting `docs/style-guide.md::Section 3`'s single-canonical-vocabulary principle.

---

## 3. Individual Reviews From All 8 Panelists

### 3.1 Larry Wall (Perl / Raku)

**(a) Wave 11a Congruency Assessment**
I went into Gate 11a-0 worrying about the Huffman tax of replacing `[a]` with `List[a]`. Reading the actual post-Wave-11a stdlib and examples changed my mind. Look at `crates/kikkoscript/src/std_spec.kk::Spec` (`List[Keyword | Int | String]`) and `crates/kikkoscript/src/std_cli.kk::Parsed-Cli` (`Map[String, List[String]]`): five characters for `List[` buys clean visual separation from value-space list literals `[1, 2, 3]` and from Raku non-capturing groups `[ ... ]` inside `grammar` blocks (`examples/kikko-nixos-policy.kk::Firewall-Grammar`, `examples/streaming-csv-etl.kk::Csv-Row-Grammar`). Even better, because Hindley-Milner infers 95% of local bindings (`examples/kikko-fleet-tui.kk` has only one top-level `::` signature across its entire TUI loop), the Huffman weight of `List[a]` lands exclusively on public contracts and records where explicitness helps the reader.

Option I `do ... [else ...] end` is a quiet triumph of rhythmic phrasing — `else if` chains in `crates/kikkoscript/src/std_fmt.kk::transfer-case` and `crates/kikkoscript/src/std_path.kk::with-ext` flow like prose instead of fighting an extra `then` noise-word. And omitting `?.`, `xs.[i]`, and `parse@[T]` held up completely under real workloads: the language already has `|?>`, `some-pipe`, callable `:keywords`, and inline `:: Type` ascriptions. What surprised me is the waterbed effect in the *corpus*: `examples/kikko-nixos-policy.kk::decode-host`, `examples/kk-linter.kk::parse-lint-config`, and `examples/rust-adapter/src/lib.rs` still write `|> option-and-then as-string |> option-or ""` fifteen times instead of `|?> as-string`, and `examples/kikko-fleet-tui.kk::run-fleet-tui-with-queue` still repeats identical `match` bodies for `Key-Down`/`"j"`, `Key-Up`/`"k"`, and `"q"`/`Key-Esc`/`Ev-Eof` instead of using Wave 11a's `|` or-patterns. A language's idioms only become Huffman-compressed when its own reference code speaks them.

**(b) Single Highest-Leverage Constructive Improvement**
Run a **Pre-`Edition 2026` Idiomatic Corpus Sweep + Union-Powered `std.json.get-in`**. First, rewrite the stdlib and examples to actually dogfood `|?>`, `.0`/`.1` (`std_par.kk::par-filter`), `|` or-patterns (`std_cli.kk::parse-with-path`, `kikko-fleet-tui.kk::run-fleet-tui-with-queue`, `std_supervisor.kk::should-restart`, `std_path.kk::collapse-segments`), and typed `actions` (`kikko-nixos-policy.kk::parse-firewall-rule`). Second, upgrade `crates/kikkoscript/src/std_json.kk::get-in` from `List[String] -> Json -> Option[Json]` to `List[String | Int] -> Json -> Option[Json]`, letting JSON navigation step across both objects and arrays (`get-in ["hosts", 0, "port"] doc |?> as-int`) using KikkoScript's existing Hybrid B union types rather than inventing `?.` or `.[i]` punctuation.

---

### 3.2 Nils M Holm (mLite / Scheme 9)

**(a) Wave 11a Congruency Assessment**
This is the first time KikkoScript's surface reads like one language rather than three languages sharing a lexer. Retiring `then` (`Pass 2c`), retiring constructorless `opaque type` aliases (`Pass 2a`, removing `-1,423` lines of shadow-representation machinery), requiring `for` on every `impl`, and replacing four private linear-time list indexers with O(1) `list-get` (`Pass 2d1`) all follow the same discipline: one orthogonal mechanism per concept, zero hidden coercions, zero punctuation illusions.

Omitting `?.`, `xs.[i]`, and `parse@[T]` was vindicated completely. Look at `crates/kikkoscript/src/std_cli.kk::get-arg`, `crates/kikkoscript/src/std_json.kk::get-index`, and `crates/kikkoscript/src/std_supervisor.kk::supervise`: `list-get idx xs` composes with `|>`, `|?>`, and `match` under the single pipeline law `x |> f === f x` without introducing a second evaluation order or a whitespace-sensitive bracket operator. My one serious reservation is on the compiler side: Pass 2d2 plus Audit Rounds 1–17 added over seven thousand lines to `crates/kikkoscript/src/compiler/exhaust.rs` and `crates/kikkoscript/src/compiler/unify/hybrid/narrow.rs` to defend `Pat::Or` against exponential blowup, and `crates/kikkoscript/src/format.rs` doubled to `2,143` production lines. Surface minimalism only stays honest when implementation minimalism keeps pace.

**(b) Single Highest-Leverage Constructive Improvement**
**Finish the Single-Canonical-Verb Law Before Freezing `Edition 2026`.** Specifically, close the four small gaps left in the standard library without adding a single grammar rule:
1. Add O(1) total `list-last :: List[a] -> Option[a]` and O(1) `list-slice :: Int -> Int -> List[a] -> List[a]` plus FBIP `list-set :: Int -> a -> List[a] -> Option[List[a]]` (or raising/total pair matching `list-get`), immediately eliminating the O(N) `reverse` hacks in `std_cli.kk::get-opt` and `examples/kikko-fleet-tui.kk::run-headless-demo` and the hand-rolled `std_supervisor.kk::list-set-at`.
2. Resolve the broken `crates/kikkoscript/src/prelude.kk::map-map` function — either delete it (since `update-vals` already owns value-only mapping) or fix it to pass `(key, value)` as its docstring claims.
3. Prune redundant double-exported aliases before `v1.0` freezes them forever: `std_path.kk`'s 11 `path-*` twin exports (`path-join` alongside `join`), `std_grammar.kk`'s 11 `grammar-*` twin exports inside `std.grammar`, and `prelude.kk::map-select-keys` / `str-grapheme-len` / `str-grapheme-slice` backward-compatibility shims (KikkoScript has zero external users today).

---

### 3.3 Mark Tarver (Shen / Qi / KLambda)

**(a) Wave 11a Congruency Assessment**
From a sequent-calculus and type-discipline perspective, Wave 11a succeeded where it mattered most. `(C2)` makes every type expression a clean, unambiguous tree (`Map[String, Result[Option[a], List[String]]]`) without parenthesis guesswork, and keeping inline `expr :: Type` ascriptions (`examples/config-transformer.kk::build-service`, `examples/kikko-privacy-policy.kk::build-travel-policy`) removes any excuse for turbofish `parse@[T]` syntax. Retiring constructorless `opaque type` aliases was equally vital: an abstract type ought to have an explicit introduction/elimination boundary (`opaque type Scope-Token = | Scope-Token (Int -> () can ())` in `std_concurrency.kk::Scope-Token`), not a magical compiler-only transparency toggle.

However, inspecting the actual code revealed one glaring formal dishonesty right at the top of the prelude: **`crates/kikkoscript/src/prelude.kk::Token-Tree` does not describe the actual data structure passed to compile-time macros.** `prelude.kk::Token-Tree` claims `Block List[List[Token-Tree]]` and four distinct operator constructors (`Op`, `Op-Prefix`, `Op-Tight`, `Op-Postfix`), whereas `crates/kikkoscript/src/compiler/expand.rs::encode_spanned_tree` wraps every node in an undeclared structural record `{ item, span }` (plus `spacing` on `Op`) and never constructs `Op-Prefix`/`Op-Tight`/`Op-Postfix`. That is why `prelude.kk::if-let` has to inspect `tok.item` and defensively match four operator tags. In Shen, the data representation of syntax and its type declaration must agree to the letter.

**(b) Single Highest-Leverage Constructive Improvement**
**Align `Token-Tree` With `encode_spanned_tree` via an Explicit `Spanned-Token` Nominal Record (Tier 1), and Keep Typed Sequent Effects (`effect Name :: Arg -> Ret / Never`) Ready for `v1.1` (Tier 2).** Before `Edition 2026` freezes `prelude.kk::Token-Tree`, either expose an explicit `record Spanned-Token = { item :: Token-Tree, span :: Int }` (and `Op-Spacing` ADT or exact `Op`/`Op-Prefix`/`Op-Tight`/`Op-Postfix` encoding in `expand.rs::encode_spanned_tree` so macro input and macro output use the exact same ADT constructors) so macro authors can write total, typed, statically checked token-tree functions. Second, look at `crates/kikkoscript/src/std_spec.kk::fmt-path-seg`: it currently writes `| k if is-keyword k` instead of typed pattern dispatch `| k :: Keyword -> ...` — verify and document typed-pattern narrowing on unions (`Keyword | Int | String`) alongside `std.spec` + `std.ii`/`std.json` bidirectional codecs as a pure library layer.

---

### 3.4 John McCarthy (Lisp)

**(a) Wave 11a Congruency Assessment**
Homoiconicity requires uniform, balanced forms where macros can manipulate code without knowing ad-hoc syntactic quirks. On that test, Wave 11a was a genuine victory for Lisp principles inside an ML clothing. `(C2)` kept `[...]` strictly balanced as `TokenTree::List`, meaning `quote do Result[..$args] end` works with zero new `TokenTree` variants and zero reader hacks. Unifying `if`, `if-let`, and `when-match` onto `do ... [else ...] end` (`Pass 2c`) removed the asymmetric `then` separator so every block-bearing form in the language — special form or user macro — shares one balanced `Block` delimiter (`do ... end`). And keeping `?.`, `xs.[i]`, and `parse@[T]` out of the core preserved the tiny set of special forms and clean reader grammar.

Yet looking directly at `crates/kikkoscript/src/prelude.kk::{if-let, when-match, when-pipe, some-pipe}` shows an unmistakable Lisp pain point: **four prelude macros consume 358 lines of code**, with `if-let` and `when-match` copying ~80 lines of identical recursive list-splitting functions (`is-eq`, `split-eq`, `split-last`, `is-dot`, `has-top-else`, `split-line-else`, `split-else-lines`) verbatim inside their own bodies, and `when-pipe` and `some-pipe` copying `split-last` and `split-bars`. Meanwhile `crates/kikkoscript/src/std_os.kk::cmd` writes yet another `split-commas` scanner. Why? Because `compiler/expand.rs` already supports private `<name>#mh` helper routing for module macros (`docs/reference.md::Section 9`), yet `prelude.kk`'s top-level macros do not share a small private token-tree helper library (and cannot yet import `prelude.kk` list functions like `map`/`filter`/`find` at macro-compile time).

**(b) Single Highest-Leverage Constructive Improvement**
**Refactor `prelude.kk` Macros Over Shared Private Compile-Time Token-Tree Helpers (and Optional Pure `macro-helpers` Surface).** Without changing the macro syntax or `.kkb` format at all, extract the shared token-tree splitting primitives (`__tt-is-op`, `__tt-split-on`, `__tt-split-last`, `__tt-split-else-block`, `__tt-split-bars`) as private module/prelude macro helpers (leveraging the existing `<name>#mh` mechanism in `compiler/expand.rs`) and apply Wave 11a's `|` or-patterns inside them. That cuts ~220 lines of duplicated macro code out of `prelude.kk`, dogfoods KikkoScript's own hygienic private-helper mechanism in its most visible file, and lays the exact foundation needed post-`v1.0` if user macros ever want a composable `std.macro` token-tree toolkit.

---

### 3.5 Robin Milner (ML / LCF)

**(a) Wave 11a Congruency Assessment**
In ML, the measure of a surface change is whether it strengthens parametricity, exhaustiveness, and principal-type clarity without destabilizing the typechecker's formal core. `(C2)` passes with distinction: `Spec[Option[a]]`, `Result[a, e]`, `Accepts[pat, val] can e`, and `impl To-String for Result[a, e] where (To-String[a], To-String[e])` make type-constructor application syntactically disjoint from value juxtaposition, removing the ambiguity between `Label arg` in values and `Label arg` in types, while LSP `"typeParameter"` tokens (`crates/kikkoscript/src/inspect/semantic.rs::SEMANTIC_TOKEN_TYPES`) make universally quantified variables immediately legible. Deferred `DeferredTupleIndex` (`crates/kikkoscript/src/compiler/unify/traits.rs::DeferredTupleIndex`) is equally disciplined: it mirrors `HasFields` constraints cleanly, generalizes safely, and rejects unresolved polymorphic tuple indices and out-of-bounds indices statically rather than falling back to runtime crashes.

Option 2 pattern `|` or-patterns (`Pass 2d2`) also respect ML discipline at the surface: identical binder sets across alternatives, Hybrid B union joining only when annotated or legitimately joined, lazy Maranget exhaustiveness (`crates/kikkoscript/src/compiler/exhaust.rs::Pat::Or`), and zero `.kkb` bytecode churn. **My chief warning is structural:** look at `git diff --stat 6f8afc3..9eef0a2`. Securing the interaction between `Pat::Or`, Castagna negation/intersection narrowing (`hybrid/narrow.rs`), `FieldRow` untagged record unions, and DoS metering took **17 remediation rounds (18-round dual `PASS`) and `+7,014` lines of Rust in `crates/*/src/**/*.rs` (including inline unit tests)**. `compiler/unify/` plus `compiler/exhaust.rs` now totals `51,183` lines — four times the entire bytecode VM. Hybrid B is sound and tested, but its interaction surface is saturated.

**(b) Single Highest-Leverage Constructive Improvement**
**Freeze the Type-System Surface at `9eef0a2` and Establish a Static Complexity Budget & Core Calculus Audit Gate.** Add zero further type-system or pattern-narrowing features before `v1.0` (keep `effect Name :: Arg -> Ret / Never`, rank-2 scoped effects, and general typed patterns cleanly in `v1.1+`). Instead, add a concrete pre-`v1.0` discipline: (1) consolidate the remaining duplicated `unify/`/`exhaust.rs` traversal helpers surfaced across Audit Rounds 1–17 into `unify/walk.rs` and `unify/cost.rs`, (2) verify that every public `std_*.kk` export has an explicit compiler-checked standalone `::` signature (currently `std_supervisor.kk::{child-spec, supervise, supervise-strict}`, `std_stream.kk`, `std_grammar.kk`, `std_map.kk`, and `std_concurrency.kk` leave most exports unannotated, whereas `std_cli.kk`, `std_json.kk`, `std_ii.kk`, `std_spec.kk`, `std_path.kk`, `std_term.kk`, `std_fmt.kk`, `std_io.kk`, `std_net.kk`, and `std_par.kk` annotate them), and (3) begin distilling the frozen Hybrid B judgment rules into the post-`v1.0` formal core specification.

---

### 3.6 Ken Iverson (APL / J)

**(a) Wave 11a Congruency Assessment**
Notation is a tool of thought when identical concepts wear identical shapes across every rank and container. Wave 11a made two major strides toward that ideal:
1. Replacing `[a]` with `List[a]` brought all three built-in collection type constructors into one uniform algebraic notation: `List[a]`, `Set[a]`, `Map[k, v]` (alongside `Option[a]`, `Result[a, e]`, `Spec[a]`).
2. Replacing ad-hoc list-walking loops in `std_cli.kk`, `std_json.kk`, `std_ii.kk`, and `std_supervisor.kk` with O(1) `list-get` aligned scalar lookup across `list-get`, `map-get`, `bytes-get`, and `f64-get` — all curried key-first, container-last, returning `Option[elem]`. Similarly, `.0`/`.0.1`/`.coords.1`/`.0.name` unified fixed-rank product projection across tuples and records under one postfix/prefix dot calculus.

Omitting `xs.[i]` and `?.` was the right decision: special indexing punctuation would have created a privileged syntactic shortcut for one container rank while leaving `Map`, `Set`, `Bytes`, `F64Array`, `Json`, and `II` behind. Yet the remaining **verb table** in `crates/kikkoscript/src/compiler/unify/builtins_ty.rs::Unifier::infer_builtin` and `prelude.kk` is still ragged at the edges:
- `str-at` breaks the `*-get` pattern (`list-get`, `map-get`, `bytes-get`, `f64-get`).
- `Bytes` and `F64Array` both provide O(1) `*-slice` and `*-set`, whereas `List` (whose runtime representation `ListSlice` is literally an O(1) slice) lacks `list-slice`, `list-set`, `list-update`, `list-last`, and `list-get-or` (forcing `std_cli.kk::get-opt` and `examples/kikko-fleet-tui.kk::run-headless-demo` into O(N) `reverse`, and `std_supervisor.kk::list-set-at` into a private recursive loop).
- `count` works only on `List`, while `Map` uses `map-count`, `Set` uses `set-count`, and `String`/`Bytes`/`F64Array` use `*-len`.
- `get-in` means three different things across `prelude.kk::get-in` (`Map` only), `std_json.kk::get-in` (`List[String]` object-only), and `std_ii.kk::get-in` (`List[II]` heterogeneous map/record/list).

**(b) Single Highest-Leverage Constructive Improvement**
**Complete the Orthogonal Container Verb Matrix (Zero New Syntax).** Expose the missing O(1) / FBIP `List` primitives (`list-last :: List[a] -> Option[a]`, `list-slice :: Int -> Int -> List[a] -> List[a]` backed directly by `ListSlice`, `list-set :: Int -> a -> List[a] -> Option[List[a]]`, `list-update :: Int -> (a -> a) -> List[a] -> Option[List[a]]`, `list-get-or :: Int -> a -> List[a] -> a`), unify `std.json.get-in` to `List[String | Int] -> Json -> Option[Json]` so object+array path indexing matches `std.ii.get-in`, and document the exact `*-get` / `*-len` / `*-slice` / `*-set` table in `docs/api.md` (with an explicit rationale for grapheme-indexed `str-at` vs byte-indexed `bytes-get`).

---

### 3.7 Niklaus Wirth (Pascal / Modula-2 / Oberon)

**(a) Wave 11a Congruency Assessment**
I judged Gate 11a-0 on two criteria: grammar regularity and fighting core bloat. On surface grammar regularity, Wave 11a is admirable. Replacing `if ... then ... else ... end` with `if ... do ... [else ...] end` achieves true Modula-2 block-delimiter symmetry across `if`, `if-let`, `when-match`, `match`, `mod`, `trait`, `impl`, `grammar`, and `actions`. Adopting `(C2)` eliminated a Tree-sitter GLR conflict without adding a single lexer state or C `scanner.c`. Retiring constructorless `opaque type` aliases deleted `1,423` lines of unnecessary complexity and made encapsulation explicit and visible on the page. Omitting `?.`, `xs.[i]`, and `parse@[T]` kept the grammar small and predictable.

Now I must deliver the unvarnished engineering critique. **Core bloat crept back through the side door in two subsystems during Wave 11a:**
1. **`crates/kikkoscript/src/format.rs` grew from `929` to `2,143` production lines (`2.3x`)** — and despite all 2,143 lines of token-only state-machine heuristics (`TypeMode`, `ScanCaches`, `scan_match_arm_bar_line`), it *still* mis-indents nested ADT declarations (`std_concurrency.kk::Coop-Sig`, `std_supervisor.kk::Child-Slot`) because `should_continuation_indent` tested `delim_stack.is_empty()` instead of `TypeMode::TypeDeclBody`, and mis-indents binary `~` continuations (`std_spec.kk::explain-str`). Trying to format a rich language from a flat token stream without the reader's `TokenTree` structure is a textbook wrong abstraction.
2. **Audit Rounds 1–17 added `+7,014` lines (including inline unit tests)**, pushing `compiler/unify/` + `compiler/exhaust.rs` to `51,183` lines. Pass 1 and Pass 2a proved you know how to simplify ruthlessly (`-4,307` LOC); that same surgical discipline must hold for `format.rs` and the Wave 11b `common/regex/matcher/` deletion (`-4.2k..-5.7k` net LOC).

**(b) Single Highest-Leverage Constructive Improvement**
**Fix `format.rs::should_continuation_indent` Immediately (5-Line Bugfix), Then Plan a `TokenTree`-Guided Formatter Simplification + Hard Core-Size Budget.** In the immediate pre-`Edition 2026` window, repair `format.rs::should_continuation_indent` so `TypeMode::TypeDeclBody` indents `|` variant lines inside `mod do ... end` and function `do ... end` blocks identically to top-level ADTs (and re-run `kk fmt` on `std_concurrency.kk` and `std_supervisor.kk`, removing the redundant parens on `Slot-Finished Child-Outcome[a]`). Post-Wave-11b, replace `format.rs`'s flat-token heuristic lookaheads with a structural formatter walking `Reader`'s already-balanced `TokenTree` + trivia spans, targeting `< 1,200` production lines while preserving comment/discard fidelity and idempotency fuzzing.

---

### 3.8 Guy Steele (Scheme / Common Lisp / Fortress / Growing a Language)

**(a) Wave 11a Congruency Assessment**
My thesis in *Growing a Language* is simple: design a small, uniform core with clean extension points, and reserve syntactic namespaces carefully so libraries — not one-off core operators — carry future growth. Measured against that yardstick, Wave 11a is exemplary.

Consider how three seemingly unrelated pieces now lock together into a single uniform growth engine:
- `(C2)` gives multi-parameter traits and implementations one clean shape: `trait Into[target, source]`, `impl Into for [List[(k, v)], Map[k, v]]` (`prelude.kk::Into`); `trait Accepts[pat, val] can e`, `impl Accepts for [Spec[a], a]` (`std_pred.kk::Accepts`, `std_spec.kk`).
- `trait Arith[a]` (`prelude.kk::Arith`) lets real consumer programs (`examples/kikko-nixos-policy.kk::Quota`, `examples/streaming-csv-etl.kk::Ledger-Totals`, `examples/kk-linter.kk::Lint-Stats`) plug domain records directly into `sum`, `product`, and `std.stream.to-sum` with zero special syntax.
- Omitting `?.`, `xs.[i]`, and `parse@[T]` preserved three prime syntactic slots untouched instead of burning them on narrow special cases before the language has an external package ecosystem. Even `std_ord.kk::make-ops` demonstrates growing abstraction via first-class `mod` functors rather than extra syntax.

Where the growth story is still slightly unfinished is **collection access and cardinality polymorphism**. Right now, `prelude.kk` has polymorphic `trait Arith[a]`, `trait To-String[a]`, `trait Into[target, source]`, and `std.pred` has `trait Accepts[pat, val] can e`, yet every lookup (`list-get`, `map-get`, `bytes-get`, `f64-get`, `str-at`, `std.json.get-field`, `std.ii.get-key`) and cardinality query (`count`, `map-count`, `set-count`, `str-len`, `bytes-len`, `f64-len`) remains monomorphic per type.

**(b) Single Highest-Leverage Constructive Improvement**
**Grow Uniform Collection Access Through Explicit Library Protocols (`trait Lookup[coll, key, val]` / `trait Len[coll]` Evaluated Post-`v1.0`, Plus Zero-Syntax Optional-Chaining Idioms Pre-`v1.0`).** Do not touch the core syntax or add `?.` / `xs.[i]` ever. Pre-`Edition 2026`, keep monomorphic O(1) primitives (`list-get`, `map-get`, `bytes-get`, `f64-get`, `list-last`, `list-slice`, `list-set`) rock-solid and prove out composable `|?>` / `some-pipe` / `std.json.get-in :: List[String | Int]` idioms in the examples. Then, for `v1.1+` once real third-party `umibudo` collections exist, introduce an opt-in multi-parameter `trait Lookup[coll, key, val]` (providing total `lookup :: key -> coll -> Option[val]`) and `trait Sized[coll]` (`size :: coll -> Int`) — or keep them in a dedicated `std.coll` module — so user-defined trees, matrices, and `Json`/`II` documents participate in generic lookup and traversal without adding a single operator token to KikkoScript's grammar.

---

## 4. Constructive Roadmap Built Atop the Full Holm Base

Every proposal below strictly honors the locked Full Holm invariants: **no `?.`, no `xs.[i]`, no `parse@[T]`, inline `:: Type` and `_` wildcards preserved, zero new `.kkb` opcodes in Tier 1, and zero core grammar expansion**.

### Tier 1 — High-Leverage Pre-`Edition 2026` Library, Formatter & Ergonomic Polish

#### T1.1 — Fix `format.rs::should_continuation_indent` Nested-ADT Dedent Bug + Formatter Sweep
- **Champions**: Wirth, Wall, Holm.
- **Root Cause**: `crates/kikkoscript/src/format.rs::should_continuation_indent` checks `delim_stack.is_empty()` for leading `|` continuations, dedenting variants in every `type` / `opaque type` inside `mod do ... end` or function `do ... end` blocks (`std_concurrency.kk::{Coop-Sig, Coop-Fork-Res, Task-State, Coop-Step}`, `std_supervisor.kk::Child-Slot`). Also check binary `~` alignment in `std_spec.kk::explain-str`.
- **Fix**: Gate ADT `|` continuation indentation on `type_mode == TypeMode::TypeDeclBody` (already tracked by `format.rs`), add a regression test in `format.rs` and `fuzz_format_idempotent`, and remove the redundant parens on `std_supervisor.kk::Child-Slot` (`| Slot-Finished Child-Outcome[a]`).
- **Surface Cost**: 0 grammar / 0 `.kkb` opcodes / ~15 prod LOC.

#### T1.2 — Complete Orthogonal `List` Primitives & Fix `prelude.kk::map-map`
- **Champions**: Iverson, Holm, Steele.
- **Concrete Additions (Library / Builtin Only)**:
  - `list-last :: List[a] -> Option[a]` (O(1) via `list-get (count xs - 1) xs` in `prelude.kk`, zero new builtins needed)
  - `list-get-or :: Int -> a -> List[a] -> a` (congruent with `map-get-or`, 1 line in `prelude.kk`)
  - `list-slice :: Int -> Int -> List[a] -> List[a]` (O(1) clamped `ListSlice` view, congruent with `bytes-slice`, `f64-slice`, `str-slice`)
  - `list-set :: Int -> a -> List[a] -> Option[List[a]]` and `list-update :: Int -> (a -> a) -> List[a] -> Option[List[a]]` (FBIP in-place when uniquely owned, retiring `std_supervisor.kk::list-set-at`)
  - Resolve `prelude.kk::map-map`: either pass `(key, value)` to match its docstring (`map-map = transform coll -> map-from (map ((key, value) -> (key, transform key value)) (map-entries coll))`) or retire it cleanly in favor of `update-vals` before `v1.0`.
- **Example Payoff**:
  ```kk
  ; Before (examples/kikko-fleet-tui.kk::run-headless-demo, O(N) reverse)
  last-frame = match reverse frames do
      | [f, .._] -> f
      | [] -> ""
  end

  ; After (O(1), Full Holm)
  last-frame = list-last frames |> option-or ""
  ```
- **Surface Cost**: 0 grammar / 0 `.kkb` opcodes / ~60 LOC.

#### T1.3 — Upgrade `std.json.get-in` to `List[String | Int] -> Json -> Option[Json]`
- **Champions**: Wall, Iverson, Milner.
- **Rationale**: `crates/kikkoscript/src/std_json.kk::get-in` currently accepts only `List[String]`, refusing array indexing even though `std_ii.kk::get-in` traverses maps, records, and lists, and KikkoScript already has Hybrid B union types (`String | Int`).
- **Example Payoff**:
  ```kk
  get-in :: List[String | Int] -> Json -> Option[Json]
  get-in = path val -> do
      step = (seg, cur) -> match seg do
          | k if is-string k -> get-field k cur
          | i if is-int i -> get-index i cur
          | _ -> None
      end
      go = (rem, cur) -> match rem do
          | [] -> Some cur
          | [seg, ..rest] -> step (seg, cur) |?> (next -> go (rest, next))
      end
      go (path, val)
  end

  ; Consumer usage — zero `?.` or `.[i]` needed:
  port = get-in ["hosts", 0, "port"] doc |?> as-int |> option-or 443
  ```
- **Surface Cost**: 0 grammar / 0 `.kkb` opcodes / ~15 LOC in `std_json.kk` (backwards-compatible with every `List[String]` caller via covariant `List[a]` subtyping).

#### T1.4 — Idiomatic Dogfooding Sweep Across `prelude.kk`, `std_*.kk`, `examples/*.kk`, and Stale Docs
- **Champions**: Wall, Holm, Milner, McCarthy.
- **Concrete Scope**:
  - Replace the 15 `|> option-and-then ...` sites (`examples/kikko-nixos-policy.kk::decode-host`, `examples/kk-linter.kk::parse-lint-config`, `examples/config-transformer.kk::render-config`, `examples/rust-adapter/src/lib.rs`) with `|?>`.
  - Replace tuple-extraction boilerplate in `std_par.kk::par-filter` (`|> filter .1 |> map .0`) and `std_path.kk::{dirname, basename}` (`(split p).0` / `(split p).1`).
  - Collapse duplicated refutable `match` arms using Wave 11a `|` or-patterns in `examples/kikko-fleet-tui.kk::run-fleet-tui-with-queue`, `std_cli.kk::parse-with-path`, `std_supervisor.kk::should-restart`, `std_path.kk::collapse-segments`, `std_stream.kk::{unreduced, sink-both}`, and `prelude.kk::unwrap-or`.
  - Fix stale `{ ... | r }` docstrings in `std_ord.kk::make-ops`, `std_stream.kk::collect-queue`, and `docs/api.md`, plus redundant `` `List[...]` list `` phrasing in `std_json.kk::as-array`, `std_ii.kk::as-list`, and `std_stream.kk::into-list`.
  - Optionally add standalone `::` signatures to remaining unannotated public `std_*.kk` exports (`std_supervisor.kk`, `std_map.kk`, `std_grammar.kk`) so `kk doc` and `kk lsp` hover display clean author-curated signatures uniformly across all 18 modules.
- **Surface Cost**: 0 grammar / 0 compiler LOC / net negative `.kk` LOC.

#### T1.5 — Align `Token-Tree` Contract & Deduplicate `prelude.kk` Macro Helpers
- **Champions**: McCarthy, Tarver, Wirth.
- **Concrete Scope**:
  - Factor the ~80 lines duplicated verbatim between `prelude.kk::if-let` and `prelude.kk::when-match` (and `when-pipe`/`some-pipe`) into shared private compile-time helpers using `compiler/expand.rs`'s existing private macro-helper routing.
  - Reconcile `prelude.kk::Token-Tree` with `compiler/expand.rs::encode_spanned_tree` (either emitting `Op`/`Op-Prefix`/`Op-Tight`/`Op-Postfix` directly on `item` matching `prelude.kk::Token-Tree` or declaring `record Spanned-Token = { item :: Token-Tree, span :: Int }` explicitly in `prelude.kk`).
- **Surface Cost**: 0 grammar / ~`-200` `.kk` LOC in `prelude.kk`, small bounded change in `expand.rs`.

#### T1.6 — Pre-Freeze Single-Canonical-Vocabulary Alias Audit
- **Champions**: Holm, Wirth.
- **Concrete Scope**: Before `Edition 2026` locks `std.*` public surfaces permanently, decide cleanly whether to keep or retire redundant twin exports in `std_path.kk` (`path-join` vs `join`, 11 twins), `std_grammar.kk` (`grammar-parse-with` vs `parse-with`, 11 twins), and prelude backward-compat aliases (`map-select-keys`, `str-grapheme-len`, `str-grapheme-slice`). With zero external users today, retiring redundant aliases now costs almost nothing and enforces `docs/style-guide.md::Section 3` permanently.
- **Surface Cost**: 0 grammar / net negative `.kk` + doc LOC.

---

### Tier 2 — Post-`v1.0` / `v1.1+` Architectural Evolutions

#### T2.1 — `TokenTree`-Guided Formatter Simplification (`format.rs`)
- **Champions**: Wirth, McCarthy, Holm.
- **Rationale**: Replacing flat-token `TypeMode`/`ScanCaches` lookahead heuristics (`2,143` prod LOC) with a structural formatter consuming `Reader`'s balanced `TokenTree` + trivia spans eliminates an entire class of formatting edge cases (nested ADTs, multi-line binary continuations, `Label [` disambiguation) while cutting `format.rs` roughly in half.
- **Target Window**: Post-Wave-11b / `v1.1` (zero surface or `.kkb` change).

#### T2.2 — Uniform Collection Protocols (`trait Lookup[coll, key, val]` / `trait Sized[coll]`)
- **Champions**: Steele, Iverson.
- **Dissenters / Guardrails**: Holm, Milner (caution against trait-solver bloat and inference ambiguity on polymorphic literals until real third-party `umibudo` collections demand it).
- **Sketch**:
  ```kk
  trait Lookup[coll, key, val] = do
      lookup :: key -> coll -> Option[val]
  end

  impl Lookup for [List[a], Int, a] do lookup = i xs -> list-get i xs end
  impl Lookup for [Map[k, v], k, v] do lookup = k m -> map-get k m end
  impl Lookup for [Bytes, Int, Int] do lookup = i bs -> bytes-get i bs end
  impl Lookup for [Json, String, Json] do lookup = k j -> std.json.get-field k j end
  impl Lookup for [Json, Int, Json] do lookup = i j -> std.json.get-index i j end
  ```
- **Target Window**: `v1.1+` (100% additive library module, zero grammar or `.kkb` changes).

#### T2.3 — Typed & Aborting Custom Effects (`effect Name :: Arg -> Ret` and `effect Name :: Arg -> Never`)
- **Champions**: Tarver, Milner (for `v1.1` holistic design).
- **Rationale**: Preserves `docs/logs/2026-12-20-wave11-opt-in-dossier.md`'s unanimous `::` syntax (`effect Parse-Error :: String -> Never`, `effect Read-Env :: String -> Option[String]`) alongside the three mandatory soundness fixes (forbid `k.resume` on aborting arms, `forall a` scheme modeling, and `.kkb`/FFI `is_aborting` enforcement). Currently 100% additive because `parse/decls.rs` rejects trailing signatures on `effect`.
- **Target Window**: `v1.1+` (paired with `.kkb` metadata bump if FFI-enforced).

#### T2.4 — Formal Hybrid B Core Calculus Specification & `unify/` Simplification Pass
- **Champions**: Milner, Wirth, Tarver.
- **Rationale**: Distill the frozen Hybrid B + `HasFields` + `DeferredTupleIndex` + `Pat::Or` rules into a concise formal specification, audit `compiler/unify/` + `compiler/exhaust.rs` (`51.2k` LOC) for post-R18 structural consolidation, and establish a permanent complexity ceiling before considering `v1.1+` rank-2 scoped effect lifetimes.
- **Target Window**: Post-`v1.0` (tracking `TODO.md::Tier 4`).

#### T2.5 — External `umibudo` Parser-Combinator & Bidirectional `Codec[a]` Packages
- **Champions**: Tarver, Steele, McCarthy.
- **Rationale**: Build `(src, Int)` cursor combinators over `ListSlice`/`Bytes` and bidirectional `std.spec` <-> `std.ii`/`std.json` codecs as external `umibudo` packages after `v1.0` rather than bloating the frozen 18-module core stdlib.
- **Target Window**: Post-`v1.0` ecosystem.

---

### Tier 3 — Explicitly Rejected Temptations (Stay Permanently Out of Core)

1. **Optional-Chaining Punctuation (`?.` / `?[i]`)**: Rejected 8/8. `|?>`, `some-pipe`, `list-get`, `map-get`, callable `:keyword`, and `std.json.get-in :: List[String | Int]` solve every real nested-lookup pattern in `examples/*.kk` and `std_*.kk` without creating a second evaluation model or fragmenting the single pipeline law (`x |> f === f x`).
2. **Bracket Value Indexing (`xs[i]`, `xs.[i]`, `m[:k]`)**: Rejected 8/8. Collides with ML space-juxtaposed calls (`f [0]`) or injects an asymmetric container-specific punctuation form outside curried data-last verbs.
3. **Value-Level Type Application Syntax (`parse@[T]`, `parse::<T>`, `parse[T]`)**: Rejected 8/8. Inline `expr :: Type` ascriptions (`docs/reference.md::Section 2`, `examples/config-transformer.kk`, `examples/kikko-privacy-policy.kk`) and HM inference already handle every concrete instantiation site cleanly with zero extra syntax.
4. **Angle-Bracket Generics (`Box<a>`) or Dual Generic Syntax (`Box a` + `Box[a]`)**: Permanently closed 8/8. `(C2)` proved its structural superiority (`+258` net LOC, zero lexer/reader/macro hacks, removed 2 Tree-sitter conflicts). Never reintroduce dual syntax.
5. **Reintroducing `then` or Constructorless `opaque type` Aliases**: Permanently closed 8/8. Both retirements simplified the grammar and deleted net complexity cleanly.
6. **Polymorphic Unbounded Tuple-Index Arithmetic (`t.(i)` for runtime `i :: Int`)**: Rejected 8/8. Fixed-rank tuples use statically bounds-checked `.0`/`.0.1`; dynamic runtime indexing belongs on `List[a]` via O(1) total `list-get`.
7. **Implicit Union Widening on Unannotated Branches or Pattern Or-Arms**: Rejected 8/8. Preserving Hybrid B's opt-in union rule (`if cond do 1 else "a" end` fails at definition site) is central to local error clarity.

---

## 5. Final Panel Consensus & Prioritized Recommendation Matrix

| Proposal | Champions | Dissenters | Surface Cost | Target Window | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **T1.1 Fix `format.rs::should_continuation_indent` nested-ADT bug + `std_supervisor.kk::Child-Slot` parens** | Wirth, Wall, Holm (8/8) | None | 0 syntax (~15 LOC fix) | Pre-`Edition 2026` (immediate) | **ADOPT NOW** |
| **T1.2 Orthogonal `List` verbs (`list-last`, `list-get-or`, `list-slice`, `list-set`/`list-update`) + fix `prelude.kk::map-map`** | Iverson, Holm, Steele (8/8) | None | 0 syntax (~60 LOC lib/builtin) | Pre-`Edition 2026` | **ADOPT NOW** |
| **T1.3 Upgrade `std.json.get-in` to `List[String \| Int]`** | Wall, Iverson, Milner (8/8) | None | 0 syntax (~15 LOC `std_json.kk`) | Pre-`Edition 2026` | **ADOPT NOW** |
| **T1.4 Dogfooding sweep (`\|?>`, `.0`/`.1`, `\|` or-patterns, stale `{ ... \| r }` docstrings)** | Wall, Holm, Milner, McCarthy (8/8) | None | 0 syntax (net negative `.kk` LOC) | Pre-`Edition 2026` | **ADOPT NOW** |
| **T1.5 Align `Token-Tree` vs `encode_spanned_tree` & deduplicate `prelude.kk` macro helpers** | McCarthy, Tarver, Wirth (7/8) | Milner (keep scope tight pre-freeze) | 0 syntax (~`-200` `.kk` LOC) | Pre-`Edition 2026` (before `Token-Tree` freezes) | **ADOPT (SCOPED)** |
| **T1.6 Prune redundant twin aliases (`std_path.kk`, `std_grammar.kk`, prelude compat shims)** | Holm, Wirth (6/8) | Wall, Steele (mild: check doc/test churn) | 0 syntax (net negative LOC) | Pre-`Edition 2026` decision gate | **RECOMMEND CLEAN BREAK** |
| **Wave 11b Hybrid LTM-DFA + PEG VM & Delete `common/regex/matcher/`** | Wirth, Milner, Wall (8/8) | None | 0 syntax (`-4.2k..-5.7k` net LOC) | Next Wave (Wave 11b) | **PROCEED IMMEDIATELY** |
| **T2.1 `TokenTree`-guided `format.rs` simplification** | Wirth, McCarthy, Holm (8/8) | None | 0 syntax (~`-1k` LOC) | Post-Wave-11b / `v1.1` | **TRACK IN `TODO.md`** |
| **T2.2 Uniform `trait Lookup` / `trait Sized` collection protocols** | Steele, Iverson | Holm, Milner (defer until ecosystem demand) | 0 syntax (additive stdlib trait) | `v1.1+` | **DEFER TO `v1.1+`** |
| **T2.3 Typed / aborting `effect Name :: Arg -> Ret / Never`** | Tarver, Milner | None (unanimous deferral) | Additive `effect` sig + FFI bit | `v1.1+` | **KEEP DEFERRED (`v1.1+`)** |
| **T2.4 Formal Hybrid B Core Spec + `unify/` complexity ceiling** | Milner, Wirth, Tarver (8/8) | None | 0 syntax | Post-`v1.0` | **LOCK TYPE SURFACE NOW** |
| **T3 Rejected shortcuts (`?.`, `xs.[i]`, `parse@[T]`, `Box<a>`, dual syntax)** | None | All 8 panelists (0/8) | High / permanent | Never | **PERMANENTLY REJECTED** |

### Final Sign-Off Verdict Heading Into Wave 11b and `Edition 2026`

All 8 panelists sign off affirmatively: **KikkoScript's core surface syntax at `9eef0a2` is congruent, orthogonal, and ready to freeze for `Edition 2026`**.

The Full Holm thesis — `(C2)` bracket generics with uniform `List[a]` and mandatory `impl ... for`, unified `do ... [else ...] end` control blocks, explicit-constructor `opaque type` sealing, O(1) total `list-get` / `map-get` / `bytes-get` / `f64-get` indexing, deferred `.0`/`.0.1` tuple sections, Option 2 `|` or-patterns with zero new `.kkb` opcodes, and disciplined omission of `?.`, `xs.[i]`, and `parse@[T]` — held together across every stdlib module, real consumer workload, and Rust FFI boundary in the repository.

Execute the small, zero-syntax Tier 1 polish bundle (fixing `format.rs::should_continuation_indent`, adding O(1) `list-last`/`list-slice`/`list-set`, fixing `prelude.kk::map-map`, widening `std.json.get-in` to `List[String | Int]`, aligning `Token-Tree` / deduplicating prelude macro helpers, and sweeping `|?>` / `.0` / `|` into the 26 `.kk` files), freeze the type-system and surface-grammar feature set, and proceed directly into **Wave 11b** to reclaim `-4.2k..-5.7k` net LOC from `common/regex/matcher/`.
