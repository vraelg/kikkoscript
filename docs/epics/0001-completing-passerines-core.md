# Epic 0001: Completing Passerine’s Core (From Bootstrap to Self-Hosting Macros)

> **Purpose**: This living epic records KikkoScript’s foundational architecture,
> an unvarnished critique of our initial bootstrap commits through original
> creator Isaac Clayton’s (`slightknack`) eyes, and a literate roadmap guiding
> KikkoScript from a working lambda-and-arithmetic VM into the full language
> Passerine was built to become.

---

## Part I — Self-Critique Through Isaac Clayton’s Eyes

Before charging ahead after our first six engineering commits
(`07fcb7f..0553123`), we paused and asked a hard question: **if Isaac Clayton
cloned `vraelg/kikkoscript` today and reviewed our commits against his own
essays, `README.md`, `std/mod.kk`, and `big-refactor` git log, what would he
actually think?**

### What Isaac Would Genuinely Like

1. **Disciplined, incremental execution (`e1c5d47`)**: In July 2022
   (`40489aa:README.md`), Isaac wrote his clearest postmortem lesson:
   *"Don't let refactors turn into rewrites!"* Keeping `cargo test` green at
   every commit—and actually finishing the broken `big-refactor` pipeline so
   snippets execute—honors that lesson directly.
2. **Closing real safety holes (`07fcb7f`)**: Removing the unsound
   `unsafe impl Send for Fiber {}` over `Rc`, replacing raw `mem::transmute`
   calls, canonicalizing hostile `NaN` payloads in `vm/tag.rs`, and restoring
   true zero external runtime dependencies on `kikkoscript-common` and
   `kikkoscript` by gating `proptest` behind an optional feature.
3. **Making `Fiber` yield `#[derive(Effect)]` to Rust (`ab3fc0e`)**: This
   directly realizes the comment Isaac left at the top of `fiber.rs`
   (`"fiber scheduling environment handles FFI, no more holding refs to rust functions"`)
   and his `std/kernel.kk` (`effect Write`, `effect Show`, `effect Choice`).

### Where Isaac Would Push Back Hard

#### 1. "Why did you bolt imperative `if/else` and 12 builtin operators onto the core *before* Labels and `match`?"
- Passerine’s manifesto (`passerine-base:README.md`) is explicit:
  *"At its core, Passerine is lambda-calculus with pattern-matching, structural
  types, fiber-based concurrency, and syntactic extension."*
- In `fd7177e`, we implemented `if <cond> { ... } else { ... }` with dedicated
  jump opcodes before implementing **Labels** (`Some 7`, `None`) or **`match`
  pattern matching**. Worse, `parse_if` scanned forward to the first
  `TokenTree::Block`, treating `{ ... }` like C/Rust statement braces rather
  than uniform Passerine expressions.
- In Passerine, branching belongs to **pattern matching** (`match cond { True -> a | False -> b }`);
  `if` is a convenience form (or macro) over pattern matching, not the foundation
  of control flow.
- **Course correction**: Keep `if`/`else` working (no destructive churn), but
  immediately make **Labels + fallible pattern matching (`match`)** the
  first-class center of the language, and resist adding any more ad-hoc
  statement syntax to `Base` when a unified core construct or macro should carry
  it.

#### 2. "Your `effect` implementation is one-shot host FFI—not yet Algebraic Effects or Coroutines"
- Commit `ab3fc0e` lets KikkoScript call a Rust host via `Step::Effect`, which
  is a great FFI bridge, **but**:
  - KikkoScript code cannot yet write its own `handle` blocks to intercept
    effects in-language (e.g., testing/mocking `Write`, implementing `State` or
    `Fail`, or writing user-space schedulers).
  - Using `Data::Effect(String)` works for a single file, but two modules that
    both declare `effect Read` will collide by name once modules exist. Effects
    need scoped/nominal identity (`EffectId` or module-qualified tags).
  - Fibers are not yet first-class values inside KikkoScript (`Ty::Fiber { takes, yields }`),
    so Isaac’s *"All You Need are Coroutines and Pattern Matching"* concurrency
    model is only half-built.

#### 3. "You quietly introduced a reference-cycle memory leak on every recursive closure—and made `Fiber` `!Send` without a plan for #46"
- Look at what happens right now in `crates/kikkoscript-common/src/closure.rs`
  whenever any recursive function is defined:

```text
  local slot (fib) ──▶ Rc<RefCell<Option<Data>>> ◀──┐
                                │                    │
                                ▼                    │ (CYCLE!)
                       Data::Closure(fib)            │
                        └─ captures[0] ──────────────┘
```

- Because `fib` captures its own mutable `Rc<RefCell<Option<Data>>>` cell and
  stores `Data::Closure(fib)` inside that same cell, **every recursive function
  leaks memory permanently when its scope exits**.
- This is *precisely* why Isaac wrote in his Vaporization FAQ
  (`passerine-base:README.md:83-97`) that closure captures must eventually
  become **immutable and acyclical** (with explicit self-recursion or
  fixed-point combinators, plus last-use SSA annotations for functional-in-place
  updates).
- Similarly, removing `unsafe impl Send for Fiber {}` fixed UB today, **but**
  upstream Issue #46 (`f8fabd0`) existed for a real reason: multi-threaded Rust
  hosts and work-stealing fiber schedulers eventually need fibers to move across
  threads safely (`Arc<Lambda>` + isolated per-fiber data).

#### 4. "You haven’t built the data structures needed for the macro system that `big-refactor` was created for!"
- Git commit `3433dc6` (`2021-06-14`) reveals the literal reason `big-refactor`
  started: *"started big refactor so we can have the other macros."*
- Inspect `crates/kikkoscript/std/mod.kk` (authored by Isaac himself):
  a KikkoScript macro is a compile-time function that receives a `Spanned<TokenTree>`
  and transforms it using **Labels**, **Records**, **Lists**, and **`match`**:

```kikkoscript
# From Isaac's crates/kikkoscript/std/mod.kk:
macro quote = token_tree -> {
    match token_tree.item
        | Block expressions -> ...
        | List tree -> ...
        | Iden iden -> ...
}
```

- That reveals the **true architectural dependency order**—we cannot finish
  `compiler/expand.rs` until KikkoScript can represent and pattern-match over
  Labels, Lists, and Records!

#### 5. "Your REPL works by re-running history—fine for bootstrap, not for real programs"
- `crates/kikkoscript-cli/src/repl.rs` currently replays accumulated definition
  lines on each prompt. That is clean and honest for Milestone 1, but eventually
  the REPL must execute incremental chunks against a persistent root
  environment (matching Isaac’s `// TODO` in `lambda.rs:18-19`).

---

## Part II — The True Dependency Graph of Passerine’s Core

Rather than picking features opportunistically, every next phase unlocks the
next layer of Isaac’s design:

```mermaid
flowchart TD
    P0["Bootstrap Complete (0553123)\nLambdas, Closures, Tuples, Math, if/else, Host Effects, REPL"]
    P1["Phase 1: Labels, Wildcards & Fallible match\nNominal tags, Pattern::Wildcard, match arms with stack-safe backtracking"]
    P2["Phase 2: Lists, Records, Field Access & mod Modules\n[a, b], { k: v }, r.k, mod { ... }, multi-file .kk loading"]
    P3["Phase 3: Hygienic Token-Tree Macros (expand.rs)\nCompile-time KikkoScript functions over Spanned<TokenTree>"]
    P4["Phase 4: In-Language Effect Handlers, Fibers & Cycle-Free Closures\nhandle blocks, scoped EffectId, breaking Rc cycles, Send-safe fibers"]
    P5["Phase 5: Hindley-Milner + Effect Inference (unify.rs) & Vaporization\nStructural/row types, implicit-conversion traits, last-use SSA"]

    P0 --> P1
    P1 --> P2
    P2 --> P3
    P1 --> P4
    P2 --> P4
    P3 --> P5
    P4 --> P5
```

---

## Part III — Literate Walkthrough of Upcoming Phases

### Phase 1: Labels, Wildcards (`_`), and Fallible Pattern Matching (`match`)

#### Design Rationale
In Passerine, a capitalized identifier like `Banana` or `Some` or `None` is a
**Label**—a lightweight nominal tag that prevents structurally identical data
(e.g., `Celsius 20.0` vs. `Fahrenheit 20.0`) from being confused.

There is one subtle interaction with `effect` declarations: both effects
(`effect Write`) and labels (`Some 7`, `None`) use capitalized identifiers
(`Token::Label`). We resolve this cleanly in `Hoister` without special-casing
the parser:

1. **`Parser`** produces `Base::Label(SharedSymbol, String)` for every
   capitalized token (`TokenTree::Label`), while `effect Name` produces
   `Base::Effect(SharedSymbol, String)`.
2. **`Hoister`** checks whether a `Base::Label(sym, name)` is bound in an
   enclosing lexical scope (for instance, declared by `effect Write` or
   assigned as a local binding):
   - If **bound in scope**, it resolves to `Base::Symbol(unique)`—so `Write "hi"`
     invokes the declared effect!
   - If **unbound**, it remains `Base::Label(name)`—a structural nominal tag!
3. **Runtime representation (`Data::Label`)**:
   - A bare label `None` evaluates to `Data::Label("None", Box::new(Data::Unit))`.
   - Calling a unit-payload label `Some` with an argument `7` (`Call(Some, 7)`)
     constructs `Data::Label("Some", Box::new(Data::Integer(7)))`.
   - This makes constructors **first-class functions** (`apply = f -> f 7; apply Some`
     yields `Some 7`) *and* lets zero-argument variants like `None` act directly
     as values without needing `None ()`!

#### Literate Pattern Matching & Stack Discipline (`match`)
KikkoScript supports both brace-block arms and ML-style leading `|` arms,
matching Isaac’s `texpr.kk` and `std/mod.kk`:

```kikkoscript
# Both forms parse identically:
match result {
    | Ok (a, b) -> a + b
    | Err _     -> 0
}

match value {
    Some x -> x
    None   -> 0
}
```

How does fallible pattern matching compile onto our stack-based `Fiber` VM
without allocating closures per arm or breaking tail-call optimization?

Suppose the scrutinee value `S` has just been evaluated onto the stack:

```text
Before arm i:        [..., S]
  Copy               [..., S, S]          (duplicate S for testing arm i)
  <test pattern_i>   on match:   [..., S] (bindings stored in arm's unique locals)
                     on failure: [..., S] (jumps to arm_{i+1}, stack depth restored!)
  Del                [...]                (pop saved S now that arm i matched)
  <eval body_i>      [..., result_i]
  Jump match_end     [..., result_i]

After last arm fails:
  MatchFail          (raises runtime Trace: non-exhaustive match)
```

For nested compound patterns—such as `Some (1, (x, 2))`—each nested container
layer pushes a local cleanup trampoline (`Del` to discard the partially
unpacked parent tuple, then jump to the outer failure target). That guarantees
two invariants:

1. **Exact stack restoration**: Regardless of how deeply a pattern fails,
   entering the next arm always sees `[..., S]`.
2. **Lexical isolation without closure allocation**: Each arm runs inside the
   enclosing function’s frame with fresh `UniqueSymbol`s generated by `Hoister`,
   so arm variables never collide across arms and tail calls inside arm bodies
   keep full TCO.

#### New Bytecode Opcodes (Minimal & Verified)
To keep `Lambda::verify` airtight, we add only four focused opcodes:
- `TryUnData <target>`: pop `expected` and `val`; if `val != expected`, jump to `<target>`.
- `TryUnLabel <target>`: pop `kind` and `val`; if `val` is `Data::Label(n, inner)` matching `kind`, push `inner`; otherwise jump to `<target>`.
- `TryTupleLen <len> <target>`: peek top; if it is `Data::Tuple` of exact length `<len>`, leave it on stack; otherwise pop it and jump to `<target>`.
- `MatchFail`: pop unmatched scrutinee and raise a `Trace::error("Pattern Matching", ...)` with the `match` expression’s source span.

---

### Phase 2: Lists `[...]`, Records `{ k: v }`, Field Access `r.k`, and `mod` Modules

Once Phase 1 lands, Phase 2 completes the structural data layer from
`CONSTRUCT.md` (`beb686d`) and `texpr.kk`:

```kikkoscript
math = mod {
    pi = 3.14159
    square = x -> x * x
}

point = { x: 3, y: 4 }
nums  = [1, 2, 3]
math.square point.x + math.square point.y
```

- **Lists**: `TokenTree::List` (already grouped by `Reader`) -> `Data::List(Vec<Data>)`,
  supporting `[a, b, c]` construction, `[a, b] + [c, d]` concatenation,
  `[head, ..tail]` / `[]` pattern matching (both irrefutable assignment and
  fallible `match` via `TryListLen`, `UnList`, `UnListSlice`), and symmetric
  expression-position spread `[x, ..xs]` desugared in `Desugarer::walk_list`
  into left-associated `+` concatenation with zero extra opcodes.
- **Records & Field Access**: `Data::Record(BTreeMap<String, Data>)`, record
  literals `{ x: 1, y: 2 }` (disambiguated at the `TokenTree::Block` level by
  `Parser::try_parse_record` before `Prec::Is` can mis-bind `x: 1 + 2`),
  `r.x` field projection (`Base::Field` / `Opcode::Field`, plus lexer lookahead
  so `42.x` and `1..5` never get mis-lexed as trailing-dot floats), and
  structural record pattern matching (`UnRecord`, `TryRecordField`).
- **Modules**: `mod { ... }` hoists into `SST::ScopedModule`, binding
  top-level assignments and `effect` declarations strictly module-locally
  (`Hoister::resolve_assign_module_local`) so modules never clobber outer
  bindings of the same name and transient `match`-arm bindings never leak into
  exports. At runtime, `Compiler::module` compiles an immediately-invoked
  scoped closure that evaluates the module body and returns a `Data::Record` of
  its exports—unifying modules, records, and ML-style parameterized functors
  (`make_adder = base -> mod { ... }`) cleanly, just as in `texpr.kk:57-63`.
  Multi-file `.kk` loading via `kikkoscript_common::Module` builds directly on
  this representation: `compiler::compile_module_tree` parses each sibling file
  (`<name>.kk`) or subdirectory (`<dir>/main.kk`) with its own `Source` (so
  diagnostic spans preserve the exact origin file), topologically sorts sibling
  modules by top-level `use` dependencies with cycle detection, and wraps each
  child as `<name> = mod { ... }`. `use` imports (`use m.x`, `use m.{a, b: c}`,
  `use m.{..}`) lower inside `Hoister::use_import` into local-only record
  destructuring, expanding wildcard imports statically via `ModuleShape` with
  zero runtime dynamic scope lookup.

---

### Phase 3: Hygienic Token-Tree Macros (`compiler/expand.rs`)

With Labels, Lists, Records, and `match` operational, KikkoScript now executes
Isaac’s `std/mod.kk` representation of `Spanned<TokenTree>` directly at compile
time in `Expander` (`lex -> read -> expand -> parse`):
- **Sandboxed Execution (`Fiber::call_closure`)**: Each `macro name = args -> body`
  declaration is compiled and evaluated inside a pure `Fiber` via a 3-instruction
  trampoline (`Con arg`, `Con callee`, `Call`). Macros are lexically block-scoped,
  guarded by `MAX_EXPANSION_DEPTH = 64`, cannot perform runtime effects, and can
  signal custom compile-time diagnostics by returning `Err "message"` (or unwrap
  `Ok tree` / `Spanned { item, span }` / bare `TokenTree` labels).
- **Provenance-Tracked Automatic Hygiene**: Caller-supplied arguments are encoded
  as `{ item: <TokenTree>, span: <span_id> }` referencing the invocation’s span
  table (`is_macro_origin = false`), while tokens freshly constructed by a macro
  carry `is_macro_origin = true`. Before splicing an expansion back into the
  token tree, `Expander` alpha-renames every macro-origin binder (assignments,
  lambda parameters, `match` arm patterns) to `<name>#m<id>`—a spelling the
  lexer can never produce from user source (`#` begins a comment). This makes
  even `swap tmp y` and nested macros (`rot` calling `swap`) 100% hygienic while
  letting defining macros (`defconst answer 42`) intentionally bind caller-origin
  names.

---

### Phase 4: In-Language Effect Handlers, First-Class Continuations, and Acyclical Closures

See [`docs/adr/0003-effects-and-acyclical-closures.md`](../adr/0003-effects-and-acyclical-closures.md)
for the complete architecture decision record:
- **Phase 4a (Done)**:
  - Generative nominal effect identity (`EffectId` allocated at runtime by
    `Opcode::Effect`), preventing collisions across modules and parameterized
    functors while keeping `#[derive(Effect)]` Rust host matching zero-friction.
  - Deep one-shot delimited effect handlers (`handle <expr> { | Eff pat -> ... }`,
    `Opcode::Handler`, first-class `resume` backed by `ContinuationHandle`),
    automatic outer/host forwarding via `resume (raised_eff payload)`, O(1)
    tail-resumptive stack reuse, and first-class generator coroutines.
- **Phase 4b (Done)**:
  - Eliminated the recursive-closure `Rc<RefCell<...>>` memory leak via
    `Opcode::LoadSelf` (direct self-recursion with zero heap capture cells) and
    `Opcode::InitRecGroup` + `Upvalue::WeakGroup` / `RecGroup` (cycle-free
    `Weak` sibling back-edges for mutual recursion and nested self-captures),
    also fixing recursive `Closure::eq` stack overflow. Verified with
    deterministic `Weak<Lambda>::strong_count() == 0` drop-leak tests across
    direct recursion, mutual recursion, escaping closures, and module functors.

---

### Phase 5: Hindley-Milner + Effect Type Inference (`unify.rs`) & Vaporization

- Implement structural + effect-row Hindley-Milner unification (`<arg> -> <body> / <effect>`
  per `crates/kikkoscript-common/src/ty.rs`).
- Explore Isaac’s *Traits as Implicit Conversion* (Feb 2022) and SSA last-use
  annotations for functional-in-place vaporization.

---

## Part IV — Living Progress Tracker

- [x] **Bootstrap (`1236830..0553123`)**: Adoption, Nix flake, zero-dep core, safety audit, VM execution, math/comparisons, host algebraic-effect FFI, `if/else`, persistent `kk repl`.
- [x] **Phase 1 (`98de256`)**: Labels, `Pattern::Wildcard` (`_`), and full fallible `match` pattern matching (`pattern_label.kk`, `a_match.kk`, nested backtracking, arm-isolated scoping, verified bytecode).
- [x] **Phase 2a (`fd5953d`)**: Lists `[...]` (with symmetric `..spread` patterns and construction), structural Records `{ k: v }`, field access (`r.k`), and isolated `mod { ... }` modules / ML-style functors.
- [x] **Phase 2b (`e5e7dce`)**: Multi-file `.kk` module loading (`Module::new_from_dir`, `compile_module_tree`, topological import sorting, cycle detection), `use` imports (`use m.x`, `use m.{a, b: c}`, static `use m.{..}`), and `kk run` package support.
- [x] **Phase 3 (`e3fcc7c`)**: Hygienic token-tree macros (`compiler/expand.rs`, `Fiber::call_closure` sandboxed execution, `Spanned { item, span }` provenance tracking, automatic binder hygiene, `Ok`/`Err` compile-time diagnostics).
- [x] **Phase 4a (`c6435af`)**: ADR-0003, generative nominal `EffectId` (`Opcode::Effect`), in-language deep `handle` / `resume` delimited continuations (`Opcode::Handler`), O(1) tail-resumptive handlers, nested host forwarding, and first-class generator coroutines.
- [x] **Phase 4b (`bbd09ab`)**: Cycle-free recursive closures (`Opcode::LoadSelf` + `RecGroup`/`Weak` back-edges, proven leak-free via `Weak<Lambda>` drop tests, plus stack-safe recursive `Closure::eq`).
- [x] **Phase 4.5 (`ca9c81f`, ADR-0004)**: `#![forbid(unsafe_code)]` across all 4 crates (safe inline `Slot` stack replacing `vm/tag.rs`), `Arc`-backed `Send` fibers & `Send + Sync + Error` diagnostics (solving Issue #46), copy-on-write `Arc` lists/records (`Arc::make_mut`), recursive `Lambda::verify()`, `Fiber` frame/step guardrails, and `proptest` compiler fuzzing.
- [x] **Phase 4.6a (`0ac9868`, ADR-0005)**: Kebab-cased naming (`my-var`, `Not-Found`, `src/my-math.kk`) across identifiers, nominal labels, record fields, macros, and modules, with a dedicated `Note` subtraction hint when an undefined hyphenated name like `x-y` is referenced.
- [x] **Phase 4.6b (`624bc51`, ADR-0005)**: Lisp-grade Conditions System unified directly onto algebraic effects and one-shot delimited continuations (`raise`, `warn`, `restart`, `handle` with `resume`, `invoke-restart`, `has-restart`, `available-restarts`, `decline`, zero-boilerplate label matching, `| Warning w -> ...`, `| Condition c -> ...`, built-in recoverable `Zero-Div`/`Missing-Field`/`Match-Fail`, and `Send`-safe host `Fiber::resume_signal`).
- [x] **Phase 4.7 (`05cdf70`, ADR-0005)**: Immutable-by-default lexical bindings (`=` always binds/shadows immutably, branch-isolated `if`/`match` locals) with explicit opt-in mutability (`mut pat = expr` and `pat := expr`, compile-time error on mutating immutable variables) and pure algebraic `State` handlers.
- [x] **Phase 5a (`cd89f32`)**: Cross-file & inline-module hygienic macro exports (`MacroModule`, topological pre-expansion in `compile_module_tree`), built-in pure-KikkoScript standard prelude (`prelude.kk`: kebab-case list/Option/Result ops, condition-first restarts `head`/`tail`/`at`/`unwrap`, `with-default`/`try-condition`/`strict-warnings`/`collect-warnings`, algebraic `run-state`, and `when`/`unless`/`and`/`or` macros), and incremental persistent `Session` + `kk` REPL with a Common Lisp-style interactive condition/restart debugger prompt.
- [x] **Phase 5b (`e5124f9`, ADR-0006)**: Zero-annotation Hindley-Milner + open Rémy structural record/variant row + Koka-style effect-row type inference (`kikkoscript-common::ty`, `compiler/unify.rs`), constrained `Add`/`Num` polymorphism, generative `EffectTag` discharge across `handle`, monomorphic `mut` / Value Restriction soundness, polymorphic static module exports, full static verification of `prelude.kk`, `kk check <path>`, and `:type` / `:t` in `kk repl`.
- [x] **Phase 6a (`6f2ef79`)**: Optional inline type annotations (`x: Int = 42`, `(a: Int, b: Int) -> ...`, `{ name: String, .. }` open record annotations, `(() -> Int / Condition)` effect-row annotations) erased with zero runtime cost, plus condition-powered testing helpers (`assert`, `assert-eq`, `assert-raises`) in `prelude.kk` and the first-class `kk test` CLI test runner.
- [x] **Phase 6b (`7195f04`, ADR-0007)**: Static last-use Vaporization (`compiler/vaporize.rs` backward liveness analysis emitting `Opcode::Move`), zero-clone FbiP `Arc::make_mut` + `Arc::try_unwrap` list/string appends, symmetric functional record updates `{ ..rec, field: val }` (`Opcode::RecordUpdate`), branch-universal TCO (`Fiber::tail_return_locals` across `if`/`match` jump chains), and single-pass Vaporized `prelude.kk` list builders.
- [x] **Kebab-Case & Clojure-to-ML Restyle (`b33323c`)**: Restyled every `.kk` file and filename across the workspace to universal `kebab-case` & `Title-Kebab`, codified [`docs/style-guide.md`](../style-guide.md), and expanded `prelude.kk` with Clojure-to-ML data verbs (`constantly`, `comp`, `partial`, `complement`, `inc`, `dec`, `is-zero`/`is-even`/`is-odd`, `count`, `first`, `rest`, `nth`, `reduce`, `remove`, `keep`, `mapcat`, `concat`, `interpose`, `every`, `some`, `sum`, `product`, `is-some`/`is-none`/`is-ok`/`is-err`, `if-not`).
- [x] **Phase 7a (`a63eacc`)**: Capability-based `Host` / `Host::sandbox` embedding engine (`crates/kikkoscript/src/host.rs`), rich `Inject` boundary (`Vec<T>`, `BTreeMap<String, T>`, `Option<T>`, `Result<T, E>`, tuples), `#[effect(name = "Title-Kebab")]` & kebab-cased open-record `#[derive(Effect)]`, standard `Log`/`Read-Env`/`Read-File` capabilities with canonicalized root-jail sandboxing, and Rust-side `on_condition` / `on_warning` restart hooks.
- [x] **Phase 7b (`02c4a3c`, `333a411`, `9efbbd6`)**: Removed empty placeholder CLI subcommands, added parametric & mutually recursive `type` ADT declarations and transparent type aliases (`Ty::Named`, `Base::TypeDecl`), implemented Maranget compile-time `match` exhaustiveness & redundancy checking (`compiler/exhaust.rs` with concrete missing counterexample witnesses), fixed multi-closure forward-hoist capture in `Hoister`, and added first-class immutable `Map k v` & `Set a` primitives with universal structural `Ord`/`Eq`, Vaporized `Arc::make_mut` in-place updates, pure-KikkoScript prelude combinators, and Rust `Inject` support.
- [x] **Phase 7c (`c861e8d`, `9bd8f56`, `fe596fb`)**: Abort-safe lexical `defer <expr>` (`Opcode::Defer`, LIFO cleanup across normal returns, runtime errors, `invoke-restart` drops, and aborted one-shot continuations without prematurely dropping escaped continuations like `run-state`/generators), 13 UTF-8-safe `String` & `to-string` primitives plus prelude helpers (`str-is-empty`, `str-lines`, `str-words`, `str-repeat`), opinionated comment-preserving idempotent formatter (`format_source` + `kk fmt [--check]`), and lexically scoped, statically checked Open Protocols (`protocol Name = { ... }` + `extend Target with Proto { ... }` over primitives, declared ADTs with Maranget exhaustiveness, open nominal labels, cross-module protocols, `Any` fallbacks, TCO-preserving dispatch, recoverable `Protocol-Not-Implemented` conditions, and Rémy row-splitting record update fix).

---

> **Epic 0001 Status: Complete.** All core Passerine phases (Bootstrap through Phase 7c) are implemented and verified. Subsequent hardening, VM optimization, Platinum Host FFI, `no_std + alloc`, exact/binary/dense numeric primitives, Tier 0 type-system experiments, and zero-opcode structured concurrency are tracked in [`docs/epics/0002-hardening-types-and-structured-concurrency.md`](0002-hardening-types-and-structured-concurrency.md).
