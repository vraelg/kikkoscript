# KikkoScript Bidirectional Type System Reference (1-Page Spec)

KikkoScript's single static type checker (**Dotty-style Hybrid B**, implemented in
`crates/kikkoscript/src/compiler/unify/`) combines:

1. **Strict Hindley-Milner synthesis** (`Gamma |- e => T / E`) for all
   unannotated expressions, preserving principal types, Leijen Scoped Labels
   (`{ field: T | r }`), and Koka-style extensible effect rows (`<Eff | e>`).
2. **Bidirectional checking** (`Gamma |- e <= T / E`) activated only when an
   explicit type annotation introduces a canonical set-theoretic union `A | B`.
3. **Flow-sensitive occurrence typing and type-aware Castagna subtraction** for
   eliminating unions safely via `if` and `match`.

---

## 1. Canonical Set-Theoretic Unions

Unions are flattened, deduplicated, and canonically sorted (`A | B == B | A`,
`A | A == A`, `(A | B) | C == A | B | C`).

- **Strict value-type boundary**: Unions appear only in value types. Effect rows
  remain strictly row-polymorphic with explicit closed-pure (`/ {}` or `/ <>`),
  exact closed (`/ <Ask>`, `/ <Ask, Write>`), and open polymorphic (`/ <Ask | e>`,
  `/ <Ask | ..>`, `/ e`) annotations, plus covariant closed-effect subtyping so
  narrower callbacks can safely enter wider effectful containers without
  polluting their own inferred row.
- **Zero implicit widening**: Without an explicit union annotation, branch
  mismatches (`if flag then 443 else "8080"`) always fail in synthesis mode
  at the definition site.
- **Static Single-Parameter Traits (`trait` / `impl`)**: Traits (`trait Describe a = { ... }`)
  and constrained implementations (`impl Describe a => Describe (Tree a) = { ... }`)
  are checked statically for coherence (rejecting duplicate/overlapping impls)
  and rigid Skolem parametricity, then elaborated at compile time into plain
  immutable records of functions with zero VM opcodes and zero mutable global state.

## 2. Subtyping Rules (`T1 <: T2`)

When neither side contains a `Ty::Union`, `T1 <: T2` reduces directly to HM
unification `T1 ~ T2` (with covariant effect-row subtyping `E1 <: E2` on
function types). Otherwise:

| Rule | Condition |
|---|---|
| `U-Left` | `(A1 \| ... \| An) <: B` iff for every `i`, `Ai <: B` |
| `U-Right` | `A <: (B1 \| ... \| Bn)` iff there exists `j` with `A <: Bj` (two-pass non-polluting probe + transactional WAM undo-trail rollback, capped at backtracking depth `12`) |
| `Fn` | `(A1 -> R1 / E1) <: (A2 -> R2 / E2)` iff `A2 <: A1` (contravariant), `R1 <: R2` (covariant), and `E1 <: E2` (covariant closed-effect subtyping) |
| `Containers` | `[A] <: [B]`, `Set A <: Set B`, `Map K1 V1 <: Map K2 V2`, `(A1, ..., An) <: (B1, ..., Bn)`, and variants `[Tag A \| r]` are checked covariantly; declared ADTs (`Adt A1... <: Adt B1...`) check each type parameter by computed variance (`Covariant`, `Contravariant`, `Invariant`, or `Bivariant`) |
| `Record` | `{ f: Ai \| r1 } <: { f: Bi \| r2 }` checks shared fields covariantly (`Ai <: Bi`), forbids extra fields when `r2` is closed, and requires all fields of `r2` |

## 3. Bidirectional Checking Judgments (`Gamma |- e <= T / E`)

Checking mode propagates an expected type `T` containing a union inward across
these exact expression forms (every other form synthesizes `Gamma |- e => S / E`
and checks `S <: T`):

| Form | Checking Rule (`<= T`) |
|---|---|
| `x: T = e`, `(a, b): T = e`, `e: T` | Enters checking mode `e <= T` |
| `{ s1; ...; sn }` | Synthesizes `s1 .. s(n-1)`, checks `sn <= T` |
| `if c then t else f` | Synthesizes `c => Bool`, applies occurrence narrowing, checks `t <= T` and `f <= T` |
| `match s { arms }` | Synthesizes `s`; checks every arm body `<= T` |
| `handle b with [k] { arms }` / `restart b with { arms }` | Checks `b <= T` and every arm body `<= T` (with optional `k.resume` / `k.decline` / `k.restart` returning `T`, plus `if` guard checks `<= Bool`) |
| `p -> b <= A -> R / Ef` | Binds `p : A`, checks `b <= R / Ef` |
| `[e1, ...] <= [A]` | Checks each `ei <= A` |
| `l + r <= [A]` | Checks `l <= [A]` and `r <= [A]` |
| `(e1, ..., en) <= (A1, ..., An)` | Checks each `ei <= Ai` |
| `{ k: v, ... } <= { k: A, ... \| r }` | Checks each `v <= A`, rejects missing/extra fields on closed target rows |
| `{ ..base, k: v } <= { k: A, ... \| r }` | Checks each updated `v <= A` and verifies untouched fields of `base` satisfy `<:` |
| `Ctor e <= Adt A...` / `Tag e <= [Tag A \| r]` | Instantiates constructor payload type `P`, checks `e <= P` |
| `record-to-map r <= Map String V` | Checks every known field of `r` satisfies `Fi <: V` and attaches homogeneous `V` constraint to any open row tail |
| `f e <= T` (generic call) | Synthesizes `f => A -> R / Ef`; speculatively unifies `R ~ T` under WAM trail to propagate unions into `A` and checks `e <= A`, rolling back to `e <= A` + `R <: T` otherwise |

## 4. Occurrence Typing and Type-Aware Castagna Subtraction

- **Immutable-only narrowing**: Guards narrow `x` only when `x` is immutable.
  Mutable bindings (`mut x: Int | String`) are never narrowed in place; bind an
  immutable snapshot (`v = x`) before testing `is-* v`.
- **Recognized `if` / `match` guards**:
  - `is-* x` (`is-unit`, `is-int`, `is-float`, `is-rat`, `is-bool`, `is-string`,
    `is-list`, `is-record`, `is-map`, `is-set`, `is-bytes`, `is-f64-array`,
    `is-regex`) narrows `x` to matched members in `then` and remaining members
    in `else`. Testing an impossible predicate (e.g., `is-bool x` on
    `Int | String`) is a static error.
  - `not (is-* x)` swaps the narrowed `then` and `else` sets.
  - `is-* x and c2` narrows `x` inside both `c2` and `then`, while keeping
    `else` unnarrowed (sound because `c2` may evaluate to `False`).
- **Unified Maranget Castagna subtraction in `match`**:
  - Both standard HM `match` and Hybrid B `Ty::Union` `match` share one Maranget
    pattern-matrix engine (`exhaust.rs`) that splits `Ty::Union` columns by
    member constructor at any nesting depth (`(Bool, Bool) | String`,
    `Maybe (Bool | ()) | String`, `(Int | (), Int)`).
  - Pure `is-*` / `not (is-*)` guarded arms participate directly in the matrix
    alongside structural arms, catching unreachable dead guards and reporting
    exact concrete missing witnesses (e.g., `(True, False)`).
  - Multi-member structural patterns (`{ a }` over `{ a: Int } | { a: String }`,
    `(a, b)` over `(Int, Int) | (Int, String)`, `[h, ..t]` over `[Int] | [String]`)
    synthesize component-wise union bindings cleanly.

```kk
# Live-verified check of key bidirectional & Castagna rules
type Val = Bool | Int | String

# Bidirectional checking across handle, list +, and record-to-map
effect Flag
chosen: Val = handle {
    if Flag () then 42 else "from-body"
} with {
    | Flag () -> "from-handler"
}
items: [Val] = [1] + ["two"] + [True]
cfg: Map String Val = record-to-map { port: 443, host: "kikko", tls: True }

# Occurrence narrowing with `and` / `not` and multi-member structural match
describe-val = (v: Val) -> match v {
    | True  -> "true"
    | False -> "false"
    | s if is-string s and str-len s > 0 -> s
    | n if is-int n -> to-string n
    | _ -> "empty"
}

pair-sum = (p: (Int, Int) | (Int, String)) -> match p {
    | (a, b) -> if is-int b then a + b else a + str-len b
}

assert-eq (describe-val chosen) "from-handler"
assert-eq (count items) 3
assert-eq (map-count cfg) 3
assert-eq (pair-sum (10, 32)) 42
assert-eq (pair-sum (10, "hi")) 12

# `opaque type` module sealing and Nickel-style `where` boundary contracts
net = mod {
    opaque type Port = Int where n -> n >= 1 and n <= 65535
    make: (Int -> Port / <Condition>) = n -> n
    raw: (Port -> Int / {}) = p -> p + 0
}
use net.{ make, raw }

show-port: (Port -> String / {}) = p -> ":" + to-string (raw p)
assert-eq (show-port (make 443)) ":443"

type Zip = String where Qr{ ^ \d ** 5 $ }
ok-zip: Zip = "94107"
fixed-zip = handle {
    bad: Zip = "abc"
    bad
} with k {
    | raise Contract-Failed { contract } -> k.restart (Use-Value contract)
}
assert-eq (ok-zip, fixed-zip) ("94107", "Zip")
```
