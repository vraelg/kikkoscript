# KikkoScript Bidirectional Type System Reference (1-Page Spec)

KikkoScript's single static type checker (**Dotty-style Hybrid B**, implemented in
`crates/kikkoscript/src/compiler/unify/`) combines:

1. **Strict Hindley-Milner synthesis** (`Gamma |- e => T / E`) for all
   unannotated expressions, preserving principal types, Leijen Scoped Labels
   (`{ field :: T, .. }`), declared nominal `record`s, first-class `:keyword`s,
   and Koka-style extensible effect rows (`can (Eff, ..e)`).
2. **Bidirectional checking** (`Gamma |- e <= T / E`) activated only when an
   explicit `::` type annotation introduces a canonical set-theoretic union
   `A | B`, singleton literal (`:prod`, `'prod'`, `80`), stacked `name :: ...`
   overload intersection, or `name :: <&>` multi-dispatch umbrella.
3. **Flow-sensitive occurrence typing and type-aware Castagna subtraction** for
   eliminating unions safely via `if` and `match`.

---

## 1. Canonical Set-Theoretic Unions

Unions are flattened, deduplicated, and canonically sorted (`A | B == B | A`,
`A | A == A`, `(A | B) | C == A | B | C`).

- **Strict value-type boundary**: Unions appear only in value types. Effect rows
  remain strictly row-polymorphic with pure-by-default closed arrows (`A -> B`
  or `can ()`), exact closed (`can Ask`, `can (Ask, Write)`), and open
  polymorphic (`can (Ask, ..e)`, `can e`) annotations, plus covariant
  closed-effect subtyping so narrower callbacks can safely enter wider effectful
  containers without polluting their own inferred row.
- **Zero implicit widening**: Without an explicit union annotation, branch
  mismatches (`if flag do 443 else "8080" end`) always fail in synthesis mode
  at the definition site.
- **Static Single- and Multi-Parameter Traits (`trait` / `impl`)**: Traits (`trait To-String[a] = do ... end`, `trait Accepts[pat, val] can e = do ... end`)
  and constrained implementations (`impl To-String for List[a] where To-String[a] do ... end`)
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
| `Fn` | `(A1 -> R1 can E1) <: (A2 -> R2 can E2)` iff `A2 <: A1` (contravariant), `R1 <: R2` (covariant), and `E1 <: E2` (covariant closed-effect subtyping) |
| `Keyword-Fn` | `:key <: Map[Keyword, v] -> Option[v]` (first-class callable keyword lookup) and `:key <: Keyword` |
| `Set-Fn` | `Set[A] <: A -> Bool` (first-class callable set membership predicate, e.g. `envs \|> filter #{:dev, :prod}`) |
| `Containers` | `List[A] <: List[B]`, `Set[A] <: Set[B]`, `Map[K1, V1] <: Map[K2, V2]`, `(A1, ..., An) <: (B1, ..., Bn)`, and variants `[Tag A \| r]` are checked covariantly; declared ADTs (`Adt[A1, ...] <: Adt[B1, ...]`) check each type parameter by computed variance (`Covariant`, `Contravariant`, `Invariant`, or `Bivariant`) |
| `Record` | `{ f :: Ai, .. } <: { f :: Bi, .. }` checks shared fields covariantly (`Ai <: Bi`), forbids extra fields when the target row is closed, and requires all fields of the target row; non-opaque `record Name` unifies structurally with `{ f :: T, .. }`, while `opaque record Name` stays sealed (`Ty::Named`) outside its defining module |

## 3. Bidirectional Checking Judgments (`Gamma |- e <= T / E`)

Checking mode propagates an expected type `T` containing a union inward across
these exact expression forms (every other form synthesizes `Gamma |- e => S / E`
and checks `S <: T`):

| Form | Checking Rule (`<= T`) |
|---|---|
| `x :: T = e`, `(a, b) :: T = e`, `e :: T`, standalone `x :: T` above `x = e` | Enters checking mode `e <= T` |
| `do s1; ...; sn end` | Synthesizes `s1 .. s(n-1)`, checks `sn <= T` |
| `if c do t [else f] end` | Synthesizes `c => Bool`, applies occurrence narrowing, checks `t <= T` and `f <= T` (or `Unit <= T` when `else` is omitted) |
| `match s do arms end` | Synthesizes `s`; checks every arm body `<= T` |
| `handle b with [k] do arms end` / `restart b with do arms end` (and `on-*` phasers) | Checks `b <= T` and every arm body `<= T` (with optional `k.resume` / `k.decline` / `k.restart` returning `T`, plus `if` guard checks `<= Bool`) |
| `p -> b <= A -> R can Ef` | Binds `p :: A`, checks `b <= R can Ef` |
| `[e1, ...] <= List[A]` | Checks each `ei <= A` |
| `l ++ r <= List[A]` | Checks `l <= List[A]` and `r <= List[A]` |
| `(e1, ..., en) <= (A1, ..., An)` | Checks each `ei <= Ai` |
| `{ :k v, ... } <= Map[K, V]` | Desugars through `map-from` / `map-assoc`; direct bidirectional checking propagates `K` and `V` (including nested maps and union values) into every key-value pair |
| `#{ e1, ... } <= Set[A]` | Desugars through `set-from` / `set-union`; checks each element `ei <= A` |
| `Name { f = v, ... } <= T` / `Name { ..base, f = v } <= T` | Instantiates declared `record Name`, checks each field against its declared type (running any `where` contract under `can Condition`), and checks `Name <: T` |
| `Ctor e <= Adt[A, ...]` / `Tag e <= [Tag A \| r]` | Instantiates constructor payload type `P`, checks `e <= P` |
| `record-to-map r <= Map[String, V]` | Checks every known field of `r` satisfies `Fi <: V` and attaches homogeneous `V` constraint to any open row tail |
| `f e <= T` (generic call spine) | Unwinds curried spine; speculatively unifies return type `R ~ T` under WAM trail to propagate unions into arguments and checks each `arg <= A`, rolling back to `arg <= A` + `R <: T` otherwise |

## 4. Occurrence Typing and Type-Aware Castagna Subtraction

- **Immutable-only narrowing**: Guards narrow `x` only when `x` is immutable.
  Mutable bindings (`mut x :: Int | String`) are never narrowed in place; bind
  an immutable snapshot (`v = x`) before testing `is-* v`.
- **Recognized `if` / `match` guards**:
  - `is-* x` (`is-unit`, `is-int`, `is-float`, `is-rat`, `is-bool`, `is-string`,
    `is-keyword`, `is-list`, `is-record`, `is-map`, `is-set`, `is-bytes`,
    `is-f64-array`, `is-regex`) narrows `x` to matched members in `then` and
    remaining members in `else`. Testing an impossible predicate (e.g.,
    `is-bool x` on `Int | String`) is a static error.
  - `not (is-* x)` swaps the narrowed `then` and `else` sets.
  - `is-* x and c2` narrows `x` inside both `c2` and `then`, while keeping
    `else` unnarrowed (sound because `c2` may evaluate to `false`).
- **Unified Maranget Castagna subtraction in `match`**:
  - Both standard HM `match` and Hybrid B `Ty::Union` `match` share one Maranget
    pattern-matrix engine (`exhaust.rs`) that splits `Ty::Union` columns by
    member constructor at any nesting depth (`(Bool, Bool) | String`,
    `Option[Bool | ()] | String`, `(Int | (), Int)`, singleton `:prod | :dev`).
  - Pure `is-*` / `not (is-*)` guarded arms participate directly in the matrix
    alongside structural arms, catching unreachable dead guards and reporting
    exact concrete missing witnesses (e.g., `(true, false)` or `:dev`).
  - Multi-member structural patterns (`(a, b)` over `(Int, Int) | (Int, String)`,
    `[h, ..t]` over `List[Int] | List[String]`) synthesize component-wise union bindings
    cleanly.

```kk
;; Live-verified check of key bidirectional & Castagna rules
type Val = Bool | Int | String | Keyword

;; Bidirectional checking across handle, list `++`, bare `{ :k v }` maps, and `record-to-map`
effect Flag
chosen :: Val = handle do
    if Flag () do 42 else "from-body" end
end with do
    | Flag () -> "from-handler"
end
items :: List[Val] = [1] ++ ["two"] ++ [true] ++ [:ok]
kw-cfg :: Map[Keyword, Val] = { :port 443, :host "kikko", :tls true, :env :prod }
ns-cfg :: Map[Keyword, Val] = { :srv/port 443, :srv/tls true, :env :prod }

record Raw-Cfg = { port :: Int, host :: String, tls :: Bool }
str-cfg :: Map[String, Val] = record-to-map (Raw-Cfg { port = 443, host = "kikko", tls = true })

;; Occurrence narrowing with `and` / `not`, `is-keyword`, and multi-member structural match
describe-val = (v :: Val) -> match v do
    | true  -> "true"
    | false -> "false"
    | s if is-string s and str-len s > 0 -> s
    | n if is-int n -> to-string n
    | k if is-keyword k -> keyword-name k
    | _ -> "empty"
end

pair-sum = (p :: (Int, Int) | (Int, String)) -> match p do
    | (a, b) -> if is-int b do a + b else a + str-len b end
end

assert-eq (describe-val chosen) "from-handler"
assert-eq (describe-val :prod) "prod"
assert-eq (count items) 4
assert-eq (map-count kw-cfg, map-count ns-cfg, map-count str-cfg) (4, 3, 3)
assert-eq (map-option describe-val (:srv/port ns-cfg), map-option describe-val (:env ns-cfg)) (Some "443", Some "prod")
assert-eq (pair-sum (10, 32)) 42
assert-eq (pair-sum (10, "hi")) 12

;; `opaque record` module sealing and Nickel-style `where` boundary contracts
net = module do
    @pub { Port, make, raw }
    opaque record Port = { value :: Int } where p -> p.value >= 1 and p.value <= 65535
    make :: Int -> Port can Condition
    make = n -> Port { value = n }
    raw :: Port -> Int
    raw = p -> p.value
end
use net.{ Port, make, raw }

show-port :: Port -> String
show-port = p -> ":" ~ to-string (raw p)
assert-eq (show-port (make 443)) ":443"

type Zip = String where /^ \d ** 5 $/
ok-zip :: Zip = "94107"
fixed-zip = handle do
    bad :: Zip = "abc"
    bad
end with k do
    | raise :std/contract-failed info if is-record info ->
        k.restart :use-value (match map-get "contract" (record-to-map info) do
            | Some "Zip" -> "00000"
            | _          -> "99999"
        end)
end
assert-eq (ok-zip, fixed-zip) ("94107", "00000")
```
