# Passerine Vision Audit (Primary-Source Archaeology)

This document grounds KikkoScript’s primary mandate—*continuing what Isaac
Clayton (`slightknack`) wanted Passerine to become*—directly in his commits,
source comments, and published essays. All commit hashes refer to history
preserved in this repository up through tag `passerine-base` (`2336b6e`).

---

## 1. Repository Timeline & Branch Reality

| Ref / Commit | Date | Significance |
|---|---|---|
| `v0.9.3` (`30757a5`) | 2021–2022 | Last working pre-refactor release (old lexer/parser, form-based macros `rule.rs`, legacy `core/ffi.rs`, working VM). |
| `f28a669` (PR #52 `big-refactor`) | 2022-07-23 | Year-long architectural refactor merged onto `master` intentionally unfinished before Isaac’s two-year break. |
| `40489aa` (`README.md`) | 2022-07-23 | Isaac’s candid postmortem explaining why `master` was broken and warning future maintainers: *"Don't let refactors turn into rewrites!"* |
| `2336b6e` (`passerine-base`) | 2024-09-11 | Final upstream commit by Isaac Clayton trimming temporary break banners and postmortem text from `README.md`. |

- **Authorship**: Over 514 of ~535 upstream commits are by Isaac Clayton. Zero
  code commits landed after the August 2022 community handover.
- **Other upstream branches**: `upstream/dev` (207 behind `master`),
  `upstream/records` (173 behind, 0 unique), and `upstream/repeat` (185 behind,
  1 stub commit) are all superseded by `big-refactor`.

---

## 2. What Isaac Clayton Actually Built & Wanted

### A. Minimal Functional Core + Token-Tree Hygienic Macros
- **Evidence**: *Macros, Types, and Next Steps* (Jun 2021),
  `compiler/read.rs`, `compiler/expand.rs`, `std/mod.kk` (formerly `std/mod.pn`).
- **Direction**: Replace rigid form-based macros (`v0.9.3`’s `rule.rs`) with a
  dedicated `lex -> read -> expand` front end producing `Spanned<TokenTree>`
  structures (`Block`, `List`, `Form`, `Iden`, `Label`, `Op`, `Lit`) that
  compile-time macros transform hygienically before parsing.
- **Current state in code**: `Lexer` and `Reader` are implemented with
  `proptest` regressions; `Expander` (`compiler/expand.rs`) is drafted and
  commented out in `compiler/mod.rs` (`// TODO: call compiled function somehow`).

### B. Algebraic Effects + Fiber-Handled Rust FFI (Zero Ambient IO)
- **Evidence**: *All You Need are Coroutines and Pattern Matching* (Jul 2020),
  *Architecting Asynchronous Schedulers* (Jul 2020), *FFIs [Were] Hard*
  (Dec 2020), commit `e02ba30`, commit `712d0a4`, `std/kernel.kk`,
  `crates/kikkoscript/src/kernel/mod.rs`, `crates/kikkoscript/src/vm/fiber.rs`,
  `crates/kikkoscript-common/src/effect.rs`, `crates/kikkoscript-common/src/ty.rs`.
- **Direct quote (`fiber.rs:11-14`)**:
  > `// TODO: algebraic effects`
  > `// more than just Trace, Runtime - mechanism for raising effects`
  > `// fiber scheduling environment handles FFI, no more holding refs to rust functions.`
- **Direct evidence in `ty.rs:17-22`**:
  > Function types carry an explicit effect component (`<arg> -> <body> / <ty>`).
- **Direct evidence in `std/kernel.kk` & `kernel/mod.rs`**:
  > Kernel primitives (`Write`, `Show`, `Choice`, `Equal`, `Less`, etc.) are
  > declared as `effect`s in KikkoScript and `#[derive(Effect)]` structs in
  > Rust using zero-copy `Inject` serialization/deserialization.
- **Takeaway**: Pure fibers yielding typed effects to the host scheduler is
  *both* Isaac’s intended FFI architecture *and* an ideal capability-based
  embedding boundary for Rust hosts like Kikko.

### C. Hindley-Milner Static Type Inference + Implicit-Conversion Traits
- **Evidence**: *Mirror: Hindley-Milner Type Inference* (May 2021),
  *Traits as Implicit Conversion* (Feb 2022), `passerine-base:README.md` FAQ,
  empty stub `compiler/unify.rs`.
- **Direction**: Evolve from strong dynamic structural typing to static
  Hindley-Milner inference with structural/row and effect awareness, enabling
  compile-time guarantees and future optimization without losing scripting
  ergonomics.

### D. Vaporization Memory Management (Functional-but-in-Place)
- **Evidence**: *Vaporization and Modern Memory Management* (Feb 2021),
  `passerine-base:README.md` FAQ (explicitly citing Rust’s borrow checker,
  Proust ASAP, and Koka’s Perceus).
- **Three invariants Isaac specified**:
  1. Function parameters pass by value via copy-on-write references.
  2. SSA last-use analysis avoids copying values at their final use (enabling
     in-place mutation behind pure functional semantics).
  3. Closure captures are immutable, acyclical reference-counted values.
- **Current blocker noted by Isaac**: Local scope mutation/redefinition and
  mutable `Rc<RefCell<Data>>` captures in `Closure` currently prevent rule #3.
- **Note on `passerine-qualm`**: Merged in `4314246` as `Merge in (broken) qualm`
  (crate name `flex`, excluded from workspace). It explored a custom slot/heap
  VM with `RangeSet` allocation and untagged `u64` slots. Removed from the
  active tree at adoption (preserved at `passerine-base`) to avoid maintaining
  broken `unsafe` prototype code before the main VM passes tests.

### E. MiniVM / LLVM vs. Embeddable Rust VM
- `passerine-base:README.md` noted an aspirational goal of eventually targeting
  Shaw’s MiniVM Assembly (VASM) and LLVM IR, and Isaac’s July 2022 postmortem
  explicitly cited aligning the VM with MiniVM as one of the scope explosions
  that stalled `big-refactor`.
- Meanwhile, Isaac’s active engineering work (`passerine-common`,
  `passerine-derive`, `Inject`, `Effect`, `Fiber`) centered on tight, zero-copy
  **Rust VM embedding**.
- **KikkoScript stance**: Keep the **embeddable in-process Rust bytecode VM**
  as the primary first-class runtime, preserving clean compiler IR boundaries
  so alternative backends (e.g. WASM or native codegen) remain feasible later
  without compromising small binary size or Rust FFI.

---

## 3. Concrete Technical Debt Inherited at `passerine-base`

These items are factual observations from the codebase at commit `2336b6e` and
drive Milestone 0 and Milestone 1:

1. **Incomplete `big-refactor` pipeline**:
   - `tests/fledgling.rs` maps `"run" => Action::Gen` instead of running `Fiber`.
   - 29 tests sit in `tests/regressions/` awaiting pipeline fixes.
   - `kikkoscript-cli/src/run.rs` prints compiled bytecode without executing it.
   - `compiler/expand.rs` and `compiler/unify.rs` are commented out.
2. **Unsound `Send` implementation**:
   - `vm/fiber.rs` declares `unsafe impl Send for Fiber {}` despite holding
     `Rc<Lambda>` and `Rc<RefCell<Data>>`. Must be removed or replaced with
     sound thread-isolation (`Arc` or `!Send`).
3. **Runtime dependency leak**:
   - `proptest` and `proptest-derive` sit under `[dependencies]` rather than
     behind an optional feature, violating Passerine’s zero-dependency core
     goal (explicitly lamented in upstream `Cargo.toml` comments).
4. **Raw `unsafe` inventory to audit**:
   - `compiler/parse.rs` (`mem::transmute` on precedence enum)
   - `common/opcode.rs` (`mem::transmute` from `u8` to `Opcode`)
   - `vm/tag.rs` (tagged-pointer `Box::from_raw` / bit-packing)
   - `vm/fiber.rs` (`unsafe impl Send for Fiber {}`)
5. **CLI dependencies & case mismatch**:
   - `kikkoscript-cli` uses older `structopt 0.3` / `toml 0.5` / `semver 0.10`.
   - Upstream docs wrote `Aspen.toml` while code checked `aspen.toml`;
     KikkoScript standardizes strictly on `Umibudo.toml`.
