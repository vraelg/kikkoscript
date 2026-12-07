# KikkoScript

A small, concise, extensible functional programming language deeply integrated
into Rust—embeddable in-process like Lua and runnable standalone via `kk`.

## Authorship, Bikeshed Notice & `.kk` Extension

- **100% AI-written; pen-name credit**: KikkoScript is a personal bikeshed
  written entirely by **Google Gemini in Antigravity**. All AI-generated code,
  docs, and Git commit messages are credited under the house pen name
  **Gavriel Aela** `<aela@tuta.com>`. The legal person **Andrew Weidenbaum**
  `<atweiden@ioiojo.com>` does not write the code or commit messages and
  literally just types `git push` and hits `ENTER`.
- **Ideation credit**: What Andrew *does* do is ideation—recognizing the idea,
  bringing it to AI, and applying iterative steering and critique across many
  rounds (taking for granted that AI output needs massaging) until the pieces
  come to fruition.
- **Open fork**: Anyone can build a project just like KikkoScript by starting
  from the same [Passerine](https://github.com/vrtbl/passerine) base commit
  (`2336b6e744bd787b89aac15eb15cef5a3d306675`, tagged `passerine-base`). See
  [`ATTRIBUTION.md`](./ATTRIBUTION.md) for full upstream credit to original
  Passerine creator Isaac Clayton and the Passerine community.
- **Why `.kk`?**: The `.kk` file extension was chosen knowing full well that it
  conflicts with [Koka](https://koka-lang.github.io/), simply because Andrew is
  a command-line aficionado who prefers `kk run hello.kk` over any alternative.

> **Status**: Active (`0.1.0`). KikkoScript is a working, `#![forbid(unsafe_code)]`,
> `#![no_std] + alloc`-compatible, zero-runtime-dependency compiler and bytecode VM
> with static Hindley-Milner + open Rémy row + Koka effect-row type inference,
> hygienic token-tree macros (`quote`), Lisp-grade conditions & restarts,
> zero-opcode structured concurrency (`scope`/`fork`/`await`), exact `Rat` / `Bytes` / `F64Array`,
> static last-use Vaporization, and the `kk` CLI (`new`, `run`, `check`, `test`, `fmt`, `repl`).

## Core Design Pillars

- **Minimal, immutable-by-default functional core**: Lambda calculus,
  open structural records (`{ ..user, age: inc user.age }`), open nominal
  labels, fallible pattern matching, explicit `mut` / `:=`, and universal
  `kebab-case` naming (see [`docs/style-guide.md`](./docs/style-guide.md)).
- **Hygienic syntactic extension**: Token-tree macro expansion (`lex -> read -> expand`)
  before parsing and type inference, with cross-file macro exports.
- **Embeddable Rust VM with algebraic-effect FFI & Lisp-grade conditions**:
  Lightweight `Send` `Fiber` execution yielding typed effects
  (`#[derive(Effect)]`) and recoverable conditions (`raise`, `warn`, `restart`,
  `handle`) rather than baking ambient IO or raw function pointers into the VM.
- **Hindley-Milner + row/effect type inference & Vaporization**: Zero-annotation
  static type inference (with optional inline type annotations) plus static
  last-use `Opcode::Move` Vaporization and Functional-but-in-Place updates.

## Conventions

| Element | Convention |
|---|---|
| Source file extension | `.kk` |
| CLI binary | `kk` (`kk new`, `kk run`, `kk check`, `kk test`, `kk fmt`, `kk repl`) |
| Package manifest | `Umibudo.toml` |
| Entrypoint | `src/main.kk` |
| Naming style | `kebab-case` values/keys/files; `Title-Kebab` labels/types/effects ([Style Guide](./docs/style-guide.md)) |
| License | MIT |

## Workspace Layout

```text
crates/
├── kikkoscript-common/   # Shared IR, runtime Data, Rat/Bytes/FloatArray, Effect/Inject traits, spans
├── kikkoscript-derive/   # #[derive(Effect)] and #[derive(Inject)] proc-macros for Rust FFI
├── kikkoscript/          # Core compiler pipeline, bytecode VM, prelude, Host embedding API
└── kikkoscript-cli/      # `kk` CLI
docs/
├── adr/                  # Architecture Decision Records
├── epics/                # Living architecture & engineering epics
└── upstream/             # Primary-source Passerine vision & commit audit
```

## Development (Self-Contained Nix Flake)

All development dependencies are managed through the repository’s Nix flake:

```bash
nix develop
cargo test
```

## Documentation

- [`docs/style-guide.md`](./docs/style-guide.md)
  — Canonical `kebab-case` & `Title-Kebab` naming guidelines (Clojure semantics translated to ML).
- [`docs/epics/0001-completing-passerines-core.md`](./docs/epics/0001-completing-passerines-core.md)
  — Living epic: Isaac Clayton self-critique, literate design walkthroughs, and phased roadmap.
- [`docs/upstream/passerine-vision-audit.md`](./docs/upstream/passerine-vision-audit.md)
  — Primary-source audit of Isaac Clayton’s essays, commits, and code.
- [`docs/adr/0001-bootstrap-and-conventions.md`](./docs/adr/0001-bootstrap-and-conventions.md)
  — Adoption, licensing, naming, and workflow precedents.
- [`docs/adr/0002-architecture-and-roadmap.md`](./docs/adr/0002-architecture-and-roadmap.md)
  — Compiler pipeline, VM/FFI model, and incremental milestones.
- [`docs/adr/0003-effects-and-acyclical-closures.md`](./docs/adr/0003-effects-and-acyclical-closures.md)
  — Generative algebraic effects, one-shot handlers, and cycle-free recursive closures.
- [`docs/adr/0004-hardening-send-fibers-and-type-roadmap.md`](./docs/adr/0004-hardening-send-fibers-and-type-roadmap.md)
  — `#![forbid(unsafe_code)]`, `Send` fibers, CoW `Arc` data, guardrails, and fuzzing.
- [`docs/adr/0005-kebab-case-conditions-and-immutability.md`](./docs/adr/0005-kebab-case-conditions-and-immutability.md)
  — Kebab-cased naming, Lisp-grade conditions & restarts, and immutable-by-default bindings.
- [`docs/adr/0006-hindley-milner-rows-and-effects.md`](./docs/adr/0006-hindley-milner-rows-and-effects.md)
  — Hindley-Milner + open Rémy record/variant rows + Koka effect-row type inference.
- [`docs/adr/0007-vaporization-and-fbip.md`](./docs/adr/0007-vaporization-and-fbip.md)
  — Static last-use Vaporization (`Opcode::Move`), FbiP updates, and branch-universal TCO.

## License

Licensed under the [MIT License](./LICENSE).
