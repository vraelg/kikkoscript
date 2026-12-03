# KikkoScript

A small, concise, extensible functional programming language deeply integrated
into Rust—embeddable in-process like Lua and runnable standalone via `kk`.

KikkoScript is an independent continuation of
[Passerine](https://github.com/vrtbl/passerine), guided primarily by original
creator Isaac Clayton’s design vision and secondarily by the needs of the Kikko
project. See [`ATTRIBUTION.md`](./ATTRIBUTION.md) for provenance and full
upstream credit.

> **Status**: Early bootstrap (`0.1.0`). KikkoScript was adopted from upstream
> Passerine’s unfinished `big-refactor` branch (`passerine-base`). Our first
> engineering milestone is completing that compiler/VM pipeline incrementally
> with a green end-to-end test suite.

## Core Design Pillars

- **Minimal functional core**: Lambda calculus, structural pattern matching,
  and algebraic/structural types.
- **Hygienic syntactic extension**: Token-tree macro expansion (`lex -> read -> expand`)
  before parsing and type inference.
- **Embeddable Rust VM with algebraic-effect FFI**: Lightweight `Fiber`
  execution yielding typed effects (`#[derive(Effect)]`) to the host scheduler
  rather than baking ambient IO or raw Rust function pointers into the VM.
- **Hindley-Milner type inference & vaporization** *(planned)*: Compile-time
  structural/effect typing and functional-in-place memory reclamation.

## Conventions

| Element | Convention |
|---|---|
| Source file extension | `.kk` |
| CLI binary | `kk` |
| Package manifest | `Umibudo.toml` |
| Entrypoint | `src/main.kk` |
| License | MIT |

## Workspace Layout

```text
crates/
├── kikkoscript-common/   # Shared IR, runtime Data, Effect/Inject traits, spans
├── kikkoscript-derive/   # #[derive(Effect)] proc-macro for Rust FFI
├── kikkoscript/          # Core compiler pipeline, bytecode VM, kernel, std/
└── kikkoscript-cli/      # `kk` CLI and Umibudo package manager
docs/
├── adr/                  # Architecture Decision Records
├── spec/                 # Language specification (fresh, in progress)
└── upstream/             # Primary-source Passerine vision & commit audit
```

## Development (Self-Contained Nix Flake)

All development dependencies are managed through the repository’s Nix flake:

```bash
nix develop
cargo test
```

## Documentation

- [`docs/epics/0001-completing-passerines-core.md`](./docs/epics/0001-completing-passerines-core.md)
  — Living epic: Isaac Clayton self-critique, literate design walkthroughs, and phased roadmap.
- [`docs/upstream/passerine-vision-audit.md`](./docs/upstream/passerine-vision-audit.md)
  — Primary-source audit of Isaac Clayton’s essays, commits, and code.
- [`docs/adr/0001-bootstrap-and-conventions.md`](./docs/adr/0001-bootstrap-and-conventions.md)
  — Adoption, licensing, naming, and workflow precedents.
- [`docs/adr/0002-architecture-and-roadmap.md`](./docs/adr/0002-architecture-and-roadmap.md)
  — Compiler pipeline, VM/FFI model, and incremental milestones.

## License

Licensed under the [MIT License](./LICENSE).
