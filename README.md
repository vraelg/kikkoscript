# KikkoScript

A Passerine-derived functional scripting language deeply integrated into Rust —
embeddable in-process like Lua and runnable standalone via `kk` — blending
Raku-inspired regexes, composable grammars, and scripting ergonomics with
Clojure's immutable value/data model, Common Lisp's conditions and restarts,
Koka's algebraic effects, and strict Hybrid B static typing on a fast, safe Rust VM.

## Disclaimer & Authorship (Read This First)

KikkoScript is a bikeshed. Take it no more seriously than the average Vim
plugin hosted on GitHub — or even less seriously than that. Treat it as having
no more import than a kitchen recipe. Support expectations are strictly
**"Works On My Machine"** — anticipate that as the wry default response to any
issue rather than formal production maintenance.

It exists alongside Kikko, a NixOS flake written entirely by Gemini inside
Google's Antigravity whose stated purpose is to build a contained, VM-isolated
environment for writing AI-generated software inside… Google's Antigravity —
that is, AI containment software written, ironically and seemingly inherently
to the detriment of that containment, by that very same AI. KikkoScript was
likewise written entirely by Gemini inside Google's Antigravity.

Its real audience is humans who want to rip through it like a junkyard —
scavenging parts, zero-`unsafe` bytecode VM idioms, segmented delimited
continuations, Hindley-Milner + Leijen Scoped Labels + Dotty-style Hybrid B
opt-in unions, zero-dep `no_std` Raku regexes and composable record grammars,
`no_std` exact rationals or UAX #29 grapheme tables, and Rust `Host` FFI
patterns, and discarding whatever doesn't survive scrutiny.

- **Departure from Passerine**: KikkoScript started as a fork of
  [Passerine](https://github.com/vrtbl/passerine) at base commit
  (`2336b6e744bd787b89aac15eb15cef5a3d306675`, tagged `passerine-base`), but
  has intentionally departed well past Passerine's original ~8k LOC minimalist
  core — adding Hybrid B + Castagna set-theoretic types, zero-dep Raku S05
  regexes and grammars, multi-parameter static traits, `where` contracts,
  Lisp-grade conditions and restarts, and 19 on-demand `std.*` modules. Anyone
  looking for Isaac Clayton's minimalist Passerine vision should inspect
  `passerine-base` directly; see [`ATTRIBUTION.md`](./ATTRIBUTION.md) for full
  upstream credit to Isaac Clayton and the Passerine community.
- **AI-Generated Works — Gavriel Aela (`<aela@tuta.com>`)**: A house pen name
  credited for all AI-generated code, documentation, and even the Git commit
  messages. None of those artifacts are hand-written by a human.
- **Ideation — Andrew Weidenbaum (`<atweiden@ioiojo.com>`)**: The legal person
  responsible solely for acknowledging the existence of the idea — bringing the
  idea to a coding agent, staying with it across many rounds of massaging and
  revision until willing to publish the result, and then typing `git push` and
  pressing Enter. Andrew also maintains pre-AI Rust crates for embedding
  Fennel/Lua in Rust, and those efforts have been informative here.
  KikkoScript does not seek to compete with or outdo Lua at what Lua does best
  (`K < L`, so it all sorts out in Lua's favor).
- **Why `.kk`?**: The `.kk` file extension was chosen knowing full well that it
  conflicts with [Koka](https://koka-lang.github.io/), simply because Andrew is
  a command-line aficionado who prefers `kk run hello.kk` to any other form.

> **Status**: Active (`0.1.0`, MSRV Rust `1.82`). KikkoScript is a working, `#![forbid(unsafe_code)]`,
> `#![no_std] + alloc`-compatible, zero-runtime-dependency compiler and bytecode VM
> (zero external normal, build, or proc-macro crates across all four workspace crates, including `kikkoscript-derive` and `kk`)
> with **Hybrid B** static typing (Hindley-Milner + nominal `record`s + Leijen Scoped Labels + closed/open Koka effect rows
> + Dotty-style opt-in `A | B` unions + occurrence typing + singleton guard narrowing + unified Maranget/Castagna
> exhaustiveness + automatic ADT variance + static multi-parameter `trait`/`impl` dictionaries with effect-row capture
> + `opaque type`/`opaque record` module sealing + Nickel-style `where` boundary contracts and inline `where` guards),
> first-class `:keyword` / `:ns/name` atoms, lowercase `true`/`false` booleans, bare `{ :k v }` persistent maps, `#:ns{ :k v, :_/opt-out v }` auto-namespaced maps, `#{...}` callable sets (`Set[a] <: a -> Bool`) with compile-time duplicate-literal detection, `#_` structural discard,
> strict non-automagic operators (`+`/`-` numeric, `~` strings, `++` sequences) with language-wide whitespace-sensitive spacing and tight prefix unary `+x`/`-x`/`.field`,
> postfix `pat as whole` aliases, point-free `match do | ... end`, multi-clause function equations,
> private-by-default `@pub` modules with Rust-native `src/lib.kk` layout and zero ambient siblings,
> `#!` executable script shebangs, trait-extensible `~~` smartmatch (`Accepts`), prelude static `To-String` (`to-string`, powering `"${expr}"` interpolation and `std.io`) + universal bounded DAG-safe `inspect` + `std.fmt` builders, Raku-tier multi-quote dedenting strings (`"""..."""`, `'''...'''`, `${= ... =}`), Unicode 17.0 graphemes & display width,
> callable zero-dep Raku S05 regexes (`/regex/`, `;` comments, `Regex <: String -> Bool`) & composable `grammar Name do ... end` (`proto`/`multi` `:sym<...>`, lookbehind, inline adverbs),
> shell-free subprocesses (hygienic `std.os.cmd [...]` / `std.os.cmd-in dir [...]` macros and `std.os.exec-proc` via `Exec-Proc`),
> hygienic token-tree macros (`quote do ... end` / `quote { ... }`), Lisp-grade `:keyword` conditions & restarts,
> 19 on-demand `std` modules (`std.ii`, `std.spec`, `std.concurrency`, `std.supervisor`, `std.json`, `std.fmt`, `std.pred`, `std.par`, `std.os`, `std.io`, `std.cli`, `std.term`, `std.path`, `std.net`, `std.grammar`, `std.map`, `std.stream`, `std.ord`, `std.crypto`),
> compact 16-byte SSO `KkStr`, exact `Rat` / `Bytes` / zeroize-on-drop `Secret-Bytes` / `F64Array`, separate compilation with cached `PreludeSnapshot`,
> static last-use Vaporization, fixed-width `.kkb` v2 verified bytecode serialization with SHA-256 integrity,
> per-package `allow-effects` dependency isolation, `Umibudo.lock` effect capability diffing, static `kk build` effect-to-capability cross-checking,
> shared `#![no_std]` `kikkoscript::json` codec, unused-variable linting, and the `kk` CLI
> (`new`, `init`, `add`, `update`, `tree`, `clean`, `run`, `build`, `check`, `test`, `fmt`, `doc`, `repl`, `lsp`, `debug-grammar`, `fetch`, `lock`).

## Core Design Pillars

- **Minimal, immutable-by-default functional core**: Lambda calculus, `do ... end` blocks,
  declared nominal records (`User { ..user, age = inc user.age }`), bare `{ :key val }`
  and `#:ns{ :key val, :_/opt-out val }` auto-namespaced persistent maps with first-class
  `:ns/name` keywords, `#{...}` callable sets, `#_` structural discard, lowercase `true`/`false`,
  strict operator roles (`+`/`-` numeric, `~` strings, `++` sequences) with whitespace-sensitive
  spacing, prelude `To-String` + `inspect`, declared algebraic data types,
  fallible pattern matching, explicit `mut` / `:=`, private-by-default `@pub` modules, and universal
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
| Source / data / bytecode extensions | `.kk` (source), `.ii` (inert data), `.kkb` (verified SHA-256 bytecode) |
| CLI binary | `kk` (`kk new`, `kk init`, `kk add`, `kk update`, `kk tree`, `kk clean`, `kk run`, `kk build`, `kk check`, `kk test`, `kk fmt`, `kk doc`, `kk repl`, `kk lsp`, `kk debug-grammar`, `kk fetch`, `kk lock`) |
| Package manifest | `Umibudo.toml` (supports `[workspace]`, `[[bin]]`, `[dependencies]`, `[dev-dependencies]`, `[host]`, `[effects]`, `[build]`) |
| Entrypoints | `src/lib.kk` (library `@pub` root), `src/main.kk`, `src/bin/<name>.kk`, `src/bin/<name>/main.kk`, `examples/`, `tests/` |
| Naming style | `kebab-case` values/keys/files; `Title-Kebab` labels/types/effects; `:ns/name` keywords/conditions ([Style Guide](./docs/style-guide.md)) |
| License | MIT |

## Workspace Layout

```text
crates/
├── kikkoscript-common/   # Shared IR, compact 16B KkStr / 24B Data, Rat/Bytes/FloatArray, Effect/Inject, .kkb v2, Raku regex
├── kikkoscript-derive/   # Zero-dep hygienic #[derive(Effect)] and #[derive(Inject)] proc-macros (optional `derive` feature)
├── kikkoscript/          # Core compiler pipeline, separate compilation, bytecode VM, prelude + 19 std modules, Host, ii & json API
└── kikkoscript-cli/      # `kk` CLI, LSP, formatter, docgen, debug-grammar, umibudo resolver
docs/
├── adr/                  # Architecture Decision Records
├── audits/               # Multi-round adversarial audit records & dialogs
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

- [`ARCHITECTURE.md`](./ARCHITECTURE.md)
  — High-level codebase map, crate dependency DAG, compiler pipeline, and 9 cross-cutting engineering invariants.
- [`docs/learn-kikkoscript-in-y-minutes.md`](./docs/learn-kikkoscript-in-y-minutes.md)
  — Full-sized, live-doctested **Learn KikkoScript in Y Minutes** language tour (run `kk test docs/learn-kikkoscript-in-y-minutes.md`).
- [`docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`](./docs/learn-kikkoscript-rust-ffi-in-y-minutes.md)
  — Mini **Learn X in Y Minutes** tutorial on Rust FFI, zero-VM `kikkoscript-common` derives, `HostModule`, and tying Rust crates into KikkoScript's conditions & restarts system (run `kk test docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`).
- [`docs/reference.md`](./docs/reference.md)
  — Concise, normative language reference manual (run `kk test docs/reference.md`).
- [`docs/api.md`](./docs/api.md)
  — Complete catalog of built-ins, `prelude.kk`, on-demand `std` modules, and built-in conditions/restarts (run `kk test docs/api.md`).
- [`docs/style-guide.md`](./docs/style-guide.md)
  — Canonical `kebab-case` & `Title-Kebab` naming guidelines (Clojure semantics translated to ML).
- [`docs/epics/0001-completing-passerines-core.md`](./docs/epics/0001-completing-passerines-core.md)
  — Living epic: Isaac Clayton self-critique, literate design walkthroughs, and phased roadmap.
- [`docs/epics/0002-hardening-types-and-structured-concurrency.md`](./docs/epics/0002-hardening-types-and-structured-concurrency.md)
  — Epic 0002: production hardening, Platinum Rust Host FFI, `no_std`, Hybrid B adoption, structured concurrency, and the 16-round audit.
- [`docs/audits/16-round-rockstar-and-friends-audit.md`](./docs/audits/16-round-rockstar-and-friends-audit.md)
  — Verbatim record of the 16-round Rockstar Games & phone-a-friend audit dialogs and resulting commits.
- [`docs/audits/2026-12-v2-1-16-round-sme-panel.md`](./docs/audits/2026-12-v2-1-16-round-sme-panel.md)
  — 16-round v2.1–v2.2 SME panel report covering Raku completeness, VM performance, CLI/TUI/OS stdlib, and verified `.kkb` / `kk build`.
- [`docs/audits/2026-12-v2-1-security-infra-audit.md`](./docs/audits/2026-12-v2-1-security-infra-audit.md)
  — Simulated Trail of Bits, Colin Percival, and `tptacek` v2.1–v2.2 security & infrastructure audit ledger and Wave 1–7 remediations.
- [`docs/audits/2026-12-v2-2-security-infra-reaudit.md`](./docs/audits/2026-12-v2-2-security-infra-reaudit.md)
  — Independent post-overhaul Security & Infrastructure Re-Audit ledger (`SEC-01`–`SEC-20`, `H-01`, `M-01`–`M-05`, final `VERDICT: PASS`).
- [`docs/audits/2026-12-v2-2-rust-critic-review.md`](./docs/audits/2026-12-v2-2-rust-critic-review.md)
  — 14-point Rust FOSS Critic Review (`R01`–`R14`: `dtolnay`, `BurntSushi`, `matklad`, `jonhoo`, `m-ou-se`, `carllerche`; final `VERDICT: PASS`, `9.61 / 10`).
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
