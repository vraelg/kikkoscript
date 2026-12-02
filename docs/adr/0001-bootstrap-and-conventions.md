# ADR-0001: Project Bootstrap, Naming, Provenance, and Workflow Conventions

- **Status**: Accepted
- **Date**: 2026-12-02

## Context

KikkoScript adopts the Passerine programming language (`vrtbl/passerine`) as an
independent continuation. Early decisions around Git topology, licensing,
naming, workspace boundaries, and tooling compound permanently once scripts,
crates, and host integrations exist.

## Decisions

1. **Repository & History Topology**
   - Canonical repository: `https://github.com/vraelg/kikkoscript`, default
     branch `master`.
   - Standalone repository (not a GitHub fork network) with full upstream Git
     history preserved verbatim up to annotated tag `passerine-base`
     (`2336b6e744bd787b89aac15eb15cef5a3d306675`).
   - `upstream` remote points to `https://github.com/vrtbl/passerine.git` with
     push URL set to `DISABLED`.
   - Adoption transition splits pure `git mv` restructuring (Commit 1) from
     mechanical rebranding and provenance edits (Commit 2) so `git log --follow`
     and `git blame` remain intact across all upstream code.

2. **Governance & Git Attribution**
   - Direction priority: (1) faithfulness to Isaac Clayton’s vision for
     Passerine as evidenced by his essays and Git commits; (2) ergonomic value
     to the Kikko ecosystem.
   - Andrew Weidenbaum (`<atweiden@ioiojo.com>`) directs the AI-generated
     Gavriel Aela (`<aela@tuta.com>`) account.
   - Matching Kikko’s precedent, commits use `Author` and `Committer` set to
     `Gavriel Aela <aela@tuta.com>` and are unsigned.
   - Architecture Decision Records live in `docs/adr/` to maintain high-signal
     visibility over compounding design choices.

3. **License & Copyright**
   - Pure **MIT License** (matching Passerine; compatible with Kikko’s CeCILL
     or MIT/Apache licensing).
   - `LICENSE` preserves `Copyright (c) 2019-2022 Isaac Clayton and The
     Passerine Community` verbatim and appends
     `Copyright (c) 2026 Andrew Weidenbaum`.
   - `ATTRIBUTION.md` records provenance and explicit non-affiliation.

4. **Naming Surface & Versioning**
   - Language name: **KikkoScript**; crate names: `kikkoscript`,
     `kikkoscript-common`, `kikkoscript-derive`, `kikkoscript-cli`
     (publishable to `crates.io`).
   - Version reset to **`0.1.0`** to mark a clean boundary from upstream
     Passerine `0.9.x`.
   - Recognized module/source file extension: **`.kk` only** (explicit CLI file
     execution may still run direct paths, e.g., extensionless shebang scripts).
   - Main installed CLI binary: **`kk`**.
   - Package manifest filename: **`Umibudo.toml`** (case-consistent).
   - Default package entrypoint: **`src/main.kk`**.

5. **Workspace Layout & Packaging**
   - Four-crate Cargo workspace under `crates/`:
     - `crates/kikkoscript-common` (zero external runtime dependencies)
     - `crates/kikkoscript-derive` (`#[derive(Effect)]` proc-macro)
     - `crates/kikkoscript` (core compiler, VM, kernel, `std/`, tests; zero
       external runtime dependencies; `std/` kept inside the crate directory so
       `cargo publish` packages it cleanly)
     - `crates/kikkoscript-cli` (CLI binary `kk` and Umibudo package manager;
       isolates all CLI/TOML/UX dependencies from embedders)
   - Upstream’s broken `passerine-qualm` prototype and Passerine `.svg` brand
     assets are removed from the active tree (preserved forever in Git at
     `passerine-base`).
   - Fresh documentation under `docs/` rather than importing `vrtbl/codex`.

6. **Self-Contained Nix Flake Tooling**
   - All development and build dependencies are resolved through a
     self-contained `flake.nix` + `flake.lock` backed purely by `nixpkgs`.

## Consequences

- Downstream Rust embedders (including Kikko) can depend directly on
  `kikkoscript` with zero CLI or testing dependency bloat.
- `.kk` intentionally overlaps with Koka in GitHub Linguist and some editors;
  the project accepts this tradeoff in favor of a single two-letter extension
  and zero module-resolution ambiguity.
- `kk` has a minor Homebrew collision with KubeKey (`kubekey`), accepted for
  ergonomics.
