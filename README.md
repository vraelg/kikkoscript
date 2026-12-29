# KikkoScript

**KikkoScript** (`kk`) is a zero-dependency scripting language and bytecode engine written in pure safe Rust (`#![forbid(unsafe_code)]`, `#![no_std]` core). Run standalone scripts from the terminal, compile locked-down static binaries, or embed it inside a Rust program like Lua.

It trades raw C speed for four things ordinary scripting languages leave out: every system action is a named permission checked before code runs, third-party dependencies start with zero permissions by default, data is immutable unless explicitly marked local `mut`, and composable text grammars are built straight into the language.

## Note

KikkoScript is a bikeshed built to serve [Kikko](https://github.com/vraelg/kikko), an encrypted NixOS LiveUSB installer. Treat it like a favorite kitchen recipe or a niche Vim plugin — support is strictly "Works On My Machine."

Like Kikko, **KikkoScript was written entirely by Google Gemini inside Antigravity.** The irony — sandboxed, permission-checked scripting tooling written by an AI — is why the codebase keeps zero external runtime crates, zero `unsafe` blocks, pinned capability manifests (`Umibudo.lock`), and an open trail of adversarial security audits. Its best audience is humans who want to raid it like a junkyard for zero-`unsafe` Rust VM, parser, or FFI patterns and throw away whatever does not hold up.

- **AI-Generated Works — Gavriel Aela (`<aela@tuta.com>`)**: Pen name credited for all AI-written code, docs, and Git commits. None of those artifacts are hand-written by a human.
- **Ideation — Andrew Weidenbaum (`<atweiden@ioiojo.com>`)**: Responsible for bringing the idea to a coding agent, steering revisions until willing to publish, and running `git push`.
- **Lineage & `.kk`**: Forked from Isaac Clayton's [Passerine](https://github.com/vrtbl/passerine) (`passerine-base`, [`ATTRIBUTION.md`](./ATTRIBUTION.md)) and expanded well past Passerine's ~8k LOC core. The `.kk` extension knowingly collides with Koka because `kk run app.kk` is short to type.

## Quick Start

```bash
git clone https://github.com/vraelg/kikkoscript && cd kikkoscript
nix develop
cargo test                                         # workspace + live doc tests
kk test docs/learn-kikkoscript-in-y-minutes.md     # interactive language tour
```

## One-Screen Sample

```kk
use std.os.{ dir-cap, dir-read-file }

type Port = Int where p -> p >= 1 and p <= 65535

grammar Host-Line do
    flags #{:a}
    token host { <[a..z 0..9 . -]>+ }
    token port { \d+ }
    rule  top  { <host> ':' <port> }
end

;; Caller must grant `--ro-dir etc=/path`; no ambient disk, shell, or network access.
read-hosts :: String -> Result[String, String] can (Dir-Lookup, Dir-Read-File)
read-hosts = name -> match dir-cap "etc" do
    | Err msg -> Err msg
    | Ok cap  -> dir-read-file cap name
end
```

## Facts & Layout

- **Zero external runtime, build, or proc-macro dependencies** across all four workspace crates (MSRV Rust `1.82`, `proptest` dev-only).
- **Security defaults**: jailed `Dir-Cap` folder handles (`O_NOFOLLOW`, pinned `(dev, ino)`), shell-free subprocesses (`std.os.cmd`), zeroize-on-drop `Secret-Bytes` sinks, per-dependency `allow-effects = []` / `allow-macros = false` in `Umibudo.toml`, fail-closed capability diffs in `Umibudo.lock`, and verified SHA-256 `.kkb` v2 bytecode.
- **Built-in tooling**: `kk` ships `run`, `build` (standalone `KKBEXEC2`, `.kkb`, `--emit-rust`), `check`, `test`, `fmt`, `doc`, `repl`, `lsp`, `debug-grammar`, and Umibudo package commands (`new`, `init`, `add`, `update`, `lock`, `fetch`, `tree`, `clean`).

| Path | Role |
| :--- | :--- |
| [`crates/kikkoscript-common/`](./crates/kikkoscript-common/) | `#![no_std]` 24B `Data`, 16B SSO `KkStr`, exact `Rat`, `Bytes`/`Secret-Bytes`, `.kkb` v2 bytecode, Unicode 17, `SHA`/`BLAKE`/`Ed25519`, LTM-DFA regex & grammar engine |
| [`crates/kikkoscript-derive/`](./crates/kikkoscript-derive/) | Zero-dep `#[derive(Inject)]` and `#[derive(Effect)]` proc-macros |
| [`crates/kikkoscript/`](./crates/kikkoscript/) | Compiler, static type & effect checker, bytecode VM, `prelude.kk` + 19 on-demand `std.*` modules, Rust `Host` FFI, `.ii` data format, `#![no_std]` JSON |
| [`crates/kikkoscript-cli/`](./crates/kikkoscript-cli/) | `kk` CLI, Umibudo resolver, LSP server, formatter, doc generator, grammar debugger |
| [`examples/`](./examples/) | Standalone `.kk` scripts (policy checker, linter, CSV ledger, fleet TUI) and [`examples/rust-adapter/`](./examples/rust-adapter/) FFI fixture |

## Verify

```bash
nix flake check                                                          # full build + static-PIE musl check
nix develop --command cargo clippy --workspace --all-targets -- -D warnings
nix develop --command cargo test -p kikkoscript --no-default-features --lib
nix develop --command cargo bench --bench vm_bench -p kikkoscript
```

## Docs

- [`docs/learn-kikkoscript-in-y-minutes.md`](./docs/learn-kikkoscript-in-y-minutes.md) — full live-tested language tour
- [`docs/learn-kikkoscript-rust-ffi-in-y-minutes.md`](./docs/learn-kikkoscript-rust-ffi-in-y-minutes.md) — Rust FFI, `Host::with_fn`, conditions & restarts
- [`docs/reference.md`](./docs/reference.md) / [`docs/api.md`](./docs/api.md) — syntax manual and full `std.*` catalog
- [`docs/style-guide.md`](./docs/style-guide.md) / [`ARCHITECTURE.md`](./ARCHITECTURE.md) — naming conventions, pipeline map, and invariants
- [`docs/embedding-rust.md`](./docs/embedding-rust.md) / [`docs/benchmarks.md`](./docs/benchmarks.md) — sandbox embedding, replay traces, and timings
- [`docs/audits/`](./docs/audits/) / [`docs/adr/`](./docs/adr/) — adversarial security audits, Rust critic logs, and design records
- [Kikko](https://github.com/vraelg/kikko) — the hardened NixOS USB installer this language was built for

MIT licensed ([`LICENSE`](./LICENSE)).
