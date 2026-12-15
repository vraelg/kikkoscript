# KikkoScript v2.1–v2.2 16-Round SME Phone-a-Friend Panel

> **Date:** December 2026  
> **Scope:** Deep multi-perspective architectural review of KikkoScript after the v2.1 syntax/module/effect migration (`2618db4`) through implementation Waves 1–7 (`f90e449`..`21cf70e`).  
> **Standing Invariants Respected Across Every Round:** `#![forbid(unsafe_code)]` across all four crates, `#![no_std]` + `alloc` on `kikkoscript-common` and `kikkoscript`, zero external runtime dependencies across all four crates (including `kikkoscript-cli`), `size_of::<Data>() <= 24`, `size_of::<Slot>() <= 32`, and zero `mut` in prelude/stdlib outside `std.concurrency`'s internal cooperative scheduler.

## Panel Roster

| Advisor | Domain Focus |
| --- | --- |
| **Jonathan Worthington (`@jnthn`)** | MoarVM, Raku S05 regex/grammar compilation, LTM, `proto`/`multi`, grammar debugging (`kk debug-grammar`), `Actions` trees |
| **Rich Hickey** | Immutable data orientation, open maps vs. nominal records, zero-`mut` state design, transducers/sinks (`std.stream`), spec boundaries |
| **Isaac Clayton** | Passerine lineage, minimal core syntax, token-tree hygiene, VM simplicity, ergonomics |
| **Larry Wall** | Raku strings/graphemes, `~` concatenation, `~~` smartmatch, quoting/interpolation, linguistic expressiveness |
| **Daan Leijen** | Koka algebraic effect rows, scoped labels, Perceus FBIP copy-on-write, tail-resumptive handlers, `defer` unwinding |
| **Giuseppe Castagna** | Semantic subtyping, dotty-style opt-in unions `A \| B`, occurrence narrowing, singleton types, `[&]` intersection dispatch |
| **Yann Hamdaoui** | Nickel-style `where` boundary contracts, nested contract prefixes, recoverable `:use-value` blame/restarts |
| **Mike Pall** | Bytecode VM dispatch, superinstructions, tail-call specialization, allocation elimination, interpreter hot-path budgets |
| **Roberto Ierusalimschy** | Lua-grade small-footprint embedding, zero-dependency host integration, C/Rust FFI discipline, LPeg/PEG grammar tradeoffs |
| **Niko Matsakis** | Rust safety/soundness, `Send + Sync` fibers, value restriction, borrowing vs. ownership, static trait coherence |
| **José Valim** | Elixir/OTP supervision trees (`std.supervisor`), structured failure isolation, `One-For-One` / `One-For-All` / `Rest-For-One`, developer DX |
| **Nathaniel Smith** | Trio structured concurrency nurseries, cancel-tree propagation, bounded backpressure queues, cancellation invariants |
| **Mitchell Hashimoto** | CLI/TUI engineering, zero-dependency cross-platform UX, self-contained single-binary distribution (`kk build`), Nix static-PIE builds |
| **Lexi Lambda** | Hygienic macro expansion, `quote`/`splice`, delimited continuations, error-message precision, typed surface coherence |

---

## Summary of the 10 Core Panel Questions & Verdicts

| # | Question | Panel Verdict | Shipped Implementation |
| --- | --- | --- | --- |
| 1 | Are there orphaned, partial, or unimplemented codepaths? | Prune dead code; wire `Session` budgets, multi-file CLI/LSP/doc/test, edition validation, and `fuzz/`. | Wave 2 (`c588d1a`) |
| 2 | Can `kk` drop its last runtime dependency (`colored`) and achieve zero external deps across all 4 crates? | Replace `colored` with `NO_COLOR`/TTY-aware ANSI helper (~40 LOC); all 4 crates now have zero runtime deps. | Wave 4 (`12300ef`) |
| 3 | Is KikkoScript's Raku string & Unicode layer complete? | Add Unicode 15.1 `Extended_Pictographic` + `SpacingMark`, UAX #11 display width, multi-scalar case folding, ANSI scrubbing, `~`, `~~`, callable `Regex`, and 17 string builtins. | Wave 5 (`9129e6a`) |
| 4 | How complete are Raku S05 regexes, grammars, and `kk debug-grammar`? | Add Unicode classes, `<?after>`/`<!after>`, inline group adverbs, `<( )>`, `\B`/`\N`/`\R`/`<<`/`>>`, `$0`/`$<name>` replacement expansion, `proto`/`multi` `:sym<...>` LTM, `SpanNode.alias`, cached LR check, and full time-travel/JSON/profile `kk debug-grammar`. | Wave 5 (`9129e6a`) |
| 5 | Are `where` contracts and occurrence narrowing sound when nested or inside guards? | Re-verify full `checks[..=idx]` prefix on `:use-value`, add inline `where` guards in multi-clause fns and `match`/`handle`/`on-*`, and add `==`/`!=` singleton narrowing + homogeneous union widening. | Wave 1 (`f90e449`), Wave 5 (`9129e6a`) |
| 6 | Can VM performance improve significantly without `unsafe`, JIT, or losing `no_std`? | Add `Opcode::TailCallSelf` + `CallSelf`, `Opcode::StrConcat`, O(1) `list-len`, tail-recursive `reduce-right`, native `#![no_std]` RFC 8259 JSON builtins, and IEEE-safe `NaN` total ordering. | Wave 4 (`12300ef`), Wave 5 (`9129e6a`) |
| 7 | Does structured concurrency need OTP supervision and tighter cancel isolation? | Fix `race` child-tree cancellation and queue waiter wakeup; add `race-all`, `await-all`, `try-send`/`try-recv`, and pure zero-`mut` `std.supervisor`. | Wave 4 (`12300ef`) |
| 8 | What is missing to build real CLI/TUI apps (such as Kikko's bootstrap CLI/TUI) cleanly in KikkoScript? | Add `#!` shebangs, `std.io` (with LIFO `defer`-unwinding `Exit`), `std.path`, `std.cli`, `std.term` (zero-`unsafe` `PosixTermDriver` + `MockTermDriver` + widgets + Elm `run-app`), extended `std.os`/`Dir-Cap`, and full `kk run` capability flags. | Wave 6 (`d6f977c`) |
| 9 | Should KikkoScript ship verified ahead-of-time bytecode and standalone executables? | Yes: deterministic `.kkb` v1 codec with FIPS 180-4 SHA-256 + `Lambda::verify_detailed()`, `kk build` self-executing binaries (`KKBEXEC1`), `--bytecode`, `--emit-rust`, `kk run app.kkb`, and `kikkoscript-static` musl flake target. | Wave 7 (`21cf70e`) |
| 10 | Should KikkoScript add a JIT, C FFI, or ambient IO? | **No.** Preserve `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, zero runtime deps, and strict capability-gated effects; invest in verified bytecode + superinstructions + static-PIE distribution instead. | Enforced in `flake.nix` |

---

## Round-by-Round Deliberation Log

### Round 1 — Core Soundness, Value Restriction & Authenticated Effects
**Lead SMEs:** Niko Matsakis, Daan Leijen, Giuseppe Castagna.
- **Critique:** Generalized `mut` bindings inside `do`/`mod` scopes allowed unsound polymorphic reference smuggling (classic ML value restriction breach). Simultaneously, built-in `std.*` effects matched only by string name allowed user-declared `effect Dir-Read-File` to intercept privileged host handlers.
- **Decision:** Enforce strict value restriction on every `mut` binding in `compiler/unify/infer.rs`; reserve authenticated `EffectId`s (`10..=53`) minted exclusively from `Source::builtin_std`; gate privileged host handlers through `Host::on_builtin_effect`.
- **Outcome:** Landed in Wave 1 (`f90e449`) and extended to all Wave 6 effects (`d6f977c`).

### Round 2 — Nested Contracts & Blame Integrity
**Lead SMEs:** Yann Hamdaoui, Lexi Lambda.
- **Critique:** Chained `where` refinements (`type Even = Int where ...`; `type Pos-Even = Even where ...`) previously accepted `:use-value` replacements without re-checking ancestor predicates, permitting invalid values to cross typed boundaries.
- **Decision:** Re-verify the entire prefix chain `checks[..=idx]` in `compiler/elaborate.rs` whenever a `:use-value` restart supplies a replacement value, and add inline `where` guards across multi-clause functions and `match`/`handle`/`on-*` arms.
- **Outcome:** Landed in Wave 1 (`f90e449`) and Wave 5 (`9129e6a`).

### Round 3 — Bytecode Verifier & VM Budget Symmetry
**Lead SMEs:** Mike Pall, Roberto Ierusalimschy.
- **Critique:** Crafted bytecode with `InitRecGroup` edge cases, unverified `Host::call_fn` lambdas, or unbudgeted `HostFn` calls could bypass safety checks. Structural `==` on deep DAGs also needed step-budget charging.
- **Decision:** Extend `Lambda::verify_detailed` across all 59 opcodes (`0..=58`), enforce verification in `Host::call_fn` and `.kkb` decode, charge step budgets in `eq_bounded` and `HostFn` dispatch, and validate `Host::build_fiber` closure bootstraps under full budgets.
- **Outcome:** Landed in Wave 1 (`f90e449`) and Wave 7 (`21cf70e`).

### Round 4 — Orphaned Codepaths, `Session`/REPL & Multi-File Tooling
**Lead SMEs:** Isaac Clayton, Mitchell Hashimoto, Lexi Lambda.
- **Critique:** `Session` ignored `step_budget`/`memory_budget`/`max_frames` overrides in some REPL reset paths; `kk doc`, `kk test`, and `kk lsp` needed full multi-file sibling module parity; `Umibudo.toml` `[package] edition` was parsed but not wired through `Host::with_edition`; `fuzz/` targets had drifted behind v2.1 APIs.
- **Decision:** Prune dead code, wire `Edition::E2026`, harden `Session::sandbox` and REPL resets, ensure multi-file sibling resolution across `kk check`/`kk fmt`/`kk doc`/`kk test`/`kk lsp`, and repair all 4 `fuzz/` targets.
- **Outcome:** Landed in Wave 2 (`c588d1a`).

### Round 5 — Umibudo Supply-Chain & Host OS/Net/Exec Security
**Lead SMEs:** Mitchell Hashimoto, Roberto Ierusalimschy, Niko Matsakis.
- **Critique:** Git fetch needed `--` flag-injection barriers, URL scheme allowlisting, symlink rejection in package trees, and SHA-256 tree hashing in `Umibudo.lock`. Host execution needed `cwd` root confinement, `LD_*`/`BASH_ENV`/`IFS` deny-lists, DNS-rebinding SSRF blocking across IPv4/IPv6 transition ranges, and `--forbid-root` checking all 4 Linux UIDs (`ruid`/`euid`/`suid`/`fsuid`).
- **Decision:** Harden `deps.rs`, `host_os.rs`, `host.rs`, and `cli_security_audit.rs` against every vector before adding new OS capabilities.
- **Outcome:** Landed in Wave 3 (`7f5dc6a`).

### Round 6 — VM Hot-Path Performance & Zero-Dependency CLI
**Lead SMEs:** Mike Pall, Roberto Ierusalimschy, Daan Leijen.
- **Critique:** Self-recursive tail calls allocated/shuffled frames unnecessarily; `count` traversed lists in O(N); `reduce-right` grew call stacks linearly; `std.json` was pure `.kk` interpreted char-by-char; `kikkoscript-cli` still pulled in `colored`.
- **Decision:** Add `Opcode::CallSelf` / `Opcode::TailCallSelf` (verified by CFG verifier), O(1) `list-len`, tail-recursive `reduce-right`, native `#![no_std]` RFC 8259 JSON VM builtins, and replace `colored` with a 40-line `NO_COLOR`/TTY-aware ANSI helper.
- **Outcome:** Landed in Wave 4 (`12300ef`).

### Round 7 — Structured Concurrency & OTP Supervision
**Lead SMEs:** Nathaniel Smith, José Valim, Rich Hickey.
- **Critique:** `std.concurrency.race` needed strict child-tree cancellation on the losing branch (ensuring nested `defer` blocks unwind deterministically), and bounded queues needed wake-up preservation under cancellation. Long-running agent/service scripts also lacked declarative supervision.
- **Decision:** Fix `race` child-tree cancellation and queue waiter wakeup; add `race-all`, `await-all`, `try-send`/`try-recv`; build pure zero-`mut` `std.supervisor` with `One-For-One`, `One-For-All`, `Rest-For-One`, `Permanent`/`Transient`/`Temporary`, and sliding-window restart intensity circuit breaking.
- **Outcome:** Landed in Wave 4 (`12300ef`).

### Round 8 — Multi-Core `std.par` Safety & Shared Budget Accounting
**Lead SMEs:** Niko Matsakis, Mike Pall.
- **Critique:** Parallel workers in `std.par` could previously multiply step/memory budgets by thread count `T` inside regex/grammar builtins, or fail to debounce panics across multiple worker threads cleanly.
- **Decision:** Lease atomic shared step chunks (`claim_atomic_steps`) in `Fiber::take_op_step_budget` / `commit_op_step_budget`, enforce a thread-spawn step penalty, catch worker panics cleanly without deadlock, and debit cumulative child usage back to the parent fiber.
- **Outcome:** Landed in Wave 4 (`12300ef`).

### Round 9 — Raku Strings, Unicode 15.1 Graphemes, `~`, and `~~`
**Lead SMEs:** Larry Wall, Jonathan Worthington (`@jnthn`), Giuseppe Castagna.
- **Critique:** String concatenation overloaded `+` weakly without coercion; Raku's signature `~` (coercing concat) and `~~` (smartmatch against regexes, sets, maps, predicates, and values) were missing; grapheme handling lacked exact Unicode 15.1 `Extended_Pictographic` + `SpacingMark`, display-width measurement for CJK/emoji TUIs, and multi-scalar case folding.
- **Decision:** Add `Opcode::StrConcat` (`~`), typed `BinOp::SmartMatch` (`~~`) with TCO and effectful predicates, first-class callable `Regex <: String -> Bool`, exact Unicode 15.1 grapheme tables, UAX #11 `str-display-width`, `str-fold-case`, `str-scrub-ansi`, and 14 additional string/radix builtins.
- **Outcome:** Landed in Wave 5 (`9129e6a`).

### Round 10 — Raku S05 Regexes & Composable Record Grammars
**Lead SMEs:** Jonathan Worthington (`@jnthn`), Larry Wall, Roberto Ierusalimschy.
- **Critique:** Grammars lacked `<?after>`/`<!after>` lookbehind, inline group adverbs (`[:i ...]`, `[:s ...]`, `[:r ...]`, `[:a ...]`), `<( ... )>` capture markers, `\B`/`\N`/`\R`/`<<`/`>>`, `$0`/`$<name>` replacement expansion, `proto`/`multi` `:sym<...>` + `<*>` + `<sym>` LTM dispatch, capture aliases on `Span-Node`, and cached left-recursion checks. Composite `<[...] - [...]>` classes inside `grammar` blocks also needed proper angle-bracket tracking in `scan_grammar_brace_body`.
- **Decision:** Implement the complete S05 feature set in `#![no_std]` `kikkoscript-common/src/regex.rs`, cache left-recursion checks per fiber via `Weak<RecordData>`, add `InputTooLarge` guards, and fix composite char-class scanning in `lex.rs`.
- **Outcome:** Landed in Wave 5 (`9129e6a`) and Wave 8 (`lex.rs` composite char-class fix).

### Round 11 — Interactive Grammar Debugging (`kk debug-grammar`)
**Lead SMEs:** Jonathan Worthington (`@jnthn`), Mitchell Hashimoto.
- **Critique:** `kk debug-grammar` lacked step-over (`next`), step-out (`up`), time-travel navigation (`back`/`goto`), rule filtering (`ignore`/`unignore`), failure breakpoints (`break-fail`), LTM/backtrack profiling (`--profile`), `--why`, `--trace`, `--input-file PATH|-`, `--json` output, and 80-column viewport clipping on long inputs.
- **Decision:** Overhaul `debug_grammar.rs` under a resource-bounded `Host::sandbox` with full interactive navigation, profiling, and machine-readable JSON mode.
- **Outcome:** Landed in Wave 5 (`9129e6a`).

### Round 12 — Type-System Ergonomics: Singleton Narrowing & Inline `where`
**Lead SMEs:** Giuseppe Castagna, Yann Hamdaoui, Lexi Lambda.
- **Critique:** Guarded `match` arms like `| Some x if x == :ok -> ...` needed flow-sensitive singleton narrowing and homogeneous singleton-union widening (`:ok | :err` -> `Keyword`), and multi-clause functions needed ergonomic Raku/Nickel inline `where` guards.
- **Decision:** Extend `compiler/unify/hybrid.rs` with `==`/`!=` singleton guard narrowing and homogeneous singleton-union widening, and lower inline `where` clauses cleanly in the parser/elaborator.
- **Outcome:** Landed in Wave 5 (`9129e6a`).

### Round 13 — Pure Data & Path/CLI Ergonomics for Real Apps (Kikko Consultation)
**Lead SMEs:** Rich Hickey, Mitchell Hashimoto, Isaac Clayton.
- **Critique:** Read-only consultation of Kikko's CLI/TUI bootstrap architecture revealed missing ergonomics: `#!` executable scripts, pure POSIX path manipulation (`std.path`), declarative CLI parsing + help generation (`std.cli`), separate stderr/flush/bounded-stdin/TTY detection (`std.io`), and clean `Exit` that unwinds every lexical `defer` LIFO before terminating with a POSIX status code.
- **Decision:** Implement `Fiber::exit_with_defers`, `HostError::Exit(i32)`, `#!` shebang lexing + formatter preservation, and pure zero-`mut` `std.path`, `std.cli`, and `std.io` (with pure `with-io-buffer` for headless testing).
- **Outcome:** Landed in Wave 6 (`d6f977c`).

### Round 14 — Safe-Rust Zero-Dependency TUI Architecture (`std.term`)
**Lead SMEs:** Mitchell Hashimoto, Daan Leijen, Rich Hickey.
- **Critique:** Real terminal UIs require raw mode, alternate screen, cursor hiding, timed event polling, UTF-8/CSI/SS3 key decoding, CJK/emoji display-width layout, and guaranteed terminal restoration even on errors or `exit` — all without violating `#![forbid(unsafe_code)]` or zero runtime dependencies.
- **Decision:** Build `host_term.rs` (`TermDriver` trait, `PosixTermDriver` using `stty -g`/RAII `Drop` + `mpsc` byte pump + ANSI key decoder, and `MockTermDriver`), paired with pure zero-`mut` `std.term` (`defer`-backed `with-tui`, `NO_COLOR`-aware styles, display-width `truncate-width`/`pad-right`/`draw-box`/`render-list`/`render-table`/`render-status-bar`/`render-progress`, Elm `run-app`, and pure `with-mock-term`).
- **Outcome:** Landed in Wave 6 (`d6f977c`).

### Round 15 — Extended Jailed OS Capabilities & `kk run` Confinement Matrix
**Lead SMEs:** Roberto Ierusalimschy, Mitchell Hashimoto, Niko Matsakis.
- **Critique:** CLI tools need `dir-path`, `dir-write-file`, `dir-mkdir-all`, `dir-remove-all`, `dir-symlink`, `dir-readlink`, `dir-rename`, `Fs-Stat.uid`/`.gid`, `Proc-Req.timeout-ms`, `exec-interactive` (for `$EDITOR`), `clock-sleep`, `format-utc-iso8601`, `pid`, `cwd`, `which`, and `kk run` flags (`--allow-env`, `--allow-clock`, `--allow-tcp`, `--allow-stdin`, `--allow-term`, `--allow-pid`, `--allow-cwd`, `--allow-which`, `--allow-par`, `--step-budget`, `--memory-budget`, `--max-frames`, `-- ARGS...`) while preserving strict default-deny confinement and rejecting symlinked capability directories.
- **Decision:** Wire all capabilities behind authenticated `EffectId`s, harden `validate_cli_dir` to reject symlink and symlink-ancestor paths, and enforce `O_NOFOLLOW` / `pin_root_dev_ino` across every new `Dir-*` operation.
- **Outcome:** Landed in Wave 6 (`d6f977c`).

### Round 16 — Verified `.kkb` Bytecode, `kk build` Single-File Executables & Static-PIE Distribution
**Lead SMEs:** Mike Pall, Mitchell Hashimoto, Roberto Ierusalimschy.
- **Critique:** Distributing KikkoScript CLI/TUI applications (such as Kikko's bootstrap tool) benefits from verified ahead-of-time bytecode (`.kkb`), single-file standalone binaries (`kk build`), embeddable Rust wrappers (`--emit-rust`), and static-PIE Linux binaries (`musl`).
- **Decision:** Implement `#![no_std]` deterministic `.kkb` v1 serialization with constant-time SHA-256 verification, strict OOM/depth caps, reserved `EffectId` validation, and mandatory `Lambda::verify_detailed()` verification; implement `kk build` (`KKBEXEC1` trailer), `kk run app.kkb`, and `kikkoscript-static` in `flake.nix`.
- **Outcome:** Landed in Wave 7 (`21cf70e`).

---

## Read-Only Consultation Note (Kikko Repository)

During the read-only survey of `/home/gavriel/Projects/vraelg/kikko` (strictly zero edits made to that repository), two documentation references still used pre-v2.1 `Qr:rule:a` / `Qr:token:a` syntax rather than KikkoScript v2.1's `rule:a` / `token:a` grammar declarations. Those two docs in `kikko` can be updated whenever that repository next refreshes its KikkoScript snippets.
