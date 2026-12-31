//! Built-in pure-KikkoScript standard prelude (`prelude.kk`).
//!
//! Provides idiomatic kebab-case, curried ML data-last combinators, tail-recursive
//! immutable list operations, Lisp-grade condition & restart helpers (`first`,
//! `rest`, `nth`, `unwrap`, `with-default`, `try-condition`, `strict-warnings`,
//! `collect-warnings`), algebraic `State` helpers (`run-state`), and standard
//! hygienic macros (`when`, `unless`, `and`, `or`).

use crate::{
    common::{
        lambda::Lambda,
        sha256::Sha256,
        Closure, InferredType, Module, Source, Spanned, Ty,
    },
    compat::*,
    compiler::{
        build_module_block_with_options,
        interface::{CompiledModule, ModuleCache, ModuleId, ModuleInterface, PortableModuleShape, DEP_PARAM_PREFIX},
        separate::{
            build_dep_inputs_with_prelude_iface, compile_module_tree_separate,
            compile_module_tree_separate_detailed, compile_module_unit, compile_module_unit_front,
            compile_unit_with_deps, external_grammars_from_deps, finish_compiled_module_codegen,
            inspect_unit_with_deps, typecheck_unit_with_deps, CompiledModuleFront, DepBindingKind,
            DepInput, LinkGraphBuilder,
        },
        Expander, Lexer, MacroModule, Parser, Reader, Syntax,
    },
    construct::{
        symbol::SharedSymbol,
        token::{Token, Tokens},
        tree::{Base, Lambda as AstLambda, Pattern, AST},
    },
};

/// Source code of KikkoScript's built-in pure-KikkoScript standard prelude.
pub const PRELUDE_SOURCE: &str = include_str!("prelude.kk");

/// Source code of KikkoScript's built-in structured concurrency module
/// (`std.concurrency`), lazily loaded when a script references `std.concurrency`.
pub const STD_CONCURRENCY_SOURCE: &str = include_str!("std-concurrency.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript JSON module
/// (`std.json`), lazily loaded when a script references `std.json`.
pub const STD_JSON_SOURCE: &str = include_str!("std-json.kk");

/// Source code of KikkoScript's built-in optional host-backed data-parallelism
/// module (`std.par`), lazily loaded when a script references `std.par`.
pub const STD_PAR_SOURCE: &str = include_str!("std-par.kk");

/// Source code of KikkoScript's built-in optional host-backed OS, filesystem,
/// CSPRNG, jailed `Dir-Cap`, and shell-free subprocess module (`std.os`),
/// lazily loaded when a script explicitly references `std.os`.
pub const STD_OS_SOURCE: &str = include_str!("std-os.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript zero-allocation
/// push-fold streaming and composable `Sink` module (`std.stream`),
/// lazily loaded when a script references `std.stream`.
pub const STD_STREAM_SOURCE: &str = include_str!("std-stream.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript comparator
/// combinator and value-level functor module (`std.ord`), lazily loaded when
/// a script references `std.ord`.
pub const STD_ORD_SOURCE: &str = include_str!("std-ord.kk");

/// Source code of KikkoScript's built-in optional host-backed TCP networking
/// module (`std.net`), lazily loaded when a script references `std.net` or TCP types.
pub const STD_NET_SOURCE: &str = include_str!("std-net.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript grammar CST and
/// `Actions` reducer module (`std.grammar`), lazily loaded when a script uses
/// `std.grammar` or grammar declarations/builtins.
pub const STD_GRAMMAR_SOURCE: &str = include_str!("std-grammar.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript open-map selector
/// and nested-path module (`std.map`), lazily loaded when a script references
/// `std.map` or map selector types.
pub const STD_MAP_SOURCE: &str = include_str!("std-map.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript OTP-inspired
/// supervision tree module (`std.supervisor`), lazily loaded (together with
/// `std.concurrency`) when a script references `std.supervisor`.
pub const STD_SUPERVISOR_SOURCE: &str = include_str!("std-supervisor.kk");

/// Source code of KikkoScript's built-in standard I/O, TTY, and `defer`-unwinding
/// exit module (`std.io`), lazily loaded when a script references `std.io`.
pub const STD_IO_SOURCE: &str = include_str!("std-io.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript declarative CLI parser
/// and help generator (`std.cli`), lazily loaded (together with `std.os`) when a
/// script references `std.cli`.
pub const STD_CLI_SOURCE: &str = include_str!("std-cli.kk");

/// Source code of KikkoScript's built-in capability-gated terminal and TUI
/// toolkit (`std.term`), lazily loaded when a script references `std.term`.
pub const STD_TERM_SOURCE: &str = include_str!("std-term.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript POSIX path manipulation
/// module (`std.path`), lazily loaded when a script references `std.path`.
pub const STD_PATH_SOURCE: &str = include_str!("std-path.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript formatting and
/// `To-String` re-export module (`std.fmt`), lazily loaded when a script references `std.fmt`.
pub const STD_FMT_SOURCE: &str = include_str!("std-fmt.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript trait-extensible
/// smartmatch and predicate combinator module (`std.pred`), lazily loaded when
/// a script references `std.pred` or `Int-Range`.
pub const STD_PRED_SOURCE: &str = include_str!("std-pred.kk");

/// Source code of KikkoScript's built-in pure-KikkoScript data-driven
/// specification and validation module (`std.spec`), lazily loaded (together
/// with `std.pred`) when a script references `std.spec` or spec types.
pub const STD_SPEC_SOURCE: &str = include_str!("std-spec.kk");

/// Source code of KikkoScript's built-in inert `.ii` data format module
/// (`std.ii`), lazily loaded when a script references `std.ii` or `II` types.
pub const STD_II_SOURCE: &str = include_str!("std-ii.kk");

/// Source code of KikkoScript's built-in pure `#![no_std]` cryptographic
/// primitives module (`std.crypto`), lazily loaded when a script references
/// `std.crypto`.
pub const STD_CRYPTO_SOURCE: &str = include_str!("std-crypto.kk");

/// Source code of KikkoScript's built-in pure zero-`mut` persistent O(1)
/// amortized FIFO queue module (`std.queue`), lazily loaded when a script
/// references `std.queue` (or `std.concurrency` / `std.supervisor`).
pub const STD_QUEUE_SOURCE: &str = include_str!("std-queue.kk");

#[cfg(feature = "std")]
macro_rules! cached_builtin_source {
    ($src:expr, $label:expr) => {{
        static SRC: std::sync::OnceLock<Arc<Source>> = std::sync::OnceLock::new();
        Arc::clone(SRC.get_or_init(|| Source::builtin_std($src, $label)))
    }};
}

#[cfg(not(feature = "std"))]
macro_rules! cached_builtin_source {
    ($src:expr, $label:expr) => {
        Source::builtin_std($src, $label)
    };
}

/// Returns a [`Source`] pointing to `<prelude>` containing [`PRELUDE_SOURCE`].
pub fn prelude_source() -> Arc<Source> {
    cached_builtin_source!(PRELUDE_SOURCE, "<prelude>")
}

/// Returns a [`Source`] pointing to `<std>` with empty contents for synthetic
/// `std` bundle spans.
pub(crate) fn empty_std_source() -> Arc<Source> {
    cached_builtin_source!("", "<std>")
}

/// Returns a [`Source`] pointing to `<std.concurrency>` containing
/// [`STD_CONCURRENCY_SOURCE`].
pub fn std_concurrency_source() -> Arc<Source> {
    cached_builtin_source!(STD_CONCURRENCY_SOURCE, "<std.concurrency>")
}

/// Returns a [`Source`] pointing to `<std.json>` containing
/// [`STD_JSON_SOURCE`].
pub fn std_json_source() -> Arc<Source> {
    cached_builtin_source!(STD_JSON_SOURCE, "<std.json>")
}

/// Returns a [`Source`] pointing to `<std.par>` containing [`STD_PAR_SOURCE`].
pub fn std_par_source() -> Arc<Source> {
    cached_builtin_source!(STD_PAR_SOURCE, "<std.par>")
}

/// Returns a [`Source`] pointing to `<std.os>` containing [`STD_OS_SOURCE`].
pub fn std_os_source() -> Arc<Source> {
    cached_builtin_source!(STD_OS_SOURCE, "<std.os>")
}

/// Returns a [`Source`] pointing to `<std.stream>` containing
/// [`STD_STREAM_SOURCE`].
pub fn std_stream_source() -> Arc<Source> {
    cached_builtin_source!(STD_STREAM_SOURCE, "<std.stream>")
}

/// Returns a [`Source`] pointing to `<std.ord>` containing [`STD_ORD_SOURCE`].
pub fn std_ord_source() -> Arc<Source> {
    cached_builtin_source!(STD_ORD_SOURCE, "<std.ord>")
}

/// Returns a [`Source`] pointing to `<std.net>` containing [`STD_NET_SOURCE`].
pub fn std_net_source() -> Arc<Source> {
    cached_builtin_source!(STD_NET_SOURCE, "<std.net>")
}

/// Returns a [`Source`] pointing to `<std.grammar>` containing [`STD_GRAMMAR_SOURCE`].
pub fn std_grammar_source() -> Arc<Source> {
    cached_builtin_source!(STD_GRAMMAR_SOURCE, "<std.grammar>")
}

/// Returns a [`Source`] pointing to `<std.map>` containing [`STD_MAP_SOURCE`].
pub fn std_map_source() -> Arc<Source> {
    cached_builtin_source!(STD_MAP_SOURCE, "<std.map>")
}

/// Returns a [`Source`] pointing to `<std.supervisor>` containing [`STD_SUPERVISOR_SOURCE`].
pub fn std_supervisor_source() -> Arc<Source> {
    cached_builtin_source!(STD_SUPERVISOR_SOURCE, "<std.supervisor>")
}

/// Returns a [`Source`] pointing to `<std.io>` containing [`STD_IO_SOURCE`].
pub fn std_io_source() -> Arc<Source> {
    cached_builtin_source!(STD_IO_SOURCE, "<std.io>")
}

/// Returns a [`Source`] pointing to `<std.cli>` containing [`STD_CLI_SOURCE`].
pub fn std_cli_source() -> Arc<Source> {
    cached_builtin_source!(STD_CLI_SOURCE, "<std.cli>")
}

/// Returns a [`Source`] pointing to `<std.term>` containing [`STD_TERM_SOURCE`].
pub fn std_term_source() -> Arc<Source> {
    cached_builtin_source!(STD_TERM_SOURCE, "<std.term>")
}

/// Returns a [`Source`] pointing to `<std.path>` containing [`STD_PATH_SOURCE`].
pub fn std_path_source() -> Arc<Source> {
    cached_builtin_source!(STD_PATH_SOURCE, "<std.path>")
}

/// Returns a [`Source`] pointing to `<std.fmt>` containing [`STD_FMT_SOURCE`].
pub fn std_fmt_source() -> Arc<Source> {
    cached_builtin_source!(STD_FMT_SOURCE, "<std.fmt>")
}

/// Returns a [`Source`] pointing to `<std.pred>` containing [`STD_PRED_SOURCE`].
pub fn std_pred_source() -> Arc<Source> {
    cached_builtin_source!(STD_PRED_SOURCE, "<std.pred>")
}

/// Returns a [`Source`] pointing to `<std.spec>` containing [`STD_SPEC_SOURCE`].
pub fn std_spec_source() -> Arc<Source> {
    cached_builtin_source!(STD_SPEC_SOURCE, "<std.spec>")
}

/// Returns a [`Source`] pointing to `<std.ii>` containing [`STD_II_SOURCE`].
pub fn std_ii_source() -> Arc<Source> {
    cached_builtin_source!(STD_II_SOURCE, "<std.ii>")
}

/// Returns a [`Source`] pointing to `<std.crypto>` containing [`STD_CRYPTO_SOURCE`].
pub fn std_crypto_source() -> Arc<Source> {
    cached_builtin_source!(STD_CRYPTO_SOURCE, "<std.crypto>")
}

/// Returns a [`Source`] pointing to `<std.queue>` containing [`STD_QUEUE_SOURCE`].
pub fn std_queue_source() -> Arc<Source> {
    cached_builtin_source!(STD_QUEUE_SOURCE, "<std.queue>")
}

/// Returns `true` when `path` is a synthetic `<std>` / `<std.*>` source label.
pub(crate) fn is_std_source_path(path: &str) -> bool {
    path == "<std>" || (path.starts_with("<std.") && path.ends_with('>'))
}

/// Individual built-in `std.*` modules, each compiled independently once and
/// cached in its own slot (20 modules total instead of up to `2^20` combined
/// source strings).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(usize)]
pub(crate) enum StdMod {
    Concurrency = 0,
    Json = 1,
    Par = 2,
    Os = 3,
    Stream = 4,
    Ord = 5,
    Net = 6,
    Grammar = 7,
    Map = 8,
    Supervisor = 9,
    Io = 10,
    Cli = 11,
    Term = 12,
    Path = 13,
    Fmt = 14,
    Pred = 15,
    Spec = 16,
    II = 17,
    Crypto = 18,
    Queue = 19,
}

impl StdMod {
    pub(crate) const ALL: [StdMod; 20] = [
        StdMod::Concurrency,
        StdMod::Json,
        StdMod::Par,
        StdMod::Os,
        StdMod::Stream,
        StdMod::Ord,
        StdMod::Net,
        StdMod::Grammar,
        StdMod::Map,
        StdMod::Supervisor,
        StdMod::Io,
        StdMod::Cli,
        StdMod::Term,
        StdMod::Path,
        StdMod::Fmt,
        StdMod::Pred,
        StdMod::Spec,
        StdMod::II,
        StdMod::Crypto,
        StdMod::Queue,
    ];

    pub(crate) fn raw_source(self) -> &'static str {
        match self {
            StdMod::Concurrency => STD_CONCURRENCY_SOURCE,
            StdMod::Json => STD_JSON_SOURCE,
            StdMod::Par => STD_PAR_SOURCE,
            StdMod::Os => STD_OS_SOURCE,
            StdMod::Stream => STD_STREAM_SOURCE,
            StdMod::Ord => STD_ORD_SOURCE,
            StdMod::Net => STD_NET_SOURCE,
            StdMod::Grammar => STD_GRAMMAR_SOURCE,
            StdMod::Map => STD_MAP_SOURCE,
            StdMod::Supervisor => STD_SUPERVISOR_SOURCE,
            StdMod::Io => STD_IO_SOURCE,
            StdMod::Cli => STD_CLI_SOURCE,
            StdMod::Term => STD_TERM_SOURCE,
            StdMod::Path => STD_PATH_SOURCE,
            StdMod::Fmt => STD_FMT_SOURCE,
            StdMod::Pred => STD_PRED_SOURCE,
            StdMod::Spec => STD_SPEC_SOURCE,
            StdMod::II => STD_II_SOURCE,
            StdMod::Crypto => STD_CRYPTO_SOURCE,
            StdMod::Queue => STD_QUEUE_SOURCE,
        }
    }

    pub(crate) fn submod_name(self) -> &'static str {
        match self {
            StdMod::Concurrency => "concurrency",
            StdMod::Json => "json",
            StdMod::Par => "par",
            StdMod::Os => "os",
            StdMod::Stream => "stream",
            StdMod::Ord => "ord",
            StdMod::Net => "net",
            StdMod::Grammar => "grammar",
            StdMod::Map => "map",
            StdMod::Supervisor => "supervisor",
            StdMod::Io => "io",
            StdMod::Cli => "cli",
            StdMod::Term => "term",
            StdMod::Path => "path",
            StdMod::Fmt => "fmt",
            StdMod::Pred => "pred",
            StdMod::Spec => "spec",
            StdMod::II => "ii",
            StdMod::Crypto => "crypto",
            StdMod::Queue => "queue",
        }
    }

    pub(crate) fn canonical_name(self) -> &'static str {
        match self {
            StdMod::Concurrency => "std.concurrency",
            StdMod::Json => "std.json",
            StdMod::Par => "std.par",
            StdMod::Os => "std.os",
            StdMod::Stream => "std.stream",
            StdMod::Ord => "std.ord",
            StdMod::Net => "std.net",
            StdMod::Grammar => "std.grammar",
            StdMod::Map => "std.map",
            StdMod::Supervisor => "std.supervisor",
            StdMod::Io => "std.io",
            StdMod::Cli => "std.cli",
            StdMod::Term => "std.term",
            StdMod::Path => "std.path",
            StdMod::Fmt => "std.fmt",
            StdMod::Pred => "std.pred",
            StdMod::Spec => "std.spec",
            StdMod::II => "std.ii",
            StdMod::Crypto => "std.crypto",
            StdMod::Queue => "std.queue",
        }
    }

    pub(crate) fn source(self) -> Arc<Source> {
        match self {
            StdMod::Concurrency => std_concurrency_source(),
            StdMod::Json => std_json_source(),
            StdMod::Par => std_par_source(),
            StdMod::Os => std_os_source(),
            StdMod::Stream => std_stream_source(),
            StdMod::Ord => std_ord_source(),
            StdMod::Net => std_net_source(),
            StdMod::Grammar => std_grammar_source(),
            StdMod::Map => std_map_source(),
            StdMod::Supervisor => std_supervisor_source(),
            StdMod::Io => std_io_source(),
            StdMod::Cli => std_cli_source(),
            StdMod::Term => std_term_source(),
            StdMod::Path => std_path_source(),
            StdMod::Fmt => std_fmt_source(),
            StdMod::Pred => std_pred_source(),
            StdMod::Spec => std_spec_source(),
            StdMod::II => std_ii_source(),
            StdMod::Crypto => std_crypto_source(),
            StdMod::Queue => std_queue_source(),
        }
    }

    /// Returns the requested `std.*` modules in deterministic topological order
    /// (`Queue` before `Concurrency` before `Supervisor`, `Os` before `Cli`,
    /// `Pred` before `Spec`, `Json` before `II`).
    pub(crate) fn from_needs(needs: StdNeeds) -> Vec<StdMod> {
        let needs = needs.with_transitive();
        let mut out = Vec::new();
        if needs.queue {
            out.push(StdMod::Queue);
        }
        if needs.concurrency {
            out.push(StdMod::Concurrency);
        }
        if needs.json {
            out.push(StdMod::Json);
        }
        if needs.par {
            out.push(StdMod::Par);
        }
        if needs.os {
            out.push(StdMod::Os);
        }
        if needs.stream {
            out.push(StdMod::Stream);
        }
        if needs.ord {
            out.push(StdMod::Ord);
        }
        if needs.net {
            out.push(StdMod::Net);
        }
        if needs.grammar {
            out.push(StdMod::Grammar);
        }
        if needs.map {
            out.push(StdMod::Map);
        }
        if needs.supervisor {
            out.push(StdMod::Supervisor);
        }
        if needs.io {
            out.push(StdMod::Io);
        }
        if needs.cli {
            out.push(StdMod::Cli);
        }
        if needs.term {
            out.push(StdMod::Term);
        }
        if needs.path {
            out.push(StdMod::Path);
        }
        if needs.fmt {
            out.push(StdMod::Fmt);
        }
        if needs.pred {
            out.push(StdMod::Pred);
        }
        if needs.spec {
            out.push(StdMod::Spec);
        }
        if needs.ii {
            out.push(StdMod::II);
        }
        if needs.crypto {
            out.push(StdMod::Crypto);
        }
        out
    }
}

/// Lazily selected built-in `std.*` submodules referenced by a script or module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct StdNeeds {
    pub concurrency: bool,
    pub json: bool,
    pub par: bool,
    pub os: bool,
    pub stream: bool,
    pub ord: bool,
    pub net: bool,
    pub grammar: bool,
    pub map: bool,
    pub supervisor: bool,
    pub io: bool,
    pub cli: bool,
    pub term: bool,
    pub path: bool,
    pub fmt: bool,
    pub pred: bool,
    pub spec: bool,
    pub ii: bool,
    pub crypto: bool,
    pub queue: bool,
}

impl StdNeeds {
    /// Expands transitive dependencies between `std.*` submodules (for example,
    /// `std.supervisor` requires `std.concurrency`, `std.concurrency` requires
    /// `std.queue`, `std.cli` requires `std.os` for `Os-Args`, `std.spec`
    /// requires `std.pred` for `Accepts`, and `std.ii` requires `std.json` for
    /// `Json`).
    pub(crate) fn with_transitive(mut self) -> Self {
        if self.supervisor {
            self.concurrency = true;
        }
        if self.concurrency {
            self.queue = true;
        }
        if self.cli {
            self.os = true;
        }
        if self.spec {
            self.pred = true;
        }
        if self.ii {
            self.json = true;
        }
        self
    }

    pub(crate) fn any(self) -> bool {
        self.concurrency
            || self.json
            || self.par
            || self.os
            || self.stream
            || self.ord
            || self.net
            || self.grammar
            || self.map
            || self.supervisor
            || self.io
            || self.cli
            || self.term
            || self.path
            || self.fmt
            || self.pred
            || self.spec
            || self.ii
            || self.crypto
            || self.queue
    }

    pub(crate) fn difference(self, loaded: Self) -> Self {
        Self {
            concurrency: self.concurrency && !loaded.concurrency,
            json: self.json && !loaded.json,
            par: self.par && !loaded.par,
            os: self.os && !loaded.os,
            stream: self.stream && !loaded.stream,
            ord: self.ord && !loaded.ord,
            net: self.net && !loaded.net,
            grammar: self.grammar && !loaded.grammar,
            map: self.map && !loaded.map,
            supervisor: self.supervisor && !loaded.supervisor,
            io: self.io && !loaded.io,
            cli: self.cli && !loaded.cli,
            term: self.term && !loaded.term,
            path: self.path && !loaded.path,
            fmt: self.fmt && !loaded.fmt,
            pred: self.pred && !loaded.pred,
            spec: self.spec && !loaded.spec,
            ii: self.ii && !loaded.ii,
            crypto: self.crypto && !loaded.crypto,
            queue: self.queue && !loaded.queue,
        }
    }

    pub(crate) fn union(self, other: Self) -> Self {
        Self {
            concurrency: self.concurrency || other.concurrency,
            json: self.json || other.json,
            par: self.par || other.par,
            os: self.os || other.os,
            stream: self.stream || other.stream,
            ord: self.ord || other.ord,
            net: self.net || other.net,
            grammar: self.grammar || other.grammar,
            map: self.map || other.map,
            supervisor: self.supervisor || other.supervisor,
            io: self.io || other.io,
            cli: self.cli || other.cli,
            term: self.term || other.term,
            path: self.path || other.path,
            fmt: self.fmt || other.fmt,
            pred: self.pred || other.pred,
            spec: self.spec || other.spec,
            ii: self.ii || other.ii,
            crypto: self.crypto || other.crypto,
            queue: self.queue || other.queue,
        }
    }

    pub(crate) fn singles(self) -> [(bool, Self); 20] {
        [
            (self.queue, Self { queue: true, ..Self::default() }),
            (
                self.concurrency,
                Self {
                    queue: true,
                    concurrency: true,
                    ..Self::default()
                },
            ),
            (self.json, Self { json: true, ..Self::default() }),
            (self.par, Self { par: true, ..Self::default() }),
            (self.os, Self { os: true, ..Self::default() }),
            (self.stream, Self { stream: true, ..Self::default() }),
            (self.ord, Self { ord: true, ..Self::default() }),
            (self.net, Self { net: true, ..Self::default() }),
            (self.grammar, Self { grammar: true, ..Self::default() }),
            (self.map, Self { map: true, ..Self::default() }),
            (
                self.supervisor,
                Self {
                    queue: true,
                    concurrency: true,
                    supervisor: true,
                    ..Self::default()
                },
            ),
            (self.io, Self { io: true, ..Self::default() }),
            (
                self.cli,
                Self {
                    os: true,
                    cli: true,
                    ..Self::default()
                },
            ),
            (self.term, Self { term: true, ..Self::default() }),
            (self.path, Self { path: true, ..Self::default() }),
            (self.fmt, Self { fmt: true, ..Self::default() }),
            (self.pred, Self { pred: true, ..Self::default() }),
            (
                self.spec,
                Self {
                    pred: true,
                    spec: true,
                    ..Self::default()
                },
            ),
            (
                self.ii,
                Self {
                    json: true,
                    ii: true,
                    ..Self::default()
                },
            ),
            (self.crypto, Self { crypto: true, ..Self::default() }),
        ]
    }

    #[cfg(feature = "std")]
    pub(crate) fn cache_key(self) -> u32 {
        (u32::from(self.concurrency))
            | (u32::from(self.json) << 1)
            | (u32::from(self.par) << 2)
            | (u32::from(self.os) << 3)
            | (u32::from(self.stream) << 4)
            | (u32::from(self.ord) << 5)
            | (u32::from(self.net) << 6)
            | (u32::from(self.grammar) << 7)
            | (u32::from(self.map) << 8)
            | (u32::from(self.supervisor) << 9)
            | (u32::from(self.io) << 10)
            | (u32::from(self.cli) << 11)
            | (u32::from(self.term) << 12)
            | (u32::from(self.path) << 13)
            | (u32::from(self.fmt) << 14)
            | (u32::from(self.pred) << 15)
            | (u32::from(self.spec) << 16)
            | (u32::from(self.ii) << 17)
            | (u32::from(self.crypto) << 18)
            | (u32::from(self.queue) << 19)
    }
}

/// Detects lazily required built-in `std.*` submodules in a single linear pass
/// over `tokens.item`.
pub(crate) fn tokens_std_needs(tokens: &Spanned<Tokens>) -> StdNeeds {
    let toks = &tokens.item;
    let mut needs = StdNeeds::default();
    for (i, tok) in toks.iter().enumerate() {
        match &tok.item {
            Token::Iden(id) => {
                match id.as_str() {
                    "std" => {
                        if let (Some(t1), Some(t2)) = (toks.get(i + 1), toks.get(i + 2)) {
                            if matches!(&t1.item, Token::Op(op, _) if op == ".") {
                                if let Token::Iden(submod) = &t2.item {
                                    match submod.as_str() {
                                        "concurrency" => needs.concurrency = true,
                                        "json" => needs.json = true,
                                        "par" => needs.par = true,
                                        "os" => needs.os = true,
                                        "stream" => needs.stream = true,
                                        "ord" => needs.ord = true,
                                        "net" => needs.net = true,
                                        "grammar" => needs.grammar = true,
                                        "map" => needs.map = true,
                                        "supervisor" => needs.supervisor = true,
                                        "io" => needs.io = true,
                                        "cli" => needs.cli = true,
                                        "term" => needs.term = true,
                                        "path" => needs.path = true,
                                        "fmt" => needs.fmt = true,
                                        "pred" => needs.pred = true,
                                        "spec" => needs.spec = true,
                                        "ii" => needs.ii = true,
                                        "crypto" => needs.crypto = true,
                                        "queue" => needs.queue = true,
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                    "json-parse"
                    | "json-parse-exact"
                    | "json-parse-strict"
                    | "json-parse-exact-strict"
                    | "json-stringify"
                    | "json-stringify-pretty"
                    | "json-stringify-strict"
                    | "json-stringify-pretty-strict" => {
                        needs.json = true;
                    }
                    "ii-parse"
                    | "ii-stringify"
                    | "ii-stringify-pretty"
                    | "ii-try-stringify"
                    | "ii-try-stringify-pretty"
                    | "ii-format" => {
                        needs.ii = true;
                    }
                    "grammar" | "actions" | "__grammar-group-made" => {
                        needs.grammar = true;
                    }
                    s if s.starts_with("grammar-parse")
                        || s.starts_with("grammar-trace")
                        || s.starts_with("grammar-scan-spans")
                        || s.starts_with("__grammar-typed-") =>
                    {
                        needs.grammar = true;
                    }
                    _ => {}
                }
            }
            Token::Label(l) => match l.as_str() {
                "Json"
                | "Json-Null"
                | "Json-Bool"
                | "Json-Int"
                | "Json-Num"
                | "Json-Float"
                | "Json-Rat"
                | "Json-Str"
                | "Json-Arr"
                | "Json-Obj" => {
                    needs.json = true;
                }
                "II"
                | "II-Unit"
                | "II-Bool"
                | "II-Int"
                | "II-Rat"
                | "II-Float"
                | "II-Str"
                | "II-Keyword"
                | "II-List"
                | "II-Map"
                | "II-Set"
                | "II-Record"
                | "II-Some"
                | "II-None"
                | "II-Tag" => {
                    needs.ii = true;
                }
                "Exec-Proc"
                | "Exec-Proc-Batch"
                | "Exec-Proc-Batch-Opts"
                | "Exec-Shell"
                | "Exec"
                | "Exec-Interactive"
                | "Batch-Opts"
                | "Proc-Cwd"
                | "Cwd-Path"
                | "Cwd-Dir"
                | "Proc-Stdin"
                | "Stdin-Bytes"
                | "Stdin-Secret"
                | "Proc-Req"
                | "Proc-Output"
                | "Proc-Error"
                | "Proc-Denied"
                | "Proc-Spawn-Failed"
                | "Proc-Timeout"
                | "Proc-Output-Limit"
                | "Proc-Io-Error"
                | "Fs-Entry-Kind"
                | "Fs-File"
                | "Fs-Dir"
                | "Fs-Symlink"
                | "Fs-Fifo"
                | "Fs-Socket"
                | "Fs-Char-Dev"
                | "Fs-Block-Dev"
                | "Fs-Other"
                | "Fs-Stat"
                | "Os-Uid-Info"
                | "Dir-Cap"
                | "Dir-Lookup"
                | "Dir-Caps"
                | "Dir-Write-Bytes-Sync"
                | "Dir-Open-Sub"
                | "Dir-Downgrade-Ro"
                | "Dir-Stat"
                | "Dir-Walk-Entry"
                | "Dir-Walk-Entries"
                | "Read-All-Env"
                | "Dir-Readlink"
                | "Dir-Sha256-Hex"
                | "Dir-Sha256-Bytes"
                | "Dir-Remove-Temp"
                | "Mktemp-Dir"
                | "Dir-Path"
                | "Write-Opts"
                | "Dir-Write-Data"
                | "Write-Bytes"
                | "Write-Secret"
                | "Dir-Write-Req"
                | "Dir-Mode-Req"
                | "Interactive-Proc-Req"
                | "Dir-Symlink-Req"
                | "Dir-Rename-Req" => {
                    needs.os = true;
                }
                "Tcp-Open"
                | "Tcp-Write"
                | "Tcp-Try-Read"
                | "Tcp-Close"
                | "Tcp-Read"
                | "Tcp-Data"
                | "Tcp-Eof"
                | "Tcp-Would-Block"
                | "Tcp-Err"
                | "Tcp-Read-Str"
                | "Tcp-Str-Data"
                | "Tcp-Str-Eof"
                | "Tcp-Str-Would-Block"
                | "Tcp-Str-Err"
                | "Tcp-Target"
                | "Tcp-Write-Data"
                | "Tcp-Bytes"
                | "Tcp-Secret"
                | "Tcp-Write-Req"
                | "Tcp-Read-Req" => {
                    needs.net = true;
                }
                "Parse-Node"
                | "Span-Node"
                | "Parse-Error"
                | "Grammar-Opts"
                | "Line-Index"
                | "Source-Loc"
                | "Scan-Span"
                | "Span-Diagnostic"
                | "Action-Ctx"
                | "Span-Action-Ctx"
                | "Action-Env-Ctx" => {
                    needs.grammar = true;
                }
                "Map-Select-Spec" | "Map-Selected" | "Map-Selected-All" => {
                    needs.map = true;
                }
                "Stream-Step" | "Sink" => {
                    needs.stream = true;
                }
                "Ord-Spec" => {
                    needs.ord = true;
                }
                "Restart-Strategy"
                | "One-For-One"
                | "One-For-All"
                | "Rest-For-One"
                | "Child-Policy"
                | "Permanent"
                | "Transient"
                | "Temporary"
                | "Child-Spec"
                | "Supervisor-Opts"
                | "Child-Outcome"
                | "Child-Ok"
                | "Child-Failed"
                | "Child-Cancelled"
                | "Supervisor-Report" => {
                    needs.supervisor = true;
                }
                "Flag-Spec"
                | "Opt-Spec"
                | "Arg-Spec"
                | "Cmd-Info"
                | "Cmd-Spec"
                | "Parsed-Cli"
                | "Cli-Outcome"
                | "Cli-Ok"
                | "Cli-Help"
                | "Cli-Version"
                | "Cli-Err" => {
                    needs.cli = true;
                }
                "Term-Key"
                | "Term-Event"
                | "Dirty-Step"
                | "No-Redraw"
                | "Redraw"
                | "Quit"
                | "Key-Char"
                | "Key-Enter"
                | "Key-Esc"
                | "Key-Tab"
                | "Key-Backtab"
                | "Key-Backspace"
                | "Key-Delete"
                | "Key-Up"
                | "Key-Down"
                | "Key-Left"
                | "Key-Right"
                | "Key-Home"
                | "Key-End"
                | "Key-Page-Up"
                | "Key-Page-Down"
                | "Key-Ctrl"
                | "Key-Alt"
                | "Key-F"
                | "Key-Unknown"
                | "Ev-Key"
                | "Ev-Resize"
                | "Ev-Timeout"
                | "Ev-Eof" => {
                    needs.term = true;
                }
                "Int-Range" => {
                    needs.pred = true;
                }
                "Spec" | "Spec-Problem" | "Spec-Report" | "Keys-Spec" => {
                    needs.spec = true;
                }
                "Read-Password" | "Read-Password-Secret" => {
                    needs.io = true;
                }
                _ => {}
            },
            _ => {}
        }
    }
    needs.with_transitive()
}

pub(crate) fn module_std_needs(module: &Module) -> StdNeeds {
    let mut needs = match Lexer::lex(Arc::clone(module.source())) {
        Ok(tokens) => tokens_std_needs(&tokens),
        Err(_) => StdNeeds::default(),
    };
    for child in module.children() {
        needs = needs.union(module_std_needs(child));
    }
    needs
}

/// Splits a `std-*.kk` source into `(top_level_prefix, inner_std_mod_body)` so
/// multiple lazily requested `std.*` submodules combine cleanly inside a single
/// `std = module do ... end` record with full `nested_module_schemes` support.
fn split_std_mod_source(src: &str) -> (&str, &str) {
    let marker = "std = module do";
    let start = src
        .find(marker)
        .expect("built-in std module must declare `std = module do ... end`");
    let prefix = &src[..start];
    let after_open = &src[start + marker.len()..];
    let end = after_open
        .rfind("\nend")
        .expect("built-in std module must close `std = module do ... end`");
    (prefix, &after_open[..end])
}

pub(crate) fn build_combined_std_source(needs: StdNeeds) -> Arc<Source> {
    let mut mods = StdMod::from_needs(needs);
    if mods.len() == 1 {
        return mods[0].source();
    }
    // Emit `std.map` last so `map = module do ... end` inside the combined
    // `std = module do ... end` block never shadows the prelude's list `map`
    // function for sibling stdlib modules compiled in the same block.
    if let Some(idx) = mods.iter().position(|&m| m == StdMod::Map) {
        let map_mod = mods.remove(idx);
        mods.push(map_mod);
    }
    let mut prefixes = String::new();
    let mut bodies = String::new();
    for m in mods {
        let (pre, body) = split_std_mod_source(m.raw_source());
        prefixes.push_str(pre);
        prefixes.push('\n');
        bodies.push_str(body);
        bodies.push('\n');
    }
    let mut combined = String::with_capacity(prefixes.len() + bodies.len() + 32);
    combined.push_str(&prefixes);
    combined.push_str("\nstd = module do\n");
    combined.push_str(&bodies);
    combined.push_str("\nend\n");
    Source::builtin_std(&combined, "<std>")
}

/// Parses and caches `prelude.kk` together with any requested lazy `std.*`
/// submodules so scripts referencing `std.concurrency`, `std.json`, `std.par`,
/// `std.os`, `std.stream`, or `std.ord` pay zero repeated parse/expand cost.
pub(crate) fn parse_prelude_with_std(
    needs: StdNeeds,
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    if !needs.any() {
        return parse_prelude(symbols);
    }

    #[cfg(feature = "std")]
    if symbols.is_empty() {
        use std::sync::{Mutex, OnceLock};
        struct CachedPreludeWithStd {
            stmts: Vec<Spanned<AST>>,
            macros: MacroModule,
            symbols: HashMap<String, SharedSymbol>,
        }
        static CACHES: OnceLock<Mutex<BTreeMap<u32, Arc<CachedPreludeWithStd>>>> = OnceLock::new();
        let cache = CACHES.get_or_init(|| Mutex::new(BTreeMap::new()));
        let key = needs.cache_key();
        let existing = cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&key)
            .cloned();
        let cached = if let Some(hit) = existing {
            hit
        } else {
            let mut syms = HashMap::new();
            let (mut stmts, mut macros) = parse_prelude(&mut syms)
                .expect("built-in prelude.kk must always lex, expand, and parse cleanly");
            let std_src = build_combined_std_source(needs);
            let std_tokens =
                Lexer::lex(std_src).expect("built-in std module must lex cleanly");
            let std_tree =
                Reader::read(std_tokens).expect("built-in std module must read cleanly");
            let (std_expanded, std_macros) = Expander::expand_with_env(std_tree, &macros)
                .expect("built-in std module must expand cleanly");
            merge_macro_modules(&mut macros, &std_macros);
            let std_parsed = Parser::parse_with_symbols(std_expanded, &mut syms)
                .expect("built-in std module must parse cleanly");
            stmts.extend(AST::into_block_stmts(std_parsed));
            let built = Arc::new(CachedPreludeWithStd {
                stmts,
                macros,
                symbols: syms,
            });
            let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
            Arc::clone(guard.entry(key).or_insert(built))
        };
        *symbols = cached.symbols.clone();
        return Ok((cached.stmts.clone(), cached.macros.clone()));
    }

    let (mut stmts, mut macros) = parse_prelude(symbols)?;
    let std_src = build_combined_std_source(needs);
    let std_tokens = Lexer::lex(std_src)?;
    let std_tree = Reader::read(std_tokens)?;
    let (std_expanded, std_macros) = Expander::expand_with_env(std_tree, &macros)?;
    merge_macro_modules(&mut macros, &std_macros);
    let std_parsed = Parser::parse_with_symbols(std_expanded, symbols)?;
    stmts.extend(AST::into_block_stmts(std_parsed));
    Ok((stmts, macros))
}

/// Recursively merges exported macros and submodules from `src` into `dst`.
pub(crate) fn merge_macro_modules(dst: &mut MacroModule, src: &MacroModule) {
    for (name, mac) in &src.macros {
        dst.macros.insert(name.clone(), mac.clone());
    }
    for (sub_name, sub_mod) in &src.submodules {
        let entry = dst.submodules.entry(sub_name.clone()).or_default();
        merge_macro_modules(entry, sub_mod);
    }
}

/// Builds the combined inherited [`MacroModule`] from an optional prelude
/// [`ModuleInterface`] and any lazily loaded built-in `std.*` modules,
/// borrowing `&prelude_iface.macros` directly whenever `std_mods` contribute
/// no macros.
pub(crate) fn build_inherited_macros_from_iface<'a>(
    prelude_iface: Option<&'a ModuleInterface>,
    std_mods: &[(StdMod, Arc<CompiledModule>)],
) -> alloc::borrow::Cow<'a, MacroModule> {
    let std_has_macros = std_mods
        .iter()
        .any(|(_, cm)| !cm.interface.macros.macros.is_empty() || !cm.interface.macros.submodules.is_empty());
    if !std_has_macros {
        if let Some(p) = prelude_iface {
            return alloc::borrow::Cow::Borrowed(&p.macros);
        }
        return alloc::borrow::Cow::Owned(MacroModule::default());
    }
    let mut macros = prelude_iface.map(|p| p.macros.clone()).unwrap_or_default();
    for (_, cm) in std_mods {
        if !cm.interface.macros.macros.is_empty() || !cm.interface.macros.submodules.is_empty() {
            merge_macro_modules(&mut macros, &cm.interface.macros);
        }
    }
    alloc::borrow::Cow::Owned(macros)
}

/// Builds the combined inherited [`MacroModule`] from an optional pre-compiled
/// prelude snapshot and any lazily loaded built-in `std.*` modules.
pub(crate) fn build_inherited_macros(
    prelude_mod: Option<&CompiledModule>,
    std_mods: &[(StdMod, Arc<CompiledModule>)],
) -> MacroModule {
    build_inherited_macros_from_iface(prelude_mod.map(|p| &p.interface), std_mods).into_owned()
}

/// Expands and parses [`PRELUDE_SOURCE`] into its AST statements and exported
/// [`MacroModule`], interning symbols into `symbols`.
///
/// Under the default `std` feature, the parsed prelude AST, symbol table, and
/// compiled macro environment are cached once in a [`std::sync::OnceLock`] so
/// repeated compilations, REPL queries, and host evaluations avoid re-lexing
/// and re-expanding `prelude.kk`.
pub(crate) fn parse_prelude(
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    #[cfg(feature = "std")]
    if symbols.is_empty() {
        use std::sync::OnceLock;
        struct CachedPrelude {
            stmts: Vec<Spanned<AST>>,
            macros: MacroModule,
            symbols: HashMap<String, SharedSymbol>,
        }
        static CACHE: OnceLock<CachedPrelude> = OnceLock::new();
        let cached = CACHE.get_or_init(|| {
            let mut syms = HashMap::new();
            let (stmts, macros) = parse_prelude_uncached(&mut syms)
                .expect("built-in prelude.kk must always lex, expand, and parse cleanly");
            CachedPrelude {
                stmts,
                macros,
                symbols: syms,
            }
        });
        *symbols = cached.symbols.clone();
        return Ok((cached.stmts.clone(), cached.macros.clone()));
    }

    parse_prelude_uncached(symbols)
}

fn parse_prelude_uncached(
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Result<(Vec<Spanned<AST>>, MacroModule), Syntax> {
    let tokens = Lexer::lex(prelude_source())?;
    let tree = Reader::read(tokens)?;
    let (expanded, macros) = Expander::expand_with_env(tree, &MacroModule::default())?;
    let parsed = Parser::parse_with_symbols(expanded, symbols)?;
    let stmts = AST::into_block_stmts(parsed);
    Ok((stmts, macros))
}

/// Builds the combined AST for a multi-file [`Module`] tree with optional
/// standard prelude, user-macro policy, and top-level host global bindings.
pub(crate) fn build_module_ast_with_options(
    module: &Module,
    use_prelude: bool,
    global_names: &[String],
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    build_module_ast_with_full_options(module, use_prelude, true, global_names)
}

pub(crate) fn build_module_ast_with_full_options(
    module: &Module,
    use_prelude: bool,
    allow_user_macros: bool,
    global_names: &[String],
) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
    let std_needs = if use_prelude {
        module_std_needs(module)
    } else {
        StdNeeds::default()
    };
    let mut symbols = HashMap::new();
    let (mut stmts, inherited_macros) = if use_prelude {
        parse_prelude_with_std(std_needs, &mut symbols)?
    } else {
        (Vec::new(), MacroModule::default())
    };

    let (mod_ast, _) =
        build_module_block_with_options(module, &inherited_macros, &mut symbols, allow_user_macros)?;
    let mod_span = mod_ast.span.clone();

    let combined = if use_prelude {
        append_host_global_rebinds(&mut stmts, global_names, &mut symbols, &mod_span);
        stmts.extend(AST::into_block_stmts(mod_ast));
        Spanned::new(AST::Base(Base::Block(stmts)), mod_span)
    } else {
        mod_ast
    };

    Ok((
        wrap_ast_with_globals(combined, global_names, use_prelude, &mut symbols),
        symbols,
    ))
}

/// Synthetic outer-parameter prefix used when `use_prelude` is enabled so
/// prelude bindings neither get broken by nor silently shadow host globals.
pub(crate) const HOST_GLOBAL_PARAM_PREFIX: &str = "__kikko_host_global_";

fn intern_ast_sym(syms: &mut HashMap<String, SharedSymbol>, name: &str) -> SharedSymbol {
    if let Some(&s) = syms.get(name) {
        s
    } else {
        let s = SharedSymbol(syms.len());
        syms.insert(name.to_owned(), s);
        s
    }
}

fn append_host_global_rebinds(
    stmts: &mut Vec<Spanned<AST>>,
    global_names: &[String],
    symbols: &mut HashMap<String, SharedSymbol>,
    span: &crate::common::Span,
) {
    for name in global_names {
        let param_name = format!("{}{}", HOST_GLOBAL_PARAM_PREFIX, name);
        let param_sym = intern_ast_sym(symbols, &param_name);
        let user_sym = intern_ast_sym(symbols, name);
        stmts.push(Spanned::new(
            AST::Base(Base::assign(
                Spanned::new(Pattern::Symbol(user_sym), span.clone()),
                Spanned::new(AST::Base(Base::Symbol(param_sym)), span.clone()),
            )),
            span.clone(),
        ));
    }
}

fn wrap_ast_with_globals(
    body: Spanned<AST>,
    global_names: &[String],
    use_prelude: bool,
    symbols: &mut HashMap<String, SharedSymbol>,
) -> Spanned<AST> {
    if global_names.is_empty() {
        return body;
    }
    let span = body.span.clone();
    let param_sym_for = |syms: &mut HashMap<String, SharedSymbol>, name: &str| {
        if use_prelude {
            let param_name = format!("{}{}", HOST_GLOBAL_PARAM_PREFIX, name);
            intern_ast_sym(syms, &param_name)
        } else {
            intern_ast_sym(syms, name)
        }
    };
    let pat = if global_names.len() == 1 {
        let sym = param_sym_for(symbols, &global_names[0]);
        Spanned::new(Pattern::Symbol(sym), span.clone())
    } else {
        let pats = global_names
            .iter()
            .map(|name| Spanned::new(Pattern::Symbol(param_sym_for(symbols, name)), span.clone()))
            .collect();
        Spanned::new(Pattern::Tuple(pats), span.clone())
    };
    Spanned::new(AST::Lambda(AstLambda::new(pat, body)), span)
}

/// Runs the front-end pipeline on `prelude.kk`, extracting its
/// [`ModuleInterface`] and deferring trait elaboration + bytecode codegen
/// until a script actually links `prelude` at runtime.
#[inline(never)]
fn build_prelude_front() -> CompiledModuleFront {
    compile_module_unit_front(
        prelude_source(),
        "<prelude>",
        false,
        true,
        true,
        &MacroModule::default(),
        &[],
        None,
    )
    .expect("built-in prelude.kk must always lex, expand, parse, and type-check cleanly")
}

#[cfg(feature = "std")]
struct LazyPreludeState {
    interface: Arc<ModuleInterface>,
    init_effects: BTreeSet<crate::common::EffectTag>,
    pending_codegen: std::sync::Mutex<Option<crate::compiler::separate::CompiledModuleCodegen>>,
    compiled: std::sync::OnceLock<Arc<CompiledModule>>,
}

#[cfg(feature = "std")]
fn prelude_lazy_state() -> &'static LazyPreludeState {
    use std::sync::{Mutex, OnceLock};
    static PRELUDE_STATE: OnceLock<LazyPreludeState> = OnceLock::new();
    PRELUDE_STATE.get_or_init(|| {
        let front = build_prelude_front();
        LazyPreludeState {
            interface: Arc::new(front.interface),
            init_effects: front.init_effects,
            pending_codegen: Mutex::new(Some(front.codegen)),
            compiled: OnceLock::new(),
        }
    })
}

/// Returns the cached [`ModuleInterface`] of `prelude.kk` without running
/// prelude trait elaboration, bytecode generation, or CFG verification.
///
/// Used by `typecheck_with_prelude`, `Host::check_source`, `kk check`,
/// `kk lsp`, `kk doc`, and self-contained scripts that prune `prelude`.
pub(crate) fn cached_prelude_interface() -> Arc<ModuleInterface> {
    #[cfg(feature = "std")]
    {
        Arc::clone(&prelude_lazy_state().interface)
    }
    #[cfg(not(feature = "std"))]
    {
        Arc::new(build_prelude_front().interface)
    }
}

/// Returns the pre-compiled [`CompiledModule`] snapshot of `prelude.kk`.
///
/// Under `feature = "std"`, Stage 1 (front-end + typecheck) and Stage 2
/// (trait elaboration + bytecode compilation + verification) each run at most
/// once per process, and Stage 2 frees the intermediate SST/TraitPlan
/// immediately upon completion.
pub(crate) fn cached_prelude_module() -> Arc<CompiledModule> {
    #[cfg(feature = "std")]
    {
        let state = prelude_lazy_state();
        Arc::clone(state.compiled.get_or_init(|| {
            let codegen = state
                .pending_codegen
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("prelude Stage 2 codegen runs exactly once inside OnceLock");
            let init_lambda = finish_compiled_module_codegen(codegen)
                .expect("built-in prelude.kk must always elaborate and verify cleanly");
            Arc::new(CompiledModule {
                interface: (*state.interface).clone(),
                init_lambda,
                init_effects: state.init_effects.clone(),
            })
        }))
    }
    #[cfg(not(feature = "std"))]
    {
        let front = build_prelude_front();
        let init_lambda = finish_compiled_module_codegen(front.codegen)
            .expect("built-in prelude.kk must always elaborate and verify cleanly");
        Arc::new(CompiledModule {
            interface: front.interface,
            init_lambda,
            init_effects: front.init_effects,
        })
    }
}

/// Owns the cached prelude interface and any intra-std dependency needed when
/// compiling or inspecting a built-in `std.*` module independently.
struct StdModDepOwners {
    prelude_iface: Arc<ModuleInterface>,
    extra_dep: Option<Arc<CompiledModule>>,
}

impl StdModDepOwners {
    fn load(which: StdMod) -> Self {
        let prelude_iface = cached_prelude_interface();
        // Intra-std dependencies compiled independently (never string-concatenated).
        let extra_dep = match which {
            StdMod::Concurrency => Some(cached_std_module(StdMod::Queue)),
            StdMod::Supervisor => Some(cached_std_module(StdMod::Concurrency)),
            StdMod::Cli => Some(cached_std_module(StdMod::Os)),
            StdMod::Spec => Some(cached_std_module(StdMod::Pred)),
            StdMod::II => Some(cached_std_module(StdMod::Json)),
            _ => None,
        };
        Self {
            prelude_iface,
            extra_dep,
        }
    }

    fn dep_inputs(&self, which: StdMod) -> Vec<DepInput<'_>> {
        let mut deps: Vec<DepInput<'_>> = vec![DepInput {
            param_name: format!("{}prelude", DEP_PARAM_PREFIX),
            interface: &self.prelude_iface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: prelude_source(),
                only_fields: None,
            },
        }];
        if let Some(ref extra) = self.extra_dep {
            match which {
                StdMod::Concurrency => {
                    deps.push(DepInput {
                        param_name: format!("{}std_queue", DEP_PARAM_PREFIX),
                        interface: &extra.interface,
                        kind: DepBindingKind::BindNestedAs {
                            local_name: "queue".to_string(),
                            field_path: vec!["std".to_string(), "queue".to_string()],
                            span_source: std_queue_source(),
                        },
                    });
                }
                StdMod::Supervisor => {
                    deps.push(DepInput {
                        param_name: format!("{}std_concurrency", DEP_PARAM_PREFIX),
                        interface: &extra.interface,
                        kind: DepBindingKind::BindNestedAs {
                            local_name: "concurrency".to_string(),
                            field_path: vec!["std".to_string(), "concurrency".to_string()],
                            span_source: std_concurrency_source(),
                        },
                    });
                }
                StdMod::Cli => {
                    let os_top_fields: Vec<String> = extra
                        .interface
                        .value_schemes
                        .keys()
                        .filter(|k| k.as_str() != "std")
                        .cloned()
                        .collect();
                    deps.push(DepInput {
                        param_name: format!("{}std_os", DEP_PARAM_PREFIX),
                        interface: &extra.interface,
                        kind: DepBindingKind::OpenTopLevel {
                            span_source: std_os_source(),
                            only_fields: Some(os_top_fields),
                        },
                    });
                }
                StdMod::Spec => {
                    deps.push(DepInput {
                        param_name: format!("{}std_pred", DEP_PARAM_PREFIX),
                        interface: &extra.interface,
                        kind: DepBindingKind::BindNestedAs {
                            local_name: "pred".to_string(),
                            field_path: vec!["std".to_string(), "pred".to_string()],
                            span_source: std_pred_source(),
                        },
                    });
                }
                StdMod::II => {
                    let json_top_fields: Vec<String> = extra
                        .interface
                        .value_schemes
                        .keys()
                        .filter(|k| k.as_str() != "std")
                        .cloned()
                        .collect();
                    deps.push(DepInput {
                        param_name: format!("{}std_json", DEP_PARAM_PREFIX),
                        interface: &extra.interface,
                        kind: DepBindingKind::OpenTopLevel {
                            span_source: std_json_source(),
                            only_fields: Some(json_top_fields),
                        },
                    });
                }
                _ => {}
            }
        }
        deps
    }
}

/// Compiles a single built-in `std.*` module independently against the
/// pre-compiled `prelude` snapshot (and any intra-std dependency such as
/// `std.concurrency` for `std.supervisor` or `std.os` for `std.cli`).
#[inline(never)]
fn build_std_module(which: StdMod) -> CompiledModule {
    let dep_owners = StdModDepOwners::load(which);
    let deps = dep_owners.dep_inputs(which);

    compile_module_unit(
        which.source(),
        which.canonical_name(),
        false,
        true,
        true,
        &dep_owners.prelude_iface.macros,
        &deps,
        None,
    )
    .expect("built-in std module must always compile and type-check cleanly")
}

/// Returns the individually cached [`CompiledModule`] for built-in `which`.
///
/// Under `feature = "std"`, each of the 20 `std.*` modules is compiled at most
/// once per process inside its own [`std::sync::OnceLock`].
pub(crate) fn cached_std_module(which: StdMod) -> Arc<CompiledModule> {
    #[cfg(feature = "std")]
    {
        use std::sync::OnceLock;
        static STD_CACHE: [OnceLock<Arc<CompiledModule>>; 20] = [const { OnceLock::new() }; 20];
        Arc::clone(STD_CACHE[which as usize].get_or_init(|| Arc::new(build_std_module(which))))
    }
    #[cfg(not(feature = "std"))]
    {
        Arc::new(build_std_module(which))
    }
}

/// Returns the individually cached [`CompiledModule`]s for every `std.*`
/// submodule requested by `needs` (expanding transitive dependencies).
pub(crate) fn cached_std_modules(needs: StdNeeds) -> Vec<(StdMod, Arc<CompiledModule>)> {
    StdMod::from_needs(needs)
        .into_iter()
        .map(|w| (w, cached_std_module(w)))
        .collect()
}

/// Synthesizes a lightweight `std` root [`ModuleInterface`] combining only the
/// requested individually cached `std.*` submodules.
pub(crate) fn build_std_bundle_interface(
    mods: &[(StdMod, Arc<CompiledModule>)],
) -> ModuleInterface {
    let dep_ids: Vec<(&str, ModuleId)> = mods
        .iter()
        .map(|(w, m)| (w.submod_name(), m.interface.id))
        .collect();
    let bundle_id = ModuleId::compute("<std>", b"<std-bundle>", &dep_ids, false, true, true, &[]);
    let mut bundle = ModuleInterface::empty(bundle_id, "std", true);
    let mut shape_exports = Vec::with_capacity(mods.len());
    let mut all_pure = true;
    let mut any_module_init_mut = false;
    let mut any_escaping_mut_factory = false;

    for (which, compiled) in mods {
        let sub_name = which.submod_name();
        all_pure &= compiled.interface.is_pure_init;
        any_module_init_mut |= compiled.interface.has_module_init_mut;
        any_escaping_mut_factory |= compiled.interface.has_escaping_mut_factory;
        bundle
            .init_effects
            .extend(compiled.interface.init_effects.iter().cloned());

        if let Some(std_iface) = compiled.interface.nested.get("std") {
            if let Some(sub_scheme) = std_iface.value_schemes.get(sub_name) {
                bundle
                    .value_schemes
                    .insert(sub_name.to_string(), sub_scheme.clone());
            }
            if let Some(sub_iface) = std_iface.nested.get(sub_name) {
                let mut detached = sub_iface.clone();
                detached.has_escaping_mut_factory |= compiled.interface.has_escaping_mut_factory;
                if detached.free_var_kinds.is_empty() {
                    detached.free_var_kinds = compiled.interface.free_var_kinds.clone();
                }
                if detached.free_record_constraints.is_empty() {
                    detached.free_record_constraints =
                        compiled.interface.free_record_constraints.clone();
                }
                if detached.free_homogeneous_rows.is_empty() {
                    detached.free_homogeneous_rows =
                        compiled.interface.free_homogeneous_rows.clone();
                }
                if detached.free_lacks_rows.is_empty() {
                    detached.free_lacks_rows = compiled.interface.free_lacks_rows.clone();
                }
                if detached.free_escape_sink_ty_vars.is_empty() {
                    detached.free_escape_sink_ty_vars =
                        compiled.interface.free_escape_sink_ty_vars.clone();
                }
                if detached.free_escape_sink_row_vars.is_empty() {
                    detached.free_escape_sink_row_vars =
                        compiled.interface.free_escape_sink_row_vars.clone();
                }
                if detached.free_dynamic_record_rows.is_empty() {
                    detached.free_dynamic_record_rows =
                        compiled.interface.free_dynamic_record_rows.clone();
                }
                bundle.nested.insert(sub_name.to_string(), detached);
            }
        }
        let sub_shape = compiled
            .interface
            .shape
            .exports
            .iter()
            .find(|(n, _)| n == "std")
            .and_then(|(_, s)| s.as_ref())
            .and_then(|std_shape| {
                std_shape
                    .exports
                    .iter()
                    .find(|(n, _)| n == sub_name)
                    .and_then(|(_, s)| s.clone())
            });
        shape_exports.push((sub_name.to_string(), sub_shape));
    }

    bundle.shape = Arc::new(PortableModuleShape {
        exports: shape_exports,
        type_exports: BTreeSet::new(),
        internal_origins: BTreeMap::new(),
    });
    bundle.is_pure_init = all_pure;
    bundle.has_module_init_mut = any_module_init_mut;
    bundle.has_escaping_mut_factory = any_escaping_mut_factory;
    bundle.refresh_elab_summary();
    bundle.refresh_interface_hash();
    bundle
}

/// Computes a deterministic SHA-256 fingerprint covering [`PRELUDE_SOURCE`]
/// and every built-in `std.*` module source so persistent caches invalidate
/// automatically whenever built-in stdlib sources change.
pub fn builtin_stdlib_fingerprint() -> [u8; 32] {
    fn compute() -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"kikkoscript-builtin-stdlib-v1\0");
        h.update(&(PRELUDE_SOURCE.len() as u64).to_le_bytes());
        h.update(PRELUDE_SOURCE.as_bytes());
        for which in StdMod::ALL {
            let name = which.canonical_name();
            let src = which.source();
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&(src.contents.len() as u64).to_le_bytes());
            h.update(src.contents.as_bytes());
        }
        h.finalize_bytes()
    }
    #[cfg(feature = "std")]
    {
        static DIGEST: std::sync::OnceLock<[u8; 32]> = std::sync::OnceLock::new();
        *DIGEST.get_or_init(compute)
    }
    #[cfg(not(feature = "std"))]
    {
        compute()
    }
}

/// Compiles a single [`Source`] against pre-compiled prelude + individually
/// cached `std.*` modules + optional host globals and type/effect checking.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_source_with_full_options(
    source: Arc<Source>,
    use_prelude: bool,
    allow_user_macros: bool,
    run_typecheck: bool,
    global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
) -> Result<(Arc<Lambda>, Option<InferredType>), Syntax> {
    let user_tokens = Lexer::lex(source)?;
    let std_needs = if use_prelude {
        tokens_std_needs(&user_tokens)
    } else {
        StdNeeds::default()
    };

    let mut all_by_id: HashMap<ModuleId, Arc<CompiledModule>> = HashMap::new();
    let (prelude_iface, prelude_id): (Option<Arc<ModuleInterface>>, Option<ModuleId>) =
        if use_prelude {
            #[cfg(feature = "std")]
            {
                let iface = cached_prelude_interface();
                let id = iface.id;
                (Some(iface), Some(id))
            }
            #[cfg(not(feature = "std"))]
            {
                let p = cached_prelude_module();
                let id = p.interface.id;
                let iface = Arc::new(p.interface.clone());
                all_by_id.insert(id, p);
                (Some(iface), Some(id))
            }
        } else {
            (None, None)
        };
    let std_mods = if use_prelude && std_needs.any() {
        let list = cached_std_modules(std_needs);
        for (_, m) in &list {
            all_by_id.insert(m.interface.id, Arc::clone(m));
        }
        list
    } else {
        Vec::new()
    };
    let std_bundle_iface = if !std_mods.is_empty() {
        Some(build_std_bundle_interface(&std_mods))
    } else {
        None
    };

    let deps = build_dep_inputs_with_prelude_iface(
        prelude_iface.as_deref(),
        &std_mods,
        std_bundle_iface.as_ref(),
        &[],
    );
    let inherited_macros =
        build_inherited_macros_from_iface(prelude_iface.as_deref(), &std_mods);
    let user_tree = Reader::read(user_tokens)?;
    let (user_expanded, _) = Expander::expand_with_options(
        user_tree,
        &inherited_macros,
        false,
        allow_user_macros,
    )?;
    let mut symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(&deps, &user_expanded.span)?;
    let (user_ast, _) = Parser::parse_with_symbols_and_grammars(
        user_expanded,
        &mut symbols,
        external_grammars,
        false,
    )?;
    let std_bundle_id = std_bundle_iface.as_ref().map(|i| i.id);
    let dep_link_builder =
        |active_indices: &[usize]| -> Result<crate::compiler::separate::DepLinkOutput, Syntax> {
            if active_indices.is_empty() {
                return Ok((Vec::new(), Vec::new(), BTreeSet::new()));
            }
            let mut local_by_id = all_by_id.clone();
            if let Some(pid) = prelude_id {
                local_by_id
                    .entry(pid)
                    .or_insert_with(cached_prelude_module);
            }
            let verified_ptrs: HashSet<usize> = local_by_id
                .values()
                .map(|m| Arc::as_ptr(&m.init_lambda) as usize)
                .collect();
            let mut builder = LinkGraphBuilder::with_verified_ptrs(verified_ptrs);
            let mut entry_locals = Vec::with_capacity(active_indices.len());
            for &idx in active_indices {
                let dep_id = deps[idx].interface.id;
                let slot = if std_bundle_id == Some(dep_id) {
                    builder.ensure_std_bundle(&std_mods, &local_by_id)?
                } else if let Some(cm) = local_by_id.get(&dep_id) {
                    builder.ensure_module(cm, &local_by_id, Some(&std_mods), std_bundle_id)?
                } else {
                    return Err(Syntax::error_no_note(&format!(
                        "Linker error: missing compiled module dependency `{}`",
                        deps[idx].param_name
                    )));
                };
                entry_locals.push(slot);
            }
            Ok((builder.finish(), entry_locals, BTreeSet::new()))
        };

    compile_unit_with_deps(
        user_ast,
        symbols,
        &deps,
        &dep_link_builder,
        global_names,
        global_tys,
        host_effect_sigs,
        run_typecheck,
    )
}

/// Statically type-checks a single [`Source`] against pre-compiled prelude +
/// individually cached `std.*` modules + optional host globals/effect sigs.
#[inline(never)]
pub(crate) fn check_source_with_full_options(
    source: Arc<Source>,
    use_prelude: bool,
    allow_user_macros: bool,
    global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
) -> Result<(InferredType, HashSet<crate::common::SpanKey>), Syntax> {
    let user_tokens = Lexer::lex(source)?;
    let std_needs = if use_prelude {
        tokens_std_needs(&user_tokens)
    } else {
        StdNeeds::default()
    };

    let prelude_iface = if use_prelude {
        Some(cached_prelude_interface())
    } else {
        None
    };
    let std_mods = if use_prelude && std_needs.any() {
        cached_std_modules(std_needs)
    } else {
        Vec::new()
    };
    let std_bundle_iface = if !std_mods.is_empty() {
        Some(build_std_bundle_interface(&std_mods))
    } else {
        None
    };

    let deps = build_dep_inputs_with_prelude_iface(
        prelude_iface.as_deref(),
        &std_mods,
        std_bundle_iface.as_ref(),
        &[],
    );
    let inherited_macros =
        build_inherited_macros_from_iface(prelude_iface.as_deref(), &std_mods);
    let user_tree = Reader::read(user_tokens)?;
    let (user_expanded, _) =
        Expander::expand_with_options(user_tree, &inherited_macros, false, allow_user_macros)?;
    let mut symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(&deps, &user_expanded.span)?;
    let (user_ast, _) = Parser::parse_with_symbols_and_grammars(
        user_expanded,
        &mut symbols,
        external_grammars,
        false,
    )?;
    typecheck_unit_with_deps(
        user_ast,
        symbols,
        &deps,
        global_names,
        global_tys,
        host_effect_sigs,
    )
}

/// Compiles a multi-file [`Module`] tree using separate compilation against
/// pre-compiled prelude + individually cached `std.*` modules + optional cache.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_with_full_options(
    module: &Module,
    use_prelude: bool,
    allow_user_macros: bool,
    run_typecheck: bool,
    global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    cache: Option<&mut ModuleCache>,
) -> Result<(Arc<Lambda>, Option<InferredType>), Syntax> {
    compile_module_tree_separate(
        module,
        use_prelude,
        allow_user_macros,
        run_typecheck,
        global_names,
        global_tys,
        host_effect_sigs,
        cache,
    )
}

/// Single-pass variant of [`compile_module_with_full_options`] that also
/// returns `has_module_init_mut` across the root module and all linked
/// dependencies.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_with_full_options_detailed(
    module: &Module,
    use_prelude: bool,
    allow_user_macros: bool,
    run_typecheck: bool,
    global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    cache: Option<&mut ModuleCache>,
) -> Result<(Arc<Lambda>, Option<InferredType>, bool), Syntax> {
    compile_module_tree_separate_detailed(
        module,
        use_prelude,
        allow_user_macros,
        run_typecheck,
        global_names,
        global_tys,
        host_effect_sigs,
        cache,
    )
}

/// Compiles a single [`Source`] with the standard prelude in scope (both
/// runtime bindings and hygienic macros) while preserving exact user source
/// [`Span`](crate::common::Span)s in diagnostics.
pub fn compile_source_with_prelude(source: Arc<Source>) -> Result<Arc<Lambda>, Syntax> {
    let (lambda, _) = compile_source_with_full_options(
        source,
        true,
        true,
        false,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
    )?;
    Ok(lambda)
}

/// Returns the exact polymorphic [`Scheme`](crate::common::Scheme) of every
/// top-level binding defined in `prelude.kk` for `Session` wrapper checking
/// directly from the cached pre-compiled `prelude` snapshot.
pub(crate) fn prelude_binding_schemes() -> HashMap<String, crate::common::Scheme> {
    cached_prelude_interface()
        .value_schemes
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// Statically type-checks `source` against the standard prelude, returning both
/// the inferred type and any `Lit::Decimal` span keys resolved to `Ty::Float`.
pub(crate) fn typecheck_with_prelude_and_floats(
    source: Arc<Source>,
) -> Result<(InferredType, HashSet<crate::common::SpanKey>), Syntax> {
    check_source_with_full_options(source, true, true, &[], &BTreeMap::new(), &BTreeMap::new())
}

/// Result of running the prelude-backed front-end pipeline for IDE/LSP
/// inspection, preserving partial `SST` and symbol schemes even when static
/// type-checking fails on a later statement.
pub(crate) struct InspectPipelineOutput {
    pub sst: Spanned<crate::construct::tree::SST>,
    pub meta: crate::compiler::HoistMeta,
    pub env_schemes: HashMap<crate::construct::symbol::UniqueSymbol, crate::common::Scheme>,
    pub side_table: crate::compiler::unify::TypedSideTable,
    pub result: Result<InferredType, Syntax>,
    pub prelude_iface: Option<Arc<ModuleInterface>>,
    pub std_mods: Vec<(StdMod, Arc<CompiledModule>)>,
}

/// Inspects a [`Source`] that matches the exact compiled-in `prelude.kk` or
/// one of the 20 built-in `std-*.kk` files with its true internal compilation
/// dependencies (so `kk doc` and `kk lsp` analyze stdlib sources accurately
/// without duplicating `prelude` or colliding with self-imported `std.*` types).
///
/// Exact content matching against the compiled-in stdlib strings guarantees
/// untrusted user files can never gain `Source::builtin_std` privileges.
pub(crate) fn match_builtin_std_source(source: &Arc<Source>) -> Option<(Arc<Source>, Option<StdMod>)> {
    if source.contents == PRELUDE_SOURCE {
        let auth = Source::builtin_std(&source.contents, source.path_str());
        return Some((auth, None));
    }
    for which in StdMod::ALL {
        if source.contents == which.raw_source() {
            let auth = Source::builtin_std(&source.contents, source.path_str());
            return Some((auth, Some(which)));
        }
    }
    None
}

/// Runs macro expansion, parsing, desugaring, hoisting, and type-checking for
/// an authenticated built-in stdlib source (`None` = `prelude.kk`, `Some(w)` =
/// `std-<w>.kk`).
pub(crate) fn inspect_builtin_std_tree(
    user_tree: Spanned<crate::construct::token::TokenTree>,
    which: Option<StdMod>,
) -> Result<InspectPipelineOutput, Syntax> {
    let Some(which) = which else {
        let (expanded, _) = Expander::expand_with_env(user_tree, &MacroModule::default())?;
        let mut symbols = HashMap::new();
        let ast = Parser::parse_with_symbols(expanded, &mut symbols)?;
        let out = inspect_unit_with_deps(ast, symbols, &[])?;
        return Ok(InspectPipelineOutput {
            sst: out.sst,
            meta: out.meta,
            env_schemes: out.env_schemes,
            side_table: out.side_table,
            result: out.result,
            prelude_iface: None,
            std_mods: Vec::new(),
        });
    };

    let dep_owners = StdModDepOwners::load(which);
    let deps = dep_owners.dep_inputs(which);

    let (expanded, _) = Expander::expand_with_env(user_tree, &dep_owners.prelude_iface.macros)?;
    let mut symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(&deps, &expanded.span)?;
    let (ast, _) = Parser::parse_with_symbols_and_grammars(
        expanded,
        &mut symbols,
        external_grammars,
        false,
    )?;
    let out = inspect_unit_with_deps(ast, symbols, &deps)?;
    drop(deps);
    Ok(InspectPipelineOutput {
        sst: out.sst,
        meta: out.meta,
        env_schemes: out.env_schemes,
        side_table: out.side_table,
        result: out.result,
        prelude_iface: Some(dep_owners.prelude_iface),
        std_mods: Vec::new(),
    })
}

/// Runs macro expansion, parsing, desugaring, hoisting, and type-checking on
/// already-read `user_tree` against the cached prelude and requested `std.*`
/// module interfaces.
pub(crate) fn inspect_user_tree_with_prelude(
    user_tree: Spanned<crate::construct::token::TokenTree>,
    std_needs: StdNeeds,
) -> Result<InspectPipelineOutput, Syntax> {
    let prelude_iface = cached_prelude_interface();
    let std_mods = if std_needs.any() {
        cached_std_modules(std_needs)
    } else {
        Vec::new()
    };
    let std_bundle_iface = if !std_mods.is_empty() {
        Some(build_std_bundle_interface(&std_mods))
    } else {
        None
    };

    let deps = build_dep_inputs_with_prelude_iface(
        Some(prelude_iface.as_ref()),
        &std_mods,
        std_bundle_iface.as_ref(),
        &[],
    );
    let inherited_macros =
        build_inherited_macros_from_iface(Some(prelude_iface.as_ref()), &std_mods);
    let (user_expanded, _) = Expander::expand_with_env(user_tree, &inherited_macros)?;
    let mut symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(&deps, &user_expanded.span)?;
    let (user_ast, _) = Parser::parse_with_symbols_and_grammars(
        user_expanded,
        &mut symbols,
        external_grammars,
        false,
    )?;
    let out = inspect_unit_with_deps(user_ast, symbols, &deps)?;
    drop(deps);
    Ok(InspectPipelineOutput {
        sst: out.sst,
        meta: out.meta,
        env_schemes: out.env_schemes,
        side_table: out.side_table,
        result: out.result,
        prelude_iface: Some(prelude_iface),
        std_mods,
    })
}

/// Statically type-checks `source` with the standard prelude in scope.
pub fn typecheck_with_prelude(source: Arc<Source>) -> Result<InferredType, Syntax> {
    Ok(typecheck_with_prelude_and_floats(source)?.0)
}

/// Statically type-checks and compiles `source` with the standard prelude.
pub fn compile_with_prelude_checked(
    source: Arc<Source>,
) -> Result<(Closure, InferredType), Syntax> {
    let (lambda, inferred) = compile_source_with_full_options(
        source,
        true,
        true,
        true,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
    )?;
    Ok((Closure::wrap(lambda), inferred.expect("typecheck enabled")))
}

/// Compiles a multi-file [`Module`] tree with the standard prelude in scope
/// across the root module and every child `.kk` module.
pub fn compile_module_tree_with_prelude(module: &Module) -> Result<Arc<Lambda>, Syntax> {
    let (lambda, _) = compile_module_with_full_options(
        module,
        true,
        true,
        false,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
        None,
    )?;
    Ok(lambda)
}

/// Statically type-checks a multi-file [`Module`] tree with the standard prelude.
pub fn typecheck_module_with_prelude(module: &Module) -> Result<InferredType, Syntax> {
    let (_, inferred) = compile_module_with_full_options(
        module,
        true,
        true,
        true,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
        None,
    )?;
    Ok(inferred.expect("typecheck enabled"))
}

/// Statically type-checks a multi-file [`Module`] tree with the standard
/// prelude under an explicit KikkoScript language [`Edition`](crate::host::Edition).
pub fn typecheck_module_with_prelude_with_edition(
    module: &Module,
    edition: crate::host::Edition,
) -> Result<InferredType, Syntax> {
    match edition {
        crate::host::Edition::E2026 => typecheck_module_with_prelude(module),
    }
}

/// Statically type-checks and compiles a multi-file [`Module`] tree with the
/// standard prelude.
pub fn compile_module_with_prelude_checked(
    module: &Module,
) -> Result<(Closure, InferredType), Syntax> {
    let (lambda, inferred) = compile_module_with_full_options(
        module,
        true,
        true,
        true,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
        None,
    )?;
    Ok((Closure::wrap(lambda), inferred.expect("typecheck enabled")))
}

/// Statically type-checks and compiles a multi-file [`Module`] tree with the
/// standard prelude using an explicit content-addressed [`ModuleCache`] for
/// incremental separate compilation across edits.
pub fn compile_module_with_prelude_cache(
    module: &Module,
    cache: &mut ModuleCache,
) -> Result<(Closure, InferredType), Syntax> {
    let (lambda, inferred) = compile_module_with_full_options(
        module,
        true,
        true,
        true,
        &[],
        &BTreeMap::new(),
        &BTreeMap::new(),
        Some(cache),
    )?;
    Ok((Closure::wrap(lambda), inferred.expect("typecheck enabled")))
}

/// Compiles a [`Source`] with the standard prelude into an executable [`Closure`].
pub fn compile_with_prelude(source: Arc<Source>) -> Result<Closure, Syntax> {
    Ok(Closure::wrap(compile_source_with_prelude(source)?))
}

/// Compiles a multi-file [`Module`] with the standard prelude into an
/// executable [`Closure`].
pub fn compile_module_with_prelude(module: &Module) -> Result<Closure, Syntax> {
    Ok(Closure::wrap(compile_module_tree_with_prelude(module)?))
}
