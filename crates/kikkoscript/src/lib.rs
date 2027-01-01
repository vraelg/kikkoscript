#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]

//! # KikkoScript
//! Core compiler, bytecode VM, and Rust embedding interface for the
//! KikkoScript programming language.
//!
//! ## Running KikkoScript
//! KikkoScript packages are managed with the `kk` CLI and `Umibudo.toml`
//! manifests:
//! ```bash
//! $ kk new first-package
//! $ cd first-package
//! $ kk run
//! ```
//!
//! ## Embedding KikkoScript in Rust
//! Add `kikkoscript` to your `Cargo.toml` and compile [`Source`] values into
//! bytecode closures executed by a [`Fiber`].
//!
//! ## Overview of the compilation process
//! > NOTE: For more detail, read through the documentation
//! > for any of the components mentioned.
//!
//! Within the compiler pipeline, source code is represented as a `Source`
//! object. A source is a reference to some code, with an associated path
//! telling which file it came from.
//!
//! Regions of source code can be marked with `Span`s,
//! Which are like `&strs` but with a reference-counted reference to the
//! original `Source`, methods for combining them, and so on.
//! Spans are used throughout the compiler when reporting errors.
//! Compiler Datastructures can be `Spanned` to indicate where they originated.
//!
//! ### Compilation
//! Compilation steps can raise `Err(Syntax)`,
//! indicating that an error occurred.
//! `Syntax` holds a reason message and source-spanned notes
//! which can be pretty-printed.
//!
//! The compiler pipeline flows strictly in order:
//! 1. **Lexing**: converts [`Source`] into a flat stream of `Spanned<Token>`s
//!    (handling `'''` / `"""` strings, regex literals, and `${expr}` interpolation).
//! 2. **Reading**: groups matched delimiters into a `TokenTree`.
//! 3. **Macro Expansion**: executes compile-time hygienic token-tree macros and
//!    lowers `quote do ... end` quasiquotes before parsing.
//! 4. **Parsing**: Pratt parser transforming the expanded token tree into an `AST`.
//! 5. **Desugaring & Hoisting**: resolves lexical scopes, captures, and module
//!    exports into a scoped syntax tree (`SST`).
//! 6. **Static Type Checking, Trait Elaboration & Exhaustiveness**: checks
//!    Dotty-style Hybrid B types (strict Hindley-Milner + strictly nominal
//!    `record`/`opaque record` types with unified `HasFields` structural
//!    constraints + explicit opt-in `A | B` unions + flow-sensitive occurrence
//!    typing), closed/open Koka effect rows, static traits elaborated to pure
//!    records of functions, and Maranget pattern exhaustiveness.
//! 7. **Vaporization & Bytecode Generation**: performs backward last-use
//!    liveness analysis (`Opcode::Move`), peephole superinstruction fusion, and
//!    emits a verified [`Lambda`].
//!
//! ### Execution
//! The VM can raise `Err(Trace)` if it encounters
//! errors during execution.
//! A `Trace` is similar to `Syntax`, but it keeps track of
//! multiple spans representing function calls and so on.
//!
//! After this, raw `Lambda`s are passed to the `VM` to be run.
//! before being run by the `VM`, `Lambdas` are wrapped in `Closure`s,
//! which hold some extra context.
//!
//! The `VM` is just a simple light stack-based VM.

extern crate alloc;

pub use kikkoscript_common as common;
#[doc(hidden)]
pub use kikkoscript_common::__private;
pub(crate) mod compat;
pub(crate) mod compiler;
pub(crate) mod construct;
pub mod docgen;
pub mod doctest;
pub mod format;
pub mod host;
#[cfg(feature = "std")]
pub(crate) mod host_os;
#[cfg(feature = "std")]
pub mod host_term;
pub mod ii;
pub mod inspect;
/// Zero-dependency `#![no_std]` + `alloc` RFC 8259 JSON codec shared across
/// `std.json` and external tooling (such as `kk lsp` and `kk debug-grammar`).
pub mod json {
    pub use crate::vm::fiber::json::{
        escape_string, parse_value as parse, parse_value_strict as parse_strict,
        parse_value_strict_with_limits as parse_strict_with_limits,
        parse_value_with_limits as parse_with_limits, stringify_value as stringify,
        stringify_value_pretty as stringify_pretty, JsonError, JsonValue, MAX_JSON_DEPTH,
    };
}
pub mod kernel;
pub mod prelude;
pub mod session;
pub(crate) mod vm;

use alloc::sync::Arc;

pub use common::{
    effect::{Effect as RaisedEffect, CONDITION_EFFECT_ID, WARNING_EFFECT_ID},
    lambda::Lambda,
    regex::{
        flatten_non_overlapping, CompiledGrammar, FirstSet, FlatScanResult, GrammarOptions,
        HighlightSpan, IncrementalHighlighter, LexerState, LineHighlight, ParseError,
        ParseErrorKind, PartialScanResult, RegexRuntimeError, RuleId, SliceContext, SpanNode,
        TraceEvent, TraceEventKind, TransitionTarget, ViewportHighlights,
    },
    BytecodeError, Bytes, Closure, Data, EffectRow, EffectTag, EffectType, FieldRow, FloatArray,
    HostFnHandle, HostReturn, InferredType, Inject, InvalidOpcodeError, KkBytes, KkStr,
    MacroOrigin, Module,
    ModuleLoadError, OpaqueTag, PackageEntry, Rat, RecordData, RegexCompileError, Scheme,
    SecretBytes, Source, Span, SpanKey, Ty, UserDataHandle, VarKind, VerifyError,
};
pub use compiler::{
    compile_module_tree,
    compile_module_tree_checked,
    compile_source,
    compile_source_checked,
    interface::{CompiledModule, InterfaceHash, ModuleCache, ModuleId, ModuleInterface},
    separate::{
        analyze_package_effects, collect_package_effects, PackageEffectReport,
        MODULE_MUT_CAPABILITY,
    },
    syntax::{Note, Syntax},
    typecheck_module_tree,
    typecheck_source,
};
pub use format::{
    escape_kk_string, format_kk_string_literal, format_source, format_source_with_options,
    FormatOptions,
};
pub use host::{
    CompileConfig, Edition, EditionError, EffectEvent, EffectTrace, GlobalMismatchError, Host,
    HostBytecode, HostError, HostModule, IntoHostFn, SandboxConfig, TraceRedactionPolicy,
    TypeMismatchError, SANDBOX_MAX_FRAMES, SANDBOX_MAX_READ_BYTES, SANDBOX_MEMORY_BUDGET,
};
#[cfg(feature = "std")]
pub use host_term::{MockTermDriver, PosixTermDriver, TermDriver, TermError};
#[cfg(all(feature = "std", unix))]
pub use host_os::{platform_o_nofollow, platform_o_nonblock};
pub use ii::{IIError, IIValue, ParseOptions as IIParseOptions, TagRegistry as IITagRegistry};
pub use kernel::KernelError;
pub use docgen::{
    extract_module_doc, extract_module_doc_in_module, extract_referenced_modules,
    render_module_markdown, render_package_markdown, ModuleDoc,
};
pub use inspect::{
    analyze_document, analyze_module_document, CompletionEntry, CompletionKind, DefinitionLink,
    DiagnosticInfo, DocumentAnalysis, DocumentSymbolInfo, DocumentSymbolKind, HoverEntry,
    MacroTraceFrame, SignatureEntry, SignatureHelpResult, TextRange,
};
#[cfg(feature = "derive")]
pub use kikkoscript_derive::{Effect, Inject};
pub use prelude::{
    builtin_stdlib_fingerprint, compile_module_with_prelude, compile_module_with_prelude_cache,
    compile_module_with_prelude_checked, compile_with_prelude, compile_with_prelude_checked,
    prelude_source, std_cli_source, std_concurrency_source, std_crypto_source, std_fmt_source,
    std_grammar_source, std_ii_source, std_io_source, std_json_source, std_map_source,
    std_net_source, std_ord_source, std_os_source, std_par_source, std_path_source,
    std_pred_source, std_queue_source, std_spec_source, std_stream_source, std_supervisor_source,
    std_term_source, typecheck_module_with_prelude, typecheck_module_with_prelude_with_edition,
    typecheck_with_prelude, PRELUDE_SOURCE, STD_CLI_SOURCE, STD_CONCURRENCY_SOURCE,
    STD_CRYPTO_SOURCE, STD_FMT_SOURCE, STD_GRAMMAR_SOURCE, STD_II_SOURCE, STD_IO_SOURCE,
    STD_JSON_SOURCE, STD_MAP_SOURCE, STD_NET_SOURCE, STD_ORD_SOURCE, STD_OS_SOURCE,
    STD_PAR_SOURCE, STD_PATH_SOURCE, STD_PRED_SOURCE, STD_QUEUE_SOURCE, STD_SPEC_SOURCE,
    STD_STREAM_SOURCE, STD_SUPERVISOR_SOURCE, STD_TERM_SOURCE,
};
pub use session::{is_balanced_input, Session, SessionError};
pub use vm::{
    fiber::{json::JsonError, Fiber, ResumeSignal, Step, MAX_CONSECUTIVE_HOST_RAISES},
    trace::{Trace, TraceKind},
};

/// Size in bytes of an internal VM stack slot (guaranteed `<= 32` bytes).
pub const VM_SLOT_SIZE: usize = core::mem::size_of::<vm::slot::Slot>();

/// Compiles a [`Source`] to some bytecode.
pub fn compile(source: Arc<Source>) -> Result<Closure, Syntax> {
    let bytecode = compile_source(source)?;
    Ok(Closure::wrap(bytecode))
}

/// Lexes `source` and returns the number of emitted tokens without exposing
/// internal token representations.
pub fn check_lex(source: Arc<Source>) -> Result<usize, Syntax> {
    Ok(compiler::lex(source)?.item.len())
}

/// Lexes and reads `source` into a balanced token tree without running macro
/// expansion or parsing.
pub fn check_read(source: Arc<Source>) -> Result<(), Syntax> {
    let _ = compiler::read(source)?;
    Ok(())
}

/// Lexes, reads, expands macros, and parses `source` into an AST without
/// running hoisting, type-checking, or bytecode generation.
pub fn parse_syntax(source: Arc<Source>) -> Result<(), Syntax> {
    let _ = compiler::parse(source)?;
    Ok(())
}

/// Renders a deterministic, one-token-per-line diagnostic dump of the lexer
/// output for `source` (useful for golden snapshot tests and parser debugging).
pub fn format_token_stream(source: Arc<Source>) -> Result<alloc::string::String, Syntax> {
    use core::fmt::Write as _;
    let tokens = compiler::lex(source)?;
    let mut out = alloc::string::String::new();
    for tok in &tokens.item {
        let _ = writeln!(
            out,
            "{}..{}: {:?}",
            tok.span.start(),
            tok.span.end(),
            tok.item
        );
    }
    Ok(out)
}

/// Statically type-checks a [`Source`] without the standard prelude.
pub fn typecheck(source: Arc<Source>) -> Result<InferredType, Syntax> {
    typecheck_source(source)
}

/// Statically type-checks and compiles a [`Source`] without the standard prelude.
pub fn compile_checked(source: Arc<Source>) -> Result<(Closure, InferredType), Syntax> {
    let (bytecode, inferred) = compile_source_checked(source)?;
    Ok((Closure::wrap(bytecode), inferred))
}

/// Compiles a multi-file [`Module`] tree (loaded via [`Module::new_from_dir`]
/// or constructed in memory via [`Module::from_parts`]) to bytecode.
pub fn compile_module(module: &Module) -> Result<Closure, Syntax> {
    let bytecode = compile_module_tree(module)?;
    Ok(Closure::wrap(bytecode))
}

/// Statically type-checks a multi-file [`Module`] tree without the standard prelude.
pub fn typecheck_module(module: &Module) -> Result<InferredType, Syntax> {
    typecheck_module_tree(module)
}

/// Statically type-checks and compiles a multi-file [`Module`] tree without the
/// standard prelude.
pub fn compile_module_checked(module: &Module) -> Result<(Closure, InferredType), Syntax> {
    let (bytecode, inferred) = compile_module_tree_checked(module)?;
    Ok((Closure::wrap(bytecode), inferred))
}

/// Runs a compiled [`Closure`] purely to completion (any raised effect returns
/// an unhandled-effect [`Trace`]).
pub fn run(closure: Closure) -> Result<Data, Trace> {
    let mut fiber = Fiber::init(closure);
    fiber.eval()
}

/// Runs a compiled [`Closure`] to completion, delegating any algebraic effects
/// yielded by the [`Fiber`] to `handler`.
pub fn run_with_handler<F>(closure: Closure, handler: F) -> Result<Data, Trace>
where
    F: FnMut(RaisedEffect) -> Result<Data, alloc::string::String>,
{
    let mut fiber = Fiber::init(closure);
    fiber.eval_with_handler(handler)
}

#[cfg(feature = "std")]
const _: () = {
    const fn assert_send<T: Send>() {}
    const fn assert_send_sync<T: Send + Sync>() {}
    const fn assert_error<T: core::error::Error + Send + Sync + 'static>() {}

    assert_send::<Fiber>();
    assert_send::<Session>();
    assert_send_sync::<HostBytecode>();
    assert_send_sync::<CompileConfig>();
    assert_send_sync::<SandboxConfig>();
    assert_send_sync::<Edition>();
    assert_send_sync::<ModuleInterface>();
    assert_send_sync::<InterfaceHash>();
    assert_send_sync::<CompiledModule>();
    assert_send_sync::<CompiledGrammar>();
    assert_send_sync::<IncrementalHighlighter>();
    assert_send_sync::<KkStr>();
    assert_send_sync::<KkBytes>();
    assert_send_sync::<json::JsonValue>();

    assert_error::<Syntax>();
    assert_error::<Trace>();
    assert_error::<HostError>();
    assert_error::<SessionError>();
    assert_error::<EditionError>();
    assert_error::<KernelError>();
    assert_error::<TermError>();
    assert_error::<vm::fiber::json::JsonError>();

    assert!(core::mem::size_of::<Syntax>() <= 8);
    assert!(core::mem::size_of::<Trace>() <= 8);
    assert!(core::mem::size_of::<HostError>() <= 16);
    assert!(core::mem::size_of::<SessionError>() <= 16);
    assert!(core::mem::size_of::<EditionError>() <= 8);
    assert!(core::mem::size_of::<KernelError>() <= 8);
    assert!(core::mem::size_of::<TermError>() <= 8);
};
