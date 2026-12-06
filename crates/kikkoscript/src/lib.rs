#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::needless_return)]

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
//! for any of the components mentioned.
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
//! indicating that an error occured.
//! `Syntax` is just a `Span` and a message,
//! which can be pretty-printed.
//!
//! The first phase of compilation is lexing.
//! The `Lexer` reads through a source, and produces a stream of
//! `Spanned<Token>`s. The `Lexer` is super simple - it greedily looks for the
//! longest next token, Then consumes it and advances by the token's length.
//! To lex a file, use the `compiler::lex::lex` function.
//!
//! The next phase of compilation is parsing.
//! The parser takes a spanned token stream,
//! and builts a spanned Abstract Syntax Tree (AST).
//! The parser used is a modified Pratt parser.
//! (It's modified to handle the special function-call syntax used.)
//! To parse a token stream, use the `compiler::parse::parse` function.
//!
//! The AST is then traversed and simplified;
//! this is where macro expansion and so on take place.
//! The result is a simplified Concrete Syntax Tree (CST).
//!
//! After constructing the CST, bytecode is generated.
//! Bytecode is just a vector of u8s, interlaced with split numbers.
//! All the opcodes are defined in `common::opcode`,
//! And implemented in `vm::fiber`.
//! A bytecode object is a called a `Lambda`.
//! The bytecode generator works by walking the CST,
//! Recursively nesting itself when a new scope is encountered.
//! To generate bytecode for an CST, use the `compiler::gen` function.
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
pub(crate) mod compat;
pub mod compiler;
pub mod construct;
pub mod format;
pub mod host;
pub mod kernel;
pub mod prelude;
pub mod session;
pub mod vm;

// exported functions:
// TODO: clean up exports

use alloc::sync::Arc;

pub use common::{
    closure::Closure,
    data::{Bytes, FloatArray, HostFnHandle, RecordData, UserDataHandle},
    effect::{Effect as RaisedEffect, CONDITION_EFFECT_ID, WARNING_EFFECT_ID},
    lambda::Lambda,
    rat::Rat,
    ty::{EffectRow, EffectTag, FieldRow, InferredType, Scheme, Ty, VarKind},
    Data, EffectType, Inject, Module, Source,
};
pub use compiler::{
    compile_module_tree,
    compile_module_tree_checked,
    compile_source,
    compile_source_checked,
    syntax::Syntax,
    typecheck_module_tree,
    typecheck_module_tree_union,
    typecheck_source,
    typecheck_source_union,
    // TODO:
    Compiler,
    Desugarer,
    Expander,
    HoistMeta,
    Hoister,
    InferredUnionType,
    Lexer,
    MacroModule,
    Parser,
    Reader,
    Unifier,
    UnionChecker,
    UnionTy,
};
pub use format::format_source;
pub use host::{
    EffectEvent, EffectTrace, Host, HostError, HostModule, SANDBOX_MAX_FRAMES,
    SANDBOX_MAX_READ_BYTES, SANDBOX_MEMORY_BUDGET,
};
pub use kikkoscript_derive::{Effect, Inject};
pub use prelude::{
    compile_module_with_prelude, compile_module_with_prelude_checked, compile_with_prelude,
    compile_with_prelude_checked, prelude_source, typecheck_module_with_prelude,
    typecheck_module_with_prelude_union, typecheck_with_prelude, typecheck_with_prelude_union,
    PRELUDE_SOURCE,
};
pub use session::{Session, SessionError};
pub use vm::{
    fiber::{Fiber, ResumeSignal, Step},
    trace::Trace,
};

/// Compiles a [`Source`] to some bytecode.
pub fn compile(source: Arc<Source>) -> Result<Closure, Syntax> {
    let bytecode = compile_source(source)?;
    return Ok(Closure::wrap(bytecode));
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
