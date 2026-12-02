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

pub use kikkoscript_common as common;
pub mod compiler;
pub mod construct;
pub mod kernel;
pub mod vm;

// exported functions:
// TODO: clean up exports

use std::rc::Rc;

pub use common::{closure::Closure, Data, Inject, Source};
pub use compiler::{
    compile_source,
    syntax::Syntax,
    // TODO:
    Compiler,
    Desugarer,
    Hoister,
    Lexer,
    Parser,
    Reader,
};
pub use kikkoscript_derive::Effect;
pub use vm::{fiber::Fiber, trace::Trace};

/// Compiles a [`Source`] to some bytecode.
pub fn compile(source: Rc<Source>) -> Result<Closure, Syntax> {
    let bytecode = compile_source(source)?;
    return Ok(Closure::wrap(bytecode));
}

// /// Compiles a [`Source`] to some bytecode,
// /// With a specific [`FFI`].
// pub fn compile_with_ffi(
//     source: Rc<Source>,
//     ffi: FFI,
// ) -> Result<Closure, Syntax> {
//     let tokens = ThinModule::thin(source).lower()?;
//     let ast = tokens.lower()?;
//     let cst = ast.lower()?;
//     let sst = cst.lower()?;
//     let sst_ffi = Module::new(sst.repr, (sst.assoc, ffi));
//     let bytecode = sst_ffi.lower()?;

//     return Ok(Closure::wrap(bytecode));
// }

// /// Run a compiled [`Closure`].
// pub fn run(closure: Closure) -> Result<(), Trace> {
//     let mut vm = VM::init(closure);
//     vm.run()?;
//     Ok(())
// }
