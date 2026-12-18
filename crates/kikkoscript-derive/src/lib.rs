#![forbid(unsafe_code)]

//! Zero-dependency procedural macros deriving `Inject` and `EffectType` for
//! KikkoScript Rust FFI and algebraic effects.

extern crate proc_macro;

mod codegen;
mod parse;

use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

/// Span-anchored procedural macro diagnostic rendered via `::core::compile_error!`.
pub(crate) struct MacroError {
    pub(crate) span: Span,
    pub(crate) message: String,
}

impl MacroError {
    pub(crate) fn new(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
        }
    }

    pub(crate) fn into_compile_error(self) -> TokenStream {
        let span = self.span;
        let mut msg = Literal::string(&self.message);
        msg.set_span(span);

        let mut arg = TokenStream::new();
        arg.extend([TokenTree::Literal(msg)]);
        let mut group = Group::new(Delimiter::Brace, arg);
        group.set_span(span);

        let mut out = TokenStream::new();
        out.extend([
            spanned_punct(':', Spacing::Joint, span),
            spanned_punct(':', Spacing::Alone, span),
            TokenTree::Ident(Ident::new("core", span)),
            spanned_punct(':', Spacing::Joint, span),
            spanned_punct(':', Spacing::Alone, span),
            TokenTree::Ident(Ident::new("compile_error", span)),
            spanned_punct('!', Spacing::Alone, span),
            TokenTree::Group(group),
        ]);
        out
    }
}

pub(crate) fn spanned_punct(ch: char, spacing: Spacing, span: Span) -> TokenTree {
    let mut p = Punct::new(ch, spacing);
    p.set_span(span);
    TokenTree::Punct(p)
}

/// Derives `Inject` for plain and generic Rust structs and enums so values
/// cross the KikkoScript FFI boundary cleanly with static type signatures
/// (`Inject::ty()`):
///
/// - Named structs serialize as kebab-cased open records (`{ max-retries = 3 }`)
///   and deserialize from either open records (`kebab-case` or `snake_case`) or
///   positional tuples. Use `#[inject(rename = "custom-key")]` on a named field
///   to override its record key explicitly.
/// - Single-field tuple structs (newtypes) serialize transparently as their
///   inner value; zero-field tuple structs (`struct Empty();`) and unit structs
///   serialize as `Data::Unit`; multi-field tuple structs serialize as `Data::Tuple`.
/// - Enums serialize each variant as a nominal `Data::Label`:
///   - Unit variants (`Red`) -> `Red` (`Data::label("Red", Data::Unit)`)
///   - Newtype variants (`Circle(r)`) -> `Circle r`
///   - Multi-field tuple variants (`Point(x, y)`) -> `Point (x, y)`
///   - Named-field variants (`Rect { width, height }`) -> `Data::label("Rect", Data::record(...))`
///     (constructed in KikkoScript with a declared record payload such as `Rect (Rect-Dims { width = w, height = h })`)
///   - Use `#[inject(name = "Not-Found")]` on a variant for explicit Title-Kebab tags
///     (deserialization automatically accepts both `PascalCase` and `Title-Kebab`).
/// - Use `#[inject(nominal = "Title-Kebab")]` on a struct or enum to bind its
///   static `Inject::ty()` directly to a nominal KikkoScript `type` or `record`
///   (`Ty::Named("Title-Kebab", [T::ty(), ...])`) instead of a structural
///   `Ty::Record` / `Ty::Variant` row.
/// - By default generated code references `::kikkoscript::__private`. Use
///   `#[inject(crate = path::to::crate)]` or `#[inject(crate = "path::to::crate")]`
///   when deriving against `::kikkoscript_common` directly or a re-export.
#[proc_macro_derive(Inject, attributes(inject))]
pub fn derive_inject(input: TokenStream) -> TokenStream {
    match parse::parse_derive_input(input, false) {
        Ok(parsed) => codegen::emit_inject(&parsed),
        Err(err) => err.into_compile_error(),
    }
}

/// Derives both `Inject` and `EffectType`, allowing a Rust struct or enum to
/// cross the KikkoScript algebraic-effect FFI boundary cleanly.
///
/// - Use `#[effect(name = "Read-Env")]` to bind a Rust `PascalCase` type to a
///   KikkoScript `Title-Kebab` effect name (`effect Read-Env`).
/// - Supports generic structs/enums, `#[inject(crate = ...)]`,
///   `#[inject(name = "...")]`, and `#[inject(rename = "...")]`.
#[proc_macro_derive(Effect, attributes(effect, inject))]
pub fn derive_effect(input: TokenStream) -> TokenStream {
    match parse::parse_derive_input(input, true) {
        Ok(parsed) => codegen::emit_effect(&parsed),
        Err(err) => err.into_compile_error(),
    }
}
