//! Compile-time hygienic token-tree macro expansion (`Expander`).
//!
//! `Expander` runs directly between [`Reader`](crate::compiler::Reader) and
//! [`Parser`](crate::compiler::Parser):
//!
//! ```text
//! Source -> Lexer -> Reader -> Expander -> Parser -> Desugarer -> Hoister -> Compiler
//! ```
//!
//! ## Macro Model
//! A KikkoScript macro is a pure KikkoScript function declared with:
//!
//! ```kikkoscript
//! macro do_twice = [expr] -> Block [expr, expr]
//! ```
//!
//! At compile time:
//! 1. Each argument token tree is encoded as a structural record
//!    `{ item: <TokenTree>, span: <Int> }`, where
//!    `<TokenTree>` is one of the nominal labels `Block`, `List`, `Form`,
//!    `Iden`, `Label`, `Op`, or `Lit`.
//! 2. The macro function is invoked in a fresh, pure [`Fiber`] (macros cannot
//!    perform runtime I/O effects).
//! 3. The returned `Data` is decoded back into a [`Spanned<TokenTree>`]. Both
//!    bare `TokenTree` labels and `{ item, span }` / `Spanned { item, span }`
//!    records are accepted; `Ok tree` unwraps cleanly, and `Err msg` raises a
//!    compile-time [`Syntax`] error at the macro call site.
//!
//! ## Automatic Hygiene
//! Caller-supplied tokens carry a valid caller `span` handle into the
//! invocation's span table (`is_macro_origin = false`), whereas tokens freshly
//! synthesized by the macro have `is_macro_origin = true`. Before splicing the
//! expanded tree back into the program, `Expander` alpha-renames every
//! macro-origin binder (assignments, lambda parameters, `match` arm bindings)
//! to `<name>#m<id>`, a name that cannot be lexed from user source code. This
//! guarantees that macro temporaries (such as `tmp` in `swap tmp y`) never
//! collide with caller bindings while caller-supplied identifiers (such as
//! `name` in a defining macro `defconst answer 42`) bind intentionally in the
//! caller's scope.

use core::sync::atomic::{AtomicUsize, Ordering};

use crate::{
    common::{
        sha256::Sha256,
        Closure,
        Data,
        Lit,
        MacroOrigin, Span,
        Spanned,
    },
    compat::*,
    compiler::{compile_token_tree, Syntax},
    construct::token::{OpSpacing, ResIden, TokenTree, TokenTrees},
    vm::fiber::Fiber,
};

static NEXT_MACRO_MODULE_ID: AtomicUsize = AtomicUsize::new(1);

fn fresh_module_id() -> usize {
    NEXT_MACRO_MODULE_ID.fetch_add(1, Ordering::Relaxed)
}

#[derive(Debug, Clone, Copy)]
struct InlineExpandCtx {
    in_brace: bool,
    allow_leading_grammar: bool,
    hard_comma: bool,
    stop_assign_at_comma: bool,
    in_arm_block: bool,
}

impl InlineExpandCtx {
    const BLOCK_LINE: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: false,
        stop_assign_at_comma: false,
        in_arm_block: false,
    };
    const ARM_BLOCK_LINE: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: false,
        stop_assign_at_comma: false,
        in_arm_block: true,
    };
    const PAREN_LINE: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: false,
        stop_assign_at_comma: true,
        in_arm_block: false,
    };
    const PAREN_AFTER_HEAD: Self = Self {
        in_brace: false,
        allow_leading_grammar: false,
        hard_comma: false,
        stop_assign_at_comma: true,
        in_arm_block: false,
    };
    const BRACE_LINE: Self = Self {
        in_brace: true,
        allow_leading_grammar: true,
        hard_comma: true,
        stop_assign_at_comma: true,
        in_arm_block: false,
    };
    const SEQ_START: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: true,
        stop_assign_at_comma: true,
        in_arm_block: false,
    };
    const SEQ_AFTER_HEAD: Self = Self {
        in_brace: false,
        allow_leading_grammar: false,
        hard_comma: true,
        stop_assign_at_comma: true,
        in_arm_block: false,
    };
    const AFTER_HEAD: Self = Self {
        in_brace: false,
        allow_leading_grammar: false,
        hard_comma: false,
        stop_assign_at_comma: false,
        in_arm_block: false,
    };
}

/// Returns `true` when `prev_slice` places `if-let` or `when-match` at a valid
/// conditional-bind macro-invocation start position (mirroring
/// `Lexer::prev_surviving_allows_cond_bind`).
fn prev_allows_cond_bind_tt(
    prev_slice: &[Spanned<TokenTree>],
    ctx: InlineExpandCtx,
) -> bool {
    let Some(prev) = prev_slice.last() else {
        return ctx.allow_leading_grammar;
    };
    let prev_prev_is_dot = prev_slice.len() >= 2
        && matches!(
            &prev_slice[prev_slice.len() - 2].item,
            TokenTree::Op(op, _) if op == "."
        );
    match &prev.item {
        TokenTree::Op(op, _) => {
            !prev_prev_is_dot
                && matches!(
                    op.as_str(),
                    "=" | ":=" | "->" | "=>" | "::" | "," | ".." | "|>" | "|?>"
                )
        }
        TokenTree::Iden(kw) => {
            !prev_prev_is_dot
                && matches!(
                    kw.as_str(),
                    "do" | "else" | "defer" | "if" | "match" | "where"
                )
        }
        TokenTree::Lit(_) if ctx.in_brace => {
            prev_slice.len() == 1
                || matches!(
                    &prev_slice[prev_slice.len() - 2].item,
                    TokenTree::Op(op, _) if op == ","
                )
        }
        _ => false,
    }
}

/// Returns `true` when `prev_slice` ends at `=` belonging to an enclosing
/// `if-let <pat> = <expr> do` or `when-match <pat> = <expr> do` header.
fn eq_belongs_to_conditional_bind_tt_with(
    prev_slice: &[Spanned<TokenTree>],
    ctx: InlineExpandCtx,
    allow_if_let: bool,
    allow_when_match: bool,
) -> bool {
    if !allow_if_let && !allow_when_match {
        return false;
    }
    let mut i = prev_slice.len().saturating_sub(1);
    while i > 0 {
        i -= 1;
        match &prev_slice[i].item {
            TokenTree::Op(op, _) if matches!(op.as_str(), "=" | ":=" | "->" | "=>") => {
                return false;
            }
            TokenTree::Iden(kw) => {
                let prev_is_dot = i > 0
                    && matches!(&prev_slice[i - 1].item, TokenTree::Op(op, _) if op == ".");
                if prev_is_dot {
                    continue;
                }
                if (allow_if_let && kw == "if-let") || (allow_when_match && kw == "when-match") {
                    let next_is_zero_pat_term = matches!(
                        prev_slice.get(i + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | "::" | ",")
                    );
                    if !next_is_zero_pat_term && prev_allows_cond_bind_tt(&prev_slice[..i], ctx) {
                        return true;
                    }
                } else if matches!(kw.as_str(), "do" | "else") {
                    let next_is_field_op = matches!(
                        prev_slice.get(i + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
                    );
                    if !next_is_field_op {
                        return false;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn eq_belongs_to_conditional_bind_tt(
    prev_slice: &[Spanned<TokenTree>],
    ctx: InlineExpandCtx,
) -> bool {
    eq_belongs_to_conditional_bind_tt_with(prev_slice, ctx, true, true)
}

/// Mirrors `Lexer::is_grammar_header`: returns `true` only when `prev_slice`
/// places `grammar [Name] do ... end` in a valid expression-start position
/// (never after `.`, `if`, `match`, `while`, `for`, `in`, `if-let`/`when-match`
/// `=`, or an arbitrary call-head identifier like `f grammar do`).
fn prev_allows_grammar_header(
    prev_slice: &[Spanned<TokenTree>],
    ctx: InlineExpandCtx,
) -> bool {
    let Some(prev) = prev_slice.last() else {
        return ctx.allow_leading_grammar;
    };
    match &prev.item {
        TokenTree::Op(op, _) => match op.as_str() {
            "=" => !eq_belongs_to_conditional_bind_tt(prev_slice, ctx),
            ":=" | "->" | "=>" | "," | ".." => true,
            _ => false,
        },
        TokenTree::Iden(kw) => {
            let prev_prev_is_dot = prev_slice.len() >= 2
                && matches!(
                    &prev_slice[prev_slice.len() - 2].item,
                    TokenTree::Op(op, _) if op == "."
                );
            !prev_prev_is_dot && matches!(kw.as_str(), "do" | "else" | "defer")
        }
        TokenTree::Lit(_) if ctx.in_brace => {
            prev_slice.len() == 1
                || matches!(
                    &prev_slice[prev_slice.len() - 2].item,
                    TokenTree::Op(op, _) if op == ","
                )
        }
        _ => false,
    }
}

fn grammar_block_offset_cached(
    prev_tokens: &[Spanned<TokenTree>],
    tokens: &[Spanned<TokenTree>],
    i: usize,
    ctx: InlineExpandCtx,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> Option<usize> {
    if !matches!(tokens.get(i).map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "grammar") {
        return None;
    }
    if !prev_allows_grammar_header(prev_tokens, ctx) {
        return None;
    }
    let b_off = match (
        tokens.get(i + 1).map(|t| &t.item),
        tokens.get(i + 2).map(|t| &t.item),
    ) {
        (Some(TokenTree::Block(_)), _) => 1,
        (Some(TokenTree::Label(_) | TokenTree::Iden(_)), Some(TokenTree::Block(_))) => 2,
        _ => return None,
    };
    macro_block_is_eligible_grammar_body_cached(tokens, i + b_off, Some(grammar_cache))
        .then_some(b_off)
}

fn grammar_block_offset(
    prev_tokens: &[Spanned<TokenTree>],
    cur: Option<&TokenTree>,
    next1: Option<&TokenTree>,
    next2: Option<&TokenTree>,
    ctx: InlineExpandCtx,
) -> Option<usize> {
    if !matches!(cur, Some(TokenTree::Iden(kw)) if kw == "grammar") {
        return None;
    }
    if !prev_allows_grammar_header(prev_tokens, ctx) {
        return None;
    }
    match next1 {
        Some(blk @ TokenTree::Block(_)) if macro_block_is_eligible_grammar_body(blk) => Some(1),
        Some(TokenTree::Label(_) | TokenTree::Iden(_))
            if matches!(
                next2,
                Some(blk @ TokenTree::Block(_)) if macro_block_is_eligible_grammar_body(blk)
            ) =>
        {
            Some(2)
        }
        _ => None,
    }
}

/// Finds the first top-level `if` or `where` guard keyword in `tokens`,
/// skipping field accesses such as `.if` / `.where`.
fn find_guard_keyword(tokens: &[Spanned<TokenTree>]) -> Option<usize> {
    tokens.iter().enumerate().position(|(idx, t)| {
        let prev_is_dot = idx > 0
            && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
        !prev_is_dot && matches!(&t.item, TokenTree::Iden(kw) if kw == "if" || kw == "where")
    })
}

/// Maximum nested macro expansion depth before failing with a compile error.
const MAX_EXPANSION_DEPTH: usize = 64;
/// Maximum total macro definitions and invocations per compilation unit.
const MAX_TOTAL_EXPANSIONS: usize = 4_096;
/// Maximum AST/token nodes decoded from a single macro result (stops DAG amplification).
const MAX_DECODED_NODES: usize = 100_000;
/// Maximum cumulative decoded token-tree nodes across all macro invocations
/// in a single compilation unit.
const MAX_TOTAL_DECODED_NODES: usize = 250_000;
/// Maximum structural nesting depth during expansion or macro decoding.
const MAX_TREE_DEPTH: usize = 128;
/// Maximum VM call-frame depth permitted while evaluating a single macro call.
const MAX_MACRO_FRAMES: usize = 256;
/// Maximum VM instruction steps permitted per macro invocation (prevents
/// compile-time infinite-loop DoS in `Host::sandbox`).
const MAX_MACRO_STEPS: usize = 250_000;
/// Maximum cumulative VM instruction steps across all macro definitions and
/// invocations within a single compilation unit.
const MAX_TOTAL_MACRO_STEPS: usize = 2_000_000;
/// Maximum cumulative heap allocation bytes permitted per macro invocation.
const MAX_MACRO_MEMORY_BYTES: usize = 8 * 1024 * 1024;

type ExpandedBlock = (Vec<Spanned<TokenTrees>>, Span, Option<Box<PubBlockState>>);

/// Intermediate expanded token tree carrying provenance (`is_macro_origin`) on
/// every identifier and label so hygiene can distinguish caller-supplied tokens
/// from macro-synthesized temporaries and module-qualified helper references.
#[derive(Debug, Clone)]
enum RawKind {
    Block(Vec<Spanned<Vec<RawTree>>>),
    Brace(Vec<Spanned<Vec<RawTree>>>),
    Set(Vec<RawTree>),
    List(Vec<RawTree>),
    Form(Vec<RawTree>),
    FnForm(Vec<RawTree>),
    Iden { name: String, is_macro_origin: bool },
    Label { name: String, is_macro_origin: bool },
    Op(String, OpSpacing),
    Lit(Lit),
    Placeholder(Option<u16>),
}

#[derive(Debug, Clone)]
struct RawTree {
    kind: RawKind,
    span: Span,
}

/// Backing compiled or lazily-compiled built-in closure for a [`MacroEntry`].
///
/// User-defined macros always compile eagerly at definition time so syntax,
/// type, and evaluation errors report immediately at the `macro` declaration.
/// Authenticated built-in stdlib macros (`Source::is_builtin_std`) defer
/// bytecode compilation until their first invocation and memoize the resulting
/// [`Closure`] in a shared `OnceLock`, avoiding cold-start compilation of
/// unused prelude macros.
#[derive(Debug, Clone)]
enum MacroClosure {
    Compiled(Closure),
    #[cfg(feature = "std")]
    LazyBuiltin {
        name: Arc<str>,
        expanded_rhs: Arc<Spanned<TokenTree>>,
        rhs_span: Span,
        compiled: Arc<std::sync::OnceLock<Closure>>,
    },
}

impl MacroClosure {
    fn resolve(&self) -> Result<Closure, Syntax> {
        match self {
            MacroClosure::Compiled(c) => Ok(c.clone()),
            #[cfg(feature = "std")]
            MacroClosure::LazyBuiltin {
                name,
                expanded_rhs,
                rhs_span,
                compiled,
            } => {
                if let Some(c) = compiled.get() {
                    return Ok(c.clone());
                }
                let (closure, _) = compile_macro_closure_from_tree(
                    name,
                    (**expanded_rhs).clone(),
                    rhs_span,
                    MAX_MACRO_STEPS,
                )?;
                let _ = compiled.set(closure.clone());
                Ok(compiled.get().cloned().unwrap_or(closure))
            }
        }
    }
}

fn compile_macro_closure_from_tree(
    name: &str,
    expanded_rhs: Spanned<TokenTree>,
    rhs_span: &Span,
    step_budget: usize,
) -> Result<(Closure, usize), Syntax> {
    let lambda = compile_token_tree(expanded_rhs)?;
    let mut fiber = Fiber::init(Closure::wrap(lambda))
        .with_max_frames(MAX_MACRO_FRAMES)
        .with_step_budget(step_budget)
        .with_memory_budget(MAX_MACRO_MEMORY_BYTES);
    let evaluated = fiber.eval().map_err(|trace| {
        Syntax::error(
            &format!("Error while evaluating macro `{}` definition:\n{}", name, trace),
            rhs_span,
        )
    })?;
    let used_steps = step_budget.saturating_sub(fiber.remaining_step_budget().unwrap_or(0));
    match evaluated {
        Data::Closure(closure) => Ok((*closure, used_steps)),
        Data::Lambda(lambda) if lambda.captures.is_empty() => Ok((Closure::wrap(lambda), used_steps)),
        other => Err(Syntax::error(
            &format!(
                "Macro `{}` definition must evaluate to a function, found '{}'",
                name,
                other.format_preview(256)
            ),
            rhs_span,
        )),
    }
}

#[inline]
fn sha_update_str(h: &mut Sha256, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_token_tree_inner(tt: &TokenTree, h: &mut Sha256) {
    match tt {
        TokenTree::Block(lines) => {
            h.update(&[1u8]);
            h.update(&(lines.len() as u64).to_le_bytes());
            for line in lines {
                h.update(&(line.item.len() as u64).to_le_bytes());
                for tok in &line.item {
                    hash_token_tree_inner(&tok.item, h);
                }
            }
        }
        TokenTree::Brace(lines) => {
            h.update(&[2u8]);
            h.update(&(lines.len() as u64).to_le_bytes());
            for line in lines {
                h.update(&(line.item.len() as u64).to_le_bytes());
                for tok in &line.item {
                    hash_token_tree_inner(&tok.item, h);
                }
            }
        }
        TokenTree::Set(items) => {
            h.update(&[3u8]);
            h.update(&(items.len() as u64).to_le_bytes());
            for tok in items {
                hash_token_tree_inner(&tok.item, h);
            }
        }
        TokenTree::List(items) => {
            h.update(&[4u8]);
            h.update(&(items.len() as u64).to_le_bytes());
            for tok in items {
                hash_token_tree_inner(&tok.item, h);
            }
        }
        TokenTree::Form(items) => {
            h.update(&[5u8]);
            h.update(&(items.len() as u64).to_le_bytes());
            for tok in items {
                hash_token_tree_inner(&tok.item, h);
            }
        }
        TokenTree::FnForm(items) => {
            h.update(&[6u8]);
            h.update(&(items.len() as u64).to_le_bytes());
            for tok in items {
                hash_token_tree_inner(&tok.item, h);
            }
        }
        TokenTree::Iden(name) => {
            h.update(&[7u8]);
            sha_update_str(h, name);
        }
        TokenTree::Label(name) => {
            h.update(&[8u8]);
            sha_update_str(h, name);
        }
        TokenTree::Op(op, spacing) => {
            h.update(&[9u8]);
            sha_update_str(h, op);
            let sp_tag: u8 = match spacing {
                OpSpacing::Spaced => 0,
                OpSpacing::Tight => 1,
                OpSpacing::Prefix => 2,
                OpSpacing::Postfix => 3,
                OpSpacing::Synthetic => 4,
            };
            h.update(&[sp_tag]);
        }
        TokenTree::Lit(lit) => {
            h.update(&[10u8]);
            match lit {
                Lit::Unit => h.update(&[0u8]),
                Lit::Boolean(b) => {
                    h.update(&[1u8, u8::from(*b)]);
                }
                Lit::Integer(n) => {
                    h.update(&[2u8]);
                    h.update(&n.to_le_bytes());
                }
                Lit::Float(f) => {
                    h.update(&[3u8]);
                    let bits = if f.is_nan() {
                        0x7ff8_0000_0000_0000u64
                    } else {
                        f.to_bits()
                    };
                    h.update(&bits.to_le_bytes());
                }
                Lit::Rat(r) => {
                    h.update(&[4u8]);
                    h.update(&r.num().to_le_bytes());
                    h.update(&r.den().to_le_bytes());
                }
                Lit::Decimal(pair) => {
                    h.update(&[5u8]);
                    h.update(&pair.0.num().to_le_bytes());
                    h.update(&pair.0.den().to_le_bytes());
                    let bits = if pair.1.is_nan() {
                        0x7ff8_0000_0000_0000u64
                    } else {
                        pair.1.to_bits()
                    };
                    h.update(&bits.to_le_bytes());
                }
                Lit::String(s) => {
                    h.update(&[6u8]);
                    sha_update_str(h, s);
                }
                Lit::Keyword(k) => {
                    h.update(&[7u8]);
                    sha_update_str(h, k);
                }
                Lit::Regex(rx) => {
                    h.update(&[8u8]);
                    sha_update_str(h, rx.source());
                    sha_update_str(h, &rx.flags().format_adverbs());
                    match rx.sym_literal() {
                        Some(sym) => {
                            h.update(&[1u8]);
                            sha_update_str(h, sym);
                        }
                        None => h.update(&[0u8]),
                    }
                    h.update(&(rx.params().len() as u64).to_le_bytes());
                    for p in rx.params() {
                        sha_update_str(h, p);
                    }
                }
            }
        }
        TokenTree::Placeholder(p) => {
            h.update(&[11u8]);
            match p {
                None => h.update(&[0u8]),
                Some(n) => {
                    h.update(&[1u8]);
                    h.update(&n.to_le_bytes());
                }
            }
        }
    }
}

fn hash_macro_body(tt: &TokenTree) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"kikkoscript-macro-body-v1\0");
    hash_token_tree_inner(tt, &mut h);
    h.finalize_bytes()
}

/// A compiled compile-time macro together with its defining-module metadata for
/// Clojure-style automatic module qualification of free helper references.
#[derive(Debug, Clone)]
pub struct MacroEntry {
    closure: MacroClosure,
    /// Span-independent SHA-256 digest of the expanded macro definition body,
    /// hashed into [`ModuleInterface::interface_hash`](crate::ModuleInterface::interface_hash).
    pub(crate) body_hash: [u8; 32],
    /// Public runtime bindings (`name = ...`, `mut`, `effect`, `trait` methods, `use`)
    /// exported by the macro's defining module under their own name.
    pub def_module_exports: Arc<HashSet<String>>,
    /// Private runtime helpers declared in the macro's defining module and
    /// exposed solely via unforgeable `<name>#mh` slots for hygienic
    /// auto-qualification from macros in the same module.
    pub def_module_private_helpers: Arc<HashSet<String>>,
    /// Unique identifier of the defining module (`0` for non-module top-level).
    pub def_module_id: usize,
    /// Dotted module path visible at the call site (e.g. `["math"]` or
    /// `["outer", "inner"]`), populated when imported via `use`.
    pub qualify_path: Vec<String>,
    /// `true` when the macro's expanded definition accepts zero arguments
    /// (`[] -> ...`, `[.._] -> ...`, `[..args] -> ...`, `[..] -> ...`, or
    /// `_ -> ...`), permitting unparenthesized bare-identifier expansion when
    /// not shadowed by a lexical binding.
    pub accepts_zero_args: bool,
}

/// Compile-time macro exports produced by a `module do ... end` block, a file
/// module (`foo.kk` / `bar/main.kk`), or a prelude/REPL environment.
#[derive(Debug, Clone, Default)]
pub struct MacroModule {
    /// Macros directly declared at top level (`macro name = ...`).
    pub macros: HashMap<String, MacroEntry>,
    /// Nested submodules exporting macros (`m = module do ... end` or `@pub use` re-exports).
    pub submodules: HashMap<String, MacroModule>,
    /// Compiled sibling/child file modules reachable ONLY through explicit `use`
    /// (zero ambient sibling injection).
    pub hidden_submodules: HashMap<String, MacroModule>,
}

impl MacroModule {
    pub fn is_empty(&self) -> bool {
        self.macros.is_empty() && self.submodules.is_empty()
    }

    pub fn lookup_path(&self, path: &[String]) -> Option<&MacroModule> {
        let mut cur = self;
        for seg in path {
            cur = cur.submodules.get(seg)?;
        }
        Some(cur)
    }

    pub(crate) fn clear_qualify_paths(&mut self) {
        for entry in self.macros.values_mut() {
            entry.qualify_path.clear();
        }
        for sub in self.submodules.values_mut() {
            sub.clear_qualify_paths();
        }
    }

    /// Deterministically hashes this [`MacroModule`] tree into `h` in sorted
    /// key order, normalizing process-local `def_module_id` equivalence classes
    /// so cross-compile [`InterfaceHash`](crate::InterfaceHash) stays stable.
    pub(crate) fn hash_into(&self, h: &mut Sha256) {
        let mut mod_id_map: HashMap<usize, u32> = HashMap::new();
        self.hash_into_with_norm(h, &mut mod_id_map);
    }

    fn hash_into_with_norm(&self, h: &mut Sha256, mod_id_map: &mut HashMap<usize, u32>) {
        let MacroModule {
            macros,
            submodules,
            hidden_submodules,
        } = self;

        let mut sorted_macros: Vec<(&String, &MacroEntry)> = macros.iter().collect();
        sorted_macros.sort_by(|a, b| a.0.cmp(b.0));
        h.update(&(sorted_macros.len() as u64).to_le_bytes());
        for (name, entry) in sorted_macros {
            sha_update_str(h, name);
            let MacroEntry {
                closure: _,
                body_hash,
                def_module_exports,
                def_module_private_helpers,
                def_module_id,
                qualify_path,
                accepts_zero_args,
            } = entry;
            h.update(body_hash);
            let norm_id: u32 = if *def_module_id == 0 {
                0
            } else if let Some(&id) = mod_id_map.get(def_module_id) {
                id
            } else {
                let next = (mod_id_map.len() as u32).saturating_add(1);
                mod_id_map.insert(*def_module_id, next);
                next
            };
            h.update(&norm_id.to_le_bytes());
            let mut exports: Vec<&str> = def_module_exports.iter().map(String::as_str).collect();
            exports.sort_unstable();
            h.update(&(exports.len() as u64).to_le_bytes());
            for ex in exports {
                sha_update_str(h, ex);
            }
            let mut privs: Vec<&str> = def_module_private_helpers
                .iter()
                .map(String::as_str)
                .collect();
            privs.sort_unstable();
            h.update(&(privs.len() as u64).to_le_bytes());
            for pr in privs {
                sha_update_str(h, pr);
            }
            h.update(&(qualify_path.len() as u64).to_le_bytes());
            for seg in qualify_path {
                sha_update_str(h, seg);
            }
            h.update(&[u8::from(*accepts_zero_args)]);
        }

        let mut sorted_subs: Vec<(&String, &MacroModule)> = submodules.iter().collect();
        sorted_subs.sort_by(|a, b| a.0.cmp(b.0));
        h.update(&(sorted_subs.len() as u64).to_le_bytes());
        for (name, sub) in sorted_subs {
            sha_update_str(h, name);
            sub.hash_into_with_norm(h, mod_id_map);
        }

        let mut sorted_hidden: Vec<(&String, &MacroModule)> = hidden_submodules.iter().collect();
        sorted_hidden.sort_by(|a, b| a.0.cmp(b.0));
        h.update(&(sorted_hidden.len() as u64).to_le_bytes());
        for (name, sub) in sorted_hidden {
            sha_update_str(h, name);
            sub.hash_into_with_norm(h, mod_id_map);
        }
    }
}

/// Entry point for compile-time hygienic token-tree macro expansion.
#[derive(Debug)]
pub struct Expander;

#[derive(Debug)]
struct ExpanderState<'a> {
    /// Immutable inherited macro environment borrowed directly without cloning.
    base_env: &'a MacroModule,
    /// Stack of lexically scoped macro definitions (`macro name = fn`).
    scopes: Vec<HashMap<String, MacroEntry>>,
    /// Stack of lexically bound runtime variables (`pat = ...`, `pat -> ...`,
    /// `mut x = ...`, `| pat -> ...`, `use`) kept in lockstep with `scopes` so
    /// local variables shadow same-named unsigiled macros cleanly.
    shadowed_scopes: Vec<HashSet<String>>,
    /// Stack of lexically scoped module macro tables (`m = module do ... end` / explicit `use`).
    module_scopes: Vec<HashMap<String, MacroModule>>,
    /// Active defining-module stack `(module_id, runtime_exports)` for automatic
    /// module qualification of free macro-origin references inside `quote`.
    module_stack: Vec<(usize, Arc<HashSet<String>>)>,
    /// Monotonic counter tagging each macro expansion for hygienic renaming.
    next_expansion_id: usize,
    /// Deterministic monotonic per-expansion counter tagging synthesized macro
    /// spans so repeated `Iden`s/literals inside one macro expansion never collide
    /// in `SpanKey`-keyed trait, contract, float, or field-slot tables.
    next_synth_id: u32,
    /// Cumulative number of macro definitions and invocations in this compilation.
    total_expansions: usize,
    /// Remaining cumulative VM instruction step budget across all macro work.
    remaining_total_steps: usize,
    /// Remaining cumulative decoded token-tree node budget across all macro work.
    remaining_decoded_nodes: usize,
    /// Current structural tree recursion depth.
    tree_depth: usize,
    /// Whether user-defined `macro` declarations are allowed in this unit
    /// (controlled by `Host::with_macros(bool)`).
    allow_user_macros: bool,
    /// Whether the input tree (or any macro expansion produced so far) contains
    /// a `cond` identifier, gating top-down `cond` / arm-block resolution.
    may_contain_cond: bool,
}

fn token_tree_contains_cond(root: &TokenTree) -> bool {
    let mut stack: Vec<&TokenTree> = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            TokenTree::Iden(s) if s == "cond" => return true,
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                for line in lines {
                    for tok in &line.item {
                        stack.push(&tok.item);
                    }
                }
            }
            TokenTree::Form(xs)
            | TokenTree::FnForm(xs)
            | TokenTree::Set(xs)
            | TokenTree::List(xs) => {
                for tok in xs {
                    stack.push(&tok.item);
                }
            }
            _ => {}
        }
    }
    false
}

impl Expander {
    /// Expands all `macro` definitions and invocations in `token_tree`.
    pub fn expand(token_tree: Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
        let (expanded, _) = Expander::expand_with_env(token_tree, &MacroModule::default())?;
        Ok(expanded)
    }

    /// Expands `token_tree` with pre-populated macros and submodules from `env`,
    /// returning both the expanded [`TokenTree`] and the [`MacroModule`] of
    /// top-level macros and submodules defined by `token_tree`.
    pub fn expand_with_env(
        token_tree: Spanned<TokenTree>,
        env: &MacroModule,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        ExpanderState::expand_with_env_impl(token_tree, env, false, true)
    }

    /// Expands `token_tree` with explicit control over module qualification and
    /// whether user-defined `macro` declarations are permitted (`Host::with_macros`).
    pub fn expand_with_options(
        token_tree: Spanned<TokenTree>,
        env: &MacroModule,
        as_module: bool,
        allow_user_macros: bool,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        ExpanderState::expand_with_env_impl(token_tree, env, as_module, allow_user_macros)
    }
}

impl<'a> ExpanderState<'a> {
    fn expand_with_env_impl(
        token_tree: Spanned<TokenTree>,
        env: &'a MacroModule,
        as_module: bool,
        allow_user_macros: bool,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        let may_contain_cond = token_tree_contains_cond(&token_tree.item);
        let mut expander = ExpanderState {
            base_env: env,
            scopes: Vec::new(),
            shadowed_scopes: Vec::new(),
            module_scopes: Vec::new(),
            module_stack: Vec::new(),
            next_expansion_id: 1,
            next_synth_id: 1,
            total_expansions: 0,
            remaining_total_steps: MAX_TOTAL_MACRO_STEPS,
            remaining_decoded_nodes: MAX_TOTAL_DECODED_NODES,
            tree_depth: 0,
            allow_user_macros,
            may_contain_cond,
        };

        let Spanned { item, span } = token_tree;
        if matches!(item, TokenTree::Block(_)) {
            let lines = match item.into_parts() {
                crate::construct::token::TokenTreeParts::Block(lines) => lines,
                _ => unreachable!(),
            };
            let (expanded, exported) = if as_module {
                let mod_id = fresh_module_id();
                let exports = Arc::new(collect_module_runtime_exports(&lines));
                expander.module_stack.push((mod_id, exports));
                let res = expander.expand_scoped_block(lines, span, 0, true, false);
                expander.module_stack.pop();
                res?
            } else {
                expander.expand_scoped_block(lines, span, 0, false, false)?
            };
            Ok((expanded, exported))
        } else {
            expander.scopes.push(HashMap::new());
            expander.shadowed_scopes.push(HashSet::new());
            expander.module_scopes.push(HashMap::new());
            let expanded = expander.walk(Spanned::new(item, span), 0)?;
            Ok((expanded, MacroModule::default()))
        }
    }

    fn lookup(&self, name: &str) -> Option<MacroEntry> {
        for (scope, shadowed) in self.scopes.iter().zip(self.shadowed_scopes.iter()).rev() {
            if !shadowed.is_empty() && shadowed.contains(name) {
                return None;
            }
            if !scope.is_empty() {
                if let Some(entry) = scope.get(name) {
                    return Some(entry.clone());
                }
            }
        }
        if self.base_env.macros.is_empty() {
            return None;
        }
        self.base_env.macros.get(name).cloned()
    }

    fn has_macro_name(&self, name: &str) -> bool {
        for (scope, shadowed) in self.scopes.iter().zip(self.shadowed_scopes.iter()).rev() {
            if !shadowed.is_empty() && shadowed.contains(name) {
                return false;
            }
            if !scope.is_empty() && scope.contains_key(name) {
                return true;
            }
        }
        !self.base_env.macros.is_empty() && self.base_env.macros.contains_key(name)
    }

    fn is_shadowed(&self, name: &str) -> bool {
        self.shadowed_scopes
            .iter()
            .rev()
            .any(|s| !s.is_empty() && s.contains(name))
    }

    fn shadows_active_macro_or_module(&self, name: &str) -> bool {
        self.has_macro_name(name)
            || self
                .module_scopes
                .iter()
                .any(|m| !m.is_empty() && m.contains_key(name))
            || (!self.base_env.submodules.is_empty()
                && self.base_env.submodules.contains_key(name))
            || (!self.base_env.hidden_submodules.is_empty()
                && self.base_env.hidden_submodules.contains_key(name))
    }

    fn shadow_var(&mut self, name: String) {
        if let Some(top) = self.shadowed_scopes.last_mut() {
            top.insert(name);
        }
    }

    fn shadow_vars(&mut self, names: impl IntoIterator<Item = String>) {
        if let Some(top) = self.shadowed_scopes.last_mut() {
            top.extend(names);
        }
    }

    fn push_shadow_scope(&mut self, names: HashSet<String>) {
        self.scopes.push(HashMap::new());
        self.shadowed_scopes.push(names);
    }

    fn pop_shadow_scope(&mut self) {
        self.scopes.pop();
        self.shadowed_scopes.pop();
    }

    fn has_any_macro_in_scope(&self) -> bool {
        !self.base_env.macros.is_empty()
            || !self.base_env.submodules.is_empty()
            || !self.base_env.hidden_submodules.is_empty()
            || self.scopes.iter().any(|s| !s.is_empty())
            || self.module_scopes.iter().any(|s| !s.is_empty())
    }

    fn lookup_module_ref(&self, name: &str) -> Option<&MacroModule> {
        for scope in self.module_scopes.iter().rev() {
            if !scope.is_empty() {
                if let Some(m) = scope.get(name) {
                    return Some(m);
                }
            }
        }
        if self.base_env.submodules.is_empty() {
            return None;
        }
        self.base_env.submodules.get(name)
    }

    fn lookup_use_module_ref(&self, name: &str) -> Option<(&MacroModule, bool)> {
        if let Some(m) = self.lookup_module_ref(name) {
            return Some((m, false));
        }
        if self.base_env.hidden_submodules.is_empty() {
            return None;
        }
        self.base_env.hidden_submodules.get(name).map(|m| (m, true))
    }

    /// Resolves a module root for `use` / `@pub use`, returning both the
    /// [`MacroModule`] and the runtime qualification root (`name` for user
    /// bindings, or `<name>#mod` for hidden sibling file modules).
    fn lookup_use_module(&self, name: &str) -> Option<(MacroModule, String)> {
        let (m, is_hidden) = self.lookup_use_module_ref(name)?;
        let qual = if is_hidden {
            format!("{}#mod", name)
        } else {
            name.to_string()
        };
        Some((m.clone(), qual))
    }

    fn define(&mut self, name: String, entry: MacroEntry) {
        if let Some(top) = self.shadowed_scopes.last_mut() {
            top.remove(&name);
        }
        self.scopes
            .last_mut()
            .expect("expander always has at least one macro scope")
            .insert(name, entry);
    }

    fn define_module(&mut self, name: String, module: MacroModule) {
        self.module_scopes
            .last_mut()
            .expect("expander always has at least one module scope")
            .insert(name, module);
    }

    #[inline(never)]
    fn expand_scoped_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
        private_by_default: bool,
        in_arm_block: bool,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        self.scopes.push(HashMap::new());
        self.shadowed_scopes.push(HashSet::new());
        self.module_scopes.push(HashMap::new());
        let block_res = self.expand_block(lines, block_span, depth, in_arm_block);
        let raw_macros = self.scopes.pop().unwrap_or_default();
        self.shadowed_scopes.pop();
        let raw_submodules = self.module_scopes.pop().unwrap_or_default();
        let (out_lines, out_span, pub_state) = block_res?;
        Ok(self.finish_scoped_block(
            out_lines,
            out_span,
            pub_state,
            raw_macros,
            raw_submodules,
            private_by_default,
        ))
    }

    #[inline(never)]
    fn finish_scoped_block(
        &self,
        mut out_lines: Vec<Spanned<TokenTrees>>,
        out_span: Span,
        pub_state: Option<Box<PubBlockState>>,
        raw_macros: HashMap<String, MacroEntry>,
        raw_submodules: HashMap<String, MacroModule>,
        private_by_default: bool,
    ) -> (Spanned<TokenTree>, MacroModule) {
        let mut exported = if private_by_default || pub_state.is_some() {
            filter_pub_macro_exports(&mut out_lines, raw_macros, raw_submodules, pub_state.as_deref())
        } else {
            let macros = raw_macros
                .into_iter()
                .filter(|(name, _)| !name.starts_with("__"))
                .collect();
            let submodules = raw_submodules
                .into_iter()
                .filter(|(name, _)| !name.starts_with("__"))
                .collect();
            let mut mm = MacroModule {
                macros,
                submodules,
                hidden_submodules: HashMap::new(),
            };
            if !self.module_stack.is_empty() {
                mm.clear_qualify_paths();
            }
            mm
        };

        // When a module exports at least one macro, expose its private runtime
        // bindings under unforgeable `<name>#mh` slots so hygienic
        // auto-qualification inside those macros can invoke private helpers
        // without leaking them into `@pub`, `use`, `.`, or `kk doc`.
        if private_by_default && !exported.macros.is_empty() {
            let public_same_name: HashSet<String> = pub_state
                .as_ref()
                .map(|st| {
                    st.pub_entries
                        .iter()
                        .filter(|(local, exp)| local == exp)
                        .map(|(local, _)| local.clone())
                        .collect()
                })
                .unwrap_or_default();
            let all_runtime = collect_module_runtime_exports(&out_lines);
            let mut private_helpers: BTreeSet<String> = BTreeSet::new();
            for name in all_runtime {
                if !public_same_name.contains(&name)
                    && !name.contains('#')
                    && !crate::compiler::interface::is_reserved_compiler_ident(&name)
                {
                    private_helpers.insert(name);
                }
            }
            if !private_helpers.is_empty() {
                let mut pub_entries_toks: Vec<Spanned<TokenTrees>> =
                    Vec::with_capacity(private_helpers.len());
                for h in &private_helpers {
                    let is_label = h.chars().next().is_some_and(|c| c.is_uppercase());
                    let local_tok = if is_label {
                        TokenTree::Label(h.clone())
                    } else {
                        TokenTree::Iden(h.clone())
                    };
                    let mh_name = format!("{}#mh", h);
                    let exp_tok = if is_label {
                        TokenTree::Label(mh_name)
                    } else {
                        TokenTree::Iden(mh_name)
                    };
                    pub_entries_toks.push(Spanned::new(
                        vec![
                            Spanned::new(local_tok, out_span.clone()),
                            Spanned::new(TokenTree::Iden("as".to_string()), out_span.clone()),
                            Spanned::new(exp_tok, out_span.clone()),
                        ],
                        out_span.clone(),
                    ));
                }
                out_lines.push(Spanned::new(
                    vec![
                        Spanned::new(
                            TokenTree::Op("@".to_string(), OpSpacing::Prefix),
                            out_span.clone(),
                        ),
                        Spanned::new(TokenTree::Iden("pub".to_string()), out_span.clone()),
                        Spanned::new(TokenTree::Brace(pub_entries_toks), out_span.clone()),
                    ],
                    out_span.clone(),
                ));
                let pub_set = Arc::new(public_same_name);
                let priv_set: Arc<HashSet<String>> = Arc::new(private_helpers.into_iter().collect());
                let cur_mod_id = self.module_stack.last().map(|(id, _)| *id).unwrap_or(0);
                for entry in exported.macros.values_mut() {
                    if entry.def_module_id == cur_mod_id {
                        entry.def_module_exports = Arc::clone(&pub_set);
                        entry.def_module_private_helpers = Arc::clone(&priv_set);
                    }
                }
            }
        }

        (Spanned::new(TokenTree::Block(out_lines), out_span), exported)
    }

    fn walk(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if self.tree_depth >= MAX_TREE_DEPTH {
            return Err(Syntax::error(
                &format!("Maximum syntax nesting depth ({}) exceeded", MAX_TREE_DEPTH),
                &token_tree.span,
            ));
        }
        if matches!(
            token_tree.item,
            TokenTree::Iden(_)
                | TokenTree::Label(_)
                | TokenTree::Op(_, _)
                | TokenTree::Lit(_)
                | TokenTree::Placeholder(_)
        ) {
            return Ok(token_tree);
        }
        self.tree_depth += 1;
        let res = self.walk_inner(token_tree, depth);
        self.tree_depth -= 1;
        res
    }

    #[inline(never)]
    fn walk_inner(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        let Spanned { item, span } = token_tree;
        if matches!(item, TokenTree::Block(_)) {
            let lines = match item.into_parts() {
                crate::construct::token::TokenTreeParts::Block(lines) => lines,
                _ => unreachable!(),
            };
            let (expanded, _) = self.expand_scoped_block(lines, span, depth, false, false)?;
            return Ok(expanded);
        }
        self.walk_non_block(item, span, depth)
    }

    #[inline(never)]
    fn walk_arm_block(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if self.tree_depth >= MAX_TREE_DEPTH {
            return Err(Syntax::error(
                &format!("Maximum syntax nesting depth ({}) exceeded", MAX_TREE_DEPTH),
                &token_tree.span,
            ));
        }
        self.tree_depth += 1;
        let res = self.walk_arm_block_inner(token_tree, depth);
        self.tree_depth -= 1;
        res
    }

    #[inline(never)]
    fn walk_arm_block_inner(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        let Spanned { item, span } = token_tree;
        let lines = match item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(lines) => lines,
            _ => unreachable!(),
        };
        let (expanded, _) = self.expand_scoped_block(lines, span, depth, false, true)?;
        Ok(expanded)
    }

    #[inline(never)]
    fn walk_non_block(
        &mut self,
        item: TokenTree,
        span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        use crate::construct::token::TokenTreeParts;
        match item.into_parts() {
            TokenTreeParts::Block(_) => unreachable!(),
            TokenTreeParts::Brace(lines) => {
                let out_lines = self.expand_brace_lines(lines, depth)?;
                Ok(Spanned::new(TokenTree::Brace(out_lines), span))
            }
            TokenTreeParts::Form(form) => self.expand_form(form, span, depth),
            TokenTreeParts::FnForm(form) => self.expand_fn_form(form, span, depth),
            TokenTreeParts::Set(trees) => {
                let expanded = self.expand_seq_elements(trees, &span, depth)?;
                Ok(Spanned::new(TokenTree::Set(expanded), span))
            }
            TokenTreeParts::List(trees) => {
                let expanded = self.expand_seq_elements(trees, &span, depth)?;
                Ok(Spanned::new(TokenTree::List(expanded), span))
            }
            TokenTreeParts::Iden(s) => Ok(Spanned::new(TokenTree::Iden(s), span)),
            TokenTreeParts::Label(s) => Ok(Spanned::new(TokenTree::Label(s), span)),
            TokenTreeParts::Op(s, sp) => Ok(Spanned::new(TokenTree::Op(s, sp), span)),
            TokenTreeParts::Lit(l) => Ok(Spanned::new(TokenTree::Lit(l), span)),
            TokenTreeParts::Placeholder(p) => Ok(Spanned::new(TokenTree::Placeholder(p), span)),
        }
    }

    #[inline(never)]
    fn expand_brace_lines(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        depth: usize,
    ) -> Result<Vec<Spanned<TokenTrees>>, Syntax> {
        let mut out_lines = Vec::with_capacity(lines.len());
        for line in lines {
            let Spanned {
                item: tokens,
                span: line_span,
            } = line;
            if tokens.is_empty() {
                continue;
            }
            let walked =
                self.expand_inline_macros_in(tokens, &line_span, depth, InlineExpandCtx::BRACE_LINE)?;
            out_lines.push(Spanned::new(walked, line_span));
        }
        Ok(out_lines)
    }

    #[inline(never)]
    fn expand_block_named_mod(
        &mut self,
        tokens: TokenTrees,
        line_span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTrees>, Syntax> {
        let mod_name = match &tokens[0].item {
            TokenTree::Iden(s) => s.clone(),
            _ => unreachable!(),
        };
        let mut iter = tokens.into_iter();
        let name_tok = iter.next().unwrap();
        let eq_tok = iter.next().unwrap();
        let mod_kw = iter.next().unwrap();
        let block_tok = iter.next().unwrap();
        let inner_lines = match block_tok.item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(ls) => ls,
            _ => unreachable!(),
        };
        let mod_id = fresh_module_id();
        let exports = Arc::new(collect_module_runtime_exports(&inner_lines));
        self.module_stack.push((mod_id, exports));
        let expanded_res =
            self.expand_scoped_block(inner_lines, block_tok.span, depth, true, false);
        self.module_stack.pop();
        let (expanded_block, exported) = expanded_res?;
        if !exported.is_empty() {
            self.define_module(mod_name.clone(), exported);
        }
        self.shadow_var(mod_name);
        Ok(Spanned::new(
            vec![name_tok, eq_tok, mod_kw, expanded_block],
            line_span,
        ))
    }

    #[inline(never)]
    fn expand_block_try_head_macro(
        &mut self,
        tokens: &TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<Option<Spanned<TokenTrees>>, Syntax> {
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(tokens) else {
            return Ok(None);
        };
        if is_lambda_or_eq_lhs(&name, tokens, head_len) {
            return Ok(None);
        }
        let end_idx = find_macro_arg_end(
            &name,
            tokens,
            head_len,
            MacroArgStop::LINE_HEAD,
            None,
            None,
        );
        let has_args = end_idx > head_len;
        if !(has_args || macro_fn.accepts_zero_args) {
            return Ok(None);
        }
        let call_span = Spanned::build(&tokens[..end_idx]).unwrap_or_else(|| line_span.clone());
        let expanded = self.invoke_macro(
            &name,
            macro_fn,
            &tokens[head_len..end_idx],
            &call_span,
            depth,
        )?;
        let expanded = self.walk(expanded, depth + 1)?;
        if end_idx < tokens.len() {
            let mut line_out = vec![expanded];
            line_out.extend(self.expand_inline_macros_in(
                tokens[end_idx..].to_vec(),
                line_span,
                depth,
                InlineExpandCtx::AFTER_HEAD,
            )?);
            Ok(Some(Spanned::new(line_out, line_span.clone())))
        } else {
            let exp_span = expanded.span.clone();
            if matches!(&expanded.item, TokenTree::Form(inner) if !inner.is_empty()) {
                let inner = match expanded.item.into_parts() {
                    crate::construct::token::TokenTreeParts::Form(inner) => inner,
                    _ => unreachable!(),
                };
                Ok(Some(Spanned::new(inner, exp_span)))
            } else {
                Ok(Some(Spanned::new(vec![expanded], exp_span)))
            }
        }
    }

    #[inline(never)]
    fn expand_block_ordinary_line(
        &mut self,
        tokens: TokenTrees,
        line_span: Span,
        depth: usize,
        out_lines: &mut Vec<Spanned<TokenTrees>>,
        pub_state: &mut Option<Box<PubBlockState>>,
        in_arm_block: bool,
    ) -> Result<(), Syntax> {
        let line_ctx = if in_arm_block {
            InlineExpandCtx::ARM_BLOCK_LINE
        } else {
            InlineExpandCtx::BLOCK_LINE
        };
        if matches!(&tokens[0].item, TokenTree::Iden(s) if s == "macro") {
            if !self.allow_user_macros {
                return Err(Syntax::error(
                    "User-defined `macro` declarations are disabled by host policy (`Host::with_macros(false)`)",
                    &line_span,
                ));
            }
            self.register_macro(tokens, &line_span, depth)?;
            return Ok(());
        }

        if tokens.len() >= 3
            && matches!(&tokens[0].item, TokenTree::Op(op, _) if op == "@")
            && matches!(&tokens[1].item, TokenTree::Iden(s) if s == "pub")
        {
            if self.process_pub_line(tokens, line_span, out_lines, pub_state)? {
                return Ok(());
            }
            unreachable!("process_pub_line only returns false when line was pushed to out_lines");
        }

        if matches!(&tokens[0].item, TokenTree::Iden(s) if s == "use") {
            if let Some(remaining) = self.process_use_line(tokens, &line_span, None)? {
                if self.has_any_macro_in_scope() {
                    let mut imported_vals = HashSet::new();
                    collect_use_runtime_names(&remaining, &mut imported_vals);
                    imported_vals.retain(|n| self.shadows_active_macro_or_module(n));
                    if !imported_vals.is_empty() {
                        self.shadow_vars(imported_vals);
                    }
                }
                out_lines.push(Spanned::new(remaining, line_span));
            }
            return Ok(());
        }

        if tokens.len() == 4
            && matches!(&tokens[0].item, TokenTree::Iden(_))
            && matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "=")
            && matches!(&tokens[2].item, TokenTree::Iden(s) if s == "module")
            && matches!(&tokens[3].item, TokenTree::Block(_))
        {
            let mod_line = self.expand_block_named_mod(tokens, line_span, depth)?;
            out_lines.push(mod_line);
            return Ok(());
        }

        if let Some((multi_name, _, inline_clauses)) =
            crate::compiler::parse::Parser::as_multi_header_line(&tokens)
        {
            let has_inline = !inline_clauses.is_empty();
            let name_owned = multi_name.to_string();
            if self.shadows_active_macro_or_module(&name_owned) {
                self.shadow_var(name_owned);
            }
            if !has_inline {
                out_lines.push(Spanned::new(tokens, line_span));
                return Ok(());
            }
            let mut head = tokens;
            let clauses = head.split_off(3);
            let clause_span = Spanned::build(&clauses).unwrap_or_else(|| line_span.clone());
            let expanded_clauses = self.expand_match_arm_line(clauses, &clause_span, depth)?;
            head.extend(expanded_clauses);
            out_lines.push(Spanned::new(head, line_span));
            return Ok(());
        }

        if crate::compiler::parse::Parser::as_recited_multi_clause_line(&tokens).is_some() {
            let mut head = tokens;
            let clauses = head.split_off(1);
            let clause_span = Spanned::build(&clauses).unwrap_or_else(|| line_span.clone());
            let expanded_clauses = self.expand_match_arm_line(clauses, &clause_span, depth)?;
            head.extend(expanded_clauses);
            out_lines.push(Spanned::new(head, line_span));
            return Ok(());
        }

        if !self.has_any_macro_in_scope() {
            let walked = self.expand_inline_macros_in(tokens, &line_span, depth, line_ctx)?;
            out_lines.push(Spanned::new(walked, line_span));
            return Ok(());
        }

        if tokens.len() >= 3
            && matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "=")
        {
            if let TokenTree::Iden(alias) = &tokens[0].item {
                if let Some(m) = self.resolve_module_path_expr(&tokens[2..]) {
                    self.define_module(alias.clone(), m);
                }
            }
        }

        if let Some(mac_line) = self.expand_block_try_head_macro(&tokens, &line_span, depth)? {
            out_lines.push(mac_line);
            return Ok(());
        }

        let allow_if_let = self.has_macro_name("if-let");
        let allow_when_match = self.has_macro_name("when-match");
        let (block_shadows, line_param_shadows, shadow_before_rhs) = extract_line_binding_shadows(
            &tokens,
            allow_if_let,
            allow_when_match,
            &|s| self.shadows_active_macro_or_module(s),
        );
        if shadow_before_rhs && !block_shadows.is_empty() {
            self.shadow_vars(block_shadows.iter().cloned());
        }
        let walked = if !line_param_shadows.is_empty() {
            self.push_shadow_scope(line_param_shadows);
            let res = self.expand_inline_macros_in(tokens, &line_span, depth, line_ctx);
            self.pop_shadow_scope();
            res?
        } else {
            self.expand_inline_macros_in(tokens, &line_span, depth, line_ctx)?
        };
        if !shadow_before_rhs && !block_shadows.is_empty() {
            self.shadow_vars(block_shadows);
        }
        out_lines.push(Spanned::new(walked, line_span));
        Ok(())
    }

    #[inline(never)]
    fn reset_branch_local_scopes(&mut self) {
        if let Some(s) = self.scopes.last_mut() {
            s.clear();
        }
        if let Some(s) = self.shadowed_scopes.last_mut() {
            s.clear();
        }
        if let Some(s) = self.module_scopes.last_mut() {
            s.clear();
        }
    }

    #[inline(never)]
    fn expand_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
        in_arm_block: bool,
    ) -> Result<ExpandedBlock, Syntax> {
        let mut out_lines = Vec::with_capacity(lines.len());
        let mut pub_state: Option<Box<PubBlockState>> = None;

        for line in lines {
            let Spanned {
                item: tokens,
                span: line_span,
            } = line;

            if tokens.is_empty() {
                continue;
            }

            if matches!(&tokens[0].item, TokenTree::Op(op, _) if op == "|") {
                let walked = self.expand_match_arm_line(tokens, &line_span, depth)?;
                out_lines.push(Spanned::new(walked, line_span));
                continue;
            }

            // Find the first top-level `else` on this line (ignoring `.else` field access
            // and `else =` / `else ::` field or binding forms) so `then` and `else`
            // branches of `if cond do ... else ... end` isolate local macro definitions,
            // variable shadows, and module aliases cleanly.
            let top_else_idx = if in_arm_block {
                None
            } else {
                tokens.iter().enumerate().position(|(idx, tok)| {
                    let prev_is_dot = idx > 0
                        && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                    let next_is_field_op = matches!(
                        tokens.get(idx + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
                    );
                    !prev_is_dot
                        && !next_is_field_op
                        && matches!(&tok.item, TokenTree::Iden(s) if s == "else")
                })
            };

            match top_else_idx {
                Some(0) => {
                    self.reset_branch_local_scopes();
                    self.expand_block_ordinary_line(
                        tokens,
                        line_span,
                        depth,
                        &mut out_lines,
                        &mut pub_state,
                        false,
                    )?;
                }
                Some(else_idx) => {
                    let mut left = tokens;
                    let right = left.split_off(else_idx);
                    let left_span = Spanned::build(&left).unwrap_or_else(|| line_span.clone());
                    let right_span = Spanned::build(&right).unwrap_or_else(|| line_span.clone());
                    let mut left_lines = Vec::with_capacity(1);
                    self.expand_block_ordinary_line(
                        left,
                        left_span,
                        depth,
                        &mut left_lines,
                        &mut pub_state,
                        false,
                    )?;
                    self.reset_branch_local_scopes();
                    let right_expanded = self.expand_inline_macros(right, &right_span, depth)?;
                    let mut combined = Vec::new();
                    for l in left_lines {
                        combined.extend(l.item);
                    }
                    combined.extend(right_expanded);
                    out_lines.push(Spanned::new(combined, line_span));
                }
                None => {
                    self.expand_block_ordinary_line(
                        tokens,
                        line_span,
                        depth,
                        &mut out_lines,
                        &mut pub_state,
                        in_arm_block,
                    )?;
                }
            }
        }

        Ok((out_lines, block_span, pub_state))
    }

    #[inline(never)]
    fn process_pub_line(
        &mut self,
        tokens: TokenTrees,
        line_span: Span,
        out_lines: &mut Vec<Spanned<TokenTrees>>,
        pub_state: &mut Option<Box<PubBlockState>>,
    ) -> Result<bool, Syntax> {
        if matches!(&tokens[2].item, TokenTree::Iden(s) if s == "use") {
            let state = pub_state.get_or_insert_with(|| Box::new(PubBlockState::default()));
            let at_tok = tokens[0].clone();
            let pub_tok = tokens[1].clone();
            let use_tokens = tokens[2..].to_vec();
            if let Some(remaining) =
                self.process_use_line(use_tokens, &line_span, Some(&mut state.pub_entries))?
            {
                let mut rebuilt = Vec::with_capacity(2 + remaining.len());
                rebuilt.push(at_tok);
                rebuilt.push(pub_tok);
                rebuilt.extend(remaining);
                out_lines.push(Spanned::new(rebuilt, line_span));
            } else {
                let empty_brace = Spanned::new(TokenTree::Brace(Vec::new()), line_span.clone());
                out_lines.push(Spanned::new(vec![at_tok, pub_tok, empty_brace], line_span));
            }
            return Ok(true);
        }
        if tokens.len() == 3 {
            if let TokenTree::Brace(brace_lines) = &tokens[2].item {
                let state = pub_state.get_or_insert_with(|| Box::new(PubBlockState::default()));
                for entry in split_brace_entries(brace_lines) {
                    match entry.as_slice() {
                        [tok] => {
                            if let TokenTree::Iden(s) | TokenTree::Label(s) = &tok.item {
                                state.pub_entries.push((s.clone(), s.clone()));
                            }
                        }
                        [orig, as_tok, alias]
                            if matches!(&as_tok.item, TokenTree::Iden(kw) if kw == "as") =>
                        {
                            if let (
                                TokenTree::Iden(o) | TokenTree::Label(o),
                                TokenTree::Iden(a) | TokenTree::Label(a),
                            ) = (&orig.item, &alias.item)
                            {
                                state.pub_entries.push((o.clone(), a.clone()));
                            }
                        }
                        _ => {}
                    }
                }
                state.pub_line_indices.push(out_lines.len());
                out_lines.push(Spanned::new(tokens, line_span));
                return Ok(true);
            }
        }
        out_lines.push(Spanned::new(tokens, line_span));
        Ok(true)
    }

    /// Resolves a dotted module expression (`m` or `outer.inner`) against the
    /// active compile-time `module_scopes` table.
    fn resolve_module_path_expr(&self, expr: &[Spanned<TokenTree>]) -> Option<MacroModule> {
        let root_name = match &expr.first()?.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s,
            _ => return None,
        };
        let root = self.lookup_module_ref(root_name)?;
        let mut path = Vec::new();
        let mut idx = 1;
        while idx < expr.len() {
            if idx + 1 >= expr.len()
                || !matches!(&expr[idx].item, TokenTree::Op(op, _) if op == ".")
            {
                return None;
            }
            match &expr[idx + 1].item {
                TokenTree::Iden(s) | TokenTree::Label(s) => path.push(s.clone()),
                _ => return None,
            }
            idx += 2;
        }
        root.lookup_path(&path).cloned()
    }

    /// Resolves a dotted qualified macro call (`std.os.cmd args...`) at the
    /// head of `tokens`, returning `(display_name, entry, head_token_count)`.
    fn lookup_qualified_macro(
        &self,
        tokens: &[Spanned<TokenTree>],
    ) -> Option<(String, MacroEntry, usize)> {
        if tokens.len() < 3
            || !matches!(&tokens[1].item, TokenTree::Op(op, sp) if op == "." && !sp.is_prefix())
        {
            return None;
        }
        let root_name = match &tokens[0].item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.as_str(),
            _ => return None,
        };
        if self.is_shadowed(root_name) && self.lookup_module_ref(root_name).is_none() {
            return None;
        }
        let (root_mod, is_hidden) = self.lookup_use_module_ref(root_name)?;
        let mut segs: Vec<String> = Vec::new();
        let mut idx = 1usize;
        while idx + 1 < tokens.len()
            && matches!(&tokens[idx].item, TokenTree::Op(op, sp) if op == "." && !sp.is_prefix())
        {
            match &tokens[idx + 1].item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    segs.push(s.clone());
                    idx += 2;
                }
                _ => break,
            }
        }
        let macro_name = segs.pop()?;
        let target_mod = root_mod.lookup_path(&segs)?;
        let mut entry = target_mod.macros.get(&macro_name)?.clone();
        if entry.qualify_path.is_empty() {
            let qual_root = if is_hidden {
                format!("{}#mod", root_name)
            } else {
                root_name.to_string()
            };
            let mut qpath = Vec::with_capacity(1 + segs.len());
            qpath.push(qual_root);
            qpath.extend(segs.iter().cloned());
            entry.qualify_path = qpath;
        }
        let display = if segs.is_empty() {
            format!("{}.{}", root_name, macro_name)
        } else {
            format!("{}.{}.{}", root_name, segs.join("."), macro_name)
        };
        Some((display, entry, idx))
    }

    /// Cheap read-only check whether `tokens` could start a macro call
    /// (unqualified or qualified), avoiding any cloning when scanning for
    /// inline macro triggers.
    fn could_start_call_head(&self, tokens: &[Spanned<TokenTree>]) -> bool {
        let Some(first) = tokens.first() else {
            return false;
        };
        if tokens.len() >= 3
            && matches!(&tokens[1].item, TokenTree::Op(op, sp) if op == "." && !sp.is_prefix())
        {
            if let TokenTree::Iden(s) | TokenTree::Label(s) = &first.item {
                if self.lookup_use_module_ref(s).is_some() {
                    return true;
                }
            }
        }
        if let TokenTree::Iden(name) = &first.item {
            if self.has_macro_name(name) {
                return true;
            }
        }
        false
    }

    fn has_inline_macro_candidate(&self, tokens: &[Spanned<TokenTree>]) -> bool {
        if tokens.len() < 2 || !self.has_any_macro_in_scope() {
            return false;
        }
        let last_arrow = tokens[..tokens.len() - 1]
            .iter()
            .rposition(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
            .unwrap_or(0);
        let mut saw_colliding_ident = false;
        for i in 0..tokens.len() - 1 {
            let is_trigger = match &tokens[i].item {
                TokenTree::Iden(s) => {
                    matches!(
                        s.as_str(),
                        "if" | "match" | "else" | "defer" | "where" | "and" | "or" | "mod" | "rem"
                    )
                }
                TokenTree::Op(op, _) => {
                    matches!(
                        op.as_str(),
                        "=" | ":="
                            | "->"
                            | "::"
                            | ","
                            | "|>"
                            | "|?>"
                            | "+"
                            | "-"
                            | "*"
                            | "/"
                            | "**"
                            | "~"
                            | "++"
                            | "=="
                            | "!="
                            | "<"
                            | "<="
                            | ">"
                            | ">="
                            | "~~"
                    )
                }
                _ => false,
            };
            if is_trigger && self.could_start_call_head(&tokens[i + 1..]) {
                return true;
            }
            // Also enter the full loop whenever a lambda `->` has a preceding
            // identifier that could shadow an active macro or module binding
            // inside its body. A leading `->` at index 0 has no parameter tokens.
            if i > 0
                && saw_colliding_ident
                && matches!(&tokens[i].item, TokenTree::Op(op, _) if op == "->")
            {
                return true;
            }
            if !saw_colliding_ident
                && i < last_arrow
                && tree_has_colliding_ident(&tokens[i].item, &|s| {
                    self.shadows_active_macro_or_module(s)
                })
            {
                saw_colliding_ident = true;
            }
        }
        false
    }

    /// Resolves either a qualified (`std.os.cmd`) or unqualified (`cmd`) macro
    /// call starting at `tokens[0]`.
    fn lookup_call_head(
        &self,
        tokens: &[Spanned<TokenTree>],
    ) -> Option<(String, MacroEntry, usize)> {
        if let Some(q) = self.lookup_qualified_macro(tokens) {
            return Some(q);
        }
        if let Some(TokenTree::Iden(name)) = tokens.first().map(|t| &t.item) {
            if let Some(entry) = self.lookup(name) {
                return Some((name.clone(), entry, 1));
            }
        }
        None
    }

    /// Processes a `use <root>[.<seg>]*[ as <alias> | .{ ... }]` line during
    /// macro expansion. Imports any matching macros/submodules into the current
    /// expander scope, records re-exported names in `pub_exports` when
    /// `Some` (`@pub use`), and returns `None` when every imported entry was a
    /// compile-time-only macro.
    fn process_use_line(
        &mut self,
        tokens: TokenTrees,
        _line_span: &Span,
        mut pub_exports: Option<&mut Vec<(String, String)>>,
    ) -> Result<Option<TokenTrees>, Syntax> {
        if tokens.len() < 2 {
            return Ok(Some(tokens));
        }

        let root_name = match &tokens[1].item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            _ => return Ok(Some(tokens)),
        };

        let Some((root_mod, qual_root)) = self.lookup_use_module(&root_name) else {
            return Ok(Some(tokens));
        };

        // Parse `.seg1.seg2...` ending in either a single identifier or a `{ ... }` block.
        let mut path: Vec<String> = Vec::new();
        let mut idx = 2;
        let mut block_idx: Option<usize> = None;

        while idx + 1 < tokens.len()
            && matches!(&tokens[idx].item, TokenTree::Op(op, _) if op == ".")
        {
            match &tokens[idx + 1].item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    path.push(s.clone());
                    idx += 2;
                }
                TokenTree::Brace(_) => {
                    block_idx = Some(idx + 1);
                    idx += 2;
                    break;
                }
                _ => return Ok(Some(tokens)),
            }
        }

        // Optional trailing `as <alias>` for `use db as database` or `use net.http as web`.
        let mut trailing_alias: Option<String> = None;
        if block_idx.is_none()
            && idx + 1 < tokens.len()
            && matches!(&tokens[idx].item, TokenTree::Iden(kw) if kw == "as")
        {
            if let TokenTree::Iden(alias) | TokenTree::Label(alias) = &tokens[idx + 1].item {
                trailing_alias = Some(alias.clone());
                idx += 2;
            }
        }

        // Trailing tokens after a valid `use` path — let Parser diagnose syntax errors.
        if idx != tokens.len() {
            return Ok(Some(tokens));
        }

        if let Some(b_idx) = block_idx {
            let Some(target_mod) = root_mod.lookup_path(&path).cloned() else {
                return Ok(Some(tokens));
            };

            let block_span = tokens[b_idx].span.clone();
            let block_lines = match &tokens[b_idx].item {
                TokenTree::Brace(lines) => lines,
                _ => unreachable!(),
            };

            let entries = split_brace_entries(block_lines);

            let mut qualify_path = Vec::with_capacity(1 + path.len());
            qualify_path.push(qual_root);
            qualify_path.extend(path.iter().cloned());

            // Wildcard `use m.{..}`: import all compile-time macros & submodules,
            // and keep the `use` line so `Hoister` imports all runtime exports too.
            if entries.len() == 1
                && entries[0].len() == 1
                && matches!(&entries[0][0].item, TokenTree::Op(op, _) if op == "..")
            {
                for (k, mut v) in target_mod.macros {
                    if v.qualify_path.is_empty() {
                        v.qualify_path = qualify_path.clone();
                    }
                    if let Some(ref mut pe) = pub_exports {
                        pe.push((k.clone(), k.clone()));
                    }
                    self.define(k, v);
                }
                for (k, sub) in target_mod.submodules {
                    if let Some(ref mut pe) = pub_exports {
                        pe.push((k.clone(), k.clone()));
                    }
                    self.define_module(k, sub);
                }
                return Ok(Some(tokens));
            }

            let mut remaining_entries: Vec<Vec<Spanned<TokenTree>>> = Vec::new();
            let mut imported_any_macro = false;

            for entry in entries {
                let parsed_entry = match entry.as_slice() {
                    [tok] => match &tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => Some((s.clone(), s.clone())),
                        _ => None,
                    },
                    [orig, kw_as, alias]
                        if matches!(&kw_as.item, TokenTree::Iden(kw) if kw == "as") =>
                    {
                        match (&orig.item, &alias.item) {
                            (
                                TokenTree::Iden(o) | TokenTree::Label(o),
                                TokenTree::Iden(a) | TokenTree::Label(a),
                            ) => Some((o.clone(), a.clone())),
                            _ => None,
                        }
                    }
                    _ => None,
                };

                if let Some((orig, local)) = parsed_entry {
                    if let Some(mac) = target_mod.macros.get(&orig) {
                        let mut imported = mac.clone();
                        if imported.qualify_path.is_empty() {
                            imported.qualify_path = qualify_path.clone();
                        }
                        if let Some(ref mut pe) = pub_exports {
                            pe.push((local.clone(), local.clone()));
                        }
                        self.define(local, imported);
                        imported_any_macro = true;
                        continue;
                    }
                    if let Some(sub) = target_mod.submodules.get(&orig) {
                        if let Some(ref mut pe) = pub_exports {
                            pe.push((local.clone(), local.clone()));
                        }
                        self.define_module(local, sub.clone());
                    }
                }
                remaining_entries.push(entry);
            }

            if !imported_any_macro {
                return Ok(Some(tokens));
            }
            if remaining_entries.is_empty() {
                return Ok(None);
            }

            // Rebuild `{ ... }` block containing only the remaining runtime items.
            let rebuilt_lines: Vec<Spanned<TokenTrees>> = remaining_entries
                .into_iter()
                .map(|entry| {
                    let s = Spanned::build(&entry).unwrap_or_else(|| block_span.clone());
                    Spanned::new(entry, s)
                })
                .collect();
            let mut out = tokens;
            out[b_idx] = Spanned::new(TokenTree::Brace(rebuilt_lines), block_span);
            Ok(Some(out))
        } else if let Some(leaf) = path.pop() {
            let Some(target_mod) = root_mod.lookup_path(&path).cloned() else {
                return Ok(Some(tokens));
            };
            let local_name = trailing_alias.unwrap_or_else(|| leaf.clone());
            if let Some(mac) = target_mod.macros.get(&leaf) {
                let mut imported = mac.clone();
                if imported.qualify_path.is_empty() {
                    let mut qualify_path = Vec::with_capacity(1 + path.len());
                    qualify_path.push(qual_root);
                    qualify_path.extend(path);
                    imported.qualify_path = qualify_path;
                }
                if let Some(ref mut pe) = pub_exports {
                    pe.push((local_name.clone(), local_name.clone()));
                }
                self.define(local_name, imported);
                return Ok(None);
            }
            if let Some(sub) = target_mod.submodules.get(&leaf) {
                if let Some(ref mut pe) = pub_exports {
                    pe.push((local_name.clone(), local_name.clone()));
                }
                self.define_module(local_name, sub.clone());
            }
            Ok(Some(tokens))
        } else {
            // Bare module import: `use db` or `use db as database`.
            let local_name = trailing_alias.unwrap_or(root_name);
            if let Some(ref mut pe) = pub_exports {
                pe.push((local_name.clone(), local_name.clone()));
            }
            self.define_module(local_name, root_mod);
            Ok(Some(tokens))
        }
    }

    /// Expands a `|`-delimited `match` / `handle` / `restart` arm line, pushing
    /// each arm's pattern bindings onto `shadowed_scopes` across its `if` /
    /// `where` guard and `->` body so pattern variables shadow same-named
    /// unsigiled macros.
    fn expand_match_arm_line(
        &mut self,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<TokenTrees, Syntax> {
        let mut out = Vec::with_capacity(tokens.len());
        let arm_ranges = crate::compiler::parse::split_arm_ranges_with_cond_bind(
            &tokens,
            self.lookup("if-let").is_some(),
            self.lookup("when-match").is_some(),
        );

        if arm_ranges.len() == 1 && arm_ranges[0] == (0, tokens.len()) {
            // Fast move path: avoids O(N^2) cloning of nested `match` blocks across
            // single-arm lines (`| pat -> body`).
            let mut toks = tokens;
            if toks.is_empty() {
                return Ok(out);
            }
            let bar = toks.remove(0);
            out.push(bar);
            let arrow_rel = toks
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
            let Some(arrow_pos) = arrow_rel else {
                self.expand_inline_macros_into(
                    &mut out,
                    toks,
                    line_span,
                    depth,
                    InlineExpandCtx::AFTER_HEAD,
                )?;
                return Ok(out);
            };
            let guard_pos = find_guard_keyword(&toks[..arrow_pos]);
            let pat_len = guard_pos.unwrap_or(arrow_pos);
            let after_pat = toks.split_off(pat_len);
            let mut arm_shadows = HashSet::new();
            if self.has_any_macro_in_scope() {
                collect_surface_pat_names(&toks, &mut arm_shadows, &|s| {
                    self.shadows_active_macro_or_module(s)
                });
            }
            for tok in toks {
                out.push(self.walk(tok, depth)?);
            }
            if !arm_shadows.is_empty() {
                self.push_shadow_scope(arm_shadows);
                let expanded_res = self.expand_inline_macros_into(
                    &mut out,
                    after_pat,
                    line_span,
                    depth,
                    InlineExpandCtx::BLOCK_LINE,
                );
                self.pop_shadow_scope();
                expanded_res?;
            } else {
                self.expand_inline_macros_into(
                    &mut out,
                    after_pat,
                    line_span,
                    depth,
                    InlineExpandCtx::BLOCK_LINE,
                )?;
            }
            return Ok(out);
        }

        self.expand_match_arm_line_multi(tokens, arm_ranges, line_span, depth, out)
    }

    #[inline(never)]
    fn expand_match_arm_line_multi(
        &mut self,
        tokens: TokenTrees,
        arm_ranges: Vec<(usize, usize)>,
        line_span: &Span,
        depth: usize,
        mut out: TokenTrees,
    ) -> Result<TokenTrees, Syntax> {
        for (start, end) in arm_ranges {
            let slice = &tokens[start..end];
            if slice.is_empty() {
                continue;
            }
            // Keep the leading `|` token verbatim.
            out.push(slice[0].clone());
            let rest = &slice[1..];
            let arrow_rel = rest
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
            let Some(arrow_pos) = arrow_rel else {
                self.expand_inline_macros_into(
                    &mut out,
                    rest.to_vec(),
                    line_span,
                    depth,
                    InlineExpandCtx::AFTER_HEAD,
                )?;
                continue;
            };
            let pat_and_guard = &rest[..arrow_pos];
            let guard_pos = find_guard_keyword(pat_and_guard);
            let pat_slice = match guard_pos {
                Some(gp) => &pat_and_guard[..gp],
                None => pat_and_guard,
            };
            let mut arm_shadows = HashSet::new();
            if self.has_any_macro_in_scope() {
                collect_surface_pat_names(pat_slice, &mut arm_shadows, &|s| {
                    self.shadows_active_macro_or_module(s)
                });
            }
            for tok in pat_slice {
                out.push(self.walk(tok.clone(), depth)?);
            }
            let after_pat = rest[pat_slice.len()..].to_vec();
            if !arm_shadows.is_empty() {
                self.push_shadow_scope(arm_shadows);
                let expanded_res = self.expand_inline_macros_into(
                    &mut out,
                    after_pat,
                    line_span,
                    depth,
                    InlineExpandCtx::BLOCK_LINE,
                );
                self.pop_shadow_scope();
                expanded_res?;
            } else {
                self.expand_inline_macros_into(
                    &mut out,
                    after_pat,
                    line_span,
                    depth,
                    InlineExpandCtx::BLOCK_LINE,
                )?;
            }
        }

        Ok(out)
    }

    /// Expands a `grammar [Name] do ... end` body block without allowing local
    /// macros (such as `macro flags = ...` or `macro token = ...`) to hijack
    /// `flags #{...}` or `token`/`rule`/`regex` declarations, while still
    /// expanding expressions inside `..Base` spreads normally.
    #[inline(never)]
    fn expand_grammar_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if self.tree_depth >= MAX_TREE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum structural nesting depth ({}) exceeded during macro expansion",
                    MAX_TREE_DEPTH
                ),
                &block_span,
            ));
        }
        self.tree_depth += 1;
        let res = (|| {
            let mut out_lines = Vec::with_capacity(lines.len());
            for line in lines {
                let Spanned {
                    item: tokens,
                    span: line_span,
                } = line;
                if tokens.is_empty() {
                    continue;
                }
                match &tokens[0].item {
                    TokenTree::Iden(kw)
                        if matches!(
                            kw.as_str(),
                            "flags" | "proto" | "multi" | "token" | "rule" | "regex"
                        ) =>
                    {
                        out_lines.push(Spanned::new(tokens, line_span));
                    }
                    TokenTree::Op(op, _) if op == ".." => {
                        if tokens.len() <= 1 {
                            out_lines.push(Spanned::new(tokens, line_span));
                        } else {
                            let mut iter = tokens.into_iter();
                            let spread_tok = iter.next().unwrap();
                            let rest: TokenTrees = iter.collect();
                            let rest_span =
                                Spanned::build(&rest).unwrap_or_else(|| line_span.clone());
                            let expanded_rest = if let Some(mac_line) =
                                self.expand_block_try_head_macro(&rest, &rest_span, depth)?
                            {
                                mac_line.item
                            } else {
                                self.expand_inline_macros(rest, &rest_span, depth)?
                            };
                            let mut rebuilt = Vec::with_capacity(1 + expanded_rest.len());
                            rebuilt.push(spread_tok);
                            rebuilt.extend(expanded_rest);
                            out_lines.push(Spanned::new(rebuilt, line_span));
                        }
                    }
                    _ => {
                        out_lines.push(Spanned::new(tokens, line_span));
                    }
                }
            }
            Ok(Spanned::new(TokenTree::Block(out_lines), block_span))
        })();
        self.tree_depth -= 1;
        res
    }

    /// Expands a `cond do | test -> body ... [| else -> body] end` block in
    /// expression mode so macros in arm conditions expand cleanly and condition
    /// identifiers never shadow macros in arm bodies.
    #[inline(never)]
    fn expand_cond_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if self.tree_depth >= MAX_TREE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum structural nesting depth ({}) exceeded during macro expansion",
                    MAX_TREE_DEPTH
                ),
                &block_span,
            ));
        }
        self.tree_depth += 1;
        let res = (|| {
            let mut out_lines = Vec::with_capacity(lines.len());
            for line in lines {
                let Spanned {
                    item: tokens,
                    span: line_span,
                } = line;
                if tokens.is_empty() {
                    continue;
                }
                if !matches!(&tokens[0].item, TokenTree::Op(op, _) if op == "|") {
                    let walked = self.expand_inline_macros(tokens, &line_span, depth)?;
                    out_lines.push(Spanned::new(walked, line_span));
                    continue;
                }
                let arm_ranges = crate::compiler::parse::split_arm_ranges_with_cond_bind(
            &tokens,
            self.lookup("if-let").is_some(),
            self.lookup("when-match").is_some(),
        );
                let mut line_out = Vec::with_capacity(tokens.len());
                for (start, end) in arm_ranges {
                    let slice = &tokens[start..end];
                    if slice.is_empty() {
                        continue;
                    }
                    line_out.push(slice[0].clone());
                    let rest = &slice[1..];
                    let arrow_rel = rest
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
                    let Some(arrow_pos) = arrow_rel else {
                        self.expand_cond_expr_slice(
                            &mut line_out,
                            rest.to_vec(),
                            &line_span,
                            depth,
                        )?;
                        continue;
                    };
                    let cond_slice = &rest[..arrow_pos];
                    if cond_slice.len() == 1
                        && matches!(&cond_slice[0].item, TokenTree::Iden(s) if s == "else")
                    {
                        line_out.push(cond_slice[0].clone());
                    } else {
                        let cond_span =
                            Spanned::build(cond_slice).unwrap_or_else(|| line_span.clone());
                        self.expand_cond_expr_slice(
                            &mut line_out,
                            cond_slice.to_vec(),
                            &cond_span,
                            depth,
                        )?;
                    }
                    self.expand_inline_macros_into(
                        &mut line_out,
                        rest[arrow_pos..].to_vec(),
                        &line_span,
                        depth,
                        InlineExpandCtx::BLOCK_LINE,
                    )?;
                }
                out_lines.push(Spanned::new(line_out, line_span));
            }
            Ok(Spanned::new(TokenTree::Block(out_lines), block_span))
        })();
        self.tree_depth -= 1;
        res
    }

    #[inline(never)]
    fn expand_cond_expr_slice(
        &mut self,
        out: &mut TokenTrees,
        tokens: TokenTrees,
        span: &Span,
        depth: usize,
    ) -> Result<(), Syntax> {
        if tokens.is_empty() {
            return Ok(());
        }
        let lowered = self.lower_quotes_in_tokens(tokens)?;
        if self.has_any_macro_in_scope() {
            if let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered) {
                if !is_lambda_or_eq_lhs(&name, &lowered, head_len) {
                    let arg_start = head_len;
                    let end_idx = match macro_syntax_kind(&name) {
                        MacroSyntaxKind::BlockTerminated
                        | MacroSyntaxKind::ConditionalBind
                        | MacroSyntaxKind::DiscardAll => {
                            let cond_blocks =
                                find_cond_block_indices(&lowered, InlineExpandCtx::BLOCK_LINE);
                            find_macro_arg_end(
                                &name,
                                &lowered,
                                arg_start,
                                MacroArgStop::NONE,
                                None,
                                Some(&cond_blocks),
                            )
                        }
                        MacroSyntaxKind::Default => {
                            find_cond_expr_default_macro_end(&lowered, arg_start)
                        }
                    };
                    let has_args = end_idx > arg_start;
                    if has_args || macro_fn.accepts_zero_args {
                        let call_slice = &lowered[..end_idx];
                        let call_span = Spanned::build(call_slice).unwrap_or_else(|| span.clone());
                        let expanded = self.invoke_macro(
                            &name,
                            macro_fn,
                            &lowered[arg_start..end_idx],
                            &call_span,
                            depth,
                        )?;
                        let expanded = self.walk(expanded, depth + 1)?;
                        if end_idx < lowered.len() {
                            let expr_tok = if matches!(expanded.item, TokenTree::Block(_)) {
                                let sp = expanded.span.clone();
                                Spanned::new(TokenTree::Form(vec![expanded]), sp)
                            } else {
                                expanded
                            };
                            out.push(expr_tok);
                            self.expand_inline_macros_into(
                                out,
                                lowered[end_idx..].to_vec(),
                                span,
                                depth,
                                InlineExpandCtx::AFTER_HEAD,
                            )?;
                        } else {
                            out.push(expanded);
                        }
                        return Ok(());
                    }
                }
            }
        }
        self.expand_inline_macros_into(out, lowered, span, depth, InlineExpandCtx::BLOCK_LINE)
    }

    /// Lowers `quote do ... end` / `quote { ... }` templates and expands
    /// unambiguous inline macros within a token sequence:
    /// - `if <macro> <args...> do ... end` and match guards `| pat if <macro> <args...> -> ...`
    /// - `match <macro> <args...> do ... end`
    /// - `else <macro> <args...>`
    /// - `defer <macro> <args...>`
    /// - RHS of `=`, `:=`, `::`, `->`, `|>`, `|?>`, and `,`
    ///   (e.g., `res = unless false do 42 end`, `5 |> adder 10`, `(1, cmd ["echo", "hi"])`)
    fn expand_inline_macros(
        &mut self,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<TokenTrees, Syntax> {
        self.expand_inline_macros_in(tokens, line_span, depth, InlineExpandCtx::BLOCK_LINE)
    }

    fn expand_inline_macros_in(
        &mut self,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
        ctx: InlineExpandCtx,
    ) -> Result<TokenTrees, Syntax> {
        let mut out = Vec::with_capacity(tokens.len());
        self.expand_inline_macros_into(&mut out, tokens, line_span, depth, ctx)?;
        Ok(out)
    }

    fn expand_inline_macros_into(
        &mut self,
        out: &mut TokenTrees,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
        ctx: InlineExpandCtx,
    ) -> Result<(), Syntax> {
        let lowered = self.lower_quotes_in_tokens(tokens)?;
        // Fast path: when no token in this sequence can trigger an inline
        // macro call or lambda parameter shadow, move every token directly into
        // `walk` without cloning.
        if !self.has_inline_macro_candidate(&lowered) {
            if self.tree_depth < MAX_TREE_DEPTH
                && lowered.iter().all(|tok| {
                    matches!(
                        tok.item,
                        TokenTree::Iden(_)
                            | TokenTree::Label(_)
                            | TokenTree::Op(_, _)
                            | TokenTree::Lit(_)
                            | TokenTree::Placeholder(_)
                    )
                })
            {
                out.extend(lowered);
                return Ok(());
            }
            let has_block = lowered
                .iter()
                .any(|tok| matches!(tok.item, TokenTree::Block(_)));
            let has_special_kw = has_block
                && lowered.iter().any(|tok| {
                    matches!(
                        &tok.item,
                        TokenTree::Iden(s)
                            if s == "grammar"
                                || (self.may_contain_cond
                                    && matches!(
                                        s.as_str(),
                                        "cond"
                                            | "match"
                                            | "handle"
                                            | "restart"
                                            | "handler"
                                            | "on-effect"
                                            | "on-raise"
                                            | "on-warn"
                                            | "on-restart"
                                    ))
                    )
                });
            if !has_special_kw {
                out.reserve(lowered.len());
                for tok in lowered {
                    out.push(self.walk(tok, depth)?);
                }
                return Ok(());
            }
            return self.expand_inline_macros_special_fast(out, lowered, depth, ctx);
        }
        let mut pushed_lambda_scopes = 0usize;
        let res = self.expand_inline_macros_loop(
            out,
            lowered,
            line_span,
            depth,
            ctx,
            &mut pushed_lambda_scopes,
        );
        for _ in 0..pushed_lambda_scopes {
            self.pop_shadow_scope();
        }
        res
    }

    #[inline(never)]
    fn expand_inline_macros_special_fast(
        &mut self,
        out: &mut TokenTrees,
        lowered: TokenTrees,
        depth: usize,
        ctx: InlineExpandCtx,
    ) -> Result<(), Syntax> {
        let (cond_blocks, arm_blocks) = if self.may_contain_cond {
            find_cond_and_arm_block_indices(&lowered, ctx)
        } else {
            (Vec::new(), Vec::new())
        };
        out.reserve(lowered.len());
        let mut slots: Vec<Option<Spanned<TokenTree>>> = lowered.into_iter().map(Some).collect();
        let mut i = 0;
        while i < slots.len() {
            if cond_blocks.get(i).copied().unwrap_or(false) {
                out.push(slots[i].take().unwrap());
                let block_tok = slots[i + 1].take().unwrap();
                let block_lines = match block_tok.item.into_parts() {
                    crate::construct::token::TokenTreeParts::Block(ls) => ls,
                    _ => unreachable!(),
                };
                out.push(self.expand_cond_block(block_lines, block_tok.span, depth)?);
                i += 2;
                continue;
            }
            if let Some(b_off) = grammar_block_offset(
                out,
                slots[i].as_ref().map(|t| &t.item),
                slots.get(i + 1).and_then(|o| o.as_ref()).map(|t| &t.item),
                slots.get(i + 2).and_then(|o| o.as_ref()).map(|t| &t.item),
                ctx,
            ) {
                let b_idx = i + b_off;
                out.push(slots[i].take().unwrap());
                if b_off == 2 {
                    out.push(slots[i + 1].take().unwrap());
                }
                let block_tok = slots[b_idx].take().unwrap();
                let block_lines = match block_tok.item.into_parts() {
                    crate::construct::token::TokenTreeParts::Block(ls) => ls,
                    _ => unreachable!(),
                };
                out.push(self.expand_grammar_block(block_lines, block_tok.span, depth)?);
                i = b_idx + 1;
                continue;
            }
            let tok = slots[i].take().unwrap();
            if arm_blocks.get(i).copied().unwrap_or(false)
                && matches!(tok.item, TokenTree::Block(_))
            {
                out.push(self.walk_arm_block(tok, depth)?);
            } else {
                out.push(self.walk(tok, depth)?);
            }
            i += 1;
        }
        Ok(())
    }

    #[inline(never)]
    fn try_expand_inline_if_macro(
        &mut self,
        lowered: &TokenTrees,
        i: usize,
        state: &mut InlineExpandState<'_>,
    ) -> Result<Option<usize>, Syntax> {
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i + 1..]) else {
            return Ok(None);
        };
        let arg_start = i + 1 + head_len;
        if matches!(
            macro_syntax_kind(&name),
            MacroSyntaxKind::BlockTerminated | MacroSyntaxKind::ConditionalBind
        ) && state
            .last_block_idx(lowered)
            .is_none_or(|last| arg_start > last)
        {
            return Ok(None);
        }
        let Some(end_idx) = find_if_cond_macro_end(
            &name,
            lowered,
            arg_start,
            Some(&mut get_inline_caches(&mut state.caches).term_caches),
            Some(&mut state.default_if_cond_stop),
            Some(state.cond_blocks),
        ) else {
            return Ok(None);
        };
        let has_args = end_idx > arg_start;
        if !(has_args || macro_fn.accepts_zero_args) {
            return Ok(None);
        }
        let call_slice = &lowered[i + 1..end_idx];
        let call_span = Spanned::build(call_slice).unwrap_or_else(|| state.line_span.clone());
        let expanded = self.invoke_macro(
            &name,
            macro_fn,
            &lowered[arg_start..end_idx],
            &call_span,
            state.depth,
        )?;
        let expanded = self.walk(expanded, state.depth + 1)?;
        let scrutinee = if matches!(expanded.item, TokenTree::Block(_)) {
            let sp = expanded.span.clone();
            Spanned::new(TokenTree::Form(vec![expanded]), sp)
        } else {
            expanded
        };
        state.out.push(lowered[i].clone());
        state.out.push(scrutinee);
        Ok(Some(end_idx))
    }

    #[inline(never)]
    fn try_expand_inline_match_macro(
        &mut self,
        lowered: &TokenTrees,
        i: usize,
        state: &mut InlineExpandState<'_>,
    ) -> Result<Option<usize>, Syntax> {
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i + 1..]) else {
            return Ok(None);
        };
        let arg_start = i + 1 + head_len;
        let kind = macro_syntax_kind(&name);
        if !macro_fn.accepts_zero_args
            && matches!(kind, MacroSyntaxKind::Default | MacroSyntaxKind::DiscardAll)
        {
            let immediate_stop = match lowered.get(arg_start).map(|t| &t.item) {
                None => true,
                Some(TokenTree::Op(op, _))
                    if kind == MacroSyntaxKind::Default && (op == "|>" || op == "|?>") =>
                {
                    true
                }
                _ => false,
            };
            if immediate_stop {
                return Ok(None);
            }
        }
        let caches = get_inline_caches(&mut state.caches);
        let Some(block_idx) = crate::compiler::parse::find_owner_block(
            lowered,
            i + 1,
            true,
            0,
            Some(&mut caches.match_owner_cache),
            Some(&mut caches.term_caches.grammar_eligible_cache),
        ) else {
            return Ok(None);
        };
        if arg_start > block_idx {
            return Ok(None);
        }
        caches.term_caches.ensure_next_interesting(lowered);
        let end_idx = find_macro_arg_end(
            &name,
            &lowered[..block_idx],
            arg_start,
            MacroArgStop::NONE,
            Some(&mut caches.term_caches),
            Some(state.cond_blocks),
        );
        let has_args = end_idx > arg_start;
        if !(has_args || macro_fn.accepts_zero_args) {
            return Ok(None);
        }
        let call_slice = &lowered[i + 1..end_idx];
        let call_span = Spanned::build(call_slice).unwrap_or_else(|| state.line_span.clone());
        let expanded = self.invoke_macro(
            &name,
            macro_fn,
            &lowered[arg_start..end_idx],
            &call_span,
            state.depth,
        )?;
        let expanded = self.walk(expanded, state.depth + 1)?;
        let scrutinee = if matches!(expanded.item, TokenTree::Block(_)) {
            let sp = expanded.span.clone();
            Spanned::new(TokenTree::Form(vec![expanded]), sp)
        } else {
            expanded
        };
        state.out.push(lowered[i].clone());
        state.out.push(scrutinee);
        Ok(Some(end_idx))
    }

    #[inline(never)]
    fn try_expand_inline_branch_macro(
        &mut self,
        lowered: &TokenTrees,
        i: usize,
        state: &mut InlineExpandState<'_>,
    ) -> Result<Option<usize>, Syntax> {
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i + 1..]) else {
            return Ok(None);
        };
        if is_lambda_or_eq_lhs(&name, &lowered[i + 1..], head_len) {
            return Ok(None);
        }
        let arg_start = i + 1 + head_len;
        let end_idx = find_macro_arg_end(
            &name,
            lowered,
            arg_start,
            MacroArgStop::COMMA_ELSE,
            Some(&mut get_inline_caches(&mut state.caches).term_caches),
            Some(state.cond_blocks),
        );
        let has_args = end_idx > arg_start;
        if !(has_args || macro_fn.accepts_zero_args) {
            return Ok(None);
        }
        let call_tokens = &lowered[i + 1..end_idx];
        let call_span = Spanned::build(call_tokens).unwrap_or_else(|| state.line_span.clone());
        let expanded = self.invoke_macro(
            &name,
            macro_fn,
            &call_tokens[head_len..],
            &call_span,
            state.depth,
        )?;
        let expanded = self.walk(expanded, state.depth + 1)?;
        state.out.push(lowered[i].clone());
        if matches!(
            &expanded.item,
            TokenTree::Form(inner)
                if inner.first().is_some_and(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if"))
        ) {
            let inner = match expanded.item.into_parts() {
                crate::construct::token::TokenTreeParts::Form(inner) => inner,
                _ => unreachable!(),
            };
            state.out.extend(inner);
        } else {
            state.out.push(expanded);
        }
        Ok(Some(end_idx))
    }

    #[inline(never)]
    fn try_expand_inline_rhs_macro(
        &mut self,
        lowered: &TokenTrees,
        i: usize,
        ctx: InlineExpandCtx,
        state: &mut InlineExpandState<'_>,
    ) -> Result<Option<usize>, Syntax> {
        let is_comma_trigger = matches!(&lowered[i].item, TokenTree::Op(op, _) if op == ",");
        let is_where_trigger = matches!(&lowered[i].item, TokenTree::Iden(s) if s == "where");
        let is_assign_or_defer = matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "=" || op == ":=")
            || matches!(&lowered[i].item, TokenTree::Iden(s) if s == "defer");
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i + 1..]) else {
            return Ok(None);
        };
        let next_after_head = lowered.get(i + 1 + head_len).map(|t| &t.item);
        let is_where_as_pattern = head_len == 1
            && matches!(next_after_head, Some(TokenTree::Iden(kw)) if kw == "as")
            && matches!(lowered.get(i + 3).map(|t| &t.item), Some(TokenTree::Iden(_)))
            && matches!(
                lowered.get(i + 4).map(|t| &t.item),
                Some(TokenTree::Op(op, _))
                    if matches!(op.as_str(), "->" | "::" | "=" | ":=" | "|")
            )
            || (head_len == 1
                && matches!(next_after_head, Some(TokenTree::Iden(kw)) if kw == "as")
                && matches!(lowered.get(i + 3).map(|t| &t.item), Some(TokenTree::Iden(_)))
                && matches!(lowered.get(i + 4).map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "where"));
        let is_non_call_rhs = if is_where_trigger {
            is_where_as_pattern
                || matches!(
                    next_after_head,
                    Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | ":=" | "::" | "->" | "|")
                )
        } else {
            is_lambda_or_eq_lhs(&name, &lowered[i + 1..], head_len)
        } || matches!(
                next_after_head,
                Some(TokenTree::Op(op, sp))
                    if (!sp.is_prefix()
                        && matches!(
                            op.as_str(),
                            "+" | "-"
                                | "*"
                                | "/"
                                | "%"
                                | "**"
                                | "~"
                                | "++"
                                | "=="
                                | "!="
                                | "<"
                                | "<="
                                | ">"
                                | ">="
                                | "~~"
                        ))
                        || (!macro_fn.accepts_zero_args
                            && matches!(op.as_str(), "|>" | "|?>"))
            );
        if is_non_call_rhs {
            return Ok(None);
        }
        let arg_start = i + 1 + head_len;
        let is_block_macro = matches!(
            macro_syntax_kind(&name),
            MacroSyntaxKind::BlockTerminated | MacroSyntaxKind::ConditionalBind
        );
        let end_idx = find_macro_arg_end(
            &name,
            lowered,
            arg_start,
            MacroArgStop {
                comma: !(is_assign_or_defer
                    && is_block_macro
                    && !ctx.hard_comma
                    && !ctx.stop_assign_at_comma),
                else_kw: true,
                where_guard: is_where_trigger,
            },
            Some(&mut get_inline_caches(&mut state.caches).term_caches),
            Some(state.cond_blocks),
        );
        let has_args = end_idx > arg_start;
        let zero_arg_ok = !is_comma_trigger && macro_fn.accepts_zero_args;
        if !(has_args || zero_arg_ok) {
            return Ok(None);
        }
        let call_tokens = &lowered[i + 1..end_idx];
        let call_span = Spanned::build(call_tokens).unwrap_or_else(|| state.line_span.clone());
        let expanded = self.invoke_macro(
            &name,
            macro_fn,
            &call_tokens[head_len..],
            &call_span,
            state.depth,
        )?;
        let expanded = self.walk(expanded, state.depth + 1)?;
        state.out.push(lowered[i].clone());
        state.out.push(expanded);
        Ok(Some(end_idx))
    }

    #[inline(never)]
    fn check_inline_infix_macro_err(
        &self,
        lowered: &TokenTrees,
        i: usize,
        prev_op: &str,
        term_caches: &mut BlockTermCaches,
        cond_blocks: &[bool],
    ) -> Result<(), Syntax> {
        if let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i..]) {
            if is_lambda_or_eq_lhs(&name, &lowered[i..], head_len) {
                return Ok(());
            }
            let arg_start = i + head_len;
            let end_idx = find_macro_arg_end(
                &name,
                lowered,
                arg_start,
                MacroArgStop::COMMA_ELSE,
                Some(term_caches),
                Some(cond_blocks),
            );
            let has_args = end_idx > arg_start;
            if has_args || macro_fn.accepts_zero_args {
                return Err(Syntax::error(
                    &format!(
                        "Unparenthesized macro `{0}` cannot appear directly after infix operator `{1}`; parenthesize the macro call (e.g. `... {1} ({0} ...)`)",
                        name, prev_op
                    ),
                    &lowered[i].span,
                ));
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn expand_inline_macros_loop(
        &mut self,
        out: &mut TokenTrees,
        lowered: TokenTrees,
        line_span: &Span,
        depth: usize,
        ctx: InlineExpandCtx,
        pushed_lambda_scopes: &mut usize,
    ) -> Result<(), Syntax> {
        let (cond_blocks, arm_blocks) = if self.may_contain_cond {
            find_cond_and_arm_block_indices(&lowered, ctx)
        } else {
            (Vec::new(), Vec::new())
        };
        out.reserve(lowered.len());
        let mut state = InlineExpandState {
            out,
            line_span,
            depth,
            caches: None,
            last_block_idx: None,
            default_if_cond_stop: None,
            cond_blocks: &cond_blocks,
        };
        let mut i = 0;
        let mut expr_start = 0usize;
        let mut in_type_ann = false;

        while i < lowered.len() {
            if matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "::") {
                in_type_ann = true;
            } else if matches!(&lowered[i].item, TokenTree::Op(op, _) if op == ",") {
                for _ in 0..*pushed_lambda_scopes {
                    self.pop_shadow_scope();
                }
                *pushed_lambda_scopes = 0;
                in_type_ann = false;
                expr_start = i + 1;
            } else if matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "->") {
                if !in_type_ann && i > expr_start {
                    let pat_slice = &lowered[expr_start..i];
                    let pat_end = pat_slice
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Iden(kw) if kw == "if"))
                        .unwrap_or(pat_slice.len());
                    let mut lam_shadows = HashSet::new();
                    collect_surface_pat_names(&pat_slice[..pat_end], &mut lam_shadows, &|s| {
                        self.shadows_active_macro_or_module(s)
                    });
                    if !lam_shadows.is_empty() {
                        self.push_shadow_scope(lam_shadows);
                        *pushed_lambda_scopes += 1;
                    }
                }
                in_type_ann = false;
                expr_start = i + 1;
            } else if matches!(&lowered[i].item, TokenTree::Op(op, _) if matches!(op.as_str(), "=" | ":=" | "|>" | "|?>"))
                || matches!(&lowered[i].item, TokenTree::Iden(kw) if matches!(kw.as_str(), "else" | "if" | "match"))
            {
                if matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "=")
                    || matches!(&lowered[i].item, TokenTree::Iden(kw) if kw == "else")
                {
                    in_type_ann = false;
                }
                expr_start = i + 1;
            }

            if matches!(&lowered[i].item, TokenTree::Iden(s) if s == "if") && i + 1 < lowered.len() {
                if let Some(next_i) = self.try_expand_inline_if_macro(&lowered, i, &mut state)? {
                    i = next_i;
                    continue;
                }
            }

            if matches!(&lowered[i].item, TokenTree::Iden(s) if s == "match")
                && i + 1 < lowered.len()
            {
                if let Some(next_i) =
                    self.try_expand_inline_match_macro(&lowered, i, &mut state)?
                {
                    i = next_i;
                    continue;
                }
            }

            if matches!(&lowered[i].item, TokenTree::Iden(s) if s == "else")
                && i + 1 < lowered.len()
            {
                if let Some(next_i) =
                    self.try_expand_inline_branch_macro(&lowered, i, &mut state)?
                {
                    i = next_i;
                    continue;
                }
            }

            let prev_is_dot =
                i > 0 && matches!(&lowered[i - 1].item, TokenTree::Op(op, _) if op == ".");
            let is_comma_trigger = matches!(&lowered[i].item, TokenTree::Op(op, _) if op == ",");
            let is_pipe_trigger =
                matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "|>" || op == "|?>");
            let is_rhs_trigger = is_comma_trigger
                || is_pipe_trigger
                || matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "=" || op == ":=" || op == "->" || op == "::")
                || (!prev_is_dot
                    && matches!(&lowered[i].item, TokenTree::Iden(s) if s == "defer" || s == "where"));
            if is_rhs_trigger && i + 1 < lowered.len() {
                if let Some(next_i) =
                    self.try_expand_inline_rhs_macro(&lowered, i, ctx, &mut state)?
                {
                    i = next_i;
                    continue;
                }
            }

            if i > 0 {
                let prev_infix_op: Option<&str> = match &lowered[i - 1].item {
                    TokenTree::Op(op, sp)
                        if matches!(
                            op.as_str(),
                            "+" | "-"
                                | "*"
                                | "/"
                                | "**"
                                | "~"
                                | "++"
                                | "=="
                                | "!="
                                | "<"
                                | "<="
                                | ">"
                                | ">="
                                | "~~"
                        ) && !sp.is_prefix() =>
                    {
                        Some(op.as_str())
                    }
                    TokenTree::Iden(kw)
                        if matches!(kw.as_str(), "and" | "or" | "mod" | "rem") =>
                    {
                        Some(kw.as_str())
                    }
                    _ => None,
                };
                if let Some(prev_op) = prev_infix_op {
                    self.check_inline_infix_macro_err(
                        &lowered,
                        i,
                        prev_op,
                        &mut get_inline_caches(&mut state.caches).term_caches,
                        state.cond_blocks,
                    )?;
                }
            }

            if cond_blocks.get(i).copied().unwrap_or(false) {
                state.out.push(lowered[i].clone());
                let block_tok = lowered[i + 1].clone();
                let block_lines = match block_tok.item.into_parts() {
                    crate::construct::token::TokenTreeParts::Block(ls) => ls,
                    _ => unreachable!(),
                };
                state
                    .out
                    .push(self.expand_cond_block(block_lines, block_tok.span, state.depth)?);
                i += 2;
                continue;
            }

            if matches!(&lowered[i].item, TokenTree::Iden(kw) if kw == "grammar") {
                if let Some(b_off) = grammar_block_offset_cached(
                    state.out,
                    &lowered,
                    i,
                    ctx,
                    &mut get_inline_caches(&mut state.caches).term_caches.grammar_eligible_cache,
                ) {
                    let b_idx = i + b_off;
                    state.out.push(lowered[i].clone());
                    if b_off == 2 {
                        state.out.push(lowered[i + 1].clone());
                    }
                    let block_tok = lowered[b_idx].clone();
                    let block_lines = match block_tok.item.into_parts() {
                        crate::construct::token::TokenTreeParts::Block(ls) => ls,
                        _ => unreachable!(),
                    };
                    state.out.push(self.expand_grammar_block(
                        block_lines,
                        block_tok.span,
                        state.depth,
                    )?);
                    i = b_idx + 1;
                    continue;
                }
            }

            if arm_blocks.get(i).copied().unwrap_or(false)
                && matches!(lowered[i].item, TokenTree::Block(_))
            {
                state
                    .out
                    .push(self.walk_arm_block(lowered[i].clone(), state.depth)?);
            } else {
                state.out.push(self.walk(lowered[i].clone(), state.depth)?);
            }
            i += 1;
        }

        Ok(())
    }

    fn expand_seq_elements(
        &mut self,
        trees: TokenTrees,
        span: &Span,
        depth: usize,
    ) -> Result<TokenTrees, Syntax> {
        let lowered = self.lower_quotes_in_tokens(trees)?;
        if let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered) {
            let is_binding_lhs = matches!(
                lowered.get(head_len).map(|t| &t.item),
                Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | ":=" | "::" | "->")
            );
            let end_idx =
                find_macro_arg_end(&name, &lowered, head_len, MacroArgStop::COMMA, None, None);
            if !is_binding_lhs && end_idx > head_len {
                let call_span = Spanned::build(&lowered[..end_idx]).unwrap_or_else(|| span.clone());
                let expanded = self.invoke_macro(
                    &name,
                    macro_fn,
                    &lowered[head_len..end_idx],
                    &call_span,
                    depth,
                )?;
                let expanded = self.walk(expanded, depth + 1)?;
                let mut out = vec![expanded];
                if end_idx < lowered.len() {
                    out.extend(self.expand_inline_macros_in(
                        lowered[end_idx..].to_vec(),
                        span,
                        depth,
                        InlineExpandCtx::SEQ_AFTER_HEAD,
                    )?);
                }
                return Ok(out);
            }
        }
        self.expand_inline_macros_in(lowered, span, depth, InlineExpandCtx::SEQ_START)
    }

    fn expand_form(
        &mut self,
        form: TokenTrees,
        span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if let Some((name, macro_fn, head_len)) = self.lookup_call_head(&form) {
            let is_binding_lhs = is_lambda_or_eq_lhs(&name, &form, head_len);
            if !is_binding_lhs {
                let end_idx =
                    find_macro_arg_end(&name, &form, head_len, MacroArgStop::COMMA, None, None);
                // Avoid misreading `(cmd, x) -> ...` (0-arg name before `,`) as a macro call.
                let is_bare_tuple_elem = end_idx == head_len
                    && end_idx < form.len()
                    && matches!(&form[end_idx].item, TokenTree::Op(op, _) if op == ",");
                if !is_bare_tuple_elem {
                    let call_span =
                        Spanned::build(&form[..end_idx]).unwrap_or_else(|| span.clone());
                    let expanded = self.invoke_macro(
                        &name,
                        macro_fn,
                        &form[head_len..end_idx],
                        &call_span,
                        depth,
                    )?;
                    let expanded = self.walk(expanded, depth + 1)?;
                    if end_idx == form.len() {
                        return Ok(expanded);
                    }
                    let mut out = vec![expanded];
                    out.extend(self.expand_inline_macros_in(
                        form[end_idx..].to_vec(),
                        &span,
                        depth,
                        InlineExpandCtx::PAREN_AFTER_HEAD,
                    )?);
                    return Ok(Spanned::new(TokenTree::Form(out), span));
                }
            }
        }

        let walked =
            self.expand_inline_macros_in(form, &span, depth, InlineExpandCtx::PAREN_LINE)?;
        Ok(Spanned::new(TokenTree::Form(walked), span))
    }

    fn expand_fn_form(
        &mut self,
        form: TokenTrees,
        span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if let Some((name, macro_fn, head_len)) = self.lookup_call_head(&form) {
            let is_binding_lhs = is_lambda_or_eq_lhs(&name, &form, head_len);
            if !is_binding_lhs {
                let end_idx =
                    find_macro_arg_end(&name, &form, head_len, MacroArgStop::COMMA, None, None);
                let is_bare_tuple_elem = end_idx == head_len
                    && end_idx < form.len()
                    && matches!(&form[end_idx].item, TokenTree::Op(op, _) if op == ",");
                if !is_bare_tuple_elem {
                    let call_span =
                        Spanned::build(&form[..end_idx]).unwrap_or_else(|| span.clone());
                    let expanded = self.invoke_macro(
                        &name,
                        macro_fn,
                        &form[head_len..end_idx],
                        &call_span,
                        depth,
                    )?;
                    let expanded = self.walk(expanded, depth + 1)?;
                    if end_idx == form.len() {
                        return Ok(Spanned::new(TokenTree::FnForm(vec![expanded]), span));
                    }
                    let mut out = vec![expanded];
                    out.extend(self.expand_inline_macros_in(
                        form[end_idx..].to_vec(),
                        &span,
                        depth,
                        InlineExpandCtx::PAREN_AFTER_HEAD,
                    )?);
                    return Ok(Spanned::new(TokenTree::FnForm(out), span));
                }
            }
        }

        let walked =
            self.expand_inline_macros_in(form, &span, depth, InlineExpandCtx::PAREN_LINE)?;
        Ok(Spanned::new(TokenTree::FnForm(walked), span))
    }

    /// Lowers compile-time `quote do ... end` / `quote { ... }` / `quote (...)` /
    /// `quote #(...)` / `quote [...]` quasiquote templates inside `tokens` into explicit
    /// `TokenTree` constructor expressions supporting `$var`, `$(expr)`, and `..$list`
    /// splicing while preserving caller vs. macro hygiene.
    fn lower_quotes_in_tokens(&self, tokens: TokenTrees) -> Result<TokenTrees, Syntax> {
        let is_quote_container = |tt: &TokenTree| {
            matches!(
                tt,
                TokenTree::Block(_)
                    | TokenTree::Brace(_)
                    | TokenTree::Set(_)
                    | TokenTree::Form(_)
                    | TokenTree::FnForm(_)
                    | TokenTree::List(_)
            )
        };
        let has_quote = tokens.windows(2).any(|w| {
            matches!(&w[0].item, TokenTree::Iden(s) if s == "quote")
                && is_quote_container(&w[1].item)
        });
        if !has_quote {
            return Ok(tokens);
        }
        let mut out = Vec::with_capacity(tokens.len());
        let mut iter = tokens.into_iter().peekable();
        while let Some(tok) = iter.next() {
            if matches!(&tok.item, TokenTree::Iden(s) if s == "quote")
                && iter.peek().is_some_and(|next| is_quote_container(&next.item))
            {
                let next = iter.next().unwrap();
                let q_span = Span::combine(&tok.span, &next.span);
                let lowered = lower_quote_root(&next, &q_span)?;
                out.push(lowered);
            } else {
                out.push(tok);
            }
        }
        Ok(out)
    }

    fn register_macro(
        &mut self,
        mut tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<(), Syntax> {
        if tokens.len() < 4 {
            return Err(Syntax::error(
                "Expected `macro <name> = <args> -> <body>`",
                line_span,
            ));
        }

        let name = match &tokens[1].item {
            TokenTree::Iden(name) => name.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a macro name after `macro`, found {}", other),
                    &tokens[1].span,
                ))
            }
        };

        if !matches!(&tokens[2].item, TokenTree::Op(op, _) if op == "=") {
            return Err(Syntax::error(
                "Expected `=` after macro name (e.g. `macro foo = [x] -> ...`)",
                &tokens[2].span,
            ));
        }

        let rhs_tokens = tokens.split_off(3);
        let rhs_span = Spanned::build(&rhs_tokens).unwrap_or_else(|| line_span.clone());

        // Allow a macro body to use previously defined macros.
        let rhs_block = Spanned::new(
            TokenTree::Block(vec![Spanned::new(rhs_tokens, rhs_span.clone())]),
            rhs_span.clone(),
        );
        let expanded_rhs = self.walk(rhs_block, depth)?;
        let accepts_zero_args = macro_tree_accepts_zero_args(&expanded_rhs.item);

        self.total_expansions += 1;
        if self.total_expansions > MAX_TOTAL_EXPANSIONS {
            return Err(Syntax::error(
                &format!(
                    "Macro expansion limit ({}) exceeded while defining `{}`",
                    MAX_TOTAL_EXPANSIONS, name
                ),
                line_span,
            ));
        }
        let step_budget = self.remaining_total_steps.min(MAX_MACRO_STEPS);
        if step_budget == 0 {
            return Err(Syntax::error(
                &format!(
                    "Cumulative macro step budget ({}) exceeded while defining `{}`",
                    MAX_TOTAL_MACRO_STEPS, name
                ),
                line_span,
            ));
        }

        let (def_module_id, def_module_exports) = self
            .module_stack
            .last()
            .map(|(id, ex)| (*id, Arc::clone(ex)))
            .unwrap_or_else(|| (0, Arc::new(HashSet::new())));

        let body_hash = hash_macro_body(&expanded_rhs.item);

        #[cfg(feature = "std")]
        if line_span.source().is_builtin_std() && rhs_span.source().is_builtin_std() {
            let name_arc: Arc<str> = Arc::from(name.as_str());
            self.define(
                name,
                MacroEntry {
                    closure: MacroClosure::LazyBuiltin {
                        name: name_arc,
                        expanded_rhs: Arc::new(expanded_rhs),
                        rhs_span,
                        compiled: Arc::new(std::sync::OnceLock::new()),
                    },
                    body_hash,
                    def_module_exports,
                    def_module_private_helpers: Arc::new(HashSet::new()),
                    def_module_id,
                    qualify_path: Vec::new(),
                    accepts_zero_args,
                },
            );
            return Ok(());
        }

        let (closure, used_steps) =
            compile_macro_closure_from_tree(&name, expanded_rhs, &rhs_span, step_budget)?;
        self.remaining_total_steps = self.remaining_total_steps.saturating_sub(used_steps);
        self.define(
            name,
            MacroEntry {
                closure: MacroClosure::Compiled(closure),
                body_hash,
                def_module_exports,
                def_module_private_helpers: Arc::new(HashSet::new()),
                def_module_id,
                qualify_path: Vec::new(),
                accepts_zero_args,
            },
        );
        Ok(())
    }

    fn invoke_macro(
        &mut self,
        name: &str,
        macro_entry: MacroEntry,
        args: &[Spanned<TokenTree>],
        call_span: &Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if depth >= MAX_EXPANSION_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Macro `{}` exceeded maximum expansion depth ({})",
                    name, MAX_EXPANSION_DEPTH
                ),
                call_span,
            ));
        }
        self.total_expansions += 1;
        if self.total_expansions > MAX_TOTAL_EXPANSIONS {
            return Err(Syntax::error(
                &format!(
                    "Macro expansion limit ({}) exceeded while expanding `{}`",
                    MAX_TOTAL_EXPANSIONS, name
                ),
                call_span,
            ));
        }
        let step_budget = self.remaining_total_steps.min(MAX_MACRO_STEPS);
        if step_budget == 0 {
            return Err(Syntax::error(
                &format!(
                    "Cumulative macro step budget ({}) exceeded while expanding `{}`",
                    MAX_TOTAL_MACRO_STEPS, name
                ),
                call_span,
            ));
        }

        let mut span_table: Vec<SpanTableEntry<'_>> = Vec::new();
        let encoded_args = Data::list(
            args.iter()
                .map(|arg| encode_spanned_tree(arg, &mut span_table))
                .collect(),
        );

        let closure = macro_entry.closure.resolve()?;
        let (result_data, used_steps) = Fiber::call_closure_bounded_with_steps(
            closure,
            encoded_args,
            call_span.clone(),
            MAX_MACRO_FRAMES,
            step_budget,
            MAX_MACRO_MEMORY_BYTES,
        )
        .map_err(|trace| {
            Syntax::error(
                &format!("Error while expanding macro `{}`:\n{}", name, trace),
                call_span,
            )
        })?;
        self.remaining_total_steps = self.remaining_total_steps.saturating_sub(used_steps);

        let call_node_cap = self.remaining_decoded_nodes.min(MAX_DECODED_NODES);
        let mut remaining_nodes = call_node_cap;
        let raw = decode_raw_tree(
            result_data,
            &span_table,
            call_span,
            false,
            &mut remaining_nodes,
            0,
        )?;
        let decoded_used = call_node_cap.saturating_sub(remaining_nodes);
        self.remaining_decoded_nodes = self.remaining_decoded_nodes.saturating_sub(decoded_used);
        let expansion_id = self.next_expansion_id;
        self.next_expansion_id += 1;

        let mut binders = HashSet::new();
        collect_macro_binders(&raw, &mut binders);

        let current_mod_id = self.module_stack.last().map(|(id, _)| *id).unwrap_or(0);
        let qualify = if !macro_entry.qualify_path.is_empty()
            && (!macro_entry.def_module_exports.is_empty()
                || !macro_entry.def_module_private_helpers.is_empty())
            && macro_entry.def_module_id != current_mod_id
        {
            Some((
                macro_entry.qualify_path.as_slice(),
                macro_entry.def_module_exports.as_ref(),
                macro_entry.def_module_private_helpers.as_ref(),
            ))
        } else {
            None
        };
        let mut hygienic = apply_hygiene(raw, &binders, expansion_id, false, qualify);
        if !self.may_contain_cond && token_tree_contains_cond(&hygienic.item) {
            self.may_contain_cond = true;
        }
        let origin = Arc::new(MacroOrigin {
            macro_name: name.to_string(),
            call_site: call_span.clone(),
        });
        stamp_macro_origin(&mut hygienic, &origin, &mut self.next_synth_id);
        Ok(hygienic)
    }
}

/// Recursively stamps `origin` and a unique deterministic `synthetic_id` onto
/// every node in an expanded token tree so downstream parser, hoister,
/// type-checker diagnostics, and `SpanKey`-indexed trait/contract/float tables
/// retain full provenance without collisions across synthesized sibling nodes.
fn stamp_macro_origin(
    node: &mut Spanned<TokenTree>,
    origin: &Arc<MacroOrigin>,
    next_synth_id: &mut u32,
) {
    let synth_id = *next_synth_id;
    *next_synth_id = next_synth_id.wrapping_add(1).max(1);
    node.span = node
        .span
        .with_shared_macro_origin(origin)
        .with_synthetic_id(synth_id);
    match &mut node.item {
        TokenTree::Block(lines) | TokenTree::Brace(lines) => {
            for line in lines {
                let line_id = *next_synth_id;
                *next_synth_id = next_synth_id.wrapping_add(1).max(1);
                line.span = line
                    .span
                    .with_shared_macro_origin(origin)
                    .with_synthetic_id(line_id);
                for tok in &mut line.item {
                    stamp_macro_origin(tok, origin, next_synth_id);
                }
            }
        }
        TokenTree::Set(items)
        | TokenTree::List(items)
        | TokenTree::Form(items)
        | TokenTree::FnForm(items) => {
            for item in items {
                stamp_macro_origin(item, origin, next_synth_id);
            }
        }
        TokenTree::Iden(_)
        | TokenTree::Label(_)
        | TokenTree::Op(_, _)
        | TokenTree::Lit(_)
        | TokenTree::Placeholder(_) => {}
    }
}

/// Private span-table entry created during one macro invocation so caller
/// spans and exact operator spacing round-trip through `{ item, span }`
/// without adding undeclared fields to `Spanned-Token` or cloning per-token
/// `Span` / `String` values.
struct SpanTableEntry<'a> {
    span: &'a Span,
    op: Option<(&'a str, OpSpacing)>,
}

/// Encodes a caller [`Spanned<TokenTree>`] into KikkoScript runtime [`Data`]
/// as `{ item: <TokenTree>, span: <span_id> }`, recording the original [`Span`]
/// in `span_table` so diagnostics, hygiene, and operator spacing survive macro
/// round-trips.
fn encode_spanned_tree<'a>(
    tree: &'a Spanned<TokenTree>,
    span_table: &mut Vec<SpanTableEntry<'a>>,
) -> Data {
    let span_id = span_table.len() as i64;
    let op_meta = match &tree.item {
        TokenTree::Op(s, spacing)
            if !spacing.is_synthetic() && op_variant_tag(s, *spacing) == "Op" =>
        {
            Some((s.as_str(), *spacing))
        }
        _ => None,
    };
    span_table.push(SpanTableEntry {
        span: &tree.span,
        op: op_meta,
    });

    let item = match &tree.item {
        TokenTree::Block(lines) => Data::label(
            "Block",
            Data::list(
                lines
                    .iter()
                    .map(|line| {
                        Data::list(
                            line.item
                                .iter()
                                .map(|tok| encode_spanned_tree(tok, span_table))
                                .collect(),
                        )
                    })
                    .collect(),
            ),
        ),
        TokenTree::Brace(lines) => Data::label(
            "Brace",
            Data::list(
                lines
                    .iter()
                    .map(|line| {
                        Data::list(
                            line.item
                                .iter()
                                .map(|tok| encode_spanned_tree(tok, span_table))
                                .collect(),
                        )
                    })
                    .collect(),
            ),
        ),
        TokenTree::Set(items) => Data::label(
            "Set",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::List(items) => Data::label(
            "List",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::Form(items) => Data::label(
            "Form",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::FnForm(items) => Data::label(
            "Fn-Form",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::Iden(s) => Data::label("Iden", Data::string(s.clone())),
        TokenTree::Label(s) => Data::label("Label", Data::string(s.clone())),
        TokenTree::Op(s, spacing) => {
            Data::label(op_variant_tag(s, *spacing), Data::string(s.clone()))
        }
        TokenTree::Lit(lit) => Data::label("Lit", lit_to_data(lit)),
        TokenTree::Placeholder(slot) => Data::label(
            "Placeholder",
            Data::Integer(slot.map_or(0, i64::from)),
        ),
    };

    Data::record_from_pairs(vec![
        ("item".into(), item),
        ("span".into(), Data::Integer(span_id)),
    ])
}

/// Validates that a macro-decoded `Label` name matches `Lexer` `Token::Label`
/// rules: non-empty, starting with an uppercase alphabetic character, and
/// containing only alphanumeric characters, `_`, or `-` followed by an
/// alphanumeric character (rejecting `__...`, `\x1f`, whitespace, and NUL).
fn is_valid_macro_label_name(name: &str) -> bool {
    let mut chars = name.chars().peekable();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_alphabetic() && first.is_uppercase()) {
        return false;
    }
    while let Some(ch) = chars.next() {
        if ch.is_alphanumeric() || ch == '_' {
            continue;
        }
        if ch == '-' && chars.peek().is_some_and(|next| next.is_alphanumeric()) {
            continue;
        }
        return false;
    }
    true
}

/// Decodes a KikkoScript [`Data`] value returned by a macro into a [`RawTree`].
///
/// Accepts bare `TokenTree` labels (`Iden "x"`, `Block [...]`, ...), spanned
/// records `{ item, span }`, labeled `Spanned { item, span }`, `Ok tree`, and
/// `Err msg` (which raises a compile-time [`Syntax`] error at `call_span`).
fn decode_raw_tree(
    data: Data,
    span_table: &[SpanTableEntry<'_>],
    call_span: &Span,
    is_caller_origin: bool,
    remaining_nodes: &mut usize,
    depth: usize,
) -> Result<RawTree, Syntax> {
    if depth >= MAX_TREE_DEPTH {
        return Err(Syntax::error(
            &format!(
                "Macro output exceeded maximum syntax nesting depth ({})",
                MAX_TREE_DEPTH
            ),
            call_span,
        ));
    }
    if *remaining_nodes == 0 {
        return Err(Syntax::error(
            &format!(
                "Macro output exceeded maximum decoded token node limit ({})",
                MAX_DECODED_NODES
            ),
            call_span,
        ));
    }
    *remaining_nodes -= 1;

    match data {
        Data::Record(map) => {
            let item = map.get("item").cloned().ok_or_else(|| {
                Syntax::error(
                    "Macro returned a record without an `item` field",
                    call_span,
                )
            })?;
            let (node_span, caller, span_op) = match map.get("span") {
                Some(Data::Integer(id)) => usize::try_from(*id)
                    .ok()
                    .and_then(|idx| span_table.get(idx))
                    .map_or_else(
                        || (call_span.clone(), false, None),
                        |entry| (entry.span.clone(), true, entry.op),
                    ),
                _ => (call_span.clone(), false, None),
            };
            let mut decoded = decode_raw_tree(
                item,
                span_table,
                &node_span,
                caller,
                remaining_nodes,
                depth + 1,
            )?;
            if let (Some((orig_op, orig_sp)), RawKind::Op(ref op, ref mut cur_sp)) =
                (span_op, &mut decoded.kind)
            {
                if cur_sp.is_synthetic() && orig_op == op.as_str() {
                    *cur_sp = orig_sp;
                }
            }
            Ok(decoded)
        }
        Data::Label(lbl) => {
            let (tag, inner) = lbl.into_parts();
            match tag.as_str() {
                "Ok" | "Spanned" => decode_raw_tree(
                    inner,
                    span_table,
                    call_span,
                    is_caller_origin,
                    remaining_nodes,
                    depth + 1,
                ),
                "Err" => {
                    let msg = match inner {
                        Data::String(s) => s.into_string(),
                        other => other.format_preview(256),
                    };
                    Err(Syntax::error(&msg, call_span))
                }
                "Block" | "Brace" => {
                    let lines_data = match inner {
                        Data::List(items) => items,
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "`{}` expects a List of lines, found '{}'",
                                    tag,
                                    other.format_preview(256)
                                ),
                                call_span,
                            ))
                        }
                    };
                    let lines = decode_raw_lines(
                        &lines_data,
                        span_table,
                        call_span,
                        remaining_nodes,
                        depth,
                    )?;
                    Ok(RawTree {
                        kind: if tag == "Brace" {
                            RawKind::Brace(lines)
                        } else {
                            RawKind::Block(lines)
                        },
                        span: call_span.clone(),
                    })
                }
                "Set" | "List" | "Form" | "Fn-Form" => {
                    let items = decode_raw_list(
                        inner,
                        &tag,
                        span_table,
                        call_span,
                        remaining_nodes,
                        depth + 1,
                    )?;
                    let kind = match tag.as_str() {
                        "Set" => RawKind::Set(items),
                        "List" => RawKind::List(items),
                        "Fn-Form" => RawKind::FnForm(items),
                        _ => RawKind::Form(items),
                    };
                    Ok(RawTree {
                        kind,
                        span: call_span.clone(),
                    })
                }
                "Placeholder" => match inner {
                    Data::Integer(0) => Ok(RawTree {
                        kind: RawKind::Placeholder(None),
                        span: call_span.clone(),
                    }),
                    Data::Integer(n)
                        if (1..=i64::from(crate::compiler::lex::MAX_PLACEHOLDER_ARITY))
                            .contains(&n) =>
                    {
                        Ok(RawTree {
                            kind: RawKind::Placeholder(Some(n as u16)),
                            span: call_span.clone(),
                        })
                    }
                    other => Err(Syntax::error(
                        &format!(
                            "`Placeholder` expects an Int in 0..={} (0 for `%`, 1..={} for `%1`..`%{}`), found '{}'",
                            crate::compiler::lex::MAX_PLACEHOLDER_ARITY,
                            crate::compiler::lex::MAX_PLACEHOLDER_ARITY,
                            crate::compiler::lex::MAX_PLACEHOLDER_ARITY,
                            other.format_preview(256)
                        ),
                        call_span,
                    )),
                },
                "Iden" | "Label" => match inner {
                    Data::String(name) => {
                        let name = name.into_string();
                        let is_macro_origin = !is_caller_origin;
                        let kind = if tag == "Iden" {
                            RawKind::Iden {
                                name,
                                is_macro_origin,
                            }
                        } else {
                            if !is_valid_macro_label_name(&name) {
                                return Err(Syntax::error(
                                    &format!(
                                        "`Label` name `{}` must start with an uppercase alphabetic character and contain only valid label characters",
                                        name
                                    ),
                                    call_span,
                                ));
                            }
                            RawKind::Label {
                                name,
                                is_macro_origin,
                            }
                        };
                        Ok(RawTree {
                            kind,
                            span: call_span.clone(),
                        })
                    }
                    other => Err(Syntax::error(
                        &format!(
                            "`{}` expects a String, found '{}'",
                            tag,
                            other.format_preview(256)
                        ),
                        call_span,
                    )),
                },
                "Op" | "Op-Prefix" | "Op-Tight" | "Op-Postfix" => {
                    let spacing = match tag.as_str() {
                        "Op-Prefix" => OpSpacing::Prefix,
                        "Op-Tight" => OpSpacing::Tight,
                        "Op-Postfix" => OpSpacing::Postfix,
                        _ => OpSpacing::Synthetic,
                    };
                    match inner {
                        Data::String(op) => Ok(RawTree {
                            kind: RawKind::Op(op.into_string(), spacing),
                            span: call_span.clone(),
                        }),
                        other => Err(Syntax::error(
                            &format!(
                                "`{}` expects a String, found '{}'",
                                tag,
                                other.format_preview(256)
                            ),
                            call_span,
                        )),
                    }
                }
                "Lit" => {
                    let lit = data_to_lit(inner, call_span)?;
                    Ok(RawTree {
                        kind: RawKind::Lit(lit),
                        span: call_span.clone(),
                    })
                }
                other => Err(Syntax::error(
                    &format!("Unknown TokenTree tag `{}` returned by macro", other),
                    call_span,
                )),
            }
        }
        other => Err(Syntax::error(
            &format!(
                "Macro must return a TokenTree (Block, List, Form, Iden, Label, Op, Lit, Ok, or Err), found '{}'",
                other.format_preview(256)
            ),
            call_span,
        )),
    }
}

fn decode_raw_lines(
    lines_data: &[Data],
    span_table: &[SpanTableEntry<'_>],
    call_span: &Span,
    remaining_nodes: &mut usize,
    depth: usize,
) -> Result<Vec<Spanned<Vec<RawTree>>>, Syntax> {
    let mut lines = Vec::with_capacity(lines_data.len().min(*remaining_nodes));
    for line_val in lines_data {
        match line_val {
            Data::List(toks) => {
                let mut line = Vec::with_capacity(toks.len().min(*remaining_nodes));
                for tok in toks.iter() {
                    // Each child determines its own caller provenance.
                    line.push(decode_raw_tree(
                        tok.clone(),
                        span_table,
                        call_span,
                        false,
                        remaining_nodes,
                        depth + 1,
                    )?);
                }
                let lspan = raw_span_union(&line, call_span);
                lines.push(Spanned::new(line, lspan));
            }
            single => {
                let tok = decode_raw_tree(
                    single.clone(),
                    span_table,
                    call_span,
                    false,
                    remaining_nodes,
                    depth + 1,
                )?;
                let lspan = tok.span.clone();
                lines.push(Spanned::new(vec![tok], lspan));
            }
        }
    }
    Ok(lines)
}

fn decode_raw_list(
    data: Data,
    tag: &str,
    span_table: &[SpanTableEntry<'_>],
    call_span: &Span,
    remaining_nodes: &mut usize,
    depth: usize,
) -> Result<Vec<RawTree>, Syntax> {
    let items = match data {
        Data::List(items) => items,
        other => {
            return Err(Syntax::error(
                &format!(
                    "`{}` expects a List of TokenTrees, found '{}'",
                    tag,
                    other.format_preview(256)
                ),
                call_span,
            ))
        }
    };
    let mut out = Vec::with_capacity(items.len().min(*remaining_nodes));
    for item in items.iter() {
        out.push(decode_raw_tree(
            item.clone(),
            span_table,
            call_span,
            false,
            remaining_nodes,
            depth,
        )?);
    }
    Ok(out)
}

fn lit_to_data(lit: &Lit) -> Data {
    match lit {
        Lit::Integer(n) => Data::Integer(*n),
        Lit::Float(f) => Data::Float(*f),
        Lit::Rat(r) => Data::rat(**r),
        Lit::Decimal(pair) => Data::rat(pair.0),
        Lit::Regex(rx) => Data::Regex(Arc::clone(rx)),
        Lit::Boolean(b) => Data::Boolean(*b),
        Lit::String(s) => Data::string(s.clone()),
        Lit::Keyword(k) => Data::keyword(k.clone()),
        Lit::Unit => Data::Unit,
    }
}

fn data_to_lit(data: Data, span: &Span) -> Result<Lit, Syntax> {
    match data {
        Data::Integer(n) => Ok(Lit::Integer(n)),
        Data::Float(f) => Ok(Lit::Float(f)),
        Data::Rat(r) => Ok(Lit::Rat(r)),
        Data::Regex(rx) => Ok(Lit::Regex(rx)),
        Data::Boolean(b) => Ok(Lit::Boolean(b)),
        Data::String(s) => Ok(Lit::String(s.into_string())),
        Data::Keyword(k) => Ok(Lit::Keyword(k.into_string())),
        Data::Unit => Ok(Lit::Unit),
        other => Err(Syntax::error(
            &format!(
                "`Lit` expects Integer, Float, Rat, Boolean, String, Keyword, or (), found '{}'",
                other.format_preview(256)
            ),
            span,
        )),
    }
}

fn raw_span_union(nodes: &[RawTree], fallback: &Span) -> Span {
    match (nodes.first(), nodes.last()) {
        (Some(first), Some(last)) if first.span.same_source(&last.span) => {
            Span::combine(&first.span, &last.span)
        }
        (Some(first), _) => first.span.clone(),
        _ => fallback.clone(),
    }
}

fn is_non_renameable(name: &str) -> bool {
    matches!(
        name,
        "_" | "else" | "and" | "or" | "mod" | "rem" | "with" | "where" | "do" | "end" | "as"
    ) || ResIden::try_new(name).is_some()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SeqLineCtx {
    Inline,
    BlockLine,
    MatchArmLine,
}

/// Returns `true` when `prev_slice` places `if-let` / `when-match` at a valid
/// conditional-bind start inside a raw container sequence.
fn prev_allows_cond_bind_raw(prev_slice: &[RawTree], in_brace: bool) -> bool {
    let Some(prev) = prev_slice.last() else {
        return true;
    };
    let prev_prev_is_dot = prev_slice.len() >= 2
        && matches!(&prev_slice[prev_slice.len() - 2].kind, RawKind::Op(op, _) if op == ".");
    match &prev.kind {
        RawKind::Op(op, _) => {
            !prev_prev_is_dot
                && matches!(
                    op.as_str(),
                    "=" | ":=" | "->" | "=>" | "::" | "," | ".." | "|>" | "|?>"
                )
        }
        RawKind::Iden { name, .. } => {
            !prev_prev_is_dot
                && matches!(
                    name.as_str(),
                    "do" | "else" | "defer" | "if" | "match" | "where"
                )
        }
        RawKind::Lit(_) if in_brace => {
            prev_slice.len() == 1
                || matches!(
                    &prev_slice[prev_slice.len() - 2].kind,
                    RawKind::Op(op, _) if op == ","
                )
        }
        _ => false,
    }
}

/// Splits a raw container sequence (`[...]`, `#{...}`, or `{...}` line) on
/// top-level `,` separators while keeping bare-tuple `if-let` / `when-match`
/// pattern commas (before `=` and before any `if`/`where` guard) intact.
fn split_raw_hard_comma_ranges(seq: &[RawTree], in_brace: bool) -> Vec<(usize, usize)> {
    let mut ranges = Vec::new();
    let mut start = 0usize;
    let mut cb_kw: Option<(usize, bool)> = None;
    for (i, tok) in seq.iter().enumerate() {
        let prev_is_dot = i > start && matches!(&seq[i - 1].kind, RawKind::Op(op, _) if op == ".");
        match &tok.kind {
            RawKind::Op(op, _) if op == "," => {
                if matches!(cb_kw, Some((_, false))) {
                    continue;
                }
                cb_kw = None;
                ranges.push((start, i));
                start = i + 1;
            }
            RawKind::Op(op, _) if op == "=" || op == "->" => {
                cb_kw = None;
            }
            RawKind::Block(_) => {
                if matches!(cb_kw, Some((_, false))) {
                    cb_kw = None;
                }
            }
            RawKind::Iden { name, .. }
                if !prev_is_dot && matches!(name.as_str(), "if-let" | "when-match") =>
            {
                let next_disqualifies = matches!(
                    seq.get(i + 1).map(|t| &t.kind),
                    Some(RawKind::Op(op, _)) if matches!(op.as_str(), "=" | "::" | "," | "->")
                );
                if !next_disqualifies && prev_allows_cond_bind_raw(&seq[start..i], in_brace) {
                    cb_kw = Some((i, false));
                }
            }
            RawKind::Iden { name, .. }
                if !prev_is_dot && matches!(name.as_str(), "if" | "where") =>
            {
                if let Some((kw_idx, ref mut in_guard)) = cb_kw {
                    if i > kw_idx + 1 {
                        *in_guard = true;
                    }
                }
            }
            _ => {}
        }
    }
    if start < seq.len() {
        ranges.push((start, seq.len()));
    }
    ranges
}

fn collect_binders_in_brace_field(entry: &[RawTree], binders: &mut HashSet<String>) {
    if entry.len() >= 3
        && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
        && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::")
    {
        collect_binders_in_seq(&entry[2..], binders, SeqLineCtx::Inline);
    } else if entry.len() == 1 {
        collect_macro_binders(&entry[0], binders);
    } else if !entry.is_empty() {
        collect_binders_in_seq(entry, binders, SeqLineCtx::Inline);
    }
}

/// Returns `true` when `entry` is a valid record field (`name = expr` or
/// `name :: Type`) or punned record field (`name`) inside `{ ... }`.
fn is_raw_brace_field_or_pun(entry: &[RawTree]) -> bool {
    let is_direct = entry.len() >= 3
        && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
        && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::");
    let is_pun = entry.len() == 1
        && matches!(
            &entry[0].kind,
            RawKind::Iden { name, .. }
                if name != "_"
                    && !matches!(
                        name.as_str(),
                        "else" | "and" | "or" | "mod" | "rem" | "with"
                    )
        );
    is_direct || is_pun
}

/// Returns `true` when `entry` cannot be the base expression of a `{ base | ... }`
/// record update (map key literal, computed `[k]` key, `..` spread, leading `|`,
/// or direct `field = val` / `field :: T` entry).
fn is_raw_brace_non_base_head(entry: &[RawTree]) -> bool {
    if entry.is_empty() {
        return true;
    }
    if matches!(entry[0].kind, RawKind::Lit(_) | RawKind::List(_)) {
        return true;
    }
    if matches!(&entry[0].kind, RawKind::Op(op, _) if matches!(op.as_str(), ".." | "..$" | "|")) {
        return true;
    }
    entry.len() >= 3
        && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
        && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::")
}

fn is_raw_brace_explicit_field_assign(tail: &[RawTree]) -> bool {
    (tail.len() >= 3
        && matches!(tail[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
        && matches!(&tail[1].kind, RawKind::Op(op, _) if op == "="))
        || (tail.len() >= 4
            && matches!(&tail[0].kind, RawKind::Op(op, _) if op == "$")
            && matches!(tail[1].kind, RawKind::Iden { .. } | RawKind::Form(_))
            && matches!(&tail[2].kind, RawKind::Op(op, _) if op == "="))
}

/// Returns the index of a top-level record-update `|` separator in entry 0 of
/// line 0 of `{ ... }`, never splitting map literals, spreads, open
/// `if-let`/`when-match` patterns, or `::` type unions (while still accepting
/// explicit `| field = val` updates after a `:: Type` ascription).
fn find_raw_record_update_pipe(entry: &[RawTree]) -> Option<usize> {
    if is_raw_brace_non_base_head(entry) {
        return None;
    }
    let mut open_cond_binds = 0usize;
    let mut saw_type_ascribe = false;
    for (idx, tok) in entry.iter().enumerate() {
        let prev_is_dot =
            idx > 0 && matches!(&entry[idx - 1].kind, RawKind::Op(op, _) if op == ".");
        match &tok.kind {
            RawKind::Iden { name, .. }
                if !prev_is_dot
                    && matches!(name.as_str(), "if-let" | "when-match")
                    && !matches!(
                        entry.get(idx + 1).map(|t| &t.kind),
                        Some(RawKind::Op(op, _)) if matches!(op.as_str(), "::" | "," | "->")
                    ) =>
            {
                open_cond_binds += 1;
            }
            RawKind::Op(op, _) if op == "=" => {
                if open_cond_binds > 0 {
                    open_cond_binds -= 1;
                    saw_type_ascribe = false;
                }
            }
            RawKind::Op(op, _) if op == "::" => {
                saw_type_ascribe = true;
            }
            RawKind::Op(op, _) if op == "|" && idx > 0 && open_cond_binds == 0 => {
                let tail = &entry[idx + 1..];
                if is_raw_brace_explicit_field_assign(tail) {
                    return Some(idx);
                }
                if !saw_type_ascribe
                    && (tail.is_empty()
                        || is_raw_brace_field_or_pun(tail)
                        || matches!(
                            tail.first().map(|t| &t.kind),
                            Some(RawKind::Op(op, _)) if matches!(op.as_str(), "$" | "..$")
                        ))
                {
                    return Some(idx);
                }
                if !saw_type_ascribe {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

/// Detects a multi-line `{ base\n | field = val }` record update whose first
/// non-empty line `l0` is the base expression (no top-level `|`) and whose
/// second non-empty line `l1` starts with `|` followed by record fields.
fn detect_raw_multiline_pipe_update(lines: &[Spanned<Vec<RawTree>>]) -> Option<(usize, usize)> {
    let mut non_empty = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| !l.item.is_empty())
        .map(|(idx, _)| idx);
    let l0 = non_empty.next()?;
    let l1 = non_empty.next()?;
    let line0 = &lines[l0].item;
    let line1 = &lines[l1].item;
    if !matches!(line1.first().map(|t| &t.kind), Some(RawKind::Op(op, _)) if op == "|") {
        return None;
    }
    if is_raw_brace_non_base_head(line0)
        || line0
            .iter()
            .any(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "|"))
    {
        return None;
    }
    let rest = &line1[1..];
    if rest.is_empty() {
        return Some((l0, l1));
    }
    let first_range = split_raw_hard_comma_ranges(rest, true).into_iter().next()?;
    let first_entry = &rest[first_range.0..first_range.1];
    let ok_tail = is_raw_brace_field_or_pun(first_entry)
        || matches!(
            first_entry.first().map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if matches!(op.as_str(), "$" | "..$")
        );
    ok_tail.then_some((l0, l1))
}

/// Collects every macro-origin identifier that is introduced as a binding
/// (assignment target, lambda parameter, or `match` arm pattern) inside `tree`.
fn collect_macro_binders(tree: &RawTree, binders: &mut HashSet<String>) {
    match &tree.kind {
        RawKind::Block(lines) => {
            for line in lines {
                collect_binders_in_seq(&line.item, binders, SeqLineCtx::BlockLine);
            }
        }
        RawKind::Brace(lines) => {
            // Inside `{ ... }` value expressions (`Name { field = expr }`,
            // record updates `{ base | field = expr }` or `{ base\n | field = expr }`,
            // or persistent maps `{ :k v }`), handle record-update `|` only at the
            // brace head (line 0 entry 0 or line 1 leading `|`) so map literals,
            // spreads, `if-let`/`when-match` OR-patterns, and `::` type unions stay intact.
            let ml_pipe = detect_raw_multiline_pipe_update(lines);
            let first_ne = lines.iter().position(|l| !l.item.is_empty());
            for (line_idx, line) in lines.iter().enumerate() {
                if line.item.is_empty() {
                    continue;
                }
                if ml_pipe.is_some_and(|(l0, _)| line_idx == l0) {
                    collect_binders_in_seq(&line.item, binders, SeqLineCtx::Inline);
                    continue;
                }
                if ml_pipe.is_some_and(|(_, l1)| line_idx == l1) {
                    let rest = &line.item[1..];
                    for (start, end) in split_raw_hard_comma_ranges(rest, true) {
                        collect_binders_in_brace_field(&rest[start..end], binders);
                    }
                    continue;
                }
                for (entry_idx, (start, end)) in split_raw_hard_comma_ranges(&line.item, true)
                    .into_iter()
                    .enumerate()
                {
                    let entry = &line.item[start..end];
                    if ml_pipe.is_none() && first_ne == Some(line_idx) && entry_idx == 0 {
                        if let Some(pipe_idx) = find_raw_record_update_pipe(entry) {
                            let base = &entry[..pipe_idx];
                            let field_part = &entry[pipe_idx + 1..];
                            if !base.is_empty() {
                                collect_binders_in_seq(base, binders, SeqLineCtx::Inline);
                            }
                            if !field_part.is_empty() {
                                collect_binders_in_brace_field(field_part, binders);
                            }
                            continue;
                        }
                    }
                    collect_binders_in_brace_field(entry, binders);
                }
            }
        }
        RawKind::Set(items) | RawKind::List(items) => {
            for (start, end) in split_raw_hard_comma_ranges(items, false) {
                if start < end {
                    collect_binders_in_seq(&items[start..end], binders, SeqLineCtx::Inline);
                }
            }
        }
        RawKind::Form(items) | RawKind::FnForm(items) => {
            collect_binders_in_seq(items, binders, SeqLineCtx::Inline);
        }
        RawKind::Iden { .. }
        | RawKind::Label { .. }
        | RawKind::Op(_, _)
        | RawKind::Lit(_)
        | RawKind::Placeholder(_) => {}
    }
}

fn raw_block_starts_with_bar(lines: &[Spanned<Vec<RawTree>>]) -> bool {
    lines
        .iter()
        .find_map(|l| l.item.first())
        .is_some_and(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "|"))
}

fn raw_as_multi_header(seq: &[RawTree]) -> Option<(&RawTree, &[RawTree])> {
    if seq.len() < 3 {
        return None;
    }
    let RawKind::Iden { name, .. } = &seq[0].kind else {
        return None;
    };
    if !crate::construct::token::is_valid_sig_binding_name(name) {
        return None;
    }
    if !matches!(&seq[1].kind, RawKind::Op(op, _) if op == "::") {
        return None;
    }
    if !matches!(&seq[2].kind, RawKind::Iden { name: kw, .. } if kw == "multi") {
        return None;
    }
    if seq.len() == 3 || matches!(&seq[3].kind, RawKind::Op(op, _) if op == "|") {
        return Some((&seq[0], &seq[3..]));
    }
    None
}

fn raw_as_recited_multi_clause(seq: &[RawTree]) -> Option<(&RawTree, &[RawTree])> {
    if seq.len() < 2 {
        return None;
    }
    let RawKind::Iden { name, .. } = &seq[0].kind else {
        return None;
    };
    if !crate::construct::token::is_valid_sig_binding_name(name) {
        return None;
    }
    if !matches!(&seq[1].kind, RawKind::Op(op, _) if op == "|") {
        return None;
    }
    Some((&seq[0], &seq[1..]))
}

fn split_raw_arm_ranges(tokens: &[RawTree]) -> Vec<(usize, usize)> {
    if tokens.is_empty() {
        return Vec::new();
    }
    if !tokens[1..]
        .iter()
        .any(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "|"))
    {
        return vec![(0, tokens.len())];
    }
    let has_type_ann = tokens
        .iter()
        .any(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "::"));
    let last_arrow_idx = if has_type_ann {
        tokens
            .iter()
            .rposition(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "->"))
    } else {
        None
    };
    let starts_after = if has_type_ann {
        let mut arr = vec![false; tokens.len()];
        let mut res_no_ann = false;
        let mut res_ann = false;
        for i in (0..tokens.len()).rev() {
            arr[i] = res_no_ann;
            match &tokens[i].kind {
                RawKind::Op(op, _) if op == "::" => res_no_ann = res_ann,
                RawKind::Op(op, _) if op == "->" => {
                    res_no_ann = true;
                    res_ann = true;
                }
                RawKind::Iden { name, .. } if name == "if" => res_ann = res_no_ann,
                RawKind::Op(op, _) if op == "|" => res_no_ann = false,
                _ => {}
            }
        }
        arr
    } else {
        Vec::new()
    };
    let has_cond_bind_kw = tokens
        .iter()
        .any(|t| matches!(&t.kind, RawKind::Iden { name, .. } if name == "if-let" || name == "when-match"));
    let has_eq_before_arrow_or_block = if has_cond_bind_kw {
        let mut arr = vec![false; tokens.len()];
        let mut seen_eq_pat = false;
        let mut seen_eq_guard = false;
        for i in (0..tokens.len()).rev() {
            arr[i] = seen_eq_pat;
            match &tokens[i].kind {
                RawKind::Op(op, _) if op == "=" => {
                    seen_eq_pat = true;
                    seen_eq_guard = true;
                }
                RawKind::Op(op, _) if op == "->" => {
                    seen_eq_pat = false;
                    seen_eq_guard = false;
                }
                RawKind::Op(op, _) if op == "," => {
                    seen_eq_guard = false;
                }
                RawKind::Block(_) => {
                    seen_eq_pat = false;
                }
                RawKind::Iden { name, .. } if name == "if" || name == "where" => {
                    let prev_is_dot = i > 0
                        && matches!(&tokens[i - 1].kind, RawKind::Op(op, _) if op == ".");
                    if !prev_is_dot {
                        seen_eq_pat = seen_eq_guard;
                    }
                }
                RawKind::Iden { name, .. } if name == "if-let" || name == "when-match" => {
                    let prev_is_dot = i > 0
                        && matches!(&tokens[i - 1].kind, RawKind::Op(op, _) if op == ".");
                    if !prev_is_dot {
                        seen_eq_pat = false;
                        seen_eq_guard = false;
                    }
                }
                _ => {}
            }
        }
        arr
    } else {
        Vec::new()
    };
    let mut arm_ranges: Vec<(usize, usize)> = Vec::new();
    let mut cur_start: Option<usize> = None;
    let mut in_type_ann = false;
    let mut in_body = false;
    let mut in_cond_bind_pat = false;
    let mut in_cond_bind_guard = false;

    for (idx, tok) in tokens.iter().enumerate() {
        match &tok.kind {
            RawKind::Op(op, _) if op == "::" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                in_type_ann = true;
            }
            RawKind::Op(op, _) if op == "->" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                in_type_ann = false;
                in_cond_bind_pat = false;
                in_cond_bind_guard = false;
                in_body = true;
            }
            RawKind::Op(op, _) if op == "=" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                if in_cond_bind_pat {
                    in_cond_bind_pat = false;
                    in_cond_bind_guard = false;
                    in_type_ann = false;
                }
            }
            RawKind::Block(_) => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                if !in_cond_bind_guard {
                    in_cond_bind_pat = false;
                }
                in_type_ann = false;
            }
            RawKind::Op(op, _) if op == "," && in_body => {
                in_type_ann = false;
            }
            RawKind::Iden { name, .. } if name == "if-let" || name == "when-match" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                let prev_is_dot =
                    idx > 0 && matches!(&tokens[idx - 1].kind, RawKind::Op(op, _) if op == ".");
                let next_disqualifies = tokens.get(idx + 1).is_none_or(|t| {
                    matches!(
                        &t.kind,
                        RawKind::Op(op, _)
                            if matches!(op.as_str(), "=" | "::" | "," | "->" | "|")
                    )
                });
                if !prev_is_dot && !next_disqualifies && has_eq_before_arrow_or_block[idx] {
                    in_cond_bind_pat = true;
                    in_cond_bind_guard = false;
                }
            }
            RawKind::Iden { name, .. } if name == "if" || name == "where" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                let prev_is_dot =
                    idx > 0 && matches!(&tokens[idx - 1].kind, RawKind::Op(op, _) if op == ".");
                if !prev_is_dot && in_cond_bind_pat {
                    in_cond_bind_guard = true;
                }
                if name == "if" {
                    in_type_ann = false;
                }
            }
            RawKind::Op(op, _) if op == "|" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                    in_type_ann = false;
                    in_body = false;
                    in_cond_bind_pat = false;
                    in_cond_bind_guard = false;
                } else if in_body && !in_cond_bind_pat {
                    let starts_next = if !in_type_ann {
                        true
                    } else if idx > 0
                        && crate::compiler::parse::has_newline_between_spans(
                            &tokens[idx - 1].span,
                            &tok.span,
                        )
                    {
                        last_arrow_idx.is_some_and(|p| p > idx)
                    } else {
                        starts_after[idx]
                    };
                    if starts_next {
                        arm_ranges.push((cur_start.unwrap(), idx));
                        cur_start = Some(idx);
                        in_type_ann = false;
                        in_body = false;
                        in_cond_bind_pat = false;
                        in_cond_bind_guard = false;
                    }
                }
            }
            _ => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
            }
        }
    }
    if let Some(s) = cur_start {
        arm_ranges.push((s, tokens.len()));
    }
    arm_ranges
}

fn raw_block_is_eligible_grammar_body(lines: &[Spanned<Vec<RawTree>>]) -> bool {
    let mut any_non_empty = false;
    let mut all_have_arrow = true;
    for line in lines {
        if line.item.is_empty() {
            continue;
        }
        if all_have_arrow && matches!(&line.item[0].kind, RawKind::Op(op, _) if op == "|") {
            return false;
        }
        any_non_empty = true;
        let mut line_has_arrow = false;
        for (idx, tok) in line.item.iter().enumerate() {
            match &tok.kind {
                RawKind::Op(op, _) if op == "->" => line_has_arrow = true,
                RawKind::Iden { name, .. }
                    if name == "else"
                        && !(idx > 0
                            && matches!(&line.item[idx - 1].kind, RawKind::Op(op, _) if op == "."))
                        && !line.item.get(idx + 1).is_some_and(|n| {
                            matches!(&n.kind, RawKind::Op(op, _) if op == "=" || op == "::")
                        }) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        if !line_has_arrow {
            all_have_arrow = false;
        }
    }
    !(any_non_empty && all_have_arrow)
}

fn raw_block_can_be_match_arms(lines: &[Spanned<Vec<RawTree>>]) -> bool {
    let mut has_non_empty = false;
    for line in lines {
        if line.item.is_empty() {
            continue;
        }
        has_non_empty = true;
        if matches!(&line.item[0].kind, RawKind::Op(op, _) if op == "|") {
            return true;
        }
        let mut has_arrow = false;
        for (idx, tok) in line.item.iter().enumerate() {
            match &tok.kind {
                RawKind::Op(op, _) if op == "->" => has_arrow = true,
                RawKind::Iden { name, .. }
                    if name == "else"
                        && !(idx > 0
                            && matches!(&line.item[idx - 1].kind, RawKind::Op(op, _) if op == ".")) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        if !has_arrow {
            return false;
        }
    }
    has_non_empty
}

fn is_raw_block_prefix_tok(kind: &RawKind) -> bool {
    matches!(kind, RawKind::Op(_, _))
        || matches!(
            kind,
            RawKind::Iden { name, .. }
                if matches!(
                    name.as_str(),
                    "and"
                        | "or"
                        | "mod"
                        | "rem"
                        | "quote"
                        | "comment"
                        | "defer"
                        | "raise"
                        | "warn"
                        | "where"
                )
        )
}

struct RawTreeView<'a>(&'a [RawTree]);

impl crate::compiler::parse::OwnerTokenView for RawTreeView<'_> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn is_block(&self, idx: usize) -> bool {
        matches!(self.0.get(idx).map(|t| &t.kind), Some(RawKind::Block(_)))
    }

    #[inline]
    fn block_starts_with_bar(&mut self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.kind),
            Some(RawKind::Block(lines)) if raw_block_starts_with_bar(lines)
        )
    }

    #[inline]
    fn block_can_be_match_arms(&mut self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.kind),
            Some(RawKind::Block(lines))
                if raw_block_starts_with_bar(lines) || raw_block_can_be_match_arms(lines)
        )
    }

    #[inline]
    fn block_is_eligible_grammar(&mut self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.kind),
            Some(RawKind::Block(lines)) if raw_block_is_eligible_grammar_body(lines)
        )
    }

    #[inline]
    fn iden_str(&self, idx: usize) -> Option<&str> {
        match self.0.get(idx).map(|t| &t.kind) {
            Some(RawKind::Iden { name, .. }) => Some(name.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn op_str(&self, idx: usize) -> Option<&str> {
        match self.0.get(idx).map(|t| &t.kind) {
            Some(RawKind::Op(op, _)) => Some(op.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn is_block_prefix(&self, idx: usize) -> bool {
        match self.0.get(idx).map(|t| &t.kind) {
            Some(RawKind::Op(_, _)) => true,
            Some(kind @ RawKind::Iden { .. }) => {
                let prev_is_dot = idx > 0
                    && matches!(&self.0[idx - 1].kind, RawKind::Op(op, _) if op == ".");
                !prev_is_dot && is_raw_block_prefix_tok(kind)
            }
            _ => false,
        }
    }

    #[inline]
    fn is_label_or_iden(&self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.kind),
            Some(RawKind::Label { .. } | RawKind::Iden { .. })
        )
    }

    #[inline]
    fn is_actions_dot(&self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.kind),
            Some(RawKind::Op(op, spacing))
                if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        )
    }
}

struct ExpandTokenTreeView<'a> {
    tokens: &'a [Spanned<TokenTree>],
    ctx: InlineExpandCtx,
}

impl crate::compiler::parse::OwnerTokenView for ExpandTokenTreeView<'_> {
    #[inline]
    fn len(&self) -> usize {
        self.tokens.len()
    }

    #[inline]
    fn is_block(&self, idx: usize) -> bool {
        matches!(
            self.tokens.get(idx).map(|t| &t.item),
            Some(TokenTree::Block(_))
        )
    }

    #[inline]
    fn block_starts_with_bar(&mut self, idx: usize) -> bool {
        self.tokens
            .get(idx)
            .is_some_and(|t| macro_block_starts_with_bar(&t.item))
    }

    #[inline]
    fn block_can_be_match_arms(&mut self, idx: usize) -> bool {
        self.tokens.get(idx).is_some_and(|t| {
            macro_block_starts_with_bar(&t.item) || macro_block_can_be_match_arms(&t.item)
        })
    }

    #[inline]
    fn block_is_eligible_grammar(&mut self, idx: usize) -> bool {
        self.tokens
            .get(idx)
            .is_some_and(|t| macro_block_is_eligible_grammar_body(&t.item))
    }

    #[inline]
    fn iden_str(&self, idx: usize) -> Option<&str> {
        match self.tokens.get(idx).map(|t| &t.item) {
            Some(TokenTree::Iden(s)) => Some(s.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn op_str(&self, idx: usize) -> Option<&str> {
        match self.tokens.get(idx).map(|t| &t.item) {
            Some(TokenTree::Op(op, _)) => Some(op.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn is_block_prefix(&self, idx: usize) -> bool {
        is_block_prefix_at(self.tokens, idx)
    }

    #[inline]
    fn is_label_or_iden(&self, idx: usize) -> bool {
        matches!(
            self.tokens.get(idx).map(|t| &t.item),
            Some(TokenTree::Label(_) | TokenTree::Iden(_))
        )
    }

    #[inline]
    fn is_actions_dot(&self, idx: usize) -> bool {
        matches!(
            self.tokens.get(idx).map(|t| &t.item),
            Some(TokenTree::Op(op, spacing))
                if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        )
    }

    #[inline]
    fn prev_allows_cond_bind(&self, idx: usize) -> bool {
        prev_allows_cond_bind_tt(&self.tokens[..idx], self.ctx)
    }
}

/// Exact top-down resolver identifying indices `block_idx` in `seq` where
/// `seq[block_idx]` is a `cond do | ... end` block (first vec) or a
/// `match` / `handle` / `restart` / `handler` / `on-*` arm block (second vec),
/// backed directly by `parse::resolve_cond_and_grammar_exact`.
#[cfg(test)]
fn raw_find_cond_and_arm_blocks(seq: &[RawTree]) -> (Vec<bool>, Vec<bool>) {
    raw_find_cond_and_arm_blocks_in(seq, false)
}

fn raw_find_cond_and_arm_blocks_in(seq: &[RawTree], in_arm_block: bool) -> (Vec<bool>, Vec<bool>) {
    if !seq.iter().any(|t| matches!(t.kind, RawKind::Block(_)))
        || !seq.iter().any(|t| {
            matches!(
                &t.kind,
                RawKind::Iden { name, .. }
                    if matches!(
                        name.as_str(),
                        "cond"
                            | "match"
                            | "handle"
                            | "restart"
                            | "handler"
                            | "on-effect"
                            | "on-raise"
                            | "on-warn"
                            | "on-restart"
                    )
            )
        })
    {
        return (Vec::new(), Vec::new());
    }
    let mut view = RawTreeView(seq);
    let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
    let mut grammar_cache: HashMap<(u64, usize), bool> = HashMap::new();
    let out = crate::compiler::parse::resolve_cond_and_grammar_exact(
        &mut view,
        crate::compiler::parse::ResolveCondOpts {
            slice_id: 0,
            hard_comma: false,
            check_cond_bind_prev: false,
            in_arm_block,
        },
        &mut owner_cache,
        &mut grammar_cache,
    );
    let mut flags = vec![false; seq.len()];
    let mut arm_flags = vec![false; seq.len()];
    for (_, blk_idx) in out.cond_forms {
        flags[blk_idx] = true;
    }
    for blk_idx in out.arm_blocks {
        arm_flags[blk_idx] = true;
    }
    (flags, arm_flags)
}

fn collect_binders_in_cond_block(
    lines: &[Spanned<Vec<RawTree>>],
    binders: &mut HashSet<String>,
) {
    for line in lines {
        if !matches!(
            line.item.first().map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if op == "|"
        ) {
            collect_binders_in_seq(&line.item, binders, SeqLineCtx::Inline);
            continue;
        }
        for (start, end) in split_raw_arm_ranges(&line.item) {
            let arm = &line.item[start..end];
            let rest = if matches!(
                arm.first().map(|t| &t.kind),
                Some(RawKind::Op(op, _)) if op == "|"
            ) {
                &arm[1..]
            } else {
                arm
            };
            if let Some(ap) = find_op(rest, "->") {
                collect_binders_in_seq(&rest[..ap], binders, SeqLineCtx::Inline);
                collect_binders_in_seq(&rest[ap + 1..], binders, SeqLineCtx::Inline);
            } else {
                collect_binders_in_seq(rest, binders, SeqLineCtx::Inline);
            }
        }
    }
}

fn collect_binders_in_arm_slice(clauses: &[RawTree], binders: &mut HashSet<String>) {
    for (start, end) in split_raw_arm_ranges(clauses) {
        let arm = &clauses[start..end];
        let rest = if matches!(
            arm.first().map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if op == "|"
        ) {
            &arm[1..]
        } else {
            arm
        };
        if let Some(ap) = find_op(rest, "->") {
            let pat_slice = match_arm_pattern_prefix(&rest[..ap]);
            collect_pattern_binders(pat_slice, binders, false);
            if pat_slice.len() + 1 < ap {
                collect_binders_in_seq(
                    &rest[pat_slice.len() + 1..ap],
                    binders,
                    SeqLineCtx::Inline,
                );
            }
            collect_binders_in_seq(&rest[ap + 1..], binders, SeqLineCtx::Inline);
        } else {
            collect_binders_in_seq(rest, binders, SeqLineCtx::Inline);
        }
    }
}

fn collect_binders_in_seq(
    seq: &[RawTree],
    binders: &mut HashSet<String>,
    line_ctx: SeqLineCtx,
) {
    let at_block_line = line_ctx != SeqLineCtx::Inline;
    if at_block_line {
        if let Some((head, clauses)) = raw_as_multi_header(seq) {
            if let RawKind::Iden {
                name,
                is_macro_origin: true,
            } = &head.kind
            {
                if !is_non_renameable(name) {
                    binders.insert(name.clone());
                }
            }
            collect_binders_in_arm_slice(clauses, binders);
            return;
        }
        if let Some((head, clauses)) = raw_as_recited_multi_clause(seq) {
            if let RawKind::Iden {
                name,
                is_macro_origin: true,
            } = &head.kind
            {
                if !is_non_renameable(name) {
                    binders.insert(name.clone());
                }
            }
            collect_binders_in_arm_slice(clauses, binders);
            return;
        }
        if matches!(
            seq.first().map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if op == "|"
        ) {
            collect_binders_in_arm_slice(seq, binders);
            return;
        }
    }

    let (cond_flags, arm_flags) =
        raw_find_cond_and_arm_blocks_in(seq, line_ctx == SeqLineCtx::MatchArmLine);

    // Recurse into nested groups (skipping top-level export names of generated `module do ... end`,
    // keeping `cond do | ... end` conditions in expression mode, marking `match` / handler arm
    // blocks so unbarred arm guards stay active across `do ... end`, and skipping effect/restart
    // heads in `handle` / `restart` arm blocks).
    for (idx, item) in seq.iter().enumerate() {
        let is_mod_block = matches!(item.kind, RawKind::Block(_))
            && idx > 0
            && matches!(&seq[idx - 1].kind, RawKind::Iden { name, .. } if name == "module");
        let is_cond_arms = cond_flags.get(idx).copied().unwrap_or(false);
        let is_match_arms = matches!(item.kind, RawKind::Block(_))
            && !is_mod_block
            && !is_cond_arms
            && arm_flags.get(idx).copied().unwrap_or(false);
        // Detect the trailing arm block of `handle <body...> with [k] { ... }`,
        // `handler [k] { ... }`, `restart <body...> with { ... }`, `on-effect`,
        // or `on-restart` so effect paths (`io.Read`) and restart labels
        // (`Use-Value`) are never mistaken for local pattern binders, while any
        // explicit capability binder (`k` / `err`) IS hygienically alpha-renamed
        // if macro-origin.
        let is_handle_or_restart_arms = matches!(item.kind, RawKind::Block(_))
            && !is_cond_arms
            && idx > 0
            && seq[..idx].iter().any(|t| {
                matches!(
                    &t.kind,
                    RawKind::Iden { name, .. }
                        if matches!(
                            name.as_str(),
                            "handle" | "handler" | "restart" | "on-effect" | "on-restart"
                        )
                )
            })
            && matches!(&item.kind, RawKind::Block(lines) if lines.iter().any(|l| find_op(&l.item, "->").is_some()));

        let is_condition_phaser_arms = matches!(item.kind, RawKind::Block(_))
            && !is_cond_arms
            && idx > 0
            && seq[..idx].iter().any(|t| {
                matches!(
                    &t.kind,
                    RawKind::Iden { name, .. } if matches!(name.as_str(), "on-raise" | "on-warn")
                )
            })
            && matches!(&item.kind, RawKind::Block(lines) if lines.iter().any(|l| find_op(&l.item, "->").is_some()));

        if is_handle_or_restart_arms || is_condition_phaser_arms {
            if let RawKind::Iden {
                name,
                is_macro_origin: true,
            } = &seq[idx - 1].kind
            {
                if !is_non_renameable(name)
                    && !matches!(
                        name.as_str(),
                        "on-restart" | "on-raise" | "on-warn" | "on-effect"
                    )
                {
                    binders.insert(name.clone());
                }
            }
        }

        if is_mod_block {
            if let RawKind::Block(lines) = &item.kind {
                for line in lines {
                    // Preserve direct module export names; check multi headers/clauses
                    // and `|` arm lines before `=` so clause bodies containing `if-let`
                    // still collect arm pattern binders hygienically.
                    if let Some((_, clauses)) = raw_as_multi_header(&line.item) {
                        collect_binders_in_arm_slice(clauses, binders);
                    } else if let Some((_, clauses)) = raw_as_recited_multi_clause(&line.item) {
                        collect_binders_in_arm_slice(clauses, binders);
                    } else if matches!(
                        line.item.first().map(|t| &t.kind),
                        Some(RawKind::Op(op, _)) if op == "|"
                    ) {
                        collect_binders_in_arm_slice(&line.item, binders);
                    } else if let Some(eq) = find_outer_eq(&line.item) {
                        collect_binders_in_seq(&line.item[eq + 1..], binders, SeqLineCtx::Inline);
                    } else {
                        collect_binders_in_seq(&line.item, binders, SeqLineCtx::BlockLine);
                    }
                }
            }
        } else if is_cond_arms {
            if let RawKind::Block(lines) = &item.kind {
                collect_binders_in_cond_block(lines, binders);
            }
        } else if is_handle_or_restart_arms {
            if let RawKind::Block(lines) = &item.kind {
                for line in lines {
                    collect_binders_in_handle_or_restart_line(&line.item, binders);
                }
            }
        } else if is_match_arms {
            if let RawKind::Block(lines) = &item.kind {
                for line in lines {
                    collect_binders_in_seq(&line.item, binders, SeqLineCtx::MatchArmLine);
                }
            }
        } else {
            collect_macro_binders(item, binders);
        }
    }

    let pat_ranges = collect_seq_pattern_ranges(seq, line_ctx);
    for (pat_start, pat_end) in pat_ranges {
        collect_pattern_binders(&seq[pat_start..pat_end], binders, false);
    }
}

/// Structurally locates every `if-let` / `when-match` conditional-bind macro
/// invocation in `seq`, returning `(kw_idx, pat_end_idx, eq_idx)` for each.
/// Preserves genuine user bindings named `if-let` / `when-match` (such as
/// `if-let :: Int = 10`, `if-let, b = (10, 20)`, `if-let = 10`, or function
/// clauses without a trailing conditional-bind body block).
fn find_cond_bind_spans(seq: &[RawTree]) -> Vec<(usize, usize, usize)> {
    let Some(last_block) = seq
        .iter()
        .rposition(|t| matches!(t.kind, RawKind::Block(_)))
    else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut k = 0usize;
    while k < seq.len() && k + 3 <= last_block {
        let is_cb_kw = matches!(
            &seq[k].kind,
            RawKind::Iden { name, .. } if matches!(name.as_str(), "if-let" | "when-match")
        );
        let prev_is_dot = k > 0 && matches!(&seq[k - 1].kind, RawKind::Op(op, _) if op == ".");
        let next_disqualifies = seq.get(k + 1).is_none_or(|t| {
            matches!(
                &t.kind,
                RawKind::Op(op, _) if matches!(op.as_str(), "::" | "," | "=" | "->")
            )
        });
        if is_cb_kw && !prev_is_dot && !next_disqualifies {
            let mut eq_opt = None;
            let mut next_k = seq.len();
            let mut in_guard = false;
            for (j, tok) in seq.iter().enumerate().skip(k + 1) {
                let j_prev_is_dot =
                    j > k + 1 && matches!(&seq[j - 1].kind, RawKind::Op(op, _) if op == ".");
                match &tok.kind {
                    RawKind::Op(op, _) if op == "=" => {
                        eq_opt = Some(j);
                        break;
                    }
                    RawKind::Op(op, _) if op == "," && in_guard => {
                        next_k = j + 1;
                        break;
                    }
                    RawKind::Iden { name, .. }
                        if !j_prev_is_dot
                            && matches!(name.as_str(), "if-let" | "when-match") =>
                    {
                        next_k = j;
                        break;
                    }
                    RawKind::Iden { name, .. }
                        if !j_prev_is_dot
                            && j > k + 1
                            && matches!(name.as_str(), "if" | "where") =>
                    {
                        in_guard = true;
                    }
                    RawKind::Block(_) => {
                        if !(in_guard && j < last_block) {
                            next_k = j + 1;
                            break;
                        }
                    }
                    RawKind::Op(op, _) if op == "->" => {
                        next_k = j + 1;
                        break;
                    }
                    _ => {}
                }
            }
            if let Some(eq_k) = eq_opt {
                if eq_k + 2 > last_block {
                    break;
                }
                if eq_k > k + 1 {
                    let pat_len = match_arm_pattern_prefix(&seq[k + 1..eq_k]).len();
                    out.push((k, k + 1 + pat_len, eq_k));
                    k = eq_k + 1;
                    continue;
                }
            } else {
                if next_k >= seq.len() {
                    break;
                }
                k = next_k;
                continue;
            }
        }
        k += 1;
    }
    out
}

/// Returns the first top-level `=` index in `seq` that belongs to an enclosing
/// assignment rather than an `if-let` / `when-match` conditional-bind form.
fn find_outer_eq(seq: &[RawTree]) -> Option<usize> {
    let cond_binds = find_cond_bind_spans(seq);
    let limit = cond_binds.first().map_or(seq.len(), |&(kw, _, _)| kw);
    find_op(&seq[..limit], "=")
}

#[derive(Clone, Copy)]
struct ScanLambdaPatOpts {
    initial_seg_start: Option<usize>,
    initial_seen_arrow: bool,
    allow_comma_before_first_arrow: bool,
    allow_guard: bool,
    has_arrow_after_end: bool,
}

fn scan_lambda_pat_ranges(
    seq: &[RawTree],
    start: usize,
    end: usize,
    opts: ScanLambdaPatOpts,
    ranges: &mut Vec<(usize, usize)>,
) -> Option<(usize, usize)> {
    let last_arrow = if opts.allow_guard {
        seq[start..end]
            .iter()
            .rposition(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "->"))
            .map(|rel| start + rel)
    } else {
        None
    };
    let mut seg_start = opts.initial_seg_start;
    let mut guard_pat: Option<(usize, usize)> = None;
    let mut seen_arrow = opts.initial_seen_arrow;
    for k in start..end {
        let prev_is_dot =
            k > start && matches!(&seq[k - 1].kind, RawKind::Op(op, _) if op == ".");
        match &seq[k].kind {
            RawKind::Op(op, _) if op == "->" => {
                if let Some((gs, ge)) = guard_pat.take() {
                    if ge > gs {
                        let pat_len = match_arm_pattern_prefix(&seq[gs..ge]).len();
                        if pat_len > 0 {
                            ranges.push((gs, gs + pat_len));
                        }
                    }
                } else if let Some(s) = seg_start {
                    if k > s {
                        let pat_len = match_arm_pattern_prefix(&seq[s..k]).len();
                        if pat_len > 0 {
                            ranges.push((s, s + pat_len));
                        }
                    }
                }
                seen_arrow = true;
                seg_start = Some(k + 1);
            }
            _ if guard_pat.is_some() => {}
            RawKind::Op(op, _) if matches!(op.as_str(), "|>" | "|?>" | "=" | ":=") => {
                seg_start = Some(k + 1);
            }
            RawKind::Op(op, _) if op == "," => {
                if opts.allow_comma_before_first_arrow || seen_arrow {
                    seg_start = Some(k + 1);
                    if opts.allow_guard
                        && seen_arrow
                        && (opts.has_arrow_after_end || last_arrow.is_some_and(|la| la > k))
                    {
                        seen_arrow = false;
                    }
                }
            }
            RawKind::Op(op, sp)
                if !matches!(op.as_str(), "|" | "::" | "," | "->" | "@" | ".." | ".")
                    && !(matches!(op.as_str(), "+" | "-") && sp.is_prefix()) =>
            {
                seg_start = Some(k + 1);
            }
            RawKind::Iden { name, .. }
                if !prev_is_dot
                    && matches!(name.as_str(), "else" | "and" | "or" | "mod" | "rem") =>
            {
                seg_start = Some(k + 1);
            }
            RawKind::Iden { name, .. }
                if !prev_is_dot
                    && (seg_start == Some(k) || !opts.allow_guard || seen_arrow)
                    && matches!(
                        name.as_str(),
                        "if" | "match"
                            | "when-pipe"
                            | "some-pipe"
                            | "handle"
                            | "restart"
                            | "defer"
                            | "raise"
                            | "warn"
                    ) =>
            {
                seg_start = Some(k + 1);
            }
            RawKind::Iden { name, .. }
                if !prev_is_dot
                    && opts.allow_guard
                    && !seen_arrow
                    && matches!(name.as_str(), "if" | "where") =>
            {
                if let Some(s) = seg_start {
                    if k > s {
                        guard_pat = Some((s, k));
                        seg_start = None;
                    }
                }
            }
            _ => {}
        }
    }
    if opts.allow_guard && opts.has_arrow_after_end {
        guard_pat
    } else {
        None
    }
}

/// Scans `seq[rhs_start..limit]` for the closing body `RawKind::Block(_)` of
/// the current `if-let`/`when-match` RHS via `parse::find_owner_block_view`
/// (respecting `comma_sealed`, `else`, and arm-guard `->` boundaries with O(1)
/// inert-token and comma jump tables).
fn find_raw_cond_bind_rhs_end(
    seq: &[RawTree],
    rhs_start: usize,
    limit: usize,
    in_arm_guard: bool,
    owner_cache: &mut crate::compiler::parse::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> Option<usize> {
    let mut view = RawTreeView(seq);
    crate::compiler::parse::find_owner_block_view(
        &mut view,
        crate::compiler::parse::OwnerBlockQuery {
            start: rhs_start,
            end: limit,
            slice_id: 0,
            opts: crate::compiler::parse::OwnerBlockOpts::cond_bind(in_arm_guard),
        },
        Some(owner_cache),
        Some(grammar_cache),
    )
}

/// Computes all pattern token sub-ranges `(start, end)` inside `seq` for
/// top-level assignments, lambdas, unbarred match arms, and structural
/// `if-let` / `when-match` conditional-bind forms without ever marking
/// `"if-let"` / `"when-match"` or preceding free variables as patterns.
fn collect_seq_pattern_ranges(seq: &[RawTree], line_ctx: SeqLineCtx) -> Vec<(usize, usize)> {
    let at_block_line = line_ctx != SeqLineCtx::Inline;
    let allow_unbarred_arm = line_ctx == SeqLineCtx::MatchArmLine;
    let cond_binds = find_cond_bind_spans(seq);
    let first_cb_kw = cond_binds.first().map_or(seq.len(), |&(kw, _, _)| kw);
    let last_arrow_in_seq = seq
        .iter()
        .rposition(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "->"));
    let mut ranges = Vec::new();
    let mut in_arm_guard = false;
    let mut saw_arm_arrow = false;

    let push_guard_pat = |gs: usize, ge: usize, ranges: &mut Vec<(usize, usize)>| {
        if ge > gs {
            let pat_len = match_arm_pattern_prefix(&seq[gs..ge]).len();
            if pat_len > 0 {
                ranges.push((gs, gs + pat_len));
            }
        }
    };

    if let Some(eq) = find_op(&seq[..first_cb_kw], "=") {
        if eq > 0 {
            ranges.push((0, eq));
        }
        let rhs_start = eq + 1;
        scan_lambda_pat_ranges(
            seq,
            rhs_start,
            first_cb_kw,
            ScanLambdaPatOpts {
                initial_seg_start: Some(rhs_start),
                initial_seen_arrow: false,
                allow_comma_before_first_arrow: true,
                allow_guard: false,
                has_arrow_after_end: false,
            },
            &mut ranges,
        );
    } else if find_op(&seq[..first_cb_kw], "->").is_some() {
        saw_arm_arrow = true;
        let has_arrow_after = allow_unbarred_arm
            && cond_binds
                .first()
                .is_some_and(|&(_, _, eq0)| last_arrow_in_seq.is_some_and(|la| la > eq0));
        if let Some((gs, ge)) = scan_lambda_pat_ranges(
            seq,
            0,
            first_cb_kw,
            ScanLambdaPatOpts {
                initial_seg_start: Some(0),
                initial_seen_arrow: false,
                allow_comma_before_first_arrow: !at_block_line,
                allow_guard: allow_unbarred_arm,
                has_arrow_after_end: has_arrow_after,
            },
            &mut ranges,
        ) {
            push_guard_pat(gs, ge, &mut ranges);
            in_arm_guard = true;
        }
    } else if allow_unbarred_arm {
        if let Some(&(_, _, eq0)) = cond_binds.first() {
            // Unbarred match arm with a conditional-bind guard:
            // `pat if|where <... if-let pat2 = expr do ... end> -> body`.
            if last_arrow_in_seq.is_some_and(|la| la > eq0) {
                if let Some((gs, ge)) = scan_lambda_pat_ranges(
                    seq,
                    0,
                    first_cb_kw,
                    ScanLambdaPatOpts {
                        initial_seg_start: Some(0),
                        initial_seen_arrow: false,
                        allow_comma_before_first_arrow: false,
                        allow_guard: true,
                        has_arrow_after_end: true,
                    },
                    &mut ranges,
                ) {
                    push_guard_pat(gs, ge, &mut ranges);
                    in_arm_guard = true;
                }
            }
        }
    }

    let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
    let mut grammar_cache: HashMap<(u64, usize), bool> = HashMap::new();
    let mut cur_outer_end = 0usize;
    for (cb_idx, &(kw_idx, pat_end, eq_idx)) in cond_binds.iter().enumerate() {
        if pat_end > kw_idx + 1 {
            ranges.push((kw_idx + 1, pat_end));
        }
        let next_cb_kw = cond_binds
            .get(cb_idx + 1)
            .map_or(seq.len(), |&(next_kw, _, _)| next_kw);
        let rhs_start = eq_idx + 1;
        let rhs_end = match find_raw_cond_bind_rhs_end(
            seq,
            rhs_start,
            seq.len(),
            in_arm_guard,
            &mut owner_cache,
            &mut grammar_cache,
        ) {
            Some(b) => {
                cur_outer_end = cur_outer_end.max(b);
                cur_outer_end.clamp(rhs_start, next_cb_kw)
            }
            None => {
                if cur_outer_end > rhs_start {
                    cur_outer_end.min(next_cb_kw)
                } else {
                    next_cb_kw
                }
            }
        };
        scan_lambda_pat_ranges(
            seq,
            rhs_start,
            rhs_end,
            ScanLambdaPatOpts {
                initial_seg_start: Some(rhs_start),
                initial_seen_arrow: false,
                allow_comma_before_first_arrow: true,
                allow_guard: false,
                has_arrow_after_end: false,
            },
            &mut ranges,
        );
        let arrow_rel = find_op(&seq[rhs_end..next_cb_kw], "->");
        if in_arm_guard && arrow_rel.is_none() {
            scan_lambda_pat_ranges(
                seq,
                rhs_end,
                next_cb_kw,
                ScanLambdaPatOpts {
                    initial_seg_start: None,
                    initial_seen_arrow: false,
                    allow_comma_before_first_arrow: true,
                    allow_guard: false,
                    has_arrow_after_end: false,
                },
                &mut ranges,
            );
        } else {
            let (tail_start, init_seg, init_seen) = if in_arm_guard {
                let after_arrow = rhs_end + arrow_rel.unwrap() + 1;
                (after_arrow, Some(after_arrow), true)
            } else {
                (rhs_end, None, allow_unbarred_arm && saw_arm_arrow)
            };
            let has_arrow_after = allow_unbarred_arm
                && cond_binds
                    .get(cb_idx + 1)
                    .is_some_and(|&(_, _, next_eq)| last_arrow_in_seq.is_some_and(|la| la > next_eq));
            let pending_guard = scan_lambda_pat_ranges(
                seq,
                tail_start,
                next_cb_kw,
                ScanLambdaPatOpts {
                    initial_seg_start: init_seg,
                    initial_seen_arrow: init_seen,
                    allow_comma_before_first_arrow: !allow_unbarred_arm,
                    allow_guard: allow_unbarred_arm,
                    has_arrow_after_end: has_arrow_after,
                },
                &mut ranges,
            );
            if arrow_rel.is_some() {
                saw_arm_arrow = true;
            }
            in_arm_guard = if let Some((gs, ge)) = pending_guard {
                push_guard_pat(gs, ge, &mut ranges);
                true
            } else {
                false
            };
        }
    }
    ranges
}

/// Collects binders from a `handle` or `restart` arm line such as
/// `| io.Read x -> body` or `| retry v -> body`, skipping the leading
/// effect path / restart name head so it is never alpha-renamed.
fn collect_binders_in_handle_or_restart_line(seq: &[RawTree], binders: &mut HashSet<String>) {
    if let Some(arrow) = find_op(seq, "->") {
        let mut head_start = 0usize;
        if matches!(seq.first().map(|t| &t.kind), Some(RawKind::Op(op, _)) if op == "|") {
            head_start = 1;
        }
        // Skip the head token (and any `.Field` segments like `io.Read` or `Condition`).
        let mut pat_start = head_start;
        if pat_start < arrow {
            pat_start += 1;
            while pat_start + 1 < arrow
                && matches!(&seq[pat_start].kind, RawKind::Op(op, _) if op == ".")
            {
                pat_start += 2;
            }
        }
        if pat_start < arrow {
            let pat_slice = match_arm_pattern_prefix(&seq[pat_start..arrow]);
            collect_pattern_binders(pat_slice, binders, false);
            if pat_start + pat_slice.len() + 1 < arrow {
                collect_binders_in_seq(
                    &seq[pat_start + pat_slice.len() + 1..arrow],
                    binders,
                    SeqLineCtx::Inline,
                );
            }
        }
        collect_binders_in_seq(&seq[arrow + 1..], binders, SeqLineCtx::Inline);
    } else {
        collect_binders_in_seq(seq, binders, SeqLineCtx::Inline);
    }
}

fn match_arm_pattern_prefix(before_arrow: &[RawTree]) -> &[RawTree] {
    if let Some(guard_pos) = before_arrow.iter().position(|tok| {
        matches!(
            &tok.kind,
            RawKind::Iden { name, .. } if matches!(name.as_str(), "if" | "where")
        )
    }) {
        &before_arrow[..guard_pos]
    } else {
        before_arrow
    }
}

fn find_op(seq: &[RawTree], target: &str) -> Option<usize> {
    seq.iter()
        .position(|tok| matches!(&tok.kind, RawKind::Op(op, _) if op == target))
}

#[derive(Default)]
struct PubBlockState {
    pub_entries: Vec<(String, String)>,
    pub_line_indices: Vec<usize>,
}

#[inline(never)]
fn filter_pub_macro_exports(
    out_lines: &mut [Spanned<TokenTrees>],
    raw_macros: HashMap<String, MacroEntry>,
    raw_submodules: HashMap<String, MacroModule>,
    pub_state: Option<&PubBlockState>,
) -> MacroModule {
    let Some(state) = pub_state else {
        return MacroModule::default();
    };
    let mut filtered_macros = HashMap::new();
    let mut filtered_submodules = HashMap::new();
    for (local, exported_name) in &state.pub_entries {
        if let Some(mac) = raw_macros.get(local) {
            filtered_macros.insert(exported_name.clone(), mac.clone());
        }
        if let Some(sub) = raw_submodules.get(local) {
            filtered_submodules.insert(exported_name.clone(), sub.clone());
        }
    }
    for &line_idx in &state.pub_line_indices {
        if let Some(line) = out_lines.get_mut(line_idx) {
            if line.item.len() == 3 {
                if let TokenTree::Brace(brace_lines) = &line.item[2].item {
                    let brace_span = line.item[2].span.clone();
                    let entries = split_brace_entries(brace_lines);
                    let mut kept = Vec::new();
                    let mut stripped_any = false;
                    for entry in entries {
                        let local_name = match entry.as_slice() {
                            [tok] => match &tok.item {
                                TokenTree::Iden(s) | TokenTree::Label(s) => Some(s.as_str()),
                                _ => None,
                            },
                            [orig, as_tok, _alias]
                                if matches!(&as_tok.item, TokenTree::Iden(kw) if kw == "as") =>
                            {
                                match &orig.item {
                                    TokenTree::Iden(s) | TokenTree::Label(s) => Some(s.as_str()),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        if let Some(lname) = local_name {
                            if raw_macros.contains_key(lname) {
                                stripped_any = true;
                                continue;
                            }
                        }
                        kept.push(entry);
                    }
                    if stripped_any {
                        let rebuilt: Vec<Spanned<TokenTrees>> = kept
                            .into_iter()
                            .map(|e| {
                                let s = Spanned::build(&e).unwrap_or_else(|| brace_span.clone());
                                Spanned::new(e, s)
                            })
                            .collect();
                        line.item[2] = Spanned::new(TokenTree::Brace(rebuilt), brace_span);
                    }
                }
            }
        }
    }
    let mut mm = MacroModule {
        macros: filtered_macros,
        submodules: filtered_submodules,
        hidden_submodules: HashMap::new(),
    };
    mm.clear_qualify_paths();
    mm
}

fn split_brace_entries(block_lines: &[Spanned<TokenTrees>]) -> Vec<Vec<Spanned<TokenTree>>> {
    let mut entries: Vec<Vec<Spanned<TokenTree>>> = Vec::new();
    for line in block_lines {
        let mut start = 0;
        for (i, tok) in line.item.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
                if i > start {
                    entries.push(line.item[start..i].to_vec());
                }
                start = i + 1;
            }
        }
        if start < line.item.len() {
            entries.push(line.item[start..].to_vec());
        }
    }
    entries
}

/// Collects top-level runtime exports (`name = ...`, `mut name = ...`,
/// `effect Name`, `trait` method names, and `use` bindings) declared in a
/// module block so macros defined in the module can automatically qualify
/// free helper references when expanded in importing scopes.
fn collect_module_runtime_exports(lines: &[Spanned<TokenTrees>]) -> HashSet<String> {
    let mut exports = HashSet::new();
    for line in lines {
        let raw_toks = &line.item;
        if raw_toks.is_empty() {
            continue;
        }
        let toks: &[Spanned<TokenTree>] = if raw_toks.len() >= 3
            && matches!(&raw_toks[0].item, TokenTree::Op(op, _) if op == "@")
            && matches!(&raw_toks[1].item, TokenTree::Iden(s) if s == "pub")
        {
            if matches!(&raw_toks[2].item, TokenTree::Iden(s) if s == "use") {
                &raw_toks[2..]
            } else {
                continue;
            }
        } else {
            raw_toks
        };
        match &toks[0].item {
            TokenTree::Iden(kw)
                if matches!(
                    kw.as_str(),
                    "macro"
                        | "type"
                        | "record"
                        | "opaque"
                        | "impl"
                        | "if"
                        | "match"
                        | "handle"
                        | "handler"
                        | "restart"
                        | "raise"
                        | "warn"
                        | "defer"
                ) =>
            {
                continue;
            }
            TokenTree::Iden(kw) if kw == "grammar" => {
                if let Some(tok) = toks.get(1) {
                    match &tok.item {
                        TokenTree::Label(gname) | TokenTree::Iden(gname) if gname != "do" => {
                            exports.insert(gname.clone());
                        }
                        _ => {}
                    }
                }
                continue;
            }
            TokenTree::Iden(kw) if kw == "actions" => {
                if crate::compiler::parse::OwnerTokenView::is_actions_header(
                    &mut crate::compiler::parse::TokenTreeView(toks),
                    0,
                    toks.len(),
                ) {
                    if let Some(tok) = toks.get(1) {
                        match &tok.item {
                            TokenTree::Label(aname) | TokenTree::Iden(aname) => {
                                exports.insert(aname.clone());
                            }
                            _ => {}
                        }
                    }
                }
                continue;
            }
            TokenTree::Iden(kw) if kw == "effect" => {
                if let Some(TokenTree::Label(eff_name)) = toks.get(1).map(|t| &t.item) {
                    exports.insert(eff_name.clone());
                }
                continue;
            }
            TokenTree::Iden(kw) if kw == "trait" => {
                if let Some(TokenTree::Block(method_lines)) = toks.last().map(|t| &t.item) {
                    for mline in method_lines {
                        if mline.item.len() >= 2
                            && matches!(&mline.item[1].item, TokenTree::Op(op, _) if op == "::")
                        {
                            if let TokenTree::Iden(mname) = &mline.item[0].item {
                                exports.insert(mname.clone());
                            }
                        }
                    }
                }
                continue;
            }
            TokenTree::Iden(kw) if kw == "use" => {
                if let Some(TokenTree::Brace(use_lines)) = toks.last().map(|t| &t.item) {
                    for uline in use_lines {
                        let mut start = 0;
                        let mut parts: Vec<&[Spanned<TokenTree>]> = Vec::new();
                        for (i, t) in uline.item.iter().enumerate() {
                            if matches!(&t.item, TokenTree::Op(op, _) if op == ",") {
                                if i > start {
                                    parts.push(&uline.item[start..i]);
                                }
                                start = i + 1;
                            }
                        }
                        if start < uline.item.len() {
                            parts.push(&uline.item[start..]);
                        }
                        for entry in parts {
                            match entry {
                                [tok] => match &tok.item {
                                    TokenTree::Iden(s) | TokenTree::Label(s) => {
                                        exports.insert(s.clone());
                                    }
                                    _ => {}
                                },
                                [_, kw_as, alias]
                                    if matches!(&kw_as.item, TokenTree::Iden(kw) if kw == "as") =>
                                {
                                    match &alias.item {
                                        TokenTree::Iden(a) | TokenTree::Label(a) => {
                                            exports.insert(a.clone());
                                        }
                                        _ => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                } else if let Some(last) = toks.last() {
                    match &last.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => {
                            exports.insert(s.clone());
                        }
                        _ => {}
                    }
                }
                continue;
            }
            _ => {}
        }
        if let Some((multi_name, _, _)) =
            crate::compiler::parse::Parser::as_multi_header_line(toks)
        {
            exports.insert(multi_name.to_string());
            continue;
        }
        let start = if matches!(&toks[0].item, TokenTree::Iden(kw) if kw == "mut") {
            1
        } else {
            0
        };
        if let Some(eq_rel) = toks[start..]
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))
        {
            let lhs = &toks[start..start + eq_rel];
            if start == 0 && is_fn_equation_lhs_tokens(lhs) {
                if let TokenTree::Iden(fn_name) = &lhs[0].item {
                    if !is_non_renameable(fn_name) {
                        exports.insert(fn_name.clone());
                    }
                }
            } else {
                collect_surface_pat_names(lhs, &mut exports, &|_| true);
            }
        }
    }
    exports
}

/// Returns `true` when `lhs` (tokens before `=`) is a function equation head
/// (`f x y [if guard]`) rather than a binding pattern (`x`, `x :: T`, `(a, b)`,
/// `a, b`, `pat as alias`, or `Rec { a, b }`).
fn is_fn_equation_lhs_tokens(lhs: &[Spanned<TokenTree>]) -> bool {
    if lhs.len() < 2 {
        return false;
    }
    let TokenTree::Iden(name) = &lhs[0].item else {
        return false;
    };
    if is_non_renameable(name) || matches!(name.as_str(), "record" | "opaque" | "grammar") {
        return false;
    }
    if matches!(
        &lhs[1].item,
        TokenTree::Op(op, _) if matches!(op.as_str(), "::" | "," | "->")
    ) || matches!(&lhs[1].item, TokenTree::Iden(s) if s == "as")
    {
        return false;
    }
    if lhs
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
    {
        return false;
    }
    true
}

/// Returns `true` when an expanded macro RHS tree evaluates to a lambda that
/// accepts zero arguments, unwrapping single-element `Block` or `Form` wrappers
/// and inspecting the final non-empty statement of a `Block`.
fn macro_tree_accepts_zero_args(mut tree: &TokenTree) -> bool {
    loop {
        match tree {
            TokenTree::Block(lines) => {
                let Some(last_line) = lines.iter().rev().find(|l| !l.item.is_empty()) else {
                    return false;
                };
                if last_line.item.len() == 1
                    && matches!(last_line.item[0].item, TokenTree::Block(_) | TokenTree::Form(_))
                {
                    tree = &last_line.item[0].item;
                    continue;
                }
                return macro_rhs_accepts_zero_args(&last_line.item);
            }
            TokenTree::Form(items) => {
                if items.len() == 1
                    && matches!(items[0].item, TokenTree::Block(_) | TokenTree::Form(_))
                {
                    tree = &items[0].item;
                    continue;
                }
                return macro_rhs_accepts_zero_args(items);
            }
            _ => return false,
        }
    }
}

/// Returns `true` when `macro name = <rhs>` explicitly accepts zero arguments
/// (`[] -> ...`, `[.._] -> ...`, `[..args] -> ...`, `[..] -> ...`, or `_ -> ...`).
fn macro_rhs_accepts_zero_args(rhs: &[Spanned<TokenTree>]) -> bool {
    if rhs.len() < 2 || !matches!(&rhs[1].item, TokenTree::Op(op, _) if op == "->") {
        return false;
    }
    match &rhs[0].item {
        TokenTree::List(items) => {
            items.is_empty()
                || (items.len() == 2
                    && matches!(&items[0].item, TokenTree::Op(op, _) if op == "..")
                    && matches!(&items[1].item, TokenTree::Iden(_)))
                || (items.len() == 1
                    && matches!(&items[0].item, TokenTree::Op(op, _) if op == ".."))
        }
        TokenTree::Iden(s) if s == "_" => true,
        _ => false,
    }
}

/// Returns `true` when `tokens` starting with a macro head (`head_len`) is
/// actually a binding LHS (`name = ...`, `name := ...`, `name :: ...`,
/// `name -> ...`), a multi-arg lambda (`name x -> ...`), or a function equation
/// (`name x y = ...`, excluding `if-let`/`when-match` conditional binds).
fn is_lambda_or_eq_lhs(name: &str, tokens: &[Spanned<TokenTree>], head_len: usize) -> bool {
    if matches!(
        tokens.get(head_len).map(|t| &t.item),
        Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | ":=" | "::" | "->" | "|")
    ) {
        return true;
    }
    if head_len != 1 || macro_syntax_kind(name) == MacroSyntaxKind::ConditionalBind {
        return false;
    }
    // Check for multi-arg lambda (`comment x -> ...`) or function equation
    // (`when x = ...`) without any intervening control keyword or binary op.
    let mut saw_param = false;
    for tok in tokens.iter().skip(head_len) {
        match &tok.item {
            TokenTree::Op(op, _) if op == "->" || op == "=" => return saw_param,
            TokenTree::Iden(kw)
                if matches!(
                    kw.as_str(),
                    "else"
                        | "and"
                        | "or"
                        | "match"
                        | "do"
                        | "defer"
                        | "mod"
                        | "rem"
                        | "if"
                        | "if-let"
                        | "when-match"
                        | "when-pipe"
                        | "some-pipe"
                        | "handle"
                        | "restart"
                        | "with"
                        | "handler"
                        | "module"
                        | "grammar"
                        | "actions"
                ) =>
            {
                return false;
            }
            TokenTree::Op(op, sp) if !((op == "-" || op == "+") && sp.is_prefix()) => {
                return false;
            }
            TokenTree::Block(_) => return false,
            _ => saw_param = true,
        }
    }
    false
}

/// Collects locally bound variable names introduced by a statement line:
/// returns `(block_shadows, line_param_shadows, shadow_before_rhs)`.
fn extract_line_binding_shadows<F: Fn(&str) -> bool>(
    tokens: &[Spanned<TokenTree>],
    allow_if_let: bool,
    allow_when_match: bool,
    keep: &F,
) -> (HashSet<String>, HashSet<String>, bool) {
    let mut block_shadows = HashSet::new();
    let mut line_param_shadows = HashSet::new();
    if tokens.is_empty() {
        return (block_shadows, line_param_shadows, false);
    }
    match &tokens[0].item {
        TokenTree::Iden(kw)
            if matches!(
                kw.as_str(),
                "type"
                    | "record"
                    | "opaque"
                    | "trait"
                    | "impl"
                    | "effect"
                    | "grammar"
                    | "if"
                    | "match"
                    | "handle"
                    | "handler"
                    | "restart"
                    | "raise"
                    | "warn"
                    | "defer"
            ) =>
        {
            return (block_shadows, line_param_shadows, false);
        }
        _ => {}
    }
    let is_mut = matches!(&tokens[0].item, TokenTree::Iden(kw) if kw == "mut");
    let start = usize::from(is_mut);
    let Some(eq_rel) = tokens[start..]
        .iter()
        .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))
    else {
        return (block_shadows, line_param_shadows, false);
    };
    let eq_idx = start + eq_rel;
    let lhs = &tokens[start..eq_idx];
    if lhs
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
        || ((allow_if_let || allow_when_match)
            && eq_belongs_to_conditional_bind_tt_with(
                &tokens[..=eq_idx],
                InlineExpandCtx::BLOCK_LINE,
                allow_if_let,
                allow_when_match,
            )
            && find_block_terminated_end(
                tokens,
                eq_idx,
                BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                },
                None,
            )
            .is_some())
    {
        return (block_shadows, line_param_shadows, false);
    }
    let rhs = &tokens[eq_idx + 1..];
    if !is_mut && is_fn_equation_lhs_tokens(lhs) {
        if let TokenTree::Iden(fn_name) = &lhs[0].item {
            if !is_non_renameable(fn_name) && keep(fn_name) {
                block_shadows.insert(fn_name.clone());
            }
        }
        let guard_rel = lhs[1..]
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(kw) if kw == "if" || kw == "where"));
        let param_slice = match guard_rel {
            Some(g) => &lhs[1..1 + g],
            None => &lhs[1..],
        };
        collect_surface_pat_names(param_slice, &mut line_param_shadows, keep);
        return (block_shadows, line_param_shadows, true);
    }
    collect_surface_pat_names(lhs, &mut block_shadows, keep);
    // Recursive lambda binding (`comment = x -> comment x`): shadow LHS during
    // RHS when RHS is a lambda or block so self-calls do not trigger an outer macro.
    let rhs_is_fn = !block_shadows.is_empty()
        && rhs
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
    (block_shadows, line_param_shadows, rhs_is_fn)
}

/// Collects value names introduced by a runtime `use ...` line so imported
/// runtime variables shadow same-named outer macros.
fn collect_use_runtime_names(tokens: &[Spanned<TokenTree>], out: &mut HashSet<String>) {
    if tokens.len() < 2 {
        return;
    }
    if let Some(TokenTree::Brace(use_lines)) = tokens.last().map(|t| &t.item) {
        for entry in split_brace_entries(use_lines) {
            match entry.as_slice() {
                [tok] => {
                    if let TokenTree::Iden(s) = &tok.item {
                        if !is_non_renameable(s) {
                            out.insert(s.clone());
                        }
                    }
                }
                [_, kw_as, alias] if matches!(&kw_as.item, TokenTree::Iden(kw) if kw == "as") => {
                    if let TokenTree::Iden(a) = &alias.item {
                        if !is_non_renameable(a) {
                            out.insert(a.clone());
                        }
                    }
                }
                _ => {}
            }
        }
    } else if let Some(last) = tokens.last() {
        if let TokenTree::Iden(s) = &last.item {
            if !is_non_renameable(s) {
                out.insert(s.clone());
            }
        }
    }
}

fn collect_surface_pat_names<F: Fn(&str) -> bool>(
    pat: &[Spanned<TokenTree>],
    out: &mut HashSet<String>,
    keep: &F,
) {
    let mut skip_type = false;
    for tok in pat {
        if matches!(&tok.item, TokenTree::Op(op, _) if op == "::") {
            skip_type = true;
            continue;
        }
        if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
            skip_type = false;
            continue;
        }
        if skip_type {
            continue;
        }
        match &tok.item {
            TokenTree::Iden(name) if !is_non_renameable(name) && keep(name) => {
                out.insert(name.clone());
            }
            TokenTree::Form(inner) | TokenTree::List(inner) | TokenTree::Set(inner) => {
                collect_surface_pat_names(inner, out, keep);
            }
            TokenTree::Brace(lines) => {
                for line in lines {
                    let mut start = 0;
                    for (idx, t) in line.item.iter().enumerate() {
                        if matches!(&t.item, TokenTree::Op(op, _) if op == ",") {
                            let slice = &line.item[start..idx];
                            if slice.len() >= 3
                                && matches!(&slice[1].item, TokenTree::Op(op, _) if op == "=")
                            {
                                collect_surface_pat_names(&slice[2..], out, keep);
                            } else {
                                collect_surface_pat_names(slice, out, keep);
                            }
                            start = idx + 1;
                        }
                    }
                    if start < line.item.len() {
                        let slice = &line.item[start..];
                        if slice.len() >= 3
                            && matches!(&slice[1].item, TokenTree::Op(op, _) if op == "=")
                        {
                            collect_surface_pat_names(&slice[2..], out, keep);
                        } else {
                            collect_surface_pat_names(slice, out, keep);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Conservatively reports whether `tree` contains any identifier or label
/// matching `collides` outside nested `Block` subtrees. Bounded by
/// `MAX_TREE_DEPTH` (returning `true` at the bound to prevent false negatives).
fn tree_has_colliding_ident<F: Fn(&str) -> bool>(tree: &TokenTree, collides: &F) -> bool {
    tree_has_colliding_ident_bounded(tree, collides, 0)
}

fn tree_has_colliding_ident_bounded<F: Fn(&str) -> bool>(
    tree: &TokenTree,
    collides: &F,
    depth: usize,
) -> bool {
    if depth >= MAX_TREE_DEPTH {
        return true;
    }
    match tree {
        TokenTree::Iden(s) | TokenTree::Label(s) => collides(s),
        TokenTree::Form(items)
        | TokenTree::FnForm(items)
        | TokenTree::List(items)
        | TokenTree::Set(items) => items
            .iter()
            .any(|t| tree_has_colliding_ident_bounded(&t.item, collides, depth + 1)),
        TokenTree::Brace(lines) => lines.iter().any(|l| {
            l.item
                .iter()
                .any(|t| tree_has_colliding_ident_bounded(&t.item, collides, depth + 1))
        }),
        TokenTree::Block(_)
        | TokenTree::Op(_, _)
        | TokenTree::Lit(_)
        | TokenTree::Placeholder(_) => false,
    }
}

fn build_qualified_tokens(
    path: &[String],
    leaf: String,
    is_label: bool,
    span: &Span,
) -> Vec<Spanned<TokenTree>> {
    let mut toks = Vec::with_capacity(path.len() * 2 + 1);
    for seg in path {
        toks.push(Spanned::new(TokenTree::Iden(seg.clone()), span.clone()));
        toks.push(Spanned::new(
            TokenTree::Op(".".to_string(), OpSpacing::Tight),
            span.clone(),
        ));
    }
    let leaf_tok = if is_label {
        TokenTree::Label(leaf)
    } else {
        TokenTree::Iden(leaf)
    };
    toks.push(Spanned::new(leaf_tok, span.clone()));
    toks
}

fn collect_pattern_binders(
    pat_tokens: &[RawTree],
    binders: &mut HashSet<String>,
    in_record_block: bool,
) {
    if in_record_block {
        let mut start = 0;
        let mut entries: Vec<&[RawTree]> = Vec::new();
        for (idx, tok) in pat_tokens.iter().enumerate() {
            if matches!(&tok.kind, RawKind::Op(op, _) if op == ",") {
                if idx > start {
                    entries.push(&pat_tokens[start..idx]);
                }
                start = idx + 1;
            }
        }
        if start < pat_tokens.len() {
            entries.push(&pat_tokens[start..]);
        }
        for entry in entries {
            if entry
                .first()
                .is_some_and(|t| matches!(&t.kind, RawKind::Op(op, _) if op == ".."))
            {
                collect_pattern_binders(&entry[1..], binders, false);
            } else if entry.len() >= 3
                && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
                && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=")
            {
                collect_pattern_binders(&entry[2..], binders, false);
            } else {
                collect_pattern_binders(entry, binders, false);
            }
        }
        return;
    }

    let mut skip_type_ann = false;
    for (idx, tok) in pat_tokens.iter().enumerate() {
        if matches!(&tok.kind, RawKind::Op(op, _) if op == "::") {
            skip_type_ann = true;
            continue;
        }
        if matches!(&tok.kind, RawKind::Op(op, _) if op == ",") {
            skip_type_ann = false;
            continue;
        }
        if skip_type_ann {
            continue;
        }
        let after_dot =
            idx > 0 && matches!(&pat_tokens[idx - 1].kind, RawKind::Op(op, _) if op == ".");

        match &tok.kind {
            RawKind::Iden {
                name,
                is_macro_origin: true,
            } if !after_dot && !is_non_renameable(name) => {
                binders.insert(name.clone());
            }
            RawKind::Form(inner) | RawKind::List(inner) | RawKind::Set(inner) => {
                collect_pattern_binders(inner, binders, false);
            }
            RawKind::Brace(lines) => {
                // Nominal record pattern `Name { field = binder, punned, ..rest }`: explicit keys
                // before `=` are skipped; punned bare identifiers are recorded as binders and later
                // expanded to `punned = punned#mN` by `apply_hygiene_brace`.
                for line in lines {
                    collect_pattern_binders(&line.item, binders, true);
                }
            }
            _ => {}
        }
    }
}

/// Applies hygienic renaming to macro-origin occurrences of identifiers in
/// `binders`, automatically qualifies free module-export references when
/// `qualify` is present, and converts the [`RawTree`] back into a
/// [`Spanned<TokenTree>`].
fn apply_hygiene(
    tree: RawTree,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Spanned<TokenTree> {
    let span = tree.span;
    let item = match tree.kind {
        RawKind::Block(lines) => {
            let new_lines = lines
                .into_iter()
                .map(|line| {
                    let lspan = line.span;
                    Spanned::new(
                        apply_hygiene_seq(
                            line.item,
                            binders,
                            expansion_id,
                            false,
                            SeqLineCtx::BlockLine,
                            qualify,
                        ),
                        lspan,
                    )
                })
                .collect();
            TokenTree::Block(new_lines)
        }
        RawKind::Brace(lines) => TokenTree::Brace(apply_hygiene_brace(
            lines,
            binders,
            expansion_id,
            in_pattern,
            qualify,
        )),
        RawKind::Set(items) => TokenTree::Set(apply_hygiene_comma_seq(
            items,
            binders,
            expansion_id,
            in_pattern,
            qualify,
        )),
        RawKind::List(items) => TokenTree::List(apply_hygiene_comma_seq(
            items,
            binders,
            expansion_id,
            in_pattern,
            qualify,
        )),
        RawKind::Form(items) => TokenTree::Form(apply_hygiene_seq(
            items,
            binders,
            expansion_id,
            in_pattern,
            SeqLineCtx::Inline,
            qualify,
        )),
        RawKind::FnForm(items) => TokenTree::FnForm(apply_hygiene_seq(
            items,
            binders,
            expansion_id,
            false,
            SeqLineCtx::Inline,
            qualify,
        )),
        RawKind::Iden {
            name,
            is_macro_origin,
        } => {
            if is_macro_origin && binders.contains(&name) {
                TokenTree::Iden(format!("{}#m{}", name, expansion_id))
            } else if is_macro_origin && !in_pattern {
                if let Some((path, exports, priv_helpers)) = qualify {
                    if exports.contains(&name) {
                        TokenTree::Form(build_qualified_tokens(path, name, false, &span))
                    } else if priv_helpers.contains(&name) {
                        TokenTree::Form(build_qualified_tokens(
                            path,
                            format!("{}#mh", name),
                            false,
                            &span,
                        ))
                    } else {
                        TokenTree::Iden(name)
                    }
                } else {
                    TokenTree::Iden(name)
                }
            } else {
                TokenTree::Iden(name)
            }
        }
        RawKind::Label {
            name,
            is_macro_origin,
        } => {
            if is_macro_origin && !in_pattern {
                if let Some((path, exports, priv_helpers)) = qualify {
                    if exports.contains(&name) {
                        TokenTree::Form(build_qualified_tokens(path, name, true, &span))
                    } else if priv_helpers.contains(&name) {
                        TokenTree::Form(build_qualified_tokens(
                            path,
                            format!("{}#mh", name),
                            true,
                            &span,
                        ))
                    } else {
                        TokenTree::Label(name)
                    }
                } else {
                    TokenTree::Label(name)
                }
            } else {
                TokenTree::Label(name)
            }
        }
        RawKind::Op(op, spacing) => TokenTree::Op(op, spacing),
        RawKind::Lit(lit) => TokenTree::Lit(lit),
        RawKind::Placeholder(p) => TokenTree::Placeholder(p),
    };
    Spanned::new(item, span)
}

/// Applies hygiene to a single brace field entry (either a standalone entry in
/// `{ field = val, punned }` or the field portion after `|` in `{ base | field = val }`).
fn apply_hygiene_brace_field(
    entry: Vec<RawTree>,
    out: &mut Vec<Spanned<TokenTree>>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) {
    if entry.is_empty() {
        return;
    }
    if entry.len() == 1 {
        if let RawKind::Iden {
            name,
            is_macro_origin: true,
        } = &entry[0].kind
        {
            if binders.contains(name) {
                let sp = entry[0].span.clone();
                out.push(Spanned::new(TokenTree::Iden(name.clone()), sp.clone()));
                out.push(Spanned::new(
                    TokenTree::Op("=".to_string(), OpSpacing::Spaced),
                    sp.clone(),
                ));
                out.push(Spanned::new(
                    TokenTree::Iden(format!("{}#m{}", name, expansion_id)),
                    sp,
                ));
                return;
            }
            if !in_pattern {
                if let Some((path, exports, priv_helpers)) = qualify {
                    let qual_leaf = if exports.contains(name) {
                        Some(name.clone())
                    } else if priv_helpers.contains(name) {
                        Some(format!("{}#mh", name))
                    } else {
                        None
                    };
                    if let Some(leaf) = qual_leaf {
                        let sp = entry[0].span.clone();
                        out.push(Spanned::new(TokenTree::Iden(name.clone()), sp.clone()));
                        out.push(Spanned::new(
                            TokenTree::Op("=".to_string(), OpSpacing::Spaced),
                            sp.clone(),
                        ));
                        out.extend(build_qualified_tokens(path, leaf, false, &sp));
                        return;
                    }
                }
            }
        }
    }
    if entry.len() >= 3
        && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
        && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::")
    {
        let mut iter = entry.into_iter();
        let key_tok = iter.next().unwrap();
        let sep_tok = iter.next().unwrap();
        let key_tt = match key_tok.kind {
            RawKind::Iden { name, .. } => TokenTree::Iden(name),
            RawKind::Label { name, .. } => TokenTree::Label(name),
            _ => unreachable!(),
        };
        let (sep_str, sep_spacing) = match sep_tok.kind {
            RawKind::Op(op, spacing) => (op, spacing),
            _ => unreachable!(),
        };
        out.push(Spanned::new(key_tt, key_tok.span));
        out.push(Spanned::new(
            TokenTree::Op(sep_str, sep_spacing),
            sep_tok.span,
        ));
        out.extend(apply_hygiene_seq(
            iter.collect(),
            binders,
            expansion_id,
            in_pattern,
            SeqLineCtx::Inline,
            qualify,
        ));
        return;
    }
    out.extend(apply_hygiene_seq(
        entry,
        binders,
        expansion_id,
        in_pattern,
        SeqLineCtx::Inline,
        qualify,
    ));
}

fn split_raw_line_into_comma_entries(line_items: Vec<RawTree>) -> Vec<Vec<RawTree>> {
    let ranges = split_raw_hard_comma_ranges(&line_items, true);
    let mut slots: Vec<Option<RawTree>> = line_items.into_iter().map(Some).collect();
    let mut entries: Vec<Vec<RawTree>> = Vec::with_capacity(ranges.len() * 2);
    let mut prev_end = 0usize;
    for (start, end) in ranges {
        if start > prev_end {
            for slot in &mut slots[prev_end..start] {
                if let Some(comma) = slot.take() {
                    entries.push(vec![comma]);
                }
            }
        }
        let entry: Vec<RawTree> = slots[start..end]
            .iter_mut()
            .filter_map(Option::take)
            .collect();
        entries.push(entry);
        prev_end = end;
    }
    for slot in &mut slots[prev_end..] {
        if let Some(comma) = slot.take() {
            entries.push(vec![comma]);
        }
    }
    entries
}

/// Hygienically renames a `{ ... }` brace group (nominal record literal/update/pattern
/// `Name { field = val, punned }`, record update `{ base | field = val, punned }` or
/// `{ base\n | field = val }`, record type `{ field :: Type }`, or persistent map
/// `{ :k v }`): explicit record field names before `=` or `::` are preserved verbatim,
/// while bare punned macro-origin identifiers expand into `name = name#mN` (for local
/// binders) or `name = mod.name` (for qualified module helpers).
fn apply_hygiene_brace(
    lines: Vec<Spanned<Vec<RawTree>>>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<Vec<Spanned<TokenTree>>>> {
    let ml_pipe = detect_raw_multiline_pipe_update(&lines);
    let first_ne = lines.iter().position(|l| !l.item.is_empty());
    lines
        .into_iter()
        .enumerate()
        .map(|(line_idx, line)| {
            let lspan = line.span;
            if ml_pipe.is_some_and(|(l0, _)| line_idx == l0) {
                return Spanned::new(
                    apply_hygiene_seq(
                        line.item,
                        binders,
                        expansion_id,
                        in_pattern,
                        SeqLineCtx::Inline,
                        qualify,
                    ),
                    lspan,
                );
            }
            let mut out = Vec::with_capacity(line.item.len());
            let items = if ml_pipe.is_some_and(|(_, l1)| line_idx == l1) {
                let mut rest = line.item;
                let pipe_tok = rest.remove(0);
                if let RawKind::Op(op, spacing) = pipe_tok.kind {
                    out.push(Spanned::new(TokenTree::Op(op, spacing), pipe_tok.span));
                }
                rest
            } else {
                line.item
            };
            let entries = split_raw_line_into_comma_entries(items);
            let mut non_comma_idx = 0usize;
            for mut entry in entries {
                if entry.len() == 1 && matches!(&entry[0].kind, RawKind::Op(op, _) if op == ",") {
                    out.push(Spanned::new(
                        TokenTree::Op(",".to_string(), OpSpacing::Postfix),
                        entry[0].span.clone(),
                    ));
                    continue;
                }
                let cur_entry_idx = non_comma_idx;
                non_comma_idx += 1;
                if ml_pipe.is_none() && first_ne == Some(line_idx) && cur_entry_idx == 0 {
                    if let Some(pipe_idx) = find_raw_record_update_pipe(&entry) {
                        let mut tail = entry.split_off(pipe_idx);
                        let pipe_tok = tail.remove(0);
                        if !entry.is_empty() {
                            out.extend(apply_hygiene_seq(
                                entry,
                                binders,
                                expansion_id,
                                in_pattern,
                                SeqLineCtx::Inline,
                                qualify,
                            ));
                        }
                        if let RawKind::Op(op, spacing) = pipe_tok.kind {
                            out.push(Spanned::new(TokenTree::Op(op, spacing), pipe_tok.span));
                        }
                        apply_hygiene_brace_field(
                            tail,
                            &mut out,
                            binders,
                            expansion_id,
                            in_pattern,
                            qualify,
                        );
                        continue;
                    }
                }
                apply_hygiene_brace_field(
                    entry,
                    &mut out,
                    binders,
                    expansion_id,
                    in_pattern,
                    qualify,
                );
            }
            Spanned::new(out, lspan)
        })
        .collect()
}

fn apply_hygiene_cond_block(
    lines: Vec<Spanned<Vec<RawTree>>>,
    binders: &HashSet<String>,
    expansion_id: usize,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<Vec<Spanned<TokenTree>>>> {
    lines
        .into_iter()
        .map(|line| {
            let lspan = line.span;
            if !matches!(
                line.item.first().map(|t| &t.kind),
                Some(RawKind::Op(op, _)) if op == "|"
            ) {
                return Spanned::new(
                    apply_hygiene_seq(
                        line.item,
                        binders,
                        expansion_id,
                        false,
                        SeqLineCtx::Inline,
                        qualify,
                    ),
                    lspan,
                );
            }
            let ranges = split_raw_arm_ranges(&line.item);
            let mut items: Vec<Option<RawTree>> = line.item.into_iter().map(Some).collect();
            let mut out = Vec::with_capacity(items.len());
            for (start, end) in ranges {
                let mut arm: Vec<RawTree> = items[start..end]
                    .iter_mut()
                    .map(|s| s.take().unwrap())
                    .collect();
                if arm.is_empty() {
                    continue;
                }
                let bar = arm.remove(0);
                out.push(apply_hygiene(bar, binders, expansion_id, true, qualify));
                if let Some(ap) = find_op(&arm, "->") {
                    let mut rest = arm.split_off(ap);
                    let arrow = rest.remove(0);
                    out.extend(apply_hygiene_seq(
                        arm,
                        binders,
                        expansion_id,
                        false,
                        SeqLineCtx::Inline,
                        qualify,
                    ));
                    out.push(apply_hygiene(arrow, binders, expansion_id, true, qualify));
                    out.extend(apply_hygiene_seq(
                        rest,
                        binders,
                        expansion_id,
                        false,
                        SeqLineCtx::Inline,
                        qualify,
                    ));
                } else {
                    out.extend(apply_hygiene_seq(
                        arm,
                        binders,
                        expansion_id,
                        false,
                        SeqLineCtx::Inline,
                        qualify,
                    ));
                }
            }
            Spanned::new(out, lspan)
        })
        .collect()
}

fn apply_hygiene_arm_slice(
    clauses: Vec<RawTree>,
    binders: &HashSet<String>,
    expansion_id: usize,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<TokenTree>> {
    let ranges = split_raw_arm_ranges(&clauses);
    let mut items: Vec<Option<RawTree>> = clauses.into_iter().map(Some).collect();
    let mut out = Vec::with_capacity(items.len());
    for (start, end) in ranges {
        let mut arm: Vec<RawTree> = items[start..end]
            .iter_mut()
            .map(|s| s.take().unwrap())
            .collect();
        if arm.is_empty() {
            continue;
        }
        if matches!(arm[0].kind, RawKind::Op(ref op, _) if op == "|") {
            let bar = arm.remove(0);
            out.push(apply_hygiene(bar, binders, expansion_id, true, qualify));
        }
        if let Some(ap) = find_op(&arm, "->") {
            let pat_len = match_arm_pattern_prefix(&arm[..ap]).len();
            let mut after_arrow = arm.split_off(ap);
            let arrow = after_arrow.remove(0);
            let guard = arm.split_off(pat_len);
            out.extend(apply_hygiene_seq(
                arm,
                binders,
                expansion_id,
                true,
                SeqLineCtx::Inline,
                qualify,
            ));
            if !guard.is_empty() {
                out.extend(apply_hygiene_seq(
                    guard,
                    binders,
                    expansion_id,
                    false,
                    SeqLineCtx::Inline,
                    qualify,
                ));
            }
            out.push(apply_hygiene(arrow, binders, expansion_id, true, qualify));
            out.extend(apply_hygiene_seq(
                after_arrow,
                binders,
                expansion_id,
                false,
                SeqLineCtx::Inline,
                qualify,
            ));
        } else {
            out.extend(apply_hygiene_seq(
                arm,
                binders,
                expansion_id,
                false,
                SeqLineCtx::Inline,
                qualify,
            ));
        }
    }
    out
}

fn apply_hygiene_comma_seq(
    items: Vec<RawTree>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<TokenTree>> {
    let ranges = split_raw_hard_comma_ranges(&items, false);
    if ranges.len() <= 1 && ranges.first().is_none_or(|&(s, e)| s == 0 && e == items.len()) {
        return apply_hygiene_seq(
            items,
            binders,
            expansion_id,
            in_pattern,
            SeqLineCtx::Inline,
            qualify,
        );
    }
    let mut slots: Vec<Option<RawTree>> = items.into_iter().map(Some).collect();
    let mut out = Vec::with_capacity(slots.len());
    let mut prev_end = 0usize;
    for (start, end) in ranges {
        for slot in &mut slots[prev_end..start] {
            if let Some(comma) = slot.take() {
                let sp = comma.span;
                let spacing = match comma.kind {
                    RawKind::Op(_, s) => s,
                    _ => OpSpacing::Postfix,
                };
                out.push(Spanned::new(TokenTree::Op(",".to_string(), spacing), sp));
            }
        }
        let chunk: Vec<RawTree> = slots[start..end]
            .iter_mut()
            .filter_map(Option::take)
            .collect();
        if !chunk.is_empty() {
            out.extend(apply_hygiene_seq(
                chunk,
                binders,
                expansion_id,
                in_pattern,
                SeqLineCtx::Inline,
                qualify,
            ));
        }
        prev_end = end;
    }
    for slot in &mut slots[prev_end..] {
        if let Some(comma) = slot.take() {
            let sp = comma.span;
            let spacing = match comma.kind {
                RawKind::Op(_, s) => s,
                _ => OpSpacing::Postfix,
            };
            out.push(Spanned::new(TokenTree::Op(",".to_string(), spacing), sp));
        }
    }
    out
}

fn apply_hygiene_seq(
    seq: Vec<RawTree>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    line_ctx: SeqLineCtx,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<TokenTree>> {
    let at_block_line = line_ctx != SeqLineCtx::Inline;
    if !in_pattern && at_block_line {
        if raw_as_multi_header(&seq).is_some() {
            let mut head = seq;
            let clauses = head.split_off(3);
            let mut out = Vec::with_capacity(head.len() + clauses.len());
            let mut head_iter = head.into_iter();
            let name_tok = head_iter.next().unwrap();
            let colon_tok = head_iter.next().unwrap();
            let multi_tok = head_iter.next().unwrap();
            out.push(apply_hygiene(name_tok, binders, expansion_id, true, qualify));
            if let RawKind::Op(op, sp) = colon_tok.kind {
                out.push(Spanned::new(TokenTree::Op(op, sp), colon_tok.span));
            }
            if let RawKind::Iden { name, .. } = multi_tok.kind {
                out.push(Spanned::new(TokenTree::Iden(name), multi_tok.span));
            }
            out.extend(apply_hygiene_arm_slice(
                clauses,
                binders,
                expansion_id,
                qualify,
            ));
            return out;
        }
        if raw_as_recited_multi_clause(&seq).is_some() {
            let mut head = seq;
            let clauses = head.split_off(1);
            let mut out = Vec::with_capacity(head.len() + clauses.len());
            for tok in head {
                out.push(apply_hygiene(tok, binders, expansion_id, true, qualify));
            }
            out.extend(apply_hygiene_arm_slice(
                clauses,
                binders,
                expansion_id,
                qualify,
            ));
            return out;
        }
        if matches!(
            seq.first().map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if op == "|"
        ) {
            return apply_hygiene_arm_slice(seq, binders, expansion_id, qualify);
        }
    }

    let (cond_flags, arm_flags) = if !in_pattern {
        raw_find_cond_and_arm_blocks_in(&seq, line_ctx == SeqLineCtx::MatchArmLine)
    } else {
        (Vec::new(), Vec::new())
    };

    // Identify pattern prefix ranges within statement / lambda / match-arm /
    // structural `if-let` / `when-match` sequences so record patterns `{ target }`
    // expand punned binders while preserving field names and leaving free
    // variables and `if-let` / `when-match` heads outside pattern mode.
    let merged_pat_ranges: Vec<(usize, usize)> = if !in_pattern {
        let mut raw_ranges = collect_seq_pattern_ranges(&seq, line_ctx);
        raw_ranges.sort_unstable_by_key(|&(s, e)| (s, e));
        let mut merged: Vec<(usize, usize)> = Vec::with_capacity(raw_ranges.len());
        for (s, e) in raw_ranges {
            if s >= e {
                continue;
            }
            if let Some(last) = merged.last_mut() {
                if s <= last.1 {
                    if e > last.1 {
                        last.1 = e;
                    }
                    continue;
                }
            }
            merged.push((s, e));
        }
        merged
    } else {
        Vec::new()
    };

    let mut out = Vec::with_capacity(seq.len());
    let mut prev_was_dot = false;
    let mut pat_cursor = 0usize;

    for (idx, item) in seq.into_iter().enumerate() {
        let is_dot = matches!(&item.kind, RawKind::Op(op, _) if op == ".");
        while pat_cursor < merged_pat_ranges.len() && merged_pat_ranges[pat_cursor].1 <= idx {
            pat_cursor += 1;
        }
        let elem_in_pattern = in_pattern
            || merged_pat_ranges
                .get(pat_cursor)
                .is_some_and(|&(start, end)| idx >= start && idx < end);
        if cond_flags.get(idx).copied().unwrap_or(false) {
            if let RawKind::Block(lines) = item.kind {
                let new_lines = apply_hygiene_cond_block(lines, binders, expansion_id, qualify);
                out.push(Spanned::new(TokenTree::Block(new_lines), item.span));
                prev_was_dot = false;
                continue;
            }
        }
        if arm_flags.get(idx).copied().unwrap_or(false) {
            if let RawKind::Block(lines) = item.kind {
                let new_lines = lines
                    .into_iter()
                    .map(|line| {
                        let lspan = line.span;
                        Spanned::new(
                            apply_hygiene_seq(
                                line.item,
                                binders,
                                expansion_id,
                                false,
                                SeqLineCtx::MatchArmLine,
                                qualify,
                            ),
                            lspan,
                        )
                    })
                    .collect();
                out.push(Spanned::new(TokenTree::Block(new_lines), item.span));
                prev_was_dot = false;
                continue;
            }
        }
        match item.kind {
            RawKind::Iden {
                name,
                is_macro_origin,
            } => {
                if cond_flags.get(idx + 1).copied().unwrap_or(false) {
                    out.push(Spanned::new(TokenTree::Iden(name), item.span));
                } else if is_macro_origin && !prev_was_dot && binders.contains(&name) {
                    out.push(Spanned::new(
                        TokenTree::Iden(format!("{}#m{}", name, expansion_id)),
                        item.span,
                    ));
                } else if is_macro_origin && !prev_was_dot && !elem_in_pattern {
                    if let Some((path, exports, priv_helpers)) = qualify {
                        if exports.contains(&name) {
                            out.extend(build_qualified_tokens(path, name, false, &item.span));
                        } else if priv_helpers.contains(&name) {
                            out.extend(build_qualified_tokens(
                                path,
                                format!("{}#mh", name),
                                false,
                                &item.span,
                            ));
                        } else {
                            out.push(Spanned::new(TokenTree::Iden(name), item.span));
                        }
                    } else {
                        out.push(Spanned::new(TokenTree::Iden(name), item.span));
                    }
                } else {
                    out.push(Spanned::new(TokenTree::Iden(name), item.span));
                }
            }
            RawKind::Label {
                name,
                is_macro_origin,
            } => {
                if is_macro_origin && !prev_was_dot && !elem_in_pattern {
                    if let Some((path, exports, priv_helpers)) = qualify {
                        if exports.contains(&name) {
                            out.extend(build_qualified_tokens(path, name, true, &item.span));
                        } else if priv_helpers.contains(&name) {
                            out.extend(build_qualified_tokens(
                                path,
                                format!("{}#mh", name),
                                true,
                                &item.span,
                            ));
                        } else {
                            out.push(Spanned::new(TokenTree::Label(name), item.span));
                        }
                    } else {
                        out.push(Spanned::new(TokenTree::Label(name), item.span));
                    }
                } else {
                    out.push(Spanned::new(TokenTree::Label(name), item.span));
                }
            }
            other => {
                out.push(apply_hygiene(
                    RawTree {
                        kind: other,
                        span: item.span,
                    },
                    binders,
                    expansion_id,
                    elem_in_pattern,
                    qualify,
                ));
            }
        }
        prev_was_dot = is_dot;
    }

    out
}

/// Builds a comma-separated KikkoScript list literal `TokenTree::List` from
/// element expressions (`[e0, e1, ...]`).
fn make_quoted_list_literal(items: Vec<Spanned<TokenTree>>, span: &Span) -> Spanned<TokenTree> {
    let mut inner = Vec::with_capacity(items.len().saturating_mul(2));
    for (idx, item) in items.into_iter().enumerate() {
        if idx > 0 {
            inner.push(Spanned::new(
                TokenTree::Op(",".to_string(), OpSpacing::Postfix),
                span.clone(),
            ));
        }
        inner.push(item);
    }
    Spanned::new(TokenTree::List(inner), span.clone())
}

/// Builds a parenthesized constructor application `(Tag arg)` so it composes
/// safely inside lists, binary expressions, and function arguments.
fn make_tag_app(tag: &str, arg: Spanned<TokenTree>, span: &Span) -> Spanned<TokenTree> {
    Spanned::new(
        TokenTree::Form(vec![
            Spanned::new(TokenTree::Label(tag.to_string()), span.clone()),
            arg,
        ]),
        span.clone(),
    )
}

/// Detects a standalone `..$var` or `..$(expr)` line inside a quoted block so
/// it splices a list of lines directly into `Block`.
fn extract_line_splice(tokens: &[Spanned<TokenTree>]) -> Result<Option<Spanned<TokenTree>>, Syntax> {
    if tokens.len() == 2 && matches!(&tokens[0].item, TokenTree::Op(op, _) if op == "..$") {
        return Ok(Some(lower_unquote_target(&tokens[1])?));
    }
    if tokens.len() == 3
        && matches!(&tokens[0].item, TokenTree::Op(op, _) if op == "..")
        && matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "$")
    {
        return Ok(Some(lower_unquote_target(&tokens[2])?));
    }
    Ok(None)
}

/// Lowers block lines inside `quote do ... end` or `quote { ... }`, supporting
/// whole-line `..$lines` splicing cleanly via list concatenation (`++`).
fn lower_quote_block_lines(
    lines: &[&Spanned<TokenTrees>],
    span: &Span,
) -> Result<Spanned<TokenTree>, Syntax> {
    let mut chunks: Vec<Spanned<TokenTree>> = Vec::new();
    let mut cur_lines: Vec<Spanned<TokenTree>> = Vec::new();

    for line in lines {
        if let Some(splice_expr) = extract_line_splice(&line.item)? {
            if !cur_lines.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_lines), span));
            }
            chunks.push(splice_expr);
        } else {
            cur_lines.push(lower_quote_seq(&line.item, &line.span)?);
        }
    }

    if !cur_lines.is_empty() || chunks.is_empty() {
        chunks.push(make_quoted_list_literal(cur_lines, span));
    }

    if chunks.len() == 1 {
        Ok(chunks.pop().unwrap())
    } else {
        let mut concat = Vec::with_capacity(chunks.len() * 2 - 1);
        for (idx, chunk) in chunks.into_iter().enumerate() {
            if idx > 0 {
                concat.push(Spanned::new(
                    TokenTree::Op("++".to_string(), OpSpacing::Spaced),
                    span.clone(),
                ));
            }
            concat.push(chunk);
        }
        Ok(Spanned::new(TokenTree::Form(concat), span.clone()))
    }
}

fn is_tt_brace_field_or_pun(entry: &[Spanned<TokenTree>]) -> bool {
    let is_direct = entry.len() >= 3
        && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
        && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=" || op == "::");
    let is_pun = entry.len() == 1
        && matches!(
            &entry[0].item,
            TokenTree::Iden(name)
                if name != "_"
                    && !matches!(
                        name.as_str(),
                        "else" | "and" | "or" | "mod" | "rem" | "with"
                    )
        );
    is_direct || is_pun
}

fn is_tt_brace_non_base_head(entry: &[Spanned<TokenTree>]) -> bool {
    if entry.is_empty() {
        return true;
    }
    if matches!(entry[0].item, TokenTree::Lit(_) | TokenTree::List(_)) {
        return true;
    }
    if matches!(&entry[0].item, TokenTree::Op(op, _) if matches!(op.as_str(), ".." | "..$" | "|")) {
        return true;
    }
    entry.len() >= 3
        && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
        && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=" || op == "::")
}

fn is_tt_brace_explicit_field_assign(tail: &[Spanned<TokenTree>]) -> bool {
    (tail.len() >= 3
        && matches!(tail[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
        && matches!(&tail[1].item, TokenTree::Op(op, _) if op == "="))
        || (tail.len() >= 4
            && matches!(&tail[0].item, TokenTree::Op(op, _) if op == "$")
            && matches!(tail[1].item, TokenTree::Iden(_) | TokenTree::Form(_))
            && matches!(&tail[2].item, TokenTree::Op(op, _) if op == "="))
}

fn find_tt_record_update_pipe(entry: &[Spanned<TokenTree>]) -> Option<usize> {
    if is_tt_brace_non_base_head(entry) {
        return None;
    }
    let mut open_cond_binds = 0usize;
    let mut saw_type_ascribe = false;
    for (idx, tok) in entry.iter().enumerate() {
        let prev_is_dot =
            idx > 0 && matches!(&entry[idx - 1].item, TokenTree::Op(op, _) if op == ".");
        match &tok.item {
            TokenTree::Iden(name)
                if !prev_is_dot
                    && matches!(name.as_str(), "if-let" | "when-match")
                    && !matches!(
                        entry.get(idx + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "::" | "," | "->")
                    ) =>
            {
                open_cond_binds += 1;
            }
            TokenTree::Op(op, _) if op == "=" => {
                if open_cond_binds > 0 {
                    open_cond_binds -= 1;
                    saw_type_ascribe = false;
                }
            }
            TokenTree::Op(op, _) if op == "::" => {
                saw_type_ascribe = true;
            }
            TokenTree::Op(op, _) if op == "|" && idx > 0 && open_cond_binds == 0 => {
                let tail = &entry[idx + 1..];
                if is_tt_brace_explicit_field_assign(tail) {
                    return Some(idx);
                }
                if !saw_type_ascribe
                    && (tail.is_empty()
                        || is_tt_brace_field_or_pun(tail)
                        || matches!(
                            tail.first().map(|t| &t.item),
                            Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "$" | "..$")
                        ))
                {
                    return Some(idx);
                }
                if !saw_type_ascribe {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

fn split_tt_brace_comma_entries(toks: &[Spanned<TokenTree>]) -> Vec<&[Spanned<TokenTree>]> {
    let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
    let mut start = 0usize;
    let mut open_cond_binds = 0usize;
    for (idx, t) in toks.iter().enumerate() {
        let prev_is_dot = idx > 0 && matches!(&toks[idx - 1].item, TokenTree::Op(op, _) if op == ".");
        match &t.item {
            TokenTree::Iden(name)
                if !prev_is_dot
                    && matches!(name.as_str(), "if-let" | "when-match")
                    && !matches!(
                        toks.get(idx + 1).map(|n| &n.item),
                        Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "::" | "," | "->")
                    ) =>
            {
                open_cond_binds += 1;
            }
            TokenTree::Op(op, _) if op == "=" => {
                open_cond_binds = open_cond_binds.saturating_sub(1);
            }
            TokenTree::Op(op, _) if op == "," && open_cond_binds == 0 => {
                if idx > start {
                    entries.push(&toks[start..idx]);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < toks.len() {
        entries.push(&toks[start..]);
    }
    entries
}

fn detect_tt_multiline_pipe_update(lines: &[&Spanned<TokenTrees>]) -> Option<(usize, usize)> {
    let mut non_empty = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| !l.item.is_empty())
        .map(|(idx, _)| idx);
    let l0 = non_empty.next()?;
    let l1 = non_empty.next()?;
    let line0 = &lines[l0].item;
    let line1 = &lines[l1].item;
    if !matches!(line1.first().map(|t| &t.item), Some(TokenTree::Op(op, _)) if op == "|") {
        return None;
    }
    if is_tt_brace_non_base_head(line0)
        || line0
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
    {
        return None;
    }
    let rest = &line1[1..];
    if rest.is_empty() {
        return Some((l0, l1));
    }
    let first_entry = split_tt_brace_comma_entries(rest).into_iter().next()?;
    let ok_tail = is_tt_brace_field_or_pun(first_entry)
        || matches!(
            first_entry.first().map(|t| &t.item),
            Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "$" | "..$")
        );
    ok_tail.then_some((l0, l1))
}

/// Rejects block statements mistakenly written inside `quote { ... }` with a
/// direct hint to use `quote do ... end`, while allowing valid map literals
/// (`quote { :a 1, $k $v }`), record field entries (`quote { host = $h }`),
/// record updates (`quote { $r | a = 1 }`, `quote { r\n | a = 1 }`),
/// record type braces (`quote { host :: String }`), and line splices (`..$xs`).
fn validate_quote_brace(lines: &[&Spanned<TokenTrees>], span: &Span) -> Result<(), Syntax> {
    const HINT: &str = "Use `quote do ... end` to quote code blocks or expressions; `quote { ... }` quotes a map or record `{ ... }` brace literal";
    let mut saw_eq_binding_line = false;
    let mut saw_non_field_line = false;
    let ml_pipe = detect_tt_multiline_pipe_update(lines);
    let first_ne = lines.iter().position(|l| !l.item.is_empty());

    for (line_idx, line) in lines.iter().enumerate() {
        let toks = &line.item;
        if toks.is_empty() {
            continue;
        }
        if extract_line_splice(toks)?.is_some() {
            continue;
        }
        if ml_pipe.is_some_and(|(l0, _)| line_idx == l0) {
            if let TokenTree::Iden(kw) = &toks[0].item {
                if matches!(
                    kw.as_str(),
                    "mut"
                        | "raise"
                        | "warn"
                        | "defer"
                        | "use"
                        | "module"
                        | "trait"
                        | "impl"
                        | "effect"
                        | "macro"
                        | "type"
                ) {
                    return Err(Syntax::error(HINT, &line.span));
                }
            }
            continue;
        }
        let scan_toks = if ml_pipe.is_some_and(|(_, l1)| line_idx == l1) {
            &toks[1..]
        } else {
            &toks[..]
        };
        let entries = split_tt_brace_comma_entries(scan_toks);
        let is_single_line_pipe = ml_pipe.is_none()
            && first_ne == Some(line_idx)
            && entries
                .first()
                .is_some_and(|e0| find_tt_record_update_pipe(e0).is_some());

        // Statement-leading keywords never begin a valid `{ ... }` map or record literal
        // (expression-yielding control forms are allowed as the base of `{ base | field = val }`).
        if let TokenTree::Iden(kw) = &toks[0].item {
            let disallowed = matches!(
                kw.as_str(),
                "mut"
                    | "raise"
                    | "warn"
                    | "defer"
                    | "use"
                    | "module"
                    | "trait"
                    | "impl"
                    | "effect"
                    | "macro"
                    | "type"
            ) || (!is_single_line_pipe
                && matches!(
                    kw.as_str(),
                    "if" | "match" | "handle" | "handler" | "restart"
                ));
            if disallowed {
                return Err(Syntax::error(HINT, &line.span));
            }
        }

        for (entry_idx, entry) in entries.into_iter().enumerate() {
            if entry.is_empty() {
                continue;
            }
            let is_spread = matches!(&entry[0].item, TokenTree::Op(op, _) if op == ".." || op == "..$");
            let is_unquote_field = entry.len() >= 4
                && matches!(&entry[0].item, TokenTree::Op(op, _) if op == "$")
                && matches!(entry[1].item, TokenTree::Iden(_) | TokenTree::Form(_))
                && matches!(&entry[2].item, TokenTree::Op(op, _) if op == "=" || op == "::");
            let is_record_field = (entry.len() >= 3
                && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=" || op == "::"))
                || is_unquote_field;
            let is_pun = entry.len() == 1 && matches!(entry[0].item, TokenTree::Iden(_));
            let starts_with_lit_key = matches!(
                entry[0].item,
                TokenTree::Lit(Lit::Keyword(_) | Lit::String(_) | Lit::Integer(_) | Lit::Boolean(_))
            );

            if is_record_field {
                let op_idx = if is_unquote_field { 2 } else { 1 };
                if matches!(&entry[op_idx].item, TokenTree::Op(op, _) if op == "=") {
                    saw_eq_binding_line = true;
                }
                continue;
            }
            if is_spread || is_pun {
                continue;
            }
            if ml_pipe.is_none() && first_ne == Some(line_idx) && entry_idx == 0 {
                if let Some(pipe_idx) = find_tt_record_update_pipe(entry) {
                    let field_part = &entry[pipe_idx + 1..];
                    if is_tt_brace_explicit_field_assign(field_part) {
                        saw_eq_binding_line = true;
                    }
                    continue;
                }
            }
            saw_non_field_line = true;

            if !starts_with_lit_key {
                // Infix expression operators or mutation/lambda arrows outside a
                // `field = expr` or `:key expr` entry indicate a code expression
                // or statement rather than a `{ ... }` brace literal.
                let has_stmt_or_expr_op = entry.iter().any(|t| match &t.item {
                    TokenTree::Op(op, sp) => {
                        matches!(op.as_str(), ":=" | "->" | "|>" | "|?>")
                            || (!sp.is_prefix()
                                && matches!(
                                    op.as_str(),
                                    "+" | "-"
                                        | "*"
                                        | "/"
                                        | "%"
                                        | "**"
                                        | "~"
                                        | "++"
                                        | "=="
                                        | "!="
                                        | "<"
                                        | "<="
                                        | ">"
                                        | ">="
                                        | "~~"
                                ))
                    }
                    TokenTree::Iden(kw) => matches!(kw.as_str(), "and" | "or" | "else"),
                    _ => false,
                });
                if has_stmt_or_expr_op {
                    return Err(Syntax::error(HINT, &line.span));
                }
            }
        }
    }

    if saw_eq_binding_line && saw_non_field_line {
        return Err(Syntax::error(HINT, span));
    }
    Ok(())
}

/// Lowers the argument of `quote <tree>` into a runtime KikkoScript expression
/// constructing a `TokenTree` value with `$var` / `$(expr)` unquoting,
/// `..$list` / `..$(expr)` splicing (both inline tokens and whole block lines),
/// and `$$` literal `$` escaping.
fn lower_quote_root(arg: &Spanned<TokenTree>, span: &Span) -> Result<Spanned<TokenTree>, Syntax> {
    match &arg.item {
        TokenTree::Block(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            if non_empty.is_empty() {
                return Ok(make_tag_app(
                    "Block",
                    make_quoted_list_literal(Vec::new(), span),
                    span,
                ));
            }
            let block_expr = lower_quote_block_lines(&non_empty, span)?;
            Ok(make_tag_app("Block", block_expr, span))
        }
        TokenTree::Brace(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            if non_empty.is_empty() {
                return Ok(make_tag_app(
                    "Brace",
                    make_quoted_list_literal(Vec::new(), span),
                    span,
                ));
            }
            validate_quote_brace(&non_empty, span)?;
            let brace_expr = lower_quote_block_lines(&non_empty, span)?;
            Ok(make_tag_app("Brace", brace_expr, span))
        }
        TokenTree::Form(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("Form", seq_expr, span))
        }
        TokenTree::FnForm(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("Fn-Form", seq_expr, span))
        }
        TokenTree::Set(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("Set", seq_expr, span))
        }
        TokenTree::List(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("List", seq_expr, span))
        }
        _ => lower_quote_node(arg),
    }
}

fn lower_unquote_target(tok: &Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
    match &tok.item {
        TokenTree::Iden(_) | TokenTree::Form(_) => Ok(tok.clone()),
        other => Err(Syntax::error(
            &format!(
                "Expected identifier or `(expr)` after `$` inside `quote`, found {}",
                other
            ),
            &tok.span,
        )),
    }
}

/// Lowers a sequence of tokens inside a quoted `Form`, `List`, or `Block` line
/// into an expression evaluating to `[TokenTree]`, joining literal chunks and
/// `..$list` splice expressions with `++`.
fn lower_quote_seq(tokens: &[Spanned<TokenTree>], span: &Span) -> Result<Spanned<TokenTree>, Syntax> {
    let mut chunks: Vec<Spanned<TokenTree>> = Vec::new();
    let mut cur_items: Vec<Spanned<TokenTree>> = Vec::new();
    let mut i = 0;

    while i < tokens.len() {
        // List splice: `..$var` or `..$(expr)`
        if matches!(&tokens[i].item, TokenTree::Op(op, _) if op == "..$") {
            let Some(target) = tokens.get(i + 1) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `..$` splice inside `quote`",
                    &tokens[i].span,
                ));
            };
            if !cur_items.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_items), span));
            }
            chunks.push(lower_unquote_target(target)?);
            i += 2;
            continue;
        }
        if matches!(&tokens[i].item, TokenTree::Op(op, _) if op == "..")
            && tokens
                .get(i + 1)
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "$"))
        {
            let Some(target) = tokens.get(i + 2) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `..$` splice inside `quote`",
                    &tokens[i].span,
                ));
            };
            if !cur_items.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_items), span));
            }
            chunks.push(lower_unquote_target(target)?);
            i += 3;
            continue;
        }

        // Literal dollar escape: `$$` emits `Op "$"`
        if matches!(&tokens[i].item, TokenTree::Op(op, _) if op == "$$") {
            let sp = &tokens[i].span;
            cur_items.push(make_tag_app(
                "Op",
                Spanned::new(TokenTree::Lit(Lit::String("$".to_string())), sp.clone()),
                sp,
            ));
            i += 1;
            continue;
        }

        // Single-node unquote: `$var` or `$(expr)`
        if matches!(&tokens[i].item, TokenTree::Op(op, _) if op == "$") {
            let Some(target) = tokens.get(i + 1) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `$` unquote inside `quote`",
                    &tokens[i].span,
                ));
            };
            cur_items.push(lower_unquote_target(target)?);
            i += 2;
            continue;
        }

        cur_items.push(lower_quote_node(&tokens[i])?);
        i += 1;
    }

    if !cur_items.is_empty() || chunks.is_empty() {
        chunks.push(make_quoted_list_literal(cur_items, span));
    }

    if chunks.len() == 1 {
        Ok(chunks.pop().unwrap())
    } else {
        let mut concat = Vec::with_capacity(chunks.len() * 2 - 1);
        for (idx, chunk) in chunks.into_iter().enumerate() {
            if idx > 0 {
                concat.push(Spanned::new(
                    TokenTree::Op("++".to_string(), OpSpacing::Spaced),
                    span.clone(),
                ));
            }
            concat.push(chunk);
        }
        Ok(Spanned::new(TokenTree::Form(concat), span.clone()))
    }
}

fn is_spacing_sensitive_op(op: &str) -> bool {
    matches!(
        op,
        "-" | "+"
            | "."
            | "~"
            | "++"
            | "*"
            | "/"
            | "**"
            | "=="
            | "!="
            | "<"
            | "<="
            | ">"
            | ">="
            | "~~"
            | "|>"
            | "|?>"
    )
}

fn op_variant_tag(op: &str, spacing: OpSpacing) -> &'static str {
    if is_spacing_sensitive_op(op) {
        match spacing {
            OpSpacing::Prefix => "Op-Prefix",
            OpSpacing::Tight => "Op-Tight",
            OpSpacing::Postfix => "Op-Postfix",
            OpSpacing::Spaced | OpSpacing::Synthetic => "Op",
        }
    } else {
        "Op"
    }
}

fn lower_quote_node(node: &Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
    let sp = &node.span;
    match &node.item {
        TokenTree::Iden(s) => Ok(make_tag_app(
            "Iden",
            Spanned::new(TokenTree::Lit(Lit::String(s.clone())), sp.clone()),
            sp,
        )),
        TokenTree::Label(s) => Ok(make_tag_app(
            "Label",
            Spanned::new(TokenTree::Lit(Lit::String(s.clone())), sp.clone()),
            sp,
        )),
        TokenTree::Op(s, spacing) => {
            let rendered = if s == "$$" {
                "$".to_string()
            } else {
                s.clone()
            };
            let tag = op_variant_tag(&rendered, *spacing);
            Ok(make_tag_app(
                tag,
                Spanned::new(TokenTree::Lit(Lit::String(rendered)), sp.clone()),
                sp,
            ))
        }
        TokenTree::Lit(lit) => Ok(make_tag_app(
            "Lit",
            Spanned::new(TokenTree::Lit(lit.clone()), sp.clone()),
            sp,
        )),
        TokenTree::Placeholder(slot) => Ok(make_tag_app(
            "Placeholder",
            Spanned::new(
                TokenTree::Lit(Lit::Integer(slot.map_or(0, i64::from))),
                sp.clone(),
            ),
            sp,
        )),
        TokenTree::Form(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("Form", seq, sp))
        }
        TokenTree::FnForm(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("Fn-Form", seq, sp))
        }
        TokenTree::Set(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("Set", seq, sp))
        }
        TokenTree::List(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("List", seq, sp))
        }
        TokenTree::Block(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            let block_expr = lower_quote_block_lines(&non_empty, sp)?;
            Ok(make_tag_app("Block", block_expr, sp))
        }
        TokenTree::Brace(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            let brace_expr = lower_quote_block_lines(&non_empty, sp)?;
            Ok(make_tag_app("Brace", brace_expr, sp))
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MacroSyntaxKind {
    Default,
    DiscardAll,
    ConditionalBind,
    BlockTerminated,
}

fn macro_syntax_kind(name: &str) -> MacroSyntaxKind {
    let base = name.rsplit('.').next().unwrap_or(name);
    match base {
        "comment" => MacroSyntaxKind::DiscardAll,
        "if-let" | "when-match" => MacroSyntaxKind::ConditionalBind,
        "when-pipe" | "some-pipe" => MacroSyntaxKind::BlockTerminated,
        _ => MacroSyntaxKind::Default,
    }
}

type BlockEndCache = HashMap<(usize, usize, u8), Option<usize>>;

const IE_VALID: u32 = 1 << 0;
const IE_BLK_GT_D: u32 = 1 << 1;
const IE_ARM_BLK_GT_D: u32 = 1 << 2;
const IE_NONBAR_BLK_GT_D: u32 = 1 << 3;
const IE_NO_WITH: u32 = 1 << 4;
const IE_NO_COMMA: u32 = 1 << 5;
const IE_NO_ELSE: u32 = 1 << 6;
const IE_NO_EQ_IF: u32 = 1 << 7;
const IE_POP1_NO_SPECIAL: u32 = 1 << 8;
const IE_POP1_ALLOW_HANDLE: u32 = 1 << 9;
const IE_POP1_TOP_BIND: u32 = 1 << 10;
const IE_POP1_TOP_BIND_HANDLE: u32 = 1 << 11;
const IE_POP1_TENT_DISALLOW_NO_SPECIAL: u32 = 1 << 12;
const IE_POP1_TENT_DISALLOW_ALLOW_HANDLE: u32 = 1 << 13;
const IE_POP1_TENT_DISALLOW_TOP_BIND: u32 = 1 << 14;
const IE_POP1_TENT_DISALLOW_TOP_BIND_HANDLE: u32 = 1 << 15;

#[derive(Clone, Copy)]
struct SkippedDelimPos {
    end: usize,
    last_else: Option<usize>,
    last_comma: Option<usize>,
    last_arrow: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pop1Kind {
    None,
    ReqNone,
    TentDisallow,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TentPopCause {
    None,
    Comma,
    NonBarNonArm,
    Other,
}

#[derive(Clone, Copy)]
struct MacroArgStop {
    comma: bool,
    else_kw: bool,
    where_guard: bool,
}

impl MacroArgStop {
    const NONE: Self = Self {
        comma: false,
        else_kw: false,
        where_guard: false,
    };
    const COMMA: Self = Self {
        comma: true,
        else_kw: false,
        where_guard: false,
    };
    const LINE_HEAD: Self = Self {
        comma: false,
        else_kw: true,
        where_guard: false,
    };
    const COMMA_ELSE: Self = Self {
        comma: true,
        else_kw: true,
        where_guard: false,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConfirmedSecondVerdict {
    Safe,
    Hit,
}

struct CsCommitCtx<'a> {
    cache: &'a mut HashMap<(usize, usize, u8), ConfirmedSecondVerdict>,
    slice_len: usize,
    mode: u8,
}

#[derive(Default)]
struct BlockTermCaches {
    block_end_cache: BlockEndCache,
    /// Length-independent definite early returns: `(arg_start, range_mode) -> (res_end, decided_len)`
    /// valid for every `tokens.len() >= decided_len`.
    definite_end_cache: HashMap<(usize, u8), (usize, usize)>,
    /// Length-independent tentative suffix ranges (`reserve_outer_block == false`):
    /// `(arg_start, range_mode) -> (res, min_len, max_len)` valid for every
    /// `min_len <= tokens.len() <= max_len`.
    tentative_range_cache: HashMap<(usize, u8), (Option<usize>, usize, usize)>,
    grammar_eligible_cache: HashMap<(u64, usize), bool>,
    last_block_cache: HashMap<usize, Option<usize>>,
    handle_with_end: HashMap<usize, SkippedDelimPos>,
    bind_eq_end: HashMap<usize, SkippedDelimPos>,
    clean_none_cache: HashSet<(usize, usize, u8)>,
    single_req_none_cache: HashSet<(usize, usize, u8)>,
    inner_eof_cache: HashMap<(usize, usize, bool), u32>,
    confirmed_second_safe_cache: HashMap<(usize, usize, u8), ConfirmedSecondVerdict>,
    next_core: Vec<usize>,
    next_comma: Vec<usize>,
    next_eq: Vec<usize>,
    next_arrow: Vec<usize>,
    next_else: Vec<usize>,
    prev_comma: Vec<usize>,
    prev_eq: Vec<usize>,
    prev_arrow: Vec<usize>,
    prev_else: Vec<usize>,
    next_non_bar_blk: Vec<usize>,
}

#[derive(Clone, Copy)]
enum RangeCacheRecord {
    Definite {
        entry_start: usize,
        starts_before_eq: bool,
        res_end: usize,
        decided_len: usize,
    },
    Tentative {
        entry_start: usize,
        starts_before_eq: bool,
        res: Option<usize>,
        min_len: usize,
        max_len: usize,
    },
    TentativeExact {
        entry_start: usize,
        starts_before_eq: bool,
        res: Option<usize>,
        min_len: usize,
        max_len: usize,
    },
}

#[derive(Clone, Copy)]
struct PendingCommaPop {
    start: usize,
    t: usize,
    min_len: usize,
}

#[derive(Default)]
struct CommaPopBuf {
    entries: Vec<PendingCommaPop>,
    /// Strictly increasing `(effective_depth, first_entry_idx)` buckets.
    buckets: Vec<(usize, usize)>,
}

impl CommaPopBuf {
    #[inline]
    fn push(&mut self, depth: usize, start: usize, t: usize, min_len: usize) {
        let idx = self.entries.len();
        self.entries.push(PendingCommaPop { start, t, min_len });
        if self.buckets.last().is_none_or(|&(bd, _)| bd < depth) {
            self.buckets.push((depth, idx));
        }
    }

    #[inline]
    fn safe_bar_drop(&mut self, new_depth: usize) {
        while self.buckets.last().is_some_and(|&(bd, _)| bd > new_depth) {
            let (_, start_idx) = self.buckets.pop().unwrap();
            if self
                .buckets
                .last()
                .is_none_or(|&(prev_d, _)| prev_d < new_depth)
            {
                self.buckets.push((new_depth, start_idx));
            }
        }
    }

    #[inline]
    fn flush_at_or_above(
        &mut self,
        depth: usize,
        max_end: usize,
        starts_before_eq: bool,
        out: &mut Vec<RangeCacheRecord>,
    ) {
        while self.buckets.last().is_some_and(|&(bd, _)| bd >= depth) {
            let (_, start_idx) = self.buckets.pop().unwrap();
            for e in self.entries.drain(start_idx..) {
                if max_end >= e.min_len {
                    out.push(RangeCacheRecord::TentativeExact {
                        entry_start: e.start,
                        starts_before_eq,
                        res: Some(e.t + 1),
                        min_len: e.min_len,
                        max_len: max_end,
                    });
                }
            }
        }
    }
}

#[derive(Default)]
struct CommaPopTracker {
    disallow: CommaPopBuf,
    optional: CommaPopBuf,
}

impl CommaPopTracker {
    #[inline]
    fn push(
        &mut self,
        starts_before_eq: bool,
        depth: usize,
        start: usize,
        t: usize,
        min_len: usize,
    ) {
        if starts_before_eq {
            self.disallow.push(depth, start, t, min_len);
        } else {
            self.optional.push(depth, start, t, min_len);
        }
    }

    #[inline]
    fn on_simple_bar_pop_req(
        &mut self,
        pre_depth: usize,
        post_depth: usize,
        k: usize,
        out: &mut Vec<RangeCacheRecord>,
    ) {
        self.optional.flush_at_or_above(pre_depth, k, false, out);
        self.disallow.safe_bar_drop(post_depth);
    }

    #[inline]
    fn flush_optional_all(&mut self, max_end: usize, out: &mut Vec<RangeCacheRecord>) {
        self.optional.flush_at_or_above(0, max_end, false, out);
    }

    #[inline]
    fn flush_at_or_above(
        &mut self,
        depth: usize,
        max_end: usize,
        out: &mut Vec<RangeCacheRecord>,
    ) {
        self.disallow.flush_at_or_above(depth, max_end, true, out);
        self.optional.flush_at_or_above(depth, max_end, false, out);
    }

    #[inline]
    fn flush_all(&mut self, max_end: usize, out: &mut Vec<RangeCacheRecord>) {
        self.flush_at_or_above(0, max_end, out);
    }
}

/// Depth-scoped suffix tracker for `find_block_terminated_end` while the outer
/// owner is tentative (and `confirmed_second.is_some()` when `reserve_outer_block`
/// is set) and `unsat_inner.is_empty()`: records checkpoints `(k, depth)` so
/// suffixes that never mutate below `depth` cache `Safe` (`prev_t + 1`) and
/// suffixes whose first outer-reaching non-bar block closes a `cnt == 1`
/// reserved outer cache `Hit` (`prev_second + 1`).
struct ConfirmedSecondTracker {
    entries: Vec<(usize, bool)>,
    runs: Vec<(usize, usize)>,
    min_touched: usize,
    outer_touched: bool,
}

impl Default for ConfirmedSecondTracker {
    #[inline]
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            runs: Vec::new(),
            min_touched: usize::MAX,
            outer_touched: false,
        }
    }
}

impl ConfirmedSecondTracker {
    #[inline]
    fn touch(&mut self, idx: usize) {
        if idx < self.min_touched {
            self.min_touched = idx;
        }
    }

    #[inline]
    fn touch_outer(&mut self) {
        self.outer_touched = true;
        self.min_touched = 0;
    }

    #[inline]
    fn sync(&mut self) {
        if self.outer_touched {
            self.entries.clear();
            self.runs.clear();
        } else {
            let stable = self.min_touched;
            while self.runs.last().is_some_and(|&(d, _)| d > stable) {
                let (_, start) = self.runs.pop().unwrap();
                self.entries.truncate(start);
            }
        }
        self.min_touched = usize::MAX;
        self.outer_touched = false;
    }

    #[inline]
    fn clamp_depth(&mut self, new_len: usize) {
        self.sync();
        let mut first_start: Option<usize> = None;
        while self.runs.last().is_some_and(|&(d, _)| d > new_len) {
            let (_, start) = self.runs.pop().unwrap();
            first_start = Some(start);
        }
        if let Some(start) = first_start {
            if self.runs.last().is_none_or(|&(d, _)| d < new_len) {
                self.runs.push((new_len, start));
            }
        }
    }

    #[inline]
    fn check_and_record(
        &mut self,
        cache: &HashMap<(usize, usize, u8), ConfirmedSecondVerdict>,
        slice_len: usize,
        key: usize,
        depth: usize,
        mode: u8,
        allow_hit: bool,
    ) -> Option<ConfirmedSecondVerdict> {
        self.sync();
        if let Some(&verdict) = cache.get(&(slice_len, key, mode)) {
            return Some(verdict);
        }
        if self.entries.last().is_none_or(|&(k, _)| k != key) {
            debug_assert!(self.runs.last().is_none_or(|&(d, _)| d <= depth));
            if self.runs.last().is_none_or(|&(d, _)| d < depth) {
                self.runs.push((depth, self.entries.len()));
            }
            self.entries.push((key, allow_hit));
        }
        None
    }

    #[inline]
    fn commit_safe(
        &mut self,
        cache: &mut HashMap<(usize, usize, u8), ConfirmedSecondVerdict>,
        slice_len: usize,
        mode: u8,
    ) {
        self.sync();
        for (key, _) in self.entries.drain(..) {
            cache.insert((slice_len, key, mode), ConfirmedSecondVerdict::Safe);
        }
        self.runs.clear();
    }

    #[inline]
    fn commit_hits(
        &mut self,
        cache: &mut HashMap<(usize, usize, u8), ConfirmedSecondVerdict>,
        slice_len: usize,
        mode: u8,
    ) {
        self.sync();
        for (key, hit_valid) in self.entries.drain(..) {
            if hit_valid {
                cache.insert((slice_len, key, mode), ConfirmedSecondVerdict::Hit);
            }
        }
        self.runs.clear();
    }
}

#[inline]
fn confirmed_second_mode_bits(st: &MacroBlockTermState, opts: BlockTermOpts<'_>) -> u8 {
    u8::from(opts.stop_at_comma)
        | (u8::from(opts.stop_at_else) << 1)
        | (u8::from(opts.cond_blocks.is_some()) << 2)
        | (u8::from(opts.starts_before_eq) << 3)
        | (u8::from(opts.reserve_outer_block) << 4)
        | (u8::from(opts.stop_at_arrow) << 5)
        | (u8::from(st.outer_grammar_reserved) << 6)
        | (u8::from(st.confirmed_second.is_some()) << 7)
}

#[derive(Clone, Copy)]
struct InnerEofQuery {
    req_mask: u32,
    pop1_req_bit: u32,
    pop1_kind: Pop1Kind,
    depth: usize,
    base_d: usize,
}

#[derive(Clone, Copy)]
struct InnerEofCheckpoint {
    key: usize,
    depth: usize,
    pop1_kind: Pop1Kind,
    min_block_depth: usize,
    min_arm_or_bar_block_depth: usize,
    min_nonbar_block_depth: usize,
    min_comma_depth: usize,
    min_else_depth: usize,
    min_eq_depth: usize,
    min_if_depth: usize,
    saw_with: bool,
}

struct InnerEofTracker {
    checkpoints: Vec<InnerEofCheckpoint>,
    pop1_checkpoints: Vec<InnerEofCheckpoint>,
    min_touched_depth: usize,
    pending_min_block_depth: usize,
    pending_pop1_min_block_depth: usize,
    pending_min_arm_or_bar_block_depth: usize,
    pending_min_nonbar_block_depth: usize,
    pending_min_comma_depth: usize,
    pending_min_else_depth: usize,
    pending_min_eq_depth: usize,
    pending_min_if_depth: usize,
    pending_saw_with: bool,
    pending_tent_pop_cause: TentPopCause,
}

impl Default for InnerEofTracker {
    #[inline]
    fn default() -> Self {
        Self {
            checkpoints: Vec::new(),
            pop1_checkpoints: Vec::new(),
            min_touched_depth: usize::MAX,
            pending_min_block_depth: usize::MAX,
            pending_pop1_min_block_depth: usize::MAX,
            pending_min_arm_or_bar_block_depth: usize::MAX,
            pending_min_nonbar_block_depth: usize::MAX,
            pending_min_comma_depth: usize::MAX,
            pending_min_else_depth: usize::MAX,
            pending_min_eq_depth: usize::MAX,
            pending_min_if_depth: usize::MAX,
            pending_saw_with: false,
            pending_tent_pop_cause: TentPopCause::None,
        }
    }
}

impl InnerEofTracker {
    #[inline]
    fn touch(&mut self, depth: usize) {
        if depth < self.min_touched_depth {
            self.min_touched_depth = depth;
        }
    }

    #[inline]
    fn mark_block_at(&mut self, depth: usize) {
        if depth < self.pending_min_block_depth {
            self.pending_min_block_depth = depth;
        }
        if depth < self.pending_pop1_min_block_depth {
            self.pending_pop1_min_block_depth = depth;
        }
    }

    #[inline]
    fn mark_block_at_split(&mut self, base_d: usize, pop1_d: usize) {
        if base_d < self.pending_min_block_depth {
            self.pending_min_block_depth = base_d;
        }
        if pop1_d < self.pending_pop1_min_block_depth {
            self.pending_pop1_min_block_depth = pop1_d;
        }
    }

    #[inline]
    fn mark_arm_or_bar_block_at(&mut self, depth: usize) {
        if depth < self.pending_min_arm_or_bar_block_depth {
            self.pending_min_arm_or_bar_block_depth = depth;
        }
    }

    #[inline]
    fn mark_nonbar_block_at(&mut self, depth: usize) {
        if depth < self.pending_min_nonbar_block_depth {
            self.pending_min_nonbar_block_depth = depth;
        }
    }

    #[inline]
    fn mark_comma_at(&mut self, depth: usize) {
        if depth < self.pending_min_comma_depth {
            self.pending_min_comma_depth = depth;
        }
    }

    #[inline]
    fn mark_else_at(&mut self, depth: usize) {
        if depth < self.pending_min_else_depth {
            self.pending_min_else_depth = depth;
        }
    }

    #[inline]
    fn mark_tent_pop_cause(&mut self, cause: TentPopCause) {
        self.pending_tent_pop_cause = match (self.pending_tent_pop_cause, cause) {
            (TentPopCause::None, c) => c,
            (c, TentPopCause::None) => c,
            (a, b) if a == b => a,
            _ => TentPopCause::Other,
        };
    }

    #[inline]
    fn mark_eq_at(&mut self, depth: usize) {
        if depth < self.pending_min_eq_depth {
            self.pending_min_eq_depth = depth;
        }
    }

    #[inline]
    fn mark_if_at(&mut self, depth: usize) {
        if depth < self.pending_min_if_depth {
            self.pending_min_if_depth = depth;
        }
    }

    #[inline]
    fn mark_with(&mut self) {
        self.pending_saw_with = true;
    }

    #[inline]
    fn sync(&mut self) {
        let stable = core::mem::replace(&mut self.min_touched_depth, usize::MAX);
        let mut blk_d = core::mem::replace(&mut self.pending_min_block_depth, usize::MAX);
        let mut pop1_blk_d = core::mem::replace(&mut self.pending_pop1_min_block_depth, usize::MAX);
        let mut arm_d =
            core::mem::replace(&mut self.pending_min_arm_or_bar_block_depth, usize::MAX);
        let mut nb_d = core::mem::replace(&mut self.pending_min_nonbar_block_depth, usize::MAX);
        let mut comma_d = core::mem::replace(&mut self.pending_min_comma_depth, usize::MAX);
        let mut else_d = core::mem::replace(&mut self.pending_min_else_depth, usize::MAX);
        let mut eq_d = core::mem::replace(&mut self.pending_min_eq_depth, usize::MAX);
        let mut if_d = core::mem::replace(&mut self.pending_min_if_depth, usize::MAX);
        let mut saw_w = core::mem::replace(&mut self.pending_saw_with, false);
        let tent_cause = core::mem::replace(&mut self.pending_tent_pop_cause, TentPopCause::None);

        let (mut p_blk, mut p_arm, mut p_nb, mut p_comma, mut p_else, mut p_eq, mut p_if, mut p_with) =
            (blk_d, arm_d, nb_d, comma_d, else_d, eq_d, if_d, saw_w);
        while self
            .pop1_checkpoints
            .last()
            .is_some_and(|cp| cp.depth > stable)
        {
            let popped = self.pop1_checkpoints.pop().unwrap();
            p_blk = p_blk.min(popped.min_block_depth);
            p_arm = p_arm.min(popped.min_arm_or_bar_block_depth);
            p_nb = p_nb.min(popped.min_nonbar_block_depth);
            p_comma = p_comma.min(popped.min_comma_depth);
            p_else = p_else.min(popped.min_else_depth);
            p_eq = p_eq.min(popped.min_eq_depth);
            p_if = p_if.min(popped.min_if_depth);
            p_with |= popped.saw_with;
        }
        if let Some(top) = self.pop1_checkpoints.last_mut() {
            top.min_block_depth = top.min_block_depth.min(p_blk);
            top.min_arm_or_bar_block_depth = top.min_arm_or_bar_block_depth.min(p_arm);
            top.min_nonbar_block_depth = top.min_nonbar_block_depth.min(p_nb);
            top.min_comma_depth = top.min_comma_depth.min(p_comma);
            top.min_else_depth = top.min_else_depth.min(p_else);
            top.min_eq_depth = top.min_eq_depth.min(p_eq);
            top.min_if_depth = top.min_if_depth.min(p_if);
            top.saw_with |= p_with;
        }

        let mut promoted: Vec<InnerEofCheckpoint> = Vec::new();
        while self.checkpoints.last().is_some_and(|cp| cp.depth > stable) {
            let popped = self.checkpoints.pop().unwrap();
            let promote_ok = popped.depth >= 2
                && popped.depth == stable + 1
                && match popped.pop1_kind {
                    Pop1Kind::ReqNone => true,
                    Pop1Kind::TentDisallow => {
                        matches!(tent_cause, TentPopCause::Comma | TentPopCause::NonBarNonArm)
                    }
                    Pop1Kind::None => false,
                };
            if promote_ok {
                let mut pcp = popped;
                pcp.depth = stable;
                let promo_blk = if pcp.pop1_kind == Pop1Kind::TentDisallow {
                    pop1_blk_d
                } else {
                    blk_d
                };
                pcp.min_block_depth = pcp.min_block_depth.min(promo_blk);
                pcp.min_arm_or_bar_block_depth = pcp.min_arm_or_bar_block_depth.min(arm_d);
                pcp.min_nonbar_block_depth = pcp.min_nonbar_block_depth.min(nb_d);
                pcp.min_comma_depth = pcp.min_comma_depth.min(comma_d);
                pcp.min_else_depth = pcp.min_else_depth.min(else_d);
                pcp.min_eq_depth = pcp.min_eq_depth.min(eq_d);
                pcp.min_if_depth = pcp.min_if_depth.min(if_d);
                pcp.saw_with |= saw_w;
                promoted.push(pcp);
            }
            blk_d = blk_d.min(popped.min_block_depth);
            pop1_blk_d = pop1_blk_d.min(popped.min_block_depth);
            arm_d = arm_d.min(popped.min_arm_or_bar_block_depth);
            nb_d = nb_d.min(popped.min_nonbar_block_depth);
            comma_d = comma_d.min(popped.min_comma_depth);
            else_d = else_d.min(popped.min_else_depth);
            eq_d = eq_d.min(popped.min_eq_depth);
            if_d = if_d.min(popped.min_if_depth);
            saw_w |= popped.saw_with;
        }
        if let Some(top) = self.checkpoints.last_mut() {
            top.min_block_depth = top.min_block_depth.min(blk_d);
            top.min_arm_or_bar_block_depth = top.min_arm_or_bar_block_depth.min(arm_d);
            top.min_nonbar_block_depth = top.min_nonbar_block_depth.min(nb_d);
            top.min_comma_depth = top.min_comma_depth.min(comma_d);
            top.min_else_depth = top.min_else_depth.min(else_d);
            top.min_eq_depth = top.min_eq_depth.min(eq_d);
            top.min_if_depth = top.min_if_depth.min(if_d);
            top.saw_with |= saw_w;
        }
        if !promoted.is_empty() {
            self.pop1_checkpoints.extend(promoted.into_iter().rev());
        }
    }

    #[inline]
    fn check_and_record(
        &mut self,
        cache: &HashMap<(usize, usize, bool), u32>,
        slice_len: usize,
        key: usize,
        has_cond_blocks: bool,
        query: InnerEofQuery,
    ) -> bool {
        let depth = query.depth;
        let base_d = query.base_d;
        self.sync();
        if let Some(&mask) = cache.get(&(slice_len, key, has_cond_blocks)) {
            if (mask & query.req_mask) == query.req_mask {
                if (mask & IE_NO_WITH) == 0 {
                    self.mark_with();
                }
                if (mask & IE_NO_COMMA) == 0 {
                    self.mark_comma_at(base_d);
                }
                if (mask & IE_NO_ELSE) == 0 {
                    self.mark_else_at(base_d);
                }
                if (mask & IE_NO_EQ_IF) == 0 {
                    self.mark_eq_at(depth);
                    self.mark_if_at(depth);
                }
                if (mask & IE_BLK_GT_D) == 0 {
                    self.mark_block_at(base_d);
                }
                if (mask & IE_ARM_BLK_GT_D) == 0 {
                    self.mark_arm_or_bar_block_at(base_d);
                }
                if (mask & IE_NONBAR_BLK_GT_D) == 0 {
                    self.mark_nonbar_block_at(base_d);
                }
                return true;
            }
            if query.pop1_req_bit != 0 && (mask & query.pop1_req_bit) != 0 {
                self.touch(depth - 1);
                self.mark_arm_or_bar_block_at(depth);
                self.mark_else_at(depth - 1);
                self.mark_comma_at(depth - 1);
                match query.pop1_kind {
                    Pop1Kind::TentDisallow => {
                        self.mark_block_at_split(depth - 1, depth);
                        self.mark_nonbar_block_at(depth - 1);
                        self.mark_tent_pop_cause(TentPopCause::NonBarNonArm);
                        if (mask & IE_POP1_TENT_DISALLOW_ALLOW_HANDLE) == 0 {
                            self.mark_with();
                        }
                        if (mask & IE_POP1_TENT_DISALLOW_TOP_BIND) == 0 {
                            self.mark_eq_at(depth - 1);
                            self.mark_if_at(depth - 1);
                        } else {
                            self.mark_eq_at(depth);
                            self.mark_if_at(depth);
                        }
                    }
                    Pop1Kind::ReqNone | Pop1Kind::None => {
                        self.mark_block_at(depth);
                        self.mark_nonbar_block_at(depth);
                        if (mask & IE_POP1_ALLOW_HANDLE) == 0 {
                            self.mark_with();
                        }
                        if (mask & IE_POP1_TOP_BIND) == 0 {
                            self.mark_eq_at(depth - 1);
                            self.mark_if_at(depth - 1);
                        } else {
                            self.mark_eq_at(depth);
                            self.mark_if_at(depth);
                        }
                    }
                }
                return true;
            }
        }
        if self.checkpoints.last().is_none_or(|cp| cp.key != key) {
            self.checkpoints.push(InnerEofCheckpoint {
                key,
                depth,
                pop1_kind: query.pop1_kind,
                min_block_depth: usize::MAX,
                min_arm_or_bar_block_depth: usize::MAX,
                min_nonbar_block_depth: usize::MAX,
                min_comma_depth: usize::MAX,
                min_else_depth: usize::MAX,
                min_eq_depth: usize::MAX,
                min_if_depth: usize::MAX,
                saw_with: false,
            });
        }
        false
    }

    #[inline]
    fn commit(
        &mut self,
        cache: &mut HashMap<(usize, usize, bool), u32>,
        slice_len: usize,
        has_cond_blocks: bool,
    ) {
        self.sync();
        let mut acc_blk = usize::MAX;
        let mut acc_arm = usize::MAX;
        let mut acc_nb = usize::MAX;
        let mut acc_comma = usize::MAX;
        let mut acc_else = usize::MAX;
        let mut acc_eq = usize::MAX;
        let mut acc_if = usize::MAX;
        let mut acc_with = false;
        for cp in self.checkpoints.drain(..).rev() {
            acc_blk = acc_blk.min(cp.min_block_depth);
            acc_arm = acc_arm.min(cp.min_arm_or_bar_block_depth);
            acc_nb = acc_nb.min(cp.min_nonbar_block_depth);
            acc_comma = acc_comma.min(cp.min_comma_depth);
            acc_else = acc_else.min(cp.min_else_depth);
            acc_eq = acc_eq.min(cp.min_eq_depth);
            acc_if = acc_if.min(cp.min_if_depth);
            acc_with |= cp.saw_with;
            let mut bits = IE_VALID;
            if acc_blk > cp.depth {
                bits |= IE_BLK_GT_D;
            }
            if acc_arm > cp.depth {
                bits |= IE_ARM_BLK_GT_D;
            }
            if acc_nb > cp.depth {
                bits |= IE_NONBAR_BLK_GT_D;
            }
            if !acc_with {
                bits |= IE_NO_WITH;
            }
            if acc_comma > cp.depth {
                bits |= IE_NO_COMMA;
            }
            if acc_else > cp.depth {
                bits |= IE_NO_ELSE;
            }
            if acc_eq > cp.depth && acc_if > cp.depth {
                bits |= IE_NO_EQ_IF;
            }
            *cache.entry((slice_len, cp.key, has_cond_blocks)).or_insert(0) |= bits;
        }
        let mut p_blk = usize::MAX;
        let mut p_eq = usize::MAX;
        let mut p_if = usize::MAX;
        let mut p_with = false;
        for cp in self.pop1_checkpoints.drain(..).rev() {
            p_blk = p_blk.min(cp.min_block_depth);
            p_eq = p_eq.min(cp.min_eq_depth);
            p_if = p_if.min(cp.min_if_depth);
            p_with |= cp.saw_with;
            if p_blk > cp.depth {
                let bits = match cp.pop1_kind {
                    Pop1Kind::ReqNone => {
                        let mut b = IE_POP1_NO_SPECIAL;
                        if !p_with {
                            b |= IE_POP1_ALLOW_HANDLE;
                        }
                        if p_eq > cp.depth && p_if > cp.depth {
                            b |= IE_POP1_TOP_BIND;
                            if !p_with {
                                b |= IE_POP1_TOP_BIND_HANDLE;
                            }
                        }
                        b
                    }
                    Pop1Kind::TentDisallow => {
                        let mut b = IE_POP1_TENT_DISALLOW_NO_SPECIAL;
                        if !p_with {
                            b |= IE_POP1_TENT_DISALLOW_ALLOW_HANDLE;
                        }
                        if p_eq > cp.depth && p_if > cp.depth {
                            b |= IE_POP1_TENT_DISALLOW_TOP_BIND;
                            if !p_with {
                                b |= IE_POP1_TENT_DISALLOW_TOP_BIND_HANDLE;
                            }
                        }
                        b
                    }
                    Pop1Kind::None => 0,
                };
                if bits != 0 {
                    *cache.entry((slice_len, cp.key, has_cond_blocks)).or_insert(0) |= bits;
                }
            }
        }
    }
}

#[inline]
fn is_block_term_interesting(tok: &TokenTree) -> bool {
    match tok {
        TokenTree::Block(_) => true,
        TokenTree::Op(op, _) => matches!(op.as_str(), "," | "=" | "->"),
        TokenTree::Iden(s) => matches!(
            s.as_str(),
            "else"
                | "handle"
                | "restart"
                | "with"
                | "if-let"
                | "when-match"
                | "if"
                | "match"
                | "when-pipe"
                | "some-pipe"
                | "cond"
                | "grammar"
                | "actions"
                | "handler"
                | "on-effect"
                | "on-raise"
                | "on-warn"
                | "on-restart"
                | "module"
        ),
        _ => false,
    }
}

#[derive(Clone, Copy, Default)]
struct SkippedJumpDelims {
    comma: Option<usize>,
    eq: Option<usize>,
    arrow: Option<usize>,
    else_pos: Option<usize>,
}

impl BlockTermCaches {
    #[inline]
    fn ensure_next_interesting(&mut self, tokens: &[Spanned<TokenTree>]) {
        if self.next_core.len() > tokens.len() {
            return;
        }
        let len = tokens.len();
        self.next_core.resize(len + 1, len);
        self.next_comma.resize(len + 1, len);
        self.next_eq.resize(len + 1, len);
        self.next_arrow.resize(len + 1, len);
        self.next_else.resize(len + 1, len);
        self.prev_comma.resize(len + 1, usize::MAX);
        self.prev_eq.resize(len + 1, usize::MAX);
        self.prev_arrow.resize(len + 1, usize::MAX);
        self.prev_else.resize(len + 1, usize::MAX);
        self.next_non_bar_blk.resize(len + 1, len);
        let mut cur_core = len;
        let mut cur_comma = len;
        let mut cur_eq = len;
        let mut cur_arrow = len;
        let mut cur_else = len;
        let mut cur_non_bar_blk = len;
        self.next_core[len] = len;
        self.next_comma[len] = len;
        self.next_eq[len] = len;
        self.next_arrow[len] = len;
        self.next_else[len] = len;
        self.next_non_bar_blk[len] = len;
        for idx in (0..len).rev() {
            let item = &tokens[idx].item;
            if !(matches!(item, TokenTree::Block(_)) && macro_block_starts_with_bar(item)) {
                cur_non_bar_blk = idx;
            }
            if is_block_term_interesting(item) {
                match item {
                    TokenTree::Op(op, _) if op == "," => cur_comma = idx,
                    TokenTree::Op(op, _) if op == "=" => cur_eq = idx,
                    TokenTree::Op(op, _) if op == "->" => cur_arrow = idx,
                    TokenTree::Iden(s) if s == "else" => cur_else = idx,
                    _ => cur_core = idx,
                }
            }
            self.next_core[idx] = cur_core;
            self.next_comma[idx] = cur_comma;
            self.next_eq[idx] = cur_eq;
            self.next_arrow[idx] = cur_arrow;
            self.next_else[idx] = cur_else;
            self.next_non_bar_blk[idx] = cur_non_bar_blk;
        }
        let mut last_c = usize::MAX;
        let mut last_e = usize::MAX;
        let mut last_a = usize::MAX;
        let mut last_el = usize::MAX;
        for (idx, tok) in tokens.iter().enumerate() {
            self.prev_comma[idx] = last_c;
            self.prev_eq[idx] = last_e;
            self.prev_arrow[idx] = last_a;
            self.prev_else[idx] = last_el;
            match &tok.item {
                TokenTree::Op(op, _) if op == "," => last_c = idx,
                TokenTree::Op(op, _) if op == "=" => last_e = idx,
                TokenTree::Op(op, _) if op == "->" => last_a = idx,
                TokenTree::Iden(s)
                    if s == "else"
                        && !(idx > 0
                            && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".")) =>
                {
                    last_el = idx;
                }
                _ => {}
            }
        }
        self.prev_comma[len] = last_c;
        self.prev_eq[len] = last_e;
        self.prev_arrow[len] = last_a;
        self.prev_else[len] = last_el;
    }

    #[inline]
    fn next_skip_idx(
        &self,
        k: usize,
        len: usize,
        skip_flags: (bool, bool, bool, bool),
    ) -> (usize, SkippedJumpDelims) {
        let (skip_comma, skip_eq, skip_arrow, skip_else) = skip_flags;
        let mut next_k = self.next_core[k];
        if !skip_comma {
            next_k = next_k.min(self.next_comma[k]);
        }
        if !skip_eq {
            next_k = next_k.min(self.next_eq[k]);
        }
        if !skip_arrow {
            next_k = next_k.min(self.next_arrow[k]);
        }
        if !skip_else {
            next_k = next_k.min(self.next_else[k]);
        }
        next_k = next_k.min(len);
        if next_k <= k {
            return (next_k, SkippedJumpDelims::default());
        }
        let comma = if skip_comma {
            let p = self.prev_comma[next_k];
            (p != usize::MAX && p >= k).then_some(p)
        } else {
            None
        };
        let eq = if skip_eq {
            let p = self.prev_eq[next_k];
            (p != usize::MAX && p >= k).then_some(p)
        } else {
            None
        };
        let arrow = if skip_arrow {
            let p = self.prev_arrow[next_k];
            (p != usize::MAX && p >= k).then_some(p)
        } else {
            None
        };
        let else_pos = if skip_else {
            let p = self.prev_else[next_k];
            (p != usize::MAX && p >= k).then_some(p)
        } else {
            None
        };
        (
            next_k,
            SkippedJumpDelims {
                comma,
                eq,
                arrow,
                else_pos,
            },
        )
    }

    #[inline]
    fn record_definite_end(
        &mut self,
        arg_start: usize,
        mode_bits: u8,
        res_end: usize,
        decided_len: usize,
    ) {
        self.definite_end_cache
            .entry((arg_start, mode_bits))
            .and_modify(|e| {
                if e.0 == res_end && decided_len < e.1 {
                    e.1 = decided_len;
                }
            })
            .or_insert((res_end, decided_len));
    }

    #[inline]
    fn record_tentative_range(
        &mut self,
        arg_start: usize,
        mode_bits: u8,
        res: Option<usize>,
        min_len: usize,
        max_len: usize,
    ) {
        if min_len > max_len {
            return;
        }
        self.tentative_range_cache
            .entry((arg_start, mode_bits))
            .and_modify(|e| {
                if e.0 == res {
                    e.1 = e.1.min(min_len);
                    e.2 = e.2.max(max_len);
                }
            })
            .or_insert((res, min_len, max_len));
    }

    #[inline]
    fn flush_range_records(
        &mut self,
        opts: BlockTermOpts<'_>,
        st: &MacroBlockTermState,
        slice_len: usize,
    ) {
        let actions_overflow = st.max_actions_read_len > slice_len;
        for &rec in &st.range_records {
            match rec {
                RangeCacheRecord::Definite {
                    entry_start,
                    starts_before_eq,
                    res_end,
                    decided_len,
                } => {
                    let mode = block_term_range_mode_bits_raw(
                        starts_before_eq,
                        opts.stop_at_comma,
                        opts.stop_at_else,
                        opts.stop_at_arrow,
                        false,
                        opts.cond_blocks.is_some(),
                    );
                    self.record_definite_end(entry_start, mode, res_end, decided_len);
                }
                RangeCacheRecord::Tentative {
                    entry_start,
                    starts_before_eq,
                    res,
                    min_len,
                    max_len,
                } => {
                    let mode = block_term_range_mode_bits_raw(
                        starts_before_eq,
                        opts.stop_at_comma,
                        opts.stop_at_else,
                        opts.stop_at_arrow,
                        false,
                        opts.cond_blocks.is_some(),
                    );
                    let eff_max = if starts_before_eq && res.is_some() && !actions_overflow {
                        self.next_non_bar_blk
                            .get(max_len)
                            .copied()
                            .unwrap_or(max_len)
                            .min(slice_len)
                            .max(max_len)
                    } else {
                        max_len
                    };
                    self.record_tentative_range(entry_start, mode, res, min_len, eff_max);
                }
                RangeCacheRecord::TentativeExact {
                    entry_start,
                    starts_before_eq,
                    res,
                    min_len,
                    max_len,
                } => {
                    let mode = block_term_range_mode_bits_raw(
                        starts_before_eq,
                        opts.stop_at_comma,
                        opts.stop_at_else,
                        opts.stop_at_arrow,
                        false,
                        opts.cond_blocks.is_some(),
                    );
                    self.record_tentative_range(entry_start, mode, res, min_len, max_len);
                }
            }
        }
    }

    #[inline]
    fn last_block_idx(&mut self, tokens: &[Spanned<TokenTree>]) -> Option<usize> {
        *self.last_block_cache.entry(tokens.len()).or_insert_with(|| {
            tokens
                .iter()
                .rposition(|t| matches!(t.item, TokenTree::Block(_)))
        })
    }
}

#[derive(Default)]
struct InlineExpandCaches {
    term_caches: BlockTermCaches,
    match_owner_cache: crate::compiler::parse::OwnerBlockCache,
}

struct InlineExpandState<'a> {
    out: &'a mut TokenTrees,
    line_span: &'a Span,
    depth: usize,
    caches: Option<Box<InlineExpandCaches>>,
    last_block_idx: Option<Option<usize>>,
    default_if_cond_stop: Option<(usize, Option<usize>)>,
    cond_blocks: &'a [bool],
}

#[inline(never)]
fn get_inline_caches(slot: &mut Option<Box<InlineExpandCaches>>) -> &mut InlineExpandCaches {
    slot.get_or_insert_with(|| Box::new(InlineExpandCaches::default()))
}

impl InlineExpandState<'_> {
    #[inline]
    fn last_block_idx(&mut self, lowered: &TokenTrees) -> Option<usize> {
        *self.last_block_idx.get_or_insert_with(|| {
            lowered
                .iter()
                .rposition(|t| matches!(t.item, TokenTree::Block(_)))
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BarBodyKind {
    /// Body block must not begin with `|` (`if`, `if-let`, `when-match`, `module`, `grammar`, `actions`).
    Disallow,
    /// Body block must begin with `|` (`match`, `with`, `handler`, `cond`, `on-*`).
    Require,
    /// Body block may begin with `|` or a plain expression (`when-pipe`, `some-pipe`).
    Optional,
}

#[inline]
fn bar_body_accepts(bar_kind: BarBodyKind, is_bar: bool) -> bool {
    match bar_kind {
        BarBodyKind::Disallow => !is_bar,
        BarBodyKind::Require => is_bar,
        BarBodyKind::Optional => true,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TentativeOrigin {
    Cond,
    Grammar,
    UpgradedFirst,
    UpgradedMulti,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MacroInnerOwner {
    HandleBeforeWith(usize),
    BindBeforeEq {
        bind_start: usize,
        kw_pos: usize,
        saved_unmatched_with: usize,
    },
    ExpectDo {
        min_expr_start: Option<usize>,
        bind_start: Option<usize>,
        bar_kind: BarBodyKind,
        tentative: Option<(usize, usize)>,
        tentative_origin: TentativeOrigin,
        had_stop_before_tent: bool,
        comma_sealed: Option<(usize, usize, usize)>,
        ever_comma_sealed: Option<usize>,
        grammar_inplace_gb: Option<usize>,
        push_k: usize,
        ever_special: bool,
    },
}

impl MacroInnerOwner {
    #[inline]
    fn is_non_bar(self) -> bool {
        matches!(
            self,
            MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                ..
            }
        )
    }

    #[inline]
    fn is_bar_owner(self) -> bool {
        matches!(
            self,
            MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
                ..
            }
        )
    }
}

#[inline]
fn macro_block_is_eligible_grammar_body_cached(
    tokens: &[Spanned<TokenTree>],
    blk_idx: usize,
    cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> bool {
    if let Some(c) = cache {
        *c.entry((0, blk_idx))
            .or_insert_with(|| macro_block_is_eligible_grammar_body(&tokens[blk_idx].item))
    } else {
        macro_block_is_eligible_grammar_body(&tokens[blk_idx].item)
    }
}

fn macro_block_is_eligible_grammar_body(tree: &TokenTree) -> bool {
    let TokenTree::Block(lines) = tree else {
        return false;
    };
    let mut any_non_empty = false;
    let mut all_have_arrow = true;
    for line in lines {
        if line.item.is_empty() {
            continue;
        }
        if all_have_arrow && matches!(&line.item[0].item, TokenTree::Op(op, _) if op == "|") {
            return false;
        }
        any_non_empty = true;
        let mut line_has_arrow = false;
        for (idx, tok) in line.item.iter().enumerate() {
            match &tok.item {
                TokenTree::Op(op, _) if op == "->" => line_has_arrow = true,
                TokenTree::Iden(kw)
                    if kw == "else"
                        && !(idx > 0
                            && matches!(&line.item[idx - 1].item, TokenTree::Op(op, _) if op == "."))
                        && !line.item.get(idx + 1).is_some_and(|n| {
                            matches!(&n.item, TokenTree::Op(op, _) if op == "=" || op == "::")
                        }) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        if !line_has_arrow {
            all_have_arrow = false;
        }
    }
    !(any_non_empty && all_have_arrow)
}

fn macro_block_can_be_match_arms(tree: &TokenTree) -> bool {
    crate::compiler::parse::block_can_be_match_arms(tree)
}

/// Single-pass O(N) owner-stack resolver identifying indices `i` in `tokens`
/// where `tokens[i]` is a contextual `cond` keyword whose immediately following
/// `|`-led `TokenTree::Block` belongs to `cond do ... end` (first vec) and
/// indices `b` where `tokens[b]` is a `match` / `handle` / `restart` /
/// `handler` / `on-*` arm block (second vec).
fn find_cond_and_arm_block_indices(
    tokens: &[Spanned<TokenTree>],
    ctx: InlineExpandCtx,
) -> (Vec<bool>, Vec<bool>) {
    let has_block = tokens.iter().any(|t| matches!(t.item, TokenTree::Block(_)));
    if !has_block
        || !tokens.iter().any(|t| {
            matches!(
                &t.item,
                TokenTree::Iden(s)
                    if matches!(
                        s.as_str(),
                        "cond"
                            | "match"
                            | "handle"
                            | "restart"
                            | "handler"
                            | "on-effect"
                            | "on-raise"
                            | "on-warn"
                            | "on-restart"
                    )
            )
        })
    {
        return (Vec::new(), Vec::new());
    }
    let mut view = ExpandTokenTreeView { tokens, ctx };
    let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
    let mut grammar_cache: HashMap<(u64, usize), bool> = HashMap::new();
    let out = crate::compiler::parse::resolve_cond_and_grammar_exact(
        &mut view,
        crate::compiler::parse::ResolveCondOpts {
            slice_id: 0,
            hard_comma: ctx.hard_comma,
            check_cond_bind_prev: ctx.hard_comma,
            in_arm_block: ctx.in_arm_block,
        },
        &mut owner_cache,
        &mut grammar_cache,
    );
    let mut flags = if out.cond_forms.is_empty() {
        Vec::new()
    } else {
        vec![false; tokens.len()]
    };
    for (cond_idx, _) in out.cond_forms {
        flags[cond_idx] = true;
    }
    let mut arm_flags = if out.arm_blocks.is_empty() {
        Vec::new()
    } else {
        vec![false; tokens.len()]
    };
    for blk_idx in out.arm_blocks {
        arm_flags[blk_idx] = true;
    }
    (flags, arm_flags)
}

fn find_cond_block_indices(tokens: &[Spanned<TokenTree>], ctx: InlineExpandCtx) -> Vec<bool> {
    if !tokens
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
    {
        return Vec::new();
    }
    let mut view = ExpandTokenTreeView { tokens, ctx };
    let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
    let mut grammar_cache: HashMap<(u64, usize), bool> = HashMap::new();
    let out = crate::compiler::parse::resolve_cond_and_grammar_exact(
        &mut view,
        crate::compiler::parse::ResolveCondOpts {
            slice_id: 0,
            hard_comma: ctx.hard_comma,
            check_cond_bind_prev: ctx.hard_comma,
            in_arm_block: ctx.in_arm_block,
        },
        &mut owner_cache,
        &mut grammar_cache,
    );
    let mut flags = vec![false; tokens.len()];
    for (cond_idx, _) in out.cond_forms {
        flags[cond_idx] = true;
    }
    flags
}

fn macro_block_starts_with_bar(tree: &TokenTree) -> bool {
    matches!(
        tree,
        TokenTree::Block(lines)
            if lines
                .iter()
                .find_map(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
    )
}

#[inline]
fn is_block_prefix_at(tokens: &[Spanned<TokenTree>], idx: usize) -> bool {
    match tokens.get(idx).map(|t| &t.item) {
        Some(TokenTree::Op(_, _)) => true,
        Some(tok @ TokenTree::Iden(_)) => {
            let prev_is_dot =
                idx > 0 && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
            !prev_is_dot && is_block_prefix_tok(tok)
        }
        _ => false,
    }
}

fn is_block_prefix_tok(tok: &TokenTree) -> bool {
    matches!(tok, TokenTree::Op(_, _))
        || matches!(
            tok,
            TokenTree::Iden(s)
                if matches!(
                    s.as_str(),
                    "and"
                        | "or"
                        | "mod"
                        | "rem"
                        | "quote"
                        | "comment"
                        | "defer"
                        | "raise"
                        | "warn"
                        | "where"
                )
        )
}

#[derive(Clone, Copy)]
struct BlockTermOpts<'a> {
    starts_before_eq: bool,
    stop_at_comma: bool,
    stop_at_else: bool,
    stop_at_arrow: bool,
    reserve_outer_block: bool,
    cond_blocks: Option<&'a [bool]>,
}

#[inline]
fn block_end_opts_bits(
    starts_before_eq: bool,
    stop_at_comma: bool,
    stop_at_else: bool,
    stop_at_arrow: bool,
    reserve_outer_block: bool,
) -> u8 {
    u8::from(starts_before_eq)
        | (u8::from(stop_at_comma) << 1)
        | (u8::from(stop_at_else) << 2)
        | (u8::from(stop_at_arrow) << 3)
        | (u8::from(reserve_outer_block) << 4)
}

#[inline]
fn block_term_range_mode_bits_raw(
    starts_before_eq: bool,
    stop_at_comma: bool,
    stop_at_else: bool,
    stop_at_arrow: bool,
    reserve_outer_block: bool,
    has_cond_blocks: bool,
) -> u8 {
    block_end_opts_bits(
        starts_before_eq,
        stop_at_comma,
        stop_at_else,
        stop_at_arrow,
        reserve_outer_block,
    ) | (u8::from(has_cond_blocks) << 5)
}

#[inline]
fn block_term_range_mode_bits(opts: BlockTermOpts<'_>) -> u8 {
    block_term_range_mode_bits_raw(
        opts.starts_before_eq,
        opts.stop_at_comma,
        opts.stop_at_else,
        opts.stop_at_arrow,
        opts.reserve_outer_block,
        opts.cond_blocks.is_some(),
    )
}

#[inline]
fn block_end_cache_key(slice_len: usize, arg_start: usize, opts: BlockTermOpts<'_>) -> (usize, usize, u8) {
    (
        slice_len,
        arg_start,
        block_end_opts_bits(
            opts.starts_before_eq,
            opts.stop_at_comma,
            opts.stop_at_else,
            opts.stop_at_arrow,
            opts.reserve_outer_block,
        ),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TentativeCacheProp {
    None,
    All,
    ReservedOnly,
}

#[derive(Clone, Copy)]
struct EofStopInfo {
    last_tent_stop: Option<usize>,
    last_hard_stop: Option<usize>,
    has_block_after_stop: bool,
    saw_unmatched_with: bool,
}

#[inline]
fn clean_none_mode_bits(st: &MacroBlockTermState, opts: BlockTermOpts<'_>) -> u8 {
    let bar_bits = match st.outer_bar {
        BarBodyKind::Disallow => 0u8,
        BarBodyKind::Require => 1u8,
        BarBodyKind::Optional => 2u8,
    };
    bar_bits
        | (u8::from(st.waiting_eq) << 2)
        | (u8::from(opts.stop_at_comma) << 3)
        | (u8::from(opts.stop_at_else) << 4)
        | (u8::from(opts.reserve_outer_block) << 5)
        | (u8::from(opts.cond_blocks.is_some()) << 6)
        | (u8::from(opts.stop_at_arrow) << 7)
}

fn propagate_block_end_cache(
    caches: Option<&mut BlockTermCaches>,
    key: (usize, usize, u8),
    opts: BlockTermOpts<'_>,
    result: Option<usize>,
    st: &MacroBlockTermState,
    prop: TentativeCacheProp,
    eof_stop_info: Option<EofStopInfo>,
) {
    let Some(caches) = caches else {
        return;
    };
    let slice_len = key.0;
    caches.flush_range_records(opts, st, slice_len);
    caches.block_end_cache.insert(key, result);
    let inner = &st.inner;
    let is_eof = eof_stop_info.is_some();
    let (last_tent_stop, last_hard_stop, has_block_after_stop, saw_unmatched_with) = eof_stop_info
        .map_or((None, None, false, false), |info| {
            (
                info.last_tent_stop,
                info.last_hard_stop,
                info.has_block_after_stop,
                info.saw_unmatched_with,
            )
        });
    if is_eof
        && !opts.reserve_outer_block
        && st.handle_before_with_count == 0
        && !saw_unmatched_with
        && !st.outer_inplace_tentative
        && st.outer_grammar_confirmed_steps == 0
        && !st.outer_ever_special
        && st.outer_comma_sealed.is_none()
    {
        if let Some((t, 1)) = st.outer_tentative {
            let min_len = (t + 1).max(st.max_actions_read_len);
            if result == Some(t + 1) && min_len <= slice_len {
                caches.record_tentative_range(
                    key.1,
                    block_term_range_mode_bits(opts),
                    Some(t + 1),
                    min_len,
                    slice_len,
                );
            }
        }
    }
    let has_hard_stop_opt = opts.stop_at_comma || opts.stop_at_else || opts.stop_at_arrow;
    if (prop != TentativeCacheProp::None || is_eof) && !st.outer_inplace_tentative {
        let mut max_gram_gb_below = st.outer_grammar_inplace_gb;
        let mut max_gram_bypass_below = match (
            st.outer_grammar_inplace_gb,
            st.outer_grammar_bypass_gb,
        ) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        for (idx, owner) in inner.iter().enumerate() {
            let gram_below = max_gram_gb_below;
            let gram_bypass_below = max_gram_bypass_below;
            if let MacroInnerOwner::ExpectDo {
                grammar_inplace_gb: Some(gb),
                ..
            } = *owner
            {
                max_gram_gb_below = Some(max_gram_gb_below.map_or(gb, |p| p.max(gb)));
                max_gram_bypass_below = Some(max_gram_bypass_below.map_or(gb, |p| p.max(gb)));
            }
            if let Some(gb) = st.inner_grammar_bypass_gb[idx] {
                max_gram_bypass_below = Some(max_gram_bypass_below.map_or(gb, |p| p.max(gb)));
            }
            if st.inplace_tentative_inner.range(..idx).next().is_some() {
                break;
            }
            if matches!(owner, MacroInnerOwner::HandleBeforeWith(_)) {
                if is_eof && !saw_unmatched_with {
                    continue;
                }
                break;
            }
            let entry = match *owner {
                MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bind_start: None,
                    bar_kind: BarBodyKind::Optional,
                    tentative: Some((t, cnt)),
                    tentative_origin,
                    had_stop_before_tent,
                    ever_comma_sealed,
                    push_k,
                    ever_special,
                    ..
                } => Some((
                    s,
                    false,
                    t,
                    cnt,
                    tentative_origin,
                    had_stop_before_tent,
                    ever_comma_sealed,
                    push_k,
                    ever_special,
                )),
                MacroInnerOwner::ExpectDo {
                    bind_start: Some(bs),
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((t, cnt)),
                    tentative_origin,
                    had_stop_before_tent,
                    ever_comma_sealed,
                    push_k,
                    ever_special,
                    ..
                } => Some((
                    bs,
                    true,
                    t,
                    cnt,
                    tentative_origin,
                    had_stop_before_tent,
                    ever_comma_sealed,
                    push_k,
                    ever_special,
                )),
                _ => None,
            };
            let Some((
                entry_start,
                starts_before_eq,
                t,
                cnt,
                origin,
                had_stop_before_tent,
                ever_comma_sealed,
                push_k,
                ever_special,
            )) = entry
            else {
                continue;
            };
            if has_hard_stop_opt && had_stop_before_tent {
                continue;
            }
            let stop_after_entry = is_eof && last_tent_stop.is_some_and(|d| d >= entry_start);
            let safe_past_stop = !stop_after_entry
                || (last_tent_stop.is_some_and(|d| t < d)
                    && !has_block_after_stop
                    && (!has_hard_stop_opt || !had_stop_before_tent));
            let safe_grammar_reserved_none = is_eof
                && opts.reserve_outer_block
                && !opts.stop_at_else
                && !opts.stop_at_arrow
                && origin == TentativeOrigin::Grammar
                && !had_stop_before_tent
                && last_tent_stop.is_some_and(|d| t < d);
            if !safe_past_stop && !safe_grammar_reserved_none {
                continue;
            }
            if st.outer_grammar_confirmed_steps == 0
                && safe_past_stop
                && (prop == TentativeCacheProp::All || (is_eof && prop == TentativeCacheProp::None))
            {
                caches.block_end_cache.insert(
                    (
                        slice_len,
                        entry_start,
                        block_end_opts_bits(
                            starts_before_eq,
                            opts.stop_at_comma,
                            opts.stop_at_else,
                            opts.stop_at_arrow,
                            false,
                        ),
                    ),
                    Some(t + 1),
                );
                let comma_seal_safe = opts.stop_at_comma
                    || ever_comma_sealed
                        .is_none_or(|ck| st.last_tent_nonbar_k.is_none_or(|bk| bk <= ck));
                let min_len = (t + 1).max(st.max_actions_read_len);
                if is_eof
                    && min_len <= slice_len
                    && cnt == 1
                    && comma_seal_safe
                    && !ever_special
                    && !had_stop_before_tent
                    && origin != TentativeOrigin::UpgradedMulti
                    && st.handle_before_with_count == 0
                    && st.last_unmatched_with_k.is_none_or(|wk| wk < push_k)
                {
                    let range_mode = block_term_range_mode_bits_raw(
                        starts_before_eq,
                        opts.stop_at_comma,
                        opts.stop_at_else,
                        opts.stop_at_arrow,
                        false,
                        opts.cond_blocks.is_some(),
                    );
                    caches.record_tentative_range(
                        entry_start,
                        range_mode,
                        Some(t + 1),
                        min_len,
                        slice_len,
                    );
                }
            }
            if opts.reserve_outer_block {
                let ancestor_stole_grammar = gram_below.is_some_and(|gb| gb > t);
                let any_gram_bypassed = gram_bypass_below.is_some_and(|gb| gb > t);
                let gram_steps_ok = if st.outer_grammar_confirmed_steps == 0 {
                    any_gram_bypassed
                } else {
                    ancestor_stole_grammar
                        && (st.outer_grammar_confirmed_steps == 1 || st.unsat_inner.is_empty())
                        && st.tentative_require_inner.is_empty()
                        && st.comma_sealed_inner.is_empty()
                };
                match origin {
                    TentativeOrigin::Cond | TentativeOrigin::UpgradedFirst
                        if st.outer_grammar_confirmed_steps == 0 && safe_past_stop =>
                    {
                        caches.block_end_cache.insert(
                            (
                                slice_len,
                                entry_start,
                                block_end_opts_bits(
                                    starts_before_eq,
                                    opts.stop_at_comma,
                                    opts.stop_at_else,
                                    opts.stop_at_arrow,
                                    true,
                                ),
                            ),
                            Some(t + 1),
                        );
                    }
                    TentativeOrigin::Grammar
                        if st.outer_grammar_confirmed_steps == 0
                            && !any_gram_bypassed
                            && !st.last_non_bar_block_k.is_some_and(|bk| bk > t)
                            && (starts_before_eq
                                || !st.last_any_block_k.is_some_and(|bk| bk > t)) =>
                    {
                        if (safe_past_stop
                            && (!stop_after_entry || (!opts.stop_at_else && !opts.stop_at_arrow)))
                            || safe_grammar_reserved_none
                        {
                            caches.block_end_cache.insert(
                                (
                                    slice_len,
                                    entry_start,
                                    block_end_opts_bits(
                                        starts_before_eq,
                                        opts.stop_at_comma,
                                        opts.stop_at_else,
                                        opts.stop_at_arrow,
                                        true,
                                    ),
                                ),
                                None,
                            );
                        }
                    }
                    TentativeOrigin::Grammar
                        if gram_steps_ok
                            && is_eof
                            && !stop_after_entry
                            && ever_comma_sealed.is_none()
                            && !ever_special
                            && st.handle_before_with_count == 0
                            && st.last_unmatched_with_k.is_none_or(|wk| wk < push_k) =>
                    {
                        let cached_res = if st.outer_grammar_confirmed_steps >= 2 {
                            result
                        } else {
                            Some(t + 1)
                        };
                        caches.block_end_cache.insert(
                            (
                                slice_len,
                                entry_start,
                                block_end_opts_bits(
                                    starts_before_eq,
                                    opts.stop_at_comma,
                                    opts.stop_at_else,
                                    opts.stop_at_arrow,
                                    true,
                                ),
                            ),
                            cached_res,
                        );
                    }
                    TentativeOrigin::Cond
                    | TentativeOrigin::Grammar
                    | TentativeOrigin::UpgradedFirst
                    | TentativeOrigin::UpgradedMulti => {}
                }
            }
        }
    }
    if result.is_none()
        && is_eof
        && !st.outer_inplace_tentative
        && st.outer_grammar_confirmed_steps == 0
    {
        for (idx, owner) in inner.iter().enumerate() {
            if st.inplace_tentative_inner.range(..idx).next().is_some() {
                break;
            }
            if matches!(owner, MacroInnerOwner::HandleBeforeWith(_)) {
                if !saw_unmatched_with {
                    continue;
                }
                break;
            }
            match *owner {
                MacroInnerOwner::BindBeforeEq { bind_start: bs, .. }
                | MacroInnerOwner::ExpectDo {
                    bind_start: Some(bs),
                    tentative: None,
                    ..
                } if last_hard_stop.is_none_or(|d| d < bs) => {
                    caches.block_end_cache.insert(
                        (
                            slice_len,
                            bs,
                            block_end_opts_bits(
                                true,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                opts.stop_at_arrow,
                                false,
                            ),
                        ),
                        None,
                    );
                    caches.block_end_cache.insert(
                        (
                            slice_len,
                            bs,
                            block_end_opts_bits(
                                true,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                opts.stop_at_arrow,
                                true,
                            ),
                        ),
                        None,
                    );
                }
                MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: BarBodyKind::Optional,
                    tentative: None,
                    ..
                } if last_hard_stop.is_none_or(|d| d < s) => {
                    caches.block_end_cache.insert(
                        (
                            slice_len,
                            s,
                            block_end_opts_bits(
                                false,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                opts.stop_at_arrow,
                                false,
                            ),
                        ),
                        None,
                    );
                    caches.block_end_cache.insert(
                        (
                            slice_len,
                            s,
                            block_end_opts_bits(
                                false,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                opts.stop_at_arrow,
                                true,
                            ),
                        ),
                        None,
                    );
                }
                _ => {}
            }
        }
    }
}

/// Dynamic power-of-two iterative max segment tree storing `ht + 1` (0 = absent)
/// for unsealed tentative `Disallow` inner frames, supporting O(1) amortized
/// growth and O(log N) worst-case updates and leftmost `> threshold` queries.
#[derive(Default)]
struct TentativeMaxTree {
    cap: usize,
    tree: Vec<usize>,
}

impl TentativeMaxTree {
    #[inline]
    fn ensure_cap(&mut self, idx: usize) {
        if idx < self.cap {
            return;
        }
        let old_cap = self.cap;
        let new_cap = (idx + 1).next_power_of_two().max(4);
        let mut new_tree = vec![0usize; new_cap * 2];
        if old_cap > 0 {
            new_tree[new_cap..new_cap + old_cap]
                .copy_from_slice(&self.tree[old_cap..old_cap * 2]);
            for p in (1..new_cap).rev() {
                new_tree[p] = new_tree[p << 1].max(new_tree[(p << 1) | 1]);
            }
        }
        self.cap = new_cap;
        self.tree = new_tree;
    }

    #[inline]
    fn set(&mut self, idx: usize, val: usize) {
        if val == 0 && idx >= self.cap {
            return;
        }
        self.ensure_cap(idx);
        let mut p = self.cap + idx;
        if self.tree[p] == val {
            return;
        }
        self.tree[p] = val;
        p >>= 1;
        while p > 0 {
            let nv = self.tree[p << 1].max(self.tree[(p << 1) | 1]);
            if self.tree[p] == nv {
                break;
            }
            self.tree[p] = nv;
            p >>= 1;
        }
    }

    #[inline(never)]
    fn first_gt(&self, lo: usize, hi: usize, threshold: usize) -> Option<usize> {
        let hi = hi.min(self.cap);
        if lo >= hi || self.cap == 0 {
            return None;
        }
        let mut left = [0usize; 32];
        let mut left_len = 0usize;
        let mut right = [0usize; 32];
        let mut right_len = 0usize;
        let mut l = lo + self.cap;
        let mut r = hi + self.cap;
        while l < r {
            if (l & 1) == 1 {
                left[left_len] = l;
                left_len += 1;
                l += 1;
            }
            if (r & 1) == 1 {
                r -= 1;
                right[right_len] = r;
                right_len += 1;
            }
            l >>= 1;
            r >>= 1;
        }
        for &node in left[..left_len]
            .iter()
            .chain(right[..right_len].iter().rev())
        {
            if self.tree[node] > threshold {
                let mut u = node;
                while u < self.cap {
                    let lc = u << 1;
                    u = if self.tree[lc] > threshold { lc } else { lc | 1 };
                }
                return Some(u - self.cap);
            }
        }
        None
    }
}

struct MacroBlockTermState {
    outer_bar: BarBodyKind,
    waiting_eq: bool,
    stop_at_comma: bool,
    reserve_outer_block: bool,
    tokens_len: usize,
    max_read_len: usize,
    outer_tentative: Option<(usize, usize)>,
    outer_tentative_from_grammar: bool,
    outer_grammar_reserved: bool,
    outer_inplace_tentative: bool,
    outer_grammar_confirmed_steps: u8,
    outer_grammar_bar_confirmed: bool,
    outer_grammar_inplace_gb: Option<usize>,
    outer_grammar_bypass_gb: Option<usize>,
    outer_ever_special: bool,
    outer_comma_sealed: Option<(usize, usize, usize)>,
    confirmed_second: Option<usize>,
    inner: Vec<MacroInnerOwner>,
    inner_grammar_bypass_gb: Vec<Option<usize>>,
    unsat_inner: Vec<usize>,
    non_bar_inner: Vec<usize>,
    bar_inner: Vec<usize>,
    tentative_non_bar_inner: BTreeSet<usize>,
    tentative_unsealed_non_bar_inner: BTreeSet<usize>,
    tentative_unsealed_disallow_max: TentativeMaxTree,
    tentative_bar_inner: BTreeSet<usize>,
    tentative_disallow_inner: BTreeSet<usize>,
    tentative_require_inner: BTreeSet<usize>,
    comma_sealed_inner: BTreeSet<usize>,
    inplace_tentative_inner: BTreeSet<usize>,
    handle_before_with_count: usize,
    unmatched_with_count: usize,
    last_unmatched_with_k: Option<usize>,
    last_non_bar_block_k: Option<usize>,
    last_any_block_k: Option<usize>,
    last_tent_nonbar_k: Option<usize>,
    last_non_comma_mut_k: usize,
    max_actions_read_len: usize,
    range_records: Vec<RangeCacheRecord>,
    comma_pop_tracker: CommaPopTracker,
    eof_tracker: InnerEofTracker,
    cs_tracker: ConfirmedSecondTracker,
}

#[derive(Clone, Copy)]
enum BlockTermCacheProbe {
    Continue,
    HitInnerEof,
    Return(Option<usize>),
}

struct BlockTermProbeState {
    cache_key: (usize, usize, u8),
    clean_visited: Vec<(usize, u8)>,
    single_req_visited: Vec<(usize, u8)>,
}

impl BlockTermProbeState {
    #[inline]
    fn new(cache_key: (usize, usize, u8)) -> Self {
        Self {
            cache_key,
            clean_visited: Vec::new(),
            single_req_visited: Vec::new(),
        }
    }

    #[inline]
    fn commit_none(&mut self, c: &mut BlockTermCaches) {
        let slice_len = self.cache_key.0;
        for (vk, vm) in self.clean_visited.drain(..) {
            c.clean_none_cache.insert((slice_len, vk, vm));
        }
        for (vk, vm) in self.single_req_visited.drain(..) {
            c.single_req_none_cache.insert((slice_len, vk, vm));
        }
    }
}

impl MacroBlockTermState {
    #[inline]
    fn new(opts: BlockTermOpts<'_>, tokens_len: usize) -> Self {
        Self {
            outer_bar: if opts.starts_before_eq {
                BarBodyKind::Disallow
            } else {
                BarBodyKind::Optional
            },
            waiting_eq: opts.starts_before_eq,
            stop_at_comma: opts.stop_at_comma,
            reserve_outer_block: opts.reserve_outer_block,
            tokens_len,
            max_read_len: 0,
            outer_tentative: None,
            outer_tentative_from_grammar: false,
            outer_grammar_reserved: false,
            outer_inplace_tentative: false,
            outer_grammar_confirmed_steps: 0,
            outer_grammar_bar_confirmed: false,
            outer_grammar_inplace_gb: None,
            outer_grammar_bypass_gb: None,
            outer_ever_special: false,
            outer_comma_sealed: None,
            confirmed_second: None,
            inner: Vec::new(),
            inner_grammar_bypass_gb: Vec::new(),
            unsat_inner: Vec::new(),
            non_bar_inner: Vec::new(),
            bar_inner: Vec::new(),
            tentative_non_bar_inner: BTreeSet::new(),
            tentative_unsealed_non_bar_inner: BTreeSet::new(),
            tentative_unsealed_disallow_max: TentativeMaxTree::default(),
            tentative_bar_inner: BTreeSet::new(),
            tentative_disallow_inner: BTreeSet::new(),
            tentative_require_inner: BTreeSet::new(),
            comma_sealed_inner: BTreeSet::new(),
            inplace_tentative_inner: BTreeSet::new(),
            handle_before_with_count: 0,
            unmatched_with_count: 0,
            last_unmatched_with_k: None,
            last_non_bar_block_k: None,
            last_any_block_k: None,
            last_tent_nonbar_k: None,
            last_non_comma_mut_k: 0,
            max_actions_read_len: 0,
            range_records: Vec::new(),
            comma_pop_tracker: CommaPopTracker::default(),
            eof_tracker: InnerEofTracker::default(),
            cs_tracker: ConfirmedSecondTracker::default(),
        }
    }

    #[inline]
    fn note_read_len(&mut self, len: usize) {
        if len > self.max_read_len {
            self.max_read_len = len;
        }
    }

    #[inline]
    fn record_definite_end_if_sound(
        &self,
        c: &mut BlockTermCaches,
        arg_start: usize,
        range_mode: u8,
        res_end: usize,
        k: usize,
    ) {
        if self.max_read_len <= self.tokens_len {
            c.record_definite_end(
                arg_start,
                range_mode,
                res_end,
                (k + 1).max(self.max_read_len),
            );
        }
    }

    #[inline]
    fn note_non_comma_mut(&mut self, k: usize) {
        if k > self.last_non_comma_mut_k {
            self.last_non_comma_mut_k = k;
        }
    }

    #[inline]
    fn try_record_popped_tentative_range(
        &mut self,
        owner: MacroInnerOwner,
        popped_idx: usize,
        end_k: usize,
        pre_last_tent_nonbar: Option<usize>,
    ) {
        if self.handle_before_with_count != 0
            || self.outer_inplace_tentative
            || self.outer_grammar_confirmed_steps != 0
            || self.inplace_tentative_inner.range(..popped_idx).next().is_some()
        {
            return;
        }
        let (entry_start, starts_before_eq, t, ever_comma_sealed, push_k) = match owner {
            MacroInnerOwner::ExpectDo {
                bind_start: Some(bs),
                bar_kind: BarBodyKind::Disallow,
                tentative: Some((t, 1)),
                tentative_origin,
                had_stop_before_tent: false,
                ever_comma_sealed,
                push_k,
                ever_special: false,
                ..
            } if tentative_origin != TentativeOrigin::UpgradedMulti => {
                (bs, true, t, ever_comma_sealed, push_k)
            }
            MacroInnerOwner::ExpectDo {
                min_expr_start: Some(s),
                bind_start: None,
                bar_kind: BarBodyKind::Optional,
                tentative: Some((t, 1)),
                tentative_origin,
                had_stop_before_tent: false,
                ever_comma_sealed,
                push_k,
                ever_special: false,
                ..
            } if tentative_origin != TentativeOrigin::UpgradedMulti => {
                (s, false, t, ever_comma_sealed, push_k)
            }
            _ => return,
        };
        let comma_seal_safe = self.stop_at_comma
            || ever_comma_sealed.is_none_or(|ck| pre_last_tent_nonbar.is_none_or(|bk| bk <= ck));
        if !comma_seal_safe || self.last_unmatched_with_k.is_some_and(|wk| wk >= push_k) {
            return;
        }
        let min_len = (t + 1).max(self.max_actions_read_len);
        if min_len <= end_k {
            self.range_records.push(RangeCacheRecord::Tentative {
                entry_start,
                starts_before_eq,
                res: Some(t + 1),
                min_len,
                max_len: end_k,
            });
        }
    }

    #[inline]
    fn try_record_popped_definite_end(
        &mut self,
        owner: MacroInnerOwner,
        popped_idx: usize,
        k: usize,
        last_stop_delim: Option<usize>,
    ) {
        if self.max_read_len > self.tokens_len
            || self.handle_before_with_count != 0
            || self.outer_inplace_tentative
            || self.outer_grammar_confirmed_steps != 0
            || self.inplace_tentative_inner.range(..popped_idx).next().is_some()
        {
            return;
        }
        let (entry_start, starts_before_eq, push_k) = match owner {
            MacroInnerOwner::ExpectDo {
                bind_start: Some(bs),
                bar_kind: BarBodyKind::Disallow,
                tentative: None,
                push_k,
                ever_special: false,
                ..
            } => (bs, true, push_k),
            MacroInnerOwner::ExpectDo {
                min_expr_start: Some(s),
                bind_start: None,
                bar_kind: BarBodyKind::Optional,
                tentative: None,
                push_k,
                ever_special: false,
                ..
            } => (s, false, push_k),
            _ => return,
        };
        if last_stop_delim.is_some_and(|d| d >= entry_start)
            || self.last_unmatched_with_k.is_some_and(|wk| wk >= push_k)
        {
            return;
        }
        self.range_records.push(RangeCacheRecord::Definite {
            entry_start,
            starts_before_eq,
            res_end: k + 1,
            decided_len: (k + 1).max(self.max_read_len),
        });
    }

    #[inline]
    fn probe_clean_caches(
        &mut self,
        c: &mut BlockTermCaches,
        k: usize,
        is_any_comma: bool,
        opts: BlockTermOpts<'_>,
        probe: &mut BlockTermProbeState,
    ) -> BlockTermCacheProbe {
        let slice_len = probe.cache_key.0;
        if self.inner.is_empty() && self.outer_tentative.is_none() {
            if !(self.waiting_eq && opts.stop_at_comma && is_any_comma) {
                let mode = clean_none_mode_bits(self, opts);
                if c.clean_none_cache.contains(&(slice_len, k, mode)) {
                    c.block_end_cache.insert(probe.cache_key, None);
                    probe.commit_none(c);
                    return BlockTermCacheProbe::Return(None);
                }
                probe.clean_visited.push((k, mode));
            }
        } else if self.is_single_req_none() {
            let mode = clean_none_mode_bits(self, opts);
            if c.single_req_none_cache.contains(&(slice_len, k, mode)) {
                c.block_end_cache.insert(probe.cache_key, None);
                probe.commit_none(c);
                return BlockTermCacheProbe::Return(None);
            }
            probe.single_req_visited.push((k, mode));
        } else if self.can_query_confirmed_second(opts) {
            let cs_mode = confirmed_second_mode_bits(self, opts);
            let allow_hit = opts.reserve_outer_block
                && !self.outer_grammar_reserved
                && self.confirmed_second.is_some();
            if let Some(verdict) = self.cs_tracker.check_and_record(
                &c.confirmed_second_safe_cache,
                slice_len,
                k,
                self.inner.len(),
                cs_mode,
                allow_hit,
            ) {
                match verdict {
                    ConfirmedSecondVerdict::Safe => {
                        let res = self.outer_tentative.map(|(t, _)| t + 1);
                        self.cs_tracker.commit_safe(
                            &mut c.confirmed_second_safe_cache,
                            slice_len,
                            cs_mode,
                        );
                        c.block_end_cache.insert(probe.cache_key, res);
                        return BlockTermCacheProbe::Return(res);
                    }
                    ConfirmedSecondVerdict::Hit => {
                        if opts.reserve_outer_block
                            && !self.outer_grammar_reserved
                            && self.outer_tentative.is_some_and(|(_, cnt)| cnt == 1)
                        {
                            if let Some(prev_second) = self.confirmed_second {
                                let res = Some(prev_second + 1);
                                self.cs_tracker.commit_hits(
                                    &mut c.confirmed_second_safe_cache,
                                    slice_len,
                                    cs_mode,
                                );
                                c.block_end_cache.insert(probe.cache_key, res);
                                return BlockTermCacheProbe::Return(res);
                            }
                        }
                    }
                }
            }
        } else if let Some(query) = self.inner_eof_query(opts) {
            if self.eof_tracker.check_and_record(
                &c.inner_eof_cache,
                slice_len,
                k,
                opts.cond_blocks.is_some(),
                query,
            ) {
                return BlockTermCacheProbe::HitInnerEof;
            }
        }
        BlockTermCacheProbe::Continue
    }

    #[inline]
    fn has_exposed_non_bar(&self) -> bool {
        match self.unsat_inner.last().copied() {
            None => !self.waiting_eq || !self.non_bar_inner.is_empty(),
            Some(u) => self.non_bar_inner.last().is_some_and(|&nb| nb >= u),
        }
    }

    #[inline]
    fn has_exposed_bar(&self) -> bool {
        match self.unsat_inner.last().copied() {
            None => {
                (!self.waiting_eq
                    && matches!(self.outer_bar, BarBodyKind::Require | BarBodyKind::Optional))
                    || !self.bar_inner.is_empty()
            }
            Some(u) => self.bar_inner.last().is_some_and(|&bi| bi >= u),
        }
    }

    #[inline]
    fn push_inner(&mut self, owner: MacroInnerOwner) {
        if self.outer_grammar_confirmed_steps >= 2 {
            self.outer_inplace_tentative = true;
        }
        let idx = self.inner.len();
        if owner.is_non_bar() {
            self.non_bar_inner.push(idx);
        }
        if owner.is_bar_owner() {
            self.bar_inner.push(idx);
        }
        if matches!(owner, MacroInnerOwner::HandleBeforeWith(_)) {
            self.handle_before_with_count += 1;
        }
        self.unsat_inner.push(idx);
        self.inner.push(owner);
        self.inner_grammar_bypass_gb.push(None);
    }

    #[inline]
    fn push_expect_do(
        &mut self,
        min_expr_start: Option<usize>,
        bind_start: Option<usize>,
        bar_kind: BarBodyKind,
        push_k: usize,
    ) {
        self.note_non_comma_mut(push_k);
        self.push_inner(MacroInnerOwner::ExpectDo {
            min_expr_start,
            bind_start,
            bar_kind,
            tentative: None,
            tentative_origin: TentativeOrigin::Cond,
            had_stop_before_tent: false,
            comma_sealed: None,
            ever_comma_sealed: None,
            grammar_inplace_gb: None,
            push_k,
            ever_special: false,
        });
    }

    #[inline]
    fn pop_inner(&mut self) -> Option<MacroInnerOwner> {
        self.pop_inner_with_cs(true)
    }

    #[inline]
    fn pop_inner_with_cs(&mut self, touch_cs: bool) -> Option<MacroInnerOwner> {
        let idx = self.inner.len().checked_sub(1)?;
        self.eof_tracker.touch(idx);
        if touch_cs {
            self.cs_tracker.touch(idx);
        }
        if self.unsat_inner.last().copied() == Some(idx) {
            self.unsat_inner.pop();
        }
        if self.non_bar_inner.last().copied() == Some(idx) {
            self.non_bar_inner.pop();
        }
        if self.bar_inner.last().copied() == Some(idx) {
            self.bar_inner.pop();
        }
        self.tentative_non_bar_inner.remove(&idx);
        self.tentative_unsealed_non_bar_inner.remove(&idx);
        self.tentative_unsealed_disallow_max.set(idx, 0);
        self.tentative_bar_inner.remove(&idx);
        self.tentative_disallow_inner.remove(&idx);
        self.tentative_require_inner.remove(&idx);
        self.comma_sealed_inner.remove(&idx);
        self.inplace_tentative_inner.remove(&idx);
        let popped = self.inner.pop()?;
        self.inner_grammar_bypass_gb.pop();
        if matches!(popped, MacroInnerOwner::HandleBeforeWith(_)) {
            self.handle_before_with_count -= 1;
        }
        Some(popped)
    }

    #[inline]
    fn truncate_inner(&mut self, new_len: usize) {
        while self.inner.len() > new_len {
            self.pop_inner();
        }
    }

    #[inline]
    fn clear_inner(&mut self) {
        self.truncate_inner(0);
    }

    #[inline]
    fn mark_inner_tentative_at(
        &mut self,
        idx: usize,
        blk_idx: usize,
        cnt: usize,
        origin: TentativeOrigin,
        had_stop: bool,
        inplace: bool,
    ) {
        self.note_non_comma_mut(blk_idx);
        self.eof_tracker.touch(idx);
        self.cs_tracker.touch(idx);
        let is_nb = self.inner[idx].is_non_bar();
        let bk = match self.inner[idx] {
            MacroInnerOwner::ExpectDo { bar_kind, .. } => Some(bar_kind),
            _ => None,
        };
        if let MacroInnerOwner::ExpectDo {
            ref mut tentative,
            ref mut tentative_origin,
            ref mut had_stop_before_tent,
            ref mut ever_special,
            ..
        } = self.inner[idx]
        {
            *tentative = Some((blk_idx, cnt));
            *tentative_origin = origin;
            *had_stop_before_tent |= had_stop;
            if cnt > 1 || inplace {
                *ever_special = true;
            }
        }
        if self.unsat_inner.last().copied() == Some(idx) {
            self.unsat_inner.pop();
        }
        if is_nb {
            self.tentative_non_bar_inner.insert(idx);
            if !self.comma_sealed_inner.contains(&idx) {
                self.tentative_unsealed_non_bar_inner.insert(idx);
            }
        }
        if matches!(bk, Some(BarBodyKind::Require | BarBodyKind::Optional)) {
            self.tentative_bar_inner.insert(idx);
        }
        if bk == Some(BarBodyKind::Disallow) {
            self.tentative_disallow_inner.insert(idx);
            if !self.comma_sealed_inner.contains(&idx) {
                self.tentative_unsealed_disallow_max.set(idx, blk_idx + 1);
            }
        } else if bk == Some(BarBodyKind::Require) {
            self.tentative_require_inner.insert(idx);
        }
        if inplace {
            self.inplace_tentative_inner.insert(idx);
        }
    }

    #[inline]
    fn mark_top_inner_tentative(
        &mut self,
        blk_idx: usize,
        cnt: usize,
        origin: TentativeOrigin,
        had_stop: bool,
    ) {
        let idx = self.inner.len() - 1;
        self.mark_inner_tentative_at(idx, blk_idx, cnt, origin, had_stop, false);
    }

    #[inline]
    fn has_mixed_tentative_in_slice(
        &self,
        min_idx: usize,
        top: usize,
        target_kind: BarBodyKind,
    ) -> bool {
        if min_idx > top {
            return false;
        }
        let range = min_idx..=top;
        match target_kind {
            BarBodyKind::Require => self
                .tentative_non_bar_inner
                .range(range)
                .next()
                .is_some(),
            BarBodyKind::Disallow => {
                self.tentative_bar_inner
                    .range(range.clone())
                    .next()
                    .is_some()
                    || self.comma_sealed_inner.range(range).next().is_some()
            }
            BarBodyKind::Optional => {
                self.tentative_disallow_inner
                    .range(range.clone())
                    .next()
                    .is_some()
                    || self
                        .tentative_require_inner
                        .range(range.clone())
                        .next()
                        .is_some()
                    || self.comma_sealed_inner.range(range).next().is_some()
            }
        }
    }

    #[inline]
    fn lowest_accepting_tentative_inner_above(
        &self,
        unsat_top: Option<usize>,
        top_idx: usize,
        is_bar: bool,
        can_be_arms: bool,
    ) -> Option<usize> {
        let min_idx = unsat_top.map_or(0, |u| u + 1);
        if min_idx >= top_idx {
            return None;
        }
        if is_bar {
            self.tentative_bar_inner
                .range(min_idx..top_idx)
                .next()
                .copied()
        } else {
            let search_start = match self.comma_sealed_inner.range(min_idx..top_idx).next_back() {
                Some(&cs_idx) => cs_idx + 1,
                None => min_idx,
            };
            let nb_cand = if search_start < top_idx {
                self.tentative_unsealed_non_bar_inner
                    .range(search_start..top_idx)
                    .next()
                    .copied()
            } else {
                None
            };
            if can_be_arms {
                let req_cand = self
                    .tentative_require_inner
                    .range(min_idx..top_idx)
                    .next()
                    .copied();
                match (nb_cand, req_cand) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                }
            } else {
                nb_cand
            }
        }
    }

    #[inline]
    fn can_commit_confirmed_second(&self, opts: BlockTermOpts<'_>) -> bool {
        if opts.reserve_outer_block {
            (self.confirmed_second.is_some()
                || (self.outer_grammar_reserved && !self.outer_tentative_from_grammar))
                && self.outer_tentative.is_some_and(|(_, cnt)| cnt == 1)
        } else {
            self.outer_tentative.is_some()
        }
    }

    #[inline]
    fn can_query_confirmed_second(&self, opts: BlockTermOpts<'_>) -> bool {
        self.can_commit_confirmed_second(opts)
            && !self.waiting_eq
            && self.outer_tentative.is_some()
            && self.outer_comma_sealed.is_none()
            && self.unsat_inner.is_empty()
            && self.comma_sealed_inner.is_empty()
            && self.tentative_require_inner.is_empty()
            && (self.outer_bar == BarBodyKind::Optional || self.bar_inner.is_empty())
    }

    #[inline]
    fn jump_skip_flags(
        &self,
        opts: BlockTermOpts<'_>,
        k: usize,
        arg_start: usize,
    ) -> (bool, bool, bool, bool) {
        let top_unsat = self
            .unsat_inner
            .last()
            .is_some_and(|&u| u + 1 == self.inner.len());
        let req_top_comma_noop = match self.inner.last() {
            Some(&MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Require,
                tentative: Some((_, top_cnt)),
                ..
            }) => {
                let top_idx = self.inner.len() - 1;
                let unsat_top = self.unsat_inner.last().copied();
                let stop_on_comma = unsat_top.is_none()
                    && self.outer_tentative.is_none()
                    && opts.stop_at_comma
                    && (!self.waiting_eq || k == arg_start);
                if stop_on_comma {
                    false
                } else {
                    match self.tentative_non_bar_inner.iter().next_back().copied() {
                        Some(idx) if unsat_top.is_none_or(|u| idx > u) => matches!(
                            self.inner[idx],
                            MacroInnerOwner::ExpectDo {
                                comma_sealed: Some((sd, sc, pk)),
                                ..
                            } if (sd, sc) <= (top_idx, top_cnt)
                                && self.last_non_comma_mut_k <= pk
                        ),
                        _ => {
                            let can_seal_outer = unsat_top.is_none()
                                && (opts.stop_at_comma || opts.reserve_outer_block)
                                && !self.waiting_eq
                                && self.outer_tentative.is_some()
                                && matches!(
                                    self.outer_bar,
                                    BarBodyKind::Disallow | BarBodyKind::Optional
                                );
                            if !can_seal_outer {
                                true
                            } else {
                                matches!(
                                    self.outer_comma_sealed,
                                    Some((sd, sc, pk))
                                        if (sd, sc) <= (top_idx, top_cnt)
                                            && self.last_non_comma_mut_k <= pk
                                )
                            }
                        }
                    }
                }
            }
            _ => false,
        };
        let skip_comma = top_unsat
            || req_top_comma_noop
            || (self.inner.is_empty()
                && !opts.stop_at_comma
                && !(opts.reserve_outer_block
                    && (self.confirmed_second.is_some() || self.outer_tentative.is_some())));
        let skip_eq = !self.waiting_eq
            && !matches!(self.inner.last(), Some(MacroInnerOwner::BindBeforeEq { .. }));
        let skip_arrow = !opts.stop_at_arrow
            || self.outer_tentative.is_none()
            || !self.unsat_inner.is_empty();
        let skip_else = k > arg_start && (!opts.stop_at_else || !self.unsat_inner.is_empty());
        (skip_comma, skip_eq, skip_arrow, skip_else)
    }

    #[inline]
    fn is_top_req_none(&self) -> bool {
        matches!(
            self.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                min_expr_start: None,
                bar_kind: BarBodyKind::Require,
                tentative: None,
                ..
            })
        )
    }

    #[inline]
    fn is_single_req_none(&self) -> bool {
        self.inner.len() == 1 && self.outer_tentative.is_none() && self.is_top_req_none()
    }

    #[inline]
    fn inner_eof_query(&self, opts: BlockTermOpts<'_>) -> Option<InnerEofQuery> {
        if self.inner.is_empty() || (self.outer_tentative.is_some() && self.unsat_inner.is_empty())
        {
            return None;
        }
        let depth = self.inner.len();
        let base_d = self.unsat_inner.last().map_or(0, |&u| u + 1);
        let has_handle = self.handle_before_with_count > 0;
        let top = *self.inner.last()?;
        let mut req_mask = IE_VALID;
        if has_handle {
            req_mask |= IE_NO_WITH;
        }
        if self.unsat_inner.is_empty() {
            req_mask |= IE_NO_COMMA;
            if opts.stop_at_else {
                req_mask |= IE_NO_ELSE;
            }
            if matches!(
                top,
                MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some(_),
                    ..
                }
            ) && !self.has_exposed_bar()
            {
                req_mask |= IE_NONBAR_BLK_GT_D;
            } else {
                req_mask |= IE_BLK_GT_D;
            }
            return Some(InnerEofQuery {
                req_mask,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            });
        }

        match top {
            MacroInnerOwner::HandleBeforeWith(_) => Some(InnerEofQuery {
                req_mask: req_mask | IE_NO_WITH,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            }),
            MacroInnerOwner::BindBeforeEq { .. } => Some(InnerEofQuery {
                req_mask: req_mask | IE_NO_EQ_IF,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            }),
            MacroInnerOwner::ExpectDo {
                bar_kind: bk @ (BarBodyKind::Disallow | BarBodyKind::Optional),
                tentative: Some((_, top_cnt)),
                comma_sealed,
                ..
            } => {
                req_mask |= IE_NO_COMMA;
                if bk == BarBodyKind::Disallow && !self.has_exposed_bar() {
                    req_mask |= IE_NONBAR_BLK_GT_D;
                } else {
                    req_mask |= IE_BLK_GT_D;
                }
                let (pop1_req_bit, pop1_kind) = if bk == BarBodyKind::Disallow
                    && top_cnt == 1
                    && comma_sealed.is_none()
                    && self.inner.len() >= 2
                {
                    let below = self.inner[self.inner.len() - 2];
                    let below_rejects_nonbar_nonarm = matches!(
                        below,
                        MacroInnerOwner::ExpectDo {
                            min_expr_start: Some(_),
                            bar_kind: BarBodyKind::Require,
                            tentative: None,
                            ..
                        } | MacroInnerOwner::HandleBeforeWith(_)
                            | MacroInnerOwner::BindBeforeEq { .. }
                    );
                    if below_rejects_nonbar_nonarm {
                        let below_top_bind = matches!(below, MacroInnerOwner::BindBeforeEq { .. });
                        let bit = match (below_top_bind, has_handle) {
                            (false, false) => IE_POP1_TENT_DISALLOW_NO_SPECIAL,
                            (false, true) => IE_POP1_TENT_DISALLOW_ALLOW_HANDLE,
                            (true, false) => IE_POP1_TENT_DISALLOW_TOP_BIND,
                            (true, true) => IE_POP1_TENT_DISALLOW_TOP_BIND_HANDLE,
                        };
                        (bit, Pop1Kind::TentDisallow)
                    } else {
                        (0, Pop1Kind::None)
                    }
                } else {
                    (0, Pop1Kind::None)
                };
                Some(InnerEofQuery {
                    req_mask,
                    pop1_req_bit,
                    pop1_kind,
                    depth,
                    base_d,
                })
            }
            MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Require,
                tentative: Some(_),
                ..
            } => Some(InnerEofQuery {
                req_mask: req_mask | IE_BLK_GT_D | IE_NO_COMMA,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            }),
            MacroInnerOwner::ExpectDo {
                min_expr_start: Some(_),
                bar_kind: BarBodyKind::Require,
                tentative: None,
                ..
            } => Some(InnerEofQuery {
                req_mask: req_mask | IE_ARM_BLK_GT_D,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            }),
            MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Disallow,
                tentative: None,
                ..
            } => Some(InnerEofQuery {
                req_mask: req_mask | IE_NONBAR_BLK_GT_D,
                pop1_req_bit: 0,
                pop1_kind: Pop1Kind::None,
                depth,
                base_d,
            }),
            MacroInnerOwner::ExpectDo { .. } => {
                req_mask |= IE_BLK_GT_D;
                let top_is_req_none = self.is_top_req_none();
                let pop1_req_bit = if top_is_req_none && self.inner.len() >= 2 {
                    let below = self.inner[self.inner.len() - 2];
                    if matches!(
                        below,
                        MacroInnerOwner::ExpectDo {
                            tentative: Some(_),
                            ..
                        }
                    ) {
                        0
                    } else {
                        let below_top_bind = matches!(below, MacroInnerOwner::BindBeforeEq { .. });
                        match (below_top_bind, has_handle) {
                            (false, false) => IE_POP1_NO_SPECIAL,
                            (false, true) => IE_POP1_ALLOW_HANDLE,
                            (true, false) => IE_POP1_TOP_BIND,
                            (true, true) => IE_POP1_TOP_BIND_HANDLE,
                        }
                    }
                } else {
                    0
                };
                Some(InnerEofQuery {
                    req_mask,
                    pop1_req_bit,
                    pop1_kind: if top_is_req_none {
                        Pop1Kind::ReqNone
                    } else {
                        Pop1Kind::None
                    },
                    depth,
                    base_d,
                })
            }
        }
    }

    #[inline]
    fn on_comma(&mut self, can_seal_outer: bool, comma_k: usize, last_hard_stop: Option<usize>) {
        if self.outer_grammar_confirmed_steps > 0 {
            self.outer_inplace_tentative = true;
        }
        self.eof_tracker.sync();
        if !self.inner.is_empty() {
            let base_d = self.unsat_inner.last().map_or(0, |&u| u + 1);
            self.eof_tracker.mark_comma_at(base_d);
        }
        let pre_len = self.inner.len();
        let single_tent_disallow_over_unsat = pre_len >= 2
            && matches!(
                self.inner[pre_len - 1],
                MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((_, 1)),
                    comma_sealed: None,
                    ..
                }
            )
            && !matches!(
                self.inner[pre_len - 2],
                MacroInnerOwner::ExpectDo {
                    tentative: Some(_),
                    ..
                }
            );
        let unsat_top = self.unsat_inner.last().copied();
        while let Some(&MacroInnerOwner::ExpectDo {
            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
            tentative: Some(_),
            ..
        }) = self.inner.last()
        {
            let popped = self.pop_inner();
            let popped_depth = self.inner.len();
            self.comma_pop_tracker
                .flush_at_or_above(popped_depth, comma_k, &mut self.range_records);
            let popped_entry = match popped {
                Some(MacroInnerOwner::ExpectDo {
                    bind_start: Some(bs),
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((t, 1)),
                    tentative_origin: origin,
                    had_stop_before_tent: false,
                    comma_sealed: None,
                    ever_comma_sealed: None,
                    push_k,
                    ever_special: false,
                    ..
                }) => Some((true, bs, t, origin, push_k)),
                Some(MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bind_start: None,
                    bar_kind: BarBodyKind::Optional,
                    tentative: Some((t, 1)),
                    tentative_origin: origin,
                    had_stop_before_tent: false,
                    comma_sealed: None,
                    ever_comma_sealed: None,
                    push_k,
                    ever_special: false,
                    ..
                }) => Some((false, s, t, origin, push_k)),
                _ => None,
            };
            if let Some((starts_before_eq, entry_start, t, origin, push_k)) = popped_entry {
                let min_len = (t + 1).max(self.max_actions_read_len);
                if origin != TentativeOrigin::UpgradedMulti
                    && min_len <= self.tokens_len
                    && self.handle_before_with_count == 0
                    && self.last_unmatched_with_k.is_none_or(|wk| wk < push_k)
                    && last_hard_stop.is_none_or(|d| d < entry_start)
                    && self
                        .inplace_tentative_inner
                        .range(..popped_depth)
                        .next()
                        .is_none()
                    && !self.outer_inplace_tentative
                    && self.outer_grammar_confirmed_steps == 0
                {
                    self.comma_pop_tracker.push(
                        starts_before_eq,
                        popped_depth,
                        entry_start,
                        t,
                        min_len,
                    );
                }
            }
        }
        if single_tent_disallow_over_unsat && self.inner.len() + 1 == pre_len {
            self.eof_tracker.mark_tent_pop_cause(TentPopCause::Comma);
        }
        if let Some(&MacroInnerOwner::ExpectDo {
            bar_kind: BarBodyKind::Require,
            tentative: Some((_, top_cnt)),
            ..
        }) = self.inner.last()
        {
            let seal_depth = self.inner.len() - 1;
            let seal = (seal_depth, top_cnt, comma_k);
            if let Some(idx) = self.tentative_non_bar_inner.iter().next_back().copied() {
                if unsat_top.is_none_or(|u| idx > u) {
                    self.comma_pop_tracker
                        .flush_at_or_above(idx, comma_k, &mut self.range_records);
                    self.eof_tracker.touch(idx);
                    self.cs_tracker.touch(idx);
                    if let MacroInnerOwner::ExpectDo {
                        ref mut comma_sealed,
                        ref mut ever_comma_sealed,
                        ..
                    } = self.inner[idx]
                    {
                        *comma_sealed = Some(match *comma_sealed {
                            Some((pd, pc, pk)) if (pd, pc) < (seal_depth, top_cnt) => {
                                (pd, pc, pk.max(comma_k))
                            }
                            _ => seal,
                        });
                        ever_comma_sealed.get_or_insert(comma_k);
                        self.comma_sealed_inner.insert(idx);
                        self.tentative_unsealed_non_bar_inner.remove(&idx);
                        self.tentative_unsealed_disallow_max.set(idx, 0);
                    }
                    return;
                }
            }
            if unsat_top.is_none()
                && can_seal_outer
                && !self.waiting_eq
                && self.outer_tentative.is_some()
                && matches!(self.outer_bar, BarBodyKind::Disallow | BarBodyKind::Optional)
            {
                self.comma_pop_tracker
                    .flush_all(comma_k, &mut self.range_records);
                self.cs_tracker.touch_outer();
                self.outer_ever_special = true;
                self.outer_comma_sealed = Some(match self.outer_comma_sealed {
                    Some((pd, pc, pk)) if (pd, pc) < (seal_depth, top_cnt) => {
                        (pd, pc, pk.max(comma_k))
                    }
                    _ => seal,
                });
            }
        }
    }

    #[inline]
    fn maybe_clear_top_comma_sealed(&mut self) {
        let is_cleared = |inner: &[MacroInnerOwner], (sd, sc, _): (usize, usize, usize)| -> bool {
            if inner.len() <= sd {
                true
            } else {
                match inner[sd] {
                    MacroInnerOwner::ExpectDo {
                        bar_kind: BarBodyKind::Require,
                        tentative: Some((_, cur_cnt)),
                        ..
                    } => cur_cnt < sc,
                    _ => true,
                }
            }
        };
        let unsat_top = self.unsat_inner.last().copied();
        while let Some(idx) = self.comma_sealed_inner.iter().next_back().copied() {
            if unsat_top.is_some_and(|u| idx <= u) {
                break;
            }
            let sealed = match self.inner[idx] {
                MacroInnerOwner::ExpectDo { comma_sealed, .. } => comma_sealed,
                _ => None,
            };
            let Some(s) = sealed else {
                self.comma_sealed_inner.remove(&idx);
                continue;
            };
            if !is_cleared(&self.inner, s) {
                break;
            }
            self.eof_tracker.touch(idx);
            self.cs_tracker.touch(idx);
            if let MacroInnerOwner::ExpectDo {
                ref mut comma_sealed,
                ..
            } = self.inner[idx]
            {
                *comma_sealed = None;
            }
            self.comma_sealed_inner.remove(&idx);
            if self.inner[idx].is_non_bar() {
                self.tentative_unsealed_non_bar_inner.insert(idx);
                if let MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((t, _)),
                    ..
                } = self.inner[idx]
                {
                    self.tentative_unsealed_disallow_max.set(idx, t + 1);
                }
            }
        }
        if unsat_top.is_none() {
            if let Some(s) = self.outer_comma_sealed {
                if is_cleared(&self.inner, s) {
                    self.cs_tracker.touch_outer();
                    self.outer_comma_sealed = None;
                }
            }
        }
    }

    #[inline]
    fn on_eq(&mut self, k: usize, expr_start: &mut usize) -> Option<usize> {
        if self.outer_grammar_confirmed_steps > 0 {
            self.outer_inplace_tentative = true;
        }
        if let Some(&MacroInnerOwner::BindBeforeEq {
            bind_start: bs,
            kw_pos,
            saved_unmatched_with,
        }) = self.inner.last()
        {
            self.note_non_comma_mut(k);
            let top = self.inner.len() - 1;
            self.comma_pop_tracker
                .flush_at_or_above(self.inner.len(), k, &mut self.range_records);
            self.eof_tracker.touch(top);
            self.cs_tracker.touch(top);
            *self.inner.last_mut().unwrap() = MacroInnerOwner::ExpectDo {
                min_expr_start: Some(k + 1),
                bind_start: Some(bs),
                bar_kind: BarBodyKind::Disallow,
                tentative: None,
                tentative_origin: TentativeOrigin::Cond,
                had_stop_before_tent: false,
                comma_sealed: None,
                ever_comma_sealed: None,
                grammar_inplace_gb: None,
                push_k: kw_pos,
                ever_special: false,
            };
            self.non_bar_inner.push(top);
            return (self.unmatched_with_count == saved_unmatched_with).then_some(kw_pos);
        }
        self.comma_pop_tracker.flush_all(k, &mut self.range_records);
        if !self.inner.is_empty() {
            self.eof_tracker.mark_eq_at(self.inner.len());
        } else if self.waiting_eq {
            self.note_non_comma_mut(k);
            self.cs_tracker.touch_outer();
            self.waiting_eq = false;
            *expr_start = k + 1;
        }
        None
    }

    #[inline]
    fn on_with(&mut self, k: usize) -> Option<usize> {
        if self.outer_grammar_confirmed_steps > 0 {
            self.outer_inplace_tentative = true;
        }
        if self.handle_before_with_count > 0 {
            if let Some(pos) = self
                .inner
                .iter()
                .rposition(|o| matches!(o, MacroInnerOwner::HandleBeforeWith(_)))
            {
                let h_pos = match self.inner[pos] {
                    MacroInnerOwner::HandleBeforeWith(hp) => hp,
                    _ => unreachable!(),
                };
                self.comma_pop_tracker
                    .flush_at_or_above(pos + 1, k, &mut self.range_records);
                self.note_non_comma_mut(k);
                self.truncate_inner(pos + 1);
                self.eof_tracker.touch(pos);
                self.cs_tracker.touch(pos);
                *self.inner.last_mut().unwrap() = MacroInnerOwner::ExpectDo {
                    min_expr_start: None,
                    bind_start: None,
                    bar_kind: BarBodyKind::Require,
                    tentative: None,
                    tentative_origin: TentativeOrigin::Cond,
                    had_stop_before_tent: false,
                    comma_sealed: None,
                    ever_comma_sealed: None,
                    grammar_inplace_gb: None,
                    push_k: h_pos,
                    ever_special: false,
                };
                self.bar_inner.push(pos);
                self.handle_before_with_count -= 1;
                return Some(h_pos);
            }
        }
        self.comma_pop_tracker.flush_all(k, &mut self.range_records);
        self.unmatched_with_count += 1;
        self.last_unmatched_with_k = Some(k);
        self.eof_tracker.mark_with();
        None
    }

    fn resolve_tentative_top(
        &mut self,
        k: usize,
        is_bar: bool,
        can_be_arms: bool,
        last_stop_delim: Option<usize>,
        pre_last_tent_nonbar: Option<usize>,
        mut cs_ctx: Option<CsCommitCtx<'_>>,
    ) -> Option<Option<usize>> {
        let Some(
            top_owner @ MacroInnerOwner::ExpectDo {
                bar_kind,
                tentative: Some((_, top_cnt)),
                had_stop_before_tent: top_had_stop,
                push_k: top_push_k,
                ..
            },
        ) = self.inner.last().copied()
        else {
            return None;
        };
        let top_idx = self.inner.len() - 1;
        let top_accepts_unbarred =
            !is_bar && bar_kind == BarBodyKind::Require && can_be_arms;
        let eff_is_bar = is_bar || top_accepts_unbarred;
        let top_accepts = bar_body_accepts(bar_kind, is_bar) || top_accepts_unbarred;
        if !top_accepts {
            return None;
        }
        if !is_bar {
            self.last_tent_nonbar_k = Some(k);
        }

        let dec_or_pop_top = |this: &mut Self, touch_cs: bool| {
            if top_cnt > 1 {
                let top = this.inner.len() - 1;
                this.eof_tracker.touch(top);
                if touch_cs {
                    this.cs_tracker.touch(top);
                }
                if let Some(MacroInnerOwner::ExpectDo {
                    min_expr_start,
                    bind_start,
                    tentative: ref mut t,
                    ref mut tentative_origin,
                    ref mut had_stop_before_tent,
                    ..
                }) = this.inner.last_mut()
                {
                    let entry_s = bind_start.or(*min_expr_start);
                    *t = Some((k, top_cnt - 1));
                    *tentative_origin = TentativeOrigin::UpgradedMulti;
                    *had_stop_before_tent |=
                        entry_s.is_some_and(|s| last_stop_delim.is_some_and(|d| d >= s));
                }
                if bar_kind == BarBodyKind::Disallow
                    && !this.comma_sealed_inner.contains(&top)
                {
                    this.tentative_unsealed_disallow_max.set(top, k + 1);
                }
            } else {
                this.pop_inner_with_cs(touch_cs);
            }
            if eff_is_bar && bar_kind == BarBodyKind::Require {
                this.maybe_clear_top_comma_sealed();
            }
        };

        if let Some(&a) = self.unsat_inner.last() {
            let a_bk = match self.inner[a] {
                MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(_),
                    bar_kind: a_bk,
                    tentative: None,
                    ..
                } if bar_body_accepts(a_bk, is_bar)
                    || (a_bk == BarBodyKind::Require && can_be_arms) =>
                {
                    Some(a_bk)
                }
                _ => None,
            };
            if let Some(a_bk) = a_bk {
                let has_barrier = !(a + 1 == top_idx && top_cnt == 1)
                    && self.has_mixed_tentative_in_slice(a + 1, top_idx, a_bk);
                if !has_barrier {
                    if a + 1 == top_idx {
                        self.try_record_popped_tentative_range(
                            top_owner,
                            top_idx,
                            k,
                            pre_last_tent_nonbar,
                        );
                    }
                    let (pending_sum, merged_had_stop) = sum_pending_inner(&self.inner[a + 1..]);
                    self.truncate_inner(a + 1);
                    let entry_s = match self.inner[a] {
                        MacroInnerOwner::ExpectDo {
                            min_expr_start,
                            bind_start,
                            ..
                        } => bind_start.or(min_expr_start),
                        _ => None,
                    };
                    let had_stop = merged_had_stop
                        || entry_s.is_some_and(|s| last_stop_delim.is_some_and(|d| d >= s));
                    self.mark_top_inner_tentative(
                        k,
                        pending_sum.max(1),
                        TentativeOrigin::UpgradedFirst,
                        had_stop,
                    );
                } else {
                    dec_or_pop_top(self, true);
                    let entry_s = match self.inner[a] {
                        MacroInnerOwner::ExpectDo {
                            min_expr_start,
                            bind_start,
                            ..
                        } => bind_start.or(min_expr_start),
                        _ => None,
                    };
                    let had_stop = top_had_stop
                        || entry_s.is_some_and(|s| last_stop_delim.is_some_and(|d| d >= s));
                    self.mark_inner_tentative_at(
                        a,
                        k,
                        1,
                        TentativeOrigin::UpgradedMulti,
                        had_stop,
                        true,
                    );
                }
                return None;
            }
        } else if !self.waiting_eq
            && self.outer_tentative.is_none()
            && bar_body_accepts(self.outer_bar, is_bar)
        {
            let has_barrier = !(top_idx == 0 && top_cnt == 1)
                && self.has_mixed_tentative_in_slice(0, top_idx, self.outer_bar);
            if !has_barrier {
                if top_idx == 0 {
                    self.try_record_popped_tentative_range(
                        top_owner,
                        0,
                        k,
                        pre_last_tent_nonbar,
                    );
                }
                let (pending_sum, _) = sum_pending_inner(&self.inner);
                self.clear_inner();
                self.cs_tracker.touch_outer();
                let eff_cnt = pending_sum.max(1);
                if eff_cnt > 1 {
                    self.outer_ever_special = true;
                }
                self.outer_tentative = Some((k, eff_cnt));
            } else {
                dec_or_pop_top(self, true);
                self.cs_tracker.touch_outer();
                self.outer_tentative = Some((k, 1));
                self.outer_inplace_tentative = true;
                self.outer_ever_special = true;
            }
            return None;
        } else if self.reserve_outer_block
            && !is_bar
            && self.confirmed_second.is_none()
            && !self.waiting_eq
            && self.outer_tentative.is_some()
            && self.outer_comma_sealed.is_none()
            && (bar_body_accepts(self.outer_bar, eff_is_bar)
                || (top_accepts_unbarred
                    && self.outer_bar == BarBodyKind::Disallow
                    && self.outer_tentative.is_some_and(|(ot, _)| ot > top_push_k)))
        {
            let has_barrier = !(top_idx == 0 && top_cnt == 1)
                && self.has_mixed_tentative_in_slice(0, top_idx, self.outer_bar);
            if !has_barrier && !self.outer_grammar_reserved {
                let (pending_sum, _) = sum_pending_inner(&self.inner);
                self.clear_inner();
                self.cs_tracker.touch_outer();
                if let Some((_, ref mut oc)) = self.outer_tentative {
                    *oc += pending_sum;
                }
                self.confirmed_second = Some(k);
            } else {
                dec_or_pop_top(self, true);
                self.cs_tracker.touch_outer();
                if !self.outer_grammar_reserved {
                    if let Some((_, ref mut oc)) = self.outer_tentative {
                        *oc += 1;
                    }
                    self.outer_inplace_tentative = true;
                } else if self.unsat_inner.is_empty()
                    && self.tentative_require_inner.is_empty()
                    && self.comma_sealed_inner.is_empty()
                    && self.outer_tentative.is_some_and(|(_, oc)| oc == 1)
                    && self.outer_grammar_confirmed_steps == 0
                {
                    self.outer_grammar_confirmed_steps = 1;
                    self.outer_grammar_bar_confirmed |= top_accepts_unbarred;
                } else {
                    self.outer_inplace_tentative = true;
                }
                self.confirmed_second = Some(k);
            }
            return None;
        }

        let unsat_top = self.unsat_inner.last().copied();
        let outer_accepts_disallow = top_accepts_unbarred
            && self.outer_bar == BarBodyKind::Disallow
            && self.outer_tentative.is_some_and(|(ot, _)| ot > top_push_k);
        let outer_accepts = unsat_top.is_none()
            && !self.waiting_eq
            && self.outer_tentative.is_some()
            && ((eff_is_bar && !outer_accepts_disallow) || self.outer_comma_sealed.is_none())
            && (bar_body_accepts(self.outer_bar, eff_is_bar) || outer_accepts_disallow)
            && self.outer_tentative.is_some_and(|(ot, _)| {
                (eff_is_bar && !outer_accepts_disallow)
                    || self.comma_sealed_inner.is_empty()
                    || self
                        .comma_sealed_inner
                        .iter()
                        .next_back()
                        .is_none_or(|&ci| match self.inner[ci] {
                            MacroInnerOwner::ExpectDo {
                                comma_sealed: Some((_, _, ck)),
                                ..
                            } => ot >= ck,
                            _ => true,
                        })
            });
        if outer_accepts {
            if self.reserve_outer_block {
                let (_, cnt) = self.outer_tentative?;
                if !is_bar
                    && (!top_accepts_unbarred
                        || self.confirmed_second.is_none()
                        || outer_accepts_disallow)
                {
                    if let Some(prev_second) = self.confirmed_second {
                        if !self.outer_grammar_reserved && cnt == 1 {
                            if let Some(ref mut ctx) = cs_ctx {
                                self.cs_tracker.commit_hits(
                                    ctx.cache,
                                    ctx.slice_len,
                                    ctx.mode,
                                );
                            }
                            return Some(Some(prev_second + 1));
                        }
                        dec_or_pop_top(self, true);
                        self.cs_tracker.touch_outer();
                        if !self.inner.is_empty() {
                            let clean_gram_step = self.outer_grammar_reserved
                                && !self.outer_grammar_bar_confirmed
                                && cnt == 1
                                && self.outer_grammar_confirmed_steps > 0
                                && self.unsat_inner.is_empty()
                                && self.tentative_require_inner.is_empty()
                                && self.comma_sealed_inner.is_empty();
                            if clean_gram_step {
                                self.outer_grammar_confirmed_steps = 2;
                            } else {
                                self.outer_inplace_tentative = true;
                            }
                        }
                        self.outer_tentative = Some((prev_second, cnt));
                        self.outer_tentative_from_grammar = false;
                        self.confirmed_second = Some(k);
                    } else {
                        dec_or_pop_top(self, true);
                        self.cs_tracker.touch_outer();
                        if !self.inner.is_empty() {
                            self.outer_inplace_tentative = true;
                        }
                        self.confirmed_second = Some(k);
                    }
                } else if self.outer_grammar_reserved {
                    dec_or_pop_top(self, true);
                    self.cs_tracker.touch_outer();
                    if !self.inner.is_empty() {
                        if self.confirmed_second.is_none()
                            && cnt == 1
                            && self.unsat_inner.is_empty()
                            && self.tentative_require_inner.is_empty()
                            && self.comma_sealed_inner.is_empty()
                            && self.outer_grammar_confirmed_steps == 0
                        {
                            self.outer_grammar_confirmed_steps = 1;
                            self.outer_grammar_bar_confirmed = true;
                        } else {
                            self.outer_inplace_tentative = true;
                        }
                    }
                    self.confirmed_second = Some(k);
                } else if self.confirmed_second.is_some() {
                    if cnt == 1
                        && self.outer_bar == BarBodyKind::Optional
                        && self.comma_sealed_inner.is_empty()
                        && self.tentative_require_inner.is_empty()
                    {
                        dec_or_pop_top(self, false);
                        self.cs_tracker.clamp_depth(self.inner.len());
                    } else {
                        dec_or_pop_top(self, true);
                        if cnt > 1 {
                            self.cs_tracker.touch_outer();
                            self.confirmed_second = Some(k);
                        }
                    }
                    if !self.inner.is_empty() {
                        self.outer_inplace_tentative = true;
                    }
                } else {
                    dec_or_pop_top(self, true);
                    self.cs_tracker.touch_outer();
                    if !self.inner.is_empty() {
                        self.outer_inplace_tentative = true;
                    }
                    self.outer_tentative = Some((k, cnt));
                    self.outer_tentative_from_grammar = false;
                }
            } else {
                dec_or_pop_top(self, true);
                self.cs_tracker.touch_outer();
                self.outer_ever_special = true;
                if !self.inner.is_empty() {
                    self.outer_inplace_tentative = true;
                }
                if let Some((ref mut ob, _)) = self.outer_tentative {
                    *ob = k;
                }
                self.outer_tentative_from_grammar = false;
            }
            return None;
        }

        // If an inner frame shielded `outer` from a block `outer` would accept
        // at `depth == 0`, invalidate checkpoints at `depth >= top_idx`.
        if top_idx > 0
            && (bar_body_accepts(self.outer_bar, eff_is_bar)
                || (top_accepts_unbarred && self.outer_bar == BarBodyKind::Disallow))
        {
            self.cs_tracker.touch(top_idx - 1);
        }
        let lowest_h = if top_accepts_unbarred {
            let lowest_bar =
                self.lowest_accepting_tentative_inner_above(unsat_top, top_idx, true, true);
            let min_idx = unsat_top.map_or(0, |u| u + 1);
            let search_start = match self.comma_sealed_inner.range(min_idx..top_idx).next_back() {
                Some(&cs_idx) => cs_idx + 1,
                None => min_idx,
            };
            let post_top_disallow = if search_start < top_idx {
                self.tentative_unsealed_disallow_max
                    .first_gt(search_start, top_idx, top_push_k + 1)
            } else {
                None
            };
            match (lowest_bar, post_top_disallow) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            }
        } else {
            self.lowest_accepting_tentative_inner_above(unsat_top, top_idx, is_bar, can_be_arms)
        };
        dec_or_pop_top(self, true);
        if let Some(h) = lowest_h {
            self.eof_tracker.touch(h);
            self.inplace_tentative_inner.insert(h);
            self.cs_tracker.touch(h);
            let mut h_is_disallow = false;
            if let MacroInnerOwner::ExpectDo {
                min_expr_start,
                bind_start,
                bar_kind: h_bk,
                tentative: Some((ref mut hb, _)),
                ref mut tentative_origin,
                ref mut had_stop_before_tent,
                ref mut ever_special,
                ..
            } = self.inner[h]
            {
                h_is_disallow = h_bk == BarBodyKind::Disallow;
                let entry_s = bind_start.or(min_expr_start);
                *hb = k;
                *tentative_origin = TentativeOrigin::UpgradedMulti;
                *ever_special = true;
                *had_stop_before_tent |= top_had_stop
                    || entry_s.is_some_and(|s| last_stop_delim.is_some_and(|d| d >= s));
            }
            if h_is_disallow && !self.comma_sealed_inner.contains(&h) {
                self.tentative_unsealed_disallow_max.set(h, k + 1);
            }
        }
        None
    }

    /// Resolves a non-expression `TokenTree::Block` at index `k` against the active
    /// `find_block_terminated_end` owner state, implementing multi-frame tentative
    /// cascade, mixed-kind shielding, and exact `comma_sealed` finalization in O(1)
    /// amortized time. Returns `Some(res)` when the outer macro call terminates.
    fn on_block(
        &mut self,
        k: usize,
        is_bar: bool,
        can_be_arms: bool,
        last_stop_delim: Option<usize>,
        mut cs_ctx: Option<CsCommitCtx<'_>>,
    ) -> Option<Option<usize>> {
        self.note_non_comma_mut(k);
        if self.outer_grammar_confirmed_steps > 0 && (is_bar || self.inner.is_empty()) {
            self.outer_inplace_tentative = true;
        }
        let pre_last_tent_nonbar = self.last_tent_nonbar_k;
        self.last_any_block_k = Some(k);
        if !is_bar {
            self.last_non_bar_block_k = Some(k);
        }

        let preserve_cs_on_bar = is_bar
            && self.reserve_outer_block
            && self.confirmed_second.is_some()
            && !self.outer_grammar_reserved
            && !self.waiting_eq
            && self.outer_tentative.is_some_and(|(_, cnt)| cnt == 1)
            && self.outer_comma_sealed.is_none()
            && self.unsat_inner.is_empty()
            && self.comma_sealed_inner.is_empty()
            && self.tentative_require_inner.is_empty()
            && self.outer_bar == BarBodyKind::Optional;
        let mut sealed_cascade_k: Option<usize> = None;
        let mut popped_preserving_cs = false;
        let mut finalized_any_tent = false;
        while !self.inner.is_empty() {
            let should_finalize = match self.inner.last() {
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Require,
                    tentative: Some(_),
                    ..
                }) => !is_bar && !can_be_arms && self.has_exposed_non_bar(),
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                }) => {
                    (is_bar && self.has_exposed_bar())
                        || (!is_bar
                            && (comma_sealed.is_some()
                                || sealed_cascade_k.is_some_and(|ck| t < ck)))
                }
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Optional,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                }) => {
                    !is_bar
                        && (comma_sealed.is_some() || sealed_cascade_k.is_some_and(|ck| t < ck))
                }
                _ => false,
            };
            if !should_finalize {
                break;
            }
            finalized_any_tent = true;
            if let Some(
                popped @ MacroInnerOwner::ExpectDo {
                    bar_kind,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                },
            ) = self.pop_inner_with_cs(!preserve_cs_on_bar)
            {
                let popped_idx = self.inner.len();
                if preserve_cs_on_bar {
                    popped_preserving_cs = true;
                }
                let was_sealed_pop = !is_bar
                    && (comma_sealed.is_some() || sealed_cascade_k.is_some_and(|ck| t < ck))
                    && bar_kind != BarBodyKind::Require;
                if (is_bar && bar_kind == BarBodyKind::Disallow) || was_sealed_pop {
                    self.try_record_popped_tentative_range(
                        popped,
                        popped_idx,
                        k,
                        pre_last_tent_nonbar,
                    );
                }
                if let Some((_, _, ck)) = comma_sealed {
                    if was_sealed_pop {
                        sealed_cascade_k = Some(sealed_cascade_k.map_or(ck, |p| p.max(ck)));
                    }
                }
            }
        }
        if !is_bar && finalized_any_tent {
            self.last_tent_nonbar_k = Some(k);
        }
        if popped_preserving_cs {
            self.cs_tracker.clamp_depth(self.inner.len());
        }
        if sealed_cascade_k.is_some() {
            if self.inner.is_empty() {
                self.cs_tracker.touch_outer();
            } else {
                self.cs_tracker.touch(self.inner.len() - 1);
            }
        }
        if !is_bar && self.inner.is_empty() {
            if let Some((t, _)) = self.outer_tentative {
                if self.outer_comma_sealed.is_some()
                    || sealed_cascade_k.is_some_and(|ck| t < ck)
                {
                    let res = if self.reserve_outer_block
                        && self.outer_tentative_from_grammar
                        && self.confirmed_second.is_none()
                    {
                        None
                    } else {
                        Some(t + 1)
                    };
                    return Some(res);
                }
            }
        }

        if !self.inner.is_empty() {
            match self.inner.last().copied() {
                Some(
                    top_owner @ MacroInnerOwner::ExpectDo {
                        min_expr_start,
                        bar_kind,
                        tentative: None,
                        ..
                    },
                ) => {
                    let rejected = (bar_kind == BarBodyKind::Disallow && is_bar)
                        || (bar_kind == BarBodyKind::Require
                            && min_expr_start.is_some()
                            && !can_be_arms);
                    if !rejected {
                        let popped_idx = self.inner.len() - 1;
                        self.try_record_popped_definite_end(
                            top_owner,
                            popped_idx,
                            k,
                            last_stop_delim,
                        );
                        self.pop_inner();
                    }
                }
                Some(MacroInnerOwner::ExpectDo {
                    tentative: Some(_), ..
                }) => {
                    return self.resolve_tentative_top(
                        k,
                        is_bar,
                        can_be_arms,
                        last_stop_delim,
                        pre_last_tent_nonbar,
                        cs_ctx,
                    );
                }
                Some(
                    MacroInnerOwner::HandleBeforeWith(_)
                    | MacroInnerOwner::BindBeforeEq { .. },
                )
                | None => {}
            }
            return None;
        }

        if self.waiting_eq
            || (self.outer_bar == BarBodyKind::Disallow && is_bar)
            || (self.outer_bar == BarBodyKind::Require
                && self.outer_tentative.is_some()
                && !is_bar
                && !can_be_arms)
        {
            return None;
        }
        if let Some((prev_t, cnt)) = self.outer_tentative {
            if self.reserve_outer_block
                && matches!(self.outer_bar, BarBodyKind::Optional | BarBodyKind::Disallow)
            {
                if !is_bar {
                    if let Some(prev_second) = self.confirmed_second {
                        if self.outer_grammar_reserved {
                            self.cs_tracker.touch_outer();
                            self.outer_tentative_from_grammar = false;
                            self.confirmed_second = Some(k);
                            if cnt > 1 {
                                self.outer_tentative = Some((prev_second, cnt - 1));
                            } else {
                                self.outer_tentative = Some((prev_second, 1));
                                self.outer_grammar_reserved = false;
                            }
                            return None;
                        }
                        if cnt > 1 {
                            self.outer_tentative = Some((prev_second, cnt - 1));
                            self.outer_tentative_from_grammar = false;
                            self.confirmed_second = Some(k);
                            self.cs_tracker.touch_outer();
                            return None;
                        }
                        if let Some(ref mut ctx) = cs_ctx {
                            self.cs_tracker
                                .commit_hits(ctx.cache, ctx.slice_len, ctx.mode);
                        }
                        return Some(Some(prev_second + 1));
                    }
                    self.cs_tracker.touch_outer();
                    if self.outer_grammar_reserved {
                        if cnt > 1 {
                            self.outer_tentative = Some((prev_t, cnt - 1));
                        } else {
                            self.outer_grammar_reserved = false;
                        }
                    }
                    self.confirmed_second = Some(k);
                    return None;
                } else if self.outer_grammar_reserved {
                    self.cs_tracker.touch_outer();
                    self.confirmed_second = Some(k);
                    if cnt > 1 {
                        self.outer_tentative = Some((prev_t, cnt - 1));
                    } else {
                        self.outer_grammar_reserved = false;
                    }
                    return None;
                } else if self.confirmed_second.is_some() {
                    if cnt > 1 {
                        self.outer_tentative = Some((prev_t, cnt - 1));
                        self.confirmed_second = Some(k);
                        self.cs_tracker.touch_outer();
                    }
                    return None;
                } else if cnt > 1 {
                    self.cs_tracker.touch_outer();
                    self.outer_tentative = Some((k, cnt - 1));
                    self.outer_tentative_from_grammar = false;
                    return None;
                }
            } else if cnt > 1 {
                self.cs_tracker.touch_outer();
                self.outer_ever_special = true;
                self.outer_tentative = Some((k, cnt - 1));
                self.outer_tentative_from_grammar = false;
                return None;
            }
        }
        self.cs_tracker.touch_outer();
        Some(Some(k + 1))
    }

    fn on_cond_bar(
        &mut self,
        k: usize,
        cond_blocks: Option<&[bool]>,
        last_tent_stop: Option<usize>,
    ) -> usize {
        if let Some(cb) = cond_blocks {
            return if cb.get(k).copied().unwrap_or(false) {
                k + 2
            } else {
                k + 1
            };
        }
        if self.outer_grammar_confirmed_steps > 0 {
            self.outer_inplace_tentative = true;
        }
        if !self.inner.is_empty() {
            let base_d = self.unsat_inner.last().map_or(0, |&u| u + 1);
            self.eof_tracker.mark_block_at(base_d);
            self.eof_tracker.mark_arm_or_bar_block_at(base_d);
        }
        if let Some(&MacroInnerOwner::ExpectDo {
            min_expr_start: Some(ms),
            bind_start,
            bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
            tentative: None,
            ..
        }) = self.inner.last()
        {
            let entry_s = bind_start.unwrap_or(ms);
            let had_stop = last_tent_stop.is_some_and(|d| d >= entry_s);
            self.mark_top_inner_tentative(k + 1, 1, TentativeOrigin::Cond, had_stop);
            return k + 2;
        }
        if matches!(
            self.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                tentative: Some(_),
                ..
            })
        ) {
            if let Some(&a) = self.unsat_inner.last() {
                if let MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(ms),
                    bind_start,
                    bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
                    tentative: None,
                    ..
                } = self.inner[a]
                {
                    let entry_s = bind_start.unwrap_or(ms);
                    let had_stop = last_tent_stop.is_some_and(|d| d >= entry_s);
                    self.mark_inner_tentative_at(
                        a,
                        k + 1,
                        1,
                        TentativeOrigin::Cond,
                        had_stop,
                        false,
                    );
                    if let MacroInnerOwner::ExpectDo {
                        ref mut ever_special,
                        ..
                    } = self.inner[a]
                    {
                        *ever_special = true;
                    }
                    return k + 2;
                }
            } else if !self.waiting_eq
                && self.outer_tentative.is_none()
                && matches!(self.outer_bar, BarBodyKind::Require | BarBodyKind::Optional)
            {
                self.note_non_comma_mut(k + 1);
                self.cs_tracker.touch_outer();
                self.outer_tentative = Some((k + 1, 1));
                self.outer_ever_special = true;
                return k + 2;
            }
            if matches!(
                self.inner.last(),
                Some(MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(_),
                    bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
                    tentative: Some(_),
                    ..
                })
            ) {
                return k + 2;
            }
        }
        if matches!(
            self.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                min_expr_start: None,
                bar_kind: BarBodyKind::Require,
                tentative: None,
                ..
            })
        ) {
            return k + 1;
        }
        if self.inner.is_empty()
            && !self.waiting_eq
            && matches!(self.outer_bar, BarBodyKind::Require | BarBodyKind::Optional)
        {
            if self.outer_tentative.is_none() {
                self.note_non_comma_mut(k + 1);
                self.cs_tracker.touch_outer();
                self.outer_tentative = Some((k + 1, 1));
            }
            return k + 2;
        }
        self.push_expect_do(None, None, BarBodyKind::Require, k);
        k + 1
    }

    /// Records per-block EOF-tracker masks before `on_block`, returning
    /// `(pre_len, pre_absorbed_tent_disallow)` so the caller can mark a
    /// non-bar non-arm tentative-Disallow pop cause after `on_block`.
    #[inline]
    fn record_block_eof_marks(&mut self, is_bar: bool, can_be_arms: bool) -> (usize, bool) {
        let pre_len = self.inner.len();
        let pre_absorbed_tent_disallow = pre_len >= 2
            && !is_bar
            && !can_be_arms
            && matches!(
                self.inner[pre_len - 1],
                MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((_, 1)),
                    comma_sealed: None,
                    ..
                }
            )
            && matches!(
                self.inner[pre_len - 2],
                MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(_),
                    bar_kind: BarBodyKind::Require,
                    tentative: None,
                    ..
                } | MacroInnerOwner::HandleBeforeWith(_)
                    | MacroInnerOwner::BindBeforeEq { .. }
            );
        if !self.inner.is_empty() {
            let u_opt = self.unsat_inner.last().copied();
            let base_d = u_opt.map_or(0, |u| u + 1);
            if pre_absorbed_tent_disallow {
                self.eof_tracker.mark_block_at_split(base_d, pre_len);
            } else {
                self.eof_tracker.mark_block_at(base_d);
            }
            let req_rejects_nonarm = !is_bar
                && !can_be_arms
                && u_opt.is_some_and(|u| {
                    matches!(
                        self.inner[u],
                        MacroInnerOwner::ExpectDo {
                            min_expr_start: Some(_),
                            bar_kind: BarBodyKind::Require,
                            tentative: None,
                            ..
                        } | MacroInnerOwner::HandleBeforeWith(_)
                            | MacroInnerOwner::BindBeforeEq { .. }
                    )
                });
            if !req_rejects_nonarm {
                self.eof_tracker.mark_arm_or_bar_block_at(base_d);
            }
            let disallow_rejects_bar = is_bar
                && (u_opt.is_some_and(|u| {
                    matches!(
                        self.inner[u],
                        MacroInnerOwner::ExpectDo {
                            bar_kind: BarBodyKind::Disallow,
                            tentative: None,
                            ..
                        } | MacroInnerOwner::HandleBeforeWith(_)
                            | MacroInnerOwner::BindBeforeEq { .. }
                    )
                }) || (u_opt.is_none()
                    && matches!(
                        self.inner.last(),
                        Some(MacroInnerOwner::ExpectDo {
                            bar_kind: BarBodyKind::Disallow,
                            tentative: Some(_),
                            ..
                        })
                    )
                    && !self.has_exposed_bar()));
            if !disallow_rejects_bar {
                self.eof_tracker.mark_nonbar_block_at(base_d);
            }
        }
        (pre_len, pre_absorbed_tent_disallow)
    }

    fn on_grammar_block(&mut self, gb: usize, last_tent_stop: Option<usize>) {
        if self.outer_grammar_confirmed_steps > 0 {
            self.outer_inplace_tentative = true;
        }
        if !self.inner.is_empty() {
            let base_d = self.unsat_inner.last().map_or(0, |&u| u + 1);
            self.eof_tracker.mark_block_at(base_d);
            self.eof_tracker.mark_nonbar_block_at(base_d);
        }
        if let Some(&MacroInnerOwner::ExpectDo {
            min_expr_start: Some(ms),
            bind_start,
            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
            tentative: None,
            ..
        }) = self.inner.last()
        {
            let entry_s = bind_start.unwrap_or(ms);
            let had_stop = last_tent_stop.is_some_and(|d| d >= entry_s);
            self.mark_top_inner_tentative(gb, 1, TentativeOrigin::Grammar, had_stop);
        } else if matches!(
            self.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                tentative: Some(_),
                ..
            })
        ) {
            if let Some(&a) = self.unsat_inner.last() {
                if let MacroInnerOwner::ExpectDo {
                    min_expr_start: Some(ms),
                    bind_start,
                    bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                    tentative: None,
                    ..
                } = self.inner[a]
                {
                    let entry_s = bind_start.unwrap_or(ms);
                    let had_stop = last_tent_stop.is_some_and(|d| d >= entry_s);
                    self.mark_inner_tentative_at(
                        a,
                        gb,
                        1,
                        TentativeOrigin::UpgradedMulti,
                        had_stop,
                        false,
                    );
                    if let MacroInnerOwner::ExpectDo {
                        ref mut ever_special,
                        ref mut grammar_inplace_gb,
                        ..
                    } = self.inner[a]
                    {
                        *ever_special = true;
                        *grammar_inplace_gb = Some(gb);
                    }
                } else {
                    self.inner_grammar_bypass_gb[a] = Some(gb);
                }
            } else if !self.waiting_eq
                && self.outer_tentative.is_none()
                && matches!(self.outer_bar, BarBodyKind::Disallow | BarBodyKind::Optional)
            {
                self.note_non_comma_mut(gb);
                self.cs_tracker.touch_outer();
                self.outer_tentative = Some((gb, 1));
                self.outer_tentative_from_grammar = true;
                self.outer_grammar_inplace_gb = Some(gb);
                self.outer_ever_special = true;
            } else if self.reserve_outer_block
                && !self.waiting_eq
                && self.outer_tentative.is_some()
                && self.confirmed_second.is_none()
                && self.outer_comma_sealed.is_none()
                && matches!(self.outer_bar, BarBodyKind::Disallow | BarBodyKind::Optional)
            {
                self.note_non_comma_mut(gb);
                self.cs_tracker.touch_outer();
                self.outer_tentative_from_grammar = false;
                self.outer_grammar_reserved = true;
                self.outer_grammar_inplace_gb = Some(gb);
                self.outer_ever_special = true;
            } else {
                self.outer_grammar_bypass_gb = Some(gb);
            }
        } else if self.inner.is_empty()
            && !self.waiting_eq
            && matches!(self.outer_bar, BarBodyKind::Disallow | BarBodyKind::Optional)
        {
            if self.outer_tentative.is_none() {
                self.note_non_comma_mut(gb);
                self.cs_tracker.touch_outer();
                self.outer_tentative = Some((gb, 1));
                self.outer_tentative_from_grammar = true;
            } else if self.reserve_outer_block
                && self.confirmed_second.is_none()
                && self.outer_comma_sealed.is_none()
            {
                self.note_non_comma_mut(gb);
                self.cs_tracker.touch_outer();
                self.outer_tentative_from_grammar = false;
                self.outer_grammar_reserved = true;
                self.outer_ever_special = true;
            }
        }
    }
}

fn sum_pending_inner(frames: &[MacroInnerOwner]) -> (usize, bool) {
    let mut pending_sum = 0usize;
    let mut merged_had_stop = false;
    for frame in frames {
        if let MacroInnerOwner::ExpectDo {
            tentative: Some((_, fc)),
            had_stop_before_tent: f_stop,
            ..
        } = *frame
        {
            merged_had_stop |= f_stop;
            pending_sum += fc;
        }
    }
    (pending_sum, merged_had_stop)
}

#[derive(Default)]
struct TermDelimState {
    last_else: Option<usize>,
    last_comma: Option<usize>,
    last_arrow: Option<usize>,
    last_hard_stop: Option<usize>,
    last_reserved_comma: Option<usize>,
}

impl TermDelimState {
    #[inline]
    fn apply_skipped(&mut self, opts: BlockTermOpts<'_>, skipped: SkippedDelimPos) {
        if let Some(ep) = skipped.last_else {
            self.last_else = Some(self.last_else.map_or(ep, |p| p.max(ep)));
            if opts.stop_at_else {
                self.last_hard_stop = Some(self.last_hard_stop.map_or(ep, |d| d.max(ep)));
            }
        }
        if let Some(cp) = skipped.last_comma {
            self.last_comma = Some(self.last_comma.map_or(cp, |p| p.max(cp)));
            if opts.stop_at_comma {
                self.last_hard_stop = Some(self.last_hard_stop.map_or(cp, |d| d.max(cp)));
            }
            if opts.reserve_outer_block {
                self.last_reserved_comma =
                    Some(self.last_reserved_comma.map_or(cp, |d| d.max(cp)));
            }
        }
        if let Some(ap) = skipped.last_arrow {
            self.last_arrow = Some(self.last_arrow.map_or(ap, |p| p.max(ap)));
            if opts.stop_at_arrow {
                self.last_hard_stop = Some(self.last_hard_stop.map_or(ap, |d| d.max(ap)));
            }
        }
    }

    #[inline]
    fn last_tent_stop(&self) -> Option<usize> {
        match (self.last_hard_stop, self.last_reserved_comma) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        }
    }

    #[inline]
    fn snapshot_after(&self, end: usize, start_pos: usize) -> SkippedDelimPos {
        SkippedDelimPos {
            end,
            last_else: self.last_else.filter(|&p| p > start_pos),
            last_comma: self.last_comma.filter(|&p| p > start_pos),
            last_arrow: self.last_arrow.filter(|&p| p > start_pos),
        }
    }
}

#[inline]
fn handle_with_reinterpreted_as_grammar(
    tokens: &[Spanned<TokenTree>],
    end: usize,
    caches: Option<&mut BlockTermCaches>,
) -> bool {
    if matches!(
        tokens.get(end).map(|t| &t.item),
        Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
    ) {
        return true;
    }
    end >= 2
        && matches!(&tokens[end - 2].item, TokenTree::Iden(w) if w == "grammar")
        && !(end >= 3 && matches!(&tokens[end - 3].item, TokenTree::Op(op, _) if op == "."))
        && matches!(tokens.get(end).map(|t| &t.item), Some(TokenTree::Block(_)))
        && macro_block_is_eligible_grammar_body_cached(
            tokens,
            end,
            caches.map(|c| &mut c.grammar_eligible_cache),
        )
}

#[inline]
fn advance_term_jump(
    c: &BlockTermCaches,
    st: &mut MacroBlockTermState,
    delims: &mut TermDelimState,
    opts: BlockTermOpts<'_>,
    k: usize,
    arg_start: usize,
    len: usize,
) -> usize {
    let skip_flags = st.jump_skip_flags(opts, k, arg_start);
    let (next_k, skipped) = c.next_skip_idx(k, len, skip_flags);
    if skipped.eq.is_some()
        || (opts.stop_at_comma && skipped.comma.is_some())
        || (opts.stop_at_else && skipped.else_pos.is_some())
        || (opts.stop_at_arrow && skipped.arrow.is_some())
    {
        st.comma_pop_tracker
            .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
    }
    if !st.inner.is_empty() {
        let base_d = st.unsat_inner.last().map_or(0, |&u| u + 1);
        if skipped.comma.is_some() {
            st.eof_tracker.sync();
            st.eof_tracker.mark_comma_at(base_d);
        }
        if skipped.eq.is_some() {
            st.eof_tracker.mark_eq_at(st.inner.len());
        }
        if skipped.else_pos.is_some() {
            st.eof_tracker.mark_else_at(base_d);
        }
    }
    delims.apply_skipped(
        opts,
        SkippedDelimPos {
            end: next_k,
            last_else: skipped.else_pos,
            last_comma: skipped.comma,
            last_arrow: skipped.arrow,
        },
    );
    next_k
}

/// Probes `actions <Label|Iden> for <Label|Iden>(.<Label|Iden>)* <Block>` at
/// `k`, returning `(is_header, read_len)` where `read_len > tokens.len()` iff
/// the outcome depended on reaching EOF before a disqualifying token.
#[inline]
fn actions_header_probe(tokens: &[Spanned<TokenTree>], k: usize) -> (bool, usize) {
    let len = tokens.len();
    let is_label_or_iden = |idx: usize| {
        matches!(
            &tokens[idx].item,
            TokenTree::Label(_) | TokenTree::Iden(_)
        )
    };
    if k + 1 >= len || !is_label_or_iden(k + 1) {
        return (false, k + 2);
    }
    if k + 2 >= len || !matches!(&tokens[k + 2].item, TokenTree::Iden(s) if s == "for") {
        return (false, k + 3);
    }
    if k + 3 >= len || !is_label_or_iden(k + 3) {
        return (false, k + 4);
    }
    let mut cur = k + 4;
    loop {
        if cur >= len {
            return (false, cur + 1);
        }
        let is_dot = matches!(
            &tokens[cur].item,
            TokenTree::Op(op, spacing)
                if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        );
        if !is_dot {
            let is_hdr = matches!(&tokens[cur].item, TokenTree::Block(_))
                && !macro_block_starts_with_bar(&tokens[cur].item);
            return (is_hdr, cur + 1);
        }
        if cur + 1 >= len || !is_label_or_iden(cur + 1) {
            return (false, cur + 2);
        }
        cur += 2;
    }
}

/// Processes a non-dot, non-field-op identifier token at index `k` inside
/// `find_block_terminated_end`, returning `Some(next_k)` when the caller loop
/// should jump directly to `next_k`.
#[inline]
fn step_term_ident_token(
    tokens: &[Spanned<TokenTree>],
    k: usize,
    word: &str,
    opts: BlockTermOpts<'_>,
    st: &mut MacroBlockTermState,
    delims: &mut TermDelimState,
    caches: &mut Option<&mut BlockTermCaches>,
) -> Option<usize> {
    let last_tent_stop = delims.last_tent_stop();
    let in_bind_before_eq = matches!(
        st.inner.last(),
        Some(MacroInnerOwner::BindBeforeEq { .. })
    ) || (st.inner.is_empty() && st.waiting_eq);
    match word {
        "handle" | "restart" => {
            if let Some(&skipped) = caches
                .as_deref()
                .and_then(|c| c.handle_with_end.get(&k))
                .filter(|e| e.end <= tokens.len())
            {
                st.note_read_len(skipped.end + 1);
                if !handle_with_reinterpreted_as_grammar(
                    tokens,
                    skipped.end,
                    caches.as_deref_mut(),
                ) {
                    delims.apply_skipped(opts, skipped);
                    st.push_expect_do(None, None, BarBodyKind::Require, k);
                    st.note_non_comma_mut(skipped.end);
                    return Some(skipped.end);
                }
            }
            st.note_non_comma_mut(k);
            st.push_inner(MacroInnerOwner::HandleBeforeWith(k));
        }
        "with" => {
            if let Some(h_pos) = st.on_with(k) {
                if let Some(c) = caches.as_deref_mut() {
                    c.handle_with_end
                        .insert(h_pos, delims.snapshot_after(k + 1, h_pos));
                }
            }
        }
        "if-let" | "when-match" => {
            let next_disq = match tokens.get(k + 1).map(|t| &t.item) {
                Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "," | "->") => true,
                Some(TokenTree::Iden(kw)) if matches!(kw.as_str(), "where" | "if") => {
                    st.note_read_len(k + 3);
                    !matches!(
                        tokens.get(k + 2).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | "::")
                    )
                }
                _ => false,
            };
            if !next_disq {
                if let Some(&skipped) = caches
                    .as_deref()
                    .and_then(|c| c.bind_eq_end.get(&k))
                    .filter(|e| e.end <= tokens.len())
                {
                    delims.apply_skipped(opts, skipped);
                    st.push_expect_do(
                        Some(skipped.end),
                        Some(k + 1),
                        BarBodyKind::Disallow,
                        k,
                    );
                    st.note_non_comma_mut(skipped.end);
                    return Some(skipped.end);
                }
                st.note_non_comma_mut(k);
                st.push_inner(MacroInnerOwner::BindBeforeEq {
                    bind_start: k + 1,
                    kw_pos: k,
                    saved_unmatched_with: st.unmatched_with_count,
                });
            }
        }
        "if" => {
            if !in_bind_before_eq {
                if !st.inner.is_empty() {
                    st.eof_tracker.mark_if_at(st.inner.len());
                }
                st.push_expect_do(Some(k + 1), None, BarBodyKind::Disallow, k);
            } else if let Some(top) = st.inner.len().checked_sub(1) {
                st.eof_tracker.touch(top);
            }
        }
        "match" => {
            st.push_expect_do(Some(k + 1), None, BarBodyKind::Require, k);
        }
        "when-pipe" | "some-pipe" => {
            st.push_expect_do(Some(k + 1), None, BarBodyKind::Optional, k);
        }
        "cond" => {
            if tokens
                .get(k + 1)
                .is_some_and(|t| macro_block_starts_with_bar(&t.item))
            {
                let simple_top_cond = matches!(
                    st.inner.last(),
                    Some(MacroInnerOwner::ExpectDo {
                        min_expr_start: Some(_),
                        bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
                        tentative: None,
                        ..
                    })
                );
                if simple_top_cond {
                    st.comma_pop_tracker
                        .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                } else {
                    st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                }
                return Some(st.on_cond_bar(k, opts.cond_blocks, last_tent_stop));
            }
        }
        "grammar" => {
            let gb = if matches!(
                tokens.get(k + 1).map(|t| &t.item),
                Some(TokenTree::Block(_))
            ) {
                Some(k + 1)
            } else if matches!(
                tokens.get(k + 1).map(|t| &t.item),
                Some(TokenTree::Label(_) | TokenTree::Iden(_))
            ) {
                st.note_read_len(k + 3);
                matches!(
                    tokens.get(k + 2).map(|t| &t.item),
                    Some(TokenTree::Block(_))
                )
                .then_some(k + 2)
            } else {
                None
            };
            if let Some(gb) = gb {
                let grammar_cache = caches
                    .as_deref_mut()
                    .map(|c| &mut c.grammar_eligible_cache);
                if macro_block_is_eligible_grammar_body_cached(tokens, gb, grammar_cache) {
                    let simple_top_grammar = matches!(
                        st.inner.last(),
                        Some(MacroInnerOwner::ExpectDo {
                            min_expr_start: Some(_),
                            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                            tentative: None,
                            ..
                        })
                    );
                    if simple_top_grammar {
                        st.comma_pop_tracker
                            .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                    } else {
                        st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                    }
                    st.on_grammar_block(gb, last_tent_stop);
                    return Some(gb + 1);
                }
            }
        }
        "actions" => {
            let (is_hdr, read_len) = actions_header_probe(tokens, k);
            st.note_read_len(read_len);
            if read_len > tokens.len() {
                st.comma_pop_tracker.flush_all(k, &mut st.range_records);
            }
            if (is_hdr || read_len > tokens.len()) && read_len > st.max_actions_read_len {
                st.max_actions_read_len = read_len;
            }
            if is_hdr {
                st.push_expect_do(None, None, BarBodyKind::Disallow, k);
            }
        }
        "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
            st.push_expect_do(None, None, BarBodyKind::Require, k);
        }
        "module" => {
            st.push_expect_do(None, None, BarBodyKind::Disallow, k);
        }
        _ => {}
    }
    None
}

fn find_block_terminated_end(
    tokens: &[Spanned<TokenTree>],
    arg_start: usize,
    opts: BlockTermOpts<'_>,
    mut caches: Option<&mut BlockTermCaches>,
) -> Option<usize> {
    if arg_start >= tokens.len() {
        return None;
    }
    let cache_key = block_end_cache_key(tokens.len(), arg_start, opts);
    let range_mode = block_term_range_mode_bits(opts);
    if let Some(c) = caches.as_deref() {
        if let Some(&(res_end, decided_len)) = c.definite_end_cache.get(&(arg_start, range_mode)) {
            if tokens.len() >= decided_len {
                return Some(res_end);
            }
        }
        if !opts.reserve_outer_block {
            if let Some(&(res, min_len, max_len)) =
                c.tentative_range_cache.get(&(arg_start, range_mode))
            {
                if tokens.len() >= min_len && tokens.len() <= max_len {
                    return res;
                }
            }
        }
        if let Some(&cached) = c.block_end_cache.get(&cache_key) {
            return cached;
        }
    }
    if let Some(c) = caches.as_deref_mut() {
        c.ensure_next_interesting(tokens);
    }

    let mut st = MacroBlockTermState::new(opts, tokens.len());
    let mut expr_start = arg_start;
    let mut delims = TermDelimState::default();
    let mut probe = BlockTermProbeState::new(cache_key);
    let mut hit_inner_eof = false;

    let mut k = arg_start;
    while k < tokens.len() {
        if let Some(c) = caches.as_deref() {
            let next_k = advance_term_jump(c, &mut st, &mut delims, opts, k, arg_start, tokens.len());
            if next_k >= tokens.len() {
                break;
            }
            k = next_k;
        }
        let tok = &tokens[k];
        let prev_is_dot =
            k > arg_start && matches!(&tokens[k - 1].item, TokenTree::Op(op, _) if op == ".");
        let is_any_comma = matches!(&tok.item, TokenTree::Op(op, _) if op == ",");
        let is_any_arrow = matches!(&tok.item, TokenTree::Op(op, _) if op == "->");
        let clean_pos_ok = !matches!(tok.item, TokenTree::Block(_))
            && !prev_is_dot
            && (k == 0 || !matches!(&tokens[k - 1].item, TokenTree::Op(op, _) if op == "."));
        if clean_pos_ok {
            if let Some(c) = caches.as_deref_mut() {
                match st.probe_clean_caches(c, k, is_any_comma, opts, &mut probe) {
                    BlockTermCacheProbe::Continue => {}
                    BlockTermCacheProbe::HitInnerEof => {
                        st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                        hit_inner_eof = true;
                        break;
                    }
                    BlockTermCacheProbe::Return(res) => {
                        st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                        c.flush_range_records(opts, &st, tokens.len());
                        return res;
                    }
                }
            }
        }

        let is_any_else =
            !prev_is_dot && matches!(&tok.item, TokenTree::Iden(kw) if kw == "else");
        if is_any_comma {
            delims.last_comma = Some(k);
        }
        if is_any_else {
            delims.last_else = Some(k);
            if !st.inner.is_empty() {
                let base_d = st.unsat_inner.last().map_or(0, |&u| u + 1);
                st.eof_tracker.mark_else_at(base_d);
            }
        }
        if is_any_arrow {
            delims.last_arrow = Some(k);
        }
        let is_comma_stop = (opts.stop_at_comma
            || (opts.reserve_outer_block
                && (st.confirmed_second.is_some() || st.outer_tentative.is_some())))
            && is_any_comma;
        let is_else_stop = opts.stop_at_else && is_any_else;
        let is_arrow_stop = opts.stop_at_arrow && is_any_arrow;
        if (opts.stop_at_comma && is_any_comma) || is_else_stop || is_arrow_stop {
            st.comma_pop_tracker
                .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
            delims.last_hard_stop = Some(k);
        }
        if opts.reserve_outer_block && is_any_comma {
            delims.last_reserved_comma = Some(k);
        }
        let last_tent_stop = delims.last_tent_stop();

        let top_is_tent_require = matches!(
            st.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Require,
                tentative: Some(_),
                ..
            })
        );
        if st.unsat_inner.is_empty() {
            if is_comma_stop
                && (!st.waiting_eq || k == arg_start)
                && !(top_is_tent_require && st.outer_tentative.is_some())
            {
                let res = if opts.reserve_outer_block {
                    if st.outer_tentative_from_grammar && st.confirmed_second.is_none() {
                        None
                    } else {
                        st.outer_tentative.map(|(t, _)| t + 1)
                    }
                } else {
                    st.outer_tentative.map(|(t, _)| t + 1).or(Some(k))
                };
                if res.is_none() {
                    if let Some(c) = caches.as_deref_mut() {
                        probe.commit_none(c);
                    }
                }
                if st.can_commit_confirmed_second(opts) {
                    if let Some(c) = caches.as_deref_mut() {
                        st.cs_tracker.commit_safe(
                            &mut c.confirmed_second_safe_cache,
                            tokens.len(),
                            confirmed_second_mode_bits(&st, opts),
                        );
                    }
                }
                let prop = if st.handle_before_with_count == 0
                    && !st.waiting_eq
                    && (!opts.reserve_outer_block || st.confirmed_second.is_none())
                {
                    if !opts.stop_at_comma && opts.reserve_outer_block {
                        TentativeCacheProp::ReservedOnly
                    } else {
                        TentativeCacheProp::All
                    }
                } else {
                    TentativeCacheProp::None
                };
                if let (Some(res_end), Some(c)) = (res, caches.as_deref_mut()) {
                    st.record_definite_end_if_sound(c, arg_start, range_mode, res_end, k);
                }
                st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                propagate_block_end_cache(caches, cache_key, opts, res, &st, prop, None);
                return res;
            }
            if is_else_stop || (is_arrow_stop && st.outer_tentative.is_some()) {
                let res = st.outer_tentative.map(|(t, _)| t + 1).or(Some(k));
                if st.can_commit_confirmed_second(opts) {
                    if let Some(c) = caches.as_deref_mut() {
                        st.cs_tracker.commit_safe(
                            &mut c.confirmed_second_safe_cache,
                            tokens.len(),
                            confirmed_second_mode_bits(&st, opts),
                        );
                    }
                }
                if let (Some(res_end), Some(c)) = (res, caches.as_deref_mut()) {
                    st.record_definite_end_if_sound(c, arg_start, range_mode, res_end, k);
                }
                let prop = if st.handle_before_with_count == 0
                    && !st.waiting_eq
                    && !opts.reserve_outer_block
                {
                    TentativeCacheProp::All
                } else {
                    TentativeCacheProp::None
                };
                st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                propagate_block_end_cache(caches, cache_key, opts, res, &st, prop, None);
                return res;
            }
        }

        match &tok.item {
            TokenTree::Block(_) => {
                st.eof_tracker.sync();
                let is_top_expr_block = if let Some(&MacroInnerOwner::ExpectDo {
                    min_expr_start,
                    ..
                }) = st.inner.last()
                {
                    min_expr_start == Some(k)
                        || (min_expr_start.is_some()
                            && k > arg_start
                            && is_block_prefix_at(tokens, k - 1))
                } else if st.inner.is_empty() && !st.waiting_eq {
                    k == expr_start || (k > arg_start && is_block_prefix_at(tokens, k - 1))
                } else {
                    false
                };
                if is_top_expr_block {
                    st.comma_pop_tracker
                        .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                    if !st.inner.is_empty() {
                        let d = st.inner.len();
                        st.eof_tracker.mark_block_at(d);
                        st.eof_tracker.mark_arm_or_bar_block_at(d);
                        st.eof_tracker.mark_nonbar_block_at(d);
                    }
                    k += 1;
                    continue;
                }

                let is_bar = macro_block_starts_with_bar(&tok.item);
                let can_be_arms =
                    is_bar || crate::compiler::parse::block_can_be_match_arms(&tok.item);
                let simple_bar_pop_req = is_bar
                    && matches!(
                        st.inner.last(),
                        Some(MacroInnerOwner::ExpectDo {
                            bar_kind: BarBodyKind::Require,
                            tentative: None,
                            ..
                        })
                    );
                let simple_nonbar_pop = !is_bar
                    && match st.inner.last() {
                        Some(MacroInnerOwner::ExpectDo {
                            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                            tentative: None,
                            ..
                        }) => true,
                        Some(MacroInnerOwner::ExpectDo {
                            min_expr_start,
                            bar_kind: BarBodyKind::Require,
                            tentative: None,
                            ..
                        }) => min_expr_start.is_none() || can_be_arms,
                        _ => false,
                    };
                if !is_bar {
                    if simple_nonbar_pop {
                        st.comma_pop_tracker
                            .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                    } else {
                        st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                    }
                } else if !simple_bar_pop_req {
                    st.comma_pop_tracker
                        .flush_optional_all(k, &mut st.range_records);
                    st.comma_pop_tracker
                        .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                }
                let (pre_len, pre_absorbed_tent_disallow) =
                    st.record_block_eof_marks(is_bar, can_be_arms);
                let cs_mode = confirmed_second_mode_bits(&st, opts);
                let cs_ctx = caches.as_deref_mut().map(|c| CsCommitCtx {
                    cache: &mut c.confirmed_second_safe_cache,
                    slice_len: tokens.len(),
                    mode: cs_mode,
                });
                if let Some(done) = st.on_block(k, is_bar, can_be_arms, last_tent_stop, cs_ctx) {
                    st.comma_pop_tracker.flush_all(k, &mut st.range_records);
                    if let Some(c) = caches.as_deref_mut() {
                        c.flush_range_records(opts, &st, tokens.len());
                        if let Some(res_end) = done {
                            st.record_definite_end_if_sound(c, arg_start, range_mode, res_end, k);
                        }
                    }
                    return done;
                }
                if simple_bar_pop_req {
                    st.comma_pop_tracker.on_simple_bar_pop_req(
                        pre_len,
                        st.inner.len(),
                        k,
                        &mut st.range_records,
                    );
                } else if is_bar {
                    st.comma_pop_tracker
                        .flush_at_or_above(st.inner.len(), k, &mut st.range_records);
                }
                if pre_absorbed_tent_disallow && st.inner.len() + 1 == pre_len {
                    st.eof_tracker
                        .mark_tent_pop_cause(TentPopCause::NonBarNonArm);
                }
            }
            TokenTree::Op(op, _) if op == "," => {
                st.on_comma(
                    opts.stop_at_comma || opts.reserve_outer_block,
                    k,
                    delims.last_hard_stop,
                );
            }
            TokenTree::Op(op, _) if op == "=" => {
                if let Some(kw_pos) = st.on_eq(k, &mut expr_start) {
                    if let Some(c) = caches.as_deref_mut() {
                        c.bind_eq_end
                            .insert(kw_pos, delims.snapshot_after(k + 1, kw_pos));
                    }
                }
            }
            TokenTree::Iden(s) if !prev_is_dot => {
                st.note_read_len(k + 2);
                let next_is_field_op = matches!(
                    tokens.get(k + 1).map(|t| &t.item),
                    Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
                );
                if !next_is_field_op {
                    if let Some(next_k) = step_term_ident_token(
                        tokens,
                        k,
                        s.as_str(),
                        opts,
                        &mut st,
                        &mut delims,
                        &mut caches,
                    ) {
                        k = next_k;
                        continue;
                    }
                }
            }
            _ => {}
        }
        k += 1;
    }
    let res = if opts.reserve_outer_block
        && st.outer_tentative_from_grammar
        && st.confirmed_second.is_none()
    {
        None
    } else {
        st.outer_tentative.map(|(t, _)| t + 1)
    };
    if !hit_inner_eof {
        st.comma_pop_tracker
            .flush_all(tokens.len(), &mut st.range_records);
    }
    if let Some(c) = caches.as_deref_mut() {
        if st.outer_tentative.is_none() || !st.unsat_inner.is_empty() {
            st.eof_tracker
                .commit(&mut c.inner_eof_cache, tokens.len(), opts.cond_blocks.is_some());
        }
        if st.can_commit_confirmed_second(opts) {
            st.cs_tracker.commit_safe(
                &mut c.confirmed_second_safe_cache,
                tokens.len(),
                confirmed_second_mode_bits(&st, opts),
            );
        }
        if res.is_none() {
            probe.commit_none(c);
        }
        if hit_inner_eof {
            c.flush_range_records(opts, &st, tokens.len());
            c.block_end_cache.insert(cache_key, res);
            return res;
        }
    }
    let prop = if st.unsat_inner.is_empty()
        && st.handle_before_with_count == 0
        && !st.waiting_eq
        && (!opts.reserve_outer_block || st.confirmed_second.is_none())
    {
        TentativeCacheProp::All
    } else {
        TentativeCacheProp::None
    };
    let last_tent_stop = delims.last_tent_stop();
    let has_block_after_stop = match (last_tent_stop, st.inner.is_empty()) {
        (Some(d), false) => {
            let last_blk = match caches.as_deref_mut() {
                Some(c) => c.last_block_idx(tokens),
                None => tokens
                    .iter()
                    .rposition(|t| matches!(t.item, TokenTree::Block(_))),
            };
            last_blk.is_some_and(|b| b > d)
        }
        _ => false,
    };
    propagate_block_end_cache(
        caches,
        cache_key,
        opts,
        res,
        &st,
        prop,
        Some(EofStopInfo {
            last_tent_stop,
            last_hard_stop: delims.last_hard_stop,
            has_block_after_stop,
            saw_unmatched_with: st.unmatched_with_count > 0,
        }),
    );
    res
}

fn find_macro_arg_end(
    name: &str,
    tokens: &[Spanned<TokenTree>],
    arg_start: usize,
    stop: MacroArgStop,
    caches: Option<&mut BlockTermCaches>,
    cond_blocks: Option<&[bool]>,
) -> usize {
    match macro_syntax_kind(name) {
        MacroSyntaxKind::Default => tokens[arg_start..]
            .iter()
            .enumerate()
            .position(|(rel, t)| {
                let prev_is_dot = rel > 0
                    && matches!(&tokens[arg_start + rel - 1].item, TokenTree::Op(op, _) if op == ".");
                matches!(
                    &t.item,
                    TokenTree::Op(op, _)
                        if op == "|>"
                            || op == "|?>"
                            || (stop.comma && op == ",")
                            || (stop.where_guard
                                && matches!(
                                    op.as_str(),
                                    "->" | "=" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "~~"
                                ))
                ) || (!prev_is_dot
                    && matches!(
                        &t.item,
                        TokenTree::Iden(kw)
                            if (stop.else_kw && kw == "else")
                                || (stop.where_guard && matches!(kw.as_str(), "and" | "or"))
                    ))
            })
            .map(|rel| arg_start + rel)
            .unwrap_or(tokens.len()),
        MacroSyntaxKind::DiscardAll => tokens[arg_start..]
            .iter()
            .enumerate()
            .position(|(rel, t)| {
                let prev_is_dot = rel > 0
                    && matches!(&tokens[arg_start + rel - 1].item, TokenTree::Op(op, _) if op == ".");
                matches!(
                    &t.item,
                    TokenTree::Op(op, _)
                        if (stop.comma && op == ",")
                            || (stop.where_guard && matches!(op.as_str(), "->" | "="))
                ) || (stop.else_kw && !prev_is_dot && matches!(&t.item, TokenTree::Iden(kw) if kw == "else"))
            })
            .map(|rel| arg_start + rel)
            .unwrap_or(tokens.len()),
        MacroSyntaxKind::BlockTerminated => find_block_terminated_end(
            tokens,
            arg_start,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: stop.comma,
                stop_at_else: stop.else_kw,
                stop_at_arrow: stop.where_guard,
                reserve_outer_block: false,
                cond_blocks,
            },
            caches,
        )
        .unwrap_or(tokens.len()),
        MacroSyntaxKind::ConditionalBind => find_block_terminated_end(
            tokens,
            arg_start,
            BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: stop.comma,
                stop_at_else: stop.else_kw,
                stop_at_arrow: stop.where_guard,
                reserve_outer_block: false,
                cond_blocks,
            },
            caches,
        )
        .unwrap_or(tokens.len()),
    }
}

fn find_if_cond_macro_end(
    name: &str,
    tokens: &[Spanned<TokenTree>],
    arg_start: usize,
    caches: Option<&mut BlockTermCaches>,
    default_stop_cursor: Option<&mut Option<(usize, Option<usize>)>>,
    cond_blocks: Option<&[bool]>,
) -> Option<usize> {
    match macro_syntax_kind(name) {
        MacroSyntaxKind::BlockTerminated => find_block_terminated_end(
            tokens,
            arg_start,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks,
            },
            caches,
        ),
        MacroSyntaxKind::ConditionalBind => find_block_terminated_end(
            tokens,
            arg_start,
            BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks,
            },
            caches,
        ),
        MacroSyntaxKind::Default | MacroSyntaxKind::DiscardAll => {
            if let Some(Some((prev_from, prev_stop))) = default_stop_cursor.as_deref() {
                if arg_start >= *prev_from {
                    match *prev_stop {
                        None => return None,
                        Some(s) if s >= arg_start => return Some(s),
                        Some(_) => {}
                    }
                }
            }
            let found = tokens[arg_start..]
                .iter()
                .enumerate()
                .position(|(rel, t)| {
                    let idx = arg_start + rel;
                    let prev_is_dot = idx > 0
                        && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                    matches!(&t.item, TokenTree::Block(_))
                        || (!prev_is_dot
                            && matches!(&t.item, TokenTree::Iden(kw) if matches!(kw.as_str(), "and" | "or")))
                        || matches!(
                            &t.item,
                            TokenTree::Op(op, _)
                                if matches!(
                                    op.as_str(),
                                    "->" | "|>" | "|?>" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "~~"
                                )
                        )
                })
                .map(|rel| arg_start + rel);
            if let Some(cursor) = default_stop_cursor {
                *cursor = Some((arg_start, found));
            }
            found
        }
    }
}

/// Finds the end of a `Default` macro call inside a pre-sliced `cond` arm
/// condition (`<cond_slice> -> <body>`). Unlike `if <cond> do ... end`, no
/// enclosing body `Block` follows `<cond_slice>`, so `TokenTree::Block(_)` is
/// allowed as an argument (e.g. `run-blk do true end`, `my-not if true do ... end`).
fn find_cond_expr_default_macro_end(tokens: &[Spanned<TokenTree>], arg_start: usize) -> usize {
    tokens[arg_start..]
        .iter()
        .enumerate()
        .position(|(rel, t)| {
            let idx = arg_start + rel;
            let prev_is_dot =
                idx > 0 && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
            (!prev_is_dot
                && matches!(&t.item, TokenTree::Iden(kw) if matches!(kw.as_str(), "and" | "or")))
                || matches!(
                    &t.item,
                    TokenTree::Op(op, _)
                        if matches!(
                            op.as_str(),
                            "->" | "|>" | "|?>" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "~~"
                        )
                )
        })
        .map(|rel| arg_start + rel)
        .unwrap_or(tokens.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        common::Source,
        compiler::{Lexer, Parser, Reader},
    };

    fn read_src(src: &str) -> Spanned<TokenTree> {
        let tokens = Lexer::lex(Source::source(src)).expect("source should lex");
        Reader::read(tokens).expect("tokens should read")
    }

    fn eval_expanded(tree: Spanned<TokenTree>) -> Data {
        let lambda = compile_token_tree(tree).expect("expanded tree should compile");
        Fiber::init(Closure::wrap(lambda))
            .eval()
            .expect("compiled closure should evaluate")
    }

    fn assert_two_field_spanned_records(data: &Data) {
        match data {
            Data::Record(map) => {
                let keys: Vec<&str> = map.keys().map(|k| -> &str { k }).collect();
                assert_eq!(
                    keys,
                    vec!["item", "span"],
                    "encoded Spanned-Token record must have exactly `item` and `span` fields, got {:?}",
                    keys
                );
                assert!(
                    matches!(map.get("span"), Some(Data::Integer(id)) if *id >= 0),
                    "encoded span field must be a non-negative integer handle"
                );
                assert_two_field_spanned_records(map.get("item").expect("item field present"));
            }
            Data::Label(lbl) => match lbl.0.as_str() {
                "Block" | "Brace" => {
                    if let Data::List(lines) = &lbl.1 {
                        for line in lines.iter() {
                            if let Data::List(toks) = line {
                                for tok in toks.iter() {
                                    assert_two_field_spanned_records(tok);
                                }
                            }
                        }
                    }
                }
                "List" | "Set" | "Form" | "Fn-Form" => {
                    if let Data::List(items) = &lbl.1 {
                        for item in items.iter() {
                            assert_two_field_spanned_records(item);
                        }
                    }
                }
                _ => {}
            },
            Data::List(items) => {
                for item in items.iter() {
                    assert_two_field_spanned_records(item);
                }
            }
            _ => {}
        }
    }

    fn collect_encoded_ops(data: &Data, out: &mut Vec<(String, String)>) {
        match data {
            Data::Record(map) => {
                if let Some(item) = map.get("item") {
                    collect_encoded_ops(item, out);
                }
            }
            Data::Label(lbl) => match lbl.0.as_str() {
                "Op" | "Op-Prefix" | "Op-Tight" | "Op-Postfix" => {
                    if let Data::String(op) = &lbl.1 {
                        out.push((lbl.0.clone(), op.as_str().to_string()));
                    }
                }
                "Block" | "Brace" => {
                    if let Data::List(lines) = &lbl.1 {
                        for line in lines.iter() {
                            if let Data::List(toks) = line {
                                for tok in toks.iter() {
                                    collect_encoded_ops(tok, out);
                                }
                            }
                        }
                    }
                }
                "List" | "Set" | "Form" | "Fn-Form" => {
                    if let Data::List(items) = &lbl.1 {
                        for item in items.iter() {
                            collect_encoded_ops(item, out);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    #[test]
    fn private_dunder_macros_work_internally_without_leaking_from_open_units() {
        let unit_src = r#"
macro __make-variadic = [fallback] -> quote do
    [..args] -> match args do
        | [] -> $fallback
        | [first, .._] -> first
    end
end

macro __emit-const = [n] -> quote do Lit $n end

macro pick-or-default = __make-variadic (Lit 99)
macro direct-var = [..args] -> match args do
    | [] -> Lit 7
    | [x, .._] -> x
end
macro answer = [] -> __emit-const 42
macro fixed-one = [x] -> x
1
"#;
        let (_, exported) =
            Expander::expand_with_env(read_src(unit_src), &MacroModule::default())
                .expect("open unit with private __* helper macros should expand");

        assert!(
            !exported.macros.contains_key("__make-variadic"),
            "private __make-variadic helper macro must not leak into MacroModule"
        );
        assert!(
            !exported.macros.contains_key("__emit-const"),
            "private __emit-const helper macro must not leak into MacroModule"
        );
        assert!(exported.macros.contains_key("pick-or-default"));
        assert!(exported.macros.contains_key("direct-var"));
        assert!(exported.macros.contains_key("answer"));
        assert!(exported.macros.contains_key("fixed-one"));

        assert!(
            exported.macros["pick-or-default"].accepts_zero_args,
            "factory-expanded [..args] -> ... macro should record accepts_zero_args = true"
        );
        assert!(
            exported.macros["direct-var"].accepts_zero_args,
            "direct [..args] -> ... macro should record accepts_zero_args = true"
        );
        assert!(exported.macros["answer"].accepts_zero_args);
        assert!(!exported.macros["fixed-one"].accepts_zero_args);

        // Downstream consumer can invoke the exported macros (including bare zero-arg calls).
        let user_src = r#"
a = pick-or-default
b = pick-or-default 12 34
c = direct-var
d = answer
(a, b, c, d)
"#;
        let (expanded_user, _) = Expander::expand_with_env(read_src(user_src), &exported)
            .expect("downstream code using exported macros should expand");
        assert_eq!(
            eval_expanded(expanded_user),
            Data::tuple(vec![
                Data::Integer(99),
                Data::Integer(12),
                Data::Integer(7),
                Data::Integer(42),
            ])
        );

        // Downstream consumer cannot invoke private __* helpers (they do not expand).
        let leak_src = "__emit-const 10\n";
        let (expanded_leak, _) = Expander::expand_with_env(read_src(leak_src), &exported)
            .expect("unrecognized name stays unexpanded during Expander pass");
        assert!(
            compile_token_tree(expanded_leak).is_err(),
            "private __emit-const macro must not be callable from downstream user code"
        );
    }

    #[test]
    fn encode_spanned_tree_emits_two_field_records_and_matches_quote_op_variants() {
        let src = r#"
x = -5 + +3
y = rec.name
z = map .name xs
bad-post = a- b
pipe-val = a |> f |?> g
pat-line = [a, ..rest] -> match x do
    | 1 -> y
end
"#;
        let tree = read_src(src);
        let mut span_table = Vec::new();
        let encoded = encode_spanned_tree(&tree, &mut span_table);

        assert_two_field_spanned_records(&encoded);

        let mut ops = Vec::new();
        collect_encoded_ops(&encoded, &mut ops);

        assert!(ops.contains(&("Op".to_string(), "=".to_string())));
        assert!(ops.contains(&("Op-Prefix".to_string(), "-".to_string())));
        assert!(ops.contains(&("Op".to_string(), "+".to_string())));
        assert!(ops.contains(&("Op-Prefix".to_string(), "+".to_string())));
        assert!(ops.contains(&("Op-Tight".to_string(), ".".to_string())));
        assert!(ops.contains(&("Op-Prefix".to_string(), ".".to_string())));
        assert!(ops.contains(&("Op-Postfix".to_string(), "-".to_string())));
        assert!(ops.contains(&("Op".to_string(), "|>".to_string())));
        assert!(ops.contains(&("Op".to_string(), "|?>".to_string())));
        assert!(ops.contains(&("Op".to_string(), ",".to_string())));
        assert!(ops.contains(&("Op".to_string(), "..".to_string())));
        assert!(ops.contains(&("Op".to_string(), "->".to_string())));
        assert!(ops.contains(&("Op".to_string(), "|".to_string())));

        // Non-spacing-sensitive operators must always encode with `Op`.
        for (tag, op) in &ops {
            if matches!(op.as_str(), "," | ".." | "=" | "|" | "->") {
                assert_eq!(
                    tag, "Op",
                    "non-spacing-sensitive op `{}` must encode as `Op`, got `{}`",
                    op, tag
                );
            }
        }
    }

    #[test]
    fn encode_decode_round_trip_preserves_operator_spacing_and_rejects_spaced_dot() {
        // Direct encode -> decode spacing checks for Prefix, Tight, Spaced, Postfix, and Synthetic.
        let src = Source::source("-5");
        let call_span = Span::point(&src, 0);
        let samples = [
            ("-", OpSpacing::Prefix),
            (".", OpSpacing::Tight),
            ("+", OpSpacing::Spaced),
            (".", OpSpacing::Spaced),
            ("-", OpSpacing::Postfix),
            ("-", OpSpacing::Synthetic),
            (":=", OpSpacing::Prefix),
        ];
        for (op_text, expected_spacing) in samples {
            let mut span_table = Vec::new();
            let node = Spanned::new(
                TokenTree::Op(op_text.to_string(), expected_spacing),
                call_span.clone(),
            );
            let encoded = encode_spanned_tree(&node, &mut span_table);
            assert_two_field_spanned_records(&encoded);
            let expects_sidecar =
                !expected_spacing.is_synthetic() && op_variant_tag(op_text, expected_spacing) == "Op";
            assert_eq!(
                span_table[0].op.is_some(),
                expects_sidecar,
                "span_table op sidecar presence mismatch for ({:?}, {:?})",
                op_text,
                expected_spacing
            );
            let mut remaining = 64usize;
            let raw = decode_raw_tree(
                encoded,
                &span_table,
                &call_span,
                false,
                &mut remaining,
                0,
            )
            .expect("encoded operator should decode cleanly");
            match raw.kind {
                RawKind::Op(ref got_op, got_spacing) => {
                    assert_eq!(got_op, op_text);
                    assert_eq!(
                        got_spacing, expected_spacing,
                        "spacing mismatch for operator `{}`",
                        op_text
                    );
                }
                other => panic!("expected RawKind::Op, got {:?}", other),
            }
        }

        // Borrowing an identifier's span for a newly synthesized `Op "-"` keeps OpSpacing::Synthetic.
        {
            let mut span_table = Vec::new();
            let iden_node = Spanned::new(TokenTree::Iden("x".to_string()), call_span.clone());
            let _ = encode_spanned_tree(&iden_node, &mut span_table);
            let mut fields = BTreeMap::new();
            fields.insert("item".into(), Data::label("Op", Data::string("-")));
            fields.insert("span".into(), Data::Integer(0));
            let mut remaining = 64usize;
            let raw = decode_raw_tree(
                Data::record(fields),
                &span_table,
                &call_span,
                false,
                &mut remaining,
                0,
            )
            .expect("borrowed-span Op should decode");
            assert!(matches!(raw.kind, RawKind::Op(ref s, OpSpacing::Synthetic) if s == "-"));
        }

        // End-to-end expansion + parse check through an identity macro.
        let ok_src = r#"
record Box = { val :: Int }
macro id-mac = [e] -> e
macro synth-neg = [x] -> Form [Iden "id-mac", Form [Op "-", x]]
r = Box { val = 10 }
a = id-mac (-5)
b = id-mac (r.val)
c = id-mac (1 + 2)
d = synth-neg 4
(a, b, c, d)
"#;
        let expanded_ok = Expander::expand(read_src(ok_src)).expect("valid macro spacing should expand");
        assert_eq!(
            eval_expanded(expanded_ok),
            Data::tuple(vec![
                Data::Integer(-5),
                Data::Integer(10),
                Data::Integer(3),
                Data::Integer(-4),
            ])
        );

        // Invalid spacing inside macro arguments must still be rejected by Parser.
        for bad_expr in ["id-mac (r . val)", "id-mac (- 5)", "id-mac (1- 2)"] {
            let bad_src = format!(
                "record Box = {{ val :: Int }}\nmacro id-mac = [e] -> e\nr = Box {{ val = 1 }}\n{}\n",
                bad_expr
            );
            let expanded_bad = Expander::expand(read_src(&bad_src))
                .expect("macro expansion itself succeeds before parser spacing check");
            assert!(
                Parser::parse(expanded_bad).is_err(),
                "parser must reject invalid spacing inside macro output for `{}`",
                bad_expr
            );
        }
    }

    #[test]
    fn private_dunder_submodules_do_not_leak_from_open_units() {
        let unit_src = r#"
__internal = module do
    @pub { secret-mac }
    macro secret-mac = [x] -> quote do ($x) + 1 end
end

visible = module do
    @pub { bump }
    macro bump = [x] -> quote do ($x) + 2 end
end

__internal.secret-mac 41
"#;
        let (expanded_unit, exported) =
            Expander::expand_with_env(read_src(unit_src), &MacroModule::default())
                .expect("open unit with private __* submodule should expand");

        assert_eq!(eval_expanded(expanded_unit), Data::Integer(42));
        assert!(
            !exported.submodules.contains_key("__internal"),
            "private __internal submodule must not leak into MacroModule"
        );
        assert!(
            exported.submodules.contains_key("visible"),
            "public submodule must remain exported from open unit"
        );
        assert!(exported.submodules["visible"].macros.contains_key("bump"));

        // Downstream consumer can invoke `visible.bump`, but not `__internal.secret-mac`.
        let ok_user = "visible.bump 40\n";
        let (expanded_ok, _) = Expander::expand_with_env(read_src(ok_user), &exported)
            .expect("downstream call to exported submodule macro should expand");
        assert_eq!(eval_expanded(expanded_ok), Data::Integer(42));

        let leak_user = "__internal.secret-mac 1\n";
        let (expanded_leak, _) = Expander::expand_with_env(read_src(leak_user), &exported)
            .expect("unrecognized submodule macro stays unexpanded during Expander pass");
        assert!(
            compile_token_tree(expanded_leak).is_err(),
            "private __internal submodule macro must not be callable downstream"
        );
    }

    #[test]
    fn w12a_r3_macro_label_decode_rejects_unforgeable_and_invalid_names() {
        // R3-A-H1 Trigger B: a macro synthesizing `Label "__StdMapPathModule"` must
        // fail cleanly during macro decode before Parser or Unifier ever run.
        let forge_src = r#"
macro forge = _ -> Form [
    Iden "record",
    Label "__StdMapPathModule",
    Op "=",
    Brace [[Iden "get-in", Op "::", Label "Int"]]
]
forge ()
"#;
        let err = Expander::expand(read_src(forge_src))
            .expect_err("macro synthesizing Label __StdMapPathModule must fail at macro decode");
        assert!(
            err.to_string().contains("uppercase alphabetic"),
            "unexpected macro label decode error: {}",
            err
        );

        // Reject empty, lowercase, whitespace, provenance-separator, NUL, and trailing-dash labels.
        let src = Source::source("test");
        let call_span = Span::point(&src, 0);
        for bad in [
            "",
            "__StdMapPathModule",
            "__StdMapPathModule\x1f<builtin>",
            "Fake\x1f<builtin>",
            "lowercase",
            "Bad Label",
            "Bad\0Label",
            "Bad-",
            "Bad--Name",
        ] {
            let mut remaining = 64usize;
            let data = Data::label("Label", Data::string(bad));
            assert!(
                decode_raw_tree(data, &[], &call_span, false, &mut remaining, 0).is_err(),
                "invalid macro Label `{:?}` must fail decode",
                bad
            );
        }

        // Valid Lexer-conforming PascalCase and Title-Kebab labels still decode cleanly.
        for good in ["Some", "Zero-Div", "Server_Cfg", "A1-B2"] {
            let mut remaining = 64usize;
            let data = Data::label("Label", Data::string(good));
            let raw = decode_raw_tree(data, &[], &call_span, false, &mut remaining, 0)
                .expect("valid macro Label must decode");
            assert!(matches!(raw.kind, RawKind::Label { ref name, .. } if name == good));
        }
    }

    fn expander_state_for_env<'a>(env: &'a MacroModule) -> ExpanderState<'a> {
        ExpanderState {
            base_env: env,
            scopes: vec![HashMap::new()],
            shadowed_scopes: vec![HashSet::new()],
            module_scopes: vec![HashMap::new()],
            module_stack: Vec::new(),
            next_expansion_id: 1,
            next_synth_id: 1,
            total_expansions: 0,
            remaining_total_steps: MAX_TOTAL_MACRO_STEPS,
            remaining_decoded_nodes: MAX_TOTAL_DECODED_NODES,
            tree_depth: 0,
            allow_user_macros: true,
            may_contain_cond: true,
        }
    }

    #[test]
    fn has_inline_macro_candidate_skips_ordinary_lambdas_and_shadows_colliding_binders() {
        let (_, env) = Expander::expand_with_env(
            read_src("macro m = [x, .._] -> Lit 999\nmacro when = [c, b] -> b\n1\n"),
            &MacroModule::default(),
        )
        .expect("macro environment should expand");
        let state = expander_state_for_env(&env);
        let first_line = |src: &str| match read_src(src).item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(mut ls) => ls.remove(0).item,
            _ => panic!("expected top-level block"),
        };

        for non_candidate in [
            "x -> do x + 1 end",
            "f = a -> b -> do a + b end",
            "(Some x) -> do x + 1 end",
            "[x, ..rest] -> do x end",
            "{ a = x } -> do x end",
            "type Pos = Int where n -> do n > 0 end",
        ] {
            assert!(
                !state.has_inline_macro_candidate(&first_line(non_candidate)),
                "ordinary non-colliding line should skip inline loop: {}",
                non_candidate
            );
        }

        for candidate in [
            "m -> do m 1 end",
            "(Some m) -> do m 1 end",
            "[m, ..rest] -> do m 1 end",
            "{ a = m } -> do m 1 end",
            "type Pos = Int where m -> do m end",
            "record Box = { a :: Int } where m -> do m end",
            "m if true :: Bool -> do m 2 end",
            "x -> m 1",
        ] {
            assert!(
                state.has_inline_macro_candidate(&first_line(candidate)),
                "colliding or macro-invoking line must trigger inline loop: {}",
                candidate
            );
        }

        let prog = r#"
type Opt [a] = | Some a | None
record Box = { a :: Int -> Int }
type Pos = Int where m -> do m > 0 end
record Pos-Box = { v :: Int } where m -> do m.v > 0 end
r1 = (m -> do m 1 end) (n -> n + 10)
r2 = ((Some m) -> do m 1 end) (Some (n -> n + 20))
r3 = ([m, ..rest] -> do m 1 end) [n -> n + 30]
r4 = (Box { a = m } -> do m 1 end) (Box { a = n -> n + 40 })
r5 = 5 :: Pos
r6 = (Pos-Box { v = 7 }).v
r7 = match (n -> n + 50) do | m if true :: Bool -> do m 2 end | _ -> 0 end
r8 = match (n -> n + 60) do m -> do m 2 end end
(r1, r2, r3, r4, r5, r6, r7, r8, m 1)
"#;
        let (expanded, _) =
            Expander::expand_with_env(read_src(prog), &env).expect("shadowing program should expand");
        assert_eq!(
            eval_expanded(expanded),
            Data::tuple(
                [11, 21, 31, 41, 5, 7, 52, 62, 999]
                    .into_iter()
                    .map(Data::Integer)
                    .collect()
            )
        );
    }

    #[test]
    fn has_inline_macro_candidate_is_linear_on_long_arrow_chains() {
        let (_, env) = Expander::expand_with_env(
            read_src("macro m = [.._] -> Lit 999\n1\n"),
            &MacroModule::default(),
        )
        .expect("macro environment should expand");
        let state = expander_state_for_env(&env);

        let src = Source::source("synthetic");
        let span = Span::point(&src, 0);
        const ARROWS: usize = 4_000;
        let mut tokens: TokenTrees = Vec::with_capacity(ARROWS * 2 + 3);
        for i in 0..ARROWS {
            tokens.push(Spanned::new(TokenTree::Iden(format!("x{}", i)), span.clone()));
            tokens.push(Spanned::new(
                TokenTree::Op("->".to_string(), OpSpacing::Spaced),
                span.clone(),
            ));
        }
        tokens.push(Spanned::new(TokenTree::Lit(Lit::Integer(1)), span.clone()));

        #[cfg(feature = "std")]
        let started = std::time::Instant::now();

        assert!(!state.has_inline_macro_candidate(&tokens));
        let block = Spanned::new(
            TokenTree::Block(vec![Spanned::new(tokens.clone(), span.clone())]),
            span.clone(),
        );
        let (expanded, _) = Expander::expand_with_env(block, &env)
            .expect("long non-colliding arrow chain should expand cleanly");
        assert!(matches!(
            &expanded.item,
            TokenTree::Block(lines) if lines.len() == 1 && lines[0].item.len() == ARROWS * 2 + 1
        ));

        tokens.pop();
        tokens.push(Spanned::new(TokenTree::Iden("m".to_string()), span.clone()));
        tokens.push(Spanned::new(
            TokenTree::Op("->".to_string(), OpSpacing::Spaced),
            span.clone(),
        ));
        tokens.push(Spanned::new(TokenTree::Lit(Lit::Integer(1)), span));
        assert!(state.has_inline_macro_candidate(&tokens));

        #[cfg(feature = "std")]
        assert!(
            started.elapsed().as_secs_f64() < 1.0,
            "O(N) arrow scan and expansion took unexpectedly long: {:?}",
            started.elapsed()
        );
    }

    #[test]
    fn wave12e_audit_round8_else_field_op_and_arrowless_bar_arm() {
        let (_, env) = Expander::expand_with_env(
            read_src("macro m = [x] -> quote do 42 end\n1\n"),
            &MacroModule::default(),
        )
        .expect("macro environment should expand");

        // 1. [A8-M1] `else ::` and `else =` must not split `top_else_idx` in
        //    `expand_block`, so `if-let a else :: Int = grammar do token = m 1 end`
        //    keeps the enclosing `if-let` visible and expands `m 1` to `42`.
        for (label, src) in [
            (
                "if-let else :: Int = grammar",
                "if-let = 1\nif-let a else :: Int = grammar do\n    token = m 1\nend",
            ),
            (
                "if-let else = grammar",
                "if-let = 1\nif-let a else = grammar do\n    token = m 1\nend",
            ),
            (
                "arrowless single bar arm grammar",
                "| grammar do\n    token = m 1\nend",
            ),
            (
                "arrowless multi bar arm grammar",
                "| 1 -> 2 | grammar do\n    token = m 1\nend",
            ),
            (
                "bar multi-arm guarded if-let grammar",
                "match 1 do | 0 -> if-let a | 1 if b = grammar do\n    token = m 1\nend -> 2 end",
            ),
        ] {
            let (expanded, _) = Expander::expand_with_env(read_src(src), &env)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let dbg = format!("{:?}", expanded);
            assert!(
                dbg.contains("Integer(42)"),
                "expected macro `m 1` to expand to `42` for {label}, got: {dbg}"
            );
        }

        // Contrast: genuine `if cond do ... else grammar do ... end end` still
        // splits across `else` and skips macro expansion inside the grammar body.
        let contrast_src = "if true do\n    x = 1 else grammar do\n        flags #{:a}\n        token top { \\d+ }\n    end\nend";
        let (contrast_expanded, _) = Expander::expand_with_env(read_src(contrast_src), &env)
            .expect("genuine `else grammar` should expand cleanly");
        let contrast_dbg = format!("{:?}", contrast_expanded);
        assert!(
            contrast_dbg.contains("Regex(") || contrast_dbg.contains("RegexProgram"),
            "expected genuine `else grammar` to remain compiled grammar tokens, got: {contrast_dbg}"
        );
    }

    #[test]
    fn wave12e_audit_round9_where_guard_grammar_and_shadowed_if_let() {
        let (_, env) = Expander::expand_with_env(
            read_src(
                "macro token = [.._] -> quote do ..Evil end\n\
                 macro flags = [.._] -> quote do ..Evil end\n\
                 macro pick-base = [_] -> quote do Base end\n\
                 macro when = [c, b] -> quote do if $c do $b else () end end\n\
                 macro m = [x] -> quote do 42 end\n\
                 1\n",
            ),
            &MacroModule::default(),
        )
        .expect("macro environment should expand");

        // 1. [A9-H1 / B9-M1] Single-arm and multi-arm `where`-guarded `match`,
        //    `handle`, `on-raise`, and `on-warn` arms must route inline
        //    `grammar do ... end` blocks through `expand_grammar_block`:
        //    - `macro token` and `macro flags` must not inject `Evil`
        //    - `..pick-base 1` must expand to `..Base`.
        let grammar_body = "flags #{:a}\n        ..pick-base 1\n        token top { \\d+ }";
        for (label, src) in [
            (
                "match single-arm where grammar",
                format!(
                    "match 1 do\n    | x where handle g := grammar do\n        {grammar_body}\n    end with do | E _ -> () end == () -> g\nend"
                ),
            ),
            (
                "match multi-arm where grammar",
                format!(
                    "match 1 do\n    | 0 -> Base | x where handle g := grammar do\n        {grammar_body}\n    end with do | E _ -> () end == () -> g | _ -> Base\nend"
                ),
            ),
            (
                "handle single-arm where grammar",
                format!(
                    "handle (Ask 1) with k do\n    | Ask x where handle g := grammar do\n        {grammar_body}\n    end with do | E _ -> () end == () -> k.resume g\nend"
                ),
            ),
            (
                "handle multi-arm where grammar",
                format!(
                    "handle (Ask 1) with k do\n    | Ask 0 -> k.resume Base | Ask x where handle g := grammar do\n        {grammar_body}\n    end with do | E _ -> () end == () -> k.resume g | Ask _ -> k.resume Base\nend"
                ),
            ),
            (
                "on-raise single-arm where grammar",
                format!(
                    "do\n    on-raise do\n        | :boom x where handle g := grammar do\n            {grammar_body}\n        end with do | E _ -> () end == () -> g\n    end\n    raise :boom 1\nend"
                ),
            ),
            (
                "on-raise multi-arm where grammar",
                format!(
                    "do\n    on-raise do\n        | :other _ -> Base | :boom x where handle g := grammar do\n            {grammar_body}\n        end with do | E _ -> () end == () -> g | _ -> Base\n    end\n    raise :boom 1\nend"
                ),
            ),
            (
                "on-warn single-arm where grammar",
                format!(
                    "do\n    on-warn w do\n        | :note x where handle g := grammar do\n            {grammar_body}\n        end with do | E _ -> () end == () -> w.resume ()\n    end\n    warn :note 1\nend"
                ),
            ),
            (
                "on-warn multi-arm where grammar",
                format!(
                    "do\n    on-warn w do\n        | :other _ -> w.resume () | :note x where handle g := grammar do\n            {grammar_body}\n        end with do | E _ -> () end == () -> w.resume () | _ -> w.resume ()\n    end\n    warn :note 1\nend"
                ),
            ),
        ] {
            let (expanded, _) = Expander::expand_with_env(read_src(&src), &env)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let dbg = format!("{:?}", expanded);
            assert!(
                !dbg.contains("Evil"),
                "macro token/flags must not inject Evil for {label}, got: {dbg}"
            );
            assert!(
                !dbg.contains("pick-base"),
                "spread macro `..pick-base 1` must expand inside grammar for {label}, got: {dbg}"
            );
            assert!(
                dbg.contains("Iden(\"flags\")")
                    && dbg.contains("Iden(\"token\")")
                    && dbg.contains("Label(\"Base\")"),
                "expected preserved flags/token and expanded Base for {label}, got: {dbg}"
            );
        }

        // 2. Shadowed `if-let` negative case across multi-arm `where` guard:
        //    `grammar do when true do 1 end end` must stay in normal mode so
        //    `when` expands cleanly.
        let shadowed_src =
            "match 1 do | 0 -> if-let a | 1 where b = grammar do when true do 1 end end -> 2 end";
        let (shadowed_expanded, _) = Expander::expand_with_env(read_src(shadowed_src), &env)
            .expect("shadowed if-let multi-arm where guard should expand cleanly");
        let shadowed_dbg = format!("{:?}", shadowed_expanded);
        assert!(
            !shadowed_dbg.contains("Iden(\"when\")") && shadowed_dbg.contains("Iden(\"if\")"),
            "expected `when` macro to expand cleanly in shadowed if-let where guard, got: {shadowed_dbg}"
        );

        // 3. Bar-less `where`-guarded arm with a colliding pattern binder
        //    continues to shadow macros in the arm body.
        let (barless_shadow_expanded, _) = Expander::expand_with_env(
            read_src("match (n -> n + 50) do m where true -> do m 2 end end"),
            &env,
        )
        .expect("bar-less where guard with colliding pattern binder should expand");
        assert_eq!(eval_expanded(barless_shadow_expanded), Data::Integer(52));

        // 4. Dotted `.if` and `.where` must not be mistaken for guard keywords.
        let first_line = |src: &str| match read_src(src).item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(mut ls) => ls.remove(0).item,
            _ => panic!("expected top-level block"),
        };
        let dotted_where = first_line("mod.where x where true");
        assert_eq!(find_guard_keyword(&dotted_where), Some(4));
        let dotted_if = first_line("mod.if x if true");
        assert_eq!(find_guard_keyword(&dotted_if), Some(4));
        let dotted_only = first_line("mod.where x");
        assert_eq!(find_guard_keyword(&dotted_only), None);
    }

    #[test]
    fn wave12e_audit_round10_11_where_contracts_and_barless_arms() {
        let (_, m_env) = Expander::expand_with_env(
            read_src("macro m = [.._] -> Lit 999\n1\n"),
            &MacroModule::default(),
        )
        .expect("macro m environment should expand");
        let (_, m_type_env) = Expander::expand_with_env(
            read_src("macro m = [.._] -> quote do Int end\n1\n"),
            &MacroModule::default(),
        )
        .expect("macro m->Int environment should expand");

        // 1. [B10-M1 / A11-M1 / B11-L1] Non-leading and top-level `where`
        //    contracts (match arms, else branches, tuples, literal and
        //    non-literal brace map values, generic headers, and function-type
        //    bases) must shadow `m` inside the contract predicate body rather
        //    than hijacking it.
        for (label, src) in [
            (
                "match arm type contract",
                "match 1 do | 1 -> type Pos = Int where m -> do m > 0 end end",
            ),
            (
                "multiline else type contract",
                "if false do 0\nelse type Pos = Int where m -> do m > 0 end\nend",
            ),
            (
                "single-line else type contract",
                "if false do 0 else type Pos = Int where m -> do m > 0 end end",
            ),
            (
                "match arm record contract",
                "match 1 do | 1 -> record Pos-Box = { v :: Int } where m -> do m.v > 0 end end",
            ),
            (
                "match arm opaque record contract",
                "match 1 do | 1 -> opaque record Pos-Box = { v :: Int } where m -> do m.v > 0 end end",
            ),
            (
                "tuple element type contract",
                "(1, type Pos = Int where m -> do m > 0 end)",
            ),
            (
                "match arm generic opaque record contract",
                "match 1 do | 1 -> opaque record Box [a] = { v :: Int, extra :: a } where m -> do m.v > 0 end end",
            ),
            (
                "match arm function-type contract",
                "match 1 do | 1 -> type Fn-Pos = Int -> Int where m -> do m 1 > 0 end end",
            ),
            (
                "brace map literal key type contract",
                "{ :k type Pos = Int where m -> do m > 0 end }",
            ),
            (
                "brace map non-literal key type contract",
                "{ k type Pos = Int where m -> do m > 0 end }",
            ),
            (
                "top-level type contract",
                "type Pos = Int where m -> do m > 0 end",
            ),
            (
                "top-level record contract",
                "record Pos-Box = { v :: Int } where m -> do m.v > 0 end",
            ),
            (
                "top-level opaque record contract",
                "opaque record Pos-Box = { v :: Int } where m -> do m.v > 0 end",
            ),
            (
                "top-level function-type contract",
                "type Fn-Pos = Int -> Int where m -> do m 1 > 0 end",
            ),
        ] {
            let (expanded, _) = Expander::expand_with_env(read_src(src), &m_env)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let dbg = format!("{:?}", expanded);
            assert!(
                !dbg.contains("Integer(999)") && dbg.contains("Iden(\"m\")"),
                "expected `m` to remain shadowed inside contract predicate for {label}, got: {dbg}"
            );
        }

        // 2. [A11-H1] Polymorphic function-type contracts whose type parameter
        //    collides with `macro m` must not expand the return type `m` or
        //    strip the `where` clause.
        for (label, src, expected_tok) in [
            (
                "poly fn where identifier predicate",
                "type Poly-Fn [m] = m -> m where is-ok",
                "Iden(\"is-ok\")",
            ),
            (
                "poly fn where parenthesized lambda predicate",
                "type Poly-Fn [m] = m -> m where (f -> do f 1 > 0 end)",
                "Iden(\"f\")",
            ),
        ] {
            for (env_label, env) in [("Lit 999", &m_env), ("Int", &m_type_env)] {
                let (expanded, _) = Expander::expand_with_env(read_src(src), env)
                    .unwrap_or_else(|e| panic!("expand failed for {label} ({env_label}): {e}"));
                let dbg = format!("{:?}", expanded);
                assert!(
                    !dbg.contains("Integer(999)")
                        && !dbg.contains("Label(\"Int\")")
                        && dbg.contains("Iden(\"where\")")
                        && dbg.contains(expected_tok),
                    "colliding macro `m` must not strip contract in {label} ({env_label}), got: {dbg}"
                );
            }
        }

        // 3. [B10-M1] Bar-less match arms binding contextual `record` or `opaque`
        //    with a `where` guard must shadow the pattern binder in the arm body.
        for (label, src) in [
            (
                "bar-less record where block body",
                "macro record = [x] -> quote do 42 end\nmatch (n -> n + 50) do\n    record where true -> do record 2 end\nend",
            ),
            (
                "bar-less opaque where block body",
                "macro opaque = [x] -> quote do 42 end\nmatch (n -> n + 50) do\n    opaque where true -> do opaque 2 end\nend",
            ),
            (
                "bar-less record where inline body",
                "macro record = [x] -> quote do 42 end\nmatch (n -> n + 50) do\n    record where true -> record 2\nend",
            ),
            (
                "bar-less opaque where inline body",
                "macro opaque = [x] -> quote do 42 end\nmatch (n -> n + 50) do\n    opaque where true -> opaque 2\nend",
            ),
        ] {
            let (expanded, _) =
                Expander::expand_with_env(read_src(src), &MacroModule::default())
                    .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            assert_eq!(
                eval_expanded(expanded),
                Data::Integer(52),
                "pattern binder must shadow macro in {label}"
            );
        }

        // 4. [A11-M2 / B11-M1] A `record` declaration inside a bar-less first
        //    arm must not interfere with `where`-guarded shadowing in a
        //    following `|` arm on the same line.
        let arm_after_record_src = "type Opt [a] = | None | Some a\n\
            macro m = [x] -> quote do 42 end\n\
            mut out = 0\n\
            match Some (n -> n + 50) do None -> record Box = { v :: Int } | Some m where true -> do out := m 2 end end\n\
            out";
        let (arm_after_record_expanded, _) =
            Expander::expand_with_env(read_src(arm_after_record_src), &MacroModule::default())
                .expect("record arm followed by where-guarded arm should expand");
        assert_eq!(
            eval_expanded(arm_after_record_expanded),
            Data::Integer(52),
            "pattern binder `m` must shadow macro after prior arm's `record` declaration"
        );
    }

    #[test]
    fn wave13b15_audit_r5_block_term_and_cache_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let toks = crate::compiler::lex::Lexer::lex(Source::named(src, "r5_unit"))
                .expect("lex failed");
            let tree = crate::compiler::read::Reader::read(toks).expect("read failed");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected top-level Block"),
            }
        };

        // 1. R5-A-MED-2: reserved comma stop (`stop_at_comma: false`,
        //    `reserve_outer_block: true`) must NOT populate the unreserved
        //    (`reserve_outer_block: false`) cache entry for an inner tentative
        //    `some-pipe`.
        let comma_line = read_line(
            "when-pipe cond do | x -> Some x end + some-pipe cond do | y -> Some y end, do 2 end",
        );
        // Tokens: [when-pipe(0), cond(1), Block1(2), +(3), some-pipe(4), cond(5), Block2(6), ,(7), Block3(8)]
        let mut caches = BlockTermCaches::default();
        let outer_res = find_block_terminated_end(
            &comma_line,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut caches),
        );
        assert_eq!(outer_res, Some(3));
        // Inner `some-pipe` starts at `arg_start = 5` (`cond`), tentative at `Block2` (6).
        let unreserved_key = (
            comma_line.len(),
            5,
            block_end_opts_bits(false, false, false, false, false),
        );
        assert!(
            !caches.block_end_cache.contains_key(&unreserved_key),
            "reserved comma stop must not poison unreserved cache key"
        );
        let reserved_key = (
            comma_line.len(),
            5,
            block_end_opts_bits(false, false, false, false, true),
        );
        assert_eq!(
            caches.block_end_cache.get(&reserved_key).copied(),
            Some(Some(7))
        );

        // 2. R5-B-HIGH-1: `reserve_outer_block: true` with `outer_tentative`
        //    and `confirmed_second` followed by a `|` block must return
        //    `outer_tentative + 1` instead of swallowing the `|` block.
        let bar_line = read_line(
            "match if some-pipe cond do | Some b -> b | None -> false end do true else false end do | true -> 1 | false -> 2 end",
        );
        // `some-pipe` is at index 2, `arg_start = 3` (`cond`), `Block1` at 4,
        // `Block2` at 5, `Block3` (bar) at 6.
        let res_bar = find_block_terminated_end(
            &bar_line,
            3,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(res_bar, Some(5), "must return outer_tentative + 1, not swallow trailing bar block");

        // 3. R5-B-HIGH-1: inner `(Disallow, tentative: Some(_))` must finalize
        //    when a `|` block arrives so an enclosing owner receives the `|` block.
        let inner_disallow_line = read_line(
            "some-pipe if some-pipe cond do | Some b -> b | None -> false end do true else false end do | x -> Some x end",
        );
        // Outer `some-pipe` starts at `arg_start = 1` (`if`), inner `some-pipe`
        // at 2, `cond` at 3, `Block1` at 4, `Block2` at 5, `Block3` (bar) at 6.
        let res_inner_disallow = find_block_terminated_end(
            &inner_disallow_line,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            res_inner_disallow,
            Some(7),
            "inner tentative Disallow must finalize on trailing bar block so outer some-pipe receives it"
        );
    }

    #[test]
    fn wave13b15_audit_r7_block_term_and_cache_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match tree.item.into_parts() {
                crate::construct::token::TokenTreeParts::Block(mut lines) => lines.remove(0).item,
                _ => panic!("expected top-level Block"),
            }
        };

        // 1. R7-A-HIGH-4: 3 chained `when-pipe grammar do ... end` under `if`
        //    (`reserve_outer_block: true`) must reserve the trailing block as
        //    `confirmed_second` even when `inner.len() >= 2`.
        let chained3 = read_line(
            "when-pipe grammar do 1 end + when-pipe grammar do 2 end + when-pipe grammar do 3 end do 4 end",
        );
        // Tokens: [when-pipe(0), grammar(1), B1(2), +(3), when-pipe(4), grammar(5), B2(6), +(7), when-pipe(8), grammar(9), B3(10), B4(11)]
        let res3 = find_block_terminated_end(
            &chained3,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            res3,
            Some(3),
            "3 chained when-pipe grammar under if must reserve trailing block and end at B1"
        );

        // 2. R7-A-HIGH-4 (`top_cnt` preservation): 2 chained `when-pipe grammar`
        //    followed by 3 trailing blocks must preserve `top_cnt` so outer `if`
        //    keeps the final block.
        let chained2_three_trailing = read_line(
            "when-pipe grammar do 1 end + when-pipe grammar do 2 end do 3 end do 4 end do 5 end",
        );
        // Tokens: [when-pipe(0), grammar(1), B1(2), +(3), when-pipe(4), grammar(5), B2(6), B3(7), B4(8), B5(9)]
        let res2_t3 = find_block_terminated_end(
            &chained2_three_trailing,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            res2_t3,
            Some(9),
            "2 chained when-pipe grammar with 3 trailing blocks must preserve top_cnt and leave B5 for outer if"
        );

        // 3. R7-B-HIGH-3 (3b): `propagate_block_end_cache` must never insert a
        //    `reserve_outer_block: true -> Some(t + 1)` entry for an inner frame
        //    whose tentative originated from `grammar` without a confirmed
        //    following non-bar block, or was upgraded to the sole trailing block.
        let gram_no_follow = read_line("when-pipe a + when-pipe grammar do 1 end");
        // Tokens: [when-pipe(0), a(1), +(2), when-pipe(3), grammar(4), B1(5)]
        let mut caches = BlockTermCaches::default();
        let res_no_follow = find_block_terminated_end(
            &gram_no_follow,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut caches),
        );
        assert_eq!(res_no_follow, None);
        let inner_reserved_key = (
            gram_no_follow.len(),
            4,
            block_end_opts_bits(false, false, false, false, true),
        );
        assert_eq!(
            caches.block_end_cache.get(&inner_reserved_key).copied(),
            Some(None),
            "inner grammar tentative without trailing block must cache None (not Some) for reserve_outer_block=true"
        );

        // Upgraded tentative under an unsat inner `if` must not cache
        // `reserve_outer_block: true -> Some(k + 1)`.
        let upgraded_line =
            read_line("when-pipe a + if b + when-pipe cond do | _ -> 1 end + when-pipe cond do | _ -> 2 end do 3 end");
        // Tokens: [when-pipe(0), a(1), +(2), if(3), b(4), +(5), when-pipe(6), cond(7), B1(8), +(9), when-pipe(10), cond(11), B2(12), B3(13)]
        let mut up_caches = BlockTermCaches::default();
        let _ = find_block_terminated_end(
            &upgraded_line,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut up_caches),
        );
        let inner_up_reserved = (
            upgraded_line.len(),
            7,
            block_end_opts_bits(false, false, false, false, true),
        );
        assert!(
            up_caches.block_end_cache.get(&inner_up_reserved) != Some(&Some(14)),
            "upgraded tentative must not cache sole trailing block for reserve_outer_block=true"
        );

        // 4. R17-B-HIGH-2 (supersedes R8-A-HIGH-6): `MacroBlockTermState::on_block`
        //    advances `outer_tentative.0` to `prev_second` when `cnt > 1` under
        //    `reserve_outer_block`, maintaining exact outermost-greedy parity with
        //    `parse::find_owner_block`, `format.rs`, `find_cond_block_indices`, and
        //    `find_block_terminated_end(..., reserve_outer_block: false)` on `[..B4]`.
        let r8_h6_line = read_line(
            "when-pipe grammar do inc end == 2 and if ok grammar do token top { 'a' } end do () end == () do 42 else 0 end",
        );
        // Tokens: [when-pipe(0), grammar(1), B1(2), ==(3), 2(4), and(5), if(6), ok(7), grammar(8), B2(9), B3(10), ==(11), ()(12), B4(13)]
        let r8_h6_res = find_block_terminated_end(
            &r8_h6_line,
            1,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            r8_h6_res,
            Some(11),
            "R17-B-HIGH-2: when-pipe grammar with inner if grammar + trailing body must advance outer_tentative to prev_second (B3 + 1)"
        );

        // 5. R8-B-HIGH-2: `scan_lambda_pat_ranges` preserves guarded match arm
        //    patterns across `and`/`or`/`|>` and resets `seg_start` on binary ops
        //    so `1 + if x -> $body |> $check` / `base + if x -> ...` bind `x` only.
        let raw_line = |src: &str| -> Vec<RawTree> {
            read_line(src)
                .into_iter()
                .map(|t| match &t.item {
                    TokenTree::Op(op, sp) => RawTree {
                        kind: RawKind::Op(op.clone(), *sp),
                        span: t.span,
                    },
                    TokenTree::Iden(name) => RawTree {
                        kind: RawKind::Iden {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Label(name) => RawTree {
                        kind: RawKind::Label {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Lit(lit) => RawTree {
                        kind: RawKind::Lit(lit.clone()),
                        span: t.span,
                    },
                    TokenTree::Block(_) => RawTree {
                        kind: RawKind::Block(Vec::new()),
                        span: t.span,
                    },
                    _ => RawTree {
                        kind: RawKind::Placeholder(None),
                        span: t.span,
                    },
                })
                .collect()
        };
        let guarded = raw_line("x if x > 0 and ok -> body");
        assert_eq!(
            collect_seq_pattern_ranges(&guarded, SeqLineCtx::MatchArmLine),
            vec![(0, 1)]
        );
        let binop_lit = raw_line("1 + if x -> body |> check do 10 else 20 end");
        assert_eq!(
            collect_seq_pattern_ranges(&binop_lit, SeqLineCtx::BlockLine),
            vec![(3, 4)]
        );
        let binop_var = raw_line("base + if x -> body |> check do 10 else 20 end");
        assert_eq!(
            collect_seq_pattern_ranges(&binop_var, SeqLineCtx::BlockLine),
            vec![(3, 4)]
        );

        // 4. R7-A-LOW-1: synthetic binary `+` / `-` after an operand must NOT
        //    be skipped by `is_lambda_or_eq_lhs`.
        let sp = Span::new(&Source::source("m x + 1 -> 2"), 0, 1);
        let synth_tokens = vec![
            Spanned::new(TokenTree::Iden("m".into()), sp.clone()),
            Spanned::new(TokenTree::Iden("x".into()), sp.clone()),
            Spanned::new(
                TokenTree::Op("+".into(), crate::construct::token::OpSpacing::Synthetic),
                sp.clone(),
            ),
            Spanned::new(TokenTree::Lit(Lit::Integer(1)), sp.clone()),
            Spanned::new(
                TokenTree::Op("->".into(), crate::construct::token::OpSpacing::Synthetic),
                sp.clone(),
            ),
            Spanned::new(TokenTree::Lit(Lit::Integer(2)), sp),
        ];
        assert!(
            !is_lambda_or_eq_lhs("m", &synth_tokens, 1),
            "synthetic infix `+` after operand must not be treated as a lambda LHS"
        );

        // 5. R7-B-MED-1: `split_raw_arm_ranges` splits cross-line stacked
        //    or-patterns following a typed arm body via `has_newline_between_spans`
        //    + `last_arrow_idx`.
        let multi_arm_src = Source::source("| 0 -> 0 :: Int | String\n| 1\n| 2 -> 3");
        let multi_arm_toks = Lexer::lex(Arc::clone(&multi_arm_src)).expect("lex arms");
        let multi_arm_tree = Reader::read(multi_arm_toks).expect("read arms");
        let arm_line = match multi_arm_tree.item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(mut lines) => lines.remove(0).item,
            _ => panic!("expected top-level Block"),
        };
        let raw_arms: Vec<RawTree> = arm_line
            .into_iter()
            .map(|t| match &t.item {
                TokenTree::Op(op, sp) => RawTree {
                    kind: RawKind::Op(op.clone(), *sp),
                    span: t.span,
                },
                TokenTree::Iden(name) => RawTree {
                    kind: RawKind::Iden {
                        name: name.clone(),
                        is_macro_origin: false,
                    },
                    span: t.span,
                },
                TokenTree::Label(name) => RawTree {
                    kind: RawKind::Label {
                        name: name.clone(),
                        is_macro_origin: false,
                    },
                    span: t.span,
                },
                TokenTree::Lit(lit) => RawTree {
                    kind: RawKind::Lit(lit.clone()),
                    span: t.span,
                },
                other => panic!("unexpected token in arm line: {other:?}"),
            })
            .collect();
        let raw_ranges = split_raw_arm_ranges(&raw_arms);
        assert_eq!(
            raw_ranges.len(),
            2,
            "cross-line stacked or-pattern after typed arm body must split into 2 arms, got {raw_ranges:?}"
        );
    }

    #[test]
    fn wave13b15_audit_r9_block_term_and_pattern_range_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match tree.item.into_parts() {
                crate::construct::token::TokenTreeParts::Block(mut lines) => lines.remove(0).item,
                _ => panic!("expected top-level Block"),
            }
        };
        let read_paren = |src: &str| -> TokenTrees {
            let line = read_line(src);
            match line.into_iter().next().unwrap().item.into_parts() {
                crate::construct::token::TokenTreeParts::Form(items) => items,
                _ => panic!("expected top-level Form"),
            }
        };

        // 1. R9-B-HIGH-4 / R9-A-MED-2 (repro 1): non-EOF comma exit must NOT
        //    poison cache for inner `when-pipe 1, grammar do 10 end, 2`.
        let r9_c1 = read_paren("(when-pipe a + when-pipe 1, grammar do 10 end, 2)");
        // Tokens: [when-pipe(0), a(1), +(2), when-pipe(3), 1(4), ,(5), grammar(6), B(7), ,(8), 2(9)]
        let mut caches1 = BlockTermCaches::default();
        let opts_comma = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: true,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let _ = find_block_terminated_end(&r9_c1, 1, opts_comma, Some(&mut caches1));
        let cached_inner1 = find_block_terminated_end(&r9_c1, 4, opts_comma, Some(&mut caches1));
        let fresh_inner1 = find_block_terminated_end(&r9_c1, 4, opts_comma, None);
        assert_eq!(fresh_inner1, Some(5));
        assert_eq!(
            cached_inner1, fresh_inner1,
            "R9-B-HIGH-4 repro 1 must not poison inner when-pipe comma stop"
        );

        // 2. R9-B-HIGH-4 / R9-A-MED-2 (repro 2): tentative upgrade in `on_block`
        //    must record `had_stop_before_tent` so inner `when-pipe b, ...` is not poisoned.
        let r9_c2 = read_paren(
            "(when-pipe a + when-pipe b, when-pipe cond do | _ -> 1 end do 2 end, 3)",
        );
        // Tokens: [when-pipe(0), a(1), +(2), when-pipe(3), b(4), ,(5), when-pipe(6), cond(7), B1(8), B2(9), ,(10), 3(11)]
        let mut caches2 = BlockTermCaches::default();
        let _ = find_block_terminated_end(&r9_c2, 1, opts_comma, Some(&mut caches2));
        let cached_inner2 = find_block_terminated_end(&r9_c2, 4, opts_comma, Some(&mut caches2));
        let fresh_inner2 = find_block_terminated_end(&r9_c2, 4, opts_comma, None);
        assert_eq!(fresh_inner2, Some(5));
        assert_eq!(
            cached_inner2, fresh_inner2,
            "R9-B-HIGH-4 repro 2 must not poison upgraded inner when-pipe comma stop"
        );

        // 3. R9-B-HIGH-4 / R9-A-MED-2 (repro 3): `had_stop_before_tent` OR-preserved
        //    across parent merges and `else`-stopped frames.
        let r9_c3 = read_paren(
            "(when-pipe a + when-pipe b + when-pipe cond do | _ -> 1 end, when-pipe cond do | _ -> 2 end do 3 end, 4)",
        );
        let mut caches3 = BlockTermCaches::default();
        let _ = find_block_terminated_end(&r9_c3, 1, opts_comma, Some(&mut caches3));
        let cached_inner3 = find_block_terminated_end(&r9_c3, 4, opts_comma, Some(&mut caches3));
        let fresh_inner3 = find_block_terminated_end(&r9_c3, 4, opts_comma, None);
        assert_eq!(
            cached_inner3, fresh_inner3,
            "R9-B-HIGH-4 repro 3 must preserve had_stop_before_tent across merges"
        );

        let r9_else = read_line("when-pipe a + when-pipe 1 else grammar do 10 end else 2");
        let opts_else = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: true,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let mut caches_else = BlockTermCaches::default();
        let _ = find_block_terminated_end(&r9_else, 1, opts_else, Some(&mut caches_else));
        let cached_else = find_block_terminated_end(&r9_else, 4, opts_else, Some(&mut caches_else));
        let fresh_else = find_block_terminated_end(&r9_else, 4, opts_else, None);
        assert_eq!(fresh_else, Some(5));
        assert_eq!(
            cached_else, fresh_else,
            "R9-B-HIGH-4 else-stopped inner when-pipe must not be poisoned"
        );

        // 4. R9-A-HIGH-3 (3b) / R9-B-HIGH-5 (2): inner unsat `Require` (`match`)
        //    must reject non-arm `do 3 end` in `MacroBlockTermState::on_block`.
        let r9_if_let = read_line("if-let x = match f do 3 end do | 3 -> 10 | _ -> 0 end do x else 0 end");
        // Tokens: [if-let(0), x(1), =(2), match(3), f(4), B1(5), B2(6), B3(7)]
        let res_if_let = find_block_terminated_end(
            &r9_if_let,
            1,
            BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            res_if_let,
            Some(8),
            "if-let with match f do 3 end must terminate at B3, not B2"
        );

        // 5. R9-B-HIGH-3 & R9-A-HIGH-6: `where` guards, `mod`/`rem`/`handle`/`restart`
        //    resets, `allow_guard`, and `guard_if_depth` cancellation on `Block`.
        let raw_line = |src: &str| -> Vec<RawTree> {
            read_line(src)
                .into_iter()
                .map(|t| match &t.item {
                    TokenTree::Op(op, sp) => RawTree {
                        kind: RawKind::Op(op.clone(), *sp),
                        span: t.span,
                    },
                    TokenTree::Iden(name) => RawTree {
                        kind: RawKind::Iden {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Label(name) => RawTree {
                        kind: RawKind::Label {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Lit(lit) => RawTree {
                        kind: RawKind::Lit(lit.clone()),
                        span: t.span,
                    },
                    TokenTree::Block(lines) => {
                        let raw_lines = lines
                            .iter()
                            .map(|l| {
                                let items = l
                                    .item
                                    .iter()
                                    .map(|it| match &it.item {
                                        TokenTree::Op(op, sp) => RawTree {
                                            kind: RawKind::Op(op.clone(), *sp),
                                            span: it.span.clone(),
                                        },
                                        TokenTree::Iden(n) => RawTree {
                                            kind: RawKind::Iden {
                                                name: n.clone(),
                                                is_macro_origin: false,
                                            },
                                            span: it.span.clone(),
                                        },
                                        TokenTree::Lit(lit) => RawTree {
                                            kind: RawKind::Lit(lit.clone()),
                                            span: it.span.clone(),
                                        },
                                        _ => RawTree {
                                            kind: RawKind::Placeholder(None),
                                            span: it.span.clone(),
                                        },
                                    })
                                    .collect();
                                Spanned::new(items, l.span.clone())
                            })
                            .collect();
                        RawTree {
                            kind: RawKind::Block(raw_lines),
                            span: t.span,
                        }
                    }
                    _ => RawTree {
                        kind: RawKind::Placeholder(None),
                        span: t.span,
                    },
                })
                .collect()
        };
        assert!(is_non_renameable("where"));
        assert_eq!(
            collect_seq_pattern_ranges(&raw_line("x where x > 0 -> body"), SeqLineCtx::MatchArmLine),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("if-let x where ok = v do x else 0 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(1, 2)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("when-match x where ok = v do x else 0 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(1, 2)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("base mod if x -> body |> check do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(3, 4)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("base rem if x -> body |> check do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(3, 4)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("handle if x -> body |> check do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(2, 3)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("restart if x -> body |> check do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(2, 3)]
        );
        // R9-A-HIGH-6 (1): `res = Some if true do 1 else 2 end |> x -> body` (`=` RHS, `allow_guard = false`)
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("res = Some if true do 1 else 2 end |> x -> body"),
                SeqLineCtx::BlockLine
            ),
            vec![(0, 1), (7, 8)]
        );
        // R9-A-HIGH-6 (2): `(Some if true do 1 else 2 end, x -> body)` (`!at_block_line`, `allow_guard = false`)
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("Some if true do 1 else 2 end, x -> body"),
                SeqLineCtx::Inline
            ),
            vec![(5, 6)]
        );
        // R9-A-HIGH-6 (3): `res = f if true do 1 else 2 end |> x -> body`
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("res = f if true do 1 else 2 end |> x -> body"),
                SeqLineCtx::BlockLine
            ),
            vec![(0, 1), (7, 8)]
        );
        // R9-A-HIGH-6 (top-level): `Some if true do 1 else 2 end |> x -> body` (`BlockLine`, `allow_guard = false`)
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("Some if true do 1 else 2 end |> x -> body"),
                SeqLineCtx::BlockLine
            ),
            vec![(5, 6)]
        );
        // Non-bar `Block` after `cond` variable inside `if` on a block line.
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("Some if cond do 1 else 2 end |> x -> body"),
                SeqLineCtx::BlockLine
            ),
            vec![(5, 6)]
        );
        // Nested value `if` inside an unbarred guard preserves guard pattern.
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if f if flag do 1 else 2 end > 0 -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        // `where` guard with a `Block` call preserves guard pattern.
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x where f do 1 end -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );

        // 6. R10-A-HIGH-3 & R10-B-HIGH-1: context-exact `SeqLineCtx` + `find_cond_bind_spans` `in_guard`.
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("foo if a |> x -> body do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(4, 5)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("foo if x -> body |> check do 1 else 2 end"),
                SeqLineCtx::BlockLine
            ),
            vec![(2, 3)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if do 1 end == y -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if do true end -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if true and do true end and y -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if f do true end -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if handler do | E -> true end == y -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if if flag do true else false end -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x -> foo if a |> y -> body do 1 else 2 end"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1), (6, 7)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("when-match x if if flag do true else false end == true = v do body end"),
                SeqLineCtx::BlockLine
            ),
            vec![(1, 2)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("if-let x if do 1 end == y = v do body end"),
                SeqLineCtx::BlockLine
            ),
            vec![(1, 2)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("when-match x where do true end == true = v do body end"),
                SeqLineCtx::BlockLine
            ),
            vec![(1, 2)]
        );
    }

    #[test]
    fn wave13b15_audit_r12_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match tree.item.into_parts() {
                crate::construct::token::TokenTreeParts::Block(mut lines) => lines.remove(0).item,
                _ => panic!("expected top-level Block"),
            }
        };
        let read_paren = |src: &str| -> TokenTrees {
            let line = read_line(src);
            match line.into_iter().next().unwrap().item.into_parts() {
                crate::construct::token::TokenTreeParts::Form(items) => items,
                _ => panic!("expected top-level Form"),
            }
        };
        let raw_line = |src: &str| -> Vec<RawTree> {
            read_line(src)
                .into_iter()
                .map(|t| match &t.item {
                    TokenTree::Op(op, sp) => RawTree {
                        kind: RawKind::Op(op.clone(), *sp),
                        span: t.span,
                    },
                    TokenTree::Iden(name) => RawTree {
                        kind: RawKind::Iden {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Label(name) => RawTree {
                        kind: RawKind::Label {
                            name: name.clone(),
                            is_macro_origin: false,
                        },
                        span: t.span,
                    },
                    TokenTree::Lit(lit) => RawTree {
                        kind: RawKind::Lit(lit.clone()),
                        span: t.span,
                    },
                    TokenTree::Form(items) => RawTree {
                        kind: RawKind::Form(
                            items
                                .iter()
                                .map(|it| match &it.item {
                                    TokenTree::Op(op, sp) => RawTree {
                                        kind: RawKind::Op(op.clone(), *sp),
                                        span: it.span.clone(),
                                    },
                                    TokenTree::Iden(n) => RawTree {
                                        kind: RawKind::Iden {
                                            name: n.clone(),
                                            is_macro_origin: false,
                                        },
                                        span: it.span.clone(),
                                    },
                                    _ => RawTree {
                                        kind: RawKind::Placeholder(None),
                                        span: it.span.clone(),
                                    },
                                })
                                .collect(),
                        ),
                        span: t.span,
                    },
                    _ => RawTree {
                        kind: RawKind::Placeholder(None),
                        span: t.span,
                    },
                })
                .collect()
        };

        // 1. R12-B-HIGH-2: comma-separated match arms after a guarded first arm.
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("x if x > 5 -> 1, y if y > 0 -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1), (8, 9)]
        );
        assert_eq!(
            collect_seq_pattern_ranges(
                &raw_line("(x, y) if x == 0 -> 0, a, b -> body"),
                SeqLineCtx::MatchArmLine
            ),
            vec![(0, 1), (8, 11)]
        );

        // 8. R12-B-HIGH-3: `bind_eq_end` preserves `else` stop inside `if-let ... =`
        //    so inner `when-pipe a` gets exact cache vs uncached parity.
        let r12_h3_1 = read_line("when-pipe p + when-pipe a + if-let x else y = 1");
        let opts_else_r12 = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: true,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let mut caches_r12_1 = BlockTermCaches::default();
        let _ = find_block_terminated_end(&r12_h3_1, 1, opts_else_r12, Some(&mut caches_r12_1));
        for start_i in 0..r12_h3_1.len() {
            let cached =
                find_block_terminated_end(&r12_h3_1, start_i, opts_else_r12, Some(&mut caches_r12_1));
            let fresh = find_block_terminated_end(&r12_h3_1, start_i, opts_else_r12, None);
            assert_eq!(
                cached, fresh,
                "R12-B-HIGH-3 repro 1 cache mismatch at start={start_i}"
            );
        }

        let r12_h3_2 = read_line("when-pipe p + when-pipe a + if-let x else y = grammar do 10 end");
        let mut caches_r12_2 = BlockTermCaches::default();
        let _ = find_block_terminated_end(&r12_h3_2, 1, opts_else_r12, Some(&mut caches_r12_2));
        for start_i in 0..r12_h3_2.len() {
            let cached =
                find_block_terminated_end(&r12_h3_2, start_i, opts_else_r12, Some(&mut caches_r12_2));
            let fresh = find_block_terminated_end(&r12_h3_2, start_i, opts_else_r12, None);
            assert_eq!(
                cached, fresh,
                "R12-B-HIGH-3 repro 2 cache mismatch at start={start_i}"
            );
        }

        // 9. R12-B-MED-3: `clean_none_cache` must not poison `,` at `arg_start` when
        //    `starts_before_eq && stop_at_comma`.
        let r12_m3 = read_paren("(if-let a, x)");
        let opts_cb_comma = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: true,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let mut caches_m3 = BlockTermCaches::default();
        // Scan from `a` (index 1), which visits `,` at index 2 with `k != arg_start`.
        assert_eq!(
            find_block_terminated_end(&r12_m3, 1, opts_cb_comma, Some(&mut caches_m3)),
            None
        );
        // Now scan starting directly at `,` (index 2): must stop at `Some(2)` matching uncached.
        let fresh_m3 = find_block_terminated_end(&r12_m3, 2, opts_cb_comma, None);
        let cached_m3 = find_block_terminated_end(&r12_m3, 2, opts_cb_comma, Some(&mut caches_m3));
        assert_eq!(fresh_m3, Some(2));
        assert_eq!(cached_m3, fresh_m3, "R12-B-MED-3 comma at arg_start must match uncached");

        // 10. R12-B-CRIT-1: record updates `{ $r | a = 42, b = 2 }`, `{ r | a = 42 }`,
        //     punned `{ $r | a }`, and multi-line `{\n $r |\n a = 42\n}` inside macros.
        let dummy_src = crate::common::Source::source("");
        let sp = || Span::new(&dummy_src, 0, 0);
        let mk_iden = |name: &str, is_macro_origin: bool| RawTree {
            kind: RawKind::Iden {
                name: name.to_string(),
                is_macro_origin,
            },
            span: sp(),
        };
        let mk_op = |op: &str| RawTree {
            kind: RawKind::Op(op.to_string(), OpSpacing::Spaced),
            span: sp(),
        };
        let mk_int = |n: i64| RawTree {
            kind: RawKind::Lit(Lit::Integer(n)),
            span: sp(),
        };

        // Repro 1: `{ $r | a = 42, b = 2 }`
        let upd_unq = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_iden("r", false),
                    mk_op("|"),
                    mk_iden("a", true),
                    mk_op("="),
                    mk_int(42),
                    mk_op(","),
                    mk_iden("b", true),
                    mk_op("="),
                    mk_int(2),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b1 = HashSet::new();
        collect_macro_binders(&upd_unq, &mut b1);
        assert!(b1.is_empty(), "record update must not collect fields as binders: {b1:?}");
        let res1 = apply_hygiene(upd_unq, &b1, 1, false, None);
        let TokenTree::Brace(ref out1) = res1.item else {
            unreachable!()
        };
        let names1: Vec<String> = out1[0]
            .item
            .iter()
            .filter_map(|t| match &t.item {
                TokenTree::Iden(s) => Some(s.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(names1, vec!["r", "a", "b"]);

        // Repro 2: `{ r | a = 42 }` with free `r`
        let upd_free = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_iden("r", true),
                    mk_op("|"),
                    mk_iden("a", true),
                    mk_op("="),
                    mk_int(42),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b2 = HashSet::new();
        collect_macro_binders(&upd_free, &mut b2);
        assert!(b2.is_empty(), "free base record update must not collect binders: {b2:?}");
        let res2 = apply_hygiene(upd_free, &b2, 1, false, None);
        let TokenTree::Brace(ref out2) = res2.item else {
            unreachable!()
        };
        let names2: Vec<String> = out2[0]
            .item
            .iter()
            .filter_map(|t| match &t.item {
                TokenTree::Iden(s) => Some(s.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(names2, vec!["r", "a"]);

        // Repro 3: punned `{ $r | a }` where `a` is a macro-local binder
        let upd_pun = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![mk_iden("r", false), mk_op("|"), mk_iden("a", true)],
                sp(),
            )]),
            span: sp(),
        };
        let mut b3 = HashSet::new();
        collect_macro_binders(&upd_pun, &mut b3);
        assert!(b3.is_empty(), "punned update must not collect `a` as binder: {b3:?}");
        b3.insert("a".to_string());
        let res3 = apply_hygiene(upd_pun, &b3, 1, false, None);
        let TokenTree::Brace(ref out3) = res3.item else {
            unreachable!()
        };
        let rendered3: Vec<String> = out3[0]
            .item
            .iter()
            .map(|t| match &t.item {
                TokenTree::Iden(s) => s.clone(),
                TokenTree::Op(op, _) => op.clone(),
                _ => "?".to_string(),
            })
            .collect();
        assert_eq!(rendered3, vec!["r", "|", "a", "=", "a#m1"]);

        // Repro 4: multi-line `{\n $r |\n a = 42\n}` and `{\n $r\n | a = 42\n}`
        // plus macro-local `{\n r\n | a = 42\n}` and module-qualified base `r`.
        let upd_ml = RawTree {
            kind: RawKind::Brace(vec![
                Spanned::new(vec![mk_iden("r", false), mk_op("|")], sp()),
                Spanned::new(vec![mk_iden("a", true), mk_op("="), mk_int(42)], sp()),
            ]),
            span: sp(),
        };
        let mut b4 = HashSet::new();
        collect_macro_binders(&upd_ml, &mut b4);
        assert!(b4.is_empty());
        let res4 = apply_hygiene(upd_ml, &b4, 1, false, None);
        let TokenTree::Brace(ref out4) = res4.item else {
            unreachable!()
        };
        assert!(matches!(&out4[0].item[0].item, TokenTree::Iden(s) if s == "r"));
        assert!(matches!(&out4[0].item[1].item, TokenTree::Op(op, _) if op == "|"));
        assert!(matches!(&out4[1].item[0].item, TokenTree::Iden(s) if s == "a"));

        // Repro 4b (R13-B-LOW-1 / R13-B-HIGH-1): multi-line `{\n $r\n | a = 42\n}`
        // and macro-local `{\n r\n | a = 42\n}` must NOT pun base `r` into `r = r#m1`
        // or `r = mod.r`.
        let upd_ml_lead_pipe_unq = RawTree {
            kind: RawKind::Brace(vec![
                Spanned::new(vec![mk_iden("r", false)], sp()),
                Spanned::new(
                    vec![mk_op("|"), mk_iden("a", true), mk_op("="), mk_int(42)],
                    sp(),
                ),
            ]),
            span: sp(),
        };
        let mut b4b = HashSet::new();
        collect_macro_binders(&upd_ml_lead_pipe_unq, &mut b4b);
        assert!(b4b.is_empty());
        let res4b = apply_hygiene(upd_ml_lead_pipe_unq, &b4b, 1, false, None);
        let TokenTree::Brace(ref out4b) = res4b.item else {
            unreachable!()
        };
        assert_eq!(out4b[0].item.len(), 1);
        assert!(matches!(&out4b[0].item[0].item, TokenTree::Iden(s) if s == "r"));
        assert!(matches!(&out4b[1].item[0].item, TokenTree::Op(op, _) if op == "|"));
        assert!(matches!(&out4b[1].item[1].item, TokenTree::Iden(s) if s == "a"));

        let upd_ml_local_base = RawTree {
            kind: RawKind::Brace(vec![
                Spanned::new(vec![mk_iden("r", true)], sp()),
                Spanned::new(
                    vec![mk_op("|"), mk_iden("a", true), mk_op("="), mk_iden("v", true)],
                    sp(),
                ),
            ]),
            span: sp(),
        };
        let mut b4c = HashSet::new();
        b4c.insert("r".to_string());
        b4c.insert("v".to_string());
        let res4c = apply_hygiene(upd_ml_local_base.clone(), &b4c, 7, false, None);
        let TokenTree::Brace(ref out4c) = res4c.item else {
            unreachable!()
        };
        assert_eq!(
            out4c[0].item.len(),
            1,
            "macro-local base `r` must rename to `r#m7`, not pun `r = r#m7`"
        );
        assert!(matches!(&out4c[0].item[0].item, TokenTree::Iden(s) if s == "r#m7"));
        assert!(matches!(&out4c[1].item[0].item, TokenTree::Op(op, _) if op == "|"));
        assert!(matches!(&out4c[1].item[1].item, TokenTree::Iden(s) if s == "a"));
        assert!(matches!(&out4c[1].item[3].item, TokenTree::Iden(s) if s == "v#m7"));

        let qual_path = vec!["M".to_string()];
        let mut qual_exports = HashSet::new();
        qual_exports.insert("r".to_string());
        let empty_set = HashSet::new();
        let res4d = apply_hygiene(
            upd_ml_local_base,
            &empty_set,
            7,
            false,
            Some((&qual_path, &qual_exports, &empty_set)),
        );
        let TokenTree::Brace(ref out4d) = res4d.item else {
            unreachable!()
        };
        let line0_rendered: Vec<String> = out4d[0]
            .item
            .iter()
            .map(|t| match &t.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                TokenTree::Op(op, _) => op.clone(),
                _ => "?".to_string(),
            })
            .collect();
        assert_eq!(
            line0_rendered,
            vec!["M", ".", "r"],
            "module-qualified base `r` must become `M.r`, not `r = M.r`"
        );

        // Repro 4e (R13-B-HIGH-1): `{ :k v :: Int | y }` and `{ k v :: Int | y }` must
        // never split `|` as a record update or pun `y` into `y = y#m1`.
        let map_union = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_iden("k", true),
                    mk_iden("v", true),
                    mk_op("::"),
                    RawTree {
                        kind: RawKind::Label {
                            name: "Int".to_string(),
                            is_macro_origin: true,
                        },
                        span: sp(),
                    },
                    mk_op("|"),
                    mk_iden("y", true),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b4e = HashSet::new();
        b4e.insert("y".to_string());
        let res4e = apply_hygiene(map_union, &b4e, 3, false, None);
        let TokenTree::Brace(ref out4e) = res4e.item else {
            unreachable!()
        };
        let rendered4e: Vec<String> = out4e[0]
            .item
            .iter()
            .map(|t| match &t.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                TokenTree::Op(op, _) => op.clone(),
                _ => "?".to_string(),
            })
            .collect();
        assert_eq!(
            rendered4e,
            vec!["k", "v", "::", "Int", "|", "y#m3"],
            "type union `:: Int | y` inside brace must not pun `y` into `y = y#m3`"
        );

        // Repro 4f (R13-B-HIGH-1): literal-keyed map with type union `{ :k v :: Int | y }`,
        // map with `if-let` OR-patterns (`Some x | Err x` and `None | b = $v`), and map
        // spread `{ ..if-let Some x | Err x = ... }` must preserve hygiene without splitting `|`.
        let mk_kw = |name: &str| RawTree {
            kind: RawKind::Lit(Lit::Keyword(name.to_string())),
            span: sp(),
        };
        let mk_label = |name: &str| RawTree {
            kind: RawKind::Label {
                name: name.to_string(),
                is_macro_origin: true,
            },
            span: sp(),
        };
        let mk_block = |line: Vec<RawTree>| RawTree {
            kind: RawKind::Block(vec![Spanned::new(line, sp())]),
            span: sp(),
        };
        let map_kw_union = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_kw("k"),
                    mk_iden("v", true),
                    mk_op("::"),
                    mk_label("Int"),
                    mk_op("|"),
                    mk_iden("y", true),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b4f = HashSet::new();
        b4f.insert("y".to_string());
        let res4f = apply_hygiene(map_kw_union, &b4f, 4, false, None);
        let TokenTree::Brace(ref out4f) = res4f.item else {
            unreachable!()
        };
        let rendered4f: Vec<String> = out4f[0]
            .item
            .iter()
            .map(|t| match &t.item {
                TokenTree::Lit(Lit::Keyword(s)) => format!(":{s}"),
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                TokenTree::Op(op, _) => op.clone(),
                _ => "?".to_string(),
            })
            .collect();
        assert_eq!(rendered4f, vec![":k", "v", "::", "Int", "|", "y#m4"]);

        let map_if_let_or = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_kw("res"),
                    mk_iden("if-let", true),
                    mk_label("Some"),
                    mk_iden("x", true),
                    mk_op("|"),
                    mk_label("Err"),
                    mk_iden("x", true),
                    mk_op("="),
                    mk_label("Some"),
                    mk_int(1),
                    mk_block(vec![mk_iden("x", false), mk_iden("else", true), mk_int(0)]),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b4g = HashSet::new();
        collect_macro_binders(&map_if_let_or, &mut b4g);
        assert!(
            b4g.contains("x"),
            "map `if-let Some x | Err x` must collect `x` as macro binder: {b4g:?}"
        );
        let res4g = apply_hygiene(map_if_let_or, &b4g, 5, false, None);
        let dbg4g = format!("{res4g:?}");
        assert!(
            dbg4g.contains("Iden(\"x#m5\")") && dbg4g.contains("Iden(\"x\")"),
            "macro-origin `x` must rename to `x#m5` while unquoted `$body` stays `x`: {dbg4g}"
        );

        let map_if_let_b_eq = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_kw("res"),
                    mk_iden("if-let", true),
                    mk_label("None"),
                    mk_op("|"),
                    mk_iden("b", true),
                    mk_op("="),
                    mk_iden("v", false),
                    mk_block(vec![mk_iden("b", true), mk_iden("else", true), mk_int(0)]),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b4h = HashSet::new();
        collect_macro_binders(&map_if_let_b_eq, &mut b4h);
        assert!(
            b4h.contains("b"),
            "map `if-let None | b = $v` must collect `b` as binder, not record field: {b4h:?}"
        );
        let res4h = apply_hygiene(map_if_let_b_eq, &b4h, 6, false, None);
        let dbg4h = format!("{res4h:?}");
        assert!(
            dbg4h.matches("Iden(\"b#m6\")").count() == 2,
            "both pattern and body `b` must rename to `b#m6`: {dbg4h}"
        );

        let map_spread_if_let = RawTree {
            kind: RawKind::Brace(vec![Spanned::new(
                vec![
                    mk_op(".."),
                    mk_iden("if-let", true),
                    mk_label("Some"),
                    mk_iden("x", true),
                    mk_op("|"),
                    mk_label("Err"),
                    mk_iden("x", true),
                    mk_op("="),
                    mk_label("Some"),
                    mk_int(1),
                    mk_block(vec![mk_iden("x", false), mk_iden("else", true), mk_int(0)]),
                ],
                sp(),
            )]),
            span: sp(),
        };
        let mut b4i = HashSet::new();
        collect_macro_binders(&map_spread_if_let, &mut b4i);
        assert!(
            b4i.contains("x"),
            "map spread `..if-let Some x | Err x` must collect `x` as binder: {b4i:?}"
        );
        let res4i = apply_hygiene(map_spread_if_let, &b4i, 8, false, None);
        let dbg4i = format!("{res4i:?}");
        assert!(
            dbg4i.contains("Iden(\"x#m8\")") && dbg4i.contains("Iden(\"x\")"),
            "spread macro-origin `x` must rename to `x#m8` while unquoted stays `x`: {dbg4i}"
        );

        // R12-B-MED-3: `clean_none_cache` must not poison `if-let` immediately followed by `,`.
        let m3_toks = read_line("if-let , x");
        let opts_comma_eq = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: true,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let mut m3_cache = BlockTermCaches::default();
        assert_eq!(
            find_block_terminated_end(&m3_toks, 1, opts_comma_eq, Some(&mut m3_cache)),
            find_block_terminated_end(&m3_toks, 1, opts_comma_eq, None)
        );
        let m3_toks2 = read_line("if-let a , x");
        let mut m3_cache2 = BlockTermCaches::default();
        assert_eq!(
            find_block_terminated_end(&m3_toks2, 1, opts_comma_eq, Some(&mut m3_cache2)),
            None
        );
        assert_eq!(
            find_block_terminated_end(&m3_toks2, 2, opts_comma_eq, Some(&mut m3_cache2)),
            Some(2),
            "comma at arg_start must stop at Some(2) even after prior scan cached None at arg_start=1"
        );

        // 11. R12-A-HIGH-5: `comma_sealed` skipped in `unsat_accept` (both `find_block_terminated_end`
        //     and `find_cond_block_indices`) so sealed `Disallow` frames do not inflate pending count.
        let r12_seal = read_line(
            "when-pipe x + if grammar do 1 end + match cond do | _ -> 2 end, when-pipe cond do | _ -> 3 end do 4 end do 5 end",
        );
        let opts_plain = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        assert_eq!(
            find_block_terminated_end(&r12_seal, 1, opts_plain, None),
            Some(r12_seal.len()),
            "R12-A-HIGH-5: outer when-pipe must close at final `do 5 end` (pending_sum = 1, not 2)"
        );
        let r12_seal_flags = find_cond_block_indices(
            &r12_seal,
            InlineExpandCtx::BLOCK_LINE,
        );
        // Second `cond` (for `when-pipe cond do | _ -> 3 end`) must be marked `true` when `do 5 end` closes outer `when-pipe`,
        // while first `cond` (for sealed `match cond do | _ -> 2 end`) must stay `false`.
        let cond_positions: Vec<usize> = r12_seal
            .iter()
            .enumerate()
            .filter_map(|(idx, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(idx))
            .collect();
        assert_eq!(cond_positions.len(), 2);
        assert!(!r12_seal_flags[cond_positions[0]]);
        assert!(r12_seal_flags[cond_positions[1]]);

        // 12. R12-B-LOW-1: `where` allows conditional-bind start in `prev_allows_cond_bind_tt`.
        let where_cb = read_line("p where if-let a, b =");
        assert!(
            eq_belongs_to_conditional_bind_tt(&where_cb, InlineExpandCtx::BLOCK_LINE),
            "R12-B-LOW-1: `where if-let a, b =` must recognize conditional-bind `=`"
        );
    }

    #[test]
    fn wave13b15_audit_r13_barrier_and_confirmed_second_parity_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r13_u>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };

        // 1. R13-B-CRIT-1: mixed-kind tentative barrier and `top_accepts_unbarred`
        //    across `find_cond_block_indices` and `find_block_terminated_end`.
        let r1a = read_line(
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end do | _ -> 5 end",
        );
        let flags_1a = find_cond_block_indices(&r1a, InlineExpandCtx::BLOCK_LINE);
        let cond_1a = r1a
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
            .unwrap();
        assert!(
            flags_1a[cond_1a],
            "R13-B-CRIT-1 1A: inner match cond must be marked true across Disallow barrier"
        );

        let r1b = read_line(
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end do 5 end",
        );
        let flags_1b = find_cond_block_indices(&r1b, InlineExpandCtx::BLOCK_LINE);
        let cond_1b = r1b
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
            .unwrap();
        assert!(
            flags_1b[cond_1b],
            "R13-B-CRIT-1 1B: inner match cond must be marked true when Require barrier stays intact"
        );
        let r1b_wp = read_line(
            "when-pipe match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end do 5 end",
        );
        let opts_plain = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        assert_eq!(
            find_block_terminated_end(&r1b_wp, 1, opts_plain, None),
            Some(r1b_wp.len()),
            "R13-B-CRIT-1 1B: outer when-pipe must not swallow inner match barrier"
        );

        let r1c = read_line(
            "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end do | y -> y end",
        );
        let flags_1c = find_cond_block_indices(&r1c, InlineExpandCtx::BLOCK_LINE);
        let conds_1c: Vec<usize> = r1c
            .iter()
            .enumerate()
            .filter_map(|(i, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(i))
            .collect();
        assert_eq!(conds_1c.len(), 2);
        assert!(
            flags_1c[conds_1c[0]] && !flags_1c[conds_1c[1]],
            "R13-B-CRIT-1 1C (updated for R22-B-HIGH-1 barless-arm parity): outer cond1 must be true while inner cond2 stays false, got {:?}",
            (flags_1c[conds_1c[0]], flags_1c[conds_1c[1]])
        );

        // 2. R14-A-HIGH-1 / R14-B-HIGH-1 / R14-A-HIGH-3 / R15-A-H1 / R15-B-HIGH-3:
        //    randomized cache-vs-uncached differential parity for
        //    `find_block_terminated_end` across ALL 32
        //    `(starts_before_eq, stop_at_comma, stop_at_else, stop_at_arrow, reserve_outer_block)`
        //    option combinations sharing ONE `BlockTermCaches` over 3,000+ random
        //    streams (including targeted `match + if grammar do 1 end ... do 2 end`
        //    and `->` guard shapes).
        let vocab_toks: Vec<Spanned<TokenTree>> = [
            "if",
            "if-let",
            "when-pipe",
            "match",
            "cond",
            "grammar",
            "handle",
            "with",
            "=",
            ",",
            "else",
            "->",
            "+",
            "x",
            "do 1 end",
            "do | _ -> 1 end",
            "do x -> x end",
        ]
        .iter()
        .map(|s| read_line(s).into_iter().next().unwrap())
        .collect();
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let next_rng = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        let mut all_opt_combos_16 = Vec::with_capacity(16);
        for sbe in [false, true] {
            for sac in [false, true] {
                for sae in [false, true] {
                    for rob in [false, true] {
                        all_opt_combos_16.push((sbe, sac, sae, rob));
                    }
                }
            }
        }
        // 3,000 general streams (toggling `stop_at_arrow` so all 32 option tuples are covered)
        // plus 300 targeted `match + if grammar do 1 end + ... + do 2 end` streams covering
        // `IE_TENT_NONBAR_*` and `IE_POP1_TENT_DISALLOW_*` paths.
        let tok_match = read_line("match").into_iter().next().unwrap();
        let tok_if = read_line("if").into_iter().next().unwrap();
        let tok_grammar = read_line("grammar").into_iter().next().unwrap();
        let tok_nb = read_line("do 1 end").into_iter().next().unwrap();
        for case_idx in 0..3_300usize {
            let mut toks = Vec::with_capacity(20);
            if case_idx >= 3_000 {
                // Targeted `match + if grammar do 1 end + <rand> + do 1 end` shape
                let prefix_len = next_rng(&mut seed) % 4;
                for _ in 0..prefix_len {
                    toks.push(vocab_toks[next_rng(&mut seed) % vocab_toks.len()].clone());
                }
                toks.push(tok_match.clone());
                toks.push(tok_if.clone());
                toks.push(tok_grammar.clone());
                toks.push(tok_nb.clone());
                let mid_len = 1 + (next_rng(&mut seed) % 6);
                for _ in 0..mid_len {
                    toks.push(vocab_toks[next_rng(&mut seed) % vocab_toks.len()].clone());
                }
                toks.push(tok_nb.clone());
            } else {
                let len = 5 + (next_rng(&mut seed) % 14);
                for _ in 0..len {
                    toks.push(vocab_toks[next_rng(&mut seed) % vocab_toks.len()].clone());
                }
            }
            let mut caches = BlockTermCaches::default();
            let arrow_modes: &[bool] = if !(300..3_000).contains(&case_idx) {
                &[false, true]
            } else if case_idx % 2 == 0 {
                &[false]
            } else {
                &[true]
            };
            for &stop_at_arrow in arrow_modes {
                for &(starts_before_eq, stop_at_comma, stop_at_else, reserve_outer_block) in
                    &all_opt_combos_16
                {
                    let opts = BlockTermOpts {
                        starts_before_eq,
                        stop_at_comma,
                        stop_at_else,
                        stop_at_arrow,
                        reserve_outer_block,
                        cond_blocks: None,
                    };
                    for arg_start in 0..toks.len() {
                        let cached =
                            find_block_terminated_end(&toks, arg_start, opts, Some(&mut caches));
                        let uncached = find_block_terminated_end(&toks, arg_start, opts, None);
                        assert_eq!(
                            cached, uncached,
                            "R15 32-combo parity mismatch case={case_idx} arg_start={arg_start} opts=({starts_before_eq},{stop_at_comma},{stop_at_else},{stop_at_arrow},{reserve_outer_block}) toks={toks:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r14_oracle_cross_engine_and_perf_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r14_u>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };

        // 1. R14-B-CRIT-1: 3-block / 4-block / 5-block deferred flag precision in
        //    `raw_find_cond_and_arm_blocks`, `find_cond_block_indices`,
        //    `find_block_terminated_end`, and `format::test_precompute_cond_and_grammar_flags`.
        let check_3_4_5 = |label: &str,
                           src: &str,
                           expected_fmt_flags: &[bool],
                           expected_cond_flags: &[bool]| {
            let toks = read_line(src);
            let cond_flags_full = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let cond_picked: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(s) if s == "cond")
                        .then_some(cond_flags_full.get(i).copied().unwrap_or(false))
                })
                .collect();
            assert_eq!(
                cond_picked, expected_cond_flags,
                "{label}: find_cond_block_indices mismatch"
            );
            let (_, fmt_picked) = crate::format::test_precompute_cond_and_grammar_flags(src);
            assert_eq!(
                fmt_picked, expected_fmt_flags,
                "{label}: precompute_cond_is_form mismatch"
            );
        };

        // 1A: 3-block, 4-block-bar (1A-short), 4-block-nonbar, 5-block.
        check_3_4_5(
            "1A-3block",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end",
            &[false, false],
            &[false],
        );
        check_3_4_5(
            "1A-4block-bar",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do | _ -> 4 end",
            &[false, true],
            &[true],
        );
        check_3_4_5(
            "1A-4block-nonbar",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end",
            &[false, false],
            &[false],
        );
        check_3_4_5(
            "1A-5block",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end do | _ -> 5 end",
            &[true, true],
            &[true],
        );
        // 1B: 3-block, 4-block-nonbar (1B-short), 4-block-bar, 5-block.
        check_3_4_5(
            "1B-3block",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end",
            &[false, false],
            &[false],
        );
        check_3_4_5(
            "1B-4block-nonbar",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do 4 end",
            &[false, true],
            &[false],
        );
        check_3_4_5(
            "1B-4block-bar",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end",
            &[false, false],
            &[false],
        );
        check_3_4_5(
            "1B-5block",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end do 5 end",
            &[true, true],
            &[true],
        );
        // 1C: 3-block, 4-block, 5-block.
        check_3_4_5(
            "1C-3block",
            "match match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end",
            &[false, false],
            &[false, false],
        );
        check_3_4_5(
            "1C-4block",
            "match match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end do | y -> y end",
            &[true, false],
            &[true, false],
        );
        check_3_4_5(
            "1C-5block",
            "match match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end do | y -> y end do | z -> z end",
            &[true, true],
            &[true, true],
        );

        // 1b. Verify `raw_find_cond_and_arm_blocks` deferred `arm_flags` precision on
        //     `1A` and `1B` 3/4/5-block shapes (including `1B-4block-bar` vs `1B-5block`).
        fn tt_to_raw(t: &Spanned<TokenTree>) -> RawTree {
            let kind = match &t.item {
                TokenTree::Iden(s) => RawKind::Iden {
                    name: s.clone(),
                    is_macro_origin: false,
                },
                TokenTree::Label(s) => RawKind::Label {
                    name: s.clone(),
                    is_macro_origin: false,
                },
                TokenTree::Op(s, sp) => RawKind::Op(s.clone(), *sp),
                TokenTree::Lit(l) => RawKind::Lit(l.clone()),
                TokenTree::Placeholder(p) => RawKind::Placeholder(*p),
                TokenTree::Form(xs) => RawKind::Form(xs.iter().map(tt_to_raw).collect()),
                TokenTree::FnForm(xs) => RawKind::FnForm(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Set(xs) => RawKind::Set(xs.iter().map(tt_to_raw).collect()),
                TokenTree::List(xs) => RawKind::List(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Block(ls) => RawKind::Block(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
                TokenTree::Brace(ls) => RawKind::Brace(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
            };
            RawTree {
                kind,
                span: t.span.clone(),
            }
        }
        let check_raw_arms = |label: &str,
                              src: &str,
                              exp_cond_blocks: &[usize],
                              exp_arm_blocks: &[usize]| {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r14_raw>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let raw = tt_to_raw(&tree);
            let RawKind::Block(lines) = raw.kind else {
                panic!("expected root Block");
            };
            let seq = &lines[0].item;
            let (cf, af) = raw_find_cond_and_arm_blocks(seq);
            let blk_indices: Vec<usize> = seq
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(t.kind, RawKind::Block(_)).then_some(i))
                .collect();
            let got_c: Vec<usize> = blk_indices
                .iter()
                .enumerate()
                .filter_map(|(ord, &bi)| cf.get(bi).copied().unwrap_or(false).then_some(ord))
                .collect();
            let got_a: Vec<usize> = blk_indices
                .iter()
                .enumerate()
                .filter_map(|(ord, &bi)| af.get(bi).copied().unwrap_or(false).then_some(ord))
                .collect();
            assert_eq!(got_c, exp_cond_blocks, "{label}: raw cond_flags mismatch");
            assert_eq!(got_a, exp_arm_blocks, "{label}: raw arm_flags mismatch");
        };
        check_raw_arms(
            "raw_1A_3block",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end",
            &[],
            &[1, 2],
        );
        check_raw_arms(
            "raw_1A_4block_nonbar",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end",
            &[],
            &[1, 2],
        );
        check_raw_arms(
            "raw_1A_5block",
            "match if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end do | _ -> 5 end",
            &[1],
            &[2, 4],
        );
        check_raw_arms(
            "raw_1B_3block",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end",
            &[],
            &[0],
        );
        check_raw_arms(
            "raw_1B_4block_bar",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end",
            &[],
            &[0],
        );
        check_raw_arms(
            "raw_1B_5block",
            "if match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end do 5 end",
            &[0],
            &[3],
        );

        // 2. R14-B-CRIT-1 Repro 4: 3-block barriers under outer `when-pipe` and `if-let`.
        let opts_plain = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let opts_cb = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let wp_dis = read_line(
            "when-pipe if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end",
        );
        assert_eq!(
            find_block_terminated_end(&wp_dis, 1, opts_plain, None),
            Some(wp_dis.len())
        );
        let wp_req = read_line(
            "when-pipe match cond do | _ -> 1 end + if grammar do 2 end do 3 end",
        );
        assert_eq!(
            find_block_terminated_end(&wp_req, 1, opts_plain, None),
            Some(wp_req.len())
        );
        let il_req = read_line(
            "if-let x = match cond do | _ -> 1 end + if grammar do 2 end do 3 end",
        );
        assert_eq!(
            find_block_terminated_end(&il_req, 1, opts_cb, None),
            Some(il_req.len())
        );

        // 3. R14-A-HIGH-1 / R14-B-HIGH-1: explicit `confirmed_second_safe_cache`
        //    poisoning tests (mode bits + depth > 0 Disallow shielding Optional outer).
        let poison_shield = read_line(
            "if-let x = grammar do 1 end do 2 end + if grammar do 3 end + when-pipe cond do | _ -> 4 end do | _ -> 5 end",
        );
        let mut poison_cache = BlockTermCaches::default();
        let opts_opt_res = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: true,
            cond_blocks: None,
        };
        let opts_dis_res = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: true,
            cond_blocks: None,
        };
        for s in 0..poison_shield.len() {
            for &opts in &[opts_dis_res, opts_opt_res] {
                assert_eq!(
                    find_block_terminated_end(&poison_shield, s, opts, Some(&mut poison_cache)),
                    find_block_terminated_end(&poison_shield, s, opts, None),
                    "R14 confirmed_second_safe_cache poisoning at s={s}"
                );
            }
        }

        // 4. R14-A-HIGH-3: DoS Bypass 3A (`reserve_outer_block == false`) and
        //    Bypass 3B (`confirmed_second` Hit cache), each strictly O(N).
        let bypass_3a = format!(
            "{}{}",
            "|> if-let _ = grammar do end do | end ".repeat(260),
            "a ".repeat(4500)
        );
        assert!(bypass_3a.len() < 20_000);
        let toks_3a = read_line(&bypass_3a);
        let opts_3a = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: true,
            stop_at_else: true,
            stop_at_arrow: false,
            reserve_outer_block: false,
            cond_blocks: None,
        };
        let mut caches_3a = BlockTermCaches::default();
        #[cfg(feature = "std")]
        let t_3a = std::time::Instant::now();
        for (i, t) in toks_3a.iter().enumerate() {
            if matches!(&t.item, TokenTree::Iden(s) if s == "if-let") {
                let _ = find_block_terminated_end(&toks_3a, i + 1, opts_3a, Some(&mut caches_3a));
            }
        }
        #[cfg(feature = "std")]
        assert!(
            t_3a.elapsed() < std::time::Duration::from_secs(2),
            "R14-A-HIGH-3 Bypass 3A took {:?}",
            t_3a.elapsed()
        );

        let bypass_3b = format!(
            "{}{}{}",
            "if if-let x = grammar do end do end ".repeat(300),
            "a ".repeat(3000),
            "do end ".repeat(301)
        );
        assert!(bypass_3b.len() < 20_000);
        let toks_3b = read_line(&bypass_3b);
        let opts_3b = BlockTermOpts {
            starts_before_eq: true,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: true,
            cond_blocks: None,
        };
        let mut caches_3b = BlockTermCaches::default();
        #[cfg(feature = "std")]
        let t_3b = std::time::Instant::now();
        for (i, t) in toks_3b.iter().enumerate() {
            if matches!(&t.item, TokenTree::Iden(s) if s == "if-let") {
                let _ = find_block_terminated_end(&toks_3b, i + 1, opts_3b, Some(&mut caches_3b));
            }
        }
        #[cfg(feature = "std")]
        assert!(
            t_3b.elapsed() < std::time::Duration::from_secs(2),
            "R14-A-HIGH-3 Bypass 3B took {:?}",
            t_3b.elapsed()
        );

        // 5. R14-A-HIGH-4: `collect_seq_pattern_ranges` O(N) on 1,000 `if-let`s inside match arm.
        let mut raw_h4 = Vec::with_capacity(6_100);
        let sp = crate::common::Span::point(&crate::common::Source::source(""), 0);
        let mk_i = |s: &str| RawTree {
            kind: RawKind::Iden {
                name: s.to_string(),
                is_macro_origin: true,
            },
            span: sp.clone(),
        };
        let mk_o = |s: &str| RawTree {
            kind: RawKind::Op(s.to_string(), OpSpacing::Spaced),
            span: sp.clone(),
        };
        raw_h4.push(mk_i("a"));
        raw_h4.push(mk_i("if"));
        for _ in 0..1_000 {
            raw_h4.push(mk_i("if-let"));
            raw_h4.push(mk_i("x"));
            raw_h4.push(mk_o("="));
            raw_h4.push(mk_i("v"));
            raw_h4.push(RawTree {
                kind: RawKind::Block(Vec::new()),
                span: sp.clone(),
            });
        }
        raw_h4.push(mk_o("->"));
        raw_h4.push(mk_i("y"));
        #[cfg(feature = "std")]
        let t_h4 = std::time::Instant::now();
        let ranges_h4 = collect_seq_pattern_ranges(&raw_h4, SeqLineCtx::MatchArmLine);
        assert!(ranges_h4.len() >= 1_000);
        #[cfg(feature = "std")]
        assert!(
            t_h4.elapsed() < std::time::Duration::from_secs(1),
            "R14-A-HIGH-4 collect_seq_pattern_ranges took {:?}",
            t_h4.elapsed()
        );

        // 6. R14-B-CRIT-1 / R15-A-L1: strict 5-way backtracking oracle +
        //    recursive-descent parser consistency across `find_owner_block`,
        //    `find_block_terminated_end`, `find_cond_block_indices`,
        //    `raw_find_cond_and_arm_blocks`, `precompute_cond_is_form` (BOTH
        //    `cond` AND `grammar` flags), and unconditional `DoEndElseTracker`.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum OTok {
            If,
            Match,
            WhenPipe,
            CondBar,
            GramNb,
            Nb,
            Bar,
            Unb,
            Atom,
            Comma,
        }
        fn oracle_can_close_outer(
            stream: &[OTok],
            outer: BarBodyKind,
            close_pos: usize,
            mask: u32,
        ) -> bool {
            // Stack entries: (bar_kind, has_expr, saw_cond_bar, saw_gram_nb, comma_sealed_by)
            let mut stack: Vec<(BarBodyKind, bool, bool, bool, Option<usize>)> =
                vec![(outer, false, false, false, None)];
            let mut bit = 0u32;
            let mut prev_was_cond_bar = false;
            for (idx, &tok) in stream.iter().enumerate() {
                match tok {
                    OTok::If => {
                        if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                            *has_expr = true;
                        }
                        stack.push((BarBodyKind::Disallow, false, false, false, None));
                        prev_was_cond_bar = false;
                    }
                    OTok::Match => {
                        if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                            *has_expr = true;
                        }
                        stack.push((BarBodyKind::Require, false, false, false, None));
                        prev_was_cond_bar = false;
                    }
                    OTok::WhenPipe => {
                        if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                            *has_expr = true;
                        }
                        stack.push((BarBodyKind::Optional, false, false, false, None));
                        prev_was_cond_bar = false;
                    }
                    OTok::Atom => {
                        if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                            *has_expr = true;
                        }
                        prev_was_cond_bar = false;
                    }
                    OTok::Comma => {
                        let Some(&(top, _, top_sc, top_sg, _)) = stack.last() else {
                            return false;
                        };
                        if matches!(top, BarBodyKind::Disallow | BarBodyKind::Optional)
                            && (top_sc || top_sg)
                        {
                            return false;
                        }
                        if top == BarBodyKind::Require && top_sc {
                            let top_idx = stack.len() - 1;
                            for j in (0..top_idx).rev() {
                                let (bk, _, sc, sg, ref mut cs) = stack[j];
                                if !(sc || sg) {
                                    break;
                                }
                                if matches!(bk, BarBodyKind::Disallow | BarBodyKind::Optional) {
                                    if cs.is_none() {
                                        *cs = Some(top_idx);
                                    }
                                    break;
                                }
                            }
                        }
                        prev_was_cond_bar = false;
                    }
                    OTok::CondBar => {
                        let is_form = ((mask >> bit) & 1) != 0;
                        bit += 1;
                        if is_form {
                            if let Some((top_kind, has_expr, saw_cond, saw_gram, _)) =
                                stack.last_mut()
                            {
                                *has_expr = true;
                                let tk = *top_kind;
                                let top_is_tent = *saw_cond || *saw_gram;
                                if !top_is_tent {
                                    if matches!(tk, BarBodyKind::Require | BarBodyKind::Optional) {
                                        *saw_cond = true;
                                    }
                                } else {
                                    for (bk, _, sc, sg, _) in stack.iter_mut().rev().skip(1) {
                                        if !(*sc || *sg) {
                                            if matches!(
                                                bk,
                                                BarBodyKind::Require | BarBodyKind::Optional
                                            ) {
                                                *sc = true;
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                            prev_was_cond_bar = true;
                        } else {
                            let Some(&(top, _, saw_cond, saw_gram, _)) = stack.last() else {
                                return false;
                            };
                            if !matches!(top, BarBodyKind::Require | BarBodyKind::Optional)
                                || saw_cond
                                || saw_gram
                            {
                                return false;
                            }
                            let popped_idx = stack.len() - 1;
                            stack.pop();
                            for entry in &mut stack {
                                if entry.4 == Some(popped_idx) {
                                    entry.4 = None;
                                }
                            }
                            if stack.is_empty() {
                                return idx == close_pos;
                            }
                            if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                                *has_expr = true;
                            }
                            prev_was_cond_bar = false;
                        }
                    }
                    OTok::GramNb => {
                        let is_form = ((mask >> bit) & 1) != 0;
                        bit += 1;
                        if is_form {
                            if let Some((top_kind, has_expr, saw_cond, saw_gram, _)) =
                                stack.last_mut()
                            {
                                *has_expr = true;
                                let tk = *top_kind;
                                let top_is_tent = *saw_cond || *saw_gram;
                                if !top_is_tent {
                                    if matches!(tk, BarBodyKind::Disallow | BarBodyKind::Optional) {
                                        *saw_gram = true;
                                    }
                                } else {
                                    for (bk, _, sc, sg, _) in stack.iter_mut().rev().skip(1) {
                                        if !(*sc || *sg) {
                                            if matches!(
                                                bk,
                                                BarBodyKind::Disallow | BarBodyKind::Optional
                                            ) {
                                                *sg = true;
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                            prev_was_cond_bar = false;
                        } else {
                            let Some(&(top, _, saw_cond, saw_gram, _)) = stack.last() else {
                                return false;
                            };
                            if !matches!(top, BarBodyKind::Disallow | BarBodyKind::Optional)
                                || saw_gram
                                || saw_cond
                            {
                                return false;
                            }
                            let popped_idx = stack.len() - 1;
                            stack.pop();
                            for entry in &mut stack {
                                if entry.4 == Some(popped_idx) {
                                    entry.4 = None;
                                }
                            }
                            if stack.is_empty() {
                                return idx == close_pos;
                            }
                            if let Some((_, has_expr, _, _, _)) = stack.last_mut() {
                                *has_expr = true;
                            }
                            prev_was_cond_bar = false;
                        }
                    }
                    OTok::Nb => {
                        let Some(&(top, has_expr, top_sc, top_sg, top_cs)) = stack.last() else {
                            return false;
                        };
                        if !has_expr {
                            stack.last_mut().unwrap().1 = true;
                        } else if top == BarBodyKind::Require && (top_sc || top_sg) {
                            let mut has_exp_nb = false;
                            for &(bk, _, sc, sg, _) in stack[..stack.len() - 1].iter().rev() {
                                if matches!(bk, BarBodyKind::Disallow | BarBodyKind::Optional) {
                                    has_exp_nb = true;
                                    break;
                                }
                                if !(sc || sg) {
                                    break;
                                }
                            }
                            if has_exp_nb {
                                return false;
                            }
                        } else if matches!(top, BarBodyKind::Disallow | BarBodyKind::Optional) {
                            if top_cs.is_some() {
                                return false;
                            }
                            let popped_idx = stack.len() - 1;
                            stack.pop();
                            for entry in &mut stack {
                                if entry.4 == Some(popped_idx) {
                                    entry.4 = None;
                                }
                            }
                            if stack.is_empty() {
                                return idx == close_pos;
                            }
                            if let Some((_, he, sc, sg, _)) = stack.last_mut() {
                                *he = true;
                                *sc |= top_sc;
                                *sg |= top_sg;
                            }
                        }
                        prev_was_cond_bar = false;
                    }
                    OTok::Bar => {
                        let Some(&(top, has_expr, top_sc, top_sg, _)) = stack.last() else {
                            return false;
                        };
                        if !has_expr {
                            stack.last_mut().unwrap().1 = true;
                        } else if top == BarBodyKind::Disallow && (top_sc || top_sg) {
                            let mut has_exp_bar = false;
                            for &(bk, _, sc, sg, _) in stack[..stack.len() - 1].iter().rev() {
                                if matches!(bk, BarBodyKind::Require | BarBodyKind::Optional) {
                                    has_exp_bar = true;
                                    break;
                                }
                                if !(sc || sg) {
                                    break;
                                }
                            }
                            if has_exp_bar {
                                return false;
                            }
                        } else if matches!(top, BarBodyKind::Require | BarBodyKind::Optional) {
                            let popped_idx = stack.len() - 1;
                            stack.pop();
                            for entry in &mut stack {
                                if entry.4 == Some(popped_idx) {
                                    entry.4 = None;
                                }
                            }
                            if stack.is_empty() {
                                return idx == close_pos;
                            }
                            if let Some((_, he, sc, sg, _)) = stack.last_mut() {
                                *he = true;
                                *sc |= top_sc;
                                *sg |= top_sg;
                            }
                        }
                        prev_was_cond_bar = false;
                    }
                    OTok::Unb => {
                        let Some(&(top, has_expr, top_sc, top_sg, top_cs)) = stack.last() else {
                            return false;
                        };
                        if !has_expr {
                            stack.last_mut().unwrap().1 = true;
                        } else {
                            let ok = match top {
                                BarBodyKind::Disallow | BarBodyKind::Optional => top_cs.is_none(),
                                BarBodyKind::Require => !top_sc || prev_was_cond_bar,
                            };
                            if ok {
                                let popped_idx = stack.len() - 1;
                                stack.pop();
                                for entry in &mut stack {
                                    if entry.4 == Some(popped_idx) {
                                        entry.4 = None;
                                    }
                                }
                                if stack.is_empty() {
                                    return idx == close_pos;
                                }
                                if let Some((_, he, sc, sg, _)) = stack.last_mut() {
                                    *he = true;
                                    *sc |= top_sc;
                                    *sg |= top_sg;
                                }
                            }
                        }
                        prev_was_cond_bar = false;
                    }
                }
                if idx == close_pos {
                    return false;
                }
            }
            false
        }

        // Exact recursive-descent parser simulation over `toks[lo..hi]`, recording
        // standalone `cond` and `grammar` flags using `find_owner_block_view`.
        fn rec_parse_cg_flags(toks: &[Spanned<TokenTree>], lo: usize, hi: usize, out: &mut [bool]) {
            let mut i = lo;
            while i < hi {
                match &toks[i].item {
                    TokenTree::Iden(s) if s == "if" => {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks[..hi],
                            i + 1,
                            false,
                            0,
                            None,
                            None,
                        ) {
                            rec_parse_cg_flags(toks, i + 1, b, out);
                            i = b + 1;
                            continue;
                        }
                    }
                    TokenTree::Iden(s) if s == "match" => {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks[..hi],
                            i + 1,
                            true,
                            0,
                            None,
                            None,
                        ) {
                            rec_parse_cg_flags(toks, i + 1, b, out);
                            i = b + 1;
                            continue;
                        }
                    }
                    TokenTree::Iden(s) if s == "when-pipe" => {
                        let mut view = crate::compiler::parse::TokenTreeView(&toks[..hi]);
                        if let Some(b) = crate::compiler::parse::find_owner_block_view(
                            &mut view,
                            crate::compiler::parse::OwnerBlockQuery {
                                start: i + 1,
                                end: hi,
                                slice_id: 0,
                                opts: crate::compiler::parse::OwnerBlockOpts::normal(
                                    crate::compiler::parse::ControlBarKind::Optional,
                                    true,
                                ),
                            },
                            None,
                            None,
                        ) {
                            rec_parse_cg_flags(toks, i + 1, b, out);
                            i = b + 1;
                            continue;
                        }
                    }
                    TokenTree::Iden(s)
                        if s == "cond"
                            && i + 1 < hi
                            && macro_block_starts_with_bar(&toks[i + 1].item) =>
                    {
                        out[i] = true;
                        i += 2;
                        continue;
                    }
                    TokenTree::Iden(s)
                        if s == "grammar"
                            && i + 1 < hi
                            && macro_block_is_eligible_grammar_body(&toks[i + 1].item) =>
                    {
                        out[i] = true;
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
                i += 1;
            }
        }

        let otok_vocab = [
            OTok::If,
            OTok::Match,
            OTok::WhenPipe,
            OTok::CondBar,
            OTok::GramNb,
            OTok::Nb,
            OTok::Bar,
            OTok::Unb,
            OTok::Atom,
            OTok::Comma,
        ];
        let mut seed: u64 = 0xCAFE_BABE_1234_5678;
        let next_rng = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        let mut explicit_cases: Vec<(BarBodyKind, Vec<OTok>)> = vec![
            // R15-A-C1: 3-if grammar chain (4, 5, 6 blocks) and 3-match cond chain
            (
                BarBodyKind::Disallow,
                vec![OTok::GramNb, OTok::If, OTok::GramNb, OTok::If, OTok::GramNb, OTok::Nb],
            ),
            (
                BarBodyKind::Disallow,
                vec![
                    OTok::GramNb,
                    OTok::If,
                    OTok::GramNb,
                    OTok::If,
                    OTok::GramNb,
                    OTok::Nb,
                    OTok::Nb,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                ],
            ),
            // R15-B-CRIT-1: non-adjacent Unb under Require + tentative Requires (3, 4, 5, 6 blocks)
            (
                BarBodyKind::Require,
                vec![
                    OTok::Atom,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Atom,
                    OTok::Unb,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::Atom,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Atom,
                    OTok::Unb,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::Atom,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Atom,
                    OTok::Unb,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::Atom,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Atom,
                    OTok::Unb,
                    OTok::Bar,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
            // R15-B-CRIT-2: [match0(B2, [c1]), if1(B1, [g1]), match2(B3, [c2])] + B4 (+ B5)
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
            // R15-B-CRIT-3: [match0(B2, [c1]), if1(B1, [g1]), match1(B3, [c2]), match2(B4, [c3])] + B5 (+ B6 + B7)
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
            // R15-A-M2: top_accepts_unbarred under Disallow and Optional
            (
                BarBodyKind::Disallow,
                vec![OTok::Match, OTok::CondBar, OTok::Unb, OTok::Nb],
            ),
            (
                BarBodyKind::Optional,
                vec![OTok::Match, OTok::CondBar, OTok::Unb, OTok::Bar],
            ),
            // R16-B-CRIT-2 (2a..2e): mutually exclusive multi-block cond/grammar + comma-seal
            (
                BarBodyKind::Require,
                vec![
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::CondBar,
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::Nb,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::CondBar,
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::Nb,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Disallow,
                vec![
                    OTok::Match,
                    OTok::CondBar,
                    OTok::WhenPipe,
                    OTok::GramNb,
                    OTok::If,
                    OTok::GramNb,
                    OTok::Nb,
                ],
            ),
            (
                BarBodyKind::Optional,
                vec![
                    OTok::Match,
                    OTok::CondBar,
                    OTok::If,
                    OTok::GramNb,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Bar,
                    OTok::Nb,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Comma,
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::Nb,
                    OTok::Bar,
                ],
            ),
            (
                BarBodyKind::Require,
                vec![
                    OTok::If,
                    OTok::GramNb,
                    OTok::Match,
                    OTok::CondBar,
                    OTok::Comma,
                    OTok::WhenPipe,
                    OTok::CondBar,
                    OTok::Nb,
                    OTok::Bar,
                    OTok::Bar,
                ],
            ),
        ];
        for case_idx in 0..15_000usize {
            let len = 3 + (next_rng(&mut seed) % 10);
            let mut stream = Vec::with_capacity(len);
            let mut cg_cnt = 0u32;
            let mut blk_cnt = 0u32;
            for _ in 0..len {
                let mut t = otok_vocab[next_rng(&mut seed) % otok_vocab.len()];
                if matches!(t, OTok::CondBar | OTok::GramNb | OTok::Nb | OTok::Bar | OTok::Unb) {
                    if blk_cnt >= 7 {
                        t = OTok::Atom;
                    } else {
                        if matches!(t, OTok::CondBar | OTok::GramNb) && cg_cnt >= 6 {
                            t = OTok::Nb;
                        }
                        if matches!(t, OTok::CondBar | OTok::GramNb) {
                            cg_cnt += 1;
                        }
                        blk_cnt += 1;
                    }
                }
                stream.push(t);
            }
            let outer_kind = match case_idx % 3 {
                0 => BarBodyKind::Disallow,
                1 => BarBodyKind::Require,
                _ => BarBodyKind::Optional,
            };
            explicit_cases.push((outer_kind, stream));
        }

        let mut checked_exact_oracle = 0usize;
        let mut checked_do_end_tracker = 0usize;
        for (case_idx, (outer_kind, stream)) in explicit_cases.iter().enumerate() {
            let outer_kind = *outer_kind;
            let len = stream.len();
            let cg_cnt = stream
                .iter()
                .filter(|t| matches!(t, OTok::CondBar | OTok::GramNb))
                .count() as u32;
            let mut body_parts: Vec<&str> = Vec::with_capacity(len + 1);
            let mut stream_block_tok_idx: Vec<Option<usize>> = Vec::with_capacity(len);
            let mut cur_tok_idx = 1usize; // index 0 is outer prefix keyword
            for (i, &t) in stream.iter().enumerate() {
                if i == 0 && matches!(t, OTok::Nb | OTok::Bar | OTok::Unb) {
                    body_parts.push("x");
                    cur_tok_idx += 1;
                }
                let (seg, tok_len, blk_off) = match t {
                    OTok::If => ("if", 1, None),
                    OTok::Match => ("match", 1, None),
                    OTok::WhenPipe => ("when-pipe", 1, None),
                    OTok::Atom => ("x", 1, None),
                    OTok::Comma => (",", 1, None),
                    OTok::CondBar => ("cond do | _ -> 1 end", 2, Some(1)),
                    OTok::GramNb => ("grammar do 1 end", 2, Some(1)),
                    OTok::Nb => ("do 1 end", 1, Some(0)),
                    OTok::Bar => ("do | _ -> 1 end", 1, Some(0)),
                    OTok::Unb => ("do x -> x end", 1, Some(0)),
                };
                stream_block_tok_idx.push(blk_off.map(|off| cur_tok_idx + off));
                body_parts.push(seg);
                cur_tok_idx += tok_len;
            }
            let body_str = body_parts.join(" ");
            let prefix = match outer_kind {
                BarBodyKind::Disallow => "if",
                BarBodyKind::Require => "match",
                BarBodyKind::Optional => "when-pipe",
            };
            let full_src = format!("{prefix} {body_str}");
            let toks = read_line(&full_src);

            // 5-way check 1: `find_cond_block_indices` (expand.rs) == `precompute_cond_is_form` (format.rs)
            // == `raw_find_cond_and_arm_blocks` (expand.rs) on every `cond` position, AND
            // `precompute_cond_is_form` (BOTH `cond` AND `grammar` flags) == recursive-descent parser.
            let exp_cond_all = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let exp_cond: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(s) if s == "cond")
                        .then_some(exp_cond_all.get(i).copied().unwrap_or(false))
                })
                .collect();
            let (_, fmt_cg) = crate::format::test_precompute_cond_and_grammar_flags(&full_src);
            let mut fmt_cond = Vec::new();
            let mut cg_i = 0usize;
            for t in &toks {
                if matches!(&t.item, TokenTree::Iden(s) if s == "cond") {
                    fmt_cond.push(fmt_cg[cg_i]);
                    cg_i += 1;
                } else if matches!(&t.item, TokenTree::Iden(s) if s == "grammar") {
                    cg_i += 1;
                }
            }
            assert_eq!(
                exp_cond, fmt_cond,
                "5-way cond flag mismatch case={case_idx} src={full_src:?}"
            );

            // Check `raw_find_cond_and_arm_blocks` cond flags match `find_cond_block_indices`.
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            let (raw_cf, _) = raw_find_cond_and_arm_blocks(&raw_seq);
            let raw_cond: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(s) if s == "cond")
                        .then_some(raw_cf.get(i + 1).copied().unwrap_or(false))
                })
                .collect();
            assert_eq!(
                exp_cond, raw_cond,
                "5-way raw_find_cond_and_arm_blocks cond mismatch case={case_idx} src={full_src:?}"
            );

            // Check BOTH `cond` AND `grammar` flags of `format.rs` against exact recursive-descent parse.
            let mut rec_all = vec![false; toks.len()];
            rec_parse_cg_flags(&toks, 0, toks.len(), &mut rec_all);
            let rec_cg: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(s) if s == "cond" || s == "grammar")
                        .then_some(rec_all[i])
                })
                .collect();
            assert_eq!(
                fmt_cg, rec_cg,
                "5-way format.rs (cond+grammar) vs recursive-descent parser mismatch case={case_idx} src={full_src:?}"
            );

            // 5-way check 2: `find_owner_block_view` (control.rs) == `find_block_terminated_end` (expand.rs)
            let has_comma = stream.contains(&OTok::Comma);
            let engine_res = match outer_kind {
                BarBodyKind::Disallow => {
                    crate::compiler::parse::find_owner_block(&toks, 1, false, 0, None, None)
                }
                BarBodyKind::Require => {
                    crate::compiler::parse::find_owner_block(&toks, 1, true, 0, None, None)
                }
                BarBodyKind::Optional => {
                    let mut view = crate::compiler::parse::TokenTreeView(&toks);
                    crate::compiler::parse::find_owner_block_view(
                        &mut view,
                        crate::compiler::parse::OwnerBlockQuery {
                            start: 1,
                            end: toks.len(),
                            slice_id: 0,
                            opts: crate::compiler::parse::OwnerBlockOpts::normal(
                                crate::compiler::parse::ControlBarKind::Optional,
                                true,
                            ),
                        },
                        None,
                        None,
                    )
                }
            };
            if !has_comma {
                if outer_kind == BarBodyKind::Disallow {
                    let il_src = format!("if-let x = {body_str}");
                    let il_toks = read_line(&il_src);
                    let fbt = find_block_terminated_end(&il_toks, 1, opts_cb, None);
                    let expected_fbt = engine_res.map(|b| b + 3);
                    assert_eq!(
                        fbt, expected_fbt,
                        "control.rs vs find_block_terminated_end mismatch case={case_idx} src={full_src:?}"
                    );
                } else if outer_kind == BarBodyKind::Optional {
                    let fbt = find_block_terminated_end(&toks, 1, opts_plain, None).map(|e| e - 1);
                    assert_eq!(
                        fbt, engine_res,
                        "control.rs Optional vs find_block_terminated_end mismatch case={case_idx} src={full_src:?}"
                    );
                }
            }

            // 5-way check 3: exact brute-force backtracking oracle equality (`engine_res == oracle_res`)
            // on every clean stream (no leading block-as-expr ambiguity, no Unb error-recovery fallback).
            let has_comma_before_blk = stream
                .windows(2)
                .any(|w| w[0] == OTok::Comma && matches!(w[1], OTok::Nb | OTok::Bar | OTok::Unb));
            if !matches!(stream[0], OTok::Nb | OTok::Bar | OTok::Unb | OTok::Comma)
                && !stream.contains(&OTok::Unb)
                && !has_comma_before_blk
            {
                let mut oracle_best_pos: Option<usize> = None;
                for close_pos in (0..len).rev() {
                    if (0..(1u32 << cg_cnt))
                        .any(|mask| oracle_can_close_outer(stream, outer_kind, close_pos, mask))
                    {
                        oracle_best_pos = stream_block_tok_idx[close_pos];
                        break;
                    }
                }
                let is_non_arm_recovery = outer_kind == BarBodyKind::Require
                    && oracle_best_pos.is_none()
                    && engine_res
                        .is_some_and(|b| !crate::compiler::parse::block_can_be_match_arms(&toks[b].item));
                if !is_non_arm_recovery {
                    checked_exact_oracle += 1;
                    assert_eq!(
                        engine_res, oracle_best_pos,
                        "EXACT 5-way backtracking oracle mismatch case={case_idx} src={full_src:?} stream={stream:?}"
                    );
                }
            }

            // 5-way check 4: unconditional `DoEndElseTracker` (token.rs) parity on ALL
            // `Disallow` streams without `Unb` or `,`.
            if outer_kind == BarBodyKind::Disallow
                && !stream.contains(&OTok::Unb)
                && !has_comma
                && checked_do_end_tracker < 400
            {
                if let Some(close_tok_idx) = engine_res {
                    // Replace the exact closing block at `close_tok_idx` with `do 42 else 99 end`
                    // inside `if false do 0 else if ...` and assert `Reader::read` closes the
                    // outer `if` at that exact block, leaving the exact suffix after `close_tok_idx`.
                    let mut parts_with_else = Vec::with_capacity(body_parts.len());
                    let mut cur_t = 1usize;
                    let mut replaced = false;
                    for &seg in &body_parts {
                        let (t_len, blk_off) = match seg {
                            "cond do | _ -> 1 end" => (2, Some(1)),
                            "grammar do 1 end" => (2, Some(1)),
                            "do 1 end" | "do | _ -> 1 end" | "do x -> x end" => (1, Some(0)),
                            _ => (1, None),
                        };
                        if blk_off.is_some_and(|off| cur_t + off == close_tok_idx) {
                            replaced = true;
                            match seg {
                                "grammar do 1 end" => parts_with_else.push("grammar do 42 else 99 end"),
                                "do 1 end" => parts_with_else.push("do 42 else 99 end"),
                                _ => parts_with_else.push(seg),
                            }
                        } else {
                            parts_with_else.push(seg);
                        }
                        cur_t += t_len;
                    }
                    if replaced {
                        checked_do_end_tracker += 1;
                        let else_if_src = format!(
                            "if false do 0 else if {}",
                            parts_with_else.join(" ")
                        );
                        let lexed = crate::compiler::lex::Lexer::lex(
                            crate::common::Source::named(&else_if_src, "<r15_oracle_lex>"),
                        )
                        .unwrap_or_else(|e| {
                            panic!("DoEndElseTracker lex failed on {else_if_src:?} (case={case_idx}): {e}")
                        });
                        let tree = crate::compiler::read::Reader::read(lexed).unwrap_or_else(|e| {
                            panic!("DoEndElseTracker read failed on {else_if_src:?} (case={case_idx}): {e}")
                        });
                        let TokenTree::Block(lines) = &tree.item else {
                            panic!("expected root Block");
                        };
                        let expected_tail_len = toks.len() - 1 - close_tok_idx;
                        assert_eq!(
                            lines[0].item.len(),
                            3 + expected_tail_len,
                            "DoEndElseTracker closed else-if at wrong block case={case_idx} close_tok_idx={close_tok_idx} src={else_if_src:?}"
                        );
                    }
                }
            }
        }
        assert!(
            checked_exact_oracle >= 1_000,
            "strict oracle must exercise >= 1,000 exact streams, got {checked_exact_oracle}"
        );
        assert!(
            checked_do_end_tracker >= 200,
            "DoEndElseTracker parity must exercise >= 200 streams, got {checked_do_end_tracker}"
        );
    }

    #[test]
    fn wave13b15_audit_r15_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r15_u>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };
        fn tt_to_raw(t: &Spanned<TokenTree>) -> RawTree {
            let kind = match &t.item {
                TokenTree::Iden(s) => RawKind::Iden {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Label(s) => RawKind::Label {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Op(s, sp) => RawKind::Op(s.clone(), *sp),
                TokenTree::Lit(l) => RawKind::Lit(l.clone()),
                TokenTree::Placeholder(p) => RawKind::Placeholder(*p),
                TokenTree::Form(xs) => RawKind::Form(xs.iter().map(tt_to_raw).collect()),
                TokenTree::FnForm(xs) => RawKind::FnForm(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Set(xs) => RawKind::Set(xs.iter().map(tt_to_raw).collect()),
                TokenTree::List(xs) => RawKind::List(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Block(ls) => RawKind::Block(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
                TokenTree::Brace(ls) => RawKind::Brace(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
            };
            RawTree {
                kind,
                span: t.span.clone(),
            }
        }

        // 1. R15-B-CRIT-1: Panel B 3/4/5/6-block variants across `find_owner_block`,
        //    `find_cond_block_indices`, `raw_find_cond_and_arm_blocks`, and
        //    `format::test_precompute_cond_and_grammar_flags` (both barless-arms `do y -> y + 1 end`
        //    accepted after dropping `k == t + 1` in R21-B-HIGH-1, and non-arms `do (y -> y + 1) end`).
        let b_crit1_cases: &[(&str, usize, &[bool])] = &[
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do y -> y + 1 end",
                2,
                &[false, false],
            ),
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do y -> y + 1 end do | z -> z end",
                3,
                &[true, false],
            ),
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do y -> y + 1 end do | z -> z + 10 end do | w -> w + 1 end",
                4,
                &[true, true],
            ),
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do (y -> y + 1) end do | z -> z end",
                3,
                &[false, false],
            ),
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do (y -> y + 1) end do | z -> z + 10 end do | w -> w + 1 end",
                4,
                &[true, false],
            ),
            (
                "match a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do (y -> y + 1) end do | z -> z + 10 end do | w -> w + 1 end do | q -> q end",
                5,
                &[true, true],
            ),
        ];
        for &(src, exp_blk_ord, exp_conds) in b_crit1_cases {
            let toks = read_line(src);
            let blk_indices: Vec<usize> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(t.item, TokenTree::Block(_)).then_some(i))
                .collect();
            assert_eq!(
                crate::compiler::parse::find_owner_block(&toks, 1, true, 0, None, None),
                Some(blk_indices[exp_blk_ord]),
                "R15-B-CRIT-1 find_owner_block mismatch on {src:?}"
            );
            let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let got_cf: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(s) if s == "cond")
                        .then_some(cf.get(i).copied().unwrap_or(false))
                })
                .collect();
            assert_eq!(got_cf, exp_conds, "R15-B-CRIT-1 cond flags mismatch on {src:?}");
            let (_, fmt_cg) = crate::format::test_precompute_cond_and_grammar_flags(src);
            assert_eq!(fmt_cg, exp_conds, "R15-B-CRIT-1 format flags mismatch on {src:?}");
        }

        // 2. R15-B-CRIT-2: `raw_find_cond_and_arm_blocks` must mark B2 as `cond=true, arm=false`
        //    and B3, B4 as `arm=true` on `[match0(B2,[c1]), if1(B1,[g1]), match2(B3,[c2])] + B4`.
        {
            let src = "match if grammar do 1 end + cond do | _ -> 2 end + match cond do | _ -> 3 end do | _ -> 4 end";
            let toks = read_line(src);
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            let (cf, af) = raw_find_cond_and_arm_blocks(&raw_seq);
            let blks: Vec<usize> = raw_seq
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(t.kind, RawKind::Block(_)).then_some(i))
                .collect();
            assert_eq!(blks.len(), 4);
            assert!(!cf[blks[0]] && !af[blks[0]]);
            assert!(cf[blks[1]] && !af[blks[1]], "R15-B-CRIT-2: B2 must be cond=true, arm=false");
            assert!(!cf[blks[2]] && af[blks[2]], "R15-B-CRIT-2: B3 must be arm=true");
            assert!(!cf[blks[3]] && af[blks[3]], "R15-B-CRIT-2: B4 must be arm=true");
        }

        // 3. R15-B-CRIT-3 & R15-A-C1: 6-block `if-let` / `when-pipe` / `if` / `match` chains.
        {
            let opts_cb = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let opts_wp = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let s_il = read_line(
                "if-let x = match cond do | _ -> 1 end + grammar do 2 end + if grammar do 3 end + if grammar do 4 end do 5 end do 6 end",
            );
            assert_eq!(find_block_terminated_end(&s_il, 1, opts_cb, None), Some(s_il.len()));
            let s_wp = read_line(
                "when-pipe if grammar do 1 end + cond do | _ -> 2 end + match cond do | _ -> 3 end + match cond do | _ -> 4 end do | _ -> 5 end do | _ -> 6 end",
            );
            assert_eq!(find_block_terminated_end(&s_wp, 1, opts_wp, None), Some(s_wp.len()));
        }

        // 4. R15-A-H1: 19.8 KB O(N) perf test on `find_block_terminated_end` tentative-Disallow path.
        {
            let dos_src = format!(
                "{}match if grammar do 1 end {}1 do 2 end",
                "if if-let a=".repeat(650),
                "1+".repeat(6000)
            );
            assert!(dos_src.len() < 20_000, "R15-A-H1 payload < 20 KB");
            let toks = read_line(&dos_src);
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            let mut caches = BlockTermCaches::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut calls = 0usize;
            for (i, t) in toks.iter().enumerate() {
                if matches!(&t.item, TokenTree::Iden(s) if s == "if-let") {
                    let res = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                    assert_eq!(res, None);
                    calls += 1;
                }
            }
            assert_eq!(calls, 650);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_secs(1),
                "R15-A-H1 find_block_terminated_end took {:?}",
                t0.elapsed()
            );
        }

        // 5. R15-B-HIGH-3 Repro 3, R15-B-HIGH-5, R15-A-M1, and R14-B-MED-1 preservation
        //    in `collect_seq_pattern_ranges` and `find_raw_cond_bind_rhs_end`.
        {
            let collect_names = |src: &str, ctx: SeqLineCtx| -> HashSet<String> {
                let toks = read_line(src);
                let raw: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
                let mut binders = HashSet::new();
                collect_binders_in_seq(&raw, &mut binders, ctx);
                binders
            };

            // R15-B-HIGH-3 Repro 3: `q` must be collected as second match arm binder.
            let b_h3 = collect_names(
                "p where if-let a = grammar do () end == () -> f do 42 end, q -> body",
                SeqLineCtx::MatchArmLine,
            );
            assert!(b_h3.contains("p") && b_h3.contains("a") && b_h3.contains("q"), "R15-B-HIGH-3 Repro 3 binders={b_h3:?}");

            // R15-B-HIGH-5: comma-sealed `if-let` before `, p2 if true -> f do 99 end` must collect `p2`.
            let b_h5 = collect_names(
                "p1 -> if-let x = grammar do () end == match cond do | _ -> () end, p2 if true -> f do 99 end",
                SeqLineCtx::MatchArmLine,
            );
            assert!(b_h5.contains("p1") && b_h5.contains("x") && b_h5.contains("p2"), "R15-B-HIGH-5 binders={b_h5:?}");

            // R15-A-M1: `rhs_end` never < `rhs_start`; `outer_var` after `->` not mis-collected, `z` collected.
            let b_m1 = collect_names(
                "a if if-let x = grammar do () end == () and if-let y = Some 1 |> z -> check z do y == 1 else false end -> outer_var",
                SeqLineCtx::MatchArmLine,
            );
            assert!(
                b_m1.contains("a") && b_m1.contains("x") && b_m1.contains("y") && b_m1.contains("z") && !b_m1.contains("outer_var") && !b_m1.contains("check"),
                "R15-A-M1 binders={b_m1:?}"
            );

            // R14-B-MED-1 Repro 2: nested `if-let` with `|> z -> check z` still collects `z`.
            let b_r14 = collect_names(
                "a if if-let x = if-let y = Some 2 do Some y else None end |> z -> check z do x == 2 else false end -> body",
                SeqLineCtx::MatchArmLine,
            );
            assert!(
                b_r14.contains("a") && b_r14.contains("x") && b_r14.contains("y") && b_r14.contains("z") && !b_r14.contains("check") && !b_r14.contains("body"),
                "R14-B-MED-1 nested if-let binders={b_r14:?}"
            );
        }

        // 6. R15-B-MED-1: `cond_blocks: None` vs `Some(...)` parity on `pushed_after_cs`.
        {
            let toks = read_line(
                "if-let x = grammar do 1 end do 2 end + match cond do | _ -> 3 end do | _ -> 4 end do 5 end",
            );
            let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            for rob in [false, true] {
                let opts_none = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: rob,
                    cond_blocks: None,
                };
                let opts_some = BlockTermOpts {
                    cond_blocks: Some(&cf),
                    ..opts_none
                };
                assert_eq!(
                    find_block_terminated_end(&toks, 1, opts_none, None),
                    find_block_terminated_end(&toks, 1, opts_some, None),
                    "R15-B-MED-1 cond_blocks parity mismatch rob={rob}"
                );
            }
        }

        // 7. R15-B-MED-2: `validate_quote_brace` allows `$f = expr` / `$(e) = expr`.
        {
            for src in [
                "quote { $r\n | $f = 1\n b = 2 }",
                "quote { $r\n | $f = 1 + 2 }",
                "quote { $r | a = 1, $f = 2 }",
                "quote { $r | $(e) = 1 + 2 }",
            ] {
                let toks = read_line(src);
                let TokenTree::Brace(lines) = &toks[1].item else {
                    panic!("expected Brace for {src:?}");
                };
                let line_refs: Vec<&Spanned<TokenTrees>> = lines.iter().collect();
                validate_quote_brace(&line_refs, &toks[1].span)
                    .unwrap_or_else(|e| panic!("R15-B-MED-2 failed on {src:?}: {e}"));
            }
        }

        // 8. R15-B-LOW-1: growing-slice `BlockTermCaches::handle_with_end` guard on
        //    eligible vs ineligible `grammar with do ... end`.
        {
            let opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            for src in [
                "when-pipe handle grammar with do 1 end with do | _ -> 2 end",
                "when-pipe handle grammar with do 1 else 2 end with do | _ -> 3 end",
            ] {
                let toks = read_line(src);
                let mut caches = BlockTermCaches::default();
                assert_eq!(
                    find_block_terminated_end(&toks[..4], 1, opts, Some(&mut caches)),
                    find_block_terminated_end(&toks[..4], 1, opts, None)
                );
                assert_eq!(
                    find_block_terminated_end(&toks, 1, opts, Some(&mut caches)),
                    find_block_terminated_end(&toks, 1, opts, None),
                    "R15-B-LOW-1 growing-slice handle_with_end parity failed on {src:?}"
                );
            }
        }
    }

    #[test]
    fn wave13b15_audit_r16_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r16_u>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };
        fn tt_to_raw(t: &Spanned<TokenTree>) -> RawTree {
            let kind = match &t.item {
                TokenTree::Iden(s) => RawKind::Iden {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Label(s) => RawKind::Label {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Op(s, sp) => RawKind::Op(s.clone(), *sp),
                TokenTree::Lit(l) => RawKind::Lit(l.clone()),
                TokenTree::Placeholder(p) => RawKind::Placeholder(*p),
                TokenTree::Form(xs) => RawKind::Form(xs.iter().map(tt_to_raw).collect()),
                TokenTree::FnForm(xs) => RawKind::FnForm(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Set(xs) => RawKind::Set(xs.iter().map(tt_to_raw).collect()),
                TokenTree::List(xs) => RawKind::List(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Block(ls) => RawKind::Block(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
                TokenTree::Brace(ls) => RawKind::Brace(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
            };
            RawTree {
                kind,
                span: t.span.clone(),
            }
        }

        // 1. R16-B-CRIT-2 (2a)-(2e): mutually exclusive / multi-block cond & grammar flags
        //    across expand.rs, raw, and format.rs.
        for &(src, expected_cg) in &[
            // (2a) 4-block -> [false, false, true], 5-block -> [true, true, false]
            (
                "match when-pipe cond do | _ -> 1 end cond do | _ -> 2 end when-pipe cond do | _ -> 3 end do 4 end",
                &[false, false, true][..],
            ),
            (
                "match when-pipe cond do | _ -> 1 end cond do | _ -> 2 end when-pipe cond do | _ -> 3 end do 4 end do | _ -> 5 end",
                &[true, true, false][..],
            ),
            // (2b) mixed grammar + cond under Disallow + Require:
            //      without `do 4 end`, `if` takes `B2` so `match` takes `B1` -> [false, false];
            //      with `do 4 end`, `if` takes `B4` and `match` takes `B3` -> [true, true].
            (
                "if match cond do | _ -> 1 end grammar do 2 end do | _ -> 3 end",
                &[false, false][..],
            ),
            (
                "if match cond do | _ -> 1 end grammar do 2 end do | _ -> 3 end do 4 end",
                &[true, true][..],
            ),
            // (2c) nested Optional + Require + Disallow with comma-sealing:
            //      5-block -> [false, false, true]; 6-block -> [false, true, true].
            (
                "match if grammar do 1 end match cond do | _ -> 2 end , when-pipe cond do | _ -> 3 end do 4 end do | _ -> 5 end",
                &[false, false, true][..],
            ),
            (
                "match if grammar do 1 end match cond do | _ -> 2 end , when-pipe cond do | _ -> 3 end do 4 end do | _ -> 5 end do | _ -> 6 end",
                &[false, true, true][..],
            ),
            // (2d) 3-deep mixed tentative chain:
            //      5-block -> [true, false, false]; 6-block -> [true, false, true].
            (
                "if when-pipe cond do | _ -> 1 end if grammar do 2 end match cond do | _ -> 3 end do | _ -> 4 end do 5 end",
                &[true, false, false][..],
            ),
            (
                "if when-pipe cond do | _ -> 1 end if grammar do 2 end match cond do | _ -> 3 end do | _ -> 4 end do 5 end do 6 end",
                &[true, false, true][..],
            ),
            // (2e) 5-block and 6-block cascading cross-kind deferral:
            //      5-block -> [true, false, false]; 6-block (+ `do | _ -> 5 end do 6 end`) -> [true, false, true].
            (
                "when-pipe match cond do | _ -> 1 end if grammar do 2 end match cond do | _ -> 3 end do | _ -> 4 end do 5 end",
                &[true, false, false][..],
            ),
            (
                "when-pipe match cond do | _ -> 1 end if grammar do 2 end match cond do | _ -> 3 end do | _ -> 4 end do | _ -> 5 end do 6 end",
                &[true, false, true][..],
            ),
        ] {
            let toks = read_line(src);
            let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let expected_cond: Vec<bool> = toks
                .iter()
                .filter_map(|t| match &t.item {
                    TokenTree::Iden(s) if s == "cond" => Some(true),
                    TokenTree::Iden(s) if s == "grammar" => Some(false),
                    _ => None,
                })
                .zip(expected_cg.iter().copied())
                .filter_map(|(is_c, flag)| is_c.then_some(flag))
                .collect();
            let got_exp: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(cf[i]))
                .collect();
            assert_eq!(got_exp, expected_cond, "R16-B-CRIT-2 expand mismatch on {src:?}");
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            let (raw_cf, _) = raw_find_cond_and_arm_blocks(&raw_seq);
            let got_raw: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter(|(_, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
                .map(|(i, _)| raw_cf[i + 1])
                .collect();
            assert_eq!(got_raw, expected_cond, "R16-B-CRIT-2 raw mismatch on {src:?}");
            let (_, fmt_cg) = crate::format::test_precompute_cond_and_grammar_flags(src);
            assert_eq!(fmt_cg, expected_cg, "R16-B-CRIT-2 format mismatch on {src:?}");
        }

        // 2. R16-B-CRIT-1 / R16-A-HIGH-6: `where` guard boundary across all 7 reproducers
        //    (including pipe-lambda inside guard), verified across expand, raw, AND format.
        for &(src, expected_cond) in &[
            (
                "| x where x > 0 -> when-pipe cond do | true -> Some 1 end |> z -> z do | n -> n end",
                &[true][..],
            ),
            (
                "type Pos = Int where n -> when-pipe cond do | true -> Some 1 end |> z -> z do | n -> n end",
                &[true][..],
            ),
            (
                "| a where ok -> 1 | b -> match cond do | 1 -> 2 end + f :: Int -> Int do | 3 -> 4 end",
                &[true][..],
            ),
            (
                "| x where match cond do | true -> true end -> f do | _ -> 99 end",
                &[false][..],
            ),
            (
                "| x where if-let a = grammar do () end == () -> when-pipe cond do | true -> Some 1 end do | n -> n end",
                &[true][..],
            ),
            (
                "| x where x > 0 -> 1 | y where y == 1 -> match cond do | true -> 2 end + (z -> z) 3 do | 2 -> 42 | _ -> 0 end",
                &[true][..],
            ),
            (
                "f x where x |> y -> match cond do | true -> y | false -> 0 end == 1 = f do | 3 -> 4 end",
                &[false][..],
            ),
            (
                "| x where match cond do | true -> x | false -> 0 end |> is-even -> cond do | true -> 42 | else -> 0 end",
                &[false, true][..],
            ),
            (
                "| x where match cond do | true -> x | false -> 0 end |> (a -> a == 4) -> cond do | true -> 42 | else -> 0 end",
                &[false, true][..],
            ),
        ] {
            let toks = read_line(src);
            let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let got_exp: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(cf[i]))
                .collect();
            assert_eq!(got_exp, expected_cond, "R16 where-guard expand mismatch on {src:?}");
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            let (raw_cf, _) = raw_find_cond_and_arm_blocks(&raw_seq);
            let got_raw: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter(|(_, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
                .map(|(i, _)| raw_cf[i + 1])
                .collect();
            assert_eq!(got_raw, expected_cond, "R16 where-guard raw mismatch on {src:?}");
            let (_, fmt_cg) = crate::format::test_precompute_cond_and_grammar_flags(src);
            let fmt_cond: Vec<bool> = toks
                .iter()
                .filter_map(|t| match &t.item {
                    TokenTree::Iden(s) if s == "cond" => Some(true),
                    TokenTree::Iden(s) if s == "grammar" => Some(false),
                    _ => None,
                })
                .zip(fmt_cg.iter().copied())
                .filter_map(|(is_c, flag)| is_c.then_some(flag))
                .collect();
            assert_eq!(fmt_cond, expected_cond, "R16 where-guard format mismatch on {src:?}");
        }

        // 3. R16-A-CRIT-1 / R16-B-HIGH-1: `propagate_block_end_cache` must not poison
        //    `block_end_cache` when `outer_inplace_tentative` or an ancestor in
        //    `inplace_tentative_inner` stole/advanced a block, verified on explicit reproducers
        //    AND 4,000 randomized 32-option parity trials.
        let crit1_repros = [
            "when-pipe cond do | _ -> 1 end + when-pipe grammar do 2 end + when-pipe grammar do 3 end do 4 end",
            "if-let x = match cond do | _ -> 1 end + if-let y = grammar do 2 end + if-let z = grammar do 3 end do 4 end",
            "when-pipe if grammar do 1 end + when-pipe cond do | _ -> 2 end + when-pipe cond do | _ -> 3 end do | _ -> 4 end",
            "when-pipe match cond do | _ -> 1 end + when-pipe grammar do 2 end + when-pipe grammar do 3 end do 4 end",
        ];
        for src in crit1_repros {
            let toks = read_line(src);
            let mut caches = BlockTermCaches::default();
            for mask in 0u8..32 {
                let opts = BlockTermOpts {
                    starts_before_eq: (mask & 1) != 0,
                    stop_at_comma: (mask & 2) != 0,
                    stop_at_else: (mask & 4) != 0,
                    stop_at_arrow: (mask & 8) != 0,
                    reserve_outer_block: (mask & 16) != 0,
                    cond_blocks: None,
                };
                for s in 0..toks.len() {
                    let cached = find_block_terminated_end(&toks, s, opts, Some(&mut caches));
                    let uncached = find_block_terminated_end(&toks, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R16-A-CRIT-1/B-HIGH-1 cache poisoning mismatch mask={mask} s={s} src={src:?}"
                    );
                }
            }
        }

        // 4,000-trial 32-option `BlockTermCaches` differential parity fuzzer (exercises BOTH
        // `propagate_block_end_cache` AND the upgraded composable `InnerEofTracker`).
        let bt_vocab: Vec<Spanned<TokenTree>> = [
            "if",
            "if-let",
            "when-pipe",
            "match",
            "cond",
            "grammar",
            "handle",
            "with",
            "=",
            ",",
            "else",
            "->",
            "x",
            "do 1 end",
            "do | _ -> 1 end",
            "do x -> x end",
        ]
        .iter()
        .map(|s| read_line(s).remove(0))
        .collect();
        let mut rng: u64 = 0xA11C_E501_2345_6789;
        let next_u = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        for trial in 0..4_000usize {
            let len = 4 + (next_u(&mut rng) % 12);
            let mut toks = Vec::with_capacity(len);
            for _ in 0..len {
                toks.push(bt_vocab[next_u(&mut rng) % bt_vocab.len()].clone());
            }
            let mut caches = BlockTermCaches::default();
            for _ in 0..4 {
                let mask = (next_u(&mut rng) % 32) as u8;
                let s = next_u(&mut rng) % len;
                let opts = BlockTermOpts {
                    starts_before_eq: (mask & 1) != 0,
                    stop_at_comma: (mask & 2) != 0,
                    stop_at_else: (mask & 4) != 0,
                    stop_at_arrow: (mask & 8) != 0,
                    reserve_outer_block: (mask & 16) != 0,
                    cond_blocks: None,
                };
                let cached = find_block_terminated_end(&toks, s, opts, Some(&mut caches));
                let uncached = find_block_terminated_end(&toks, s, opts, None);
                assert_eq!(
                    cached, uncached,
                    "4000-trial 32-option BlockTermCaches mismatch trial={trial} mask={mask} s={s}"
                );
            }
        }

        // 4. R16-B-MED-1: 7-block `if-let` with 2 nested `match`es before `confirmed_second`
        //    plus 6/8/9-block variants AND 2,000 randomized `cond_blocks: None` vs `Some(&cf)` trials.
        for src in [
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end do 5 end do | _ -> 6 end",
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end do 5 end do | _ -> 6 end do 7 end",
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end do 5 end do | _ -> 6 end do 7 end do 8 end",
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end do 5 end do | _ -> 6 end do | _ -> 7 end do 8 end",
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end do 5 end do | _ -> 6 end do | _ -> 7 end do 8 end do 9 end",
            "if-let x = grammar do 1 end + match cond do | _ -> 2 end + if grammar do 3 end + if grammar do 4 end do 5 end do 6 end do 7 end do 8 end",
        ] {
            for rob in [false, true] {
                let full_src;
                let (toks, start_idx) = if rob {
                    full_src = format!("if {src}");
                    (read_line(&full_src), 2)
                } else {
                    (read_line(src), 1)
                };
                let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
                let opts_none = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: rob,
                    cond_blocks: None,
                };
                let opts_some = BlockTermOpts {
                    cond_blocks: Some(&cf),
                    ..opts_none
                };
                assert_eq!(
                    find_block_terminated_end(&toks, start_idx, opts_none, None),
                    find_block_terminated_end(&toks, start_idx, opts_some, None),
                    "R16-B-MED-1 cond_blocks parity mismatch rob={rob} src={src:?}"
                );
            }
        }
        // Randomized 2,000-trial `cond_blocks: None` vs `Some(&cf)` parity fuzzer.
        {
            let mut rng: u64 = 0xD00D_F00D_B16B_00B5;
            let mut next_u64 = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            let vocab = [
                "if",
                "match",
                "when-pipe",
                "if-let x =",
                "cond",
                "grammar",
                "handle",
                "with",
                "handler",
                "do | _ -> 1 end",
                "do 1 end",
                "do end",
                ",",
                "+",
                "1",
            ];
            for trial in 0..2000usize {
                let n = 4 + (next_u64() as usize % 10);
                let mut src = String::from("if-let x =");
                for _ in 0..n {
                    src.push(' ');
                    src.push_str(vocab[next_u64() as usize % vocab.len()]);
                }
                for rob in [false, true] {
                    let full_src;
                    let (toks, start_idx) = if rob {
                        full_src = format!("if {src}");
                        (read_line(&full_src), 2)
                    } else {
                        (read_line(&src), 1)
                    };
                    let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
                    let opts_none = BlockTermOpts {
                        starts_before_eq: true,
                        stop_at_comma: (trial & 1) != 0,
                        stop_at_else: (trial & 2) != 0,
                        stop_at_arrow: false,
                        reserve_outer_block: rob,
                        cond_blocks: None,
                    };
                    let opts_some = BlockTermOpts {
                        cond_blocks: Some(&cf),
                        ..opts_none
                    };
                    assert_eq!(
                        find_block_terminated_end(&toks, start_idx, opts_none, None),
                        find_block_terminated_end(&toks, start_idx, opts_some, None),
                        "R16-B-MED-1 random trial {trial} rob={rob} src={src:?}"
                    );
                }
            }
        }

        // 5. R16-B-LOW-1: growing-slice `BlockTermCaches::handle_with_end` rejects `with =` / `with ::`.
        {
            let opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            for src in [
                "when-pipe handle with = 1 with do | _ -> 2 end",
                "when-pipe handle with :: Int with do | _ -> 2 end",
            ] {
                let toks = read_line(src);
                let mut caches = BlockTermCaches::default();
                assert_eq!(
                    find_block_terminated_end(&toks[..3], 1, opts, Some(&mut caches)),
                    find_block_terminated_end(&toks[..3], 1, opts, None)
                );
                assert_eq!(
                    find_block_terminated_end(&toks, 1, opts, Some(&mut caches)),
                    find_block_terminated_end(&toks, 1, opts, None),
                    "R16-B-LOW-1 BlockTermCaches handle_with_end mismatch on {src:?}"
                );
            }
        }

        // 6. R16-A-HIGH-7: O(N) perf on `find_cond_block_indices`, `raw_find_cond_and_arm_blocks`,
        //    and `format::test_precompute_cond_and_grammar_flags` (< 20 KB + 12,000-node amplified).
        {
            let r16_h7 = format!(
                "{}{}{}",
                "if ".repeat(550),
                "grammar do end ".repeat(550),
                "match cond do | _ -> 1 end do | _ -> 2 end ".repeat(200)
            );
            assert!(r16_h7.len() < 20_000);
            let toks = read_line(&r16_h7);
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let _ = raw_find_cond_and_arm_blocks(&raw_seq);
            let _ = crate::format::test_precompute_cond_and_grammar_flags(&r16_h7);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "R16-A-HIGH-7 took {:?}",
                t0.elapsed()
            );

            // Macro-amplified 12,000-node version.
            let big = format!(
                "{}{}{}",
                "if ".repeat(2000),
                "grammar do end ".repeat(2000),
                "match cond do | _ -> 1 end do | _ -> 2 end ".repeat(1500)
            );
            let big_toks = read_line(&big);
            assert!(big_toks.len() >= 12_000);
            #[cfg(feature = "std")]
            let t_big = std::time::Instant::now();
            let _ = find_cond_block_indices(&big_toks, InlineExpandCtx::BLOCK_LINE);
            #[cfg(feature = "std")]
            assert!(
                t_big.elapsed() < std::time::Duration::from_millis(500),
                "R16-A-HIGH-7 12k-node amplified took {:?}",
                t_big.elapsed()
            );
        }

        // 7. R16-A-HIGH-1: O(N) perf on `collect_seq_pattern_ranges` / `find_raw_cond_bind_rhs_end`
        //    with 18 `if-let` calls over `"if "*3200 + ","*9800 + do 1 end`.
        {
            let h1_src = format!(
                "{}{}{}do 1 end",
                "if-let x = ".repeat(18),
                "if ".repeat(3200),
                ",".repeat(9800),
            );
            assert!(h1_src.len() < 20_000);
            let toks = read_line(&h1_src);
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = collect_seq_pattern_ranges(&raw_seq, SeqLineCtx::BlockLine);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "R16-A-HIGH-1 collect_seq_pattern_ranges took {:?}",
                t0.elapsed()
            );
        }

        // 8. R16-A-HIGH-2: O(N) perf on ALL 4 `inner_eof_cache` bypass patterns + depth-5 tentative.
        {
            let h2_payloads = [
                // Inert tokens + tentative over empty unsat
                format!(
                    "{}{}1",
                    "if-let x = match cond do | _ -> 1 end ".repeat(200),
                    "1+".repeat(5700)
                ),
                // Rejected non-arm blocks under unsat Require
                format!(
                    "{}match 1 {}",
                    "if-let x = ".repeat(500),
                    "do 1 end ".repeat(1500)
                ),
                // Rejected bar blocks under unsat/tentative Disallow
                format!(
                    "{}if grammar do 1 end {}",
                    "if-let x = ".repeat(500),
                    "do | _ -> 2 end ".repeat(850)
                ),
                // Depth-5 tentative frames + inert tokens + unclosed handle
                format!(
                    "{}handle if grammar do 1 end + when-pipe cond do | _ -> 2 end + match cond do | _ -> 3 end + if grammar do 4 end + when-pipe grammar do 5 end {}",
                    "if-let x = ".repeat(500),
                    "1+".repeat(5500)
                ),
            ];
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            for (idx, src) in h2_payloads.iter().enumerate() {
                assert!(src.len() < 20_000, "R16-A-HIGH-2 payload {idx} < 20 KB");
                let toks = read_line(src);
                let mut caches = BlockTermCaches::default();
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                for (i, t) in toks.iter().enumerate() {
                    if matches!(&t.item, TokenTree::Iden(s) if s == "if-let") {
                        let _ = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                    }
                }
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(500),
                    "R16-A-HIGH-2 payload {idx} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 9. R16-A-HIGH-3 Repro 1: `try_expand_inline_match_macro` immediate-stop fast-path.
        {
            let h3_1 = format!(
                "{}{}1",
                "match when |> if grammar do end cond do | end ".repeat(220),
                "1+".repeat(4900)
            );
            assert!(h3_1.len() < 20_000);
            let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                &h3_1,
                "<r16_h3_1>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "R16-A-HIGH-3 Repro 1 expand took {:?}",
                t0.elapsed()
            );
        }

        // 10. End-to-end eval and format round-trip verification of valid KK programs for
        //     R16-B-CRIT-1 (`where`), R16-A-HIGH-4 / R16-B-HIGH-2 (ineligible `grammar`),
        //     and R16-A-HIGH-5 (`when-pipe ... && match cond` / `grammar` / `actions` + `else`).
        for (src, expected_int) in [
            (
                "match 1 do\n    | x where x > 0 -> when-pipe cond do | true -> Some 41 end |> z -> z do | true -> (o -> match o do | Some n -> n + 1 | None -> 0 end) end\n    | _ -> 0\nend",
                42i64,
            ),
            (
                "grammar = 41\nif false do 0 else if match grammar do y -> y == 41 end do 42 else 7 end",
                42i64,
            ),
            (
                "grammar = true\nif if grammar do true else false end do 42 else 7 end",
                42i64,
            ),
            (
                "grammar = true\nif if grammar do x -> true end 1 do 42 else 7 end",
                42i64,
            ),
            (
                "cond = 1\nif false do 0 else if when-pipe cond do | true -> (x -> x + 1) end == match cond do | 1 -> 2 | _ -> 0 end do 42 else 7 end",
                42i64,
            ),
            (
                "cond = 1\ngrammar = 2\nif false do 0 else if when-pipe cond do | true -> (x -> x + 1) end == grammar do 42 else 7 end",
                42i64,
            ),
            (
                "cond = 1\nactions = 2\nif false do 0 else if when-pipe cond do | true -> (x -> x + 1) end == actions do 42 else 7 end",
                42i64,
            ),
        ] {
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("compile failed on {src:?}: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("eval failed on {src:?}: {e:?}"));
            assert_eq!(val, Data::Integer(expected_int), "eval mismatch on {src:?}");

            let formatted = crate::format::format_source(src)
                .unwrap_or_else(|e| panic!("format_source failed on {src:?}: {e}"));
            let fmt_closure = crate::compile_with_prelude(Source::source(&formatted))
                .unwrap_or_else(|e| panic!("compile formatted failed on {formatted:?}: {e}"));
            let fmt_val = crate::run(fmt_closure)
                .unwrap_or_else(|e| panic!("eval formatted failed on {formatted:?}: {e:?}"));
            assert_eq!(
                fmt_val,
                Data::Integer(expected_int),
                "formatted eval mismatch on {formatted:?}"
            );
        }
    }

    #[test]
    fn wave13b15_audit_r17_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r17_u>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };
        fn tt_to_raw(t: &Spanned<TokenTree>) -> RawTree {
            let kind = match &t.item {
                TokenTree::Iden(s) => RawKind::Iden {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Label(s) => RawKind::Label {
                    name: s.clone(),
                    is_macro_origin: true,
                },
                TokenTree::Op(s, sp) => RawKind::Op(s.clone(), *sp),
                TokenTree::Lit(l) => RawKind::Lit(l.clone()),
                TokenTree::Placeholder(p) => RawKind::Placeholder(*p),
                TokenTree::Form(xs) => RawKind::Form(xs.iter().map(tt_to_raw).collect()),
                TokenTree::FnForm(xs) => RawKind::FnForm(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Set(xs) => RawKind::Set(xs.iter().map(tt_to_raw).collect()),
                TokenTree::List(xs) => RawKind::List(xs.iter().map(tt_to_raw).collect()),
                TokenTree::Block(ls) => RawKind::Block(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
                TokenTree::Brace(ls) => RawKind::Brace(
                    ls.iter()
                        .map(|l| Spanned::new(l.item.iter().map(tt_to_raw).collect(), l.span.clone()))
                        .collect(),
                ),
            };
            RawTree {
                kind,
                span: t.span.clone(),
            }
        }

        // 1. R17-A-CRIT-1: exact 139-byte `InnerEofTracker` reproducer (`cached == uncached == Some(20)`)
        //    plus all 32 option masks & starts, AND expanded 4,000-trial 32-option parity fuzzer
        //    explicitly exercising `handle`, `with`, `when-pipe`, `if`, `grammar`, `|>` and `,`.
        {
            let repro = "if when-pipe handle handle |> when-pipe when-pipe if with do | _ -> 0 end + a do 0 end + if grammar do token a { \"x\" } end + a do 1 end , 99";
            assert!(repro.len() <= 140, "concise R17-A-CRIT-1 reproducer");
            let toks = read_line(repro);
            let mut caches = BlockTermCaches::default();
            let rob_opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            let rhs_opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: true,
                stop_at_else: true,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let _ = find_block_terminated_end(&toks, 2, rob_opts, Some(&mut caches));
            let c_at_6 = find_block_terminated_end(&toks, 6, rhs_opts, Some(&mut caches));
            let u_at_6 = find_block_terminated_end(&toks, 6, rhs_opts, None);
            assert_eq!(c_at_6, u_at_6, "R17-A-CRIT-1 reproducer cached vs uncached at s=6");
            assert_eq!(
                c_at_6,
                Some(20),
                "R17-A-CRIT-1 exact reproducer must evaluate to Some(20)"
            );
            let mut all_caches = BlockTermCaches::default();
            for mask in 0u8..32 {
                let opts = BlockTermOpts {
                    starts_before_eq: (mask & 1) != 0,
                    stop_at_comma: (mask & 2) != 0,
                    stop_at_else: (mask & 4) != 0,
                    stop_at_arrow: (mask & 8) != 0,
                    reserve_outer_block: (mask & 16) != 0,
                    cond_blocks: None,
                };
                for s in 0..toks.len() {
                    assert_eq!(
                        find_block_terminated_end(&toks, s, opts, Some(&mut all_caches)),
                        find_block_terminated_end(&toks, s, opts, None),
                        "R17-A-CRIT-1 full-mask parity mismatch mask={mask} s={s}"
                    );
                }
            }

            let vocab: Vec<Spanned<TokenTree>> = [
                "handle",
                "with",
                "when-pipe",
                "if",
                "if-let",
                "match",
                "cond",
                "grammar",
                "|>",
                "+",
                "=",
                ",",
                "else",
                "->",
                "a",
                "do 0 end",
                "do | _ -> 0 end",
                "do token a { \"x\" } end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x1717_C217_CAFE_BABE;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..4_000usize {
                let len = 6 + (next_u(&mut rng) % 15);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut fuzzer_caches = BlockTermCaches::default();
                for _ in 0..5 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let cached = find_block_terminated_end(&stream, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(&stream, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R17 4000-trial 32-option BlockTermCaches parity mismatch trial={trial} mask={mask} s={s}"
                    );
                }
            }
        }

        // 2. R17-B-HIGH-1: aligned `if-let`/`when-match` gating (`next_disq` + `prev_allows_cond_bind`)
        //    across expand.rs, raw, and format.rs.
        {
            let s1 = "if if-let , = match cond do | _ -> 1 end + a do 2 end + if grammar do token a { \"x\" } end do | _ -> 3 end";
            let t1 = read_line(s1);
            let cf1 = find_cond_block_indices(&t1, InlineExpandCtx::BLOCK_LINE);
            let raw1: Vec<RawTree> = t1.iter().map(tt_to_raw).collect();
            let (raw_cf1, _) = raw_find_cond_and_arm_blocks(&raw1);
            let (_, fmt_cg1) = crate::format::test_precompute_cond_and_grammar_flags(s1);
            let exp_cond1: Vec<bool> = t1
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(cf1[i]))
                .collect();
            let raw_cond1: Vec<bool> = t1
                .iter()
                .enumerate()
                .filter(|(_, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
                .map(|(i, _)| raw_cf1[i + 1])
                .collect();
            assert_eq!(exp_cond1, raw_cond1, "R17-B-HIGH-1 expand vs raw on if-let ,");
            assert_eq!(
                exp_cond1[0], fmt_cg1[0],
                "R17-B-HIGH-1 expand vs format on if-let ,"
            );

            let s2 = "[if (1) if-let x = match cond do | _ -> 1 end do 2 end]";
            let t2 = read_line(s2);
            let TokenTree::List(inner2) = &t2[0].item else {
                panic!("expected List");
            };
            let cf2 = find_cond_block_indices(inner2, InlineExpandCtx::SEQ_START);
            let (_, fmt_cg2) = crate::format::test_precompute_cond_and_grammar_flags(s2);
            let exp_cond2: Vec<bool> = inner2
                .iter()
                .enumerate()
                .filter_map(|(i, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond").then_some(cf2[i]))
                .collect();
            assert_eq!(
                exp_cond2, fmt_cg2,
                "R17-B-HIGH-1 expand vs format inside hard-comma `[if (1) if-let x = ...]`"
            );
        }

        // 3. R17-B-HIGH-2: `find_block_terminated_end` advances `outer_tentative.0` to `prev_second`
        //    on `cnt > 1` decrement under `reserve_outer_block`.
        {
            for src in [
                "if if-let x = grammar do rule top { 'a' } end + if grammar do 1 end do 2 end do 3 end",
                "if when-pipe grammar do rule top { 'a' } end + if grammar do 1 end do 2 end do 3 end",
            ] {
                let toks = read_line(src);
                let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
                let starts_before_eq = src.contains("if-let");
                let opts_none = BlockTermOpts {
                    starts_before_eq,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                let opts_some = BlockTermOpts {
                    cond_blocks: Some(&cf),
                    ..opts_none
                };
                let expected = Some(toks.len() - 1);
                assert_eq!(
                    find_block_terminated_end(&toks, 2, opts_none, None),
                    expected,
                    "R17-B-HIGH-2 reserve_outer_block (cond_blocks=None) mismatch on {src:?}"
                );
                assert_eq!(
                    find_block_terminated_end(&toks, 2, opts_some, None),
                    expected,
                    "R17-B-HIGH-2 reserve_outer_block (cond_blocks=Some) mismatch on {src:?}"
                );
            }
        }

        // 4. R17-B-HIGH-3, R17-B-HIGH-2, R17-B-HIGH-4, R17-B-HIGH-5: end-to-end compile + eval + format.
        {
            // Verify Panel B's literal `when-pipe` string hands the full `do true end` block to
            // `when-pipe` (not slicing at `cond do | true -> Some 1 end`).
            let literal_repro = "cond do | when-pipe cond do | true -> Some 1 end do true end -> 42 end";
            let err = crate::compile_with_prelude(Source::source(literal_repro))
                .expect_err("`do true end` is not a `| cond -> fn` when-pipe clause");
            assert!(
                err.to_string().contains("when-pipe"),
                "R17-B-HIGH-3 literal must reach `when-pipe` with full `do true end` block, got: {err}"
            );
            // Verify Panel B's literal `if-let x = grammar ...` compiles cleanly without slicing.
            let literal_iflet = "cond do | if-let x = grammar do rule top { 'a' } end do true end -> 42 end";
            let _ = crate::compile_with_prelude(Source::source(literal_iflet))
                .unwrap_or_else(|e| panic!("R17-B-HIGH-3 literal if-let must compile cleanly: {e}"));
        }
        for (src, expected_int) in [
            // R17-B-HIGH-3 Repro 1 & 2 (runnable end-to-end, must evaluate to 42)
            (
                "cond do | when-pipe cond do | true -> true end do | true -> x -> x end -> 42 end",
                42i64,
            ),
            (
                "cond do | when-match x = grammar do rule top { 'a' } end do true end -> 42 end",
                42i64,
            ),
            (
                "cond do | if-let x = grammar do rule top { 'a' } end |> Some do true end -> 42 end",
                42i64,
            ),
            // R17-B-HIGH-2 runnable end-to-end variant exercising exact `cnt > 1` outer_tentative shift
            (
                "grammar Base do rule top { 'a' } end\ngrammar = true\nif when-match x = grammar do ..Base end |> _ -> if grammar do 1 end do true end do 42 else 0 end",
                42i64,
            ),
            (
                "grammar = true\nf = _ _ -> true\nif if-let x = Some (f (grammar do rule top { 'a' } end) (if grammar do 1 else 2 end)) do true end do 42 else 0 end",
                42i64,
            ),
            (
                "grammar = true\nf = _ _ -> true\nif when-pipe f (grammar do rule top { 'a' } end) (if grammar do 1 else 2 end) do | true -> x -> x end do 42 else 0 end",
                42i64,
            ),
            // R17-B-HIGH-4 runnable end-to-end (must evaluate to 199)
            (
                "cond = true\nf = x -> x\nif false do 0 else if if when-pipe cond do | true -> x -> x end do true else false end do 99 end + f do 100 end",
                199i64,
            ),
            // R17-B-HIGH-5 macro hygiene reproducer (if `actions foo for + $z` were misread as an
            // `actions` header, `do y where y > 0 -> y + $z end` would not be recognized as match
            // arms, failing to rename arm binder `y` and capturing caller `y` -> 52 instead of 42)
            (
                "actions = a b -> b\nfoo = 0\nfor = 10\nmacro m = [z] -> quote do match actions foo for + $z do y where y > 0 -> y + $z end end\ny = 16\nm y",
                42i64,
            ),
        ] {
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("R17 compile failed on {src:?}: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R17 eval failed on {src:?}: {e:?}"));
            assert_eq!(val, Data::Integer(expected_int), "R17 eval mismatch on {src:?}");

            let formatted = crate::format::format_source(src)
                .unwrap_or_else(|e| panic!("R17 format_source failed on {src:?}: {e}"));
            let fmt_closure = crate::compile_with_prelude(Source::source(&formatted))
                .unwrap_or_else(|e| panic!("R17 compile formatted failed on {formatted:?}: {e}"));
            let fmt_val = crate::run(fmt_closure)
                .unwrap_or_else(|e| panic!("R17 eval formatted failed on {formatted:?}: {e:?}"));
            assert_eq!(
                fmt_val,
                Data::Integer(expected_int),
                "R17 formatted eval mismatch on {formatted:?}"
            );
        }

        // 5. R17-B-HIGH-5 / R17-A-MED-2: exact `is_actions_header` parity across expand, raw,
        //    format, and `find_block_terminated_end`.
        for &(src, expected_cg) in &[
            ("match actions foo for + cond do | true -> 1 end", &[false][..]),
            ("if actions foo for + grammar do 1 end", &[false][..]),
            ("if actions A for 1 do 2 end", &[][..]),
        ] {
            let toks = read_line(src);
            let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
            let raw_seq: Vec<RawTree> = toks.iter().map(tt_to_raw).collect();
            let (raw_cf, _) = raw_find_cond_and_arm_blocks(&raw_seq);
            let (_, fmt_cg) = crate::format::test_precompute_cond_and_grammar_flags(src);
            assert_eq!(fmt_cg, expected_cg, "R17 actions format mismatch on {src:?}");
            let exp_cond: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter(|(_, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
                .map(|(i, _)| cf.get(i).copied().unwrap_or(false))
                .collect();
            let raw_cond: Vec<bool> = toks
                .iter()
                .enumerate()
                .filter(|(_, t)| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
                .map(|(i, _)| raw_cf.get(i + 1).copied().unwrap_or(false))
                .collect();
            assert_eq!(exp_cond, raw_cond, "R17 actions expand vs raw mismatch on {src:?}");
        }
        {
            let toks = read_line("when-pipe actions A for 1 do 2 end");
            let opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            // `actions A for 1` is NOT an actions header, so `do 2 end` closes `when-pipe`.
            assert_eq!(
                find_block_terminated_end(&toks, 1, opts, None),
                Some(toks.len()),
                "R17-A-MED-2 find_block_terminated_end must reject malformed `actions A for 1 do 2 end`"
            );
        }

        // 6. R17-A-HIGH-1, HIGH-2, HIGH-3, HIGH-4, HIGH-5: < 20 KB O(N) perf verification in expand.rs.
        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        let expand_perf_cases: &[(&str, String)] = &[
            (
                "R17-A-HIGH-1 ensure_next_interesting",
                format!(
                    "{}{}0",
                    "1+".repeat(5000),
                    "match when-pipe 1 do end do |_->0 end+".repeat(250)
                ),
            ),
            (
                "R17-A-HIGH-2 where guard",
                format!(
                    "{}{}{}",
                    "if where ".repeat(600),
                    "cond ".repeat(2000),
                    "do end ".repeat(600)
                ),
            ),
            (
                "R17-A-HIGH-3 dot-else",
                format!(
                    "{}a{} {}",
                    "if ".repeat(950),
                    ".else".repeat(2000),
                    "do end ".repeat(950)
                ),
            ),
            (
                "R17-A-HIGH-3 handle-with",
                format!(
                    "{}a {}{}",
                    "if ".repeat(400),
                    "handle with do | _ -> 1 end ".repeat(550),
                    "do end ".repeat(400)
                ),
            ),
            (
                "R17-A-HIGH-4 CondBind Way A",
                format!(
                    "macro f() = do {}1 {} end",
                    "if-let x = ".repeat(1050),
                    "do end ".repeat(1050)
                ),
            ),
            (
                "R17-A-HIGH-4 CondBind Way B",
                format!(
                    "macro f() = do {}else 1 end",
                    "if-let x = ".repeat(1700)
                ),
            ),
            (
                "R17-A-HIGH-5 cnt-gt-one gadget",
                format!(
                    "{}if if grammar do end if grammar do end do end do end do end {}{}",
                    "if grammar do end ".repeat(220),
                    "cond ".repeat(2000),
                    "if grammar do end do end ".repeat(220)
                ),
            ),
        ];
        for (label, payload) in expand_perf_cases {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB");
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                payload,
                "<r17_dos>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "{label} expand took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r18_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };

        // 1. R18-A-HIGH-1 & R19-B-HIGH-1: exact 128-byte `ConfirmedSecondTracker` reproducer
        //    (`cached == uncached == Some(11)`) plus full-mask check & 4,000-trial 32-option fuzzer.
        {
            let repro = "if some-pipe grammar do 0 end do 1 end + if some-pipe grammar do 2 end do 3 end + grammar + if grammar do 5 end do 6 end do 7 end";
            assert!(repro.len() <= 130, "concise R18-A-HIGH-1 reproducer ({} bytes)", repro.len());
            let toks = read_line(repro);
            let rob_opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            let mut caches = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks, 2, rob_opts, Some(&mut caches));
            let c_at_7 = find_block_terminated_end(&toks, 8, rob_opts, Some(&mut caches));
            let u_at_7 = find_block_terminated_end(&toks, 8, rob_opts, None);
            assert_eq!(c_at_7, u_at_7, "R18-A-HIGH-1 cached vs uncached mismatch at s=8");
            assert_eq!(c_at_7, Some(11), "R19-B-HIGH-1 must return Some(11)");

            let mut all_caches = BlockTermCaches::default();
            for mask in 0u8..32 {
                let opts = BlockTermOpts {
                    starts_before_eq: (mask & 1) != 0,
                    stop_at_comma: (mask & 2) != 0,
                    stop_at_else: (mask & 4) != 0,
                    stop_at_arrow: (mask & 8) != 0,
                    reserve_outer_block: (mask & 16) != 0,
                    cond_blocks: None,
                };
                for s in 0..toks.len() {
                    assert_eq!(
                        find_block_terminated_end(&toks, s, opts, Some(&mut all_caches)),
                        find_block_terminated_end(&toks, s, opts, None),
                        "R18-A-HIGH-1 full-mask mismatch mask={mask} s={s}"
                    );
                }
            }

            // 4,000-trial 32-option fuzzer biased toward `some-pipe`/`when-pipe`/`if`/`grammar`/bar blocks.
            let vocab: Vec<Spanned<TokenTree>> = [
                "some-pipe",
                "when-pipe",
                "if",
                "if-let",
                "match",
                "cond",
                "grammar",
                "handle",
                "with",
                "+",
                "=",
                ",",
                "else",
                "->",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x1818_C57A_DEAD_BEEF;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..4_000usize {
                let len = 8 + (next_u(&mut rng) % 16);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut fuzzer_caches = BlockTermCaches::default();
                for _ in 0..5 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let cached =
                        find_block_terminated_end(&stream, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(&stream, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R18 4000-trial 32-option BlockTermCaches mismatch trial={trial} mask={mask} s={s}"
                    );
                }
            }
        }

        // 2. R18-B-HIGH-3: `find_block_terminated_end` under `reserve_outer_block` when a bar
        //    block arrives with `confirmed_second.is_some()` (both WITH and WITHOUT trailing `if` body).
        {
            let rob_opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            let cases: &[(&str, Option<usize>)] = &[
                (
                    "if when-pipe grammar do 1 end do 2 end do | _ -> 3 end do 4 end",
                    Some(5),
                ),
                (
                    "if when-pipe grammar do 1 end do 2 end do | _ -> 3 end",
                    Some(4),
                ),
                (
                    "if when-pipe if grammar do 1 end + if grammar do 2 end do 3 end do 4 end do | _ -> 5 end do 6 end",
                    Some(12),
                ),
                (
                    "if when-pipe if grammar do 1 end + if grammar do 2 end do 3 end do 4 end do | _ -> 5 end",
                    Some(10),
                ),
                (
                    "if when-pipe if grammar do 1 end + if grammar do 2 end + if grammar do 3 end do 4 end do 5 end do | _ -> 6 end do | _ -> 7 end do 8 end",
                    Some(16),
                ),
            ];
            for &(src, expected) in cases {
                let toks = read_line(src);
                let cf = find_cond_block_indices(&toks, InlineExpandCtx::BLOCK_LINE);
                let opts_some = BlockTermOpts {
                    cond_blocks: Some(&cf),
                    ..rob_opts
                };
                let mut caches = BlockTermCaches::default();
                let u_none = find_block_terminated_end(&toks, 2, rob_opts, None);
                let c_none = find_block_terminated_end(&toks, 2, rob_opts, Some(&mut caches));
                let u_some = find_block_terminated_end(&toks, 2, opts_some, None);
                assert_eq!(u_none, expected, "R18-B-HIGH-3 uncached mismatch on {src:?}");
                assert_eq!(c_none, expected, "R18-B-HIGH-3 cached mismatch on {src:?}");
                assert_eq!(u_some, expected, "R18-B-HIGH-3 cond_blocks mismatch on {src:?}");

                // Cross-check directly against `parse::control::find_owner_block`:
                let if_body = crate::compiler::parse::find_owner_block(
                    &toks, 1, false, 0, None, None,
                )
                .expect("outer if must find its body");
                let mut view = crate::compiler::parse::TokenTreeView(&toks[..if_body]);
                let wp_body = crate::compiler::parse::find_owner_block_view(
                    &mut view,
                    crate::compiler::parse::OwnerBlockQuery {
                        start: 2,
                        end: if_body,
                        slice_id: 0,
                        opts: crate::compiler::parse::OwnerBlockOpts::normal(
                            crate::compiler::parse::ControlBarKind::Optional,
                            true,
                        ),
                    },
                    None,
                    None,
                )
                .expect("when-pipe must find its body before outer if body");
                assert_eq!(
                    u_none,
                    Some(wp_body + 1),
                    "R18-B-HIGH-3 must match parse::control::find_owner_block on {src:?}"
                );
            }
        }

        // 3. R18-B-HIGH-4: `expand_cond_expr_slice` Default & DiscardAll macros + `.and` guard.
        for (src, expected_int) in [
            (
                "macro run-blk = [b] -> quote do $b end\ncond do | run-blk do true end -> 1 | else -> 2 end",
                1i64,
            ),
            (
                "macro my-not = [..e] -> quote do if ..$e do false else true end end\ncond do | my-not if true do false else true end -> 1 | else -> 2 end",
                1i64,
            ),
            (
                "macro comment = [..xs] -> quote do true end\ncond do | comment a == b -> 1 | else -> 2 end",
                1i64,
            ),
            (
                "macro my-not = [..e] -> quote do if ..$e do false else true end end\nrecord Rec = { and :: Bool }\nrec = Rec { and = false }\ncond do | my-not rec.and -> 1 | else -> 2 end",
                1i64,
            ),
            (
                "macro my-not = [..e] -> quote do if ..$e do false else true end end\nrecord Rec = { and :: Bool }\nrec = Rec { and = false }\nif my-not rec.and do 1 else 2 end",
                1i64,
            ),
            (
                "macro inc = [x] -> quote do $x + 1 end\ncond do | inc 0 == 1 -> 1 | else -> 2 end",
                1i64,
            ),
        ] {
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("R18-B-HIGH-4 compile failed on {src:?}: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R18-B-HIGH-4 eval failed on {src:?}: {e:?}"));
            assert_eq!(val, Data::Integer(expected_int), "R18-B-HIGH-4 eval mismatch on {src:?}");
        }

        // 4. R18-A-HIGH-2 / HIGH-3 / HIGH-4 / HIGH-5: < 20 KB O(N) perf verification in expand.rs.
        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        let r18_perf_cases: &[(&str, String)] = &[
            (
                "R18-A-HIGH-2 module unclosed",
                format!("{}cond do | _ -> 1 end", "module ".repeat(2800)),
            ),
            (
                "R18-A-HIGH-2 impl unclosed",
                format!("{}cond do | _ -> 1 end", "impl ".repeat(3950)),
            ),
            (
                "R18-A-HIGH-2 module closed",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "module ".repeat(1200),
                    "do 1 end ".repeat(1200)
                ),
            ),
            (
                "R18-A-HIGH-2 handle with",
                format!("{}cond do | _ -> 1 end", "handle with ".repeat(1600)),
            ),
            (
                "R18-A-HIGH-3 handle with =",
                format!("{}with = 1 cond do | _ -> 1 end", "handle ".repeat(2800)),
            ),
            (
                "R18-A-HIGH-3 handle grammar with",
                format!(
                    "{}grammar with do 1 end cond do | _ -> 1 end",
                    "handle ".repeat(2600)
                ),
            ),
            (
                "R18-A-HIGH-4 next_exposed_split_in",
                format!(
                    "{}{}{}{}cond do|_->1 end",
                    "if-let:= ".repeat(760),
                    "handle handle else with ".repeat(360),
                    "=1 ".repeat(760),
                    "with ".repeat(360)
                ),
            ),
            (
                "R18-A-HIGH-5 find_where_guard_end",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "where if-let ".repeat(1150),
                    "= 1 ".repeat(1150)
                ),
            ),
        ];
        for (label, payload) in r18_perf_cases {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB ({} bytes)", payload.len());
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                payload,
                "<r18_dos>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "{label} expand took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r19_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };
        let rob_opts = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: true,
            cond_blocks: None,
        };

        // 1. R19-B-HIGH-1 & R19-B-HIGH-2: exact reproducers, multi-block cnt > 1 chains,
        //    and cross-check against `parse::control::find_owner_block`.
        let parity_cases: &[(&str, usize, usize, Option<usize>)] = &[
            (
                "if when-pipe grammar do token a = \"x\" end do _ -> true end and if grammar do token b = \"y\" end do true else false end do 42 else 0 end",
                1,
                2,
                Some(5),
            ),
            (
                "if when-pipe grammar do token a = \"x\" end do _ -> true end and if grammar do token b = \"y\" end do true else false end",
                1,
                2,
                Some(5),
            ),
            (
                "if some-pipe grammar do 0 end do 1 end + if some-pipe grammar do 2 end do 3 end + grammar + if grammar do 5 end do 6 end do 7 end",
                7,
                8,
                Some(11),
            ),
            (
                "if when-pipe grammar do token a = \"x\" end + when-pipe grammar do token b = \"y\" end do | _ -> true end do 42 else 0 end",
                1,
                2,
                Some(9),
            ),
            // confirmed_second.is_some() cnt == 1 bar variants
            (
                "if when-pipe grammar do 1 end do 2 end + when-pipe grammar do 3 end do | _ -> true end do 4 end",
                1,
                2,
                Some(5),
            ),
            (
                "if when-pipe grammar do 1 end do 2 end + when-pipe grammar do 3 end do | _ -> true end",
                1,
                2,
                Some(4),
            ),
            // cnt == 2 non-bar chains (5, 6, 7 blocks)
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + if grammar do 4 end do 5 end",
                1,
                2,
                Some(9),
            ),
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + if grammar do 4 end do 5 end do 6 end",
                1,
                2,
                Some(14),
            ),
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + if grammar do 4 end do 5 end do 6 end do 7 end",
                1,
                2,
                Some(15),
            ),
            // cnt == 2 bar chains (5, 6, 7 blocks)
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + when-pipe grammar do 4 end do | _ -> true end",
                1,
                2,
                Some(4),
            ),
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + when-pipe grammar do 4 end do | _ -> true end do 6 end",
                1,
                2,
                Some(14),
            ),
            (
                "if when-pipe grammar do 1 end + if grammar do 2 end do 3 end + when-pipe grammar do 4 end do | _ -> true end do 6 end do 7 end",
                1,
                2,
                Some(15),
            ),
        ];
        for &(src, if_start, wp_start, expected) in parity_cases {
            let toks = read_line(src);
            let mut caches = BlockTermCaches::default();
            let u = find_block_terminated_end(&toks, wp_start, rob_opts, None);
            let c = find_block_terminated_end(&toks, wp_start, rob_opts, Some(&mut caches));
            assert_eq!(u, expected, "R19-B-HIGH-1/2 uncached mismatch on {src:?}");
            assert_eq!(c, expected, "R19-B-HIGH-1/2 cached mismatch on {src:?}");

            if if_start == 1 {
                let if_body = crate::compiler::parse::find_owner_block(
                    &toks, 1, false, 0, None, None,
                )
                .expect("outer if must find its body");
                let mut view = crate::compiler::parse::TokenTreeView(&toks[..if_body]);
                let wp_body = crate::compiler::parse::find_owner_block_view(
                    &mut view,
                    crate::compiler::parse::OwnerBlockQuery {
                        start: wp_start,
                        end: if_body,
                        slice_id: 0,
                        opts: crate::compiler::parse::OwnerBlockOpts::normal(
                            crate::compiler::parse::ControlBarKind::Optional,
                            true,
                        ),
                    },
                    None,
                    None,
                )
                .expect("when-pipe must find its body inside outer if cond");
                assert_eq!(
                    u,
                    Some(wp_body + 1),
                    "R19-B-HIGH-1/2 must match parse::control::find_owner_block on {src:?}"
                );
            }
        }

        // End-to-end VM evaluation of R19-B-HIGH-1 & R19-B-HIGH-2 reproducers.
        for (label, src, expected_int) in [
            (
                "R19-B-HIGH-1 Repro 1",
                "grammar G do token a { \"x\" } end\ngrammar = _ -> true\nif when-pipe grammar do ..G end |> (_ -> true) do true -> (x -> x) end and if grammar do 2 end do true else false end do 42 else 0 end",
                42i64,
            ),
            (
                "R19-B-HIGH-2 Repro",
                "grammar G do token a { \"x\" } end\ngrammar = true\nif when-pipe grammar do ..G end |> _ -> when-pipe grammar do end do | true -> (x -> x) end do 42 else 0 end",
                42i64,
            ),
        ] {
            let closure = crate::compile_with_prelude(Source::source(src))
                .unwrap_or_else(|e| panic!("{label} compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("{label} eval failed: {e:?}"));
            assert_eq!(val, Data::Integer(expected_int), "{label} eval mismatch");
        }

        // 2. 6,000-trial `reserve_outer_block = true` vs `parse::control::find_owner_block` oracle
        //    fuzzer + cached vs uncached parity check.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "when-pipe",
                "if",
                "match",
                "cond",
                "grammar",
                "+",
                "do 0 end",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let if_tok = read_line("if").remove(0);
            let wp_tok = read_line("when-pipe").remove(0);
            let mut rng: u64 = 0x1919_B1B2_CAFE_BABE;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            let mut checked_oracle = 0usize;
            for trial in 0..6_000usize {
                let tail_len = 5 + (next_u(&mut rng) % 14);
                let mut stream = Vec::with_capacity(tail_len + 2);
                stream.push(if_tok.clone());
                stream.push(wp_tok.clone());
                for _ in 0..tail_len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut caches = BlockTermCaches::default();
                let u = find_block_terminated_end(&stream, 2, rob_opts, None);
                let c = find_block_terminated_end(&stream, 2, rob_opts, Some(&mut caches));
                assert_eq!(u, c, "R19 oracle cached vs uncached mismatch trial={trial}");
                if let Some(if_body) =
                    crate::compiler::parse::find_owner_block(&stream, 1, false, 0, None, None)
                {
                    let mut view = crate::compiler::parse::TokenTreeView(&stream[..if_body]);
                    let wp_body = crate::compiler::parse::find_owner_block_view(
                        &mut view,
                        crate::compiler::parse::OwnerBlockQuery {
                            start: 2,
                            end: if_body,
                            slice_id: 0,
                            opts: crate::compiler::parse::OwnerBlockOpts::normal(
                                crate::compiler::parse::ControlBarKind::Optional,
                                true,
                            ),
                        },
                        None,
                        None,
                    );
                    if let Some(wb) = wp_body {
                        checked_oracle += 1;
                        assert_eq!(
                            u,
                            Some(wb + 1),
                            "R19 reserve_outer_block oracle mismatch trial={trial} stream={:?} if_body={if_body} wp_body={wb}",
                            stream
                                .iter()
                                .map(|t| match &t.item {
                                    TokenTree::Iden(s) => s.as_str(),
                                    TokenTree::Op(op, _) => op.as_str(),
                                    TokenTree::Block(_) if macro_block_starts_with_bar(&t.item) => "B|",
                                    TokenTree::Block(_) if macro_block_can_be_match_arms(&t.item) => "Ba",
                                    TokenTree::Block(_) => "B",
                                    _ => "?",
                                })
                                .collect::<Vec<_>>()
                        );
                    }
                }
            }
            assert!(
                checked_oracle > 1_000,
                "R19 oracle must exercise substantial valid cases (got {checked_oracle})"
            );
        }

        // 3. R19-A-HIGH-4 standalone `ConfirmedSecondVerdict::Safe` + Variant A/B direct O(N) check.
        {
            let safe_payload = format!(
                "if some-pipe grammar do end do end + {}{}do|end",
                "when-pipe grammar do end do | end + ".repeat(180),
                "= ".repeat(4000)
            );
            assert!(
                safe_payload.len() < 20_000,
                "R19-A-HIGH-4 standalone safe payload < 20 KB ({} bytes)",
                safe_payload.len()
            );
            let toks = read_line(&safe_payload);
            let mut caches = BlockTermCaches::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let res = find_block_terminated_end(&toks, 2, rob_opts, Some(&mut caches));
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(50),
                "R19-A-HIGH-4 standalone safe took {:?}",
                t0.elapsed()
            );
            assert_eq!(res, Some(4));
            assert!(
                caches
                    .confirmed_second_safe_cache
                    .values()
                    .any(|&v| v == ConfirmedSecondVerdict::Safe),
                "R19-A-HIGH-4 must populate ConfirmedSecondVerdict::Safe across no-op bar blocks"
            );

            for (label, payload, expected_verdict) in [
                (
                    "R19-A-HIGH-4 Variant A direct",
                    format!(
                        "{}a {}do|end",
                        "if some-pipe grammar do end do end ".repeat(260),
                        "= ".repeat(5295)
                    ),
                    ConfirmedSecondVerdict::Safe,
                ),
                (
                    "R19-A-HIGH-4 Variant B direct",
                    format!(
                        "{}a {}if grammar do end do end",
                        "if some-pipe grammar do end do end ".repeat(260),
                        "= ".repeat(5285)
                    ),
                    ConfirmedSecondVerdict::Hit,
                ),
                (
                    "R19-A-HIGH-4 Variant A when-pipe bar chain",
                    format!(
                        "{}a {}do|end do|end",
                        "if some-pipe grammar do end do end when-pipe grammar do end ".repeat(150),
                        "= ".repeat(4000)
                    ),
                    ConfirmedSecondVerdict::Safe,
                ),
            ] {
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let sp_positions: Vec<usize> = toks
                    .iter()
                    .enumerate()
                    .filter_map(|(i, tok)| {
                        matches!(&tok.item, TokenTree::Iden(s) if s == "some-pipe")
                            .then_some(i + 1)
                    })
                    .collect();
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut results = Vec::with_capacity(sp_positions.len());
                for &pos in &sp_positions {
                    results.push(find_block_terminated_end(
                        &toks,
                        pos,
                        rob_opts,
                        Some(&mut caches),
                    ));
                }
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(50),
                    "{label} {} calls took {:?}",
                    sp_positions.len(),
                    t0.elapsed()
                );
                assert!(
                    caches
                        .confirmed_second_safe_cache
                        .values()
                        .any(|&v| v == expected_verdict),
                    "{label} must populate {:?}",
                    expected_verdict
                );
                for &sample_idx in &[0, sp_positions.len() / 2, sp_positions.len() - 1] {
                    let pos = sp_positions[sample_idx];
                    let expected = find_block_terminated_end(&toks, pos, rob_opts, None);
                    assert_eq!(
                        results[sample_idx], expected,
                        "{label} cached vs uncached mismatch at sample {sample_idx} (pos {pos})"
                    );
                }
            }

            // ConfirmedSecondTracker soundness check: tentative Require below tentative Disallow
            // followed by `do | end , do | end do end` must never cross-poison Safe vs Hit.
            let cs_soundness = read_line(
                "if some-pipe grammar do end do end match x do | _ -> 1 end match y do | _ -> 2 end if grammar do end if some-pipe grammar do end do end x do | _ -> 1 end , do | _ -> 2 end do 3 end",
            );
            let mut cs_caches = BlockTermCaches::default();
            for pos in 0..cs_soundness.len() {
                let got = find_block_terminated_end(&cs_soundness, pos, rob_opts, Some(&mut cs_caches));
                let want = find_block_terminated_end(&cs_soundness, pos, rob_opts, None);
                assert_eq!(
                    got, want,
                    "ConfirmedSecondTracker tentative Require soundness mismatch at pos {pos}"
                );
            }
        }

        // 4. R19-A-HIGH-1 / HIGH-2 / HIGH-3 / HIGH-4: < 20 KB O(N) perf verification in expand.rs.
        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        let r19_perf_cases: &[(&str, String)] = &[
            (
                "R19-A-HIGH-4 Variant A",
                format!(
                    "{}a {}do|end",
                    "if some-pipe grammar do end do end ".repeat(260),
                    "= ".repeat(5295)
                ),
            ),
            (
                "R19-A-HIGH-4 Variant B",
                format!(
                    "{}a {}if grammar do end do end",
                    "if some-pipe grammar do end do end ".repeat(260),
                    "= ".repeat(5285)
                ),
            ),
            (
                "R19-A-HIGH-3 outer_inplace_tentative commas",
                format!(
                    "{}if {}",
                    "if when-pipe if grammar do end grammar do end ".repeat(215),
                    ",".repeat(10000)
                ),
            ),
            (
                "R19-A-HIGH-3 outer_inplace_tentative eqs",
                format!(
                    "{}if {}",
                    "if when-pipe if grammar do end grammar do end ".repeat(215),
                    "= ".repeat(4800)
                ),
            ),
            (
                "R19-A-HIGH-3 outer_inplace_tentative nested ifs",
                format!(
                    "{}{}",
                    "if when-pipe if grammar do end grammar do end ".repeat(215),
                    "if ".repeat(3000)
                ),
            ),
            (
                "R19-A-HIGH-1 if-let if handle with :: =",
                format!(
                    "{}{}{}cond do|_->1 end",
                    "if-let if handle ".repeat(420),
                    "if ".repeat(2800),
                    "with :: = ".repeat(420)
                ),
            ),
            (
                "R19-A-HIGH-1 handle if-let with :: =",
                format!(
                    "{}{}cond do | _ -> 1 end",
                    "handle if-let ".repeat(800),
                    "with :: = ".repeat(800)
                ),
            ),
            (
                "R19-A-HIGH-1 if-let if handle with =",
                format!(
                    "{}{}{}cond do|_->1 end",
                    "if-let if handle ".repeat(420),
                    "if ".repeat(2800),
                    "with = ".repeat(420)
                ),
            ),
            (
                "R19-A-HIGH-2 tentative if commas",
                format!(
                    "{}if {}{}",
                    "if match cond do|end grammar do end ".repeat(220),
                    ",".repeat(9500),
                    "do end ".repeat(221)
                ),
            ),
            (
                "R19-A-HIGH-2 tentative if eqs",
                format!(
                    "{}if {}{}",
                    "if match cond do|end grammar do end ".repeat(220),
                    "= ".repeat(5000),
                    "do end ".repeat(221)
                ),
            ),
        ];
        for (label, payload) in r19_perf_cases {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                payload,
                "<r19_dos>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "{label} expand took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn wave13b15_audit_r20_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };
        let rob_opts = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
            stop_at_arrow: false,
            reserve_outer_block: true,
            cond_blocks: None,
        };

        // 1. R20-B-HIGH-1: `.grammar with <Block>` in `handle_with_reinterpreted_as_grammar`.
        {
            let toks = read_line("handle handle x . grammar with do end with = 1");
            assert_eq!(toks.len(), 10);
            let mut caches = BlockTermCaches::default();
            for &end in &[10usize, 8] {
                let slice = &toks[..end];
                for s in 0..slice.len() {
                    for mask in 0u8..32 {
                        let opts = BlockTermOpts {
                            starts_before_eq: (mask & 1) != 0,
                            stop_at_comma: (mask & 2) != 0,
                            stop_at_else: (mask & 4) != 0,
                            stop_at_arrow: (mask & 8) != 0,
                            reserve_outer_block: (mask & 16) != 0,
                            cond_blocks: None,
                        };
                        let c = find_block_terminated_end(slice, s, opts, Some(&mut caches));
                        let u = find_block_terminated_end(slice, s, opts, None);
                        assert_eq!(
                            c, u,
                            "R20-B-HIGH-1 expand cached vs uncached mismatch end={end} s={s} mask={mask}"
                        );
                    }
                }
            }
        }

        // 2. R20-A-HIGH-4: `outer_grammar_reserved` desync across 2+ nested `if grammar` +
        //    bar/non-bar suffixes, exact 16-token reproducer, valid KK eval = 42, and expanded
        //    6,000-trial oracle fuzzer.
        {
            let r20_h4_cases: &[(&str, Option<usize>)] = &[
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do | _ -> 2 end do 3 end do 4 end",
                    Some(14),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do | _ -> 2 end do 3 end",
                    Some(14),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do | _ -> 2 end",
                    Some(4),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do | _ -> 2 end do | _ -> 3 end do 4 end",
                    Some(14),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do 2 end do 3 end do 4 end",
                    Some(15),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do 2 end do 3 end",
                    Some(14),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end grammar do end do 1 end do 2 end",
                    Some(13),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end if grammar do end grammar do end do 1 end do 2 end do | _ -> 3 end do 4 end",
                    Some(18),
                ),
                (
                    "if when-pipe grammar do end if grammar do end if grammar do end if grammar do end grammar do end do 1 end do 2 end do | _ -> 3 end",
                    Some(16),
                ),
            ];
            for &(src, expected) in r20_h4_cases {
                let toks = read_line(src);
                let mut caches = BlockTermCaches::default();
                let u = find_block_terminated_end(&toks, 2, rob_opts, None);
                let c = find_block_terminated_end(&toks, 2, rob_opts, Some(&mut caches));
                assert_eq!(u, expected, "R20-A-HIGH-4 uncached mismatch on {src:?}");
                assert_eq!(c, expected, "R20-A-HIGH-4 cached mismatch on {src:?}");

                let if_body = crate::compiler::parse::find_owner_block(
                    &toks, 1, false, 0, None, None,
                )
                .expect("outer if must find its body");
                let mut view = crate::compiler::parse::TokenTreeView(&toks[..if_body]);
                let wp_body = crate::compiler::parse::find_owner_block_view(
                    &mut view,
                    crate::compiler::parse::OwnerBlockQuery {
                        start: 2,
                        end: if_body,
                        slice_id: 0,
                        opts: crate::compiler::parse::OwnerBlockOpts::normal(
                            crate::compiler::parse::ControlBarKind::Optional,
                            true,
                        ),
                    },
                    None,
                    None,
                )
                .expect("when-pipe must find its body inside outer if cond");
                assert_eq!(
                    u,
                    Some(wp_body + 1),
                    "R20-A-HIGH-4 must match parse::control::find_owner_block on {src:?}"
                );
            }

            // Full valid KK program exercising 2 nested `if grammar` + `when-pipe` + bar arm -> 42.
            let valid_kk = "\
grammar G do token a { \"x\" } end
grammar = _ -> true
if when-pipe grammar do ..G end |> _ -> if grammar do end |> grammar -> if grammar do () end |> _ -> grammar do ..G end |> (_ -> true) do true else false end do | true -> (x -> x) end do 42 else 0 end";
            let closure = crate::compile_with_prelude(Source::source(valid_kk))
                .unwrap_or_else(|e| panic!("R20-A-HIGH-4 valid KK compile failed: {e}"));
            let val = crate::run(closure)
                .unwrap_or_else(|e| panic!("R20-A-HIGH-4 valid KK eval failed: {e:?}"));
            assert_eq!(val, Data::Integer(42), "R20-A-HIGH-4 valid KK must eval to 42");

            // Expanded 6,000-trial `reserve_outer_block` oracle fuzzer heavily biased toward
            // 3+ nested `if grammar` + `when-pipe grammar` + `do |` + `do` blocks.
            let heavy_vocab: Vec<Spanned<TokenTree>> = [
                "if",
                "when-pipe",
                "grammar",
                "grammar",
                "match",
                "cond",
                "do 0 end",
                "do 0 end",
                "do | _ -> 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let if_tok = read_line("if").remove(0);
            let wp_tok = read_line("when-pipe").remove(0);
            let gram_tok = read_line("grammar").remove(0);
            let blk_tok = read_line("do 0 end").remove(0);
            let mut rng: u64 = 0x20A4_F00D_7777_9999;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            let mut oracle_checked = 0usize;
            for trial in 0..6_000usize {
                let mut stream = vec![if_tok.clone(), wp_tok.clone()];
                // Half the trials start with nested `if grammar do end` chains + `grammar do end`.
                if (trial & 1) == 0 {
                    stream.push(gram_tok.clone());
                    stream.push(blk_tok.clone());
                    let nests = 1 + (next_u(&mut rng) % 4);
                    for _ in 0..nests {
                        let kw = if (next_u(&mut rng) % 4) == 0 {
                            &wp_tok
                        } else {
                            &if_tok
                        };
                        stream.push(kw.clone());
                        stream.push(gram_tok.clone());
                        stream.push(blk_tok.clone());
                    }
                    stream.push(gram_tok.clone());
                    stream.push(blk_tok.clone());
                }
                let tail_len = 4 + (next_u(&mut rng) % 10);
                for _ in 0..tail_len {
                    stream.push(heavy_vocab[next_u(&mut rng) % heavy_vocab.len()].clone());
                }
                let mut caches = BlockTermCaches::default();
                let u = find_block_terminated_end(&stream, 2, rob_opts, None);
                let c = find_block_terminated_end(&stream, 2, rob_opts, Some(&mut caches));
                assert_eq!(u, c, "R20 oracle cached vs uncached mismatch trial={trial}");
                if let Some(if_body) =
                    crate::compiler::parse::find_owner_block(&stream, 1, false, 0, None, None)
                {
                    let mut view = crate::compiler::parse::TokenTreeView(&stream[..if_body]);
                    let wp_body = crate::compiler::parse::find_owner_block_view(
                        &mut view,
                        crate::compiler::parse::OwnerBlockQuery {
                            start: 2,
                            end: if_body,
                            slice_id: 0,
                            opts: crate::compiler::parse::OwnerBlockOpts::normal(
                                crate::compiler::parse::ControlBarKind::Optional,
                                true,
                            ),
                        },
                        None,
                        None,
                    );
                    if let Some(wb) = wp_body {
                        oracle_checked += 1;
                        assert_eq!(
                            u,
                            Some(wb + 1),
                            "R20 reserve_outer_block oracle mismatch trial={trial} if_body={if_body} wp_body={wb}"
                        );
                    }
                }
            }
            assert!(
                oracle_checked > 2_000,
                "R20 oracle must check > 2000 valid nested-grammar cases (got {oracle_checked})"
            );
        }

        // 3. R20-A-HIGH-3: < 20 KB O(N) `outer_grammar_reserved` + `->`/`else` jump-table DoS
        //    regressions across both `stop_at_arrow = false/true` and `stop_at_else = false/true`.
        let r20_h3_cases: &[(&str, String, BlockTermOpts<'_>)] = &[
            (
                "R20-A-HIGH-3 arrows (stop_at_arrow=false)",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "-> ".repeat(3700)
                ),
                rob_opts,
            ),
            (
                "R20-A-HIGH-3 arrows (stop_at_arrow=true)",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "-> ".repeat(3700)
                ),
                BlockTermOpts {
                    stop_at_arrow: true,
                    ..rob_opts
                },
            ),
            (
                "R20-A-HIGH-3 else (stop_at_else=false)",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "else ".repeat(2200)
                ),
                rob_opts,
            ),
            (
                "R20-A-HIGH-3 else (stop_at_else=true)",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "else ".repeat(2200)
                ),
                BlockTermOpts {
                    stop_at_else: true,
                    ..rob_opts
                },
            ),
            (
                "R20-A-HIGH-3 nested if filler",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "if ".repeat(3500)
                ),
                rob_opts,
            ),
        ];
        for (label, payload, opts) in r20_h3_cases {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            let toks = read_line(payload);
            let sp_positions: Vec<usize> = toks
                .iter()
                .enumerate()
                .filter_map(|(i, tok)| {
                    matches!(&tok.item, TokenTree::Iden(s) if s == "some-pipe").then_some(i + 1)
                })
                .collect();
            let mut caches = BlockTermCaches::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut results = Vec::with_capacity(sp_positions.len());
            for &pos in &sp_positions {
                results.push(find_block_terminated_end(&toks, pos, *opts, Some(&mut caches)));
            }
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "{label} {} calls took {:?}",
                sp_positions.len(),
                t0.elapsed()
            );
            for &sample_idx in &[0, sp_positions.len() / 2, sp_positions.len() - 1] {
                let pos = sp_positions[sample_idx];
                let expected = find_block_terminated_end(&toks, pos, *opts, None);
                assert_eq!(
                    results[sample_idx], expected,
                    "{label} cached vs uncached mismatch at sample {sample_idx}"
                );
            }
        }

        // Full expander timing check for Panel A's exact R20-A-HIGH-3 & R20-A-HIGH-2 payloads.
        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        for (label, payload) in [
            (
                "R20-A-HIGH-3 expand arrows",
                format!(
                    "{}{}",
                    "if some-pipe grammar do end grammar do end ".repeat(200),
                    "-> ".repeat(3700)
                ),
            ),
            (
                "R20-A-HIGH-2 expand comma cascade",
                format!(
                    "{}{} do end",
                    "if match cond do|end grammar do end ".repeat(260),
                    ",".repeat(10_000)
                ),
            ),
        ] {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                &payload,
                "<r20_dos>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "{label} expand took {:?}",
                t0.elapsed()
            );
        }

        // 4,000-trial 32-option `BlockTermCaches` parity fuzzer biased toward
        // `outer_grammar_reserved`, `->`, `else`, `.else`, and `handle ... with`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "some-pipe",
                "when-pipe",
                "if",
                "if-let",
                "match",
                "grammar",
                "handle",
                "with",
                ".",
                "=",
                ",",
                "else",
                "->",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x20A3_C0DE_5678_ABCD;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..4_000usize {
                let len = 8 + (next_u(&mut rng) % 16);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut fuzzer_caches = BlockTermCaches::default();
                for _ in 0..5 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let cached =
                        find_block_terminated_end(&stream, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(&stream, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R20 4000-trial 32-option BlockTermCaches mismatch trial={trial} mask={mask} s={s}"
                    );
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r21_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let tree = read_src(src);
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };

        // 1. R21-B-HIGH-1: `when-pipe` with `match cond do | ... end + 1 do 2 -> true; _ -> false end`.
        {
            let src = "when-pipe match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do | true -> (x -> x) end";
            let toks = read_line(src);
            let opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let mut caches = BlockTermCaches::default();
            let u = find_block_terminated_end(&toks, 1, opts, None);
            let c = find_block_terminated_end(&toks, 1, opts, Some(&mut caches));
            assert_eq!(u, Some(toks.len()), "R21-B-HIGH-1 when-pipe uncached mismatch");
            assert_eq!(c, Some(toks.len()), "R21-B-HIGH-1 when-pipe cached mismatch");
        }

        // 2. R21-A-HIGH-3 & R21-A-HIGH-4: < 20 KB O(N) CPU & memory DoS regressions in full expander.
        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        let r21_dos: &[(&str, String)] = &[
            (
                "R21-A-HIGH-3 IE_NO_EQ_IF (18.0 KB)",
                format!("{}match y do 0 end x =", "if if-let ".repeat(1790)),
            ),
            (
                "R21-A-HIGH-3 req_top_comma_noop (15.6 KB)",
                format!(
                    "{}match y when-pipe z grammar do token t = \"t\" end do | _ -> 0 end {}=",
                    "if if-let ".repeat(750),
                    ", ".repeat(4000)
                ),
            ),
            (
                "R21-A-HIGH-4 match if-let grammar (17.9 KB)",
                format!(
                    "{}{}",
                    "match if-let a = 1 grammar do token t = \"t\" end ".repeat(280),
                    "do | _ -> 0 end ".repeat(280)
                ),
            ),
            (
                "R21-A-HIGH-4 match when-pipe grammar",
                format!(
                    "{}{}",
                    "match when-pipe a grammar do token t = \"t\" end ".repeat(280),
                    "do | _ -> 0 end ".repeat(280)
                ),
            ),
            (
                "R21-A-HIGH-4 trailing commas under tentative Require",
                format!(
                    "{}match cond do | _ -> 0 end {}{}",
                    "match if-let a = 1 grammar do token t = \"t\" end ".repeat(180),
                    ", ".repeat(2500),
                    "do | _ -> 0 end ".repeat(181)
                ),
            ),
        ];
        for (label, payload) in r21_dos {
            assert!(
                payload.len() < 20_000,
                "{label} payload must be < 20 KB ({} bytes)",
                payload.len()
            );
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                payload,
                "<r21_dos>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = Expander::expand_with_env(tree, &prelude_macros);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(200),
                "{label} expand took {:?}",
                t0.elapsed()
            );
        }

        // Verify O(N) bounded cache entries on `R21-A-HIGH-4` shrinking-slice calls directly.
        {
            let payload = format!(
                "{}{}",
                "match if-let a = 1 grammar do token t = \"t\" end ".repeat(280),
                "do | _ -> 0 end ".repeat(280)
            );
            let toks = read_line(&payload);
            let mut caches = BlockTermCaches::default();
            let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut checked = 0usize;
            for i in 0..toks.len() {
                if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                    if let Some(b) = crate::compiler::parse::find_owner_block(
                        &toks,
                        i + 1,
                        true,
                        0,
                        Some(&mut owner_cache),
                        Some(&mut caches.grammar_eligible_cache),
                    ) {
                        let got = find_block_terminated_end(&toks[..b], i + 2, opts, Some(&mut caches));
                        assert_eq!(got, Some(i + 7), "R21-A-HIGH-4 mismatch at match #{checked}");
                        checked += 1;
                    }
                }
            }
            assert_eq!(checked, 280);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R21-A-HIGH-4 direct 280-slice scan took {:?}",
                t0.elapsed()
            );
            let total_entries = caches.block_end_cache.len()
                + caches.definite_end_cache.len()
                + caches.tentative_range_cache.len()
                + caches.inner_eof_cache.len()
                + caches.confirmed_second_safe_cache.len();
            assert!(
                total_entries < 8_000,
                "R21-A-HIGH-4 cache entries must stay O(N), got {total_entries}"
            );
        }

        // Verify O(N) bounded cache entries on nested definite `if-let` shrinking slices
        // (exercising `definite_end_cache` directly without bytecode macro VM recursion).
        {
            let payload = format!(
                "{}{}",
                "match if-let a = 1 ".repeat(280),
                "do 2 end do | _ -> 0 end ".repeat(280)
            );
            let toks = read_line(&payload);
            let mut caches = BlockTermCaches::default();
            let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut checked = 0usize;
            for i in 0..toks.len() {
                if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                    if let Some(b) = crate::compiler::parse::find_owner_block(
                        &toks,
                        i + 1,
                        true,
                        0,
                        Some(&mut owner_cache),
                        Some(&mut caches.grammar_eligible_cache),
                    ) {
                        let got =
                            find_block_terminated_end(&toks[..b], i + 2, opts, Some(&mut caches));
                        assert_eq!(got, Some(b), "R21-A-HIGH-4 definite mismatch at match #{checked}");
                        checked += 1;
                    }
                }
            }
            assert_eq!(checked, 280);
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R21-A-HIGH-4 definite 280-slice scan took {:?}",
                t0.elapsed()
            );
            let total_entries = caches.block_end_cache.len()
                + caches.definite_end_cache.len()
                + caches.tentative_range_cache.len()
                + caches.inner_eof_cache.len()
                + caches.confirmed_second_safe_cache.len();
            assert!(
                total_entries < 8_000,
                "R21-A-HIGH-4 definite cache entries must stay O(N), got {total_entries}"
            );
        }

        // Direct `find_block_terminated_end` timing check for exact `match y do 0 end =`
        // sequence (synthesizing `Op("=")` directly after `Block([0])` without lexer `end =` exemption).
        {
            let mut toks = read_line(&format!("{}match y do 0 end", "if if-let ".repeat(1800)));
            let eq_tok = read_line("a = b")[1].clone();
            toks.push(eq_tok);
            let mut caches = BlockTermCaches::default();
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            for i in 0..toks.len() {
                if matches!(&toks[i].item, TokenTree::Iden(w) if w == "if-let") {
                    let _ = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                }
            }
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R21-A-HIGH-3 direct IE_NO_EQ_IF scan took {:?}",
                t0.elapsed()
            );
        }

        // 3. 4,500-trial 32-option `BlockTermCaches` parity fuzzer exercising varying and
        //    shrinking `slice_len`s on ONE shared `BlockTermCaches` instance.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "some-pipe",
                "when-pipe",
                "if",
                "if-let",
                "match",
                "cond",
                "grammar",
                "handle",
                "with",
                "actions",
                "for",
                ".",
                "=",
                ",",
                "else",
                "->",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
                "do 1 else 2 end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x21A4_BEEF_9988_7766;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..4_500usize {
                let len = 8 + (next_u(&mut rng) % 16);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut fuzzer_caches = BlockTermCaches::default();
                let mut cur_len = len;
                for step in 0..6 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % cur_len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let slice = &stream[..cur_len];
                    let cached =
                        find_block_terminated_end(slice, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(slice, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R21 4.5k varying-len BlockTermCaches mismatch trial={trial} step={step} cur_len={cur_len} mask={mask} s={s}"
                    );
                    if cur_len > 2 {
                        cur_len = 1 + (next_u(&mut rng) % len);
                    }
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r22_remediation_unit_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r22>"))
                    .expect("lex");
            let mut tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(ref mut lines) = tree.item else {
                panic!("expected root Block");
            };
            lines.remove(0).item
        };

        // 1. R22-A-HIGH-2: 2-token `grammar <iden> <Block>` lookahead poisoning in
        //    `definite_end_cache` across growing slices [..3] -> [..4] -> [..5].
        {
            for &src in &[
                "x grammar else do 0 end",
                "x grammar else do 0 end do 1 end",
                "x grammar a do 0 end",
                "x grammar a do 0 end do 1 end",
            ] {
                let toks = read_line(src);
                for &reserve_outer in &[false, true] {
                    let mut caches = BlockTermCaches::default();
                    let opts = BlockTermOpts {
                        starts_before_eq: false,
                        stop_at_comma: false,
                        stop_at_else: true,
                        stop_at_arrow: false,
                        reserve_outer_block: reserve_outer,
                        cond_blocks: None,
                    };
                    for end in 3..=toks.len() {
                        let cached = find_block_terminated_end(
                            &toks[..end],
                            0,
                            opts,
                            Some(&mut caches),
                        );
                        let uncached = find_block_terminated_end(&toks[..end], 0, opts, None);
                        assert_eq!(
                            cached, uncached,
                            "R22-A-HIGH-2 cache mismatch src={src:?} reserve={reserve_outer} end={end}"
                        );
                    }
                }
            }
        }

        // 2. R22-A-HIGH-3 Bypass A: `("if if-let a = 1 grammar do 1 end " * 390) + ("grammar do 1 end " * 390)`
        //    (< 20 KB) must run in linear time with O(N) cache entries.
        {
            for (label, m) in [
                ("R22-A-HIGH-3 Bypass A M=390", 390usize),
                ("R22-A-HIGH-3 Bypass A M=200", 200usize),
            ] {
                let payload = format!(
                    "{}{}",
                    "if if-let a = 1 grammar do 1 end ".repeat(m),
                    "grammar do 1 end ".repeat(m)
                );
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut count = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == "if-let") {
                        let _ = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                        count += 1;
                    }
                }
                assert_eq!(count, m);
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }
        }

        // 3. R22-A-HIGH-3 Bypass B: bare `"actions"` identifier (12.6 KB) and `comma_sealed`
        //    variant must stay strictly linear with O(N) cache entries.
        {
            let actions_payload = format!(
                "{}{}",
                "match if-let a = 1 grammar do 1 end actions ".repeat(210),
                "do | _ -> 1 end ".repeat(210)
            );
            let comma_payload = format!(
                "{}{}",
                "match if-let a = 1 grammar do 1 end , x ".repeat(240),
                "do | _ -> 1 end ".repeat(240)
            );
            let comma_eligible_payload = format!(
                "{}{}",
                "match if-let a = 1 grammar do token t { \"t\" } end , x ".repeat(180),
                "do | _ -> 1 end ".repeat(180)
            );
            for (label, payload, expected_n) in [
                ("R22-A-HIGH-3 Bypass B bare actions", actions_payload, 210usize),
                ("R22-A-HIGH-3 Bypass B comma_sealed", comma_payload, 240usize),
                (
                    "R22-A-HIGH-3 Bypass B comma_sealed eligible",
                    comma_eligible_payload,
                    180usize,
                ),
            ] {
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
                let opts = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut checked = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks,
                            i + 1,
                            true,
                            0,
                            Some(&mut owner_cache),
                            Some(&mut caches.grammar_eligible_cache),
                        ) {
                            let _ = find_block_terminated_end(
                                &toks[..b],
                                i + 2,
                                opts,
                                Some(&mut caches),
                            );
                            checked += 1;
                        }
                    }
                }
                assert_eq!(checked, expected_n);
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }
        }

        // 4. R22-A-HIGH-4: < 20 KB pure-Require and mixed if/match barless-arms DoS
        //    in `find_block_terminated_end` must stay strictly linear (< 100 ms debug).
        {
            let pure_req = format!(
                "if-let x = {}{}",
                "match match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            let mixed = format!(
                "if-let x = {}{}",
                "if match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            for (label, payload) in [
                ("R22-A-HIGH-4 expand pure Require", pure_req),
                ("R22-A-HIGH-4 expand mixed if/match", mixed),
            ] {
                assert!(payload.len() < 20_000, "{label} < 20 KB ({})", payload.len());
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let _ = find_block_terminated_end(&toks, 1, opts, Some(&mut caches));
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(100),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 5. R22-B-MED-2b: `if-let`/`when-match` inner bind skips `where`/`if` unless
        //    followed by `=` or `::`.
        {
            let opts = BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            // `if-let where x = 1 do 2 end` is NOT a cond-bind form (shadowed `if-let`),
            // so `do 2 end` terminates the outer `if-let` immediately.
            let disq = read_line("if-let where x = 1 do 2 end do 3 end");
            assert_eq!(
                find_block_terminated_end(&disq, 0, opts, None),
                Some(6),
                "R22-B-MED-2b: `if-let where x` must disqualify inner bind"
            );
            // `if-let if x == 1 do 2 end do 3 end`: `if` disqualifies `if-let` so `if`
            // itself owns `do 2 end` and outer terminates at `do 3 end` (`Some(7)`).
            let disq_if = read_line("if-let if x == 1 do 2 end do 3 end");
            assert_eq!(
                find_block_terminated_end(&disq_if, 0, opts, None),
                Some(7),
                "R22-B-MED-2b: `if-let if x == 1` must disqualify inner bind so `if` owns `do 2 end`"
            );
            // `if-let where = 1 do 2 end` and `if-let if :: Int = 1 do 2 end` ARE valid
            // cond-binds, so `do 2 end` is consumed by the inner `if-let` and outer owns `do 3 end`.
            let ok_eq = read_line("if-let where = 1 do 2 end do 3 end");
            assert_eq!(
                find_block_terminated_end(&ok_eq, 0, opts, None),
                Some(6),
                "R22-B-MED-2b: `if-let where = 1` owns `do 2 end`, outer ends at `do 3 end`"
            );
            let ok_colon = read_line("if-let if :: Int = 1 do 2 end do 3 end");
            assert_eq!(
                find_block_terminated_end(&ok_colon, 0, opts, None),
                Some(8),
                "R22-B-MED-2b: `if-let if :: Int = 1` owns `do 2 end`, outer ends at `do 3 end`"
            );
        }

        // 6. 6,000-trial growing and shrinking `slice_len` 32-option `BlockTermCaches`
        //    parity fuzzer covering R22 grammar/else/actions/comma/arms interactions.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "some-pipe",
                "when-pipe",
                "when-match",
                "if",
                "if-let",
                "match",
                "cond",
                "grammar",
                "handle",
                "with",
                "actions",
                "for",
                "where",
                ".",
                "=",
                "::",
                ",",
                "else",
                "->",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
                "do 1 else 2 end",
                "do a -> 1; | b -> 2; else 3 end",
                "do token t { \"t\" } end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x22A4_BEEF_1122_3344;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..6_000usize {
                let len = 6 + (next_u(&mut rng) % 16);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut fuzzer_caches = BlockTermCaches::default();
                let mut cur_len = 1 + (next_u(&mut rng) % len);
                for step in 0..7 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % cur_len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let slice = &stream[..cur_len];
                    let cached =
                        find_block_terminated_end(slice, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(slice, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R22 6k growing+shrinking BlockTermCaches mismatch trial={trial} step={step} cur_len={cur_len} mask={mask} s={s}"
                    );
                    cur_len = 1 + (next_u(&mut rng) % len);
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r23_remediation_unit_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r23>"))
                    .expect("lex");
            let mut tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(ref mut lines) = tree.item else {
                panic!("expected root Block");
            };
            lines.remove(0).item
        };

        // 1. R23-A-CRIT-1 == R23-B-HIGH-3: `CommaPopTracker` (`TentativeExact`) must flush
        //    all pending entries on non-bar blocks.
        {
            // Panel A 11-token fixed-length reproducer.
            let toks_a = read_line(
                "match if-let x = grammar do a end , match cond do | _ -> 1 end do 2 end",
            );
            assert_eq!(toks_a.len(), 11, "Panel A reproducer must be 11 tokens");
            let opts = BlockTermOpts {
                starts_before_eq: true,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let mut caches_a = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_a, 0, opts, Some(&mut caches_a));
            let c_a = find_block_terminated_end(&toks_a, 2, opts, Some(&mut caches_a));
            let u_a = find_block_terminated_end(&toks_a, 2, opts, None);
            assert_eq!(u_a, Some(11), "Panel A uncached expected Some(11)");
            assert_eq!(c_a, u_a, "Panel A R23-A-CRIT-1 cache parity");

            // End-to-end `expand_line` / `Expander` check on Panel A source (with prelude macros).
            let src_a = "if match if-let x = grammar do a end , match cond do | _ -> 1 end do 2 end";
            let prelude_src = crate::prelude_source();
            let prelude_lex = crate::compiler::lex::Lexer::lex(prelude_src).expect("lex prelude");
            let prelude_tree =
                crate::compiler::read::Reader::read(prelude_lex).expect("read prelude");
            let (_, prelude_macros) =
                Expander::expand_with_env(prelude_tree, &MacroModule::default())
                    .expect("expand prelude");
            let lex_a = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src_a,
                "<r23_crit1>",
            ))
            .expect("lex Panel A end-to-end");
            let tree_a = crate::compiler::read::Reader::read(lex_a).expect("read Panel A");
            let expanded = Expander::expand_with_env(tree_a, &prelude_macros);
            assert!(
                expanded.is_ok(),
                "Panel A end-to-end expand_line must succeed: {expanded:?}"
            );

            // Panel B 15-token reproducer.
            let toks_b = read_line(
                "= match if-let x = grammar do 0 end , if grammar do 1 end if grammar do 2 end do 3 end",
            );
            assert_eq!(toks_b.len(), 15, "Panel B reproducer must be 15 tokens");
            let mut caches_b = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_b, 0, opts, Some(&mut caches_b));
            let c_b = find_block_terminated_end(&toks_b, 3, opts, Some(&mut caches_b));
            let u_b = find_block_terminated_end(&toks_b, 3, opts, None);
            assert_eq!(u_b, Some(15), "Panel B uncached expected Some(15)");
            assert_eq!(c_b, u_b, "Panel B R23-B-HIGH-3 cache parity");
        }

        // 2. R23-A-CRIT-2: `propagate_block_end_cache` `reserve_outer_block = true`
        //    `TentativeOrigin::Grammar` bypass tracking and 10,000-trial parity fuzzer.
        {
            let rob_opt = |sbe: bool| BlockTermOpts {
                starts_before_eq: sbe,
                stop_at_comma: false,
                stop_at_else: false,
                stop_at_arrow: false,
                reserve_outer_block: true,
                cond_blocks: None,
            };
            // Reproducer 1.
            let toks_1 = read_line("match when-pipe grammar do a end grammar do b end");
            let mut c1 = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_1, 0, rob_opt(false), Some(&mut c1));
            let got_c1 = find_block_terminated_end(&toks_1, 2, rob_opt(false), Some(&mut c1));
            let got_u1 = find_block_terminated_end(&toks_1, 2, rob_opt(false), None);
            assert_eq!(got_u1, Some(4), "R23-A-CRIT-2 repro 1 uncached expected Some(4)");
            assert_eq!(got_c1, got_u1, "R23-A-CRIT-2 repro 1 cache parity");

            // Reproducer 2.
            let toks_2 = read_line("when-pipe grammar do a end grammar do b end");
            let mut c2 = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_2, 0, rob_opt(true), Some(&mut c2));
            let got_c2 = find_block_terminated_end(&toks_2, 1, rob_opt(false), Some(&mut c2));
            let got_u2 = find_block_terminated_end(&toks_2, 1, rob_opt(false), None);
            assert_eq!(got_u2, Some(3), "R23-A-CRIT-2 repro 2 uncached expected Some(3)");
            assert_eq!(got_c2, got_u2, "R23-A-CRIT-2 repro 2 cache parity");

            // Comma-sealed then unsealed grammar under `if-let` (`ever_comma_sealed`).
            let toks_3 = read_line(
                "if if-let x = grammar do a end match cond do | _ -> 1 end , grammar do b end do | _ -> 2 end",
            );
            let mut c3 = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_3, 0, rob_opt(false), Some(&mut c3));
            let got_c3 = find_block_terminated_end(&toks_3, 2, rob_opt(true), Some(&mut c3));
            let got_u3 = find_block_terminated_end(&toks_3, 2, rob_opt(true), None);
            assert_eq!(got_u3, None, "R23-A-CRIT-2 repro 3 uncached expected None");
            assert_eq!(got_c3, got_u3, "R23-A-CRIT-2 repro 3 cache parity");

            // Handle before with shielding a bypassed grammar block.
            let toks_4 = read_line("handle when-pipe grammar do a end grammar do b end");
            let mut c4 = BlockTermCaches::default();
            let _ = find_block_terminated_end(&toks_4, 0, rob_opt(false), Some(&mut c4));
            let got_c4 = find_block_terminated_end(&toks_4, 2, rob_opt(false), Some(&mut c4));
            let got_u4 = find_block_terminated_end(&toks_4, 2, rob_opt(false), None);
            assert_eq!(got_u4, Some(4), "R23-A-CRIT-2 repro 4 uncached expected Some(4)");
            assert_eq!(got_c4, got_u4, "R23-A-CRIT-2 repro 4 cache parity");

            // InnerEofTracker `mark_else_at` and `mark_comma_at` must use `base_d` (unsat floor),
            // not `inner.len()`, across stacked tentative frames.
            for (label, src) in [
                (
                    "InnerEofTracker stacked tentative else",
                    "when-pipe cond do | _ -> 1 end -> when-pipe cond do | _ -> 1 end else",
                ),
                (
                    "InnerEofTracker stacked tentative comma",
                    "match cond do | _ -> 1 end -> match cond do | _ -> 1 end ,",
                ),
            ] {
                let toks_ie = read_line(src);
                let mut c_ie = BlockTermCaches::default();
                for mask in 0u8..32 {
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let got_c = find_block_terminated_end(&toks_ie, 0, opts, Some(&mut c_ie));
                    let got_u = find_block_terminated_end(&toks_ie, 0, opts, None);
                    assert_eq!(got_c, got_u, "{label} mismatch mask={mask}");
                }
            }

            // 10,000-trial `reserve_outer_block = true` cached vs uncached parity fuzzer.
            let rob_vocab: Vec<Spanned<TokenTree>> = [
                "when-pipe",
                "if-let",
                "if",
                "match",
                "cond",
                "grammar",
                "grammar",
                "handle",
                "with",
                "=",
                ",",
                "else",
                "->",
                "do 0 end",
                "do 1 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x23C2_CAFE_BEEF_9001;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..10_000usize {
                let len = 6 + (next_u(&mut rng) % 14);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(rob_vocab[next_u(&mut rng) % rob_vocab.len()].clone());
                }
                let mut caches = BlockTermCaches::default();
                let mut cur_len = len;
                for step in 0..6 {
                    let mask = (next_u(&mut rng) % 16) as u8;
                    let s = if step == 0 {
                        0
                    } else {
                        next_u(&mut rng) % cur_len
                    };
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: true,
                        cond_blocks: None,
                    };
                    let slice = &stream[..cur_len];
                    let cached = find_block_terminated_end(slice, s, opts, Some(&mut caches));
                    let uncached = find_block_terminated_end(slice, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R23 10k reserve_outer_block=true mismatch trial={trial} step={step} cur_len={cur_len} mask={mask} s={s}"
                    );
                    if (next_u(&mut rng) % 3) == 0 && len > 2 {
                        cur_len = 2 + (next_u(&mut rng) % (len - 1));
                    }
                }
            }
        }

        // 3. R23-B-HIGH-2: tentative `Disallow` + tentative `Require` + barless match arms
        //    must match barred arms in `find_block_terminated_end` and `find_cond_block_indices`.
        {
            let barless = read_line(
                "if-let _ = grammar do () end match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end",
            );
            let barred = read_line(
                "if-let _ = grammar do () end match cond do | true -> 1 | else -> 0 end + 1 do | 2 -> true | _ -> false end",
            );
            for &rob in &[false, true] {
                let opts = BlockTermOpts {
                    starts_before_eq: true,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: rob,
                    cond_blocks: None,
                };
                let mut cb = BlockTermCaches::default();
                let res_barless_u = find_block_terminated_end(&barless, 1, opts, None);
                let res_barless_c = find_block_terminated_end(&barless, 1, opts, Some(&mut cb));
                let res_barred_u = find_block_terminated_end(&barred, 1, opts, None);
                assert_eq!(res_barless_u, res_barless_c, "R23-B-HIGH-2 cache parity rob={rob}");
                assert_eq!(
                    res_barless_u, res_barred_u,
                    "R23-B-HIGH-2 barless must match barred for if-let rob={rob}"
                );
            }
            let cf_barless = find_cond_block_indices(&barless, InlineExpandCtx::BLOCK_LINE);
            let cf_barred = find_cond_block_indices(&barred, InlineExpandCtx::BLOCK_LINE);
            assert_eq!(cf_barless, cf_barred, "R23-B-HIGH-2 cond_blocks parity");
        }

        // 4. R23-A-HIGH-1: < 20 KB O(N) CPU DoS regressions for `outer_grammar_reserved`
        //    + trailing `do 2 end` (single & multiple) and `on_cond_bar` (`cond_blocks: None`).
        {
            let rep1 = format!(
                "{}{}do 2 end",
                "if if-let a = 1 grammar do 1 end ".repeat(380),
                "grammar do 1 end ".repeat(380)
            );
            let rep1_multi = format!(
                "{}{}do 2 end do 3 end do 4 end",
                "if if-let a = 1 grammar do 1 end ".repeat(375),
                "grammar do 1 end ".repeat(375)
            );
            let rep2 = format!(
                "{}{}do 2 end",
                "if when-pipe grammar do 1 end ".repeat(380),
                "grammar do 1 end ".repeat(380)
            );
            let rep3 = format!(
                "if {}{}",
                "when-pipe when-pipe cond do | _ -> 1 end ".repeat(280),
                "cond do | _ -> 1 end ".repeat(280)
            );
            for (label, payload, kw, sbe) in [
                ("R23-A-HIGH-1 repro 1 if-let + do 2 end", rep1, "if-let", true),
                ("R23-A-HIGH-1 repro 1b if-let + 3 trailing do", rep1_multi, "if-let", true),
                ("R23-A-HIGH-1 repro 2 when-pipe + do 2 end", rep2, "when-pipe", false),
                ("R23-A-HIGH-1 repro 3 on_cond_bar None", rep3, "when-pipe", false),
            ] {
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut queried = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == kw) {
                        let _ = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                        queried += 1;
                    }
                }
                assert!(queried >= 300, "{label} expected >= 300 queries, got {queried}");
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }

            // Small-scale cached vs uncached parity verification for all 4 R23-A-HIGH-1 shapes.
            for (label, payload, kw, sbe) in [
                (
                    "R23-A-HIGH-1 parity 1",
                    format!(
                        "{}{}do 2 end",
                        "if if-let a = 1 grammar do 1 end ".repeat(5),
                        "grammar do 1 end ".repeat(5)
                    ),
                    "if-let",
                    true,
                ),
                (
                    "R23-A-HIGH-1 parity 1b",
                    format!(
                        "{}{}do 2 end do 3 end do 4 end",
                        "if if-let a = 1 grammar do 1 end ".repeat(5),
                        "grammar do 1 end ".repeat(5)
                    ),
                    "if-let",
                    true,
                ),
                (
                    "R23-A-HIGH-1 parity 2",
                    format!(
                        "{}{}do 2 end",
                        "if when-pipe grammar do 1 end ".repeat(5),
                        "grammar do 1 end ".repeat(5)
                    ),
                    "when-pipe",
                    false,
                ),
                (
                    "R23-A-HIGH-1 parity 3",
                    format!(
                        "if {}{}",
                        "when-pipe when-pipe cond do | _ -> 1 end ".repeat(5),
                        "cond do | _ -> 1 end ".repeat(5)
                    ),
                    "when-pipe",
                    false,
                ),
            ] {
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == kw) {
                        let c = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                        let u = find_block_terminated_end(&toks, i + 1, opts, None);
                        assert_eq!(c, u, "{label} mismatch at i={i}");
                    }
                }
            }
        }

        // 5. R23-A-HIGH-2: < 20 KB O(N) CPU + memory DoS regressions for real `actions A for B do 0 end`
        //    and `when-pipe` + `,` (`CommaPopTracker` optional + `last_tent_nonbar_k`).
        {
            let actions_hdr_payload = format!(
                "{}{}",
                "match if-let a = 1 grammar do 1 end actions A for B do 0 end ".repeat(150),
                "do | _ -> 1 end ".repeat(150)
            );
            let wp_comma_payload = format!(
                "{}{}",
                "match when-pipe grammar do 1 end , x ".repeat(260),
                "do | _ -> 1 end ".repeat(260)
            );
            for (label, payload, expected_n, sbe) in [
                (
                    "R23-A-HIGH-2 real actions header",
                    actions_hdr_payload,
                    150usize,
                    true,
                ),
                (
                    "R23-A-HIGH-2 when-pipe comma",
                    wp_comma_payload,
                    260usize,
                    false,
                ),
            ] {
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut checked = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks,
                            i + 1,
                            true,
                            0,
                            Some(&mut owner_cache),
                            Some(&mut caches.grammar_eligible_cache),
                        ) {
                            let _ = find_block_terminated_end(
                                &toks[..b],
                                i + 2,
                                opts,
                                Some(&mut caches),
                            );
                            checked += 1;
                        }
                    }
                }
                assert_eq!(checked, expected_n, "{label} query count");
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }
        }

        // 6. 6,000-trial growing+shrinking 32-option `BlockTermCaches` parity fuzzer explicitly
        //    including multi-token `actions A for B do 0 end`, `match when-pipe grammar do 1 end ,`,
        //    `if-let x = grammar do 1 end ,`, `cond do | _ -> 1 end`, and `do x -> x end` motifs.
        {
            let motifs: Vec<Vec<Spanned<TokenTree>>> = [
                "actions A for B do 0 end",
                "actions A for B . C do 0 end",
                "actions A for else do 0 end",
                "match when-pipe grammar do 1 end ,",
                "match if-let x = grammar do 1 end ,",
                "when-pipe cond do | _ -> 1 end",
                "match cond do | _ -> 1 end",
                "grammar do 1 end",
                "if-let x = grammar do 1 end",
                "if grammar do 1 end",
                "handle",
                "with",
                "=",
                ",",
                "else",
                "->",
                "do 0 end",
                "do | _ -> 0 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s))
            .collect();
            let mut rng: u64 = 0x23A2_DEAF_BEEF_4321;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..6_000usize {
                let n_motifs = 3 + (next_u(&mut rng) % 6);
                let mut stream = Vec::new();
                for _ in 0..n_motifs {
                    stream.extend(motifs[next_u(&mut rng) % motifs.len()].iter().cloned());
                }
                let len = stream.len();
                let mut fuzzer_caches = BlockTermCaches::default();
                let mut cur_len = 1 + (next_u(&mut rng) % len);
                for step in 0..7 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % cur_len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let slice = &stream[..cur_len];
                    let cached =
                        find_block_terminated_end(slice, s, opts, Some(&mut fuzzer_caches));
                    let uncached = find_block_terminated_end(slice, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R23 6k motif growing+shrinking BlockTermCaches mismatch trial={trial} step={step} cur_len={cur_len} mask={mask} s={s}"
                    );
                    cur_len = 1 + (next_u(&mut rng) % len);
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r24_remediation_unit_tests() {
        let read_line = |src: &str| -> TokenTrees {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r24_exp>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };

        // 1. R24-A-HIGH-1: < 20 KB `f handle ... with where ...` runs in < 100 ms in expand.rs.
        {
            let dos_payload = format!(
                "cond do | true -> 1 end; {}{}a {}",
                "f handle ".repeat(500),
                "a+".repeat(4500),
                "with where ".repeat(500)
            );
            assert!(
                dos_payload.len() < 20_000,
                "R24-A-HIGH-1 payload must be < 20 KB ({} bytes)",
                dos_payload.len()
            );
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                &dos_payload,
                "<r24_a_h1_exp>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            if let TokenTree::Block(lines) = &tree.item {
                for line in lines {
                    let _ = find_cond_block_indices(&line.item, InlineExpandCtx::BLOCK_LINE);
                }
            }
            let _ = Expander::expand_with_env(tree, &MacroModule::default());
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R24-A-HIGH-1 expand.rs took {:?}",
                t0.elapsed()
            );
        }

        // 2. R24-B-HIGH-1: `find_cond_and_arm_block_indices` threads `in_arm_block` into
        //    handle/handler arm blocks for Form A (`raise`) and Form B (lowercase effect var).
        {
            let form_a = "handle raise 4 with do raise x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | raise _ -> y = 0 end";
            let form_b = "handle ask 4 with do ask x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | ask _ -> y = 0 end";
            for (label, src) in [("R24-B-HIGH-1 Form A", form_a), ("R24-B-HIGH-1 Form B", form_b)] {
                let outer = read_line(src);
                let (outer_cond, outer_arms) =
                    find_cond_and_arm_block_indices(&outer, InlineExpandCtx::BLOCK_LINE);
                assert!(outer_cond.is_empty(), "{label} outer line has no cond form");
                let blk_idx = outer
                    .iter()
                    .position(|t| matches!(t.item, TokenTree::Block(_)))
                    .unwrap();
                assert!(
                    outer_arms.get(blk_idx).copied().unwrap_or(false),
                    "{label} outer handle block must be marked as arm block"
                );
                let inner_line = match &outer[blk_idx].item {
                    TokenTree::Block(lines) => &lines[0].item,
                    _ => unreachable!(),
                };
                let cf = find_cond_block_indices(inner_line, InlineExpandCtx::ARM_BLOCK_LINE);
                let cond_flags: Vec<bool> = inner_line
                    .iter()
                    .enumerate()
                    .filter_map(|(i, t)| {
                        matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                            .then_some(cf.get(i).copied().unwrap_or(false))
                    })
                    .collect();
                assert_eq!(
                    cond_flags,
                    vec![false],
                    "{label} inner arm line must treat `cond` as scrutinee var"
                );
            }
        }

        // 3. R24-B-HIGH-4: `InnerEofTracker::check_and_record` hit branch must mark cleared
        //    bits at `base_d`, not `depth`, verified on BOTH Panel B reproducers plus a
        //    10,000-trial mixed-options shared-cache fuzzer.
        {
            // Repro A (10 tokens, IE_NO_ELSE).
            let repro_a =
                read_line("match when-pipe grammar do 0 end if grammar do 1 end x else y");
            assert_eq!(repro_a.len(), 10, "R24-B-HIGH-4 Repro A must be 10 tokens");
            let mut ca = BlockTermCaches::default();
            let mk_opts = |sbe: bool, stop_else: bool| BlockTermOpts {
                starts_before_eq: sbe,
                stop_at_comma: false,
                stop_at_else: stop_else,
                stop_at_arrow: false,
                reserve_outer_block: false,
                cond_blocks: None,
            };
            let _ = find_block_terminated_end(&repro_a, 4, mk_opts(false, false), Some(&mut ca));
            let _ = find_block_terminated_end(&repro_a, 0, mk_opts(false, false), Some(&mut ca));
            let got_ca =
                find_block_terminated_end(&repro_a, 1, mk_opts(false, true), Some(&mut ca));
            let got_ua = find_block_terminated_end(&repro_a, 1, mk_opts(false, true), None);
            assert_eq!(got_ua, Some(8), "R24-B-HIGH-4 Repro A uncached must be Some(8)");
            assert_eq!(got_ca, got_ua, "R24-B-HIGH-4 Repro A cached == uncached");

            // Repro B (13 tokens, IE_BLK_GT_D / IE_ARM_BLK_GT_D).
            let repro_b = read_line(
                "a = if if grammar do 0 end b = if grammar do 1 end x do | _ -> 2 end",
            );
            assert_eq!(repro_b.len(), 13, "R24-B-HIGH-4 Repro B must be 13 tokens");
            let mut cb = BlockTermCaches::default();
            let _ = find_block_terminated_end(&repro_b, 6, mk_opts(true, false), Some(&mut cb));
            let _ = find_block_terminated_end(&repro_b, 0, mk_opts(true, false), Some(&mut cb));
            let got_cb =
                find_block_terminated_end(&repro_b, 3, mk_opts(false, false), Some(&mut cb));
            let got_ub = find_block_terminated_end(&repro_b, 3, mk_opts(false, false), None);
            assert_eq!(got_ub, Some(13), "R24-B-HIGH-4 Repro B uncached must be Some(13)");
            assert_eq!(got_cb, got_ub, "R24-B-HIGH-4 Repro B cached == uncached");

            // 10,000-trial mixed-options same-slice shared-cache fuzzer (all 32 option combos).
            let vocab: Vec<Spanned<TokenTree>> = [
                "match",
                "when-pipe",
                "some-pipe",
                "if-let",
                "if",
                "grammar",
                "cond",
                "handle",
                "with",
                "=",
                ",",
                "else",
                "->",
                "x",
                "do 0 end",
                "do 1 end",
                "do | _ -> 2 end",
                "do a -> a end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x24B4_CAFE_BABE_1001;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..10_000usize {
                let len = 8 + (next_u(&mut rng) % 12);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut shared_caches = BlockTermCaches::default();
                for step in 0..8 {
                    let mask = (next_u(&mut rng) % 32) as u8;
                    let s = next_u(&mut rng) % len;
                    let opts = BlockTermOpts {
                        starts_before_eq: (mask & 1) != 0,
                        stop_at_comma: (mask & 2) != 0,
                        stop_at_else: (mask & 4) != 0,
                        stop_at_arrow: (mask & 8) != 0,
                        reserve_outer_block: (mask & 16) != 0,
                        cond_blocks: None,
                    };
                    let cached =
                        find_block_terminated_end(&stream, s, opts, Some(&mut shared_caches));
                    let uncached = find_block_terminated_end(&stream, s, opts, None);
                    assert_eq!(
                        cached, uncached,
                        "R24-B-HIGH-4 10k mixed-option mismatch trial={trial} step={step} mask={mask} s={s}"
                    );
                }
            }
        }

        // 4. R24-B-HIGH-3: `expand.rs::resolve_tentative_top` parity on Repro A, Repro B,
        //    and `if-let z = ...` under both `reserve_outer_block = false` and `true`.
        {
            for (label, src, sbe) in [
                (
                    "R24-B-HIGH-3 if-let Repro A",
                    "if-let z = match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end",
                    true,
                ),
                (
                    "R24-B-HIGH-3 if-let Repro B",
                    "if-let z = match if grammar do () end + if grammar do () end + 1 do 2 -> true end do 3 -> false end do x -> x end",
                    true,
                ),
                (
                    "R24-B-HIGH-3 if if-let Repro A reserved",
                    "if-let z = match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end do 99 end",
                    true,
                ),
            ] {
                let toks = read_line(src);
                for &rob in &[false, true] {
                    let opts = BlockTermOpts {
                        starts_before_eq: sbe,
                        stop_at_comma: false,
                        stop_at_else: false,
                        stop_at_arrow: false,
                        reserve_outer_block: rob,
                        cond_blocks: None,
                    };
                    let mut caches = BlockTermCaches::default();
                    let c = find_block_terminated_end(&toks, 1, opts, Some(&mut caches));
                    let u = find_block_terminated_end(&toks, 1, opts, None);
                    assert_eq!(c, u, "{label} rob={rob} cache parity");
                    if !rob && !label.contains("reserved") {
                        assert_eq!(
                            u,
                            Some(toks.len()),
                            "{label} rob=false must close at final `do x -> x end`"
                        );
                    } else if rob && label.contains("reserved") {
                        assert_eq!(
                            u,
                            Some(toks.len() - 1),
                            "{label} rob=true must close at `do x -> x end` reserving `do 99 end`"
                        );
                    }
                }
            }
        }

        // 5. R24-A-HIGH-2: All 3 < 19 KB `CommaPopTracker` DoS reproducers (Variants 2A, 2B, 2C)
        //    must finish in < 150 ms debug with O(N) cache entries + cached == uncached parity.
        {
            let var_2a = format!(
                "{}{}{}",
                "match some-pipe grammar do 1 end,".repeat(250),
                "if a do end ".repeat(550),
                "do | _ -> 0 end ".repeat(250)
            );
            let var_2b = format!(
                "{}{}{}",
                "match if-let x = grammar do 1 end,".repeat(250),
                "if a do end ".repeat(530),
                "do | _ -> 0 end ".repeat(250)
            );
            let var_2c = format!(
                "{}actions A for B do 0 end {}",
                "match some-pipe grammar do 1 end,".repeat(380),
                "do | _ -> 0 end ".repeat(380)
            );
            for (label, payload, expected_n, sbe) in [
                ("R24-A-HIGH-2 Variant 2A", var_2a, 250usize, false),
                ("R24-A-HIGH-2 Variant 2B", var_2b, 250usize, true),
                ("R24-A-HIGH-2 Variant 2C", var_2c, 380usize, false),
            ] {
                assert!(
                    payload.len() < 19_000,
                    "{label} payload must be < 19 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut checked = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks,
                            i + 1,
                            true,
                            0,
                            Some(&mut owner_cache),
                            Some(&mut caches.grammar_eligible_cache),
                        ) {
                            let _ = find_block_terminated_end(
                                &toks[..b],
                                i + 2,
                                opts,
                                Some(&mut caches),
                            );
                            checked += 1;
                        }
                    }
                }
                assert_eq!(checked, expected_n, "{label} query count");
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }

            // Small-scale cached == uncached parity on Variants 2A, 2B, 2C.
            for (label, payload, sbe) in [
                (
                    "R24-A-HIGH-2 parity 2A",
                    format!(
                        "{}{}{}",
                        "match some-pipe grammar do 1 end,".repeat(5),
                        "if a do end ".repeat(4),
                        "do | _ -> 0 end ".repeat(5)
                    ),
                    false,
                ),
                (
                    "R24-A-HIGH-2 parity 2B",
                    format!(
                        "{}{}{}",
                        "match if-let x = grammar do 1 end,".repeat(5),
                        "if a do end ".repeat(4),
                        "do | _ -> 0 end ".repeat(5)
                    ),
                    true,
                ),
                (
                    "R24-A-HIGH-2 parity 2C",
                    format!(
                        "{}actions A for B do 0 end {}",
                        "match some-pipe grammar do 1 end,".repeat(5),
                        "do | _ -> 0 end ".repeat(5)
                    ),
                    false,
                ),
            ] {
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let mut owner_cache = crate::compiler::parse::OwnerBlockCache::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: false,
                    cond_blocks: None,
                };
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == "match") {
                        if let Some(b) = crate::compiler::parse::find_owner_block(
                            &toks,
                            i + 1,
                            true,
                            0,
                            Some(&mut owner_cache),
                            Some(&mut caches.grammar_eligible_cache),
                        ) {
                            let c = find_block_terminated_end(
                                &toks[..b],
                                i + 2,
                                opts,
                                Some(&mut caches),
                            );
                            let u = find_block_terminated_end(&toks[..b], i + 2, opts, None);
                            assert_eq!(c, u, "{label} mismatch at i={i}");
                        }
                    }
                }
            }
        }

        // 6. R24-A-HIGH-3: Both < 19 KB `reserve_outer_block = true` DoS reproducers
        //    (Variants 3A and 3B) run in < 150 ms debug with O(N) cache entries, plus a
        //    10,000-trial `reserve_outer_block = true` fuzzer with trailing tails.
        {
            let var_3a = format!(
                "{}{}do | _ -> 0 end",
                "if some-pipe grammar do 1 end grammar do end ".repeat(200),
                "if a do end ".repeat(800)
            );
            let var_3b = format!(
                "{}{}do 0 end if a",
                "if if-let x = grammar do 1 end grammar do end ".repeat(200),
                "if a do end ".repeat(760)
            );
            for (label, payload, kw, sbe) in [
                ("R24-A-HIGH-3 Variant 3A", var_3a, "some-pipe", false),
                ("R24-A-HIGH-3 Variant 3B", var_3b, "if-let", true),
            ] {
                assert!(
                    payload.len() < 19_000,
                    "{label} payload must be < 19 KB ({} bytes)",
                    payload.len()
                );
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let mut queried = 0usize;
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == kw) {
                        let _ = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                        queried += 1;
                    }
                }
                assert_eq!(queried, 200, "{label} expected 200 queries");
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(150),
                    "{label} took {:?}",
                    t0.elapsed()
                );
                let total_entries = caches.block_end_cache.len()
                    + caches.definite_end_cache.len()
                    + caches.tentative_range_cache.len()
                    + caches.inner_eof_cache.len()
                    + caches.confirmed_second_safe_cache.len();
                assert!(
                    total_entries < 12_000,
                    "{label} cache entries must stay O(N), got {total_entries}"
                );
            }

            // Small-scale cached == uncached parity for Variants 3A, 3B, and mixed Disallow/Optional tails.
            for (label, payload, kw, sbe) in [
                (
                    "R24-A-HIGH-3 parity 3A",
                    format!(
                        "{}{}do | _ -> 0 end",
                        "if some-pipe grammar do 1 end grammar do end ".repeat(5),
                        "if a do end ".repeat(4)
                    ),
                    "some-pipe",
                    false,
                ),
                (
                    "R24-A-HIGH-3 parity 3B",
                    format!(
                        "{}{}do 0 end if a",
                        "if if-let x = grammar do 1 end grammar do end ".repeat(5),
                        "if a do end ".repeat(4)
                    ),
                    "if-let",
                    true,
                ),
                (
                    "R24-A-HIGH-3 parity mixed bar + second nonbar",
                    "if some-pipe grammar do 1 end grammar do end if if-let x = grammar do 1 end grammar do end if some-pipe grammar do 1 end grammar do end do | _ -> 0 end do 2 end".to_string(),
                    "if-let",
                    true,
                ),
            ] {
                let toks = read_line(&payload);
                let mut caches = BlockTermCaches::default();
                let opts = BlockTermOpts {
                    starts_before_eq: sbe,
                    stop_at_comma: false,
                    stop_at_else: false,
                    stop_at_arrow: false,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                // Warm cache from outermost query first.
                let _ = find_block_terminated_end(
                    &toks,
                    2,
                    BlockTermOpts {
                        starts_before_eq: matches!(&toks[1].item, TokenTree::Iden(w) if w == "if-let"),
                        ..opts
                    },
                    Some(&mut caches),
                );
                for i in 0..toks.len() {
                    if matches!(&toks[i].item, TokenTree::Iden(w) if w == kw) {
                        let c = find_block_terminated_end(&toks, i + 1, opts, Some(&mut caches));
                        let u = find_block_terminated_end(&toks, i + 1, opts, None);
                        assert_eq!(c, u, "{label} mismatch at i={i}");
                    }
                }
            }

            // 10,000-trial `reserve_outer_block = true` fuzzer explicitly covering trailing
            // `do | _ -> 0 end`, `do 0 end if a`, `do 0 end match a`, `do 0 end handle a`,
            // `do 0 end if-let a`, and `do 0 end do 1 end`.
            let prefixes: Vec<Vec<Spanned<TokenTree>>> = [
                "if some-pipe grammar do 1 end grammar do end",
                "if if-let x = grammar do 1 end grammar do end",
                "if when-pipe grammar do 1 end grammar do end",
                "if if-let x = grammar do 1 end",
                "if some-pipe grammar do 1 end",
                "if a do end",
                "match cond do | _ -> 0 end",
                "actions A for B do 0 end",
                ",",
                "else",
                "->",
            ]
            .iter()
            .map(|s| read_line(s))
            .collect();
            let tails: Vec<Vec<Spanned<TokenTree>>> = [
                "do | _ -> 0 end",
                "do 0 end if a",
                "do 0 end match a",
                "do 0 end handle a",
                "do 0 end if-let a",
                "do 0 end do 1 end",
                "do | _ -> 0 end do 1 end",
                "do | _ -> 0 end if a",
                "do 0 end if a do 1 end do 2 end",
                "do 0 end if a else 1",
                "do x -> x end",
                "do x -> x end do 1 end",
            ]
            .iter()
            .map(|s| read_line(s))
            .collect();
            let mut rng: u64 = 0x24A3_9876_5432_10EF;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..10_000usize {
                let n_pre = 2 + (next_u(&mut rng) % 4);
                let mut stream = Vec::new();
                for _ in 0..n_pre {
                    stream.extend(prefixes[next_u(&mut rng) % prefixes.len()].iter().cloned());
                }
                stream.extend(tails[next_u(&mut rng) % tails.len()].iter().cloned());
                let len = stream.len();
                let mut caches = BlockTermCaches::default();
                let opt_mask = (next_u(&mut rng) % 8) as u8;
                let base_opts = BlockTermOpts {
                    starts_before_eq: false,
                    stop_at_comma: (opt_mask & 1) != 0,
                    stop_at_else: (opt_mask & 2) != 0,
                    stop_at_arrow: (opt_mask & 4) != 0,
                    reserve_outer_block: true,
                    cond_blocks: None,
                };
                // First query outermost `some-pipe`/`when-pipe`/`if-let` to populate caches,
                // then query every inner candidate and compare cached vs uncached.
                for i in 0..len {
                    let sbe = match &stream[i].item {
                        TokenTree::Iden(w) if w == "if-let" => Some(true),
                        TokenTree::Iden(w) if w == "some-pipe" || w == "when-pipe" => Some(false),
                        _ => None,
                    };
                    if let Some(starts_before_eq) = sbe {
                        let opts = BlockTermOpts {
                            starts_before_eq,
                            ..base_opts
                        };
                        let c =
                            find_block_terminated_end(&stream, i + 1, opts, Some(&mut caches));
                        let u = find_block_terminated_end(&stream, i + 1, opts, None);
                        assert_eq!(
                            c, u,
                            "R24-A-HIGH-3 10k reserve_outer_block mismatch trial={trial} i={i} opt_mask={opt_mask}"
                        );
                    }
                }
            }
        }
    }
}
