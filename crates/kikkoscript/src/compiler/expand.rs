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
}

impl InlineExpandCtx {
    const BLOCK_LINE: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: false,
    };
    const BRACE_LINE: Self = Self {
        in_brace: true,
        allow_leading_grammar: true,
        hard_comma: true,
    };
    const SEQ_START: Self = Self {
        in_brace: false,
        allow_leading_grammar: true,
        hard_comma: true,
    };
    const SEQ_AFTER_HEAD: Self = Self {
        in_brace: false,
        allow_leading_grammar: false,
        hard_comma: true,
    };
    const AFTER_HEAD: Self = Self {
        in_brace: false,
        allow_leading_grammar: false,
        hard_comma: false,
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
                let res = expander.expand_scoped_block(lines, span, 0, true);
                expander.module_stack.pop();
                res?
            } else {
                expander.expand_scoped_block(lines, span, 0, false)?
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
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        self.scopes.push(HashMap::new());
        self.shadowed_scopes.push(HashSet::new());
        self.module_scopes.push(HashMap::new());
        let block_res = self.expand_block(lines, block_span, depth);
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
            let (expanded, _) = self.expand_scoped_block(lines, span, depth, false)?;
            return Ok(expanded);
        }
        self.walk_non_block(item, span, depth)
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
        let expanded_res = self.expand_scoped_block(inner_lines, block_tok.span, depth, true);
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
        let end_idx = find_macro_arg_end(&name, tokens, head_len, false, true, None, None);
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
    ) -> Result<(), Syntax> {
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
            let walked = self.expand_inline_macros(tokens, &line_span, depth)?;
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
            let res = self.expand_inline_macros(tokens, &line_span, depth);
            self.pop_shadow_scope();
            res?
        } else {
            self.expand_inline_macros(tokens, &line_span, depth)?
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
            let top_else_idx = tokens.iter().enumerate().position(|(idx, tok)| {
                let prev_is_dot = idx > 0
                    && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                let next_is_field_op = matches!(
                    tokens.get(idx + 1).map(|t| &t.item),
                    Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
                );
                !prev_is_dot
                    && !next_is_field_op
                    && matches!(&tok.item, TokenTree::Iden(s) if s == "else")
            });

            match top_else_idx {
                Some(0) => {
                    self.reset_branch_local_scopes();
                    self.expand_block_ordinary_line(
                        tokens,
                        line_span,
                        depth,
                        &mut out_lines,
                        &mut pub_state,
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
                        "if" | "match" | "else" | "defer" | "and" | "or" | "mod" | "rem"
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
                    let end_idx =
                        find_if_cond_macro_end(&name, &lowered, arg_start, None, None, None)
                            .unwrap_or(lowered.len());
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
            let has_special_kw = lowered
                .iter()
                .any(|tok| matches!(&tok.item, TokenTree::Iden(s) if s == "grammar" || s == "cond"));
            if !has_special_kw {
                out.reserve(lowered.len());
                for tok in lowered {
                    out.push(self.walk(tok, depth)?);
                }
                return Ok(());
            }
            let cond_blocks = find_cond_block_indices(&lowered, ctx);
            out.reserve(lowered.len());
            let mut slots: Vec<Option<Spanned<TokenTree>>> =
                lowered.into_iter().map(Some).collect();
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
                out.push(self.walk(tok, depth)?);
                i += 1;
            }
            return Ok(());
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
        let end_idx = find_macro_arg_end(
            &name,
            &lowered[..block_idx],
            arg_start,
            false,
            false,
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
            true,
            true,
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
        is_comma_trigger: bool,
        state: &mut InlineExpandState<'_>,
    ) -> Result<Option<usize>, Syntax> {
        let Some((name, macro_fn, head_len)) = self.lookup_call_head(&lowered[i + 1..]) else {
            return Ok(None);
        };
        let next_after_head = lowered.get(i + 1 + head_len).map(|t| &t.item);
        let is_non_call_rhs = is_lambda_or_eq_lhs(&name, &lowered[i + 1..], head_len)
            || matches!(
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
        let end_idx = find_macro_arg_end(
            &name,
            lowered,
            arg_start,
            true,
            true,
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
                true,
                true,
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
        let cond_blocks = find_cond_block_indices(&lowered, ctx);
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

            let is_comma_trigger = matches!(&lowered[i].item, TokenTree::Op(op, _) if op == ",");
            let is_pipe_trigger =
                matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "|>" || op == "|?>");
            let is_rhs_trigger = is_comma_trigger
                || is_pipe_trigger
                || matches!(&lowered[i].item, TokenTree::Op(op, _) if op == "=" || op == ":=" || op == "->" || op == "::")
                || matches!(&lowered[i].item, TokenTree::Iden(s) if s == "defer");
            if is_rhs_trigger && i + 1 < lowered.len() {
                if let Some(next_i) = self.try_expand_inline_rhs_macro(
                    &lowered,
                    i,
                    is_comma_trigger,
                    &mut state,
                )? {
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

            state.out.push(self.walk(lowered[i].clone(), state.depth)?);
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
            let end_idx = find_macro_arg_end(&name, &lowered, head_len, true, false, None, None);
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
                let end_idx = find_macro_arg_end(&name, &form, head_len, true, false, None, None);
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
                        InlineExpandCtx::AFTER_HEAD,
                    )?);
                    return Ok(Spanned::new(TokenTree::Form(out), span));
                }
            }
        }

        let walked = self.expand_inline_macros(form, &span, depth)?;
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
                let end_idx = find_macro_arg_end(&name, &form, head_len, true, false, None, None);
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
                        InlineExpandCtx::AFTER_HEAD,
                    )?);
                    return Ok(Spanned::new(TokenTree::FnForm(out), span));
                }
            }
        }

        let walked = self.expand_inline_macros(form, &span, depth)?;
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
            // record updates `{ base | field = expr }`, or `{ :k v }`),
            // split each line on top-level `,` (preserving `if-let`/`when-match` tuple
            // patterns before `=`) so each entry is scanned independently without
            // treating `field = expr` / `field :: T` field labels as lexical binders.
            for line in lines {
                for (start, end) in split_raw_hard_comma_ranges(&line.item, true) {
                    let entry = &line.item[start..end];
                    let is_direct_field = entry.len() >= 3
                        && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
                        && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::");
                    if is_direct_field {
                        collect_binders_in_seq(&entry[2..], binders, SeqLineCtx::Inline);
                    } else if let Some(pipe_idx) = entry
                        .iter()
                        .position(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "|"))
                    {
                        let base = &entry[..pipe_idx];
                        let field_part = &entry[pipe_idx + 1..];
                        if !base.is_empty() {
                            collect_binders_in_seq(base, binders, SeqLineCtx::Inline);
                        }
                        if !field_part.is_empty() {
                            collect_binders_in_brace_field(field_part, binders);
                        }
                    } else {
                        collect_binders_in_brace_field(entry, binders);
                    }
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

#[derive(Clone, Copy)]
struct PendingRange {
    head: usize,
    tail: usize,
    len: usize,
}

struct PendingCondArena {
    nodes: Vec<(Option<usize>, Option<usize>)>,
}

impl PendingCondArena {
    fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    #[inline]
    fn singleton(&mut self, flag_idx: Option<usize>) -> PendingRange {
        let id = self.nodes.len();
        self.nodes.push((flag_idx, None));
        PendingRange {
            head: id,
            tail: id,
            len: 1,
        }
    }

    #[inline]
    fn append(&mut self, a: PendingRange, b: PendingRange) -> PendingRange {
        self.nodes[a.tail].1 = Some(b.head);
        PendingRange {
            head: a.head,
            tail: b.tail,
            len: a.len + b.len,
        }
    }

    #[inline]
    fn pop_front(&self, q: PendingRange) -> (Option<usize>, Option<PendingRange>) {
        let (flag_idx, next) = self.nodes[q.head];
        (
            flag_idx,
            next.map(|h| PendingRange {
                head: h,
                tail: q.tail,
                len: q.len.saturating_sub(1),
            }),
        )
    }

    #[inline]
    fn mark_pending_arms(&self, q: PendingRange, cond_flags: &[bool], arm_flags: &mut [bool]) {
        let mut cur = Some(q.head);
        while let Some(id) = cur {
            let (opt_fi, next) = self.nodes[id];
            if let Some(fi) = opt_fi {
                if !cond_flags[fi] {
                    arm_flags[fi] = true;
                }
            }
            cur = next;
        }
    }
}

#[derive(Clone, Copy)]
enum CondScanOwner {
    HandleBeforeWith,
    BindBeforeEq {
        kw_idx: usize,
        in_guard: bool,
    },
    ExpectDo {
        min_expr_start: Option<usize>,
        bar_kind: BarBodyKind,
        tentative: Option<(usize, PendingRange)>,
        comma_sealed: Option<(usize, usize)>,
    },
}

impl CondScanOwner {
    #[inline]
    fn expect(min_expr_start: Option<usize>, bar_kind: BarBodyKind) -> Self {
        Self::ExpectDo {
            min_expr_start,
            bar_kind,
            tentative: None,
            comma_sealed: None,
        }
    }

    #[inline]
    fn is_unsatisfied(self) -> bool {
        match self {
            CondScanOwner::HandleBeforeWith | CondScanOwner::BindBeforeEq { .. } => true,
            CondScanOwner::ExpectDo { tentative, .. } => tentative.is_none(),
        }
    }

    #[inline]
    fn is_non_bar(self) -> bool {
        matches!(
            self,
            CondScanOwner::ExpectDo {
                bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                ..
            }
        )
    }
}

#[inline]
fn bar_body_accepts(bar_kind: BarBodyKind, is_bar: bool) -> bool {
    match bar_kind {
        BarBodyKind::Disallow => !is_bar,
        BarBodyKind::Require => is_bar,
        BarBodyKind::Optional => true,
    }
}

#[derive(Default)]
struct CondScanState {
    owners: Vec<CondScanOwner>,
    unsat_indices: Vec<usize>,
    tentative_non_bar_indices: Vec<usize>,
    handle_stack: Vec<usize>,
    non_bar_owner_count: usize,
}

impl CondScanState {
    #[inline]
    fn push_owner(&mut self, owner: CondScanOwner) {
        let idx = self.owners.len();
        if owner.is_unsatisfied() {
            self.unsat_indices.push(idx);
        } else if owner.is_non_bar() {
            self.tentative_non_bar_indices.push(idx);
        }
        if owner.is_non_bar() {
            self.non_bar_owner_count += 1;
        }
        if matches!(owner, CondScanOwner::HandleBeforeWith) {
            self.handle_stack.push(idx);
        }
        self.owners.push(owner);
    }

    #[inline]
    fn pop_owner(&mut self) -> Option<CondScanOwner> {
        let idx = self.owners.len().checked_sub(1)?;
        if self.unsat_indices.last().copied() == Some(idx) {
            self.unsat_indices.pop();
        }
        if self.tentative_non_bar_indices.last().copied() == Some(idx) {
            self.tentative_non_bar_indices.pop();
        }
        if self.handle_stack.last().copied() == Some(idx) {
            self.handle_stack.pop();
        }
        let popped = self.owners.pop()?;
        if popped.is_non_bar() {
            self.non_bar_owner_count -= 1;
        }
        Some(popped)
    }

    #[inline]
    fn truncate_owners(&mut self, new_len: usize) {
        while self.owners.len() > new_len {
            self.pop_owner();
        }
    }

    #[inline]
    fn mark_top_tentative(&mut self, blk_idx: usize, range: PendingRange) {
        let idx = self.owners.len() - 1;
        let is_nb = self.owners[idx].is_non_bar();
        if let CondScanOwner::ExpectDo {
            ref mut tentative, ..
        } = self.owners[idx]
        {
            *tentative = Some((blk_idx, range));
        }
        if self.unsat_indices.last().copied() == Some(idx) {
            self.unsat_indices.pop();
        }
        if is_nb && self.tentative_non_bar_indices.last().copied() != Some(idx) {
            self.tentative_non_bar_indices.push(idx);
        }
    }

    #[inline]
    fn no_unsat_above_handle(&self) -> bool {
        self.unsat_indices.last().copied() <= self.handle_stack.last().copied()
    }

    #[inline]
    fn truncate_above_handle(&mut self) {
        let base = self.handle_stack.last().map_or(0, |&p| p + 1);
        self.truncate_owners(base);
    }

    #[inline]
    fn on_with(&mut self) {
        if let Some(pos) = self.handle_stack.last().copied() {
            self.truncate_owners(pos + 1);
            self.handle_stack.pop();
            *self.owners.last_mut().unwrap() =
                CondScanOwner::expect(None, BarBodyKind::Require);
        } else if self.no_unsat_above_handle() {
            self.truncate_above_handle();
        }
    }

    #[inline]
    fn on_eq(&mut self, next_k: usize) {
        if matches!(self.owners.last(), Some(CondScanOwner::BindBeforeEq { .. })) {
            *self.owners.last_mut().unwrap() =
                CondScanOwner::expect(Some(next_k), BarBodyKind::Disallow);
            self.non_bar_owner_count += 1;
        } else if self.no_unsat_above_handle() {
            self.truncate_above_handle();
        }
    }

    #[inline]
    fn on_comma(&mut self, hard_comma: bool) {
        if hard_comma
            && !matches!(
                self.owners.last(),
                Some(CondScanOwner::BindBeforeEq {
                    in_guard: false,
                    ..
                })
            )
        {
            self.truncate_owners(0);
            return;
        }
        let base = self.handle_stack.last().map_or(0, |&p| p + 1);
        let unsat_top = self.unsat_indices.last().copied();
        while self.owners.len() > base {
            if matches!(
                self.owners.last(),
                Some(CondScanOwner::ExpectDo {
                    bar_kind: BarBodyKind::Optional | BarBodyKind::Disallow,
                    tentative: Some(_),
                    ..
                })
            ) {
                self.pop_owner();
            } else {
                break;
            }
        }
        if let Some(&CondScanOwner::ExpectDo {
            bar_kind: BarBodyKind::Require,
            tentative: Some((_, top_q)),
            ..
        }) = self.owners.last()
        {
            let seal = (self.owners.len() - 1, top_q.len);
            if let Some(&idx) = self.tentative_non_bar_indices.last() {
                if idx >= base && unsat_top.is_none_or(|u| idx > u) {
                    if let CondScanOwner::ExpectDo {
                        ref mut comma_sealed,
                        ..
                    } = self.owners[idx]
                    {
                        *comma_sealed = Some(match *comma_sealed {
                            Some(prev) => prev.min(seal),
                            None => seal,
                        });
                    }
                }
            }
        }
    }

    #[inline]
    fn maybe_clear_top_comma_sealed(&mut self) {
        let unsat_top = self.unsat_indices.last().copied();
        let Some(&idx) = self.tentative_non_bar_indices.last() else {
            return;
        };
        if unsat_top.is_some_and(|u| idx <= u) {
            return;
        }
        let sealed = match self.owners[idx] {
            CondScanOwner::ExpectDo { comma_sealed, .. } => comma_sealed,
            _ => None,
        };
        let Some((sealed_depth, sealed_cnt)) = sealed else {
            return;
        };
        let cleared = if self.owners.len() <= sealed_depth {
            true
        } else {
            match self.owners[sealed_depth] {
                CondScanOwner::ExpectDo {
                    bar_kind: BarBodyKind::Require,
                    tentative: Some((_, cur_q)),
                    ..
                } => cur_q.len < sealed_cnt,
                _ => true,
            }
        };
        if cleared {
            if let CondScanOwner::ExpectDo {
                ref mut comma_sealed,
                ..
            } = self.owners[idx]
            {
                *comma_sealed = None;
            }
        }
    }

    #[inline]
    fn on_boundary(&mut self) {
        if self.no_unsat_above_handle() {
            self.truncate_above_handle();
        }
    }
}

fn cond_scan_merge_top_tentative(state: &mut CondScanState, arena: &mut PendingCondArena) {
    while state.owners.len() >= 2 {
        let len = state.owners.len();
        let merge = match (state.owners[len - 2], state.owners[len - 1]) {
            (
                CondScanOwner::ExpectDo {
                    bar_kind: bk_below,
                    tentative: Some((_, q_below)),
                    comma_sealed: s_below,
                    ..
                },
                CondScanOwner::ExpectDo {
                    bar_kind: bk_top,
                    tentative: Some((b_top, q_top)),
                    comma_sealed: s_top,
                    ..
                },
            ) if bk_below == bk_top => {
                let s_new = match (s_below, s_top) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                };
                Some((b_top, arena.append(q_below, q_top), s_new))
            }
            _ => None,
        };
        if let Some((b_new, q_new, s_new)) = merge {
            state.pop_owner();
            if let Some(CondScanOwner::ExpectDo {
                tentative,
                comma_sealed,
                ..
            }) = state.owners.last_mut()
            {
                *tentative = Some((b_new, q_new));
                *comma_sealed = s_new;
            }
        } else {
            break;
        }
    }
}

/// Processes `cond` immediately followed by a `|`-led block. Returns `true`
/// when `cond` and its block were consumed together (`k += 2`), or `false`
/// when `cond` acts as a capability binder name after `handler`/`on-*`/`with`
/// so the loop advances by 1 to process the block as the handler's arms.
fn cond_scan_on_cond_bar_block(
    state: &mut CondScanState,
    arena: &mut PendingCondArena,
    flags: &mut [bool],
    block_idx: usize,
    flag_idx: usize,
) -> bool {
    if matches!(
        state.owners.last(),
        Some(CondScanOwner::ExpectDo {
            min_expr_start: Some(_),
            bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
            tentative: None,
            ..
        })
    ) {
        let range = arena.singleton(Some(flag_idx));
        state.mark_top_tentative(block_idx, range);
        cond_scan_merge_top_tentative(state, arena);
        return true;
    }
    if matches!(
        state.owners.last(),
        Some(CondScanOwner::ExpectDo {
            min_expr_start: None,
            bar_kind: BarBodyKind::Require,
            tentative: None,
            ..
        })
    ) {
        return false;
    }
    flags[flag_idx] = true;
    true
}

fn cond_scan_on_grammar_block(
    state: &mut CondScanState,
    arena: &mut PendingCondArena,
    block_idx: usize,
) {
    if matches!(
        state.owners.last(),
        Some(CondScanOwner::ExpectDo {
            min_expr_start: Some(_),
            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
            tentative: None,
            ..
        })
    ) {
        let range = arena.singleton(None);
        state.mark_top_tentative(block_idx, range);
        cond_scan_merge_top_tentative(state, arena);
    }
}

fn cond_scan_on_block(
    state: &mut CondScanState,
    arena: &mut PendingCondArena,
    flags: &mut [bool],
    mut arm_flags: Option<&mut [bool]>,
    k: usize,
    is_bar: bool,
    can_be_arms: bool,
) {
    let mut sealed_cascade = false;
    while !state.owners.is_empty() {
        let has_parent = state.owners.len() > 1;
        let should_finalize = match state.owners.last() {
            Some(&CondScanOwner::ExpectDo {
                bar_kind: BarBodyKind::Require,
                tentative: Some(_),
                ..
            }) => has_parent && !is_bar && state.non_bar_owner_count > 0,
            Some(&CondScanOwner::ExpectDo {
                bar_kind: BarBodyKind::Disallow,
                tentative: Some(_),
                comma_sealed,
                ..
            }) => {
                (has_parent && is_bar) || (!is_bar && (comma_sealed.is_some() || sealed_cascade))
            }
            Some(&CondScanOwner::ExpectDo {
                bar_kind: BarBodyKind::Optional,
                tentative: Some(_),
                comma_sealed,
                ..
            }) => !is_bar && (comma_sealed.is_some() || sealed_cascade),
            _ => false,
        };
        if !should_finalize {
            break;
        }
        if let Some(CondScanOwner::ExpectDo {
            bar_kind,
            tentative: Some((b, q)),
            comma_sealed,
            ..
        }) = state.pop_owner()
        {
            if !is_bar
                && (comma_sealed.is_some() || sealed_cascade)
                && bar_kind != BarBodyKind::Require
            {
                sealed_cascade = true;
            }
            if bar_kind == BarBodyKind::Require {
                if let Some(ref mut af) = arm_flags {
                    if !flags[b] {
                        af[b] = true;
                    }
                    arena.mark_pending_arms(q, flags, af);
                }
            }
        }
    }
    if state.owners.is_empty() {
        return;
    }
    if state.owners.len() == 1 {
        match state.owners[0] {
            CondScanOwner::ExpectDo {
                bar_kind,
                tentative: Some((b, q)),
                ..
            } => {
                let accepts = match bar_kind {
                    BarBodyKind::Require => is_bar || (k == b + 1 && can_be_arms),
                    BarBodyKind::Optional => true,
                    BarBodyKind::Disallow => !is_bar,
                };
                if accepts {
                    let (opt_flag, rest) = arena.pop_front(q);
                    if let Some(fi) = opt_flag {
                        flags[fi] = true;
                    }
                    if bar_kind == BarBodyKind::Require {
                        if let Some(ref mut af) = arm_flags {
                            af[k] = true;
                        }
                    }
                    if let Some(rq) = rest {
                        if let CondScanOwner::ExpectDo { tentative, .. } = &mut state.owners[0] {
                            *tentative = Some((k, rq));
                        }
                    } else {
                        state.pop_owner();
                    }
                }
            }
            CondScanOwner::ExpectDo {
                min_expr_start,
                bar_kind,
                tentative: None,
                ..
            } => {
                let accepts = match bar_kind {
                    BarBodyKind::Disallow => !is_bar,
                    BarBodyKind::Require => min_expr_start.is_none() || can_be_arms,
                    BarBodyKind::Optional => true,
                };
                if accepts {
                    state.pop_owner();
                    if bar_kind == BarBodyKind::Require {
                        if let Some(ref mut af) = arm_flags {
                            af[k] = true;
                        }
                    }
                }
            }
            CondScanOwner::HandleBeforeWith | CondScanOwner::BindBeforeEq { .. } => {}
        }
        return;
    }

    match state.owners.last().copied() {
        Some(CondScanOwner::ExpectDo {
            min_expr_start,
            bar_kind,
            tentative: None,
            ..
        }) => {
            let rejected = (bar_kind == BarBodyKind::Disallow && is_bar)
                || (bar_kind == BarBodyKind::Require && min_expr_start.is_some() && !can_be_arms);
            if !rejected {
                state.pop_owner();
                if bar_kind == BarBodyKind::Require {
                    if let Some(ref mut af) = arm_flags {
                        af[k] = true;
                    }
                }
            }
        }
        Some(CondScanOwner::ExpectDo {
            bar_kind,
            tentative: Some((top_b, q)),
            ..
        }) => {
            let top_accepts_unbarred =
                !is_bar && bar_kind == BarBodyKind::Require && k == top_b + 1 && can_be_arms;
            let unsat_accept = state.unsat_indices.last().copied().filter(|&a| {
                matches!(
                    state.owners[a],
                    CondScanOwner::ExpectDo {
                        min_expr_start: Some(_),
                        bar_kind: a_bk,
                        tentative: None,
                        ..
                    } if bar_body_accepts(a_bk, is_bar)
                        || (a_bk == BarBodyKind::Require && can_be_arms)
                )
            });
            if let Some(a) = unsat_accept {
                let a_bk = match state.owners[a] {
                    CondScanOwner::ExpectDo { bar_kind: bk, .. } => bk,
                    _ => bar_kind,
                };
                let highest_sealed = if !is_bar {
                    state.owners[a + 1..]
                        .iter()
                        .rposition(|f| {
                            matches!(
                                f,
                                CondScanOwner::ExpectDo {
                                    comma_sealed: Some(_),
                                    ..
                                }
                            )
                        })
                        .map(|rel| a + 1 + rel)
                } else {
                    None
                };
                let mut merged_q: Option<PendingRange> = None;
                for (rel, frame) in state.owners[a + 1..].iter().enumerate() {
                    let idx = a + 1 + rel;
                    if let CondScanOwner::ExpectDo {
                        bar_kind: f_bk,
                        tentative: Some((fb, fq)),
                        ..
                    } = *frame
                    {
                        if f_bk == BarBodyKind::Require {
                            let accepts_f = is_bar || (k == fb + 1 && can_be_arms);
                            if accepts_f {
                                merged_q = Some(match merged_q {
                                    Some(acc) => arena.append(acc, fq),
                                    None => fq,
                                });
                            } else if let Some(ref mut af) = arm_flags {
                                if !flags[fb] {
                                    af[fb] = true;
                                }
                                arena.mark_pending_arms(fq, flags, af);
                            }
                        } else if !(!is_bar && highest_sealed.is_some_and(|hs| idx <= hs))
                            && bar_body_accepts(f_bk, is_bar)
                        {
                            merged_q = Some(match merged_q {
                                Some(acc) => arena.append(acc, fq),
                                None => fq,
                            });
                        }
                    }
                }
                state.truncate_owners(a + 1);
                let final_q = merged_q.unwrap_or_else(|| arena.singleton(None));
                state.mark_top_tentative(k, final_q);
                if bar_kind == BarBodyKind::Require || a_bk == BarBodyKind::Require {
                    if let Some(ref mut af) = arm_flags {
                        af[k] = true;
                    }
                }
                cond_scan_merge_top_tentative(state, arena);
            } else {
                let below_bk = match state.owners[state.owners.len() - 2] {
                    CondScanOwner::ExpectDo {
                        bar_kind: b_bk,
                        tentative: Some(_),
                        ..
                    } if bar_body_accepts(b_bk, is_bar) => Some(b_bk),
                    _ => None,
                };
                if let Some(b_bk) = below_bk {
                    state.pop_owner();
                    if bar_kind == BarBodyKind::Require || b_bk == BarBodyKind::Require {
                        if let Some(ref mut af) = arm_flags {
                            af[k] = true;
                        }
                    }
                    if let Some(CondScanOwner::ExpectDo {
                        tentative: Some((ref mut bb, ref mut bq)),
                        ..
                    }) = state.owners.last_mut()
                    {
                        let combined = arena.append(*bq, q);
                        let (opt_flag, rest) = arena.pop_front(combined);
                        if let Some(fi) = opt_flag {
                            flags[fi] = true;
                        }
                        if let Some(rq) = rest {
                            *bb = k;
                            *bq = rq;
                        } else {
                            state.pop_owner();
                        }
                    }
                    cond_scan_merge_top_tentative(state, arena);
                    if is_bar && bar_kind == BarBodyKind::Require {
                        state.maybe_clear_top_comma_sealed();
                    }
                } else if bar_body_accepts(bar_kind, is_bar) || top_accepts_unbarred {
                    let (opt_flag, rest) = arena.pop_front(q);
                    if let Some(fi) = opt_flag {
                        flags[fi] = true;
                    }
                    if bar_kind == BarBodyKind::Require {
                        if let Some(ref mut af) = arm_flags {
                            af[k] = true;
                        }
                    }
                    if let Some(rq) = rest {
                        if let Some(CondScanOwner::ExpectDo { tentative, .. }) =
                            state.owners.last_mut()
                        {
                            *tentative = Some((k, rq));
                        }
                    } else {
                        state.pop_owner();
                    }
                    if is_bar && bar_kind == BarBodyKind::Require {
                        state.maybe_clear_top_comma_sealed();
                    }
                }
            }
        }
        _ => {}
    }
}

#[inline]
fn mark_tentative_require_arms(
    owners: &[CondScanOwner],
    arena: &PendingCondArena,
    cond_flags: &[bool],
    arm_flags: &mut [bool],
) {
    for owner in owners {
        if let CondScanOwner::ExpectDo {
            bar_kind: BarBodyKind::Require,
            tentative: Some((b, q)),
            ..
        } = *owner
        {
            if !cond_flags[b] {
                arm_flags[b] = true;
            }
            arena.mark_pending_arms(q, cond_flags, arm_flags);
        }
    }
}

/// Single-pass O(N) owner-stack resolver identifying indices `block_idx` in
/// `seq` where `seq[block_idx]` is a `cond do | ... end` block (first vec) or
/// a `match` / `handle` / `restart` / `handler` / `on-*` arm block (second vec),
/// mirroring `parse::control::find_owner_block`.
fn raw_find_cond_and_arm_blocks(seq: &[RawTree]) -> (Vec<bool>, Vec<bool>) {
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
    let mut flags = vec![false; seq.len()];
    let mut arm_flags = vec![false; seq.len()];
    let mut arena = PendingCondArena::new();
    let mut state = CondScanState::default();

    let mut k = 0usize;
    while k < seq.len() {
        let prev_is_dot = k > 0 && matches!(&seq[k - 1].kind, RawKind::Op(op, _) if op == ".");
        let next_is_field_op = matches!(
            seq.get(k + 1).map(|t| &t.kind),
            Some(RawKind::Op(op, _)) if op == "=" || op == "::"
        );
        match &seq[k].kind {
            RawKind::Block(lines) => {
                let is_top_expr_block = match state.owners.last() {
                    Some(CondScanOwner::ExpectDo { min_expr_start, .. }) => {
                        *min_expr_start == Some(k)
                            || (min_expr_start.is_some()
                                && k > 0
                                && is_raw_block_prefix_tok(&seq[k - 1].kind))
                    }
                    _ => false,
                };
                if is_top_expr_block {
                    k += 1;
                    continue;
                }
                let is_bar = raw_block_starts_with_bar(lines);
                let can_be_arms = if is_bar {
                    true
                } else {
                    raw_block_can_be_match_arms(lines)
                };
                cond_scan_on_block(
                    &mut state,
                    &mut arena,
                    &mut flags,
                    Some(&mut arm_flags),
                    k,
                    is_bar,
                    can_be_arms,
                );
            }
            RawKind::Op(op, _) if op == "=" => {
                if !matches!(state.owners.last(), Some(CondScanOwner::BindBeforeEq { .. }))
                    && state.no_unsat_above_handle()
                {
                    let base = state.handle_stack.last().map_or(0, |&p| p + 1);
                    mark_tentative_require_arms(&state.owners[base..], &arena, &flags, &mut arm_flags);
                }
                state.on_eq(k + 1);
            }
            RawKind::Op(op, _) if op == "->" => {
                if matches!(state.owners.last(), Some(CondScanOwner::BindBeforeEq { .. })) {
                    state.pop_owner();
                }
            }
            RawKind::Op(op, _) if op == "," => {
                state.on_comma(false);
            }
            RawKind::Iden { name, .. } if !prev_is_dot && !next_is_field_op => match name.as_str() {
                "else" => {
                    if state.no_unsat_above_handle() {
                        let base = state.handle_stack.last().map_or(0, |&p| p + 1);
                        mark_tentative_require_arms(
                            &state.owners[base..],
                            &arena,
                            &flags,
                            &mut arm_flags,
                        );
                    }
                    state.on_boundary();
                }
                "handle" | "restart" => {
                    state.push_owner(CondScanOwner::HandleBeforeWith);
                }
                "with" => {
                    state.on_with();
                }
                "if-let" | "when-match" => {
                    let next_disqualifies = matches!(
                        seq.get(k + 1).map(|t| &t.kind),
                        Some(RawKind::Op(op, _)) if op == "," || op == "->"
                    );
                    if !next_disqualifies {
                        state.push_owner(CondScanOwner::BindBeforeEq {
                            kw_idx: k,
                            in_guard: false,
                        });
                    }
                }
                "if" => {
                    if let Some(CondScanOwner::BindBeforeEq {
                        kw_idx,
                        ref mut in_guard,
                    }) = state.owners.last_mut()
                    {
                        if k > *kw_idx + 1 {
                            *in_guard = true;
                        }
                    } else {
                        state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Disallow));
                    }
                }
                "where" => {
                    if let Some(CondScanOwner::BindBeforeEq {
                        kw_idx,
                        ref mut in_guard,
                    }) = state.owners.last_mut()
                    {
                        if k > *kw_idx + 1 {
                            *in_guard = true;
                        }
                    }
                }
                "match" => {
                    state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Require));
                }
                "when-pipe" | "some-pipe" => {
                    state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Optional));
                }
                "cond" => {
                    if let Some(RawKind::Block(lines)) = seq.get(k + 1).map(|t| &t.kind) {
                        if raw_block_starts_with_bar(lines)
                            && cond_scan_on_cond_bar_block(
                                &mut state,
                                &mut arena,
                                &mut flags,
                                k + 1,
                                k + 1,
                            )
                        {
                            k += 2;
                            continue;
                        }
                    }
                }
                "grammar" => {
                    let gb = if matches!(seq.get(k + 1).map(|t| &t.kind), Some(RawKind::Block(_))) {
                        Some(k + 1)
                    } else if matches!(
                        seq.get(k + 1).map(|t| &t.kind),
                        Some(RawKind::Label { .. } | RawKind::Iden { .. })
                    ) && matches!(seq.get(k + 2).map(|t| &t.kind), Some(RawKind::Block(_)))
                    {
                        Some(k + 2)
                    } else {
                        None
                    };
                    if let Some(gb) = gb {
                        if matches!(
                            &seq[gb].kind,
                            RawKind::Block(lines) if raw_block_is_eligible_grammar_body(lines)
                        ) {
                            cond_scan_on_grammar_block(&mut state, &mut arena, gb);
                            k = gb + 1;
                            continue;
                        }
                    }
                }
                "actions" => {
                    let has_hdr = matches!(
                        seq.get(k + 1).map(|t| &t.kind),
                        Some(RawKind::Label { .. } | RawKind::Iden { .. })
                    ) && matches!(
                        seq.get(k + 2).map(|t| &t.kind),
                        Some(RawKind::Iden { name, .. }) if name == "for"
                    );
                    if has_hdr {
                        state.push_owner(CondScanOwner::expect(None, BarBodyKind::Disallow));
                    }
                }
                "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                    state.push_owner(CondScanOwner::expect(None, BarBodyKind::Require));
                }
                "module" => {
                    state.push_owner(CondScanOwner::expect(None, BarBodyKind::Disallow));
                }
                _ => {}
            },
            _ => {}
        }
        k += 1;
    }
    mark_tentative_require_arms(&state.owners, &arena, &flags, &mut arm_flags);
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

    let (cond_flags, arm_flags) = raw_find_cond_and_arm_blocks(seq);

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

fn scan_lambda_pat_ranges(
    seq: &[RawTree],
    start: usize,
    end: usize,
    initial_seg_start: Option<usize>,
    allow_comma_before_first_arrow: bool,
    allow_guard: bool,
    ranges: &mut Vec<(usize, usize)>,
) {
    let last_arrow = if allow_guard {
        seq[start..end]
            .iter()
            .rposition(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "->"))
            .map(|rel| start + rel)
    } else {
        None
    };
    let mut seg_start = initial_seg_start;
    let mut guard_pat: Option<(usize, usize)> = None;
    let mut seen_arrow = false;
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
                if allow_comma_before_first_arrow || seen_arrow {
                    seg_start = Some(k + 1);
                    if allow_guard && seen_arrow && last_arrow.is_some_and(|la| la > k) {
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
                    && (seg_start == Some(k) || !allow_guard || seen_arrow)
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
                    && allow_guard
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
    let mut ranges = Vec::new();

    if let Some(eq) = find_op(&seq[..first_cb_kw], "=") {
        if eq > 0 {
            ranges.push((0, eq));
        }
        let rhs_start = eq + 1;
        scan_lambda_pat_ranges(
            seq,
            rhs_start,
            first_cb_kw,
            Some(rhs_start),
            true,
            false,
            &mut ranges,
        );
    } else if find_op(&seq[..first_cb_kw], "->").is_some() {
        scan_lambda_pat_ranges(
            seq,
            0,
            first_cb_kw,
            Some(0),
            !at_block_line,
            allow_unbarred_arm,
            &mut ranges,
        );
    } else if allow_unbarred_arm {
        if let Some(&(_, _, last_eq)) = cond_binds.last() {
            // Unbarred match arm with a conditional-bind guard:
            // `pat if|where <... if-let pat2 = expr do ... end> -> body`.
            if let Some(guard_pos) = seq[..first_cb_kw].iter().position(|tok| {
                matches!(
                    &tok.kind,
                    RawKind::Iden { name, .. } if matches!(name.as_str(), "if" | "where")
                )
            }) {
                if guard_pos > 0 && find_op(&seq[last_eq + 1..], "->").is_some() {
                    ranges.push((0, guard_pos));
                }
            }
        }
    }

    for (cb_idx, &(kw_idx, pat_end, eq_idx)) in cond_binds.iter().enumerate() {
        if pat_end > kw_idx + 1 {
            ranges.push((kw_idx + 1, pat_end));
        }
        let next_cb_kw = cond_binds
            .get(cb_idx + 1)
            .map_or(seq.len(), |&(next_kw, _, _)| next_kw);
        let rhs_start = eq_idx + 1;
        let rhs_end = seq[rhs_start..next_cb_kw]
            .iter()
            .position(|t| matches!(t.kind, RawKind::Block(_)))
            .map_or(next_cb_kw, |rel| rhs_start + rel);
        scan_lambda_pat_ranges(
            seq,
            rhs_start,
            rhs_end,
            Some(rhs_start),
            true,
            false,
            &mut ranges,
        );
        scan_lambda_pat_ranges(seq, rhs_end, next_cb_kw, None, true, false, &mut ranges);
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
                if let Some(tok) = toks.get(1) {
                    if matches!(toks.get(2).map(|t| &t.item), Some(TokenTree::Iden(f)) if f == "for")
                    {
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

/// Hygienically renames a `{ ... }` brace group (nominal record literal/update/pattern
/// `Name { field = val, punned }`, record update `{ base | field = val, punned }`,
/// record type `{ field :: Type }`, or persistent map `{ :k v }`): explicit record
/// field names before `=` or `::` are preserved verbatim, while bare punned
/// macro-origin identifiers expand into `name = name#mN` (for local binders) or
/// `name = mod.name` (for qualified module helpers).
fn apply_hygiene_brace(
    lines: Vec<Spanned<Vec<RawTree>>>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
    qualify: Option<(&[String], &HashSet<String>, &HashSet<String>)>,
) -> Vec<Spanned<Vec<Spanned<TokenTree>>>> {
    lines
        .into_iter()
        .map(|line| {
            let lspan = line.span;
            let mut out = Vec::with_capacity(line.item.len());
            let ranges = split_raw_hard_comma_ranges(&line.item, true);
            let mut slots: Vec<Option<RawTree>> = line.item.into_iter().map(Some).collect();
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

            for mut entry in entries {
                if entry.len() == 1 && matches!(&entry[0].kind, RawKind::Op(op, _) if op == ",") {
                    out.push(Spanned::new(
                        TokenTree::Op(",".to_string(), OpSpacing::Postfix),
                        entry[0].span.clone(),
                    ));
                    continue;
                }
                let is_direct_field = entry.len() >= 3
                    && matches!(entry[0].kind, RawKind::Iden { .. } | RawKind::Label { .. })
                    && matches!(&entry[1].kind, RawKind::Op(op, _) if op == "=" || op == "::");
                if !is_direct_field {
                    if let Some(pipe_idx) = entry
                        .iter()
                        .position(|t| matches!(&t.kind, RawKind::Op(op, _) if op == "|"))
                    {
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
        raw_find_cond_and_arm_blocks(&seq)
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

/// Rejects block statements mistakenly written inside `quote { ... }` with a
/// direct hint to use `quote do ... end`, while allowing valid map literals
/// (`quote { :a 1, $k $v }`), record field entries (`quote { host = $h }`),
/// record type braces (`quote { host :: String }`), and line splices (`..$xs`).
fn validate_quote_brace(lines: &[&Spanned<TokenTrees>], span: &Span) -> Result<(), Syntax> {
    const HINT: &str = "Use `quote do ... end` to quote code blocks or expressions; `quote { ... }` quotes a map or record `{ ... }` brace literal";
    let mut saw_eq_binding_line = false;
    let mut saw_non_field_line = false;

    for line in lines {
        let toks = &line.item;
        if toks.is_empty() {
            continue;
        }
        if extract_line_splice(toks)?.is_some() {
            continue;
        }
        // Statement-leading keywords never begin a valid `{ ... }` map or record literal.
        if let TokenTree::Iden(kw) = &toks[0].item {
            if matches!(
                kw.as_str(),
                "mut"
                    | "if"
                    | "match"
                    | "handle"
                    | "handler"
                    | "restart"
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

        // Split on top-level `,` to inspect individual entries.
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        let mut start = 0usize;
        for (idx, t) in toks.iter().enumerate() {
            if matches!(&t.item, TokenTree::Op(op, _) if op == ",") {
                if idx > start {
                    entries.push(&toks[start..idx]);
                }
                start = idx + 1;
            }
        }
        if start < toks.len() {
            entries.push(&toks[start..]);
        }

        for entry in entries {
            if entry.is_empty() {
                continue;
            }
            let is_spread = matches!(&entry[0].item, TokenTree::Op(op, _) if op == ".." || op == "..$");
            let is_record_field = entry.len() >= 3
                && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=" || op == "::");
            let is_pun = entry.len() == 1 && matches!(entry[0].item, TokenTree::Iden(_));
            let starts_with_lit_key = matches!(
                entry[0].item,
                TokenTree::Lit(Lit::Keyword(_) | Lit::String(_) | Lit::Integer(_) | Lit::Boolean(_))
            );

            if is_record_field {
                if matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=") {
                    saw_eq_binding_line = true;
                }
                continue;
            }
            if is_spread || is_pun {
                continue;
            }
            if let Some(pipe_idx) = entry
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
            {
                let field_part = &entry[pipe_idx + 1..];
                let fp_is_field = field_part.len() >= 3
                    && matches!(field_part[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                    && matches!(&field_part[1].item, TokenTree::Op(op, _) if op == "=" || op == "::");
                let fp_is_pun =
                    field_part.len() == 1 && matches!(field_part[0].item, TokenTree::Iden(_));
                if field_part.is_empty() || fp_is_field || fp_is_pun {
                    if fp_is_field
                        && matches!(&field_part[1].item, TokenTree::Op(op, _) if op == "=")
                    {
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

type BlockEndCache = HashMap<(usize, usize, bool, bool, bool, bool), Option<usize>>;

const IE_NO_SPECIAL: u8 = 1 << 0;
const IE_ALLOW_HANDLE: u8 = 1 << 1;
const IE_TOP_BIND: u8 = 1 << 2;
const IE_TOP_BIND_HANDLE: u8 = 1 << 3;
const IE_POP1_NO_SPECIAL: u8 = 1 << 4;
const IE_POP1_ALLOW_HANDLE: u8 = 1 << 5;
const IE_POP1_TOP_BIND: u8 = 1 << 6;
const IE_POP1_TOP_BIND_HANDLE: u8 = 1 << 7;

#[derive(Default)]
struct BlockTermCaches {
    block_end_cache: BlockEndCache,
    grammar_eligible_cache: HashMap<(u64, usize), bool>,
    last_block_cache: HashMap<usize, Option<usize>>,
    handle_with_end: HashMap<usize, (usize, Option<usize>, Option<usize>)>,
    bind_eq_end: HashMap<usize, (usize, Option<usize>, Option<usize>)>,
    clean_none_cache: HashSet<(usize, usize, u8)>,
    single_req_none_cache: HashSet<(usize, usize, u8)>,
    inner_eof_cache: HashMap<(usize, usize, bool), u8>,
}

#[derive(Clone, Copy)]
struct InnerEofQuery {
    req_bit: u8,
    pop1_req_bit: u8,
    top_is_req_none: bool,
}

#[derive(Clone, Copy)]
struct InnerEofCheckpoint {
    key: usize,
    depth: usize,
    top_is_req_none: bool,
    min_block_depth: usize,
    min_eq_depth: usize,
    min_if_depth: usize,
    saw_with: bool,
}

struct InnerEofTracker {
    checkpoints: Vec<InnerEofCheckpoint>,
    pop1_checkpoints: Vec<InnerEofCheckpoint>,
    min_touched_depth: usize,
    pending_min_block_depth: usize,
    pending_min_eq_depth: usize,
    pending_min_if_depth: usize,
    pending_saw_with: bool,
}

impl Default for InnerEofTracker {
    #[inline]
    fn default() -> Self {
        Self {
            checkpoints: Vec::new(),
            pop1_checkpoints: Vec::new(),
            min_touched_depth: usize::MAX,
            pending_min_block_depth: usize::MAX,
            pending_min_eq_depth: usize::MAX,
            pending_min_if_depth: usize::MAX,
            pending_saw_with: false,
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
        let mut eq_d = core::mem::replace(&mut self.pending_min_eq_depth, usize::MAX);
        let mut if_d = core::mem::replace(&mut self.pending_min_if_depth, usize::MAX);
        let mut saw_w = core::mem::replace(&mut self.pending_saw_with, false);

        let (mut p_blk, mut p_eq, mut p_if, mut p_with) = (blk_d, eq_d, if_d, saw_w);
        while self
            .pop1_checkpoints
            .last()
            .is_some_and(|cp| cp.depth > stable)
        {
            let popped = self.pop1_checkpoints.pop().unwrap();
            p_blk = p_blk.min(popped.min_block_depth);
            p_eq = p_eq.min(popped.min_eq_depth);
            p_if = p_if.min(popped.min_if_depth);
            p_with |= popped.saw_with;
        }
        if let Some(top) = self.pop1_checkpoints.last_mut() {
            top.min_block_depth = top.min_block_depth.min(p_blk);
            top.min_eq_depth = top.min_eq_depth.min(p_eq);
            top.min_if_depth = top.min_if_depth.min(p_if);
            top.saw_with |= p_with;
        }

        let mut promoted: Vec<InnerEofCheckpoint> = Vec::new();
        while self.checkpoints.last().is_some_and(|cp| cp.depth > stable) {
            let popped = self.checkpoints.pop().unwrap();
            if popped.top_is_req_none && popped.depth >= 2 && popped.depth == stable + 1 {
                let mut pcp = popped;
                pcp.depth = stable;
                pcp.min_block_depth = pcp.min_block_depth.min(blk_d);
                pcp.min_eq_depth = pcp.min_eq_depth.min(eq_d);
                pcp.min_if_depth = pcp.min_if_depth.min(if_d);
                pcp.saw_with |= saw_w;
                promoted.push(pcp);
            }
            blk_d = blk_d.min(popped.min_block_depth);
            eq_d = eq_d.min(popped.min_eq_depth);
            if_d = if_d.min(popped.min_if_depth);
            saw_w |= popped.saw_with;
        }
        if let Some(top) = self.checkpoints.last_mut() {
            top.min_block_depth = top.min_block_depth.min(blk_d);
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
        cache: &HashMap<(usize, usize, bool), u8>,
        slice_len: usize,
        key: usize,
        has_cond_blocks: bool,
        depth: usize,
        query: InnerEofQuery,
    ) -> bool {
        self.sync();
        if let Some(&mask) = cache.get(&(slice_len, key, has_cond_blocks)) {
            if (mask & query.req_bit) != 0 {
                if (mask & IE_ALLOW_HANDLE) == 0 {
                    self.mark_with();
                }
                if (mask & IE_TOP_BIND) == 0 {
                    self.mark_eq_at(depth);
                    self.mark_if_at(depth);
                }
                return true;
            }
            if query.pop1_req_bit != 0 && (mask & query.pop1_req_bit) != 0 {
                self.touch(depth - 1);
                self.mark_block_at(depth);
                if (mask & IE_POP1_ALLOW_HANDLE) == 0 {
                    self.mark_with();
                }
                if (mask & IE_POP1_TOP_BIND) == 0 {
                    self.mark_eq_at(depth - 1);
                    self.mark_if_at(depth - 1);
                }
                return true;
            }
        }
        if self.checkpoints.last().is_none_or(|cp| cp.key != key) {
            self.checkpoints.push(InnerEofCheckpoint {
                key,
                depth,
                top_is_req_none: query.top_is_req_none,
                min_block_depth: usize::MAX,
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
        cache: &mut HashMap<(usize, usize, bool), u8>,
        slice_len: usize,
        has_cond_blocks: bool,
    ) {
        self.sync();
        let mut acc_blk = usize::MAX;
        let mut acc_eq = usize::MAX;
        let mut acc_if = usize::MAX;
        let mut acc_with = false;
        for cp in self.checkpoints.drain(..).rev() {
            acc_blk = acc_blk.min(cp.min_block_depth);
            acc_eq = acc_eq.min(cp.min_eq_depth);
            acc_if = acc_if.min(cp.min_if_depth);
            acc_with |= cp.saw_with;
            if acc_blk > cp.depth {
                let mut bits = IE_NO_SPECIAL;
                if !acc_with {
                    bits |= IE_ALLOW_HANDLE;
                }
                if acc_eq > cp.depth && acc_if > cp.depth {
                    bits |= IE_TOP_BIND;
                    if !acc_with {
                        bits |= IE_TOP_BIND_HANDLE;
                    }
                }
                *cache.entry((slice_len, cp.key, has_cond_blocks)).or_insert(0) |= bits;
            }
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
                let mut bits = IE_POP1_NO_SPECIAL;
                if !p_with {
                    bits |= IE_POP1_ALLOW_HANDLE;
                }
                if p_eq > cp.depth && p_if > cp.depth {
                    bits |= IE_POP1_TOP_BIND;
                    if !p_with {
                        bits |= IE_POP1_TOP_BIND_HANDLE;
                    }
                }
                *cache.entry((slice_len, cp.key, has_cond_blocks)).or_insert(0) |= bits;
            }
        }
    }
}

impl BlockTermCaches {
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
        comma_sealed: Option<(usize, usize)>,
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
    let TokenTree::Block(lines) = tree else {
        return false;
    };
    let mut has_non_empty = false;
    for line in lines {
        if line.item.is_empty() {
            continue;
        }
        has_non_empty = true;
        if matches!(&line.item[0].item, TokenTree::Op(op, _) if op == "|") {
            return true;
        }
        let mut has_arrow = false;
        for (idx, tok) in line.item.iter().enumerate() {
            match &tok.item {
                TokenTree::Op(op, _) if op == "->" => has_arrow = true,
                TokenTree::Iden(kw)
                    if kw == "else"
                        && !(idx > 0
                            && matches!(&line.item[idx - 1].item, TokenTree::Op(op, _) if op == ".")) =>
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

/// Single-pass O(N) owner-stack resolver identifying indices `i` in `tokens`
/// where `tokens[i]` is a contextual `cond` keyword whose immediately following
/// `|`-led `TokenTree::Block` belongs to `cond do ... end` rather than acting
/// as the arms block of an enclosing `match` scrutinee (`match cond do | ... end`).
fn find_cond_block_indices(tokens: &[Spanned<TokenTree>], ctx: InlineExpandCtx) -> Vec<bool> {
    if !tokens
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Iden(s) if s == "cond"))
    {
        return Vec::new();
    }
    let mut flags = vec![false; tokens.len()];
    let mut arena = PendingCondArena::new();
    let mut state = CondScanState::default();

    let mut k = 0usize;
    while k < tokens.len() {
        let prev_is_dot = k > 0 && matches!(&tokens[k - 1].item, TokenTree::Op(op, _) if op == ".");
        let next_is_field_op = matches!(
            tokens.get(k + 1).map(|t| &t.item),
            Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
        );
        match &tokens[k].item {
            TokenTree::Block(_) => {
                let is_top_expr_block = match state.owners.last() {
                    Some(CondScanOwner::ExpectDo { min_expr_start, .. }) => {
                        *min_expr_start == Some(k)
                            || (min_expr_start.is_some()
                                && k > 0
                                && is_block_prefix_tok(&tokens[k - 1].item))
                    }
                    _ => false,
                };
                if is_top_expr_block {
                    k += 1;
                    continue;
                }
                let is_bar = macro_block_starts_with_bar(&tokens[k].item);
                let can_be_arms = if is_bar {
                    true
                } else {
                    macro_block_can_be_match_arms(&tokens[k].item)
                };
                cond_scan_on_block(&mut state, &mut arena, &mut flags, None, k, is_bar, can_be_arms);
            }
            TokenTree::Op(op, _) if op == "=" => {
                state.on_eq(k + 1);
            }
            TokenTree::Op(op, _) if op == "->" => {
                if matches!(state.owners.last(), Some(CondScanOwner::BindBeforeEq { .. })) {
                    state.pop_owner();
                }
            }
            TokenTree::Op(op, _) if op == "," => {
                state.on_comma(ctx.hard_comma);
            }
            TokenTree::Iden(s) if !prev_is_dot && !next_is_field_op => match s.as_str() {
                "else" => {
                    state.on_boundary();
                }
                "handle" | "restart" => {
                    state.push_owner(CondScanOwner::HandleBeforeWith);
                }
                "with" => {
                    state.on_with();
                }
                "if-let" | "when-match" => {
                    let next_disqualifies = matches!(
                        tokens.get(k + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if op == "," || op == "->"
                    );
                    if !next_disqualifies
                        && (!ctx.hard_comma || prev_allows_cond_bind_tt(&tokens[..k], ctx))
                    {
                        state.push_owner(CondScanOwner::BindBeforeEq {
                            kw_idx: k,
                            in_guard: false,
                        });
                    }
                }
                "if" => {
                    if let Some(CondScanOwner::BindBeforeEq {
                        kw_idx,
                        ref mut in_guard,
                    }) = state.owners.last_mut()
                    {
                        if k > *kw_idx + 1 {
                            *in_guard = true;
                        }
                    } else {
                        state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Disallow));
                    }
                }
                "where" => {
                    if let Some(CondScanOwner::BindBeforeEq {
                        kw_idx,
                        ref mut in_guard,
                    }) = state.owners.last_mut()
                    {
                        if k > *kw_idx + 1 {
                            *in_guard = true;
                        }
                    }
                }
                "match" => {
                    state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Require));
                }
                "when-pipe" | "some-pipe" => {
                    state.push_owner(CondScanOwner::expect(Some(k + 1), BarBodyKind::Optional));
                }
                "cond" => {
                    if tokens
                        .get(k + 1)
                        .is_some_and(|t| macro_block_starts_with_bar(&t.item))
                        && cond_scan_on_cond_bar_block(
                            &mut state,
                            &mut arena,
                            &mut flags,
                            k + 1,
                            k,
                        )
                    {
                        k += 2;
                        continue;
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
                    ) && matches!(
                        tokens.get(k + 2).map(|t| &t.item),
                        Some(TokenTree::Block(_))
                    ) {
                        Some(k + 2)
                    } else {
                        None
                    };
                    if let Some(gb) = gb {
                        if macro_block_is_eligible_grammar_body(&tokens[gb].item) {
                            cond_scan_on_grammar_block(&mut state, &mut arena, gb);
                            k = gb + 1;
                            continue;
                        }
                    }
                }
                "actions" => {
                    let has_hdr = matches!(
                        tokens.get(k + 1).map(|t| &t.item),
                        Some(TokenTree::Label(_) | TokenTree::Iden(_))
                    ) && matches!(
                        tokens.get(k + 2).map(|t| &t.item),
                        Some(TokenTree::Iden(w)) if w == "for"
                    );
                    if has_hdr {
                        state.push_owner(CondScanOwner::expect(None, BarBodyKind::Disallow));
                    }
                }
                "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                    state.push_owner(CondScanOwner::expect(None, BarBodyKind::Require));
                }
                "module" => {
                    state.push_owner(CondScanOwner::expect(None, BarBodyKind::Disallow));
                }
                _ => {}
            },
            _ => {}
        }
        k += 1;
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
    reserve_outer_block: bool,
    cond_blocks: Option<&'a [bool]>,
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
}

fn propagate_block_end_cache(
    caches: Option<&mut BlockTermCaches>,
    key: (usize, usize, bool, bool, bool, bool),
    opts: BlockTermOpts<'_>,
    result: Option<usize>,
    inner: &[MacroInnerOwner],
    prop: TentativeCacheProp,
    eof_stop_info: Option<EofStopInfo>,
) {
    let Some(caches) = caches else {
        return;
    };
    let cache = &mut caches.block_end_cache;
    let slice_len = key.0;
    cache.insert(key, result);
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
    if prop != TentativeCacheProp::None || is_eof {
        for owner in inner {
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
                    tentative: Some((t, _)),
                    tentative_origin,
                    had_stop_before_tent,
                    ..
                } => Some((s, false, t, tentative_origin, had_stop_before_tent)),
                MacroInnerOwner::ExpectDo {
                    bind_start: Some(bs),
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some((t, _)),
                    tentative_origin,
                    had_stop_before_tent,
                    ..
                } => Some((bs, true, t, tentative_origin, had_stop_before_tent)),
                _ => None,
            };
            let Some((entry_start, starts_before_eq, t, origin, had_stop_before_tent)) = entry
            else {
                continue;
            };
            if (opts.stop_at_comma || opts.stop_at_else) && had_stop_before_tent {
                continue;
            }
            let stop_after_entry = is_eof && last_tent_stop.is_some_and(|d| d >= entry_start);
            let safe_past_stop = !stop_after_entry
                || (last_tent_stop.is_some_and(|d| t < d)
                    && !has_block_after_stop
                    && ((!opts.stop_at_comma && !opts.stop_at_else) || !had_stop_before_tent));
            let safe_grammar_reserved_none = is_eof
                && opts.reserve_outer_block
                && !opts.stop_at_else
                && origin == TentativeOrigin::Grammar
                && !had_stop_before_tent
                && last_tent_stop.is_some_and(|d| t < d);
            if !safe_past_stop && !safe_grammar_reserved_none {
                continue;
            }
            if safe_past_stop
                && (prop == TentativeCacheProp::All || (is_eof && prop == TentativeCacheProp::None))
            {
                cache.insert(
                    (
                        slice_len,
                        entry_start,
                        starts_before_eq,
                        opts.stop_at_comma,
                        opts.stop_at_else,
                        false,
                    ),
                    Some(t + 1),
                );
            }
            if opts.reserve_outer_block {
                match origin {
                    TentativeOrigin::Cond | TentativeOrigin::UpgradedFirst if safe_past_stop => {
                        cache.insert(
                            (
                                slice_len,
                                entry_start,
                                starts_before_eq,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                true,
                            ),
                            Some(t + 1),
                        );
                    }
                    TentativeOrigin::Grammar
                        if (safe_past_stop && (!stop_after_entry || !opts.stop_at_else))
                            || safe_grammar_reserved_none =>
                    {
                        cache.insert(
                            (
                                slice_len,
                                entry_start,
                                starts_before_eq,
                                opts.stop_at_comma,
                                opts.stop_at_else,
                                true,
                            ),
                            None,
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
    if result.is_none() && is_eof {
        for owner in inner {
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
                    cache.insert(
                        (
                            slice_len,
                            bs,
                            true,
                            opts.stop_at_comma,
                            opts.stop_at_else,
                            false,
                        ),
                        None,
                    );
                    cache.insert(
                        (
                            slice_len,
                            bs,
                            true,
                            opts.stop_at_comma,
                            opts.stop_at_else,
                            true,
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
                    cache.insert(
                        (
                            slice_len,
                            s,
                            false,
                            opts.stop_at_comma,
                            opts.stop_at_else,
                            false,
                        ),
                        None,
                    );
                    cache.insert(
                        (
                            slice_len,
                            s,
                            false,
                            opts.stop_at_comma,
                            opts.stop_at_else,
                            true,
                        ),
                        None,
                    );
                }
                _ => {}
            }
        }
    }
}

struct MacroBlockTermState {
    outer_bar: BarBodyKind,
    waiting_eq: bool,
    reserve_outer_block: bool,
    outer_tentative: Option<(usize, usize)>,
    outer_tentative_from_grammar: bool,
    outer_comma_sealed: Option<(usize, usize)>,
    confirmed_second: Option<usize>,
    inner: Vec<MacroInnerOwner>,
    unsat_inner: Vec<usize>,
    tentative_non_bar_inner: Vec<usize>,
    handle_before_with_count: usize,
    unmatched_with_count: usize,
    eof_tracker: InnerEofTracker,
}

impl MacroBlockTermState {
    #[inline]
    fn push_inner(&mut self, owner: MacroInnerOwner) {
        let idx = self.inner.len();
        if matches!(owner, MacroInnerOwner::HandleBeforeWith(_)) {
            self.handle_before_with_count += 1;
        }
        self.unsat_inner.push(idx);
        self.inner.push(owner);
    }

    #[inline]
    fn push_expect_do(
        &mut self,
        min_expr_start: Option<usize>,
        bind_start: Option<usize>,
        bar_kind: BarBodyKind,
    ) {
        self.push_inner(MacroInnerOwner::ExpectDo {
            min_expr_start,
            bind_start,
            bar_kind,
            tentative: None,
            tentative_origin: TentativeOrigin::Cond,
            had_stop_before_tent: false,
            comma_sealed: None,
        });
    }

    #[inline]
    fn pop_inner(&mut self) -> Option<MacroInnerOwner> {
        let idx = self.inner.len().checked_sub(1)?;
        self.eof_tracker.touch(idx);
        if self.unsat_inner.last().copied() == Some(idx) {
            self.unsat_inner.pop();
        }
        if self.tentative_non_bar_inner.last().copied() == Some(idx) {
            self.tentative_non_bar_inner.pop();
        }
        let popped = self.inner.pop()?;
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
    fn mark_top_inner_tentative(
        &mut self,
        blk_idx: usize,
        cnt: usize,
        origin: TentativeOrigin,
        had_stop: bool,
    ) {
        let idx = self.inner.len() - 1;
        self.eof_tracker.touch(idx);
        let is_nb = self.inner[idx].is_non_bar();
        if let MacroInnerOwner::ExpectDo {
            ref mut tentative,
            ref mut tentative_origin,
            ref mut had_stop_before_tent,
            ..
        } = self.inner[idx]
        {
            *tentative = Some((blk_idx, cnt));
            *tentative_origin = origin;
            *had_stop_before_tent |= had_stop;
        }
        if self.unsat_inner.last().copied() == Some(idx) {
            self.unsat_inner.pop();
        }
        if is_nb && self.tentative_non_bar_inner.last().copied() != Some(idx) {
            self.tentative_non_bar_inner.push(idx);
        }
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
    fn inner_eof_query(&self) -> Option<InnerEofQuery> {
        if self.unsat_inner.is_empty() {
            return None;
        }
        if matches!(
            self.inner.last(),
            Some(MacroInnerOwner::ExpectDo {
                bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
                tentative: Some(_),
                ..
            })
        ) {
            return None;
        }
        let top_bind = matches!(self.inner.last(), Some(MacroInnerOwner::BindBeforeEq { .. }));
        let has_handle = self.handle_before_with_count > 0;
        let req_bit = match (top_bind, has_handle) {
            (false, false) => IE_NO_SPECIAL,
            (false, true) => IE_ALLOW_HANDLE,
            (true, false) => IE_TOP_BIND,
            (true, true) => IE_TOP_BIND_HANDLE,
        };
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
            req_bit,
            pop1_req_bit,
            top_is_req_none,
        })
    }

    #[inline]
    fn on_comma(&mut self, can_seal_outer: bool) {
        let unsat_top = self.unsat_inner.last().copied();
        while let Some(&MacroInnerOwner::ExpectDo {
            bar_kind: BarBodyKind::Disallow | BarBodyKind::Optional,
            tentative: Some(_),
            ..
        }) = self.inner.last()
        {
            self.pop_inner();
        }
        if let Some(&MacroInnerOwner::ExpectDo {
            bar_kind: BarBodyKind::Require,
            tentative: Some((_, top_cnt)),
            ..
        }) = self.inner.last()
        {
            let seal = (self.inner.len() - 1, top_cnt);
            if let Some(&idx) = self.tentative_non_bar_inner.last() {
                if unsat_top.is_none_or(|u| idx > u) {
                    self.eof_tracker.touch(idx);
                    if let MacroInnerOwner::ExpectDo {
                        ref mut comma_sealed,
                        ..
                    } = self.inner[idx]
                    {
                        *comma_sealed = Some(match *comma_sealed {
                            Some(prev) => prev.min(seal),
                            None => seal,
                        });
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
                self.outer_comma_sealed = Some(match self.outer_comma_sealed {
                    Some(prev) => prev.min(seal),
                    None => seal,
                });
            }
        }
    }

    #[inline]
    fn maybe_clear_top_comma_sealed(&mut self) {
        let is_cleared = |inner: &[MacroInnerOwner], (sd, sc): (usize, usize)| -> bool {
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
        if let Some(&idx) = self.tentative_non_bar_inner.last() {
            if unsat_top.is_none_or(|u| idx > u) {
                let sealed = match self.inner[idx] {
                    MacroInnerOwner::ExpectDo { comma_sealed, .. } => comma_sealed,
                    _ => None,
                };
                if let Some(s) = sealed {
                    if is_cleared(&self.inner, s) {
                        self.eof_tracker.touch(idx);
                        if let MacroInnerOwner::ExpectDo {
                            ref mut comma_sealed,
                            ..
                        } = self.inner[idx]
                        {
                            *comma_sealed = None;
                        }
                    }
                }
                return;
            }
        }
        if unsat_top.is_none() {
            if let Some(s) = self.outer_comma_sealed {
                if is_cleared(&self.inner, s) {
                    self.outer_comma_sealed = None;
                }
            }
        }
    }

    #[inline]
    fn on_eq(&mut self, k: usize, expr_start: &mut usize) -> Option<usize> {
        if let Some(&MacroInnerOwner::BindBeforeEq {
            bind_start: bs,
            kw_pos,
            saved_unmatched_with,
        }) = self.inner.last()
        {
            let top = self.inner.len() - 1;
            self.eof_tracker.touch(top);
            *self.inner.last_mut().unwrap() = MacroInnerOwner::ExpectDo {
                min_expr_start: Some(k + 1),
                bind_start: Some(bs),
                bar_kind: BarBodyKind::Disallow,
                tentative: None,
                tentative_origin: TentativeOrigin::Cond,
                had_stop_before_tent: false,
                comma_sealed: None,
            };
            return (self.unmatched_with_count == saved_unmatched_with).then_some(kw_pos);
        }
        if !self.inner.is_empty() {
            self.eof_tracker.mark_eq_at(self.inner.len());
        } else if self.waiting_eq {
            self.waiting_eq = false;
            *expr_start = k + 1;
        }
        None
    }

    #[inline]
    fn on_with(&mut self) -> Option<usize> {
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
                self.truncate_inner(pos + 1);
                self.eof_tracker.touch(pos);
                *self.inner.last_mut().unwrap() = MacroInnerOwner::ExpectDo {
                    min_expr_start: None,
                    bind_start: None,
                    bar_kind: BarBodyKind::Require,
                    tentative: None,
                    tentative_origin: TentativeOrigin::Cond,
                    had_stop_before_tent: false,
                    comma_sealed: None,
                };
                self.handle_before_with_count -= 1;
                return Some(h_pos);
            }
        }
        self.unmatched_with_count += 1;
        self.eof_tracker.mark_with();
        None
    }

    /// Resolves a non-expression `TokenTree::Block` at index `k` against the active
    /// `find_block_terminated_end` owner state, implementing multi-frame tentative
    /// cascade, mixed-kind shielding, and exact `comma_sealed` finalization in O(1)
    /// amortized time. Returns `Some(res)` when the outer macro call terminates.
    fn on_block(
        &mut self,
        tok: &TokenTree,
        k: usize,
        is_bar: bool,
        last_stop_delim: Option<usize>,
    ) -> Option<Option<usize>> {
        let mut sealed_cascade = false;
        while !self.inner.is_empty() {
            let should_finalize = match self.inner.last() {
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Require,
                    tentative: Some(_),
                    ..
                }) => !is_bar,
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Disallow,
                    tentative: Some(_),
                    comma_sealed,
                    ..
                }) => is_bar || (!is_bar && (comma_sealed.is_some() || sealed_cascade)),
                Some(&MacroInnerOwner::ExpectDo {
                    bar_kind: BarBodyKind::Optional,
                    tentative: Some(_),
                    comma_sealed,
                    ..
                }) => !is_bar && (comma_sealed.is_some() || sealed_cascade),
                _ => false,
            };
            if !should_finalize {
                break;
            }
            if let Some(MacroInnerOwner::ExpectDo {
                bar_kind,
                comma_sealed,
                ..
            }) = self.pop_inner()
            {
                if !is_bar
                    && (comma_sealed.is_some() || sealed_cascade)
                    && bar_kind != BarBodyKind::Require
                {
                    sealed_cascade = true;
                }
            }
        }
        if !is_bar && self.inner.is_empty() && (self.outer_comma_sealed.is_some() || sealed_cascade)
        {
            if let Some((t, _)) = self.outer_tentative {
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

        if !self.inner.is_empty() {
            match self.inner.last().copied() {
                Some(MacroInnerOwner::ExpectDo {
                    min_expr_start,
                    bar_kind,
                    tentative: None,
                    ..
                }) => {
                    let can_be_arms = is_bar
                        || (bar_kind == BarBodyKind::Require
                            && min_expr_start.is_some()
                            && crate::compiler::parse::block_can_be_match_arms(tok));
                    let rejected = (bar_kind == BarBodyKind::Disallow && is_bar)
                        || (bar_kind == BarBodyKind::Require
                            && min_expr_start.is_some()
                            && !can_be_arms);
                    if !rejected {
                        self.pop_inner();
                    }
                }
                Some(MacroInnerOwner::ExpectDo {
                    bar_kind,
                    tentative: Some((top_t, top_cnt)),
                    had_stop_before_tent: top_had_stop,
                    ..
                }) => {
                    let can_be_arms = is_bar
                        || crate::compiler::parse::block_can_be_match_arms(tok);
                    let top_accepts_unbarred = !is_bar
                        && bar_kind == BarBodyKind::Require
                        && k == top_t + 1
                        && can_be_arms;
                    if let Some(&a) = self.unsat_inner.last() {
                        let a_accepts = matches!(
                            self.inner[a],
                            MacroInnerOwner::ExpectDo {
                                min_expr_start: Some(_),
                                bar_kind: a_bk,
                                tentative: None,
                                ..
                            } if bar_body_accepts(a_bk, is_bar)
                                || (a_bk == BarBodyKind::Require && can_be_arms)
                        );
                        if a_accepts {
                            let (pending_sum, merged_had_stop) = sum_pending_inner(
                                &self.inner[a + 1..],
                                k,
                                is_bar,
                                can_be_arms,
                            );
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
                            let parent_idx = self.inner.len() - 2;
                            let parent_accepts = parent_idx > a
                                && matches!(
                                    self.inner[parent_idx],
                                    MacroInnerOwner::ExpectDo {
                                        bar_kind: p_bk,
                                        tentative: Some(_),
                                        ..
                                    } if bar_body_accepts(p_bk, is_bar)
                                );
                            if parent_accepts {
                                self.pop_inner();
                                let top = self.inner.len() - 1;
                                self.eof_tracker.touch(top);
                                if let Some(MacroInnerOwner::ExpectDo {
                                    min_expr_start,
                                    bind_start,
                                    tentative: Some((ref mut pb, ref mut pc)),
                                    ref mut tentative_origin,
                                    ref mut had_stop_before_tent,
                                    ..
                                }) = self.inner.last_mut()
                                {
                                    let entry_s = bind_start.or(*min_expr_start);
                                    *pb = k;
                                    *pc = (*pc + top_cnt).saturating_sub(1).max(1);
                                    *tentative_origin = TentativeOrigin::UpgradedMulti;
                                    *had_stop_before_tent |= top_had_stop
                                        || entry_s.is_some_and(|s| {
                                            last_stop_delim.is_some_and(|d| d >= s)
                                        });
                                }
                                if is_bar && bar_kind == BarBodyKind::Require {
                                    self.maybe_clear_top_comma_sealed();
                                }
                            } else if bar_body_accepts(bar_kind, is_bar) || top_accepts_unbarred {
                                if top_cnt > 1 {
                                    let top = self.inner.len() - 1;
                                    self.eof_tracker.touch(top);
                                    if let Some(MacroInnerOwner::ExpectDo {
                                        min_expr_start,
                                        bind_start,
                                        tentative: ref mut t,
                                        ref mut tentative_origin,
                                        ref mut had_stop_before_tent,
                                        ..
                                    }) = self.inner.last_mut()
                                    {
                                        let entry_s = bind_start.or(*min_expr_start);
                                        *t = Some((k, top_cnt - 1));
                                        *tentative_origin = TentativeOrigin::UpgradedMulti;
                                        *had_stop_before_tent |= entry_s.is_some_and(|s| {
                                            last_stop_delim.is_some_and(|d| d >= s)
                                        });
                                    }
                                } else {
                                    self.pop_inner();
                                }
                                if is_bar && bar_kind == BarBodyKind::Require {
                                    self.maybe_clear_top_comma_sealed();
                                }
                            }
                        }
                    } else if !self.waiting_eq
                        && self.outer_tentative.is_none()
                        && bar_body_accepts(self.outer_bar, is_bar)
                    {
                        let (pending_sum, _) =
                            sum_pending_inner(&self.inner, k, is_bar, can_be_arms);
                        self.clear_inner();
                        self.outer_tentative = Some((k, pending_sum.max(1)));
                    } else if self.reserve_outer_block
                        && !is_bar
                        && self.confirmed_second.is_none()
                        && !self.waiting_eq
                        && self.outer_tentative.is_some()
                        && bar_body_accepts(self.outer_bar, is_bar)
                    {
                        let (pending_sum, _) =
                            sum_pending_inner(&self.inner, k, is_bar, can_be_arms);
                        self.clear_inner();
                        if let Some((_, ref mut oc)) = self.outer_tentative {
                            *oc += pending_sum;
                        }
                        self.confirmed_second = Some(k);
                    } else if self.inner.len() >= 2
                        && matches!(
                            self.inner[self.inner.len() - 2],
                            MacroInnerOwner::ExpectDo {
                                bar_kind: p_bk,
                                tentative: Some(_),
                                ..
                            } if bar_body_accepts(p_bk, is_bar)
                        )
                    {
                        self.pop_inner();
                        let top = self.inner.len() - 1;
                        self.eof_tracker.touch(top);
                        if let Some(MacroInnerOwner::ExpectDo {
                            min_expr_start,
                            bind_start,
                            tentative: Some((ref mut pb, ref mut pc)),
                            ref mut tentative_origin,
                            ref mut had_stop_before_tent,
                            ..
                        }) = self.inner.last_mut()
                        {
                            let entry_s = bind_start.or(*min_expr_start);
                            *pb = k;
                            *pc = (*pc + top_cnt).saturating_sub(1).max(1);
                            *tentative_origin = TentativeOrigin::UpgradedMulti;
                            *had_stop_before_tent |= top_had_stop
                                || entry_s.is_some_and(|s| {
                                    last_stop_delim.is_some_and(|d| d >= s)
                                });
                        }
                        if is_bar && bar_kind == BarBodyKind::Require {
                            self.maybe_clear_top_comma_sealed();
                        }
                    } else if self.inner.len() == 1
                        && !self.waiting_eq
                        && self.outer_tentative.is_some()
                        && bar_body_accepts(self.outer_bar, is_bar)
                    {
                        self.pop_inner();
                        if let Some((ref mut ob, ref mut oc)) = self.outer_tentative {
                            *ob = k;
                            *oc = (*oc + top_cnt).saturating_sub(1).max(1);
                        }
                        if is_bar && bar_kind == BarBodyKind::Require {
                            self.maybe_clear_top_comma_sealed();
                        }
                    } else if bar_body_accepts(bar_kind, is_bar) || top_accepts_unbarred {
                        if top_cnt > 1 {
                            let top = self.inner.len() - 1;
                            self.eof_tracker.touch(top);
                            if let Some(MacroInnerOwner::ExpectDo {
                                min_expr_start,
                                bind_start,
                                tentative: ref mut t,
                                ref mut tentative_origin,
                                ref mut had_stop_before_tent,
                                ..
                            }) = self.inner.last_mut()
                            {
                                let entry_s = bind_start.or(*min_expr_start);
                                *t = Some((k, top_cnt - 1));
                                *tentative_origin = TentativeOrigin::UpgradedMulti;
                                *had_stop_before_tent |= entry_s.is_some_and(|s| {
                                    last_stop_delim.is_some_and(|d| d >= s)
                                });
                            }
                        } else {
                            self.pop_inner();
                        }
                        if is_bar && bar_kind == BarBodyKind::Require {
                            self.maybe_clear_top_comma_sealed();
                        }
                    }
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
                && !is_bar)
        {
            return None;
        }
        if let Some((prev_t, cnt)) = self.outer_tentative {
            if self.reserve_outer_block
                && matches!(self.outer_bar, BarBodyKind::Optional | BarBodyKind::Disallow)
            {
                if !is_bar {
                    if let Some(prev_second) = self.confirmed_second {
                        if cnt > 1 {
                            self.outer_tentative = Some((prev_t, cnt - 1));
                            self.confirmed_second = Some(k);
                            return None;
                        }
                        return Some(Some(prev_second + 1));
                    }
                    self.confirmed_second = Some(k);
                    return None;
                } else if self.confirmed_second.is_some() {
                    return Some(Some(prev_t + 1));
                } else if cnt > 1 {
                    self.outer_tentative = Some((k, cnt - 1));
                    return None;
                }
            } else if cnt > 1 {
                self.outer_tentative = Some((k, cnt - 1));
                return None;
            }
        }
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
        if !self.inner.is_empty() {
            self.eof_tracker.mark_block_at(self.inner.len());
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
                min_expr_start: Some(_),
                bar_kind: BarBodyKind::Require | BarBodyKind::Optional,
                tentative: Some(_),
                ..
            })
        ) {
            return k + 2;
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
                self.outer_tentative = Some((k + 1, 1));
            }
            return k + 2;
        }
        self.push_expect_do(None, None, BarBodyKind::Require);
        k + 1
    }

    fn on_grammar_block(&mut self, gb: usize, last_tent_stop: Option<usize>) {
        if !self.inner.is_empty() {
            self.eof_tracker.mark_block_at(self.inner.len());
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
        } else if self.inner.is_empty()
            && !self.waiting_eq
            && self.outer_tentative.is_none()
            && matches!(self.outer_bar, BarBodyKind::Disallow | BarBodyKind::Optional)
        {
            self.outer_tentative = Some((gb, 1));
            self.outer_tentative_from_grammar = true;
        }
    }
}

fn sum_pending_inner(
    frames: &[MacroInnerOwner],
    k: usize,
    is_bar: bool,
    can_be_arms: bool,
) -> (usize, bool) {
    let highest_sealed = if !is_bar {
        frames.iter().rposition(|f| {
            matches!(
                f,
                MacroInnerOwner::ExpectDo {
                    comma_sealed: Some(_),
                    ..
                }
            )
        })
    } else {
        None
    };
    let mut pending_sum = 0usize;
    let mut merged_had_stop = false;
    for (idx, frame) in frames.iter().enumerate() {
        if let MacroInnerOwner::ExpectDo {
            bar_kind: f_bk,
            tentative: Some((ft, fc)),
            had_stop_before_tent: f_stop,
            ..
        } = *frame
        {
            merged_had_stop |= f_stop;
            if !is_bar
                && f_bk != BarBodyKind::Require
                && highest_sealed.is_some_and(|hs| idx <= hs)
            {
                continue;
            }
            if bar_body_accepts(f_bk, is_bar)
                || (!is_bar && f_bk == BarBodyKind::Require && k == ft + 1 && can_be_arms)
            {
                pending_sum += fc;
            }
        }
    }
    (pending_sum, merged_had_stop)
}

#[inline]
fn apply_skipped_stops(
    opts: BlockTermOpts<'_>,
    last_else_inside: Option<usize>,
    last_comma_inside: Option<usize>,
    last_else_pos: &mut Option<usize>,
    last_comma_pos: &mut Option<usize>,
    last_hard_stop_delim: &mut Option<usize>,
    last_reserved_comma: &mut Option<usize>,
) {
    if let Some(ep) = last_else_inside {
        *last_else_pos = Some(last_else_pos.map_or(ep, |p| p.max(ep)));
        if opts.stop_at_else {
            *last_hard_stop_delim = Some(last_hard_stop_delim.map_or(ep, |d| d.max(ep)));
        }
    }
    if let Some(cp) = last_comma_inside {
        *last_comma_pos = Some(last_comma_pos.map_or(cp, |p| p.max(cp)));
        if opts.stop_at_comma {
            *last_hard_stop_delim = Some(last_hard_stop_delim.map_or(cp, |d| d.max(cp)));
        }
        if opts.reserve_outer_block {
            *last_reserved_comma = Some(last_reserved_comma.map_or(cp, |d| d.max(cp)));
        }
    }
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
    let cache_key = (
        tokens.len(),
        arg_start,
        opts.starts_before_eq,
        opts.stop_at_comma,
        opts.stop_at_else,
        opts.reserve_outer_block,
    );
    if let Some(c) = caches.as_deref() {
        if let Some(&cached) = c.block_end_cache.get(&cache_key) {
            return cached;
        }
    }

    let mut st = MacroBlockTermState {
        outer_bar: if opts.starts_before_eq {
            BarBodyKind::Disallow
        } else {
            BarBodyKind::Optional
        },
        waiting_eq: opts.starts_before_eq,
        reserve_outer_block: opts.reserve_outer_block,
        outer_tentative: None,
        outer_tentative_from_grammar: false,
        outer_comma_sealed: None,
        confirmed_second: None,
        inner: Vec::new(),
        unsat_inner: Vec::new(),
        tentative_non_bar_inner: Vec::new(),
        handle_before_with_count: 0,
        unmatched_with_count: 0,
        eof_tracker: InnerEofTracker::default(),
    };
    let mut expr_start = arg_start;
    let mut last_else_pos: Option<usize> = None;
    let mut last_comma_pos: Option<usize> = None;
    let mut last_hard_stop_delim: Option<usize> = None;
    let mut last_reserved_comma: Option<usize> = None;
    let mut clean_visited: Vec<(usize, u8)> = Vec::new();
    let mut single_req_visited: Vec<(usize, u8)> = Vec::new();
    let mut hit_inner_eof = false;

    let mut k = arg_start;
    while k < tokens.len() {
        let tok = &tokens[k];
        let prev_is_dot =
            k > arg_start && matches!(&tokens[k - 1].item, TokenTree::Op(op, _) if op == ".");
        let is_any_comma = matches!(&tok.item, TokenTree::Op(op, _) if op == ",");
        let clean_pos_ok = !matches!(tok.item, TokenTree::Block(_))
            && !prev_is_dot
            && (k == 0 || !matches!(&tokens[k - 1].item, TokenTree::Op(op, _) if op == "."));
        if clean_pos_ok {
            if st.inner.is_empty() && st.outer_tentative.is_none() {
                if !(st.waiting_eq && opts.stop_at_comma && is_any_comma) {
                    let mode = clean_none_mode_bits(&st, opts);
                    if let Some(c) = caches.as_deref_mut() {
                        if c.clean_none_cache.contains(&(tokens.len(), k, mode)) {
                            c.block_end_cache.insert(cache_key, None);
                            for (vk, vm) in clean_visited {
                                c.clean_none_cache.insert((tokens.len(), vk, vm));
                            }
                            for (vk, vm) in single_req_visited {
                                c.single_req_none_cache.insert((tokens.len(), vk, vm));
                            }
                            return None;
                        }
                        clean_visited.push((k, mode));
                    }
                }
            } else if st.is_single_req_none() {
                let mode = clean_none_mode_bits(&st, opts);
                if let Some(c) = caches.as_deref_mut() {
                    if c.single_req_none_cache.contains(&(tokens.len(), k, mode)) {
                        c.block_end_cache.insert(cache_key, None);
                        for (vk, vm) in clean_visited {
                            c.clean_none_cache.insert((tokens.len(), vk, vm));
                        }
                        for (vk, vm) in single_req_visited {
                            c.single_req_none_cache.insert((tokens.len(), vk, vm));
                        }
                        return None;
                    }
                    single_req_visited.push((k, mode));
                }
            } else if let Some(query) = st.inner_eof_query() {
                if let Some(c) = caches.as_deref() {
                    if st.eof_tracker.check_and_record(
                        &c.inner_eof_cache,
                        tokens.len(),
                        k,
                        opts.cond_blocks.is_some(),
                        st.inner.len(),
                        query,
                    ) {
                        hit_inner_eof = true;
                        break;
                    }
                }
            }
        }

        let is_any_else =
            !prev_is_dot && matches!(&tok.item, TokenTree::Iden(kw) if kw == "else");
        if is_any_comma {
            last_comma_pos = Some(k);
        }
        if is_any_else {
            last_else_pos = Some(k);
        }
        let is_comma_stop = (opts.stop_at_comma
            || (opts.reserve_outer_block
                && (st.confirmed_second.is_some() || st.outer_tentative.is_some())))
            && is_any_comma;
        let is_else_stop = opts.stop_at_else && is_any_else;
        if (opts.stop_at_comma && is_any_comma) || is_else_stop {
            last_hard_stop_delim = Some(k);
        }
        if opts.reserve_outer_block && is_any_comma {
            last_reserved_comma = Some(k);
        }
        let last_tent_stop = match (last_hard_stop_delim, last_reserved_comma) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };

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
                        for (vk, vm) in clean_visited {
                            c.clean_none_cache.insert((tokens.len(), vk, vm));
                        }
                        for (vk, vm) in single_req_visited {
                            c.single_req_none_cache.insert((tokens.len(), vk, vm));
                        }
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
                propagate_block_end_cache(caches, cache_key, opts, res, &st.inner, prop, None);
                return res;
            }
            if is_else_stop {
                let res = st.outer_tentative.map(|(t, _)| t + 1).or(Some(k));
                let prop = if st.handle_before_with_count == 0
                    && !st.waiting_eq
                    && !opts.reserve_outer_block
                {
                    TentativeCacheProp::All
                } else {
                    TentativeCacheProp::None
                };
                propagate_block_end_cache(caches, cache_key, opts, res, &st.inner, prop, None);
                return res;
            }
        }

        match &tok.item {
            TokenTree::Block(_) => {
                if !st.inner.is_empty() {
                    let blk_d = st.unsat_inner.last().map_or(0, |&u| u + 1);
                    st.eof_tracker.mark_block_at(blk_d);
                }
                let is_top_expr_block = if let Some(&MacroInnerOwner::ExpectDo {
                    min_expr_start,
                    ..
                }) = st.inner.last()
                {
                    min_expr_start == Some(k)
                        || (min_expr_start.is_some()
                            && k > arg_start
                            && is_block_prefix_tok(&tokens[k - 1].item))
                } else if st.inner.is_empty() && !st.waiting_eq {
                    k == expr_start || (k > arg_start && is_block_prefix_tok(&tokens[k - 1].item))
                } else {
                    false
                };
                if is_top_expr_block {
                    k += 1;
                    continue;
                }

                let is_bar = macro_block_starts_with_bar(&tok.item);
                if let Some(done) = st.on_block(&tok.item, k, is_bar, last_tent_stop) {
                    return done;
                }
            }
            TokenTree::Op(op, _) if op == "," => {
                st.on_comma(opts.stop_at_comma || opts.reserve_outer_block);
            }
            TokenTree::Op(op, _) if op == "=" => {
                if let Some(kw_pos) = st.on_eq(k, &mut expr_start) {
                    if let Some(c) = caches.as_deref_mut() {
                        c.bind_eq_end.insert(
                            kw_pos,
                            (
                                k + 1,
                                last_else_pos.filter(|&p| p > kw_pos),
                                last_comma_pos.filter(|&p| p > kw_pos),
                            ),
                        );
                    }
                }
            }
            TokenTree::Iden(s)
                if !prev_is_dot
                    && !matches!(
                        tokens.get(k + 1).map(|t| &t.item),
                        Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
                    ) =>
            {
                let in_bind_before_eq = matches!(
                    st.inner.last(),
                    Some(MacroInnerOwner::BindBeforeEq { .. })
                ) || (st.inner.is_empty() && st.waiting_eq);
                match s.as_str() {
                    "handle" | "restart" => {
                        if let Some(&(after_with, le, lc)) = caches
                            .as_deref()
                            .and_then(|c| c.handle_with_end.get(&k))
                            .filter(|&&(end, _, _)| end <= tokens.len())
                        {
                            apply_skipped_stops(
                                opts,
                                le,
                                lc,
                                &mut last_else_pos,
                                &mut last_comma_pos,
                                &mut last_hard_stop_delim,
                                &mut last_reserved_comma,
                            );
                            st.push_expect_do(None, None, BarBodyKind::Require);
                            k = after_with;
                            continue;
                        }
                        st.push_inner(MacroInnerOwner::HandleBeforeWith(k));
                    }
                    "with" => {
                        if let Some(h_pos) = st.on_with() {
                            if let Some(c) = caches.as_deref_mut() {
                                c.handle_with_end.insert(
                                    h_pos,
                                    (
                                        k + 1,
                                        last_else_pos.filter(|&p| p > h_pos),
                                        last_comma_pos.filter(|&p| p > h_pos),
                                    ),
                                );
                            }
                        }
                    }
                    "if-let" | "when-match" => {
                        if let Some(&(after_eq, le, lc)) = caches
                            .as_deref()
                            .and_then(|c| c.bind_eq_end.get(&k))
                            .filter(|&&(end, _, _)| end <= tokens.len())
                        {
                            apply_skipped_stops(
                                opts,
                                le,
                                lc,
                                &mut last_else_pos,
                                &mut last_comma_pos,
                                &mut last_hard_stop_delim,
                                &mut last_reserved_comma,
                            );
                            st.push_expect_do(Some(after_eq), Some(k + 1), BarBodyKind::Disallow);
                            k = after_eq;
                            continue;
                        }
                        st.push_inner(MacroInnerOwner::BindBeforeEq {
                            bind_start: k + 1,
                            kw_pos: k,
                            saved_unmatched_with: st.unmatched_with_count,
                        });
                    }
                    "if" => {
                        if !in_bind_before_eq {
                            if !st.inner.is_empty() {
                                st.eof_tracker.mark_if_at(st.inner.len());
                            }
                            st.push_expect_do(Some(k + 1), None, BarBodyKind::Disallow);
                        } else if let Some(top) = st.inner.len().checked_sub(1) {
                            st.eof_tracker.touch(top);
                        }
                    }
                    "match" => {
                        st.push_expect_do(Some(k + 1), None, BarBodyKind::Require);
                    }
                    "when-pipe" | "some-pipe" => {
                        st.push_expect_do(Some(k + 1), None, BarBodyKind::Optional);
                    }
                    "cond" => {
                        if tokens
                            .get(k + 1)
                            .is_some_and(|t| macro_block_starts_with_bar(&t.item))
                        {
                            k = st.on_cond_bar(k, opts.cond_blocks, last_tent_stop);
                            continue;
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
                        ) && matches!(
                            tokens.get(k + 2).map(|t| &t.item),
                            Some(TokenTree::Block(_))
                        ) {
                            Some(k + 2)
                        } else {
                            None
                        };
                        if let Some(gb) = gb {
                            let grammar_cache = caches
                                .as_deref_mut()
                                .map(|c| &mut c.grammar_eligible_cache);
                            if macro_block_is_eligible_grammar_body_cached(
                                tokens,
                                gb,
                                grammar_cache,
                            ) {
                                st.on_grammar_block(gb, last_tent_stop);
                                k = gb + 1;
                                continue;
                            }
                        }
                    }
                    "actions" => {
                        let has_hdr = matches!(
                            tokens.get(k + 1).map(|t| &t.item),
                            Some(TokenTree::Label(_) | TokenTree::Iden(_))
                        ) && matches!(
                            tokens.get(k + 2).map(|t| &t.item),
                            Some(TokenTree::Iden(w)) if w == "for"
                        );
                        if has_hdr {
                            st.push_expect_do(None, None, BarBodyKind::Disallow);
                        }
                    }
                    "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                        st.push_expect_do(None, None, BarBodyKind::Require);
                    }
                    "module" => {
                        st.push_expect_do(None, None, BarBodyKind::Disallow);
                    }
                    _ => {}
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
    if let Some(c) = caches.as_deref_mut() {
        st.eof_tracker
            .commit(&mut c.inner_eof_cache, tokens.len(), opts.cond_blocks.is_some());
        if res.is_none() {
            for (vk, vm) in clean_visited {
                c.clean_none_cache.insert((tokens.len(), vk, vm));
            }
            for (vk, vm) in single_req_visited {
                c.single_req_none_cache.insert((tokens.len(), vk, vm));
            }
        }
        if hit_inner_eof {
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
    let last_tent_stop = match (last_hard_stop_delim, last_reserved_comma) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, b) => a.or(b),
    };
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
        &st.inner,
        prop,
        Some(EofStopInfo {
            last_tent_stop,
            last_hard_stop: last_hard_stop_delim,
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
    stop_at_comma: bool,
    stop_at_else: bool,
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
                matches!(&t.item, TokenTree::Op(op, _) if op == "|>" || op == "|?>" || (stop_at_comma && op == ","))
                    || (stop_at_else && !prev_is_dot && matches!(&t.item, TokenTree::Iden(kw) if kw == "else"))
            })
            .map(|rel| arg_start + rel)
            .unwrap_or(tokens.len()),
        MacroSyntaxKind::DiscardAll => tokens[arg_start..]
            .iter()
            .enumerate()
            .position(|(rel, t)| {
                let prev_is_dot = rel > 0
                    && matches!(&tokens[arg_start + rel - 1].item, TokenTree::Op(op, _) if op == ".");
                (stop_at_comma && matches!(&t.item, TokenTree::Op(op, _) if op == ","))
                    || (stop_at_else && !prev_is_dot && matches!(&t.item, TokenTree::Iden(kw) if kw == "else"))
            })
            .map(|rel| arg_start + rel)
            .unwrap_or(tokens.len()),
        MacroSyntaxKind::BlockTerminated => find_block_terminated_end(
            tokens,
            arg_start,
            BlockTermOpts {
                starts_before_eq: false,
                stop_at_comma,
                stop_at_else,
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
                stop_at_comma,
                stop_at_else,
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
                .position(|t| {
                    matches!(&t.item, TokenTree::Block(_))
                        || matches!(&t.item, TokenTree::Iden(kw) if matches!(kw.as_str(), "and" | "or"))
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
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut caches),
        );
        assert_eq!(outer_res, Some(3));
        // Inner `some-pipe` starts at `arg_start = 5` (`cond`), tentative at `Block2` (6).
        let unreserved_key = (comma_line.len(), 5, false, false, false, false);
        assert!(
            !caches.block_end_cache.contains_key(&unreserved_key),
            "reserved comma stop must not poison unreserved cache key"
        );
        let reserved_key = (comma_line.len(), 5, false, false, false, true);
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
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut caches),
        );
        assert_eq!(res_no_follow, None);
        let inner_reserved_key = (gram_no_follow.len(), 4, false, false, false, true);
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
                reserve_outer_block: true,
                cond_blocks: None,
            },
            Some(&mut up_caches),
        );
        let inner_up_reserved = (upgraded_line.len(), 7, false, false, false, true);
        assert!(
            up_caches.block_end_cache.get(&inner_up_reserved) != Some(&Some(14)),
            "upgraded tentative must not cache sole trailing block for reserve_outer_block=true"
        );

        // 4. R8-A-HIGH-6: `MacroBlockTermState::on_block` preserves `prev_t` when
        //    `cnt > 1` so `when-pipe grammar do inc end` ends at B1 rather than
        //    advancing `outer_tentative` to `prev_second`.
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
                reserve_outer_block: true,
                cond_blocks: None,
            },
            None,
        );
        assert_eq!(
            r8_h6_res,
            Some(3),
            "R8-A-HIGH-6: when-pipe grammar with inner if grammar + trailing body must preserve prev_t and end at B1"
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

        // 11. R12-A-HIGH-5: `comma_sealed` skipped in `unsat_accept` (both `find_block_terminated_end`
        //     and `find_cond_block_indices`) so sealed `Disallow` frames do not inflate pending count.
        let r12_seal = read_line(
            "when-pipe x + if grammar do 1 end + match cond do | _ -> 2 end, when-pipe cond do | _ -> 3 end do 4 end do 5 end",
        );
        let opts_plain = BlockTermOpts {
            starts_before_eq: false,
            stop_at_comma: false,
            stop_at_else: false,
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
            InlineExpandCtx {
                allow_leading_grammar: true,
                in_brace: false,
                hard_comma: false,
            },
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
}
