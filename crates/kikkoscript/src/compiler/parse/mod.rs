mod atoms;
mod control;
mod decls;

pub(crate) use control::{
    block_can_be_match_arms, find_owner_block, find_owner_block_view, has_newline_between_spans,
    resolve_cond_and_grammar_exact, split_arm_ranges_with_cond_bind, OwnerBlockOpts,
    OwnerBlockQuery, OwnerTokenView, ResolveCondOpts, TokenTreeView,
};
#[cfg(test)]
pub(crate) use control::ControlBarKind;
pub(crate) use decls::validate_grammar_flag_set;

use crate::{
    common::{
        Lit,
        Rat,
        Span, SpanKey, Spanned,
    },
    compat::*,
    compiler::{
        interface::{
            grammar_rules_cost_capped, ExternalModuleGrammars, GrammarRuleSchemas,
            ModuleGrammarSchemas, MAX_GRAMMAR_SCHEMA_BUDGET,
        },
        syntax::{Note, Syntax},
    },
    construct::{
        symbol::SharedSymbol,
        token::{OpSpacing, ResIden, ResOp, TokenTree},
        tree::{
            Base, BinOp, Lambda, Pattern, Sugar, TypeEffectRow, TypeEffectTail, TypeExpr, UnaryOp,
            AST,
        },
    },
};

pub(super) struct FnClauseEntry<'a> {
    pub(super) line: &'a [Spanned<TokenTree>],
    pub(super) entry_start: usize,
    pub(super) span: Span,
}

type FnClauseParts<'a> = (
    &'a str,
    &'a [Spanned<TokenTree>],
    Option<(&'a [Spanned<TokenTree>], usize)>,
    (&'a [Spanned<TokenTree>], usize),
);

/// Zero-cost borrowed token-tree cursor passed through recursive Pratt parsing
/// methods, cleanly composing with sub-slices (`Cursor::new(slice)`).
#[derive(Debug, Clone, Copy)]
pub(super) struct Cursor<'a> {
    pub(super) trees: &'a [Spanned<TokenTree>],
    pub(super) idx: usize,
    pub(super) in_brace: bool,
}

impl<'a> Cursor<'a> {
    #[inline]
    pub(super) fn new(trees: &'a [Spanned<TokenTree>]) -> Self {
        Self {
            trees,
            idx: 0,
            in_brace: false,
        }
    }

    #[inline]
    pub(super) fn at(trees: &'a [Spanned<TokenTree>], idx: usize) -> Self {
        Self {
            trees,
            idx,
            in_brace: false,
        }
    }

    #[inline]
    pub(super) fn at_in_brace(trees: &'a [Spanned<TokenTree>], idx: usize) -> Self {
        Self {
            trees,
            idx,
            in_brace: true,
        }
    }

    #[inline]
    pub(super) fn subslice(&self, start: usize, end: usize) -> Self {
        debug_assert!(start <= end);
        Self {
            trees: &self.trees[..end],
            idx: start,
            in_brace: self.in_brace,
        }
    }

    #[inline]
    pub(super) fn is_eof(&self) -> bool {
        self.idx >= self.trees.len()
    }

    #[inline]
    pub(super) fn last_span(&self) -> Span {
        self.trees
            .last()
            .map(|t| t.span.clone())
            .unwrap_or_else(|| Span::point(&crate::common::Source::source(""), 0))
    }
}

/// We're using a Pratt parser, so this little enum
/// defines different precedence levels.
/// Each successive level is higher, so, for example,
/// multiplication is higher than addition: `* > +`.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Prec {
    /// No precedence.
    None = 0,
    /// `=`
    Assign,
    /// `,`
    Pair,
    /// `or` (short-circuiting boolean disjunction)
    Or,
    /// `and` (short-circuiting boolean conjunction)
    And,
    /// `|>`
    Compose,
    /// `->`
    Lambda,
    /// Comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`).
    Logic,
    /// `+`, `-`
    AddSub,
    /// `*`, `/`, etc.
    MulDiv,
    /// `**`
    Pow,
    /// `:`
    Is,
    /// `|` union operator inside type annotations (`Int | String`)
    Union,
    /// `&` intersection operator inside type annotations (`String & not "a"`)
    Inter,
    /// `as` postfix whole-pattern alias (`Db-Cfg { host, .. } as cfg`)
    As,
    /// Implicit function call operator.
    Call,
    /// `.`
    Field,
    /// Highest precedence.
    End,
}

impl Prec {
    /// Increments precedence level to cause the
    /// parser to associate infix operators to the left.
    /// For example, `Prec::AddSub.left()` makes `a + b + c`
    /// parse as `(a + b) + c`.
    /// By default, the parser associates right.
    ///
    /// Returns `None` when already at `Prec::End` (the highest precedence).
    pub fn left(&self) -> Option<Prec> {
        match self {
            Prec::None => Some(Prec::Assign),
            Prec::Assign => Some(Prec::Pair),
            Prec::Pair => Some(Prec::Or),
            Prec::Or => Some(Prec::And),
            Prec::And => Some(Prec::Compose),
            Prec::Compose => Some(Prec::Lambda),
            Prec::Lambda => Some(Prec::Logic),
            Prec::Logic => Some(Prec::AddSub),
            Prec::AddSub => Some(Prec::MulDiv),
            Prec::MulDiv => Some(Prec::Pow),
            Prec::Pow => Some(Prec::Is),
            Prec::Is => Some(Prec::Union),
            Prec::Union => Some(Prec::Inter),
            Prec::Inter => Some(Prec::As),
            Prec::As => Some(Prec::Call),
            Prec::Call => Some(Prec::Field),
            Prec::Field => Some(Prec::End),
            Prec::End => None,
        }
    }
}

const MAX_PARSE_DEPTH: usize = 128;

#[derive(Debug, Default)]
pub(super) struct ModuleSchemaFrame {
    pub(super) is_private_by_default: bool,
    pub(super) has_pub: bool,
    pub(super) pub_entries: Vec<(String, String)>,
    pub(super) local_bound_names: HashSet<String>,
}

#[derive(Debug)]
enum SchemaUndo {
    Grammar(String, Option<GrammarRuleSchemas>),
    Module(String, Option<Arc<ModuleGrammarSchemas>>),
}

#[derive(Debug)]
pub(super) enum ParsedExprSchema {
    Grammar(GrammarRuleSchemas),
    Module(Arc<ModuleGrammarSchemas>),
}

#[derive(Debug)]
struct PlaceholderFnCtx {
    outer_span: Span,
    slot_syms: [Option<SharedSymbol>; crate::compiler::lex::MAX_PLACEHOLDER_ARITY as usize],
    max_slot: u16,
}

impl PlaceholderFnCtx {
    #[inline]
    fn contains_sym(&self, sym: SharedSymbol) -> bool {
        self.slot_syms.contains(&Some(sym))
    }
}

type StandaloneSigRunKey = (usize, usize, SpanKey);
pub(crate) type OwnerBlockCacheKey = (u64, usize, usize, u8);

/// Prefix-invariant inert-token and comma jump tables computed once per
/// `slice_id` in O(N) so `find_owner_block_view` and
/// `resolve_cond_and_grammar_exact` skip arbitrary runs of inert tokens (and
/// commas when no tentative non-bar frame is active) in O(1).
#[derive(Debug, Default)]
pub(crate) struct OwnerJumpTable {
    pub(crate) base: usize,
    pub(crate) len: usize,
    pub(crate) next_interesting: Vec<usize>,
    pub(crate) next_non_comma: Vec<usize>,
    pub(crate) next_non_comma_or_eq: Vec<usize>,
    pub(crate) next_normal_skip_eq: Vec<usize>,
    pub(crate) next_normal_skip_comma_eq: Vec<usize>,
    pub(crate) next_stmt_split: Vec<usize>,
    pub(crate) next_handle_or_restart: Vec<usize>,
    pub(crate) next_semi: Vec<usize>,
    pub(crate) next_bind_eq: Vec<usize>,
    pub(crate) last_with: Option<usize>,
    pub(crate) last_eq: Option<usize>,
    pub(crate) exposed_splits_built: bool,
    pub(crate) prefix_split_count: Vec<usize>,
    pub(crate) next_exposed_split: Vec<usize>,
    pub(crate) match_with: Vec<usize>,
    pub(crate) handle_depth_at: Vec<usize>,
    pub(crate) handles_by_depth: Vec<Vec<(usize, usize)>>,
    pub(crate) innermost_open_handle: Vec<usize>,
}

impl OwnerJumpTable {
    #[inline]
    pub(crate) fn covers(&self, start: usize, end: usize) -> bool {
        self.base <= start && self.len >= end
    }

    #[inline]
    pub(crate) fn next_interesting_at(&self, k: usize) -> usize {
        self.next_interesting[k - self.base]
    }

    #[inline]
    pub(crate) fn next_non_comma_at(&self, k: usize) -> usize {
        self.next_non_comma[k - self.base]
    }

    #[inline]
    pub(crate) fn next_non_comma_or_eq_at(&self, k: usize) -> usize {
        self.next_non_comma_or_eq[k - self.base]
    }

    #[inline]
    pub(crate) fn next_normal_skip_eq_at(&self, k: usize) -> usize {
        self.next_normal_skip_eq[k - self.base]
    }

    #[inline]
    pub(crate) fn next_normal_skip_comma_eq_at(&self, k: usize) -> usize {
        self.next_normal_skip_comma_eq[k - self.base]
    }

    #[inline]
    pub(crate) fn next_stmt_split_at(&self, k: usize) -> usize {
        self.next_stmt_split[k - self.base]
    }

    #[inline]
    pub(crate) fn next_handle_or_restart_at(&self, k: usize) -> usize {
        self.next_handle_or_restart[k - self.base]
    }

    #[inline]
    pub(crate) fn next_semi_at(&self, k: usize) -> usize {
        self.next_semi[k - self.base]
    }

    #[inline]
    pub(crate) fn next_bind_eq_at(&self, k: usize) -> usize {
        self.next_bind_eq[k - self.base]
    }
}

/// Per-pass memoization for `find_owner_block` / `find_owner_block_view`,
/// pairing exact slice-length entries with prefix-invariant definitively closed
/// owner entries (`(slice_id, start, kind_tag) -> found` valid whenever
/// `found < end`), prefix-invariant `handle`/`restart` ... `with` and
/// `if-let`/`when-match` ... `=` end offsets, and O(1) inert-token jump tables.
///
/// Precondition: for a given `slice_id`, callers must pass non-growing prefix
/// slices of the same underlying token slice (`end` monotonically
/// non-increasing); `handle_with_end` additionally guards against growing-slice
/// `grammar with do ... end` and `with =` / `with ::` reinterpretation if a
/// caller violates that order.
#[derive(Debug, Default)]
pub(crate) struct OwnerBlockCache {
    pub(crate) full: HashMap<OwnerBlockCacheKey, Option<usize>>,
    pub(crate) definite: HashMap<(u64, usize, u8), usize>,
    pub(crate) tentative_req_range: HashMap<(u64, usize, u8), (usize, usize)>,
    pub(crate) handle_with_end: HashMap<(u64, usize), usize>,
    pub(crate) handle_with_none_len: HashMap<(u64, usize), usize>,
    pub(crate) bind_eq_end: HashMap<(u64, usize), (usize, Option<usize>)>,
    pub(crate) bind_eq_none_len: HashMap<(u64, usize), usize>,
    pub(crate) bind_unclosed_len: HashMap<(u64, usize), usize>,
    pub(crate) handle_unclosed_len: HashMap<(u64, usize), usize>,
    pub(crate) where_guard_end: HashMap<(u64, usize), usize>,
    pub(crate) where_guard_none_len: HashMap<(u64, usize), usize>,
    pub(crate) jumps: HashMap<u64, OwnerJumpTable>,
}

#[derive(Debug, Clone)]
struct StandaloneSigRunState {
    run_start: usize,
    run_end: usize,
    scanned_last_invalid: Option<Option<usize>>,
    first_multi: Option<(usize, Span)>,
    has_semi_after_run: bool,
}

#[derive(Debug)]
pub struct Parser {
    /// Symbols with the same name are interned.
    /// We don't do this during lexing so that token-based
    /// macros can work with strings.
    symbols: HashMap<String, SharedSymbol>,
    /// Reverse index (`symbol_names[sym.0]`) providing O(1) name lookup for
    /// punned record patterns and diagnostics.
    symbol_names: Vec<String>,
    /// Current expression recursion depth (guards against flat unary/right-assoc stack overflow).
    depth: usize,
    /// When `true`, `->` parses into `Sugar::Arrow` preserving full type ASTs
    /// (e.g. `Map String Int -> Int`, `(Int -> Int) -> Int`, `{ x: Int, .. } -> Int`).
    in_type_expr: bool,
    /// When `true`, top-level or nested `|` (outside `in_type_expr`) parses as a
    /// refutable pattern disjunction (`Sugar::PatternOr`).
    in_pattern: bool,
    /// Active non-nested `#(...)` placeholder anonymous function context.
    placeholder_ctx: Option<PlaceholderFnCtx>,
    /// Monotonic counter for parser-synthesized hygienic binders (e.g. `|?>`).
    synth_counter: usize,
    /// Static rule schemas recorded for in-scope `grammar Name do ... end`
    /// declarations and imported grammars so `actions Eval for Name do ... end`
    /// can synthesize heterogeneous, statically typed per-rule reducers.
    grammar_schemas: HashMap<String, GrammarRuleSchemas>,
    /// Static grammar-schema trees for in-scope module bindings (`use mod`,
    /// inline `m = module do ... end`, REPL/std open modules).
    module_grammars: HashMap<String, Arc<ModuleGrammarSchemas>>,
    /// Static grammar-schema trees for sibling file modules that are only
    /// accessible via explicit `use <mod>` / `use <mod>.{ ... }`.
    hidden_module_grammars: HashMap<String, Arc<ModuleGrammarSchemas>>,
    /// Stack of enclosing module export frames (root file/block + inline `mod` blocks).
    module_frames: Vec<ModuleSchemaFrame>,
    /// Nesting depth of non-module `do ... end` blocks inside the current module frame.
    non_mod_block_depth: usize,
    /// Undo log restoring `grammar_schemas` / `module_grammars` on block/module exit.
    schema_undo: Vec<SchemaUndo>,
    /// Schema of the most recently parsed anonymous `grammar do ... end` or
    /// `module do ... end` expression, keyed by its AST span for immediate `x = ...` binding.
    last_expr_schema: Option<(SpanKey, ParsedExprSchema)>,
    /// Remaining schema-cloning budget guarding against alias/re-export blowup.
    schema_budget: usize,
    /// Per-block memoization for `Self::is_valid_standalone_sig_type` in
    /// `parse_block_try_sig_line`, keyed by `(lines_ptr, lines_len, line_span_key, line_idx)`
    /// so each line's standalone signature validity is parsed at most once.
    standalone_sig_valid_cache: HashMap<(usize, usize, SpanKey, usize), bool>,
    /// Per-block cache of the active maximal contiguous standalone-signature run
    /// keyed by `(lines_ptr, lines_len, first_span_key)`, keeping consecutive
    /// `name :: ...` lookahead, `multi` conflict checks, and trailing-`;` probes
    /// O(N) total across the block even when nested blocks are parsed.
    standalone_sig_run_cache: HashMap<StandaloneSigRunKey, StandaloneSigRunState>,
    /// Memoized `if` and `match` owner block resolution keyed by
    /// `(cur_slice_id, slice_len, start, outer_is_match)` (plus prefix-invariant
    /// definite resolutions) with zero raw pointers, covering both source slices
    /// and macro-expanded slices in O(N).
    owner_block_cache: OwnerBlockCache,
    /// Per-slice memoization of `block_is_eligible_grammar_body` keyed by
    /// `(cur_slice_id, blk_idx)` so each block is scanned at most once per slice.
    grammar_body_eligible_cache: HashMap<(u64, usize), bool>,
    /// Next monotonic slice scope identifier allocated by `with_slice_scope`.
    next_slice_id: u64,
    /// Active slice scope identifier for the current expression slice.
    cur_slice_id: u64,
}

impl Parser {
    #[inline]
    pub(super) fn with_slice_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.cur_slice_id;
        let id = self.next_slice_id;
        self.next_slice_id = self.next_slice_id.wrapping_add(1);
        self.cur_slice_id = id;
        let res = f(self);
        self.cur_slice_id = prev;
        res
    }

    #[inline]
    pub(super) fn expr_in_slice(
        &mut self,
        cur: &mut Cursor<'_>,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        self.with_slice_scope(|p| p.expr(cur, prec))
    }
    #[inline]
    fn symbol_name(&self, sym: SharedSymbol) -> Option<&str> {
        self.symbol_names.get(sym.0).map(String::as_str)
    }

    pub(super) fn expr_in_type_mode(
        &mut self,
        cur: &mut Cursor<'_>,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        let prev = self.in_type_expr;
        self.in_type_expr = true;
        let res = self.with_slice_scope(|p| p.expr(cur, prec));
        self.in_type_expr = prev;
        res
    }

    pub(super) fn parse_refutable_pattern_expr(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let prev = self.in_pattern;
        self.in_pattern = true;
        let res = self.with_slice_scope(|p| p.expr(cur, Prec::None));
        self.in_pattern = prev;
        res
    }

    fn find_placeholder_in_pattern(
        root: &Spanned<Pattern<SharedSymbol>>,
        ctx: &PlaceholderFnCtx,
    ) -> Option<Span> {
        let mut stack = vec![root];
        while let Some(pat) = stack.pop() {
            match &pat.item {
                Pattern::Wildcard | Pattern::Lit(_) => {}
                Pattern::Symbol(sym) => {
                    if ctx.contains_sym(*sym) {
                        return Some(pat.span.clone());
                    }
                }
                Pattern::Label(_, inner) | Pattern::Typed(inner, _) => stack.push(inner),
                Pattern::Tuple(elems) | Pattern::Or(elems) => {
                    for elem in elems {
                        stack.push(elem);
                    }
                }
                Pattern::List { head, rest } => {
                    for elem in head {
                        stack.push(elem);
                    }
                    if let Some(r) = rest {
                        stack.push(r);
                    }
                }
                Pattern::Record { fields, .. } => {
                    for (_, fpat) in fields {
                        stack.push(fpat);
                    }
                }
                Pattern::As(alias, inner) => {
                    if ctx.contains_sym(alias.item) {
                        return Some(alias.span.clone());
                    }
                    stack.push(inner);
                }
            }
        }
        None
    }

    pub(super) fn ast_to_pattern(
        &self,
        ast: Spanned<AST>,
    ) -> Result<Spanned<Pattern<SharedSymbol>>, Syntax> {
        let pat = Pattern::try_from_spanned_with(ast, &|sym| self.symbol_name(sym))
            .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
        if let Some(ctx) = &self.placeholder_ctx {
            if let Some(bad_span) = Self::find_placeholder_in_pattern(&pat, ctx) {
                return Err(Syntax::error(
                    "Placeholder `%` / `%N` cannot be used in a pattern (bind a normal identifier instead)",
                    &bad_span,
                ));
            }
        }
        Ok(pat)
    }

    /// Parses a token tree into a syntax tree.
    /// Top-level `TokenTree::Block` is always parsed as a module/program block
    /// rather than a record literal.
    /// Also returns the symbol interning table.
    pub fn parse(
        token_tree: Spanned<TokenTree>,
    ) -> Result<(Spanned<AST>, HashMap<String, SharedSymbol>), Syntax> {
        let mut symbols = HashMap::new();
        let ast = Parser::parse_with_symbols(token_tree, &mut symbols)?;
        Ok((ast, symbols))
    }

    /// Parses a token tree using a shared symbol interning table so multiple
    /// source files in a [`Module`](crate::common::Module) tree share unified
    /// [`SharedSymbol`] identities.
    pub fn parse_with_symbols(
        token_tree: Spanned<TokenTree>,
        symbols: &mut HashMap<String, SharedSymbol>,
    ) -> Result<Spanned<AST>, Syntax> {
        Self::parse_with_symbols_and_grammars(
            token_tree,
            symbols,
            ExternalModuleGrammars::default(),
            false,
        )
        .map(|(ast, _)| ast)
    }

    /// Parses a token tree with pre-populated external grammar schemas (from
    /// compiled dependency interfaces, open prelude/REPL environments, and
    /// sibling modules) and returns both the parsed AST and this module's
    /// exported grammar schema tree.
    pub(crate) fn parse_with_symbols_and_grammars(
        token_tree: Spanned<TokenTree>,
        symbols: &mut HashMap<String, SharedSymbol>,
        external_grammars: ExternalModuleGrammars,
        is_private_by_default: bool,
    ) -> Result<(Spanned<AST>, ModuleGrammarSchemas), Syntax> {
        let taken = core::mem::take(symbols);
        let mut symbol_names = vec![String::new(); taken.len()];
        for (name, &id) in &taken {
            if id.0 >= symbol_names.len() {
                symbol_names.resize(id.0 + 1, String::new());
            }
            symbol_names[id.0] = name.clone();
        }
        let grammar_schemas: HashMap<String, GrammarRuleSchemas> =
            external_grammars.open_grammars.into_iter().collect();
        let module_grammars: HashMap<String, Arc<ModuleGrammarSchemas>> =
            external_grammars.open_modules.into_iter().collect();
        let hidden_module_grammars: HashMap<String, Arc<ModuleGrammarSchemas>> =
            external_grammars.hidden_modules.into_iter().collect();

        let mut parser = Parser {
            symbols: taken,
            symbol_names,
            depth: 0,
            in_type_expr: false,
            in_pattern: false,
            placeholder_ctx: None,
            synth_counter: 0,
            grammar_schemas,
            module_grammars,
            hidden_module_grammars,
            module_frames: vec![ModuleSchemaFrame {
                is_private_by_default,
                ..Default::default()
            }],
            non_mod_block_depth: 0,
            schema_undo: Vec::new(),
            last_expr_schema: None,
            schema_budget: MAX_GRAMMAR_SCHEMA_BUDGET,
            standalone_sig_valid_cache: HashMap::new(),
            standalone_sig_run_cache: HashMap::new(),
            owner_block_cache: OwnerBlockCache::default(),
            grammar_body_eligible_cache: HashMap::new(),
            next_slice_id: 1,
            cur_slice_id: 0,
        };

        let result = match &token_tree.item {
            TokenTree::Block(lines) => {
                parser.parse_block_in_current_frame(lines, &token_tree.span)
            }
            _ => parser.rule_prefix(&token_tree),
        };

        let exported_res = match result {
            Ok(ast) => {
                let root_frame = parser.module_frames.pop().unwrap_or_default();
                parser
                    .finish_module_frame(root_frame, &token_tree.span)
                    .map(|exported| (ast, exported))
            }
            Err(err) => Err(err),
        };

        *symbols = parser.symbols;
        exported_res
    }

    /// Returns `true` when `prev_slice` places `if-let` or `when-match` at a
    /// valid conditional-bind start position (mirroring
    /// `Lexer::prev_surviving_allows_cond_bind` and
    /// `Expander::prev_allows_cond_bind_tt`).
    fn prev_allows_cond_bind_tt(prev_slice: &[Spanned<TokenTree>], in_brace: bool) -> bool {
        let Some(prev) = prev_slice.last() else {
            return true;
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
            TokenTree::Lit(_) if in_brace => {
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
    fn eq_belongs_to_conditional_bind_tt(
        prev_slice: &[Spanned<TokenTree>],
        in_brace: bool,
    ) -> bool {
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
                    if matches!(kw.as_str(), "if-let" | "when-match") {
                        let next_is_zero_pat_term = matches!(
                            prev_slice.get(i + 1).map(|t| &t.item),
                            Some(TokenTree::Op(op, _)) if matches!(op.as_str(), "=" | "::" | ",")
                        );
                        if !next_is_zero_pat_term
                            && Self::prev_allows_cond_bind_tt(&prev_slice[..i], in_brace)
                        {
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

    /// Mirrors `Lexer::is_grammar_header` and `Expander::prev_allows_grammar_header`:
    /// returns `true` only when `cur.trees[..cur.idx]` places `grammar [Name] do ... end`
    /// in a valid expression-start position (excluding `.`, `|>`, `and`, `or`, `if`,
    /// `match`, `if-let`/`when-match` `=`, `while`, `for`, `in`, `return`, and arbitrary
    /// call-head identifiers). When `cur.in_brace` is `true`, an entry-start literal key
    /// (`{ :g grammar do ... end }`, `{ "g" grammar do ... end }`)
    /// also permits a grammar/actions value or conditional-bind header.
    pub(super) fn cur_allows_grammar_header(cur: &Cursor<'_>) -> bool {
        let prev_slice = &cur.trees[..cur.idx];
        let Some(prev) = prev_slice.last() else {
            return true;
        };
        match &prev.item {
            TokenTree::Op(op, _) => match op.as_str() {
                "=" => !Self::eq_belongs_to_conditional_bind_tt(prev_slice, cur.in_brace),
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
            TokenTree::Lit(_) if cur.in_brace => {
                prev_slice.len() == 1
                    || matches!(
                        &prev_slice[prev_slice.len() - 2].item,
                        TokenTree::Op(op, _) if op == ","
                    )
            }
            _ => false,
        }
    }

    /// Recognizes `grammar [Name] <Block>` starting at `start` (where
    /// `trees[start]` is `TokenTree::Iden("grammar")`) and returns the index of
    /// the body `TokenTree::Block` when that block is eligible as a grammar body
    /// (does not start with `|`, has no top-level `else`, and is not a barless
    /// match-arms block), memoizing block eligibility per `(slice_id, blk_idx)`
    /// when `grammar_cache` is provided.
    pub(super) fn grammar_header_block_idx_cached(
        trees: &[Spanned<TokenTree>],
        start: usize,
        slice_id: u64,
        grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
    ) -> Option<usize> {
        let after_kw = start + 1;
        let blk_idx = if matches!(
            trees.get(after_kw).map(|t| &t.item),
            Some(TokenTree::Block(_))
        ) {
            after_kw
        } else if matches!(
            trees.get(after_kw).map(|t| &t.item),
            Some(TokenTree::Label(_) | TokenTree::Iden(_))
        ) && matches!(
            trees.get(after_kw + 1).map(|t| &t.item),
            Some(TokenTree::Block(_))
        ) {
            after_kw + 1
        } else {
            return None;
        };
        let eligible = if let Some(cache) = grammar_cache {
            *cache
                .entry((slice_id, blk_idx))
                .or_insert_with(|| control::block_is_eligible_grammar_body(&trees[blk_idx].item))
        } else {
            control::block_is_eligible_grammar_body(&trees[blk_idx].item)
        };
        eligible.then_some(blk_idx)
    }

    #[inline(never)]
    fn is_grammar_header_at(&mut self, trees: &[Spanned<TokenTree>], idx: usize) -> bool {
        Self::grammar_header_block_idx_cached(
            trees,
            idx,
            self.cur_slice_id,
            Some(&mut self.grammar_body_eligible_cache),
        )
        .is_some()
    }

    /// Recognizes `actions <Name> for <seg>[.<seg>]* <Block>` starting at
    /// `start` (where `trees[start]` is `TokenTree::Iden("actions")`) and
    /// returns the index of the body `TokenTree::Block`.
    pub(super) fn actions_header_block_idx(
        trees: &[Spanned<TokenTree>],
        start: usize,
    ) -> Option<usize> {
        if !matches!(
            trees.get(start + 1).map(|t| &t.item),
            Some(TokenTree::Label(_) | TokenTree::Iden(_))
        ) {
            return None;
        }
        if !matches!(
            trees.get(start + 2).map(|t| &t.item),
            Some(TokenTree::Iden(kw)) if kw == "for"
        ) {
            return None;
        }
        if !matches!(
            trees.get(start + 3).map(|t| &t.item),
            Some(TokenTree::Label(_) | TokenTree::Iden(_))
        ) {
            return None;
        }
        let mut idx = start + 4;
        while matches!(
            trees.get(idx).map(|t| &t.item),
            Some(TokenTree::Op(op, spacing)) if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        ) {
            if !matches!(
                trees.get(idx + 1).map(|t| &t.item),
                Some(TokenTree::Label(_) | TokenTree::Iden(_))
            ) {
                return None;
            }
            idx += 2;
        }
        if matches!(trees.get(idx).map(|t| &t.item), Some(TokenTree::Block(_)))
            && !control::block_starts_with_bar(&trees[idx].item)
        {
            Some(idx)
        } else {
            None
        }
    }

    fn debit_budget(budget: &mut usize, cost: usize, span: &Span) -> Result<(), Syntax> {
        if cost > *budget {
            return Err(Syntax::error(
                "Grammar schema budget exceeded (too many grammar rules, aliases, or re-exports)",
                span,
            ));
        }
        *budget -= cost;
        Ok(())
    }

    pub(super) fn debit_schema_budget(&mut self, cost: usize, span: &Span) -> Result<(), Syntax> {
        Self::debit_budget(&mut self.schema_budget, cost, span)
    }

    /// Runs `f` inside an isolated lexical grammar-schema scope (used by
    /// non-module `do ... end` blocks, lambdas, function clauses, `if`
    /// branches, `match`/`handle`/`restart` arms, and `defer` bodies) so inner
    /// grammar bindings and parameter shadows never leak into the enclosing scope.
    pub(super) fn with_lexical_schema_scope<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, Syntax>,
    ) -> Result<T, Syntax> {
        let undo_mark = self.schema_undo.len();
        self.non_mod_block_depth += 1;
        self.last_expr_schema = None;
        let res = f(self);
        self.non_mod_block_depth -= 1;
        self.unwind_schema_undo(undo_mark);
        self.last_expr_schema = None;
        res
    }

    #[inline]
    pub(super) fn has_active_schemas(&self) -> bool {
        !self.grammar_schemas.is_empty()
            || !self.module_grammars.is_empty()
            || self
                .module_frames
                .last()
                .is_some_and(|f| !f.local_bound_names.is_empty())
    }

    #[inline]
    fn should_record_undo(&self) -> bool {
        self.non_mod_block_depth > 0 || self.module_frames.len() > 1
    }

    pub(super) fn set_local_grammar(&mut self, name: String, schema: GrammarRuleSchemas) {
        let record_undo = self.should_record_undo();
        if let Some(prev_mod) = self.module_grammars.remove(&name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Module(name.clone(), Some(prev_mod)));
            }
        }
        let prev = self.grammar_schemas.insert(name.clone(), schema);
        if record_undo {
            self.schema_undo.push(SchemaUndo::Grammar(name.clone(), prev));
        }
        if self.non_mod_block_depth == 0 {
            if let Some(frame) = self.module_frames.last_mut() {
                frame.local_bound_names.insert(name);
            }
        }
    }

    pub(super) fn set_local_module(&mut self, name: String, schemas: Arc<ModuleGrammarSchemas>) {
        let record_undo = self.should_record_undo();
        if let Some(prev_gram) = self.grammar_schemas.remove(&name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Grammar(name.clone(), Some(prev_gram)));
            }
        }
        let prev = self.module_grammars.insert(name.clone(), schemas);
        if record_undo {
            self.schema_undo.push(SchemaUndo::Module(name.clone(), prev));
        }
        if self.non_mod_block_depth == 0 {
            if let Some(frame) = self.module_frames.last_mut() {
                frame.local_bound_names.insert(name);
            }
        }
    }

    pub(super) fn shadow_local_value(&mut self, name: &str) {
        if !self.has_active_schemas() {
            return;
        }
        let record_undo = self.should_record_undo();
        if let Some(prev_gram) = self.grammar_schemas.remove(name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Grammar(name.to_string(), Some(prev_gram)));
            }
        }
        if let Some(prev_mod) = self.module_grammars.remove(name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Module(name.to_string(), Some(prev_mod)));
            }
        }
        if self.non_mod_block_depth == 0 {
            if let Some(frame) = self.module_frames.last_mut() {
                frame.local_bound_names.remove(name);
            }
        }
    }

    pub(super) fn shadow_symbol(&mut self, sym: SharedSymbol) {
        if !self.has_active_schemas() {
            return;
        }
        let Some(name) = self.symbol_names.get(sym.0).map(String::as_str) else {
            return;
        };
        let record_undo = self.non_mod_block_depth > 0 || self.module_frames.len() > 1;
        if let Some(prev_gram) = self.grammar_schemas.remove(name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Grammar(name.to_string(), Some(prev_gram)));
            }
        }
        if let Some(prev_mod) = self.module_grammars.remove(name) {
            if record_undo {
                self.schema_undo
                    .push(SchemaUndo::Module(name.to_string(), Some(prev_mod)));
            }
        }
        if self.non_mod_block_depth == 0 {
            if let Some(frame) = self.module_frames.last_mut() {
                frame.local_bound_names.remove(name);
            }
        }
    }

    pub(super) fn shadow_pattern_symbols(&mut self, pat: &Pattern<SharedSymbol>) {
        if !self.has_active_schemas() {
            return;
        }
        match pat {
            Pattern::Wildcard | Pattern::Lit(_) => return,
            Pattern::Symbol(sym) => {
                self.shadow_symbol(*sym);
                return;
            }
            _ => {}
        }
        let mut stack = vec![pat];
        while let Some(cur) = stack.pop() {
            match cur {
                Pattern::Symbol(sym) => {
                    self.shadow_symbol(*sym);
                }
                Pattern::As(alias, inner) => {
                    self.shadow_symbol(alias.item);
                    stack.push(&inner.item);
                }
                Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
                    stack.push(&inner.item);
                }
                Pattern::Tuple(elems) | Pattern::Or(elems) => {
                    for e in elems {
                        stack.push(&e.item);
                    }
                }
                Pattern::List { head, rest } => {
                    for e in head {
                        stack.push(&e.item);
                    }
                    if let Some(r) = rest {
                        stack.push(&r.item);
                    }
                }
                Pattern::Record { fields, .. } => {
                    for (_, p) in fields {
                        stack.push(&p.item);
                    }
                }
                Pattern::Wildcard | Pattern::Lit(_) => {}
            }
        }
    }

    pub(super) fn unwind_schema_undo(&mut self, mark: usize) {
        while self.schema_undo.len() > mark {
            match self.schema_undo.pop().unwrap() {
                SchemaUndo::Grammar(name, Some(prev)) => {
                    self.grammar_schemas.insert(name, prev);
                }
                SchemaUndo::Grammar(name, None) => {
                    self.grammar_schemas.remove(&name);
                }
                SchemaUndo::Module(name, Some(prev)) => {
                    self.module_grammars.insert(name, prev);
                }
                SchemaUndo::Module(name, None) => {
                    self.module_grammars.remove(&name);
                }
            }
        }
    }

    /// Bills `schema_budget` for sharing a [`GrammarRuleSchemas`] handle and
    /// returns an O(1) `Arc`-shared clone.
    pub(super) fn bill_grammar_schema(
        &mut self,
        gs: &GrammarRuleSchemas,
        span: &Span,
    ) -> Result<GrammarRuleSchemas, Syntax> {
        let cost = grammar_rules_cost_capped(gs, self.schema_budget.saturating_add(1));
        self.debit_schema_budget(cost, span)?;
        Ok(Arc::clone(gs))
    }

    /// Bills `schema_budget` for sharing a [`ModuleGrammarSchemas`] handle and
    /// returns an O(1) `Arc`-shared clone.
    pub(super) fn bill_module_schemas(
        &mut self,
        ms: &Arc<ModuleGrammarSchemas>,
        span: &Span,
    ) -> Result<Arc<ModuleGrammarSchemas>, Syntax> {
        let cap = self.schema_budget.saturating_add(1);
        let cost = ms.cost_capped(cap, 0).unwrap_or(cap);
        self.debit_schema_budget(cost, span)?;
        Ok(Arc::clone(ms))
    }

    pub(super) fn finish_module_frame(
        &mut self,
        frame: ModuleSchemaFrame,
        span: &Span,
    ) -> Result<ModuleGrammarSchemas, Syntax> {
        let mut out = ModuleGrammarSchemas::default();
        let explicit_pub = frame.is_private_by_default || frame.has_pub;
        let entries: Vec<(String, String)> = if explicit_pub {
            frame
                .pub_entries
                .into_iter()
                .filter(|(local, _)| frame.local_bound_names.contains(local))
                .collect()
        } else {
            let mut bound: Vec<String> = frame.local_bound_names.into_iter().collect();
            bound.sort();
            bound
                .into_iter()
                .map(|name| (name.clone(), name))
                .collect()
        };
        for (local_name, exported_name) in entries {
            if let Some(gs) = self.grammar_schemas.get(&local_name).map(Arc::clone) {
                let shared = self.bill_grammar_schema(&gs, span)?;
                out.nested.remove(&exported_name);
                out.grammars.insert(exported_name, shared);
            } else if let Some(ms) = self
                .module_grammars
                .get(&local_name)
                .filter(|m| !m.is_empty())
                .map(Arc::clone)
            {
                let shared = self.bill_module_schemas(&ms, span)?;
                out.grammars.remove(&exported_name);
                out.nested.insert(exported_name, shared);
            }
        }
        Ok(out)
    }

    pub(super) fn lookup_grammar_schema(&self, path: &[&str]) -> Option<&GrammarRuleSchemas> {
        let (&first, rest) = path.split_first()?;
        if rest.is_empty() {
            return self.grammar_schemas.get(first);
        }
        let mut cur = self.module_grammars.get(first)?;
        for &seg in &rest[..rest.len() - 1] {
            cur = cur.nested.get(seg)?;
        }
        cur.grammars.get(*rest.last()?)
    }

    pub(super) fn lookup_module_grammars(
        &self,
        path: &[&str],
    ) -> Option<&Arc<ModuleGrammarSchemas>> {
        let (&first, rest) = path.split_first()?;
        let mut cur = self.module_grammars.get(first)?;
        for &seg in rest {
            cur = cur.nested.get(seg)?;
        }
        Some(cur)
    }

    pub(super) fn lookup_use_target(
        &self,
        root: &str,
        path: &[Spanned<String>],
    ) -> Option<&Arc<ModuleGrammarSchemas>> {
        let mut cur = self
            .module_grammars
            .get(root)
            .or_else(|| self.hidden_module_grammars.get(root))?;
        for seg in path {
            cur = cur.nested.get(&seg.item)?;
        }
        Some(cur)
    }

    /// Looks up a grammar schema by dotted path, bills `schema_budget`, and
    /// returns an O(1) `Arc`-shared handle in a single lookup.
    pub(super) fn lookup_and_bill_grammar_schema(
        &mut self,
        path: &[&str],
        span: &Span,
    ) -> Result<Option<GrammarRuleSchemas>, Syntax> {
        let Some(gs) = self.lookup_grammar_schema(path).map(Arc::clone) else {
            return Ok(None);
        };
        self.bill_grammar_schema(&gs, span).map(Some)
    }

    /// Looks up a non-empty module schema tree by dotted path, bills
    /// `schema_budget`, and returns an O(1) `Arc`-shared handle in a single lookup.
    pub(super) fn lookup_and_bill_module_schemas(
        &mut self,
        path: &[&str],
        span: &Span,
    ) -> Result<Option<Arc<ModuleGrammarSchemas>>, Syntax> {
        let Some(ms) = self
            .lookup_module_grammars(path)
            .filter(|m| !m.is_empty())
            .map(Arc::clone)
        else {
            return Ok(None);
        };
        self.bill_module_schemas(&ms, span).map(Some)
    }

    /// Looks up a non-empty `use` target module schema tree, bills
    /// `schema_budget`, and returns an O(1) `Arc`-shared handle in a single lookup.
    pub(super) fn lookup_and_bill_use_target(
        &mut self,
        root: &str,
        path: &[Spanned<String>],
        span: &Span,
    ) -> Result<Option<Arc<ModuleGrammarSchemas>>, Syntax> {
        let Some(ms) = self
            .lookup_use_target(root, path)
            .filter(|m| !m.is_empty())
            .map(Arc::clone)
        else {
            return Ok(None);
        };
        self.bill_module_schemas(&ms, span).map(Some)
    }

    pub(super) fn extract_ast_dotted_path(&self, mut ast: &AST) -> Option<Vec<String>> {
        let mut rev_segs = Vec::new();
        loop {
            match ast {
                AST::Sugar(Sugar::Group(inner)) => ast = &inner.item,
                AST::Base(Base::Field(base, field)) => {
                    rev_segs.push(field.clone());
                    ast = &base.item;
                }
                AST::Base(Base::Symbol(sym)) => {
                    rev_segs.push(self.symbol_name(*sym)?.to_string());
                    rev_segs.reverse();
                    return Some(rev_segs);
                }
                AST::Base(Base::Label(_, name)) => {
                    rev_segs.push(name.clone());
                    rev_segs.reverse();
                    return Some(rev_segs);
                }
                _ => return None,
            }
        }
    }

    fn simple_pattern_symbol(mut pat: &Pattern<SharedSymbol>) -> Option<SharedSymbol> {
        loop {
            match pat {
                Pattern::Symbol(sym) => return Some(*sym),
                Pattern::Typed(inner, _) => pat = &inner.item,
                _ => return None,
            }
        }
    }

    /// Records grammar/module schemas for a single parsed assignment chain
    /// `pats[0] = pats[1] = ... = rhs` (never descending into nested `Assign`
    /// nodes already handled inside `rhs`).
    ///
    /// In KikkoScript, every assignment expression `pat = expr` evaluates to
    /// `()` (`Ty::Unit`), so only the innermost pattern `pats.last()` receives
    /// `rhs`'s value (and grammar/module schema), while every outer target
    /// receives `()` and shadows any prior schema without erasing or
    /// double-charging inner bindings.
    pub(super) fn record_assign_schema(
        &mut self,
        pats: &[Spanned<Pattern<SharedSymbol>>],
        rhs: &Spanned<AST>,
    ) -> Result<(), Syntax> {
        let rhs_key = rhs.span.key();
        let stashed = if self
            .last_expr_schema
            .as_ref()
            .is_some_and(|(k, _)| *k == rhs_key)
        {
            self.last_expr_schema.take().map(|(_, s)| s)
        } else {
            self.last_expr_schema = None;
            None
        };

        if stashed.is_none() && !self.has_active_schemas() {
            return Ok(());
        }

        let Some((innermost_pat, outer_pats)) = pats.split_last() else {
            return Ok(());
        };

        if let Some(expr_schema) = stashed {
            if let Some(sym) = Self::simple_pattern_symbol(&innermost_pat.item) {
                if let Some(name) = self.symbol_name(sym).map(str::to_string) {
                    match expr_schema {
                        ParsedExprSchema::Grammar(gs) => self.set_local_grammar(name, gs),
                        ParsedExprSchema::Module(ms) => self.set_local_module(name, ms),
                    }
                }
            } else {
                self.shadow_pattern_symbols(&innermost_pat.item);
            }
        } else if let Some(path) = self.extract_ast_dotted_path(&rhs.item) {
            let refs: Vec<&str> = path.iter().map(String::as_str).collect();
            if let Some(sym) = Self::simple_pattern_symbol(&innermost_pat.item) {
                if let Some(name) = self.symbol_name(sym).map(str::to_string) {
                    if let Some(gs) = self.lookup_and_bill_grammar_schema(&refs, &rhs.span)? {
                        self.set_local_grammar(name, gs);
                    } else if let Some(ms) =
                        self.lookup_and_bill_module_schemas(&refs, &rhs.span)?
                    {
                        self.set_local_module(name, ms);
                    } else {
                        self.shadow_local_value(&name);
                    }
                }
            } else {
                self.shadow_pattern_symbols(&innermost_pat.item);
            }
        } else {
            self.shadow_pattern_symbols(&innermost_pat.item);
        }

        for pat in outer_pats.iter().rev() {
            self.shadow_pattern_symbols(&pat.item);
        }
        Ok(())
    }

    fn has_semi_between_spans(prev: &Span, curr: &Span) -> bool {
        if !Arc::ptr_eq(prev.source(), curr.source()) {
            return false;
        }
        if prev.macro_origin() != curr.macro_origin() {
            return false;
        }
        crate::compiler::lex::has_top_level_semi_in_range(prev.source(), prev.end(), curr.start())
    }

    pub(super) fn reject_top_level_fn_intersection(ty: &Spanned<TypeExpr>) -> Result<(), Syntax> {
        if ty.item.is_top_level_fn_intersection() {
            return Err(Syntax::error(
                "Bare infix `&` on function declarations is not allowed; write stacked `name :: ...` overload signatures or `name :: multi` with `| pat -> body` clauses",
                &ty.span,
            ));
        }
        Ok(())
    }

    pub(super) fn check_pattern_no_top_level_fn_intersection(
        pat: &Spanned<Pattern<SharedSymbol>>,
    ) -> Result<(), Syntax> {
        match &pat.item {
            Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => Ok(()),
            Pattern::Typed(inner, ty) => {
                Self::reject_top_level_fn_intersection(ty)?;
                Self::check_pattern_no_top_level_fn_intersection(inner)
            }
            Pattern::As(_, inner) | Pattern::Label(_, inner) => {
                Self::check_pattern_no_top_level_fn_intersection(inner)
            }
            Pattern::Tuple(elems) | Pattern::Or(elems) => {
                for elem in elems {
                    Self::check_pattern_no_top_level_fn_intersection(elem)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                for elem in head {
                    Self::check_pattern_no_top_level_fn_intersection(elem)?;
                }
                if let Some(rest_pat) = rest {
                    Self::check_pattern_no_top_level_fn_intersection(rest_pat)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for (_, field_pat) in fields {
                    Self::check_pattern_no_top_level_fn_intersection(field_pat)?;
                }
                Ok(())
            }
        }
    }

    fn factor_stacked_fn_arms(
        arms: Vec<Spanned<TypeExpr>>,
        full_span: Span,
    ) -> Spanned<TypeExpr> {
        if arms.len() < 2 {
            return arms.into_iter().next().unwrap();
        }
        let can_factor = {
            let first_arg = match &arms[0].item {
                TypeExpr::Function {
                    arg,
                    ret,
                    effects: None,
                } if matches!(ret.item, TypeExpr::Function { .. }) => Some(&arg.item),
                _ => None,
            };
            match first_arg {
                Some(a0) => arms[1..].iter().all(|arm| {
                    matches!(
                        &arm.item,
                        TypeExpr::Function {
                            arg,
                            ret,
                            effects: None,
                        } if matches!(ret.item, TypeExpr::Function { .. })
                            && arg.item.eq_ignore_spans(a0)
                    )
                }),
                None => false,
            }
        };
        if !can_factor {
            return Spanned::new(TypeExpr::Intersection(arms), full_span);
        }
        let mut common_arg: Option<Spanned<TypeExpr>> = None;
        let mut inner_rets: Vec<Spanned<TypeExpr>> = Vec::with_capacity(arms.len());
        for arm in arms {
            let arm_span = arm.span;
            match arm.item {
                TypeExpr::Function { arg, ret, .. } => {
                    if common_arg.is_none() {
                        common_arg = Some(*arg);
                    }
                    let mut inner_ret = *ret;
                    inner_ret.span = arm_span;
                    inner_rets.push(inner_ret);
                }
                _ => unreachable!("checked by can_factor"),
            }
        }
        let inner_span = Spanned::build(&inner_rets).unwrap_or_else(|| full_span.clone());
        let factored_ret = Self::factor_stacked_fn_arms(inner_rets, inner_span);
        Spanned::new(
            TypeExpr::Function {
                arg: Box::new(common_arg.unwrap()),
                ret: Box::new(factored_ret),
                effects: None,
            },
            full_span,
        )
    }

    fn combine_stacked_sig_arms(
        sig_name: &str,
        arms: Vec<Spanned<TypeExpr>>,
        full_span: Span,
    ) -> Result<Spanned<TypeExpr>, Syntax> {
        let mut shared_constraints: Option<Vec<crate::construct::tree::TraitConstraint>> = None;
        let mut shared_has_fields: Option<Vec<crate::construct::tree::HasFieldsConstraint>> = None;
        let mut bare_arms: Vec<Spanned<TypeExpr>> = Vec::with_capacity(arms.len());

        for arm in arms {
            let arm_span = arm.span.clone();
            let mut cur_constraints = Vec::new();
            let mut cur_has_fields = Vec::new();
            let mut cur = arm;
            while let TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } = cur.item
            {
                cur_constraints.extend(constraints);
                cur_has_fields.extend(has_fields);
                cur = *ty;
            }
            if !matches!(cur.item, TypeExpr::Function { .. }) {
                return Err(Syntax::error(
                    &format!(
                        "Stacked type signatures for `{}` are only allowed for function overloads (each signature must be a function type `A -> B`)",
                        sig_name
                    ),
                    &arm_span,
                ));
            }
            match &shared_constraints {
                None => {
                    shared_constraints = Some(cur_constraints);
                }
                Some(prev) => {
                    let same = prev.len() == cur_constraints.len()
                        && prev
                            .iter()
                            .zip(cur_constraints.iter())
                            .all(|(a, b)| a.eq_ignore_spans(b));
                    if !same {
                        return Err(Syntax::error(
                            &format!(
                                "Stacked overload signatures for `{}` must declare the same trait constraints on every arm",
                                sig_name
                            ),
                            &arm_span,
                        ));
                    }
                }
            }
            match &shared_has_fields {
                None => {
                    shared_has_fields = Some(cur_has_fields);
                }
                Some(prev) => {
                    let same = prev.len() == cur_has_fields.len()
                        && prev
                            .iter()
                            .zip(cur_has_fields.iter())
                            .all(|(a, b)| a.eq_ignore_spans(b));
                    if !same {
                        return Err(Syntax::error(
                            &format!(
                                "Stacked overload signatures for `{}` must declare the same `has` field constraints on every arm",
                                sig_name
                            ),
                            &arm_span,
                        ));
                    }
                }
            }
            bare_arms.push(Spanned::new(cur.item, arm_span));
        }

        let factored = Self::factor_stacked_fn_arms(bare_arms, full_span.clone());
        let lifted_constraints = shared_constraints.unwrap_or_default();
        let lifted_has_fields = shared_has_fields.unwrap_or_default();
        if lifted_constraints.is_empty() && lifted_has_fields.is_empty() {
            Ok(factored)
        } else {
            Ok(Spanned::new(
                TypeExpr::Constrained {
                    constraints: lifted_constraints,
                    has_fields: lifted_has_fields,
                    ty: Box::new(factored),
                },
                full_span,
            ))
        }
    }

    fn parse_single_sig_type(
        &mut self,
        sig_name: &str,
        ty_tokens: &[Spanned<TokenTree>],
    ) -> Result<Spanned<TypeExpr>, Syntax> {
        let mut ty_idx_cur = Cursor::at(ty_tokens, 0);
        let ty_ast = self.expr_in_type_mode(&mut ty_idx_cur, Prec::None)?;
        let ty_idx = ty_idx_cur.idx;
        if ty_idx < ty_tokens.len() {
            return Err(Syntax::error(
                &format!(
                    "Unexpected trailing tokens in type signature for `{}`",
                    sig_name
                ),
                &ty_tokens[ty_idx].span,
            ));
        }
        let ty_expr =
            TypeExpr::try_from_ast(ty_ast).map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
        Self::reject_top_level_fn_intersection(&ty_expr)?;
        Ok(ty_expr)
    }

    fn cached_is_valid_standalone_sig_line(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        k: usize,
    ) -> bool {
        let key = (lines.as_ptr() as usize, lines.len(), lines[k].span.key(), k);
        if let Some(&cached) = self.standalone_sig_valid_cache.get(&key) {
            return cached;
        }
        let valid = Self::as_standalone_sig_line(&lines[k].item)
            .is_some_and(|(_, toks)| Self::is_valid_standalone_sig_type_at_depth(toks, self.depth));
        self.standalone_sig_valid_cache.insert(key, valid);
        valid
    }

    fn all_stacked_sigs_valid(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        line_i: usize,
        sig_end_i: usize,
    ) -> bool {
        let run_key = (lines.as_ptr() as usize, lines.len(), lines[0].span.key());
        if let Some(state) = self.standalone_sig_run_cache.get(&run_key) {
            let expected_end = state.first_multi.as_ref().map_or(state.run_end, |&(m, _)| m);
            if state.run_start <= line_i && sig_end_i == expected_end {
                if let Some(last_invalid) = state.scanned_last_invalid {
                    return match last_invalid {
                        None => true,
                        Some(bad_k) => line_i > bad_k,
                    };
                }
            }
        }
        let mut found_bad = None;
        for k in (line_i..sig_end_i).rev() {
            if !self.cached_is_valid_standalone_sig_line(lines, k) {
                found_bad = Some(k);
                break;
            }
        }
        if let Some(state) = self.standalone_sig_run_cache.get_mut(&run_key) {
            let expected_end = state.first_multi.as_ref().map_or(state.run_end, |&(m, _)| m);
            if state.run_start <= line_i && sig_end_i == expected_end {
                match found_bad {
                    Some(bad_k) => state.scanned_last_invalid = Some(Some(bad_k)),
                    None if line_i == state.run_start => state.scanned_last_invalid = Some(None),
                    None => {}
                }
            }
        }
        found_bad.is_none()
    }

    #[inline(never)]
    fn parse_multi_decl(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        line_i: usize,
        sig_name: &str,
        multi_span: &Span,
        inline_clauses: &[Spanned<TokenTree>],
    ) -> Result<(Spanned<AST>, usize), Syntax> {
        let first_line = &lines[line_i];
        let name_span = &first_line.item[0].span;

        // Collect `(full_slice, arm_start, arm_end, clause_span)` tuples.
        let mut raw_arms: Vec<(&[Spanned<TokenTree>], usize, usize, Span)> = Vec::new();
        let next_i = if !inline_clauses.is_empty() {
            // Omitted-name form (`name :: multi | pat -> body ...`).
            // Reject mixed omitted-name + recited-name lines in the same block.
            if let Some(next_line) = lines.get(line_i + 1) {
                if !Self::has_semi_between_spans(&first_line.span, &next_line.span) {
                    if let Some((other_name, other_sp, _)) =
                        Self::as_recited_multi_clause_line(&next_line.item)
                    {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot mix omitted-name `| ...` and recited-name `{} | ...` clauses in `{} :: multi`",
                                other_name, sig_name
                            ),
                            other_sp,
                        ));
                    }
                }
            }
            let ranges = control::split_arm_ranges(inline_clauses);
            if ranges.is_empty() {
                return Err(Syntax::error(
                    &format!(
                        "Declaration `{0} :: multi` must be followed by one or more `| pat -> body` clauses",
                        sig_name
                    ),
                    multi_span,
                ));
            }
            for (raw_start, arm_end) in ranges {
                if !matches!(&inline_clauses[raw_start].item, TokenTree::Op(op, _) if op == "|") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected leading `|` to start clause in `{} :: multi`",
                            sig_name
                        ),
                        &inline_clauses[raw_start].span,
                    ));
                }
                let arm_start = raw_start + 1;
                if arm_start >= arm_end {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing `|` with empty clause in `{} :: multi`",
                            sig_name
                        ),
                        &inline_clauses[raw_start].span,
                    ));
                }
                let arm_sp = Spanned::build(&inline_clauses[arm_start..arm_end])
                    .unwrap_or_else(|| first_line.span.clone());
                raw_arms.push((inline_clauses, arm_start, arm_end, arm_sp));
            }
            line_i + 1
        } else {
            // Header `name :: multi` alone on line; expect 1+ contiguous recited-name
            // clauses `name | pat -> body` on immediately following lines (not across `;`).
            let Some(next_line) = lines.get(line_i + 1) else {
                return Err(Syntax::error(
                    &format!(
                        "Declaration `{0} :: multi` must be followed by one or more `| pat -> body` clauses",
                        sig_name
                    ),
                    multi_span,
                ));
            };
            if Self::has_semi_between_spans(&first_line.span, &next_line.span) {
                return Err(Syntax::error(
                    &format!(
                        "Declaration `{0} :: multi` must be followed by one or more `| pat -> body` clauses",
                        sig_name
                    ),
                    multi_span,
                ));
            }
            if Self::as_standalone_sig_line(&next_line.item)
                .is_some_and(|(n, _)| n == sig_name)
                || Self::as_multi_header_line(&next_line.item)
                    .is_some_and(|(n, _, _)| n == sig_name)
            {
                return Err(Syntax::error(
                    &format!(
                        "Cannot combine `multi` with stacked overload signatures for `{}`",
                        sig_name
                    ),
                    multi_span,
                ));
            }
            if Self::as_fn_clause_line(&next_line.item)
                .is_some_and(|(cn, _, _, _)| cn == sig_name)
                || Self::line_binds_name(&next_line.item, sig_name)
            {
                return Err(Syntax::error(
                    &format!(
                        "Declaration `{0} :: multi` requires `| pat -> body` clauses, not `=` equations or bindings",
                        sig_name
                    ),
                    multi_span,
                ));
            }
            let Some((first_rec_name, first_rec_sp, _)) =
                Self::as_recited_multi_clause_line(&next_line.item)
            else {
                return Err(Syntax::error(
                    &format!(
                        "Declaration `{0} :: multi` must be followed by one or more `| pat -> body` clauses",
                        sig_name
                    ),
                    multi_span,
                ));
            };
            if first_rec_name != sig_name {
                return Err(Syntax::error(
                    &format!(
                        "Recited clause name `{}` does not match `{} :: multi`",
                        first_rec_name, sig_name
                    ),
                    first_rec_sp,
                ));
            }

            let mut end_i = line_i + 2;
            while end_i < lines.len()
                && !Self::has_semi_between_spans(&lines[end_i - 1].span, &lines[end_i].span)
            {
                match Self::as_recited_multi_clause_line(&lines[end_i].item) {
                    Some((cn, _, _)) if cn == sig_name => end_i += 1,
                    Some((other_name, other_sp, _)) => {
                        return Err(Syntax::error(
                            &format!(
                                "Recited clause name `{}` does not match `{} :: multi`",
                                other_name, sig_name
                            ),
                            other_sp,
                        ));
                    }
                    None => break,
                }
            }

            for rec_line in &lines[line_i + 1..end_i] {
                let clause_slice = &rec_line.item[1..];
                let ranges = control::split_arm_ranges(clause_slice);
                if ranges.is_empty() {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a `| pat -> body` clause after `{} |`",
                            sig_name
                        ),
                        &rec_line.span,
                    ));
                }
                for &(raw_start, arm_end) in &ranges {
                    if !matches!(&clause_slice[raw_start].item, TokenTree::Op(op, _) if op == "|") {
                        return Err(Syntax::error(
                            &format!(
                                "Expected leading `|` to start clause in `{} :: multi`",
                                sig_name
                            ),
                            &clause_slice[raw_start].span,
                        ));
                    }
                    if raw_start + 1 >= arm_end {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected trailing `|` with empty clause in `{} :: multi`",
                                sig_name
                            ),
                            &clause_slice[raw_start].span,
                        ));
                    }
                }
                if ranges.len() > 1 {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot mix recited-name `{0} | ...` and omitted-name `| ...` clauses in `{0} :: multi`",
                            sig_name
                        ),
                        &clause_slice[ranges[1].0].span,
                    ));
                }
                let (raw_start, arm_end) = ranges[0];
                raw_arms.push((clause_slice, raw_start + 1, arm_end, rec_line.span.clone()));
            }
            end_i
        };

        type MultiClauseTuple = (
            Vec<Spanned<Pattern<SharedSymbol>>>,
            Option<Spanned<AST>>,
            Spanned<AST>,
            Span,
        );
        let mut parsed_clauses: Vec<MultiClauseTuple> = Vec::with_capacity(raw_arms.len());
        let mut expected_arity: Option<usize> = None;

        for (full_slice, arm_start, arm_end, clause_span) in raw_arms {
            let slice = &full_slice[arm_start..arm_end];
            let Some(arrow_rel) = slice
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
            else {
                return Err(Syntax::error(
                    &format!(
                        "Expected a `| pat -> body` clause in `{} :: multi`",
                        sig_name
                    ),
                    &clause_span,
                ));
            };
            if arrow_rel == 0 || arrow_rel + 1 >= slice.len() {
                return Err(Syntax::error(
                    &format!(
                        "Expected a `| pat -> body` clause in `{} :: multi`",
                        sig_name
                    ),
                    &clause_span,
                ));
            }
            let arrow_abs = arm_start + arrow_rel;
            if let Some(guard_tok) = slice[..arrow_rel]
                .iter()
                .find(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
            {
                return Err(Syntax::error(
                    &format!(
                        "Pattern guards (`if` / `where`) are not supported under `{0} :: multi`; use stacked `{0} :: ...` overload signatures with `match` instead",
                        sig_name
                    ),
                    &guard_tok.span,
                ));
            }

            let pat_slice = &full_slice[arm_start..arrow_abs];
            let mut pat_cur = Cursor::new(pat_slice);
            let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
            if !pat_cur.is_eof() {
                return Err(Syntax::error(
                    &format!("Unexpected token in parameter pattern of `{}`", sig_name),
                    &pat_slice[pat_cur.idx].span,
                ));
            }
            let pats = self.extract_fn_clause_params(pat_ast)?;
            if self.depth + pats.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &clause_span,
                ));
            }
            match expected_arity {
                None => expected_arity = Some(pats.len()),
                Some(arity) if arity != pats.len() => {
                    let absorbed_ctor = pats
                        .iter()
                        .chain(parsed_clauses.iter().flat_map(|(ps, _, _, _)| ps.iter()))
                        .find_map(|p| match &p.item {
                            Pattern::Label(tag, inner)
                                if !matches!(inner.item, Pattern::Lit(Lit::Unit))
                                    || inner.span != p.span =>
                            {
                                Some(tag.as_str())
                            }
                            _ => None,
                        });
                    let hint = match absorbed_ctor {
                        Some(tag) => format!(
                            " (hint: bare constructor `{0}` absorbs the following parameter in a multi-argument clause; parenthesize nullary constructors as `({0})`)",
                            tag
                        ),
                        None => String::new(),
                    };
                    return Err(Syntax::error(
                        &format!(
                            "All clauses of `{}` must have the same number of parameters (expected {}, found {}){}",
                            sig_name,
                            arity,
                            pats.len(),
                            hint
                        ),
                        &clause_span,
                    ));
                }
                _ => {}
            }

            let body = self.with_lexical_schema_scope(|p| {
                for pat in &pats {
                    p.shadow_pattern_symbols(&pat.item);
                }
                let mut rhs_cur = Cursor::at(&full_slice[..arm_end], arrow_abs + 1);
                let body = p.expr_in_slice(&mut rhs_cur, Prec::None)?;
                if rhs_cur.idx < arm_end {
                    return Err(Syntax::error(
                        &format!("Unexpected trailing token in body of `{}`", sig_name),
                        &full_slice[rhs_cur.idx].span,
                    ));
                }
                Ok(body)
            })?;
            parsed_clauses.push((pats, None, body, clause_span));
        }

        let arity = expected_arity.unwrap_or(1);
        let end_span = &lines[next_i - 1].span;
        let full_span = Span::combine(&first_line.span, end_span);
        let fn_body =
            self.lower_fn_clauses_body(name_span, &full_span, arity, parsed_clauses, true);
        let fn_sym = self.intern_user_symbol(sig_name, name_span)?;
        let base_pat = Spanned::new(Pattern::Symbol(fn_sym), name_span.clone());
        let ty_expr = Spanned::new(TypeExpr::InferIntersection, multi_span.clone());
        let pat_span = Span::combine(name_span, multi_span);
        let lhs_pat = Spanned::new(
            Pattern::Typed(Box::new(base_pat), Box::new(ty_expr)),
            pat_span,
        );
        self.shadow_local_value(sig_name);
        let assign = Spanned::new(
            AST::Base(Base::Assign(Box::new(lhs_pat), Box::new(fn_body))),
            full_span,
        );
        Ok((assign, next_i))
    }

    #[inline(never)]
    fn parse_block_try_sig_line(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        line_i: usize,
        sig_name: &str,
        ty_tokens: &[Spanned<TokenTree>],
    ) -> Result<Option<(Spanned<AST>, usize)>, Syntax> {
        let first_line = &lines[line_i];
        let run_key = (lines.as_ptr() as usize, lines.len(), lines[0].span.key());
        let (sig_end_i, first_multi, has_semi_after_run) =
            if let Some(state) = self.standalone_sig_run_cache.get(&run_key) {
                if state.run_start <= line_i && line_i < state.run_end {
                    (
                        state.run_end,
                        state.first_multi.clone(),
                        state.has_semi_after_run,
                    )
                } else {
                    let mut end = line_i + 1;
                    let mut first_multi: Option<(usize, Span)> = None;
                    let mut has_semi_after_run = false;
                    while end < lines.len() {
                        if Self::has_semi_between_spans(&lines[end - 1].span, &lines[end].span) {
                            has_semi_after_run = true;
                            break;
                        }
                        if let Some((n, multi_sp, _)) = Self::as_multi_header_line(&lines[end].item)
                        {
                            if n == sig_name {
                                first_multi = Some((end, multi_sp.clone()));
                                end += 1;
                                break;
                            }
                        }
                        if Self::as_standalone_sig_line(&lines[end].item)
                            .is_some_and(|(n, _)| n == sig_name)
                        {
                            end += 1;
                            continue;
                        }
                        break;
                    }
                    self.standalone_sig_run_cache.insert(
                        run_key,
                        StandaloneSigRunState {
                            run_start: line_i,
                            run_end: end,
                            scanned_last_invalid: None,
                            first_multi: first_multi.clone(),
                            has_semi_after_run,
                        },
                    );
                    (end, first_multi, has_semi_after_run)
                }
            } else {
                let mut end = line_i + 1;
                let mut first_multi: Option<(usize, Span)> = None;
                let mut has_semi_after_run = false;
                while end < lines.len() {
                    if Self::has_semi_between_spans(&lines[end - 1].span, &lines[end].span) {
                        has_semi_after_run = true;
                        break;
                    }
                    if let Some((n, multi_sp, _)) = Self::as_multi_header_line(&lines[end].item) {
                        if n == sig_name {
                            first_multi = Some((end, multi_sp.clone()));
                            end += 1;
                            break;
                        }
                    }
                    if Self::as_standalone_sig_line(&lines[end].item)
                        .is_some_and(|(n, _)| n == sig_name)
                    {
                        end += 1;
                        continue;
                    }
                    break;
                }
                self.standalone_sig_run_cache.insert(
                    run_key,
                    StandaloneSigRunState {
                        run_start: line_i,
                        run_end: end,
                        scanned_last_invalid: None,
                        first_multi: first_multi.clone(),
                        has_semi_after_run,
                    },
                );
                (end, first_multi, has_semi_after_run)
            };
        let is_stacked = sig_end_i > line_i + 1;

        if is_stacked {
            if let Some((m_idx, multi_sp)) = first_multi {
                if m_idx >= line_i {
                    if !self.cached_is_valid_standalone_sig_line(lines, line_i) {
                        return Ok(None);
                    }
                    let all_before_multi_valid = self.all_stacked_sigs_valid(lines, line_i, m_idx);
                    if all_before_multi_valid {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot combine `multi` with stacked overload signatures for `{}`",
                                sig_name
                            ),
                            &multi_sp,
                        ));
                    }
                    return Ok(None);
                }
            }
        }

        let Some(next_line) = lines.get(sig_end_i) else {
            if is_stacked && self.all_stacked_sigs_valid(lines, line_i, sig_end_i) {
                return Err(Syntax::error(
                    &format!(
                        "Stacked type signatures for `{}` must be immediately followed by a definition of `{}`",
                        sig_name, sig_name
                    ),
                    &first_line.span,
                ));
            }
            return Ok(None);
        };

        if has_semi_after_run {
            if is_stacked && self.all_stacked_sigs_valid(lines, line_i, sig_end_i) {
                return Err(Syntax::error(
                    &format!(
                        "Stacked type signatures for `{}` must be immediately followed by a definition of `{}`",
                        sig_name, sig_name
                    ),
                    &first_line.span,
                ));
            }
            return Ok(None);
        }

        let is_clauses = Self::as_fn_clause_line(&next_line.item)
            .is_some_and(|(clause_name, _, _, _)| clause_name == sig_name);
        let is_bind = !is_clauses && Self::line_binds_name(&next_line.item, sig_name);

        if !is_clauses && !is_bind {
            if is_stacked && self.all_stacked_sigs_valid(lines, line_i, sig_end_i) {
                return Err(Syntax::error(
                    &format!(
                        "Stacked type signatures for `{}` must be immediately followed by a definition of `{}`",
                        sig_name, sig_name
                    ),
                    &first_line.span,
                ));
            }
            return Ok(None);
        }

        let ty_expr = if is_stacked {
            let mut arms = Vec::with_capacity(sig_end_i - line_i);
            for sig_line in &lines[line_i..sig_end_i] {
                let (_, arm_tokens) = Self::as_standalone_sig_line(&sig_line.item)
                    .expect("checked in stacked signature loop");
                arms.push(self.parse_single_sig_type(sig_name, arm_tokens)?);
            }
            let full_sig_span =
                Span::combine(&arms.first().unwrap().span, &arms.last().unwrap().span);
            Self::combine_stacked_sig_arms(sig_name, arms, full_sig_span)?
        } else {
            self.parse_single_sig_type(sig_name, ty_tokens)?
        };

        if is_clauses {
            let mut end_i = sig_end_i + 1;
            while end_i < lines.len()
                && !Self::has_semi_between_spans(&lines[end_i - 1].span, &lines[end_i].span)
                && Self::as_fn_clause_line(&lines[end_i].item)
                    .is_some_and(|(cn, _, _, _)| cn == sig_name)
            {
                end_i += 1;
            }
            let merged = self.build_fn_clauses_with_mode(
                sig_name,
                &first_line.span,
                Some(&first_line.item[0].span),
                &next_line.item[0].span,
                Some(ty_expr),
                &lines[sig_end_i..end_i],
                false,
            )?;
            return Ok(Some((merged, end_i)));
        }

        let next_expr = self.expr_in_slice(&mut Cursor::new(&next_line.item), Prec::None)?;
        let combined_span = Span::combine(&first_line.span, &next_expr.span);
        let merged = match next_expr.item.into_parts() {
            crate::construct::tree::AstParts::Base(Base::Assign(pat, rhs)) => {
                let pat_span = Span::combine(&first_line.item[0].span, &pat.span);
                let typed_pat = Spanned::new(Pattern::Typed(pat, Box::new(ty_expr)), pat_span);
                Spanned::new(
                    AST::Base(Base::Assign(Box::new(typed_pat), rhs)),
                    combined_span,
                )
            }
            crate::construct::tree::AstParts::Base(Base::DeclareMut(pat, rhs)) => {
                if is_stacked {
                    return Err(Syntax::error(
                        &format!(
                            "Stacked function overload signatures are not allowed on `mut` binding `{}`",
                            sig_name
                        ),
                        &first_line.span,
                    ));
                }
                let pat_span = Span::combine(&first_line.item[0].span, &pat.span);
                let typed_pat = Spanned::new(Pattern::Typed(pat, Box::new(ty_expr)), pat_span);
                Spanned::new(
                    AST::Base(Base::DeclareMut(Box::new(typed_pat), rhs)),
                    combined_span,
                )
            }
            _ => unreachable!("checked by line_binds_name"),
        };
        Ok(Some((merged, sig_end_i + 1)))
    }

    #[inline(never)]
    fn wrap_block_phasers(
        phasers: Vec<control::BlockPhaser>,
        expressions: Vec<Spanned<AST>>,
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if expressions.is_empty() {
            let last = phasers.last().unwrap();
            return Err(Syntax::error(
                &format!(
                    "Expected at least one body expression after top-of-block phaser `{}`",
                    last.kw_name()
                ),
                last.kw_span(),
            ));
        }

        let body_span = match (expressions.first(), expressions.last()) {
            (Some(first), Some(last)) if first.span.same_source(&last.span) => {
                Span::combine(&first.span, &last.span)
            }
            (Some(first), _) => first.span.clone(),
            _ => span.clone(),
        };
        let mut wrapped = Spanned::new(AST::Base(Base::Block(expressions)), body_span);

        for phaser in phasers.into_iter().rev() {
            let full_span = if phaser.kw_span().same_source(span) {
                Span::combine(phaser.kw_span(), span)
            } else {
                span.clone()
            };
            wrapped = match phaser {
                control::BlockPhaser::Restart { arms, .. } => Spanned::new(
                    AST::Base(Base::Restart {
                        body: Box::new(wrapped),
                        arms,
                    }),
                    full_span,
                ),
                control::BlockPhaser::Handle {
                    cap_binding, arms, ..
                } => Spanned::new(
                    AST::Base(Base::Handle {
                        body: Box::new(wrapped),
                        arms,
                        cap_binding: cap_binding.map(Box::new),
                    }),
                    full_span,
                ),
            };
        }

        Ok(wrapped)
    }

    #[inline(never)]
    pub(super) fn parse_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        self.with_lexical_schema_scope(|p| p.parse_block_in_current_frame(lines, span))
    }

    #[inline(never)]
    pub(super) fn parse_block_in_current_frame(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut phasers = Vec::new();
        let mut idx = 0usize;
        while idx < lines.len() && Self::block_phaser_keyword(&lines[idx].item).is_some() {
            if self.depth + phasers.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &lines[idx].item[0].span,
                ));
            }
            phasers.push(self.parse_block_phaser(&lines[idx].item)?);
            idx += 1;
        }

        let mut expressions = Vec::with_capacity(lines.len().saturating_sub(idx));
        let mut line_i = idx;
        while line_i < lines.len() {
            let line = &lines[line_i];
            if let Some(kw) = Self::block_phaser_keyword(&line.item) {
                return Err(Syntax::error(
                    &format!(
                        "Block phaser `{}` must appear at the top of its enclosing `do ... end` block before regular statements",
                        kw
                    ),
                    &line.item[0].span,
                ));
            }
            if let Some((sig_name, multi_span, inline_clauses)) =
                Self::as_multi_header_line(&line.item)
            {
                let (merged, next_i) = self.parse_multi_decl(
                    lines,
                    line_i,
                    sig_name,
                    multi_span,
                    inline_clauses,
                )?;
                expressions.push(merged);
                line_i = next_i;
                continue;
            }
            if let Some((sig_name, ty_tokens)) = Self::as_standalone_sig_line(&line.item) {
                if let Some((merged, next_i)) =
                    self.parse_block_try_sig_line(lines, line_i, sig_name, ty_tokens)?
                {
                    expressions.push(merged);
                    line_i = next_i;
                    continue;
                }
            }
            if let Some((clause_name, _, _, _)) = Self::as_fn_clause_line(&line.item) {
                let mut end_i = line_i + 1;
                while end_i < lines.len()
                    && !Self::has_semi_between_spans(&lines[end_i - 1].span, &lines[end_i].span)
                    && Self::as_fn_clause_line(&lines[end_i].item)
                        .is_some_and(|(cn, _, _, _)| cn == clause_name)
                {
                    end_i += 1;
                }
                let fn_def = self.build_fn_clauses(
                    clause_name,
                    &line.span,
                    &line.item[0].span,
                    None,
                    &lines[line_i..end_i],
                )?;
                expressions.push(fn_def);
                line_i = end_i;
                continue;
            }
            expressions.push(self.expr_in_slice(&mut Cursor::new(&line.item), Prec::None)?);
            line_i += 1;
        }

        if phasers.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::Block(expressions)), span.clone()));
        }
        Self::wrap_block_phasers(phasers, expressions, span)
    }

    pub(crate) fn as_multi_header_line(
        tokens: &[Spanned<TokenTree>],
    ) -> Option<(&str, &Span, &[Spanned<TokenTree>])> {
        if tokens.len() < 3 {
            return None;
        }
        let TokenTree::Iden(name) = &tokens[0].item else {
            return None;
        };
        if !crate::construct::token::is_valid_sig_binding_name(name) {
            return None;
        }
        if !matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "::") {
            return None;
        }
        if !matches!(&tokens[2].item, TokenTree::Iden(kw) if kw == "multi") {
            return None;
        }
        if tokens.len() == 3 {
            return Some((name.as_str(), &tokens[2].span, &tokens[3..]));
        }
        if matches!(&tokens[3].item, TokenTree::Op(op, _) if op == "|") {
            return Some((name.as_str(), &tokens[2].span, &tokens[3..]));
        }
        None
    }

    pub(crate) fn as_recited_multi_clause_line(
        tokens: &[Spanned<TokenTree>],
    ) -> Option<(&str, &Span, &[Spanned<TokenTree>])> {
        if tokens.len() < 2 {
            return None;
        }
        let TokenTree::Iden(name) = &tokens[0].item else {
            return None;
        };
        if !crate::construct::token::is_valid_sig_binding_name(name) {
            return None;
        }
        if !matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "|") {
            return None;
        }
        Some((name.as_str(), &tokens[0].span, &tokens[1..]))
    }

    pub(crate) fn as_standalone_sig_line(
        tokens: &[Spanned<TokenTree>],
    ) -> Option<(&str, &[Spanned<TokenTree>])> {
        if tokens.len() < 3 {
            return None;
        }
        let TokenTree::Iden(name) = &tokens[0].item else {
            return None;
        };
        if !crate::construct::token::is_valid_sig_binding_name(name) {
            return None;
        }
        if !matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "::") {
            return None;
        }
        if tokens[2..]
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "=" || op == ":="))
        {
            return None;
        }
        Some((name.as_str(), &tokens[2..]))
    }

    /// Attempts to parse `ty_tokens` in strict type-annotation mode as a valid
    /// complete [`TypeExpr`] with no trailing tokens (used by the REPL to
    /// distinguish standalone `f :: T` signatures from value-space lambdas like
    /// `x :: Int -> x + 1`).
    pub(crate) fn is_valid_standalone_sig_type(ty_tokens: &[Spanned<TokenTree>]) -> bool {
        Self::is_valid_standalone_sig_type_at_depth(ty_tokens, 0)
    }

    /// Like [`Self::is_valid_standalone_sig_type`], seeding the speculative
    /// parser's nesting depth with `start_depth` so deeply nested probes cannot
    /// reset `MAX_PARSE_DEPTH`.
    pub(crate) fn is_valid_standalone_sig_type_at_depth(
        ty_tokens: &[Spanned<TokenTree>],
        start_depth: usize,
    ) -> bool {
        if ty_tokens.is_empty() {
            return false;
        }
        if start_depth >= MAX_PARSE_DEPTH {
            return false;
        }
        let mut parser = Parser {
            symbols: HashMap::new(),
            symbol_names: Vec::new(),
            depth: start_depth,
            in_type_expr: false,
            in_pattern: false,
            placeholder_ctx: None,
            synth_counter: 0,
            grammar_schemas: HashMap::new(),
            module_grammars: HashMap::new(),
            hidden_module_grammars: HashMap::new(),
            module_frames: Vec::new(),
            non_mod_block_depth: 0,
            schema_undo: Vec::new(),
            last_expr_schema: None,
            schema_budget: MAX_GRAMMAR_SCHEMA_BUDGET,
            standalone_sig_valid_cache: HashMap::new(),
            standalone_sig_run_cache: HashMap::new(),
            owner_block_cache: OwnerBlockCache::default(),
            grammar_body_eligible_cache: HashMap::new(),
            next_slice_id: 1,
            cur_slice_id: 0,
        };
        let mut cur = Cursor::at(ty_tokens, 0);
        let Ok(ty_ast) = parser.expr_in_type_mode(&mut cur, Prec::None) else {
            return false;
        };
        if cur.idx < ty_tokens.len() {
            return false;
        }
        TypeExpr::try_from_ast(ty_ast).is_ok()
    }

    fn is_disallowed_pub_prefix(tokens: &[Spanned<TokenTree>]) -> bool {
        if !matches!(tokens.first().map(|t| &t.item), Some(TokenTree::Iden(s)) if s == "pub") {
            return false;
        }
        matches!(
            tokens.get(1).map(|t| &t.item),
            Some(TokenTree::Brace(_))
        ) || matches!(
            tokens.get(1).map(|t| &t.item),
            Some(TokenTree::Iden(kw))
                if matches!(
                    kw.as_str(),
                    "use"
                        | "record"
                        | "type"
                        | "opaque"
                        | "effect"
                        | "trait"
                        | "impl"
                        | "macro"
                        | "grammar"
                        | "mut"
                        | "module"
                )
        ) || (matches!(
            tokens.get(1).map(|t| &t.item),
            Some(TokenTree::Iden(_) | TokenTree::Label(_))
        ) && matches!(
            tokens.get(2).map(|t| &t.item),
            Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
        ))
    }

    fn is_record_decl_start(trees: &[Spanned<TokenTree>], idx: usize) -> bool {
        if !matches!(trees.get(idx + 1).map(|t| &t.item), Some(TokenTree::Label(_))) {
            return false;
        }
        match trees.get(idx + 2).map(|t| &t.item) {
            Some(TokenTree::Op(op, _)) if op == "=" => true,
            Some(TokenTree::List(_)) => {
                matches!(trees.get(idx + 3).map(|t| &t.item), Some(TokenTree::Op(op, _)) if op == "=")
            }
            Some(TokenTree::Brace(lines)) => lines.iter().any(|l| {
                l.item
                    .iter()
                    .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "::"))
            }),
            _ => false,
        }
    }

    fn line_binds_name(tokens: &[Spanned<TokenTree>], name: &str) -> bool {
        if tokens.len() >= 3
            && matches!(&tokens[0].item, TokenTree::Iden(s) if s == name)
            && matches!(&tokens[1].item, TokenTree::Op(op, _) if op == "=")
        {
            return true;
        }
        if tokens.len() >= 4
            && matches!(&tokens[0].item, TokenTree::Iden(s) if s == "mut")
            && matches!(&tokens[1].item, TokenTree::Iden(s) if s == name)
            && matches!(&tokens[2].item, TokenTree::Op(op, _) if op == "=")
        {
            return true;
        }
        false
    }

    /// Detects a function equation line of the form:
    /// `name pat1 [pat2 ...] [if guard] = body`
    pub(super) fn as_fn_clause_line(tokens: &[Spanned<TokenTree>]) -> Option<FnClauseParts<'_>> {
        Self::as_fn_clause_line_at(tokens, 0)
    }

    /// Detects a function equation starting at `entry_start` inside `line`
    /// while preserving `&line[..eq_abs]` for guard parsing and `line` with
    /// `eq_abs + 1` for RHS parsing so pre-`=` and pre-comma prefixes remain
    /// visible to [`Self::cur_allows_grammar_header`].
    pub(super) fn as_fn_clause_line_at(
        line: &[Spanned<TokenTree>],
        entry_start: usize,
    ) -> Option<FnClauseParts<'_>> {
        let tokens = line.get(entry_start..)?;
        if tokens.len() < 4 {
            return None;
        }
        if matches!(
            &tokens[1].item,
            TokenTree::Op(op, _) if matches!(op.as_str(), "=" | ":=" | "::" | ",")
        ) || matches!(&tokens[1].item, TokenTree::Iden(s) if s == "as")
        {
            return None;
        }
        let TokenTree::Iden(name) = &tokens[0].item else {
            return None;
        };
        if Self::is_disallowed_pub_prefix(tokens) {
            return None;
        }
        if name == "_"
            || ResIden::try_new(name).is_some()
            || matches!(
                name.as_str(),
                "else"
                    | "and"
                    | "or"
                    | "mod"
                    | "rem"
                    | "with"
                    | "do"
                    | "end"
                    | "as"
                    | "record"
                    | "opaque"
                    | "grammar"
            )
        {
            return None;
        }
        let eq_rel = tokens
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))?;
        if eq_rel < 2 || eq_rel + 1 >= tokens.len() {
            return None;
        }
        let eq_abs = entry_start + eq_rel;
        let lhs_tokens = &tokens[1..eq_rel];
        let if_rel = lhs_tokens
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"));
        let (pat_slice, guard_ctx) = match if_rel {
            Some(rel) => {
                if rel == 0 || rel + 1 >= lhs_tokens.len() {
                    return None;
                }
                let guard_abs = entry_start + 1 + rel;
                (&lhs_tokens[..rel], Some((&line[..eq_abs], guard_abs + 1)))
            }
            None => (lhs_tokens, None),
        };
        for tok in pat_slice {
            match &tok.item {
                TokenTree::Op(op, spacing)
                    if !((op == "-" || op == "+")
                        && (spacing.is_prefix() || spacing.is_synthetic())) =>
                {
                    return None
                }
                TokenTree::Iden(s)
                    if matches!(s.as_str(), "and" | "or" | "mod" | "rem" | "else") =>
                {
                    return None
                }
                _ => {}
            }
        }
        Some((name.as_str(), pat_slice, guard_ctx, (line, eq_abs + 1)))
    }

    /// Lowers one or more contiguous function clauses (`f pat... [if g] = body`)
    /// into the RHS lambda/match expression (shared by block definitions and
    /// `impl` method equations).
    pub(super) fn build_fn_clauses_body(
        &mut self,
        fn_name: &str,
        start_span: &Span,
        name_span: &Span,
        clause_entries: &[FnClauseEntry<'_>],
    ) -> Result<(Spanned<AST>, Span), Syntax> {
        self.build_fn_clauses_body_with_mode(fn_name, start_span, name_span, clause_entries, false)
    }

    fn build_fn_clauses_body_with_mode(
        &mut self,
        fn_name: &str,
        start_span: &Span,
        name_span: &Span,
        clause_entries: &[FnClauseEntry<'_>],
        force_match: bool,
    ) -> Result<(Spanned<AST>, Span), Syntax> {
        let mut parsed_clauses = Vec::with_capacity(clause_entries.len());
        let mut expected_arity: Option<usize> = None;

        for entry in clause_entries {
            let (_, pat_slice, guard_ctx, (rhs_line, rhs_start)) =
                Self::as_fn_clause_line_at(entry.line, entry.entry_start)
                    .expect("checked by caller");
            let mut pat_idx = 0;
            let mut pat_idx_cur = Cursor::at(pat_slice, pat_idx);
            let pat_ast = self.parse_refutable_pattern_expr(&mut pat_idx_cur)?;
            pat_idx = pat_idx_cur.idx;
            if pat_idx < pat_slice.len() {
                return Err(Syntax::error(
                    &format!("Unexpected token in parameter pattern of `{}`", fn_name),
                    &pat_slice[pat_idx].span,
                ));
            }
            let pats = self.extract_fn_clause_params(pat_ast)?;
            if self.depth + pats.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &entry.span,
                ));
            }
            match expected_arity {
                None => expected_arity = Some(pats.len()),
                Some(arity) if arity != pats.len() => {
                    let absorbed_ctor = pats
                        .iter()
                        .chain(parsed_clauses.iter().flat_map(|(ps, _, _, _): &(Vec<Spanned<Pattern<SharedSymbol>>>, _, _, _)| ps.iter()))
                        .find_map(|p| match &p.item {
                            Pattern::Label(tag, inner)
                                if !matches!(inner.item, Pattern::Lit(Lit::Unit))
                                    || inner.span != p.span =>
                            {
                                Some(tag.as_str())
                            }
                            _ => None,
                        });
                    let hint = match absorbed_ctor {
                        Some(tag) => format!(
                            " (hint: bare constructor `{0}` absorbs the following parameter in a multi-argument clause; parenthesize nullary constructors as `({0})`)",
                            tag
                        ),
                        None => String::new(),
                    };
                    return Err(Syntax::error(
                        &format!(
                            "All clauses of `{}` must have the same number of parameters (expected {}, found {}){}",
                            fn_name,
                            arity,
                            pats.len(),
                            hint
                        ),
                        &entry.span,
                    ));
                }
                _ => {}
            }
            let (guard, body) = self.with_lexical_schema_scope(|p| {
                for pat in &pats {
                    p.shadow_pattern_symbols(&pat.item);
                }
                let guard = match guard_ctx {
                    Some((guard_line, guard_start)) => {
                        let mut gi_cur = Cursor::at(guard_line, guard_start);
                        let g = p.expr_in_slice(&mut gi_cur, Prec::None)?;
                        if gi_cur.idx < guard_line.len() {
                            return Err(Syntax::error(
                                &format!("Unexpected trailing token in `if` guard of `{}`", fn_name),
                                &guard_line[gi_cur.idx].span,
                            ));
                        }
                        if force_match {
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern guards (`if` / `where`) are not supported under `{0} :: multi`; use stacked `{0} :: ...` overload signatures with `match` instead",
                                    fn_name
                                ),
                                &g.span,
                            ));
                        }
                        Some(g)
                    }
                    None => None,
                };
                let mut rhs_idx_cur = Cursor::at(rhs_line, rhs_start);
                let body = p.expr_in_slice(&mut rhs_idx_cur, Prec::None)?;
                if rhs_idx_cur.idx < rhs_line.len() {
                    return Err(Syntax::error(
                        &format!("Unexpected trailing token in body of `{}`", fn_name),
                        &rhs_line[rhs_idx_cur.idx].span,
                    ));
                }
                Ok((guard, body))
            })?;
            parsed_clauses.push((pats, guard, body, entry.span.clone()));
        }

        let arity = expected_arity.unwrap_or(1);
        let end_span = clause_entries.last().unwrap().span.clone();
        let full_span = Span::combine(start_span, &end_span);
        let fn_body =
            self.lower_fn_clauses_body(name_span, &full_span, arity, parsed_clauses, force_match);
        Ok((fn_body, full_span))
    }

    #[allow(clippy::type_complexity)]
    fn lower_fn_clauses_body(
        &mut self,
        name_span: &Span,
        full_span: &Span,
        arity: usize,
        mut parsed_clauses: Vec<(
            Vec<Spanned<Pattern<SharedSymbol>>>,
            Option<Spanned<AST>>,
            Spanned<AST>,
            Span,
        )>,
        force_match: bool,
    ) -> Spanned<AST> {
        if !force_match
            && parsed_clauses.len() == 1
            && parsed_clauses[0].1.is_none()
            && !parsed_clauses[0].0.iter().any(|p| p.item.contains_or())
        {
            let (pats, _, mut body, _) = parsed_clauses.pop().unwrap();
            for pat in pats.into_iter().rev() {
                let combined = Span::combine(&pat.span, &body.span);
                body = Spanned::new(AST::Lambda(Lambda::new(pat, body)), combined);
            }
            body
        } else if arity == 1 {
            let param_sym = self.intern_symbol("__arg0");
            let scrutinee = Spanned::new(AST::Base(Base::Symbol(param_sym)), name_span.clone());
            let mut arms = Vec::with_capacity(parsed_clauses.len());
            for (mut pats, guard, body, _) in parsed_clauses {
                arms.push(crate::construct::tree::MatchArm {
                    pattern: pats.pop().unwrap(),
                    guard,
                    body,
                });
            }
            let match_node = Spanned::new(
                AST::Base(Base::match_expr(scrutinee, arms)),
                full_span.clone(),
            );
            let param_pat = Spanned::new(Pattern::Symbol(param_sym), name_span.clone());
            Spanned::new(
                AST::Lambda(Lambda::new(param_pat, match_node)),
                full_span.clone(),
            )
        } else {
            let mut param_syms = Vec::with_capacity(arity);
            let mut scrut_items = Vec::with_capacity(arity);
            for i in 0..arity {
                let sym = self.intern_symbol(&format!("__arg{}", i));
                param_syms.push(sym);
                scrut_items.push(Spanned::new(AST::Base(Base::Symbol(sym)), name_span.clone()));
            }
            let scrutinee = Spanned::new(AST::Base(Base::Tuple(scrut_items)), name_span.clone());
            let mut arms = Vec::with_capacity(parsed_clauses.len());
            for (pats, guard, body, clause_sp) in parsed_clauses {
                let pat_sp = Spanned::build(&pats).unwrap_or(clause_sp);
                arms.push(crate::construct::tree::MatchArm {
                    pattern: Spanned::new(Pattern::Tuple(pats), pat_sp),
                    guard,
                    body,
                });
            }
            let mut acc = Spanned::new(
                AST::Base(Base::match_expr(scrutinee, arms)),
                full_span.clone(),
            );
            for sym in param_syms.into_iter().rev() {
                let param_pat = Spanned::new(Pattern::Symbol(sym), name_span.clone());
                acc = Spanned::new(AST::Lambda(Lambda::new(param_pat, acc)), full_span.clone());
            }
            acc
        }
    }

    /// Lowers one or more contiguous function clauses (`f pat... [if g] = body`)
    /// into a single `Assign(f [:: Type], lambda_or_match)` binding.
    fn build_fn_clauses(
        &mut self,
        fn_name: &str,
        start_span: &Span,
        name_span: &Span,
        ty_expr: Option<Spanned<TypeExpr>>,
        clause_lines: &[Spanned<Vec<Spanned<TokenTree>>>],
    ) -> Result<Spanned<AST>, Syntax> {
        self.build_fn_clauses_with_mode(
            fn_name,
            start_span,
            None,
            name_span,
            ty_expr,
            clause_lines,
            false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_fn_clauses_with_mode(
        &mut self,
        fn_name: &str,
        start_span: &Span,
        sig_start_span: Option<&Span>,
        name_span: &Span,
        ty_expr: Option<Spanned<TypeExpr>>,
        clause_lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        force_match: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let entries: Vec<FnClauseEntry<'_>> = clause_lines
            .iter()
            .map(|line| FnClauseEntry {
                line: &line.item,
                entry_start: 0,
                span: line.span.clone(),
            })
            .collect();
        let (fn_body, full_span) = self.build_fn_clauses_body_with_mode(
            fn_name,
            start_span,
            name_span,
            &entries,
            force_match,
        )?;
        let fn_sym = self.intern_user_symbol(fn_name, name_span)?;
        let base_pat = Spanned::new(Pattern::Symbol(fn_sym), name_span.clone());
        let lhs_pat = match ty_expr {
            Some(ty) => {
                let pat_span = match sig_start_span {
                    Some(sig_sp) => Span::combine(sig_sp, name_span),
                    None => Span::combine(name_span, &ty.span),
                };
                Spanned::new(Pattern::Typed(Box::new(base_pat), Box::new(ty)), pat_span)
            }
            None => base_pat,
        };
        self.shadow_local_value(fn_name);
        Ok(Spanned::new(
            AST::Base(Base::Assign(Box::new(lhs_pat), Box::new(fn_body))),
            full_span,
        ))
    }

    /// Splits `tokens` on top-level `,` separators, returning `(start, end)`
    /// index ranges into `tokens`, allowing an optional trailing comma while
    /// rejecting empty leading or consecutive commas.
    pub(super) fn split_strict_top_level_comma_ranges(
        tokens: &[Spanned<TokenTree>],
    ) -> Result<Vec<(usize, usize)>, Syntax> {
        let mut ranges = Vec::new();
        let mut start = 0;
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
                if idx == start {
                    return Err(Syntax::error(
                        "Expected an item before `,`",
                        &tok.span,
                    ));
                }
                ranges.push((start, idx));
                start = idx + 1;
            }
        }
        if start < tokens.len() {
            ranges.push((start, tokens.len()));
        }
        Ok(ranges)
    }

    /// Splits `tokens` on top-level `,` separators, allowing an optional
    /// trailing comma while rejecting empty leading or consecutive commas.
    pub(super) fn split_strict_top_level_commas(
        tokens: &[Spanned<TokenTree>],
    ) -> Result<Vec<&[Spanned<TokenTree>]>, Syntax> {
        Ok(Self::split_strict_top_level_comma_ranges(tokens)?
            .into_iter()
            .map(|(start, end)| &tokens[start..end])
            .collect())
    }

    /// Splits `tokens` on top-level `,` separators, returning non-empty
    /// `(start, end)` index ranges into `tokens`.
    pub(super) fn split_top_level_comma_ranges(
        tokens: &[Spanned<TokenTree>],
    ) -> Vec<(usize, usize)> {
        let mut ranges = Vec::new();
        let mut start = 0;
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
                if idx > start {
                    ranges.push((start, idx));
                }
                start = idx + 1;
            }
        }
        if start < tokens.len() {
            ranges.push((start, tokens.len()));
        }
        ranges
    }

    /// Splits `tokens` on top-level `,` separators.
    pub(super) fn split_top_level_commas(
        tokens: &[Spanned<TokenTree>],
        _in_type_expr: bool,
    ) -> Vec<&[Spanned<TokenTree>]> {
        Self::split_top_level_comma_ranges(tokens)
            .into_iter()
            .map(|(start, end)| &tokens[start..end])
            .collect()
    }

    /// Parses a structural record type `{ field :: Type, ... }` or open row
    /// `{ field :: Type, .. }` when in type annotation mode.
    #[inline(never)]
    fn parse_type_record_brace(
        &mut self,
        mut lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        // Iteratively peel nested single-field `{ k :: { k2 :: ... } }` record
        // type braces in O(1) native stack frames while enforcing `MAX_PARSE_DEPTH`.
        let mut outer_layers: Vec<(Span, String, bool)> = Vec::new();
        let mut cur_span = span.clone();
        loop {
            let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for line in lines {
                entries.extend(Self::split_top_level_commas(&line.item, true));
            }
            if entries.is_empty() {
                let mut acc = Spanned::new(AST::Base(Base::Record(Vec::new())), cur_span);
                while let Some((sp, key, open)) = outer_layers.pop() {
                    let node = if open {
                        AST::Sugar(Sugar::OpenRecord(vec![(key, acc)]))
                    } else {
                        AST::Base(Base::Record(vec![(key, acc)]))
                    };
                    acc = Spanned::new(node, sp);
                }
                return Ok(acc);
            }

            let is_open_tail = entries.last().is_some_and(|last| {
                last.len() == 1 && matches!(&last[0].item, TokenTree::Op(op, _) if op == "..")
            });
            let field_entries = if is_open_tail {
                &entries[..entries.len() - 1]
            } else {
                &entries[..]
            };

            if field_entries.len() == 1 {
                let entry = field_entries[0];
                if entry.len() == 3
                    && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                    && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "::")
                {
                    if let TokenTree::Brace(next_lines) = &entry[2].item {
                        if self.depth + outer_layers.len() + 1 >= MAX_PARSE_DEPTH {
                            return Err(Syntax::error(
                                &format!(
                                    "Maximum expression nesting depth ({}) exceeded",
                                    MAX_PARSE_DEPTH
                                ),
                                &entry[2].span,
                            ));
                        }
                        let key = match &entry[0].item {
                            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                            _ => unreachable!(),
                        };
                        outer_layers.push((cur_span, key, is_open_tail));
                        cur_span = entry[2].span.clone();
                        lines = next_lines;
                        continue;
                    }
                }
            }

            let mut fields = Vec::with_capacity(field_entries.len());
            for entry in field_entries {
                if entry.len() < 3
                    || !matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                    || !matches!(&entry[1].item, TokenTree::Op(op, _) if op == "::")
                {
                    let esp = Spanned::build(entry).unwrap_or_else(|| cur_span.clone());
                    return Err(Syntax::error(
                        "Expected `field :: Type` inside record type annotation (e.g. `{ host :: String, .. }`)",
                        &esp,
                    ));
                }
                let key = match &entry[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    _ => unreachable!(),
                };
                let mut idx = 0;
                let mut idx_cur = Cursor::at(&entry[2..], idx);
                let prev_depth = self.depth;
                self.depth = self.depth.saturating_add(outer_layers.len());
                let val_res = self.expr_in_type_mode(&mut idx_cur, Prec::None);
                self.depth = prev_depth;
                let val = val_res?;
                idx = idx_cur.idx;
                if idx < entry.len() - 2 {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in record field type annotation",
                        &entry[2 + idx].span,
                    ));
                }
                fields.push((key, val));
            }

            let node = if is_open_tail {
                AST::Sugar(Sugar::OpenRecord(fields))
            } else {
                AST::Base(Base::Record(fields))
            };
            let mut acc = Spanned::new(node, cur_span);
            while let Some((sp, key, open)) = outer_layers.pop() {
                let wrap = if open {
                    AST::Sugar(Sugar::OpenRecord(vec![(key, acc)]))
                } else {
                    AST::Base(Base::Record(vec![(key, acc)]))
                };
                acc = Spanned::new(wrap, sp);
            }
            return Ok(acc);
        }
    }

    /// Parses bare `{ ... }` as a persistent `Map` literal:
    /// - `{}` -> `map-empty ()`
    /// - `{ :host "kikko.local", :ports [80, 443] }` (commas inline, optional across newlines)
    ///   -> `map-from [(:host, "kikko.local"), (:ports, [80, 443])]`
    /// - `{ ..base, :port 8443 }` / `{ ..m1, ..m2, :k v }`
    ///   -> `map-merge` / `map-assoc` chain (rightmost entries override earlier ones).
    #[inline(never)]
    fn parse_map_kv_entry(
        &mut self,
        line: &[Spanned<TokenTree>],
        start: usize,
        end: usize,
        span: &Span,
    ) -> Result<(Spanned<AST>, Spanned<AST>), Syntax> {
        let entry = &line[start..end];
        let esp = Spanned::build(entry).unwrap_or_else(|| span.clone());
        if entry.len() < 2 {
            return Err(Syntax::error(
                "Expected `key value` pair inside `{ ... }` map literal (or `Record-Name { field = value }` for a declared record)",
                &esp,
            ));
        }
        if matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=" || op == "::") {
            return Err(Syntax::error(
                "Anonymous record literals are not permitted; declare `record Name = { ... }` and construct `Name { field = value }`, or write a map `{ :key value }`",
                &esp,
            ));
        }
        let mut key_idx_cur = Cursor::at_in_brace(&line[..end], start);
        let key = self.expr_in_slice(&mut key_idx_cur, Prec::Field)?;
        let val_start = key_idx_cur.idx;
        if val_start >= end {
            return Err(Syntax::error(
                "Expected a value expression after map key inside `{ ... }`",
                &key.span,
            ));
        }
        let mut val_idx_cur = Cursor::at_in_brace(&line[..end], val_start);
        let val = self.expr_in_slice(&mut val_idx_cur, Prec::None)?;
        if val_idx_cur.idx < end {
            return Err(Syntax::error(
                "Unexpected trailing token inside `{ ... }` map entry (separate multiple entries on the same line with `,`)",
                &line[val_idx_cur.idx].span,
            ));
        }
        Ok((key, val))
    }

    #[inline(never)]
    fn parse_map_literal_spread(
        &mut self,
        entries: Vec<(&[Spanned<TokenTree>], usize, usize)>,
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut acc: Option<Spanned<AST>> = None;
        let mut pending_pairs: Vec<Spanned<AST>> = Vec::new();

        let flush_pairs = |acc: &mut Option<Spanned<AST>>,
                           pending: &mut Vec<Spanned<AST>>,
                           span: &Span| {
            if pending.is_empty() {
                return;
            }
            let pairs = core::mem::take(pending);
            let list_ast = Spanned::new(AST::Base(Base::List(pairs)), span.clone());
            let from_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::MapFrom)),
                span.clone(),
            );
            let chunk = Spanned::new(
                AST::Base(Base::Call(Box::new(from_fn), Box::new(list_ast))),
                span.clone(),
            );
            *acc = Some(match acc.take() {
                None => chunk,
                Some(prev) => {
                    let merge_fn = Spanned::new(
                        AST::Base(Base::Builtin(crate::common::Builtin::MapMerge)),
                        span.clone(),
                    );
                    let partial = Spanned::new(
                        AST::Base(Base::Call(Box::new(merge_fn), Box::new(chunk))),
                        span.clone(),
                    );
                    Spanned::new(
                        AST::Base(Base::Call(Box::new(partial), Box::new(prev))),
                        span.clone(),
                    )
                }
            });
        };

        let mut spread_count = 0usize;
        let mut had_kv = false;
        for (line, start, end) in entries {
            let is_sp = end - start >= 2
                && matches!(&line[start].item, TokenTree::Op(op, _) if op == "..");
            if is_sp {
                flush_pairs(&mut acc, &mut pending_pairs, span);
                spread_count += 1;
                if self.depth + spread_count * 2 >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &line[start].span,
                    ));
                }
                let mut i_cur = Cursor::at_in_brace(&line[..end], start + 1);
                let mixin = self.expr_in_slice(&mut i_cur, Prec::None)?;
                if i_cur.idx < end {
                    return Err(Syntax::error(
                        "Unexpected trailing token after `..` spread in `{ ... }` map literal",
                        &line[i_cur.idx].span,
                    ));
                }
                acc = Some(match acc.take() {
                    None => mixin,
                    Some(prev) => {
                        let merge_fn = Spanned::new(
                            AST::Base(Base::Builtin(crate::common::Builtin::MapMerge)),
                            line[start].span.clone(),
                        );
                        let partial = Spanned::new(
                            AST::Base(Base::Call(Box::new(merge_fn), Box::new(mixin))),
                            span.clone(),
                        );
                        Spanned::new(
                            AST::Base(Base::Call(Box::new(partial), Box::new(prev))),
                            span.clone(),
                        )
                    }
                });
            } else {
                had_kv = true;
                let (k, v) = self.parse_map_kv_entry(line, start, end, span)?;
                let pair_span = Span::combine(&k.span, &v.span);
                pending_pairs.push(Spanned::new(AST::Base(Base::Tuple(vec![k, v])), pair_span));
            }
        }
        flush_pairs(&mut acc, &mut pending_pairs, span);
        let result = acc.unwrap();
        if spread_count == 1 && !had_kv {
            let empty_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::MapEmpty)),
                span.clone(),
            );
            let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone());
            let empty_map = Spanned::new(
                AST::Base(Base::Call(Box::new(empty_fn), Box::new(unit))),
                span.clone(),
            );
            let merge_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::MapMerge)),
                span.clone(),
            );
            let partial = Spanned::new(
                AST::Base(Base::Call(Box::new(merge_fn), Box::new(result))),
                span.clone(),
            );
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(partial), Box::new(empty_map))),
                span.clone(),
            ));
        }
        Ok(result)
    }

    #[inline(never)]
    fn parse_map_literal(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut entries: Vec<(&[Spanned<TokenTree>], usize, usize)> = Vec::new();
        for line in lines {
            for (start, end) in Self::split_top_level_comma_ranges(&line.item) {
                entries.push((&line.item[..], start, end));
            }
        }

        if entries.is_empty() {
            let empty_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::MapEmpty)),
                span.clone(),
            );
            let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone());
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(empty_fn), Box::new(unit))),
                span.clone(),
            ));
        }

        let has_spread = entries.iter().any(|&(line, start, end)| {
            end - start >= 2 && matches!(&line[start].item, TokenTree::Op(op, _) if op == "..")
        });
        if has_spread {
            return self.parse_map_literal_spread(entries, span);
        }

        let mut pairs = Vec::with_capacity(entries.len());
        for (line, start, end) in entries {
            let (k, v) = self.parse_map_kv_entry(line, start, end, span)?;
            let pair_span = Span::combine(&k.span, &v.span);
            pairs.push(Spanned::new(AST::Base(Base::Tuple(vec![k, v])), pair_span));
        }
        let list_ast = Spanned::new(AST::Base(Base::List(pairs)), span.clone());
        let from_fn = Spanned::new(
            AST::Base(Base::Builtin(crate::common::Builtin::MapFrom)),
            span.clone(),
        );
        Ok(Spanned::new(
            AST::Base(Base::Call(Box::new(from_fn), Box::new(list_ast))),
            span.clone(),
        ))
    }

    fn is_record_field_entry(entry: &[Spanned<TokenTree>]) -> bool {
        let is_eq = entry.len() >= 3
            && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
            && matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=");
        let is_pun = entry.len() == 1
            && matches!(
                &entry[0].item,
                TokenTree::Iden(s)
                    if s != "_"
                        && !matches!(s.as_str(), "else" | "and" | "or" | "mod" | "rem" | "with")
                        && ResIden::try_new(s).is_none()
            );
        is_eq || is_pun
    }

    /// Returns `true` when `Label { ... }` is a declared nominal record
    /// construction, functional update, or destructuring pattern rather than an
    /// ADT constructor applied to a persistent `Map` literal (such as `Some {}`
    /// or `Some { :host "a" }`).
    fn is_nominal_record_brace(lines: &[Spanned<Vec<Spanned<TokenTree>>>]) -> bool {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            entries.extend(Self::split_top_level_commas(&line.item, false));
        }
        if entries.is_empty() {
            return false;
        }
        let is_spread = |e: &[Spanned<TokenTree>]| {
            e.len() >= 2 && matches!(&e[0].item, TokenTree::Op(op, _) if op == "..")
        };
        let is_open_dots = |e: &[Spanned<TokenTree>]| {
            e.len() == 1 && matches!(&e[0].item, TokenTree::Op(op, _) if op == "..")
        };

        // Functional update: `Name { ..base, field = val, punned }`
        if entries.len() >= 2
            && is_spread(entries[0])
            && entries[1..].iter().all(|e| Self::is_record_field_entry(e))
        {
            return true;
        }
        // Invalid combination `Name { ..base, field = val, .. }` or `Name { ..base, .. }`
        // classified here so `parse_nominal_record` emits a targeted diagnostic.
        if entries.len() >= 2
            && is_spread(entries[0])
            && is_open_dots(entries[entries.len() - 1])
            && entries[1..entries.len() - 1]
                .iter()
                .all(|e| Self::is_record_field_entry(e))
        {
            return true;
        }
        // Open destructuring pattern or default-filling construction:
        // `Name { field = val, .. }`, `Name { field, .. }`, or `Name { .. }`.
        // Only classify trailing `..rest` as a nominal record (producing the
        // rest-capture diagnostic) when at least one record field precedes it,
        // so `Some { ..m }` parses cleanly as constructor `Some` applied to a
        // single-spread map literal `{ ..m }`.
        if let Some(last) = entries.last() {
            if (is_open_dots(last) || (entries.len() >= 2 && is_spread(last)))
                && entries[..entries.len() - 1]
                    .iter()
                    .all(|e| Self::is_record_field_entry(e))
            {
                return true;
            }
        }
        // Misplaced or duplicate bare `..` among record fields (`Name { .., a = 1 }`,
        // `Name { a = 1, .., b = 2 }`, `Name { .., .. }`).
        if entries.iter().any(|e| is_open_dots(e))
            && entries
                .iter()
                .all(|e| is_open_dots(e) || Self::is_record_field_entry(e))
        {
            return true;
        }
        // Closed construction or pattern: `Name { field = val, punned }`
        entries.iter().all(|e| Self::is_record_field_entry(e))
    }

    fn parse_nominal_record(
        &mut self,
        rec_name: String,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut entries: Vec<(&[Spanned<TokenTree>], usize, usize)> = Vec::new();
        for line in lines {
            for (start, end) in Self::split_top_level_comma_ranges(&line.item) {
                entries.push((&line.item[..], start, end));
            }
        }

        let is_spread = |(line, start, end): (&[Spanned<TokenTree>], usize, usize)| {
            end - start >= 2 && matches!(&line[start].item, TokenTree::Op(op, _) if op == "..")
        };
        let is_open_dots = |(line, start, end): (&[Spanned<TokenTree>], usize, usize)| {
            end - start == 1 && matches!(&line[start].item, TokenTree::Op(op, _) if op == "..")
        };

        let parse_field = |p: &mut Self,
                           (line, start, end): (&[Spanned<TokenTree>], usize, usize)|
         -> Result<(String, Spanned<AST>), Syntax> {
            let entry = &line[start..end];
            if entry.len() == 1 {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) => s.clone(),
                    _ => unreachable!(),
                };
                let sym = p.intern_user_symbol(&key, &entry[0].span)?;
                Ok((
                    key,
                    Spanned::new(AST::Base(Base::Symbol(sym)), entry[0].span.clone()),
                ))
            } else {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    _ => unreachable!(),
                };
                let mut i_cur = Cursor::at_in_brace(&line[..end], start + 2);
                let val = p.expr_in_slice(&mut i_cur, Prec::None)?;
                if i_cur.idx < end {
                    return Err(Syntax::error(
                        "Unexpected trailing token inside record field entry",
                        &line[i_cur.idx].span,
                    ));
                }
                Ok((key, val))
            }
        };

        // Reject combining leading update spread `..base` with trailing default fill `..`.
        if entries.len() >= 2
            && is_spread(entries[0])
            && is_open_dots(entries[entries.len() - 1])
        {
            let (last_line, last_start, last_end) = entries[entries.len() - 1];
            let esp = Spanned::build(&last_line[last_start..last_end])
                .unwrap_or_else(|| span.clone());
            return Err(Syntax::error(
                &format!(
                    "Cannot combine record update spread `..base` with trailing default fill `..` in `{0} {{ ..base, ..., .. }}`; use `{0} {{ ..base, field = val }}` to copy omitted fields from `base`, or `{0} {{ field = val, .. }}` to fill omitted fields with defaults",
                    rec_name
                ),
                &esp,
            ));
        }

        // Functional update: `Name { ..base, field = val, ... }`
        if entries.len() >= 2
            && is_spread(entries[0])
            && entries[1..]
                .iter()
                .all(|&(line, start, end)| Self::is_record_field_entry(&line[start..end]))
        {
            let (base_line, base_start, base_end) = entries[0];
            let mut bi_cur = Cursor::at_in_brace(&base_line[..base_end], base_start + 1);
            let base = self.expr_in_slice(&mut bi_cur, Prec::None)?;
            if bi_cur.idx < base_end {
                return Err(Syntax::error(
                    "Unexpected trailing token after `..base` in record update",
                    &base_line[bi_cur.idx].span,
                ));
            }
            let mut fields = Vec::with_capacity(entries.len() - 1);
            for &entry in &entries[1..] {
                fields.push(parse_field(self, entry)?);
            }
            return Ok(Spanned::new(
                AST::Base(Base::NominalRecordUpdate(rec_name, Box::new(base), fields)),
                span.clone(),
            ));
        }

        // Reject misplaced or duplicate bare `..` before the last entry.
        if let Some(&(dots_line, dots_start, dots_end)) = entries[..entries.len().saturating_sub(1)]
            .iter()
            .find(|&&e| is_open_dots(e))
        {
            let esp = Spanned::build(&dots_line[dots_start..dots_end])
                .unwrap_or_else(|| span.clone());
            return Err(Syntax::error(
                &format!(
                    "Default fill or open-pattern `..` must appear once as the final entry in `{0} {{ ..., .. }}`",
                    rec_name
                ),
                &esp,
            ));
        }

        // Open destructuring pattern or default-filling construction:
        // `Name { field = val, .. }`, `Name { field, .. }`, or `Name { .. }`.
        // `Name { field, ..rest }` is rejected under the 2-concept record model.
        if let Some(&last) = entries.last() {
            if is_spread(last) {
                let (last_line, last_start, last_end) = last;
                let esp = Spanned::build(&last_line[last_start..last_end])
                    .unwrap_or_else(|| span.clone());
                return Err(Syntax::error(
                    &format!(
                        "Record updates place the base first: write `{0} {{ ..base, field = val }}`. In patterns, nominal record `{0}` does not support `..rest` sub-record capture; use `{0} {{ field, .. }}` to ignore remaining fields, or use an open `{{ :key val }}` map with `map-dissoc` / `std.map.select`",
                        rec_name
                    ),
                    &esp,
                ));
            }
            if is_open_dots(last) {
                let mut fields = Vec::with_capacity(entries.len() - 1);
                for &entry in &entries[..entries.len() - 1] {
                    fields.push(parse_field(self, entry)?);
                }
                return Ok(Spanned::new(
                    AST::Sugar(Sugar::NominalOpenRecord(rec_name, fields)),
                    span.clone(),
                ));
            }
        }

        // Closed nominal record construction or pattern: `Name { field = val, punned }`
        let mut fields = Vec::with_capacity(entries.len());
        for entry in entries {
            fields.push(parse_field(self, entry)?);
        }
        Ok(Spanned::new(
            AST::Base(Base::NominalRecord(rec_name, fields)),
            span.clone(),
        ))
    }

    #[inline(never)]
    fn parse_list(
        &mut self,
        mut trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr {
            return Err(Syntax::error(
                "List types are written `List[T]`",
                span,
            ));
        }

        if trees.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::List(vec![])), span.clone()));
        }

        // Iteratively peel nested single-element non-spread `[ [ ... ] ]` in
        // value mode too so deep list expressions use O(1) native stack frames.
        let mut val_list_spans: Vec<Span> = Vec::new();
        let mut cur_span = span.clone();
        while trees.len() == 1 {
            if let TokenTree::List(inner_trees) = &trees[0].item {
                if !inner_trees.is_empty() {
                    if self.depth + val_list_spans.len() + 1 >= MAX_PARSE_DEPTH {
                        return Err(Syntax::error(
                            &format!(
                                "Maximum expression nesting depth ({}) exceeded",
                                MAX_PARSE_DEPTH
                            ),
                            &trees[0].span,
                        ));
                    }
                    val_list_spans.push(cur_span);
                    cur_span = trees[0].span.clone();
                    trees = inner_trees;
                    continue;
                }
            }
            break;
        }

        let ranges = Self::split_strict_top_level_comma_ranges(trees)?;

        let prev_depth = self.depth;
        self.depth = self.depth.saturating_add(val_list_spans.len());
        let items_res: Result<Vec<Spanned<AST>>, Syntax> = (|| {
            let mut items = Vec::with_capacity(ranges.len());
            for (start, end) in ranges {
                let slice = &trees[start..end];
                if let Some(first) = slice.first() {
                    if matches!(&first.item, TokenTree::Op(op, _) if op == "..") {
                        if slice.len() < 2 {
                            items.push(Spanned::new(
                                AST::Sugar(Sugar::Spread(None)),
                                first.span.clone(),
                            ));
                            continue;
                        }
                        let mut spread_cur = Cursor::at(&trees[..end], start + 1);
                        let inner = self.expr_in_slice(&mut spread_cur, Prec::None)?;
                        let combined = Span::combine(&first.span, &inner.span);
                        items.push(Spanned::new(
                            AST::Sugar(Sugar::Spread(Some(Box::new(inner)))),
                            combined,
                        ));
                        continue;
                    }
                }
                let mut item_cur = Cursor::at(&trees[..end], start);
                items.push(self.expr_in_slice(&mut item_cur, Prec::None)?);
            }
            Ok(items)
        })();
        self.depth = prev_depth;
        let items = items_res?;

        let mut out = Spanned::new(AST::Base(Base::List(items)), cur_span);
        while let Some(lsp) = val_list_spans.pop() {
            out = Spanned::new(AST::Base(Base::List(vec![out])), lsp);
        }
        Ok(out)
    }

    /// Parses a persistent `Set` literal `#{ ... }`:
    /// - `#{}` -> `set-empty ()`
    /// - `#{1, 2, 3}` (commas optional across newlines) -> `set-from [1, 2, 3]`
    /// - `#{ ..base, 4 }` / `#{ ..s1, ..s2, 4 }` -> `set-union` / `set-from` chain.
    fn parse_set(
        &mut self,
        trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr {
            return Err(Syntax::error(
                "Set types use `Set[a]`, not `#{...}`",
                span,
            ));
        }
        let ranges = Self::split_strict_top_level_comma_ranges(trees)?;
        if ranges.is_empty() {
            let empty_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::SetEmpty)),
                span.clone(),
            );
            let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone());
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(empty_fn), Box::new(unit))),
                span.clone(),
            ));
        }

        let is_spread = |(start, end): (usize, usize)| {
            trees[start..end]
                .first()
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == ".."))
        };
        let mut seen_literals: HashSet<SetLitKey> = HashSet::new();
        let mut seen_float_bits: HashSet<u64> = HashSet::new();
        let mut seen_decimal_float_bits: HashSet<u64> = HashSet::new();
        let mut check_dup_lit = |item: &Spanned<AST>| -> Result<(), Syntax> {
            if let Some(key) = SetLitKey::from_ast(item) {
                let cross_float_dup = match &key {
                    SetLitKey::FloatBits(bits) => {
                        seen_float_bits.insert(*bits);
                        seen_decimal_float_bits.contains(bits)
                    }
                    SetLitKey::Decimal(rat) => {
                        let f = rat.to_f64();
                        let bits = if f == 0.0 { 0.0_f64 } else { f }.to_bits();
                        seen_decimal_float_bits.insert(bits);
                        seen_float_bits.contains(&bits)
                    }
                    _ => false,
                };
                if !seen_literals.insert(key.clone()) || cross_float_dup {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate literal `{}` inside `#{{...}}` set literal",
                            key
                        ),
                        &item.span,
                    ));
                }
            }
            Ok(())
        };

        let has_spread = ranges.iter().copied().any(is_spread);
        if !has_spread {
            let mut items = Vec::with_capacity(ranges.len());
            for (start, end) in ranges {
                let mut idx_cur = Cursor::at(&trees[..end], start);
                let item = self.expr_in_slice(&mut idx_cur, Prec::None)?;
                if idx_cur.idx < end {
                    return Err(Syntax::error(
                        "Unexpected trailing token inside `#{ ... }` set literal (separate elements on the same line with `,`)",
                        &trees[idx_cur.idx].span,
                    ));
                }
                check_dup_lit(&item)?;
                items.push(item);
            }
            let list_ast = Spanned::new(AST::Base(Base::List(items)), span.clone());
            let from_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::SetFrom)),
                span.clone(),
            );
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(from_fn), Box::new(list_ast))),
                span.clone(),
            ));
        }

        let mut acc: Option<Spanned<AST>> = None;
        let mut pending: Vec<Spanned<AST>> = Vec::new();
        let make_union = |lhs: Spanned<AST>, rhs: Spanned<AST>, sp: &Span| {
            let union_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::SetUnion)),
                sp.clone(),
            );
            let partial = Spanned::new(
                AST::Base(Base::Call(Box::new(union_fn), Box::new(lhs))),
                sp.clone(),
            );
            Spanned::new(
                AST::Base(Base::Call(Box::new(partial), Box::new(rhs))),
                sp.clone(),
            )
        };
        let flush = |acc: &mut Option<Spanned<AST>>, pending: &mut Vec<Spanned<AST>>, sp: &Span| {
            if pending.is_empty() {
                return;
            }
            let items = core::mem::take(pending);
            let list_ast = Spanned::new(AST::Base(Base::List(items)), sp.clone());
            let from_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::SetFrom)),
                sp.clone(),
            );
            let chunk = Spanned::new(
                AST::Base(Base::Call(Box::new(from_fn), Box::new(list_ast))),
                sp.clone(),
            );
            *acc = Some(match acc.take() {
                None => chunk,
                Some(prev) => make_union(prev, chunk, sp),
            });
        };

        let mut spread_count = 0usize;
        for (start, end) in ranges {
            if is_spread((start, end)) {
                if end - start < 2 {
                    return Err(Syntax::error(
                        "Expected a set expression after `..` inside `#{ ... }`",
                        &trees[start].span,
                    ));
                }
                flush(&mut acc, &mut pending, span);
                spread_count += 1;
                if self.depth + spread_count * 2 >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &trees[start].span,
                    ));
                }
                let mut i_cur = Cursor::at(&trees[..end], start + 1);
                let mixin = self.expr_in_slice(&mut i_cur, Prec::None)?;
                if i_cur.idx < end {
                    return Err(Syntax::error(
                        "Unexpected trailing token after `..` spread in `#{ ... }` set literal",
                        &trees[i_cur.idx].span,
                    ));
                }
                acc = Some(match acc.take() {
                    None => mixin,
                    Some(prev) => make_union(prev, mixin, &trees[start].span),
                });
            } else {
                let mut idx_cur = Cursor::at(&trees[..end], start);
                let item = self.expr_in_slice(&mut idx_cur, Prec::None)?;
                if idx_cur.idx < end {
                    return Err(Syntax::error(
                        "Unexpected trailing token inside `#{ ... }` set literal (separate elements on the same line with `,`)",
                        &trees[idx_cur.idx].span,
                    ));
                }
                check_dup_lit(&item)?;
                pending.push(item);
            }
        }
        let had_literals = !pending.is_empty();
        flush(&mut acc, &mut pending, span);
        let result = acc.unwrap();
        if spread_count == 1 && !had_literals && !matches!(&result.item, AST::Base(Base::Call(..))) {
            let empty_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::Builtin::SetEmpty)),
                span.clone(),
            );
            let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone());
            let empty_set = Spanned::new(
                AST::Base(Base::Call(Box::new(empty_fn), Box::new(unit))),
                span.clone(),
            );
            return Ok(make_union(empty_set, result, span));
        }
        Ok(result)
    }

    #[inline(never)]
    fn parse_paren_form(
        &mut self,
        mut trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut outer_spans: Vec<Span> = Vec::new();
        let mut cur_span = span.clone();
        while trees.len() == 1 {
            if let TokenTree::Form(inner) = &trees[0].item {
                if self.depth + outer_spans.len() + 1 >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &trees[0].span,
                    ));
                }
                outer_spans.push(cur_span);
                cur_span = trees[0].span.clone();
                trees = inner;
                continue;
            }
            break;
        }
        let mut inner = if trees.is_empty() {
            Spanned::new(AST::Base(Base::Lit(Lit::Unit)), cur_span)
        } else if matches!(trees.last().map(|t| &t.item), Some(TokenTree::Op(op, _)) if op == ",") {
            if trees.len() == 1 {
                return Err(Syntax::error(
                    "Expected an expression before `,` inside parentheses",
                    &trees[0].span,
                ));
            }
            let head = &trees[..trees.len() - 1];
            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(outer_spans.len());
            let mut cur = Cursor::new(head);
            let parsed_res = self.expr_in_slice(&mut cur, Prec::Pair);
            self.depth = prev_depth;
            let parsed = parsed_res?;
            if !cur.is_eof() {
                return Err(Syntax::error(
                    "Unexpected token before `,` inside parentheses",
                    &head[cur.idx].span,
                ));
            }
            let tuple_ast = if matches!(parsed.item, AST::Base(Base::Tuple(_))) {
                parsed
            } else {
                Spanned::new(AST::Base(Base::Tuple(vec![parsed])), cur_span.clone())
            };
            Spanned::new(AST::Sugar(Sugar::Group(Box::new(tuple_ast))), cur_span)
        } else {
            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(outer_spans.len());
            let mut cur = Cursor::new(trees);
            let parsed_res = self.expr_in_slice(&mut cur, Prec::None);
            self.depth = prev_depth;
            let parsed = parsed_res?;
            if !cur.is_eof() {
                return Err(Syntax::error(
                    "Unexpected token inside parentheses",
                    &trees[cur.idx].span,
                ));
            }
            if matches!(
                parsed.item,
                AST::Base(Base::Tuple(_)) | AST::Base(Base::Label(_, _))
            ) {
                Spanned::new(AST::Sugar(Sugar::Group(Box::new(parsed))), cur_span)
            } else {
                parsed
            }
        };
        if let Some(outermost) = outer_spans.into_iter().next() {
            if let Some((key, _)) = &mut self.last_expr_schema {
                if *key == inner.span.key() {
                    *key = outermost.key();
                }
            }
            inner.span = outermost;
        }
        Ok(inner)
    }

    /// Parses a non-nested Clojure-style placeholder anonymous function `#(...)`.
    #[inline(never)]
    fn parse_fn_form(
        &mut self,
        trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr {
            return Err(Syntax::error(
                "Anonymous function shorthand `#(...)` is not valid in a type annotation",
                span,
            ));
        }
        if self.in_pattern {
            return Err(Syntax::error(
                "Anonymous function shorthand `#(...)` is not valid in a pattern",
                span,
            ));
        }
        if let Some(outer) = &self.placeholder_ctx {
            return Err(Syntax::error(
                "Nested `#(...)` anonymous functions are not allowed; use an explicit `x -> ...` lambda for the inner function",
                span,
            )
            .add_note(Note::new_with_hint(
                "Outer `#(...)` starts here",
                &outer.outer_span,
            )));
        }
        if trees.is_empty() {
            return Err(Syntax::error(
                "Empty `#()` anonymous function is not allowed; write `() -> ...` or `#(expr)`",
                span,
            ));
        }

        self.placeholder_ctx = Some(PlaceholderFnCtx {
            outer_span: span.clone(),
            slot_syms: [None; crate::compiler::lex::MAX_PLACEHOLDER_ARITY as usize],
            max_slot: 0,
        });
        let mut cur = Cursor::new(trees);
        let body_res = self.expr_in_slice(&mut cur, Prec::None);
        let ctx = self.placeholder_ctx.take().unwrap();
        let body = body_res?;
        if cur.idx < trees.len() {
            return Err(Syntax::error(
                "Unexpected token in `#(...)` anonymous function",
                &trees[cur.idx].span,
            ));
        }
        self.last_expr_schema = None;

        if ctx.max_slot == 0 {
            let unit_pat = Spanned::new(Pattern::Lit(Lit::Unit), span.clone());
            return Ok(Spanned::new(
                AST::Lambda(Lambda::new(unit_pat, body)),
                span.clone(),
            ));
        }

        let mut acc = body;
        for slot in (1..=ctx.max_slot).rev() {
            let pat = match ctx.slot_syms[(slot - 1) as usize] {
                Some(sym) => Spanned::new(Pattern::Symbol(sym), span.clone()),
                None => Spanned::new(Pattern::Wildcard, span.clone()),
            };
            acc = Spanned::new(AST::Lambda(Lambda::new(pat, acc)), span.clone());
        }
        Ok(acc)
    }

    /// Parses a `%` or `%N` placeholder atom.
    #[inline(never)]
    fn parse_placeholder(
        &mut self,
        slot: Option<u16>,
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr {
            return Err(Syntax::error(
                "Placeholder `%` / `%N` is not valid in a type annotation",
                span,
            ));
        }
        if self.in_pattern {
            return Err(Syntax::error(
                "Placeholder `%` / `%N` cannot be used in a pattern (bind a normal identifier instead)",
                span,
            ));
        }
        let Some(ref ctx) = self.placeholder_ctx else {
            return Err(Syntax::error(
                "Placeholder '%' / '%N' can only be used inside '#(...)'",
                span,
            ));
        };
        let slot_num = slot.unwrap_or(1);
        if !(1..=crate::compiler::lex::MAX_PLACEHOLDER_ARITY).contains(&slot_num) {
            return Err(Syntax::error(
                &format!(
                    "Placeholder slot `%{}` is out of range (must be between 1 and {})",
                    slot_num,
                    crate::compiler::lex::MAX_PLACEHOLDER_ARITY
                ),
                span,
            ));
        }
        let idx = (slot_num - 1) as usize;
        let sym = if let Some(existing) = ctx.slot_syms[idx] {
            existing
        } else {
            let id = self.synth_counter;
            self.synth_counter += 1;
            let name = format!("__kikko_p{}#{}", slot_num, id);
            let sym = self.intern_symbol(&name);
            let ctx = self.placeholder_ctx.as_mut().unwrap();
            ctx.slot_syms[idx] = Some(sym);
            sym
        };
        let ctx = self.placeholder_ctx.as_mut().unwrap();
        if slot_num > ctx.max_slot {
            ctx.max_slot = slot_num;
        }
        Ok(Spanned::new(AST::Base(Base::Symbol(sym)), span.clone()))
    }

    /// Entry point to parse a token tree into an AST
    #[inline(never)]
    pub(super) fn rule_prefix(&mut self, token_tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        match &token_tree.item {
            TokenTree::Lit(_) => self.literal(token_tree),
            TokenTree::Op(name, _) => Err(Syntax::error(
                &format!("Unexpected operator `{}`", name),
                &token_tree.span,
            )),
            TokenTree::Label(_) => self.label(token_tree),
            TokenTree::Iden(_) => self.symbol(token_tree),
            TokenTree::Form(trees) => self.parse_paren_form(trees, &token_tree.span),
            TokenTree::FnForm(trees) => self.parse_fn_form(trees, &token_tree.span),
            TokenTree::Placeholder(slot) => self.parse_placeholder(*slot, &token_tree.span),
            TokenTree::Block(lines) => {
                if self.in_type_expr {
                    Err(Syntax::error(
                        "Block expression `do ... end` is not valid in a type annotation",
                        &token_tree.span,
                    ))
                } else {
                    self.parse_block(lines, &token_tree.span)
                }
            }
            TokenTree::Brace(lines) => {
                if self.in_type_expr {
                    self.parse_type_record_brace(lines, &token_tree.span)
                } else {
                    self.parse_map_literal(lines, &token_tree.span)
                }
            }
            TokenTree::Set(trees) => self.parse_set(trees, &token_tree.span),
            TokenTree::List(trees) => self.parse_list(trees, &token_tree.span),
        }
    }

    pub(super) fn expr(
        &mut self,
        cur: &mut Cursor<'_>,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        if cur.is_eof() {
            return Err(Syntax::error("Expected an expression", &cur.last_span()));
        }
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded",
                    MAX_PARSE_DEPTH
                ),
                &cur.trees[cur.idx].span,
            ));
        }
        self.depth += 1;
        let res = self.expr_inner(cur, prec);
        self.depth -= 1;
        res
    }

    #[cold]
    #[inline(never)]
    fn prefix_keyword_error(iden: &str, span: &Span) -> Syntax {
        if iden == "else" {
            Syntax::error("Unexpected `else` without a matching `if`", span)
        } else {
            Syntax::error(
                &format!(
                    "`{0}` is an infix operator (write `left {0} right` instead of prefix `{0} left right`)",
                    iden
                ),
                span,
            )
        }
    }

    #[inline(never)]
    fn parse_short_circuit_logic(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
        is_and: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_str = if is_and { "and" } else { "or" };
        let rhs_prec = if is_and {
            Prec::And.left().unwrap_or(Prec::End)
        } else {
            Prec::Or.left().unwrap_or(Prec::End)
        };
        let mut operands = vec![left];
        let mut kw_spans = Vec::new();
        loop {
            let kw_span = cur.trees[cur.idx].span.clone();
            if self.depth + operands.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &kw_span,
                ));
            }
            cur.idx += 1;
            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error(
                    &format!("Expected an expression after `{}`", kw_str),
                    &kw_span,
                ));
            }
            kw_spans.push(kw_span);
            operands.push(self.expr(cur, rhs_prec)?);
            if cur.idx >= cur.trees.len()
                || !matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == kw_str)
            {
                break;
            }
        }
        // Fold right-to-left so `a and b and c` / `a or b or c` lower to nested
        // right-associative `Base::If` trees without recursing on the Rust stack,
        // preserving strict left-to-right short-circuiting and chained occurrence narrowing.
        let mut acc = operands.pop().unwrap();
        for (lhs, kw_span) in operands.into_iter().rev().zip(kw_spans.into_iter().rev()) {
            let combined = Span::combine(&lhs.span, &acc.span);
            let node = if is_and {
                let false_ast = Spanned::new(AST::Base(Base::Lit(Lit::Boolean(false))), kw_span);
                AST::Base(Base::if_expr(lhs, acc, false_ast))
            } else {
                let true_ast = Spanned::new(AST::Base(Base::Lit(Lit::Boolean(true))), kw_span);
                AST::Base(Base::if_expr(lhs, true_ast, acc))
            };
            acc = Spanned::new(node, combined);
        }
        Ok(acc)
    }

    #[inline(never)]
    fn parse_iden_leaf(
        &mut self,
        iden: &str,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let sp = cur.trees[cur.idx].span.clone();
        if iden == "_" {
            cur.idx += 1;
            return Ok(Spanned::new(AST::Base(Base::Wildcard), sp));
        }
        let sym = self.intern_user_symbol(iden, &sp)?;
        cur.idx += 1;
        Ok(Spanned::new(AST::Base(Base::Symbol(sym)), sp))
    }

    #[inline(never)]
    fn parse_iden_prefix(
        &mut self,
        iden: &str,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        // Fast path for recursively-nesting control/module keywords so their
        // stack frames stay minimal on 2 MiB debug stacks; leaf identifiers
        // and non-recursive keywords delegate to dedicated non-recursive helpers.
        match iden {
            "if" if !self.in_type_expr => self.parse_if(cur),
            "cond"
                if !self.in_type_expr
                    && !self.in_pattern
                    && cur
                        .trees
                        .get(cur.idx + 1)
                        .is_some_and(|t| control::block_is_cond_arms(&t.item)) =>
            {
                self.parse_cond(cur)
            }
            "match" if !self.in_type_expr => self.parse_match(cur),
            "handle" if !self.in_type_expr => self.parse_handle(cur),
            "handler" if !self.in_type_expr => self.parse_handler(cur),
            "restart" if !self.in_type_expr => self.parse_restart(cur),
            "module" if !self.in_type_expr => self.parse_mod(cur),
            "if" | "match" | "handle" | "handler" | "restart" | "module" | "not" | "opaque"
            | "on-restart" | "on-raise" | "on-warn" | "on-effect" | "else" | "and" | "or"
            | "mod" | "rem" | "as" | "pub" | "record" | "grammar" | "actions" | "type"
            | "trait" | "impl" | "effect" | "raise" | "warn" | "defer" | "mut" | "use"
            | "macro" => self.parse_iden_prefix_slow(iden, cur),
            _ => self.parse_iden_leaf(iden, cur),
        }
    }

    #[inline(never)]
    fn parse_iden_prefix_slow(
        &mut self,
        iden: &str,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr && iden == "not" && cur.idx + 1 < cur.trees.len() {
            // Iteratively peel repeated `not not ...` prefixes in type mode
            // so deep negation chains use O(1) native stack frames.
            let mut not_spans = Vec::new();
            while cur.idx + 1 < cur.trees.len()
                && matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "not")
            {
                if self.depth + not_spans.len() >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &cur.trees[cur.idx].span,
                    ));
                }
                not_spans.push(cur.trees[cur.idx].span.clone());
                cur.idx += 1;
            }
            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(not_spans.len());
            let operand_res = self.expr(cur, Prec::Call);
            self.depth = prev_depth;
            let mut out = operand_res?;
            while let Some(not_span) = not_spans.pop() {
                let combined = Span::combine(&not_span, &out.span);
                out = Spanned::new(AST::Sugar(Sugar::TypeNot(Box::new(out))), combined);
            }
            Ok(out)
        } else if !self.in_type_expr
            && iden == "opaque"
            && matches!(
                cur.trees.get(cur.idx + 1).map(|t| &t.item),
                Some(TokenTree::Iden(next)) if next == "type"
            )
        {
            self.parse_type_decl(cur, true)
        } else if !self.in_type_expr
            && iden == "opaque"
            && matches!(
                cur.trees.get(cur.idx + 1).map(|t| &t.item),
                Some(TokenTree::Iden(next)) if next == "record"
            )
        {
            self.parse_record_decl(cur, true)
        } else if !self.in_type_expr
            && Self::block_phaser_keyword(&cur.trees[cur.idx..]).is_some()
        {
            Err(Syntax::error(
                &format!(
                    "Block phaser `{}` must appear at the top of an enclosing `do ... end` block",
                    iden
                ),
                &cur.trees[cur.idx].span,
            ))
        } else if iden == "else"
            || (!self.in_type_expr && matches!(iden, "and" | "or" | "mod" | "rem" | "as"))
        {
            Err(Self::prefix_keyword_error(iden, &cur.trees[cur.idx].span))
        } else if !self.in_type_expr && cur.idx == 0 && Self::is_disallowed_pub_prefix(cur.trees) {
            Err(Syntax::error(
                "KikkoScript does not use a `pub` prefix on declarations; declare module exports with `@pub { Name, ... }` or `@pub use ...`",
                &cur.trees[cur.idx].span,
            ))
        } else if !self.in_type_expr
            && iden == "record"
            && Self::is_record_decl_start(cur.trees, cur.idx)
        {
            self.parse_record_decl(cur, false)
        } else if !self.in_type_expr
            && !self.in_pattern
            && iden == "grammar"
            && Self::cur_allows_grammar_header(cur)
            && self.is_grammar_header_at(cur.trees, cur.idx)
        {
            self.parse_grammar(cur)
        } else if !self.in_type_expr
            && !self.in_pattern
            && iden == "actions"
            && Self::cur_allows_grammar_header(cur)
            && Self::actions_header_block_idx(cur.trees, cur.idx).is_some()
        {
            self.parse_actions(cur)
        } else if self.in_type_expr && ResIden::try_new(iden).is_some() {
            Err(Syntax::error(
                &format!("Keyword `{}` is not valid in a type annotation", iden),
                &cur.trees[cur.idx].span,
            ))
        } else {
            match ResIden::try_new(iden) {
                Some(ResIden::Type) => self.parse_type_decl(cur, false),
                Some(ResIden::Trait) => self.parse_trait(cur),
                Some(ResIden::Impl) => self.parse_impl(cur),
                Some(ResIden::Effect) => self.parse_effect(cur),
                Some(ResIden::Handle) => self.parse_handle(cur),
                Some(ResIden::Handler) => self.parse_handler(cur),
                Some(ResIden::Raise) => self.parse_raise(cur, false),
                Some(ResIden::Warn) => self.parse_raise(cur, true),
                Some(ResIden::Restart) => self.parse_restart(cur),
                Some(ResIden::Defer) => self.parse_defer(cur),
                Some(ResIden::Mut) => {
                    let ast = self.parse_mut(cur)?;
                    if let AST::Base(Base::DeclareMut(pat, _)) = &ast.item {
                        self.shadow_pattern_symbols(&pat.item);
                    }
                    self.last_expr_schema = None;
                    Ok(ast)
                }
                Some(ResIden::If) => self.parse_if(cur),
                Some(ResIden::Match) => self.parse_match(cur),
                Some(ResIden::Mod) => self.parse_mod(cur),
                Some(ResIden::Use) => self.parse_use(cur, false),
                Some(ResIden::Macro) => Err(Syntax::error(
                    "Unexpected `macro` keyword; declare macros at statement level as `macro name = args -> body`",
                    &cur.trees[cur.idx].span,
                )),
                _ => {
                    let prefix = self.rule_prefix(&cur.trees[cur.idx])?;
                    cur.idx += 1;
                    Ok(prefix)
                }
            }
        }
    }

    #[inline(never)]
    fn parse_op_prefix(
        &mut self,
        name: &str,
        spacing: OpSpacing,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        if !self.in_type_expr && name == "->" {
            // Promoted zero-argument thunk shorthand: `-> expr` or `-> do ... end`,
            // parsed iteratively across chained `-> -> ...` and `-> x -> ...`.
            let arrow_span = cur.trees[cur.idx].span.clone();
            let unit_pat = Spanned::new(Pattern::Lit(Lit::Unit), arrow_span);
            self.parse_value_lambda_chain(vec![unit_pat], cur, false)
        } else if !self.in_type_expr
            && name == "@"
            && matches!(cur.trees.get(cur.idx + 1).map(|t| &t.item), Some(TokenTree::Iden(s)) if s == "pub")
        {
            self.parse_pub(cur)
        } else if name == "-" {
            if spacing.is_prefix() || spacing.is_synthetic() {
                let op_span = cur.trees[cur.idx].span.clone();
                cur.idx += 1;
                let operand = self.expr(cur, Prec::Field)?;
                let span = Span::combine(&op_span, &operand.span);
                Ok(Spanned::new(AST::Base(Base::unary_op(UnaryOp::Neg, operand)), span))
            } else if spacing == OpSpacing::Spaced {
                Err(Syntax::error(
                    "Unary `-` must be attached directly to its operand without whitespace (write `-x` instead of `- x`)",
                    &cur.trees[cur.idx].span,
                ))
            } else {
                Err(Syntax::error(
                    "Unexpected operator `-` without a left-hand operand",
                    &cur.trees[cur.idx].span,
                ))
            }
        } else if name == "+" {
            if spacing.is_prefix() || spacing.is_synthetic() {
                let op_span = cur.trees[cur.idx].span.clone();
                cur.idx += 1;
                let operand = self.expr(cur, Prec::Field)?;
                let span = Span::combine(&op_span, &operand.span);
                Ok(Spanned::new(AST::Base(Base::unary_op(UnaryOp::Pos, operand)), span))
            } else if spacing == OpSpacing::Spaced {
                Err(Syntax::error(
                    "Unary `+` must be attached directly to its operand without whitespace (write `+x` instead of `+ x`)",
                    &cur.trees[cur.idx].span,
                ))
            } else {
                Err(Syntax::error(
                    "Unexpected operator `+` without a left-hand operand",
                    &cur.trees[cur.idx].span,
                ))
            }
        } else if !self.in_type_expr && name == "." {
            if spacing.is_prefix() || spacing.is_synthetic() {
                self.parse_field_section(cur)
            } else if spacing == OpSpacing::Spaced {
                Err(Syntax::error(
                    "Prefix field accessor `.` must be attached directly to its field name without whitespace (write `.field` instead of `. field`)",
                    &cur.trees[cur.idx].span,
                ))
            } else {
                Err(Syntax::error(
                    "Unexpected operator `.` without a left-hand operand",
                    &cur.trees[cur.idx].span,
                ))
            }
        } else if self.in_type_expr && name == "|" {
            if cur.idx != 0 {
                return Err(Syntax::error(
                    "Unexpected operator `|` in type expression",
                    &cur.trees[cur.idx].span,
                ));
            }
            let bar_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;
            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error("Expected a type after leading `|`", &bar_span));
            }
            if matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "|") {
                return Err(Syntax::error(
                    "Duplicate leading `|` in union type expression",
                    &cur.trees[cur.idx].span,
                ));
            }
            self.expr(cur, Prec::Union.left().unwrap_or(Prec::End))
        } else if name == "~" {
            Err(Syntax::error(
                "KikkoScript has no unary `~`; use `to-string x` for string conversion or `a ~ b` for string concatenation",
                &cur.trees[cur.idx].span,
            ))
        } else {
            Err(Syntax::error(
                &format!("Unexpected operator `{}`", name),
                &cur.trees[cur.idx].span,
            ))
        }
    }

    #[inline(never)]
    fn parse_type_app_prefix(&mut self, cur: &mut Cursor<'_>) -> Result<Spanned<AST>, Syntax> {
        let mut cur_name = match &cur.trees[cur.idx].item {
            TokenTree::Label(n) => n.clone(),
            _ => unreachable!(),
        };
        let label_span = cur.trees[cur.idx].span.clone();
        let list_tok = &cur.trees[cur.idx + 1];
        let mut cur_span = Span::combine(&label_span, &list_tok.span);
        let mut cur_trees: &[Spanned<TokenTree>] = match &list_tok.item {
            TokenTree::List(items) => items,
            _ => unreachable!(),
        };
        cur.idx += 2;

        // Iteratively peel nested single-argument `Name[Inner[...]]` chains in
        // O(1) native stack frames while enforcing `MAX_PARSE_DEPTH`.
        let mut outer_layers: Vec<(String, Span)> = Vec::new();
        loop {
            if cur_trees.is_empty() {
                return Err(Syntax::error(
                    &format!(
                        "Expected at least one type argument inside `[...]` for `{}`",
                        cur_name
                    ),
                    &cur_span,
                ));
            }
            let arg_slices = Self::split_strict_top_level_commas(cur_trees)?;
            if arg_slices.len() == 1
                && arg_slices[0].len() == 2
                && matches!(arg_slices[0][0].item, TokenTree::Label(_))
                && matches!(arg_slices[0][1].item, TokenTree::List(_))
            {
                if self.depth + outer_layers.len() + 1 >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &arg_slices[0][0].span,
                    ));
                }
                let inner_name = match &arg_slices[0][0].item {
                    TokenTree::Label(n) => n.clone(),
                    _ => unreachable!(),
                };
                let inner_span =
                    Span::combine(&arg_slices[0][0].span, &arg_slices[0][1].span);
                let inner_trees = match &arg_slices[0][1].item {
                    TokenTree::List(items) => items,
                    _ => unreachable!(),
                };
                outer_layers.push((cur_name, cur_span));
                cur_name = inner_name;
                cur_span = inner_span;
                cur_trees = inner_trees;
                continue;
            }

            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(outer_layers.len());
            let args_res: Result<Vec<Spanned<AST>>, Syntax> = (|| {
                let mut args = Vec::with_capacity(arg_slices.len());
                for slice in arg_slices {
                    let mut arg_cur = Cursor::new(slice);
                    let arg = self.expr_in_slice(&mut arg_cur, Prec::None)?;
                    if !arg_cur.is_eof() {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected trailing tokens in type argument of `{}`",
                                cur_name
                            ),
                            &slice[arg_cur.idx].span,
                        ));
                    }
                    args.push(arg);
                }
                Ok(args)
            })();
            self.depth = prev_depth;
            let args = args_res?;

            let mut out = Spanned::new(AST::Sugar(Sugar::TypeApp(cur_name, args)), cur_span);
            while let Some((oname, ospan)) = outer_layers.pop() {
                out = Spanned::new(AST::Sugar(Sugar::TypeApp(oname, vec![out])), ospan);
            }
            return Ok(out);
        }
    }

    #[inline(never)]
    fn parse_nominal_record_prefix(&mut self, cur: &mut Cursor<'_>) -> Result<Spanned<AST>, Syntax> {
        let rec_name = match &cur.trees[cur.idx].item {
            TokenTree::Label(n) => n.clone(),
            _ => unreachable!(),
        };
        let label_span = cur.trees[cur.idx].span.clone();
        let brace_tok = &cur.trees[cur.idx + 1];
        let full_span = Span::combine(&label_span, &brace_tok.span);
        let lines = match &brace_tok.item {
            TokenTree::Brace(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx += 2;
        self.parse_nominal_record(rec_name, lines, &full_span)
    }

    pub(super) fn expr_inner(
        &mut self,
        cur: &mut Cursor<'_>,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        let left = if let TokenTree::Op(name, spacing) = &cur.trees[cur.idx].item {
            let spacing = *spacing;
            self.parse_op_prefix(name, spacing, cur)?
        } else if let TokenTree::Iden(iden) = &cur.trees[cur.idx].item {
            self.parse_iden_prefix(iden, cur)?
        } else if self.in_type_expr
            && matches!(cur.trees[cur.idx].item, TokenTree::Label(_))
            && matches!(
                cur.trees.get(cur.idx + 1).map(|t| &t.item),
                Some(TokenTree::List(_))
            )
        {
            self.parse_type_app_prefix(cur)?
        } else if !self.in_type_expr
            && matches!(cur.trees[cur.idx].item, TokenTree::Label(_))
            && matches!(
                cur.trees.get(cur.idx + 1).map(|t| &t.item),
                Some(TokenTree::Brace(lines)) if Self::is_nominal_record_brace(lines)
            )
        {
            self.parse_nominal_record_prefix(cur)?
        } else {
            let prefix = self.rule_prefix(&cur.trees[cur.idx])?;
            cur.idx += 1;
            prefix
        };

        self.expr_infix_loop(left, cur, prec)
    }

    pub(super) fn expr_infix_loop(
        &mut self,
        mut left: Spanned<AST>,
        cur: &mut Cursor<'_>,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut spine_depth = 0usize;
        while cur.idx < cur.trees.len() {
            if matches!(&cur.trees[cur.idx].item, TokenTree::Iden(kw) if kw == "else") {
                break;
            }
            if self.prec(&cur.trees[cur.idx], cur.trees.get(cur.idx + 1))? < prec {
                break;
            }
            let op_idx = cur.idx;
            let prev_depth = self.depth;
            self.depth = prev_depth.saturating_add(spine_depth);
            let next_res = self.rule_infix(left, cur);
            self.depth = prev_depth;
            left = next_res?;
            let is_flat_container = matches!(
                &left.item,
                AST::Base(Base::Tuple(_))
                    | AST::Sugar(
                        Sugar::Form(_)
                            | Sugar::TypeUnion(_)
                            | Sugar::TypeIntersection(_)
                            | Sugar::PatternOr(_)
                    )
            );
            if !is_flat_container {
                spine_depth += 1;
                if self.depth + spine_depth >= MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            MAX_PARSE_DEPTH
                        ),
                        &cur.trees[op_idx].span,
                    ));
                }
            }
        }

        Ok(left)
    }

    #[inline(never)]
    fn parse_infix_is(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let tree_span = cur.trees[cur.idx].span.clone();
        let prev = self.in_type_expr;
        let has_assign_ahead = !prev
            && cur.trees[cur.idx + 1..]
                .iter()
                .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="));
        self.in_type_expr = true;
        let res = if prev || has_assign_ahead || self.in_pattern {
            // Top-level binding annotation (`raw :: Port -> Int = ...`,
            // `make :: Int -> Port can Condition = ...`), record type field
            // (`{ f :: Int -> Int, g :: Bool }`), or typed pattern
            // (`Some (f :: Int -> Int)` / `if-let f :: Int -> Int = ...`):
            // allow `=>`, `->`, `can`, `|`, `&` directly without mandatory outer parens.
            cur.idx += 1;
            if cur.idx >= cur.trees.len() {
                Err(Syntax::error(
                    "Expected a type expression after `::`",
                    &tree_span,
                ))
            } else {
                let right = self.expr(cur, Prec::Pair.left().unwrap_or(Prec::End));
                right.map(|r| {
                    let combined = Span::combine(&left.span, &r.span);
                    Spanned::new(AST::Sugar(Sugar::is(left, r)), combined)
                })
            }
        } else {
            self.binop(left, cur, true, ResOp::Is, |l, r| AST::Sugar(Sugar::is(l, r)))
        };
        self.in_type_expr = prev;
        res
    }

    #[inline(never)]
    fn parse_infix_field(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let dot_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error("Expected a field name after `.`", &dot_span));
        }
        let field_tok = &cur.trees[cur.idx];
        let field_name = match &field_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            TokenTree::Lit(Lit::Integer(idx)) if *idx >= 0 && !self.in_type_expr => idx.to_string(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a field identifier or tuple index after `.`, found {}",
                        other
                    ),
                    &field_tok.span,
                ))
            }
        };
        let span = Span::combine(&left.span, &field_tok.span);
        cur.idx += 1;
        Ok(Spanned::new(AST::Base(Base::field(left, field_name)), span))
    }

    #[inline(never)]
    fn parse_infix_opt_compose(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let synth_id = self.synth_counter;
        self.synth_counter += 1;
        let val_sym = self.intern_symbol(&format!("__opt_pipe#{}", synth_id));
        let none_sym = self.intern_symbol("None");
        let op_span = cur.trees[cur.idx].span.clone();
        self.binop(left, cur, true, ResOp::OptCompose, |l, r| {
            let r_span = r.span.clone();
            let some_pat = Spanned::new(
                Pattern::Label(
                    "Some".to_string(),
                    Box::new(Spanned::new(Pattern::Symbol(val_sym), op_span.clone())),
                ),
                op_span.clone(),
            );
            let some_body = Spanned::new(
                AST::Base(Base::call(
                    r,
                    Spanned::new(AST::Base(Base::Symbol(val_sym)), op_span.clone()),
                )),
                Span::combine(&op_span, &r_span),
            );
            let none_pat = Spanned::new(
                Pattern::Label(
                    "None".to_string(),
                    Box::new(Spanned::new(Pattern::Lit(Lit::Unit), op_span.clone())),
                ),
                op_span.clone(),
            );
            let none_body = Spanned::new(
                AST::Base(Base::Label(none_sym, "None".to_string())),
                op_span.clone(),
            );
            AST::Base(Base::match_expr(
                l,
                vec![
                    crate::construct::tree::MatchArm {
                        pattern: some_pat,
                        guard: None,
                        body: some_body,
                    },
                    crate::construct::tree::MatchArm {
                        pattern: none_pat,
                        guard: None,
                        body: none_body,
                    },
                ],
            ))
        })
    }

    #[inline(never)]
    fn parse_infix_has_fields(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        cur.idx += 1;
        let brace_tok = &cur.trees[cur.idx];
        let brace_span = brace_tok.span.clone();
        let lines = match &brace_tok.item {
            TokenTree::Brace(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx += 1;
        let right = self.parse_type_record_brace(lines, &brace_span)?;
        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(
            AST::Sugar(Sugar::TypeHasFields(Box::new(left), Box::new(right))),
            combined,
        ))
    }

    #[inline(never)]
    fn parse_infix_as(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a variable name after `as` in pattern alias (e.g. `Db-Cfg { host, .. } as cfg`)",
                &kw_span,
            ));
        }
        let rhs_tok = &cur.trees[cur.idx];
        let right = self.rule_prefix(rhs_tok)?;
        cur.idx += 1;
        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(
            AST::Sugar(Sugar::As(Box::new(left), Box::new(right))),
            combined,
        ))
    }

    #[cold]
    #[inline(never)]
    fn asymmetric_binop_error(name: &str, spacing: OpSpacing, span: &Span) -> Syntax {
        if name == "~" {
            if spacing.is_prefix() {
                Syntax::error(
                    "Asymmetric whitespace around `~` (KikkoScript has no unary `~`): write `a ~ b` (or tight `a~b`) for string concatenation, or `a (to-string b)`",
                    span,
                )
            } else {
                Syntax::error(
                    "Asymmetric whitespace around binary operator `~`: put spaces on both sides (`a ~ b`) or neither side (`a~b`)",
                    span,
                )
            }
        } else {
            Syntax::error(
                &format!(
                    "Asymmetric whitespace around binary operator `{0}`: put spaces on both sides (`a {0} b`) or neither side (`a{0}b`)",
                    name
                ),
                span,
            )
        }
    }

    #[inline(never)]
    fn parse_type_union_infix(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        cur.idx += 1;
        let right = self.expr(cur, Prec::Union.left().unwrap_or(Prec::End))?;
        let combined = Span::combine(&left.span, &right.span);
        let mut members = if matches!(left.item, AST::Sugar(Sugar::TypeUnion(_))) {
            match left.item.into_parts() {
                crate::construct::tree::AstParts::Sugar(Sugar::TypeUnion(ms)) => ms,
                _ => unreachable!(),
            }
        } else {
            vec![left]
        };
        members.push(right);
        Ok(Spanned::new(AST::Sugar(Sugar::TypeUnion(members)), combined))
    }

    #[inline(never)]
    fn parse_pattern_or_infix(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        cur.idx += 1;
        let right = self.expr(cur, Prec::Union.left().unwrap_or(Prec::End))?;
        let combined = Span::combine(&left.span, &right.span);
        let mut members = if matches!(left.item, AST::Sugar(Sugar::PatternOr(_))) {
            match left.item.into_parts() {
                crate::construct::tree::AstParts::Sugar(Sugar::PatternOr(ms)) => ms,
                _ => unreachable!(),
            }
        } else {
            vec![left]
        };
        members.push(right);
        Ok(Spanned::new(AST::Sugar(Sugar::PatternOr(members)), combined))
    }

    #[inline(never)]
    fn parse_type_inter_infix(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        cur.idx += 1;
        let right = self.expr(cur, Prec::Inter.left().unwrap_or(Prec::End))?;
        let combined = Span::combine(&left.span, &right.span);
        let mut members = if matches!(left.item, AST::Sugar(Sugar::TypeIntersection(_))) {
            match left.item.into_parts() {
                crate::construct::tree::AstParts::Sugar(Sugar::TypeIntersection(ms)) => ms,
                _ => unreachable!(),
            }
        } else {
            vec![left]
        };
        members.push(right);
        Ok(Spanned::new(
            AST::Sugar(Sugar::TypeIntersection(members)),
            combined,
        ))
    }

    #[inline(never)]
    fn parse_type_constrained_infix(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        cur.idx += 1;
        let right = self.expr(cur, Prec::Compose)?;
        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(
            AST::Sugar(Sugar::TypeConstrained(Box::new(left), Box::new(right))),
            combined,
        ))
    }

    /// Looks at the current token and parses an infix
    /// expression like an operator. Because an operator
    /// can be used to split an expression across multiple
    /// lines, this function ignores separator tokens
    /// around the operator.
    #[inline(never)]
    fn rule_infix(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        use ResOp::*;
        let tree: &Spanned<TokenTree> = &cur.trees[cur.idx];
        match &tree.item {
            TokenTree::Op(name, _) if self.in_type_expr && name == "|" => {
                self.parse_type_union_infix(left, cur)
            }
            TokenTree::Op(name, _) if !self.in_type_expr && self.in_pattern && name == "|" => {
                self.parse_pattern_or_infix(left, cur)
            }
            TokenTree::Op(name, _) if self.in_type_expr && name == "&" => {
                self.parse_type_inter_infix(left, cur)
            }
            TokenTree::Op(name, _) if self.in_type_expr && name == "=>" => {
                self.parse_type_constrained_infix(left, cur)
            }
            TokenTree::Op(name, spacing) => {
                let spacing = *spacing;
                let res_op = Parser::to_op(name, &tree.span)?;
                match res_op {
                    // Structural operators keep their natural spacing rules.
                    Assign => self.assign(left, cur),
                    MutAssign => self.mut_assign(left, cur),
                    Lambda => self.lambda(left, cur),
                    Is => self.parse_infix_is(left, cur),
                    Pair => {
                        if cur.trees.len() == cur.idx + 1 {
                            return Err(Syntax::error(
                                "Unexpected trailing `,` (wrap 1-element tuples in parentheses like `(x,)`)",
                                &tree.span,
                            ));
                        }

                        self.binop(left, cur, true, Pair, |l, r| {
                            let mut tuple = if matches!(l.item, AST::Base(Base::Tuple(_))) {
                                match l.item.into_parts() {
                                    crate::construct::tree::AstParts::Base(Base::Tuple(t)) => t,
                                    _ => unreachable!(),
                                }
                            } else {
                                vec![l]
                            };
                            tuple.push(r);
                            AST::Base(Base::Tuple(tuple))
                        })
                    }

                    // Dual-use unary/binary operators (`+`, `-`, `.`):
                    // space/open-delim before + tight after -> unary prefix argument (`f -5`, `f +3`, `map .name xs`).
                    Add | Sub if spacing.is_prefix() => self.call(left, cur),
                    Add | Sub if spacing.is_postfix() => Err(Syntax::error(
                        &format!(
                            "Asymmetric whitespace around `{0}`: write `a {0} b` (or `a{0}b`) for binary `{0}`, or `a {0}b` for unary prefix `{0}`",
                            name
                        ),
                        &tree.span,
                    )),
                    Add => self.binop(left, cur, true, Add, |l, r| {
                        AST::Base(Base::binop(BinOp::Add, l, r))
                    }),
                    Sub => self.binop(left, cur, true, Sub, |l, r| {
                        AST::Base(Base::binop(BinOp::Sub, l, r))
                    }),

                    Field if !self.in_type_expr && spacing.is_prefix() => self.call(left, cur),
                    Field if spacing == OpSpacing::Spaced => Err(Syntax::error(
                        "Field access `.` cannot have spaces around it; write `rec.field` (or prefix `.field` as an accessor)",
                        &tree.span,
                    )),
                    Field if spacing.is_postfix() => Err(Syntax::error(
                        "Unexpected space after `.`; write `rec.field` without spaces",
                        &tree.span,
                    )),
                    Field if spacing.is_prefix() => Err(Syntax::error(
                        "Unexpected space before `.` in type path; write `mod.Type` without spaces",
                        &tree.span,
                    )),
                    Field => self.parse_infix_field(left, cur),

                    // Purely binary operators: accept symmetric spacing (`a op b` or `a`+`op`+`b`),
                    // reject asymmetric spacing (`a op`+`b` or `a`+`op b`) with fix-it hints.
                    _ if !spacing.is_symmetric() => {
                        Err(Self::asymmetric_binop_error(name, spacing, &tree.span))
                    }

                    Compose => self.binop(left, cur, true, Compose, |l, r| {
                        AST::Sugar(Sugar::comp(l, r))
                    }),
                    OptCompose => self.parse_infix_opt_compose(left, cur),
                    Concat => self.binop(left, cur, true, Concat, |l, r| {
                        AST::Base(Base::binop(BinOp::Concat, l, r))
                    }),
                    SeqConcat => self.binop(left, cur, true, SeqConcat, |l, r| {
                        AST::Base(Base::binop(BinOp::SeqConcat, l, r))
                    }),
                    Mul => self.binop(left, cur, true, Mul, |l, r| {
                        AST::Base(Base::binop(BinOp::Mul, l, r))
                    }),
                    Div => self.binop(left, cur, true, Div, |l, r| {
                        AST::Base(Base::binop(BinOp::Div, l, r))
                    }),
                    Pow => self.parse_pow_chain(left, cur),
                    Equal => self.binop(left, cur, true, Equal, |l, r| {
                        AST::Base(Base::binop(BinOp::Equal, l, r))
                    }),
                    NotEqual => self.binop(left, cur, true, NotEqual, |l, r| {
                        AST::Base(Base::binop(BinOp::NotEqual, l, r))
                    }),
                    Less => self.binop(left, cur, true, Less, |l, r| {
                        AST::Base(Base::binop(BinOp::Less, l, r))
                    }),
                    Greater => self.binop(left, cur, true, Greater, |l, r| {
                        AST::Base(Base::binop(BinOp::Greater, l, r))
                    }),
                    LessEqual => self.binop(left, cur, true, LessEqual, |l, r| {
                        AST::Base(Base::binop(BinOp::LessEqual, l, r))
                    }),
                    GreaterEqual => self.binop(left, cur, true, GreaterEqual, |l, r| {
                        AST::Base(Base::binop(BinOp::GreaterEqual, l, r))
                    }),
                    SmartMatch => self.binop(left, cur, true, SmartMatch, |l, r| {
                        AST::Base(Base::binop(BinOp::SmartMatch, l, r))
                    }),
                }
            }

            TokenTree::Iden(name) if self.in_type_expr && name == "can" => {
                self.parse_can_effect_row(left, cur)
            }

            TokenTree::Iden(name)
                if self.in_type_expr
                    && name == "has"
                    && matches!(
                        cur.trees.get(cur.idx + 1).map(|t| &t.item),
                        Some(TokenTree::Brace(_))
                    ) =>
            {
                self.parse_infix_has_fields(left, cur)
            }

            TokenTree::Iden(name) if !self.in_type_expr && name == "as" => {
                self.parse_infix_as(left, cur)
            }

            TokenTree::Iden(name) if !self.in_type_expr && (name == "and" || name == "or") => {
                let is_and = name == "and";
                self.parse_short_circuit_logic(left, cur, is_and)
            }

            TokenTree::Iden(name) if !self.in_type_expr && (name == "mod" || name == "rem") => {
                let bin_op = if name == "mod" {
                    BinOp::Mod
                } else {
                    BinOp::Rem
                };
                self.parse_kw_mul_div(left, cur, bin_op)
            }

            TokenTree::Placeholder(_) if self.in_type_expr => Err(Syntax::error(
                "Placeholder `%` / `%N` is not valid in a type annotation",
                &tree.span,
            )),

            TokenTree::Placeholder(None) if self.placeholder_ctx.is_none() => {
                if cur.idx + 1 < cur.trees.len() {
                    Err(Syntax::error(
                        "Value-space infix `%` was retired in favor of `mod` (Euclidean remainder) or `rem` (truncated remainder); `%` is only valid as a placeholder inside `#(...)`",
                        &tree.span,
                    ))
                } else {
                    Err(Syntax::error(
                        "Placeholder '%' / '%N' can only be used inside '#(...)'",
                        &tree.span,
                    ))
                }
            }

            TokenTree::Placeholder(Some(_)) if self.placeholder_ctx.is_none() => Err(
                Syntax::error(
                    "Placeholder '%' / '%N' can only be used inside '#(...)'",
                    &tree.span,
                ),
            ),

            _ => self.call(left, cur),
        }
    }

    #[inline(never)]
    fn parse_kw_mul_div(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
        op: BinOp,
    ) -> Result<Spanned<AST>, Syntax> {
        let op_span = cur.trees[cur.idx].span.clone();
        let op_str = if op == BinOp::Mod { "mod" } else { "rem" };
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!("Expected an expression after `{}`", op_str),
                &op_span,
            ));
        }
        let rhs_prec = Prec::MulDiv.left().unwrap_or(Prec::End);
        let right = self.expr(cur, rhs_prec)?;
        let combined = Span::combine(&left.span, &right.span);
        Ok(Spanned::new(
            AST::Base(Base::binop(op, left, right)),
            combined,
        ))
    }

    /// Parses an effect clause following `can` in type position:
    /// - `can Condition` / `can Ask-Config` / `can Net-IO`
    /// - `can raise Invalid-Port` / `can raise (Invalid-Port, Empty-Input)`
    /// - `can warn Slow-Lookup` / `can warn (A, B)`
    /// - `can e` / `can ..e`
    /// - `can ()` (explicit pure)
    /// - `can (Ask-Config, raise Invalid-Port, ..e)`
    fn parse_can_effect_row(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let can_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        let (row, eff_span) = self.parse_can_effect_spec(cur, &can_span, true)?;
        let combined = Span::combine(&left.span, &eff_span);
        let eff_ast = Spanned::new(AST::Sugar(Sugar::EffectRow(row)), eff_span);
        Ok(Spanned::new(
            AST::Base(Base::binop(BinOp::Div, left, eff_ast)),
            combined,
        ))
    }

    /// Shared parser for effect specifications used by both `can <spec>`
    /// and structural effect aliases `effect Net-IO = <spec>`.
    pub(super) fn parse_can_effect_spec(
        &mut self,
        cur: &mut Cursor<'_>,
        intro_span: &Span,
        allow_open: bool,
    ) -> Result<(TypeEffectRow, Span), Syntax> {
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected an effect specification (e.g. `Condition`, `raise Invalid-Port`, `(Ask-Config, ..e)`, or `e`)",
                intro_span,
            ));
        }

        let start_span = cur.trees[cur.idx].span.clone();
        match &cur.trees[cur.idx].item {
            TokenTree::Lit(Lit::Unit) => {
                let sp = cur.trees[cur.idx].span.clone();
                cur.idx += 1;
                Ok((
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                ))
            }
            TokenTree::Op(op, _) if op == ".." => {
                if !allow_open {
                    return Err(Syntax::error(
                        "Effect alias cannot contain an open `..` tail; list concrete effects instead",
                        &cur.trees[cur.idx].span,
                    ));
                }
                cur.idx += 1;
                if let Some(TokenTree::Iden(var)) = cur.trees.get(cur.idx).map(|t| &t.item) {
                    let var_span = cur.trees[cur.idx].span.clone();
                    if var == "_" {
                        return Err(Syntax::error(
                            "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`)",
                            &var_span,
                        ));
                    }
                    let sym = self.intern_user_symbol(var, &var_span)?;
                    cur.idx += 1;
                    Ok((
                        TypeEffectRow {
                            tags: Vec::new(),
                            tail: TypeEffectTail::OpenVar(sym),
                        },
                        Span::combine(&start_span, &var_span),
                    ))
                } else {
                    Err(Syntax::error(
                        "Anonymous `..` is not permitted in `can` effect rows; use a closed row (`can Io`, which subtypes covariantly) or a named effect variable (`can e` or `can (Io, ..e)`)",
                        &start_span,
                    ))
                }
            }
            TokenTree::Label(name) => {
                let name = name.clone();
                cur.idx += 1;
                Ok((
                    TypeEffectRow {
                        tags: vec![name],
                        tail: TypeEffectTail::Closed,
                    },
                    start_span,
                ))
            }
            TokenTree::Iden(kw) if kw == "raise" || kw == "warn" => {
                let kw = kw.clone();
                let mut tags = Vec::new();
                let end_span = self.parse_raise_or_warn_tags(&kw, cur, &mut tags)?;
                Ok((
                    TypeEffectRow {
                        tags,
                        tail: TypeEffectTail::Closed,
                    },
                    Span::combine(&start_span, &end_span),
                ))
            }
            TokenTree::Iden(var) => {
                if !allow_open {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a capitalized effect name in effect alias, found `{}`",
                            var
                        ),
                        &start_span,
                    ));
                }
                if var == "_" {
                    return Err(Syntax::error(
                        "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`) so effect flow across arrows stays explicit",
                        &start_span,
                    ));
                }
                let sym = self.intern_user_symbol(var, &start_span)?;
                cur.idx += 1;
                Ok((
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::OpenVar(sym),
                    },
                    start_span,
                ))
            }
            TokenTree::Form(items) => {
                let form_span = start_span.clone();
                cur.idx += 1;
                if items.is_empty() {
                    return Ok((
                        TypeEffectRow {
                            tags: Vec::new(),
                            tail: TypeEffectTail::Closed,
                        },
                        form_span,
                    ));
                }
                let mut tags = Vec::new();
                let mut tail = TypeEffectTail::Closed;
                let mut i = 0usize;
                while i < items.len() {
                    if !matches!(tail, TypeEffectTail::Closed) {
                        return Err(Syntax::error(
                            "Open row tail (`..e`) must appear last inside `can (...)`",
                            &items[i].span,
                        ));
                    }
                    match &items[i].item {
                        TokenTree::Op(op, _) if op == ".." => {
                            if !allow_open {
                                return Err(Syntax::error(
                                    "Effect alias cannot contain an open `..` tail; list concrete effects instead",
                                    &items[i].span,
                                ));
                            }
                            let dots_span = items[i].span.clone();
                            i += 1;
                            if let Some(TokenTree::Iden(var)) = items.get(i).map(|t| &t.item) {
                                if var == "_" {
                                    return Err(Syntax::error(
                                        "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`)",
                                        &items[i].span,
                                    ));
                                }
                                let sym = self.intern_user_symbol(var, &items[i].span)?;
                                tail = TypeEffectTail::OpenVar(sym);
                                i += 1;
                            } else {
                                return Err(Syntax::error(
                                    "Anonymous `..` is not permitted in `can` effect rows; use a closed row (`can Io`, which subtypes covariantly) or a named effect variable (`can e` or `can (Io, ..e)`)",
                                    &dots_span,
                                ));
                            }
                        }
                        TokenTree::Op(op, _) if op == "|" => {
                            if !allow_open {
                                return Err(Syntax::error(
                                    "Effect alias cannot contain an open row tail",
                                    &items[i].span,
                                ));
                            }
                            i += 1;
                            match items.get(i).map(|t| &t.item) {
                                Some(TokenTree::Iden(var)) if var == "_" => {
                                    return Err(Syntax::error(
                                        "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`)",
                                        &items[i].span,
                                    ));
                                }
                                Some(TokenTree::Iden(var)) => {
                                    let sym = self.intern_user_symbol(var, &items[i].span)?;
                                    tail = TypeEffectTail::OpenVar(sym);
                                    i += 1;
                                }
                                Some(TokenTree::Op(op, _)) if op == ".." => {
                                    return Err(Syntax::error(
                                        "Anonymous `..` is not permitted in `can` effect rows; use a closed row (`can Io`, which subtypes covariantly) or a named effect variable (`can e` or `can (Io, ..e)`)",
                                        &items[i].span,
                                    ));
                                }
                                _ => {
                                    return Err(Syntax::error(
                                        "Expected named effect row variable (e.g. `e`) after `|`",
                                        &items[i.saturating_sub(1)].span,
                                    ))
                                }
                            }
                        }
                        TokenTree::Iden(kw) if kw == "raise" || kw == "warn" => {
                            let kw = kw.clone();
                            let mut i_cur = Cursor::at(items, i);
                            let _ = self.parse_raise_or_warn_tags(&kw, &mut i_cur, &mut tags)?;
                            i = i_cur.idx;
                        }
                        TokenTree::Label(name) => {
                            tags.push(name.clone());
                            i += 1;
                        }
                        TokenTree::Iden(var) if tags.is_empty() && items.len() == 1 => {
                            if !allow_open {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected a capitalized effect name in effect alias, found `{}`",
                                        var
                                    ),
                                    &items[i].span,
                                ));
                            }
                            if var == "_" {
                                return Err(Syntax::error(
                                    "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`)",
                                    &items[i].span,
                                ));
                            }
                            let sym = self.intern_user_symbol(var, &items[i].span)?;
                            tail = TypeEffectTail::OpenVar(sym);
                            i += 1;
                        }
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a capitalized effect name, `raise Label`, `warn Label`, or `..e` inside `can (...)`, found {}",
                                    other
                                ),
                                &items[i].span,
                            ))
                        }
                    }
                    if i < items.len() {
                        if matches!(&items[i].item, TokenTree::Op(op, _) if op == ",") {
                            i += 1;
                        } else if !matches!(&items[i].item, TokenTree::Op(op, _) if op == "|") {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected `,` between items in effect list, found {}",
                                    items[i].item
                                ),
                                &items[i].span,
                            ));
                        }
                    }
                }
                Ok((TypeEffectRow { tags, tail }, form_span))
            }
            other => Err(Syntax::error(
                &format!(
                    "Expected an effect specification (`Condition`, `raise Invalid-Port`, `(Ask-Config, ..e)`, `e`, or `..`), found {}",
                    other
                ),
                &start_span,
            )),
        }
    }

    fn parse_raise_or_warn_tags(
        &mut self,
        kw: &str,
        cur: &mut Cursor<'_>,
        tags: &mut Vec<String>,
    ) -> Result<Span, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        match cur.trees.get(cur.idx) {
            Some(tok) => match &tok.item {
                TokenTree::Lit(Lit::Keyword(kw_tag)) => {
                    tags.push(format!("{} :{}", kw, kw_tag));
                    let sp = tok.span.clone();
                    cur.idx += 1;
                    Ok(sp)
                }
                TokenTree::Form(inner) if !inner.is_empty() => {
                    let sp = tok.span.clone();
                    cur.idx += 1;
                    let mut j = 0usize;
                    while j < inner.len() {
                        match &inner[j].item {
                            TokenTree::Lit(Lit::Keyword(kw_tag)) => {
                                tags.push(format!("{} :{}", kw, kw_tag));
                                j += 1;
                            }
                            other => {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected a `:keyword` condition tag inside `{} (...)` (e.g. `{} (:db/timeout, :net/reset)`), found {}",
                                        kw, kw, other
                                    ),
                                    &inner[j].span,
                                ))
                            }
                        }
                        if j < inner.len() {
                            if matches!(&inner[j].item, TokenTree::Op(op, _) if op == ",") {
                                j += 1;
                            } else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected `,` between condition tags inside `{} (...)`, found {}",
                                        kw, inner[j].item
                                    ),
                                    &inner[j].span,
                                ));
                            }
                        }
                    }
                    Ok(sp)
                }
                other => Err(Syntax::error(
                    &format!(
                        "Expected a `:keyword` condition tag or `(:tag1, :tag2)` after `{}` (e.g. `{} :std/empty-list`), found {}",
                        kw, kw, other
                    ),
                    &tok.span,
                )),
            },
            None => Err(Syntax::error(
                &format!(
                    "Expected a `:keyword` condition tag after `{}` (e.g. `{} :std/empty-list`)",
                    kw, kw
                ),
                &kw_span,
            )),
        }
    }

    /// Finds the corresponding [`ResOp`] for a string.
    /// Raises a syntax error if the operator string is
    /// invalid.
    pub(super) fn to_op(name: &str, span: &Span) -> Result<ResOp, Syntax> {
        if name == "@" {
            return Err(Syntax::error(
                "Invalid operator `@` (for whole-pattern alias bindings write postfix `pattern as name`, e.g. `Cfg { host, .. } as cfg`; `@pub` is only valid at module top level)",
                span,
            ));
        }
        if name == "|" {
            return Err(Syntax::error(
                "Or-patterns `|` are only valid in refutable patterns (`match`, `handle`/`restart` payloads, `when-match`, and function clauses) and type annotations",
                span,
            ));
        }
        ResOp::try_new(name)
            .ok_or_else(|| Syntax::error(&format!("Invalid operator `{}`", name), span))
    }

    /// Iteratively collects right-associative `a ** b ** c` chains in O(1)
    /// native stack frames while enforcing `MAX_PARSE_DEPTH`.
    #[inline(never)]
    fn parse_pow_chain(
        &mut self,
        left: Spanned<AST>,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let rhs_prec = Prec::Pow.left().unwrap_or(Prec::End);
        let mut operands = vec![left];
        loop {
            if self.depth + operands.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &cur.trees[cur.idx].span,
                ));
            }
            cur.idx += 1; // move past `**`
            let prev_depth = self.depth;
            self.depth = self.depth.saturating_add(operands.len());
            let rhs_res = self.expr(cur, rhs_prec);
            self.depth = prev_depth;
            operands.push(rhs_res?);
            if cur.idx >= cur.trees.len() {
                break;
            }
            match &cur.trees[cur.idx].item {
                TokenTree::Op(op, spacing) if op == "**" => {
                    if !spacing.is_symmetric() {
                        return Err(Self::asymmetric_binop_error(
                            op,
                            *spacing,
                            &cur.trees[cur.idx].span,
                        ));
                    }
                }
                _ => break,
            }
        }
        let mut acc = operands.pop().unwrap();
        while let Some(lhs) = operands.pop() {
            let combined = Span::combine(&lhs.span, &acc.span);
            acc = Spanned::new(AST::Base(Base::binop(BinOp::Pow, lhs, acc)), combined);
        }
        Ok(acc)
    }

    /// Finishes an already-started lambda body expression at `Prec::Or`,
    /// optionally parsing direct `:=` mutation when `allow_mut_assign` is true.
    pub(super) fn finish_lambda_body(
        &mut self,
        start_lhs: Spanned<AST>,
        cur: &mut Cursor<'_>,
        allow_mut_assign: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let lhs = self.expr_infix_loop(start_lhs, cur, Prec::Or)?;
        if allow_mut_assign && cur.idx < cur.trees.len() {
            if let TokenTree::Op(op, spacing) = &cur.trees[cur.idx].item {
                if op == ":=" {
                    if !spacing.is_symmetric() {
                        return Err(Syntax::error(
                            "Asymmetric whitespace around binary operator `:=`: put spaces on both sides (`a := b`) or neither side (`a:=b`)",
                            &cur.trees[cur.idx].span,
                        ));
                    }
                    let pat = self.ast_to_pattern(lhs)?;
                    Self::reject_or_in_irrefutable_pattern(&pat, "`:=` mutations")?;
                    Self::check_pattern_no_top_level_fn_intersection(&pat)?;
                    cur.idx += 1;
                    let rhs = self.expr(cur, Prec::Or)?;
                    let combined = Span::combine(&pat.span, &rhs.span);
                    return Ok(Spanned::new(AST::Base(Base::mut_assign(pat, rhs)), combined));
                }
            }
        }
        Ok(lhs)
    }

    fn op_prec(op: ResOp) -> Prec {
        match op {
            ResOp::Assign | ResOp::MutAssign => Prec::Assign,
            ResOp::Lambda => Prec::Lambda,
            ResOp::Pair => Prec::Pair,
            ResOp::Field => Prec::Field,
            ResOp::Compose | ResOp::OptCompose => Prec::Compose,
            ResOp::Is => Prec::Is,

            ResOp::Add | ResOp::Sub | ResOp::Concat | ResOp::SeqConcat => Prec::AddSub,
            ResOp::Mul | ResOp::Div => Prec::MulDiv,

            ResOp::Equal
            | ResOp::NotEqual
            | ResOp::Less
            | ResOp::Greater
            | ResOp::LessEqual
            | ResOp::GreaterEqual
            | ResOp::SmartMatch => Prec::Logic,
            ResOp::Pow => Prec::Pow,
        }
    }

    /// Returns the precedence of the current non-sep token
    /// being parsed.
    fn prec(
        &mut self,
        tree: &Spanned<TokenTree>,
        next: Option<&Spanned<TokenTree>>,
    ) -> Result<Prec, Syntax> {
        let result = match &tree.item {
            // Infix keyword operators (`and`, `or`, `mod`, `rem`, `as`, type-mode `can`, contextual type-mode `has { ... }`)
            TokenTree::Iden(name) if self.in_type_expr && name == "can" => Prec::MulDiv,
            TokenTree::Iden(name)
                if self.in_type_expr
                    && name == "has"
                    && matches!(next.map(|t| &t.item), Some(TokenTree::Brace(_))) =>
            {
                Prec::MulDiv
            }
            TokenTree::Iden(name) if !self.in_type_expr && name == "or" => Prec::Or,
            TokenTree::Iden(name) if !self.in_type_expr && name == "and" => Prec::And,
            TokenTree::Iden(name) if !self.in_type_expr && (name == "mod" || name == "rem") => {
                Prec::MulDiv
            }
            TokenTree::Iden(name) if !self.in_type_expr && name == "as" => Prec::As,

            // Prefix
            TokenTree::Label(_)
            | TokenTree::Iden(_)
            | TokenTree::Lit(_)
            | TokenTree::Placeholder(_)
            | TokenTree::Block(_)
            | TokenTree::Brace(_)
            | TokenTree::Set(_)
            | TokenTree::List(_)
            | TokenTree::Form(_)
            | TokenTree::FnForm(_) => Prec::Call,

            // Infix ops
            TokenTree::Op(name, _) if (self.in_type_expr || self.in_pattern) && name == "|" => {
                Prec::Union
            }
            TokenTree::Op(name, _) if self.in_type_expr && name == "&" => Prec::Inter,
            TokenTree::Op(name, _) if self.in_type_expr && name == "=>" => Prec::Compose,
            TokenTree::Op(name, spacing)
                if (name == "-" || name == "+") && spacing.is_prefix() =>
            {
                Prec::Call
            }
            TokenTree::Op(name, spacing)
                if !self.in_type_expr && name == "." && spacing.is_prefix() =>
            {
                Prec::Call
            }
            TokenTree::Op(name, _) => Parser::op_prec(Parser::to_op(name, &tree.span)?),
        };

        Ok(result)
    }

    /// Parses a prefix field-accessor section `.field` (or chained `.a.b.c`),
    /// lowering cleanly to `__rec -> __rec.field` (or `__rec -> __rec.a.b.c`).
    fn parse_field_section(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let start_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a field identifier after `.` (e.g. `.host` or `.db.port`)",
                &start_span,
            ));
        }
        let first_tok = &cur.trees[cur.idx];
        let first_field = match &first_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            TokenTree::Lit(Lit::Integer(idx)) if *idx >= 0 => idx.to_string(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a field identifier or tuple index after `.`, found {}",
                        other
                    ),
                    &first_tok.span,
                ))
            }
        };
        let mut end_span = first_tok.span.clone();
        cur.idx += 1;

        let param_sym = self.intern_symbol("__field_sec");
        let mut body = Spanned::new(
            AST::Base(Base::field(
                Spanned::new(AST::Base(Base::Symbol(param_sym)), start_span.clone()),
                first_field,
            )),
            Span::combine(&start_span, &end_span),
        );

        // Chain immediately adjacent `.sub` projections inside the same section (`.db.port`, `.0.1`).
        while cur.idx + 1 < cur.trees.len()
            && matches!(
                &cur.trees[cur.idx].item,
                TokenTree::Op(op, spacing) if op == "." && (spacing.is_tight() || spacing.is_synthetic())
            )
        {
            cur.idx += 1; // consume `.`
            let seg_tok = &cur.trees[cur.idx];
            let seg_name = match &seg_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                TokenTree::Lit(Lit::Integer(idx)) if *idx >= 0 => idx.to_string(),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a field identifier or tuple index after `.`, found {}",
                            other
                        ),
                        &seg_tok.span,
                    ))
                }
            };
            end_span = seg_tok.span.clone();
            cur.idx += 1;
            let combined = Span::combine(&start_span, &end_span);
            body = Spanned::new(AST::Base(Base::field(body, seg_name)), combined);
        }

        let full_span = Span::combine(&start_span, &end_span);
        let pat = Spanned::new(Pattern::Symbol(param_sym), start_span);
        Ok(Spanned::new(
            AST::Lambda(crate::construct::tree::Lambda::new(pat, body)),
            full_span,
        ))
    }
}

/// Canonical literal key used to catch compile-time duplicate literals inside
/// `#{ ... }` set expressions (e.g. `#{:prod, :prod}` or `#{1, +1}`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SetLitKey {
    Unit,
    Bool(bool),
    Int(i64),
    FloatBits(u64),
    Rat(Rat),
    Decimal(Rat),
    String(String),
    Keyword(String),
    Label(String, Option<Box<SetLitKey>>),
    Tuple(Vec<SetLitKey>),
    List(Vec<SetLitKey>),
}

impl SetLitKey {
    fn from_ast(node: &Spanned<AST>) -> Option<Self> {
        match &node.item {
            AST::Sugar(Sugar::Group(inner)) => Self::from_ast(inner),
            AST::Base(Base::Lit(lit)) => match lit {
                Lit::Unit => Some(SetLitKey::Unit),
                Lit::Boolean(b) => Some(SetLitKey::Bool(*b)),
                Lit::Integer(i) => Some(SetLitKey::Int(*i)),
                Lit::Float(f) => {
                    if f.is_nan() {
                        None
                    } else {
                        let canon = if *f == 0.0 { 0.0_f64 } else { *f };
                        Some(SetLitKey::FloatBits(canon.to_bits()))
                    }
                }
                Lit::Rat(r) => Some(SetLitKey::Rat(**r)),
                Lit::Decimal(pair) => Some(SetLitKey::Decimal(pair.0)),
                Lit::String(s) => Some(SetLitKey::String(s.clone())),
                Lit::Keyword(k) => Some(SetLitKey::Keyword(k.clone())),
                Lit::Regex(_) => None,
            },
            AST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match Self::from_ast(inner)? {
                key @ (SetLitKey::Int(_)
                | SetLitKey::FloatBits(_)
                | SetLitKey::Rat(_)
                | SetLitKey::Decimal(_)) => Some(key),
                _ => None,
            },
            AST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match Self::from_ast(inner)? {
                SetLitKey::Int(i) => i.checked_neg().map(SetLitKey::Int),
                SetLitKey::FloatBits(bits) => {
                    let f = -f64::from_bits(bits);
                    let canon = if f == 0.0 { 0.0_f64 } else { f };
                    Some(SetLitKey::FloatBits(canon.to_bits()))
                }
                SetLitKey::Rat(r) => r.checked_neg().map(SetLitKey::Rat),
                SetLitKey::Decimal(r) => r.checked_neg().map(SetLitKey::Decimal),
                _ => None,
            },
            AST::Base(Base::Label(_, name)) => Some(SetLitKey::Label(name.clone(), None)),
            AST::Sugar(Sugar::Form(items)) if items.len() == 2 => match &items[0].item {
                AST::Base(Base::Label(_, name)) => {
                    Some(SetLitKey::Label(name.clone(), Some(Box::new(Self::from_ast(&items[1])?))))
                }
                _ => None,
            },
            AST::Base(Base::Call(callee, arg)) => match &callee.item {
                AST::Base(Base::Label(_, name)) => {
                    Some(SetLitKey::Label(name.clone(), Some(Box::new(Self::from_ast(arg)?))))
                }
                _ => None,
            },
            AST::Base(Base::Tuple(elems)) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(Self::from_ast(elem)?);
                }
                Some(SetLitKey::Tuple(out))
            }
            AST::Base(Base::List(elems)) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(Self::from_ast(elem)?);
                }
                Some(SetLitKey::List(out))
            }
            _ => None,
        }
    }
}

impl core::fmt::Display for SetLitKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SetLitKey::Unit => f.write_str("()"),
            SetLitKey::Bool(b) => f.write_str(if *b { "true" } else { "false" }),
            SetLitKey::Int(i) => write!(f, "{}", i),
            SetLitKey::FloatBits(bits) => write!(f, "{}", f64::from_bits(*bits)),
            SetLitKey::Rat(r) | SetLitKey::Decimal(r) => write!(f, "{}", r),
            SetLitKey::String(s) => write!(f, "{:?}", s),
            SetLitKey::Keyword(k) => write!(f, ":{}", k),
            SetLitKey::Label(name, None) => f.write_str(name),
            SetLitKey::Label(name, Some(inner)) => write!(f, "{} {}", name, inner),
            SetLitKey::Tuple(elems) => {
                f.write_str("(")?;
                for (idx, e) in elems.iter().enumerate() {
                    if idx > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{}", e)?;
                }
                if elems.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            SetLitKey::List(elems) => {
                f.write_str("[")?;
                for (idx, e) in elems.iter().enumerate() {
                    if idx > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{}", e)?;
                }
                f.write_str("]")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        common::Source,
        compiler::{lex::Lexer, read::Reader},
    };

    fn parse_source(source: &str) -> Result<Spanned<AST>, Syntax> {
        let tokens = Lexer::lex(Source::source(source))?;
        let token_tree = Reader::read(tokens)?;
        Parser::parse(token_tree).map(|(ast, _)| ast)
    }

    fn test_source(source: &str) {
        if let Err(e) = parse_source(source) {
            panic!("parser unit test failed for `{}`:\n{}", source, e);
        }
    }

    #[test]
    fn literal() {
        test_source("2")
    }

    #[test]
    fn symbol() {
        test_source("x")
    }

    #[test]
    fn assign() {
        test_source("x = 2\ny = 4")
    }

    #[test]
    fn field() {
        test_source("x = hello.world")
    }

    #[test]
    fn is() {
        test_source("y :: asdf")
    }

    #[test]
    fn lambda() {
        test_source("x = a -> f a")
    }

    #[test]
    fn body() {
        test_source("x {}")
    }

    #[test]
    fn define_effect() {
        test_source("effect Write\n")
    }

    #[test]
    fn test_trailing_comma() {
        let ast = parse_source("((),)").expect("((),) must parse as a 1-tuple containing Unit");
        let AST::Base(Base::Block(ref stmts)) = ast.item else {
            panic!("expected top-level block, got {:?}", ast.item);
        };
        assert_eq!(stmts.len(), 1);
        let AST::Sugar(Sugar::Group(ref inner)) = stmts[0].item else {
            panic!("expected grouped 1-tuple, got {:?}", stmts[0].item);
        };
        let AST::Base(Base::Tuple(ref elems)) = inner.item else {
            panic!("expected Tuple, got {:?}", inner.item);
        };
        assert_eq!(elems.len(), 1);
        assert_eq!(elems[0].item, AST::Base(Base::Lit(Lit::Unit)));
    }

    #[test]
    fn wave12e_audit_round3_unified_map_key_and_where_guard_pipeline() {
        use crate::compiler::expand::Expander;
        use crate::construct::token::Token;

        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();

        for (label, src, expect_if_expansion) in [
            ("map keyword value", "{ :k :f grammar do 1 end }", false),
            (
                "map non-key lit + token",
                "{ :a f 1 grammar do token x { :k 1 } end }",
                false,
            ),
            (
                "map non-key lit + when macro",
                "{ :a f 1 grammar do when true do 42 end end }",
                true,
            ),
            (
                "record field keyword + when macro",
                "Rec { f = :x grammar do when true do 42 end end }",
                true,
            ),
            (
                "record field newline keyword + when macro",
                "Rec { f =\n :x grammar do when true do 42 end end }",
                true,
            ),
            (
                "map dotted tuple-index key + when macro",
                "{ obj.0 grammar do when true do 42 end end }",
                true,
            ),
            (
                "fn clause if guard",
                "f x if grammar do true end and true = x",
                false,
            ),
            (
                "fn clause where guard",
                "f x where grammar do true end and true = x",
                false,
            ),
            (
                "fn clause if guard + when macro",
                "f x if grammar do when true do true end end and true = x",
                true,
            ),
            (
                "type where predicate",
                "type Pos = Int where grammar do x -> x > 0 end",
                false,
            ),
            (
                "record where predicate",
                "record R = { x :: Int } where grammar do r -> r.x > 0 end",
                false,
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            assert!(
                !toks
                    .item
                    .iter()
                    .any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "lexer must not enter grammar mode for {label}"
            );
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let expanded_dbg = format!("{:?}", expanded);
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("Grammar("),
                "parser must not produce Grammar AST for {label}, got: {dbg}"
            );
            if expect_if_expansion {
                assert!(
                    prelude_macros.macros.contains_key("when"),
                    "prelude_macros missing `when`, keys={:?}",
                    prelude_macros.macros.keys().collect::<Vec<_>>()
                );
                assert!(
                    dbg.contains("If("),
                    "expander must expand `when` inside non-grammar block for {label}\nexpanded: {expanded_dbg}\nast: {dbg}"
                );
            }
        }
    }

    #[test]
    fn wave12e_audit_round5_actions_header_guard() {
        use crate::compiler::expand::Expander;
        use crate::construct::token::Token;

        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();

        for (label, src) in [
            ("call arg lowercase", "f actions a for G do 1 end"),
            ("call arg uppercase", "f actions A for G do 1 end"),
            ("map dotted key", "{ obj.0 actions A for G do 1 end }"),
            (
                "if-let rhs",
                "if-let Some x = actions A for G do 1 else 0 end",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("Actions("),
                "parser must not produce Actions AST for {label}, got: {dbg}"
            );
        }

        // `f actions A for G do lit:sym<int> = ctx -> 1 end` must neither lex
        // `:sym<int>` in actions mode nor enter `parse_actions`.
        let sym_call = "f actions A for G do\n    lit:sym<int> = ctx -> 1\nend";
        let toks = Lexer::lex(Source::source(sym_call))
            .expect("call with actions-like tokens must lex cleanly");
        assert!(
            !toks
                .item
                .iter()
                .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
            "lexer must not enter actions mode for `{sym_call}`"
        );
        let tree = Reader::read(toks).expect("reader must succeed");
        let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
            .expect("expander must succeed");
        match Parser::parse(expanded) {
            Ok((ast, _)) => {
                let dbg = format!("{:?}", ast);
                assert!(
                    !dbg.contains("Actions("),
                    "parser must not enter `parse_actions`, got: {dbg}"
                );
            }
            Err(err) => {
                let msg = format!("{}", err);
                assert!(
                    !msg.contains("action") && !msg.contains("grammar"),
                    "parser must not fail inside `parse_actions`, got: {msg}"
                );
            }
        }
    }

    #[test]
    fn wave12e_audit_round6_cond_bind_and_header_parity() {
        use crate::compiler::expand::Expander;
        use crate::construct::token::Token;

        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();

        // 1. [A6-H2] Bare tuple patterns in list/set/record/map contexts must NOT
        //    produce `Grammar` or `Actions` AST nodes (both with and without prelude
        //    macros so Expander's `eq_belongs_to_conditional_bind_tt` is exercised directly).
        for (label, src) in [
            (
                "list if-let bare tuple",
                "[if-let a, b = grammar do token f { :a 1 } end]",
            ),
            (
                "list second elem if-let bare tuple",
                "[1, if-let a, b = grammar do token f { :a 1 } end]",
            ),
            (
                "set if-let bare tuple",
                "#{ if-let a, b = grammar do token f { :a 1 } end }",
            ),
            (
                "list when-match bare tuple",
                "[when-match a, b = grammar do token f { :a 1 } end]",
            ),
            (
                "record field if-let bare tuple",
                "Rec { k = if-let a, b = grammar do token f { :a 1 } end }",
            ),
            (
                "list if-let bare tuple actions",
                "[if-let a, b = actions A for G do 1 end]",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            assert!(
                !toks
                    .item
                    .iter()
                    .any(|t| matches!(t.item, Token::Lit(Lit::Regex(_)))),
                "lexer must not enter grammar mode for {label}"
            );
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree.clone(), &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("RegexProgram") && !dbg.contains("\"lit:sym<int>\""),
                "parser must not produce compiled grammar/actions AST for {label}, got: {dbg}"
            );
        }

        // Verify `Expander::eq_belongs_to_conditional_bind_tt` directly in list/set/brace
        // contexts (even when `if-let` is shadowed so it is not expanded first): inner
        // `when` macro must still expand instead of being skipped as a grammar block.
        let mut when_only_env = crate::compiler::expand::MacroModule::default();
        if let Some(when_macro) = prelude_macros.macros.get("when") {
            when_only_env
                .macros
                .insert("when".to_string(), when_macro.clone());
        }
        for (label, src) in [
            (
                "shadowed list if-let",
                "[if-let a, b = grammar do when true do 1 end end]",
            ),
            (
                "shadowed brace if-let",
                "Rec { k = if-let a, b = grammar do when true do 1 end end }",
            ),
            (
                "shadowed set if-let",
                "#{ if-let a, b = grammar do when true do 1 end end }",
            ),
            (
                "shadowed map if-let",
                "{ :k if-let a, :k2 b = grammar do when true do 1 end end }",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &when_only_env)
                .unwrap_or_else(|e| panic!("when-only expand failed for {label}: {e}"));
            let exp_dbg = format!("{:?}", expanded);
            assert!(
                exp_dbg.contains("Iden(\"if\")"),
                "expander must not treat `{label}` as a grammar block, got: {exp_dbg}"
            );
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parser must not enter `parse_grammar` for {label}: {e}"));
            let ast_dbg = format!("{:?}", ast);
            assert!(
                !ast_dbg.contains("RegexProgram") && !ast_dbg.contains("Actions("),
                "parser must not produce grammar/actions AST for {label}, got: {ast_dbg}"
            );
        }

        // Verify `Parser::eq_belongs_to_conditional_bind_tt` directly across
        // bare-tuple commas, non-start `if-let`, zero-token `(if-let, x = ...)`,
        // `if-let if-let =`, `else,`, and completed sibling `if-let` expressions.
        for (label, src, expected) in [
            ("bare tuple if-let", "if-let a, b =", true),
            ("bare tuple when-match", "when-match a, b =", true),
            ("double if-let pat", "if-let if-let =", true),
            ("fn param if-let", "f if-let y =", false),
            ("ctor pat if-let", "Pair if-let y =", false),
            ("zero-token comma if-let", "if-let, x =", false),
            ("zero-token eq if-let", "if-let =", false),
            ("zero-token ascription if-let", "if-let :: Int, x =", false),
            ("else comma break", "if-let a else, x =", false),
            (
                "sibling after completed if-let",
                "if-let a, b = 1 do 2 end, x =",
                false,
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let line = match &tree.item {
                TokenTree::Block(lines) => &lines[0].item,
                other => panic!("expected block for {label}, got {other:?}"),
            };
            assert_eq!(
                Parser::eq_belongs_to_conditional_bind_tt(line, false),
                expected,
                "unexpected `eq_belongs_to_conditional_bind_tt` result for {label}: `{src}`"
            );
        }

        // 2. [A6-H3 / B6-L1] Non-start `if-let`, zero-token `(if-let, x = ...)`,
        //    sibling list item after completed `if-let`, and continuation-head
        //    multiline `grammar`/`actions` headers MUST parse as real grammars/actions.
        for (label, src) in [
            (
                "fn param if-let grammar",
                "f if-let y = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
            (
                "ctor as-pat if-let grammar",
                "Pair if-let as p = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
            (
                "ctor tuple-pat if-let grammar",
                "Pair if-let, y = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
            (
                "paren zero-token comma if-let grammar",
                "(if-let, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend)",
            ),
            (
                "list sibling after completed if-let",
                "[if-let a, b = 1 do 2 end, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            ),
            (
                "multiline grammar and",
                "grammar\nand do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("RegexProgram") && dbg.contains("ascii: true"),
                "expected compiled `:a` grammar AST for {label}, got: {dbg}"
            );
        }

        for (label, src) in [
            (
                "fn param if-let actions",
                "grammar G do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nf if-let y = actions A for G do\n    lit:sym<int> = ctx -> 1\nend",
            ),
            (
                "multiline actions with for G",
                "grammar G do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nactions\nwith for G do\n    lit:sym<int> = ctx -> 1\nend",
            ),
            (
                "multiline actions A for with",
                "grammar with do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nactions A for\nwith do\n    lit:sym<int> = ctx -> 1\nend",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            assert!(
                toks.item
                    .iter()
                    .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
                "lexer must enter actions mode for {label}"
            );
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("\"lit:sym<int>\""),
                "expected compiled actions AST with `lit:sym<int>` handler for {label}, got: {dbg}"
            );
        }
    }

    #[test]
    fn wave12e_audit_round7_container_prefix_and_multiline_cond_bind() {
        use crate::compiler::expand::Expander;
        use crate::construct::token::Token;

        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();
        let mut when_only_env = crate::compiler::expand::MacroModule::default();
        if let Some(when_macro) = prelude_macros.macros.get("when") {
            when_only_env
                .macros
                .insert("when".to_string(), when_macro.clone());
        }

        // 1. [A7-H2] All 4 comma-splitting containers preserve the full pre-comma
        //    container prefix so `Parser::cur_allows_grammar_header` refuses to
        //    enter `parse_grammar` / `parse_actions` whenever `if-let` is shadowed
        //    (or in maps even under the default prelude).
        for (label, src, use_prelude) in [
            (
                "shadowed list if-let grammar flags",
                "[if-let a, b = grammar do flags #{:i} end]",
                false,
            ),
            (
                "shadowed set if-let grammar flags",
                "#{ if-let a, b = grammar do flags #{:i} end }",
                false,
            ),
            (
                "shadowed record if-let grammar flags",
                "Rec { k = if-let a, b = grammar do flags #{:i} end }",
                false,
            ),
            (
                "shadowed map if-let grammar flags",
                "{ :k if-let a, :k2 b = grammar do flags #{:i} end }",
                false,
            ),
            (
                "default-prelude map if-let grammar flags",
                "{ :k if-let a, :k2 b = grammar do flags #{:i} end }",
                true,
            ),
            (
                "shadowed list if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\n[if-let a, b = actions A for Base do top = ctx -> 1 end]",
                false,
            ),
            (
                "shadowed list spread if-let grammar flags",
                "[if-let a, ..b = grammar do flags #{:i} end]",
                false,
            ),
            (
                "shadowed set spread if-let grammar flags",
                "#{ if-let a, ..b = grammar do flags #{:i} end }",
                false,
            ),
            (
                "shadowed map spread if-let grammar flags",
                "{ ..if-let a, ..b = grammar do flags #{:i} end }",
                false,
            ),
        ] {
            let env = if use_prelude {
                &prelude_macros
            } else {
                &when_only_env
            };
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, env)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("RegexProgram") || label.contains("actions"),
                "parser must not enter `parse_grammar` for {label}, got: {dbg}"
            );
            assert!(
                !dbg.contains("Actions("),
                "parser must not enter `parse_actions` for {label}, got: {dbg}"
            );
        }

        // Direct `eq_belongs_to_conditional_bind_tt(..., true)` checks for brace lines.
        for (label, src, expected) in [
            ("brace keyword key if-let", "{ :k if-let a, :k2 b = 1 }", true),
            ("brace second entry key if-let", "{ :a 1, :k if-let a, :k2 b = 1 }", true),
            ("brace ident key if-let", "{ k if-let a, :k2 b = 1 }", false),
            ("brace field-access key if-let", "{ obj.0 if-let a, :k2 b = 1 }", false),
            ("brace spread if-let", "{ ..if-let a, ..b = 1 }", true),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let brace_line = match &tree.item {
                TokenTree::Block(lines) => match &lines[0].item[0].item {
                    TokenTree::Brace(blines) => &blines[0].item,
                    other => panic!("expected brace for {label}, got {other:?}"),
                },
                other => panic!("expected block for {label}, got {other:?}"),
            };
            // Slice up through `=`.
            let eq_pos = brace_line
                .iter()
                .rposition(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))
                .unwrap();
            assert_eq!(
                Parser::eq_belongs_to_conditional_bind_tt(&brace_line[..=eq_pos], true),
                expected,
                "unexpected brace `eq_belongs_to_conditional_bind_tt` result for {label}"
            );
        }

        // 2. [A7-H1 / B7-H1] Multiline bare-tuple `when-match` / `if-let` inside
        //    `[...]` and `#{...}` stay out of grammar/actions mode across Lexer,
        //    Expander, and Parser.
        for (label, src) in [
            (
                "multiline list when-match grammar",
                "[when-match Some a\n b = grammar do flags #{:foo} end]",
            ),
            (
                "multiline set when-match grammar",
                "#{ when-match Some a\n b = grammar do flags #{:foo} end }",
            ),
            (
                "multiline list if-let grammar",
                "[if-let a\n b = grammar do\n    token = 1\n    ()\nend]",
            ),
            (
                "multiline list if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\n[if-let a\n b = actions A for Base do\n    top = ctx -> 1\nend]",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("Actions("),
                "parser must not enter `parse_actions` for {label}, got: {dbg}"
            );
            if !label.contains("actions") {
                assert!(
                    !dbg.contains("RegexProgram"),
                    "parser must not enter `parse_grammar` for {label}, got: {dbg}"
                );
            }
        }

        // 3. Normal multi-entry containers MUST continue allowing real grammars
        //    and actions cleanly across `[...]`, `#{...}`, `Rec { ... }`, `{ ... }`,
        //    and `Some { ... }`.
        for (label, src) in [
            (
                "list second elem grammar",
                "[1, grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            ),
            (
                "set grammar",
                "#{ grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "record second field grammar",
                "Rec { a = 1, b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "map second entry grammar",
                "{ :a 1, :g grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "map first entry grammar",
                "{ :g grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "ctor map grammar",
                "Some { :g grammar do\n    flags #{:a}\n    token top { \\d+ }\nend }",
            ),
            (
                "list sibling after completed if-let",
                "[if-let a, b = 1 do 2 end, x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend]",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("RegexProgram") && dbg.contains("ascii: true"),
                "expected compiled `:a` grammar AST for {label}, got: {dbg}"
            );
        }

        for (label, src) in [
            (
                "list second elem actions",
                "grammar Base do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\n[1, actions A for Base do\n    lit:sym<int> = ctx -> 1\nend]",
            ),
            (
                "record second field actions",
                "grammar Base do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nRec { a = 1, b = actions A for Base do\n    lit:sym<int> = ctx -> 1\nend }",
            ),
            (
                "map second entry actions",
                "grammar Base do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\n{ :a 1, :act actions A for Base do\n    lit:sym<int> = ctx -> 1\nend }",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            assert!(
                toks.item
                    .iter()
                    .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
                "lexer must enter actions mode for {label}"
            );
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("\"lit:sym<int>\""),
                "expected compiled actions AST with `lit:sym<int>` handler for {label}, got: {dbg}"
            );
        }
    }

    #[test]
    fn wave12e_audit_round8_subcursor_fn_clause_impl_arms_and_pattern_guards() {
        use crate::compiler::expand::Expander;
        use crate::construct::token::Token;

        let (_, prelude_macros) = crate::prelude::parse_prelude(&mut HashMap::new()).unwrap();

        // Direct check that `Cursor::subslice` preserves `in_brace`.
        let sample_toks = Lexer::lex(Source::source("a b c")).expect("lex sample");
        let sample_tree = Reader::read(sample_toks).expect("read sample");
        let sample_line = match &sample_tree.item {
            TokenTree::Block(lines) => &lines[0].item,
            other => panic!("expected block, got {other:?}"),
        };
        let brace_cur = Cursor::at_in_brace(sample_line, 0);
        let brace_sub = brace_cur.subslice(1, 3);
        assert!(brace_sub.in_brace);
        assert_eq!(brace_sub.idx, 1);
        assert_eq!(brace_sub.trees.len(), 3);
        let plain_cur = Cursor::at(sample_line, 0);
        let plain_sub = plain_cur.subslice(1, 3);
        assert!(!plain_sub.in_brace);

        // 1. [B8-H1] Sub-cursors inside `{ ... }` (`handle`,
        //    `restart`, `if`, `match`) preserve `in_brace = true` under the
        //    default prelude so `grammar` / `actions` do not enter header mode.
        for (label, src) in [
            (
                "map handle grammar flags",
                "{ :k if-let a, :k2 handle b = grammar do flags #{:i} end with do | E _ -> 1 end }",
            ),
            (
                "map handle grammar when",
                "{ :k if-let a, :k2 handle b = grammar do when true do 1 end end with do | E _ -> 1 end }",
            ),
            (
                "map restart grammar flags",
                "{ :k if-let a, :k2 restart b = grammar do flags #{:i} end with do | :r _ -> 1 end }",
            ),
            (
                "map restart grammar when",
                "{ :k if-let a, :k2 restart b = grammar do when true do 1 end end with do | :r _ -> 1 end }",
            ),
            (
                "map if-handle grammar flags",
                "{ :k if-let a, :k2 if handle b = grammar do flags #{:i} end with do | E _ -> true end do 1 end }",
            ),
            (
                "map if-handle grammar when",
                "{ :k if-let a, :k2 if handle b = grammar do when true do 1 end end with do | E _ -> true end do 1 end }",
            ),
            (
                "map match-handle grammar flags",
                "{ :k if-let a, :k2 match handle b = grammar do flags #{:i} end with do | E _ -> 1 end do | _ -> 1 end }",
            ),
            (
                "map match-handle grammar when",
                "{ :k if-let a, :k2 match handle b = grammar do when true do 1 end end with do | E _ -> 1 end do | _ -> 1 end }",
            ),
            (
                "map if-match-handle grammar flags",
                "{ :k if-let a, :k2 if match handle b = grammar do flags #{:i} end with do | E _ -> 1 end do | _ -> true end do 1 end }",
            ),
            (
                "map handle actions",
                "grammar Base do\n    token top { \\d+ }\nend\n{ :k if-let a, :k2 handle b = actions A for Base do top = ctx -> 1 end with do | E _ -> 1 end }",
            ),
            (
                "map restart actions",
                "grammar Base do\n    token top { \\d+ }\nend\n{ :k if-let a, :k2 restart b = actions A for Base do top = ctx -> 1 end with do | :r _ -> 1 end }",
            ),
            (
                "map if-handle actions",
                "grammar Base do\n    token top { \\d+ }\nend\n{ :k if-let a, :k2 if handle b = actions A for Base do top = ctx -> 1 end with do | E _ -> true end do 1 end }",
            ),
            (
                "map match-handle actions",
                "grammar Base do\n    token top { \\d+ }\nend\n{ :k if-let a, :k2 match handle b = actions A for Base do top = ctx -> 1 end with do | E _ -> 1 end do | _ -> 1 end }",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("Actions("),
                "parser must not enter `parse_actions` for {label}, got: {dbg}"
            );
            if !label.contains("actions") {
                assert!(
                    !dbg.contains("RegexProgram"),
                    "parser must not enter `parse_grammar` for {label}, got: {dbg}"
                );
            }
        }

        // 2. [A8-H1, A8-H2, B8-H2] Function clauses, `impl` methods, and
        //    comma/bar-split guarded arms preserve full line prefixes.
        for (label, src) in [
            (
                "zero-shadow fn clause guard if-let grammar flags",
                "f x if if-let a = grammar do flags #{:foo} end",
            ),
            (
                "zero-shadow fn clause guard if-let grammar when",
                "f x if if-let a = grammar do when true do 1 end end",
            ),
            (
                "zero-shadow fn clause guard if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\nf x if if-let a = actions A for Base do top = ctx -> 1 end",
            ),
            (
                "shadowed fn clause if-let grammar when",
                "if-let = 0\nif-let x = grammar do when true do 1 end end",
            ),
            (
                "shadowed fn clause if-let grammar flags",
                "if-let = 0\nif-let x = grammar do flags #{:foo} end",
            ),
            (
                "shadowed fn clause if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\nif-let = 0\nif-let x = actions A for Base do top = ctx -> 1 end",
            ),
            (
                "impl comma method if-let grammar when",
                "if-let = x -> x\nimpl T for Int do f = if-let a, g = grammar do when true do 1 end end end",
            ),
            (
                "impl comma method if-let grammar flags",
                "if-let = x -> x\nimpl T for Int do f = if-let a, g = grammar do flags #{:foo} end end",
            ),
            (
                "impl comma method if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\nif-let = x -> x\nimpl T for Int do f = if-let a, g = actions A for Base do top = ctx -> 1 end end",
            ),
            (
                "impl comma fn-clause method if-let grammar when",
                "if-let = x -> x\nimpl T for Int do f = if-let a, g x = grammar do when true do 1 end end end",
            ),
            (
                "impl comma guarded fn-clause method if-let grammar flags",
                "if-let = x -> x\nimpl T for Int do f = if-let a, g x if b = grammar do flags #{:foo} end end",
            ),
            (
                "match comma guarded arm if-let grammar when",
                "if-let = x -> x\nmatch 1 do 0 -> if-let a, 1 if b = grammar do when true do 1 end end -> 2 end",
            ),
            (
                "match comma guarded arm if-let grammar flags",
                "if-let = x -> x\nmatch 1 do 0 -> if-let a, 1 if b = grammar do flags #{:foo} end -> 2 end",
            ),
            (
                "match bar guarded arm if-let grammar when",
                "if-let = x -> x\nmatch 1 do | 0 -> if-let a | 1 if b = grammar do when true do 1 end end -> 2 end",
            ),
            (
                "match bar guarded arm if-let grammar flags",
                "if-let = x -> x\nmatch 1 do | 0 -> if-let a | 1 if b = grammar do flags #{:foo} end -> 2 end",
            ),
            (
                "match bar guarded arm if-let actions",
                "grammar Base do\n    token top { \\d+ }\nend\nif-let = x -> x\nmatch 1 do | 0 -> if-let a | 1 if b = actions A for Base do top = ctx -> 1 end -> 2 end",
            ),
            (
                "handle bar guarded arm if-let grammar when",
                "if-let = x -> x\nhandle 1 with do | E 0 -> if-let a | E 1 if b = grammar do when true do 1 end end -> 2 end",
            ),
            (
                "on-raise bar guarded arm if-let grammar when",
                "if-let = x -> x\ndo\n    on-raise do | :a -> if-let a | :b if b = grammar do when true do 1 end end -> 2 end\n    1\nend",
            ),
            (
                "on-warn bar guarded arm if-let grammar when",
                "if-let = x -> x\ndo\n    on-warn do | :a -> if-let a | :b if b = grammar do when true do 1 end end -> 2 end\n    1\nend",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                !dbg.contains("Actions("),
                "parser must not enter `parse_actions` for {label}, got: {dbg}"
            );
            if !label.contains("actions") {
                assert!(
                    !dbg.contains("RegexProgram"),
                    "parser must not enter `parse_grammar` for {label}, got: {dbg}"
                );
            }
        }

        // 3. Contrast: valid `grammar` / `actions` headers in `handle`,
        //    fn clauses, `impl`, `match`, `restart` MUST keep compiling cleanly.
        for (label, src) in [
            (
                "map handle valid grammar",
                "{ :k 1, :k2 handle b = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend with do | E _ -> b end }",
            ),
            (
                "fn clause valid grammar",
                "f x = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
            (
                "fn guarded clause valid grammar",
                "f x if x > 0 = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend",
            ),
            (
                "impl comma valid grammar",
                "impl T for Int do f = 1, g = grammar do\n    flags #{:a}\n    token top { \\d+ }\nend end",
            ),
            (
                "match bar arm valid grammar",
                "match 1 do | 1 -> grammar do\n    flags #{:a}\n    token top { \\d+ }\nend end",
            ),
            (
                "match comma arm valid grammar",
                "match 1 do 0 -> 1, 1 -> grammar do\n    flags #{:a}\n    token top { \\d+ }\nend end",
            ),
            (
                "handle bar arm valid grammar",
                "handle 1 with do | E _ -> grammar do\n    flags #{:a}\n    token top { \\d+ }\nend end",
            ),
            (
                "restart bar arm valid grammar",
                "restart 1 with do | :r _ -> grammar do\n    flags #{:a}\n    token top { \\d+ }\nend end",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("RegexProgram") && dbg.contains("ascii: true"),
                "expected compiled `:a` grammar AST for {label}, got: {dbg}"
            );
        }

        for (label, src) in [
            (
                "fn clause valid actions",
                "grammar Base do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nf x = actions A for Base do\n    lit:sym<int> = ctx -> 1\nend",
            ),
            (
                "impl comma valid actions",
                "grammar Base do\n    proto token lit { <*> }\n    multi token lit:sym<int> { \\d+ }\nend\nimpl T for Int do f = 1, g = actions A for Base do\n    lit:sym<int> = ctx -> 1\nend end",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            assert!(
                toks.item
                    .iter()
                    .any(|t| matches!(&t.item, Token::Iden(s) if s == "lit:sym<int>")),
                "lexer must enter actions mode for {label}"
            );
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let (ast, _) = Parser::parse(expanded)
                .unwrap_or_else(|e| panic!("parse failed for {label}: {e}"));
            let dbg = format!("{:?}", ast);
            assert!(
                dbg.contains("\"lit:sym<int>\""),
                "expected compiled actions AST with `lit:sym<int>` handler for {label}, got: {dbg}"
            );
        }

        // 4. [A8-L1] `grammar` / `actions` in pattern position MUST be rejected
        //    as invalid patterns rather than entering `parse_grammar` / `parse_actions`.
        for (label, src, forbidden_substr) in [
            (
                "match pattern grammar",
                "match x do | grammar do flags #{:foo} end -> 1 end",
                "Unknown grammar flag",
            ),
            (
                "match paren pattern grammar",
                "match x do | (grammar do flags #{:a}\n token top { \\d+ } end) -> 1 end",
                "Unknown grammar flag",
            ),
            (
                "fn clause param pattern grammar",
                "f grammar do flags #{:foo} end x = 1",
                "Unknown grammar flag",
            ),
            (
                "fn clause paren param pattern grammar",
                "f (grammar do flags #{:a}\n token top { \\d+ } end) = 1",
                "Unknown grammar flag",
            ),
            (
                "match pattern actions",
                "match x do | actions A for Base do top = ctx -> 1 end -> 1 end",
                "Unknown grammar `Base`",
            ),
            (
                "fn clause param pattern actions",
                "f actions A for Base do top = ctx -> 1 end x = 1",
                "Unknown grammar `Base`",
            ),
            (
                "fn clause paren param pattern actions",
                "f (actions A for Base do top = ctx -> 1 end) = 1",
                "Unknown grammar `Base`",
            ),
        ] {
            let toks = Lexer::lex(Source::source(src))
                .unwrap_or_else(|e| panic!("lex failed for {label}: {e}"));
            let tree = Reader::read(toks)
                .unwrap_or_else(|e| panic!("read failed for {label}: {e}"));
            let (expanded, _) = Expander::expand_with_env(tree, &prelude_macros)
                .unwrap_or_else(|e| panic!("expand failed for {label}: {e}"));
            let err = Parser::parse(expanded)
                .expect_err(&format!("expected invalid-pattern error for {label}"));
            let msg = format!("{}", err);
            assert!(
                !msg.contains(forbidden_substr),
                "{label} must reject as invalid pattern rather than entering grammar/actions parser, got: {msg}"
            );
        }
    }

    #[test]
    fn audit_r1_placeholder_lambda_synthesizes_unforgeable_hash_names() {
        let toks = Lexer::lex(Source::source("#(%1 + %2)")).expect("lex");
        let tree = Reader::read(toks).expect("read");
        let (_ast, symbols) = Parser::parse(tree).expect("parse");
        let has_p1 = symbols.keys().any(|n| n.starts_with("__kikko_p1#"));
        let has_p2 = symbols.keys().any(|n| n.starts_with("__kikko_p2#"));
        assert!(
            has_p1 && has_p2,
            "placeholder lambda must synthesize unforgeable `__kikko_pN#id` symbols, got: {:?}",
            symbols.keys().collect::<Vec<_>>()
        );
        assert!(
            !symbols
                .keys()
                .any(|n| n.starts_with("__kikko_p1_") || n.starts_with("__kikko_p2_")),
            "placeholder lambda must not use underscore-only `__kikko_pN_id` names: {:?}",
            symbols.keys().collect::<Vec<_>>()
        );
    }

    #[test]
    fn wave13b15_multi_match_tuples_and_cond_parser_matrix() {
        // 1. Point-free `match do` is retired; `match do 1 end do ... end` still works.
        assert!(parse_source("match do | 1 -> :a | _ -> :b end").is_err());
        assert!(parse_source("match do 1 -> :a end").is_err());
        assert!(parse_source("match do 1 end").is_err());
        assert!(parse_source("match do 1 end do | 1 -> :one | _ -> :other end").is_ok());

        // 2. `<&>` is retired; `name :: multi` supports omitted-name, recited-name, and one-line forms.
        assert!(parse_source("f :: <&>\nf :a = 1").is_err());
        assert!(parse_source("f :: multi\n    | :dev -> 8080\n    | :prod -> 443").is_ok());
        assert!(parse_source("f :: multi | :dev -> 8080 | :prod -> 443; f :prod").is_ok());
        assert!(parse_source("f :: multi\nf | :dev -> 8080\nf | :prod -> 443").is_ok());
        assert!(parse_source("f :: multi\nf | :http\n  | :dev -> 80\nf | :prod -> 443").is_ok());
        // Polymorphic type variable named `multi` still parses cleanly.
        assert!(parse_source("f :: multi -> multi\nf = x -> x").is_ok());

        // Strict `multi` rejections: 0-clause, mixed forms, mismatched recited names, old `=`, guards, stacked.
        for bad_multi in [
            "f :: multi",
            "f :: multi\nx = 1",
            "f :: multi; f | :a -> 1",
            "f :: multi\n    | :a -> 1\nf | :b -> 2",
            "f :: multi\nf | :a -> 1\n    | :b -> 2",
            "f :: multi\nbar | :a -> 1",
            "f :: multi\nf | :a -> 1\nbar | :b -> 2",
            "f :: multi\nf :a = 1",
            "f :: multi\nf = x -> x",
            "f :: multi\n    | (n :: Int) if n > 0 -> 1",
            "f :: multi\n    | (n :: Int) where n > 0 -> 1",
            "f :: Int -> Int\nf :: multi\n    | :a -> 1",
            "f :: multi\nf :: Int -> Int\nf x = x",
        ] {
            assert!(
                parse_source(bad_multi).is_err(),
                "expected parse rejection for invalid multi declaration:\n{}",
                bad_multi
            );
        }

        // 3. Parenthesized 1-element tuples `(e1,)` and trailing-comma guardrails.
        for good_tup in [
            "(1,)",
            "(1, 2,)",
            "((1, 2),)",
            "((1,), 2)",
            "((1,),)",
            "f :: (Int,) -> Int\nf (x,) = x",
        ] {
            assert!(
                parse_source(good_tup).is_ok(),
                "expected valid tuple syntax for `{good_tup}`"
            );
        }
        for bad_tup in ["(,)", "(1,,)", "(, 1)", "x = 1,", "1,"] {
            assert!(
                parse_source(bad_tup).is_err(),
                "expected parse rejection for `{bad_tup}`"
            );
        }

        // 4. Context-sensitive `cond do` and `cond` as a live variable.
        for good_cond in [
            "cond = 1; cond + 2",
            "f = cond -> cond",
            "if cond do 1 else 2 end",
            "if not cond do 1 else 2 end",
            "match cond do | true -> 1 | false -> 2 end",
            "match cond do | true -> 1 | false -> 2 end + do 99 end",
            "match cond do | a -> 1 | else -> 2 end do | 1 -> :one | _ -> :other end",
            "if cond do | a -> true | else -> false end do 1 else 2 end",
            "if flag do cond do | a -> 1 | else -> 2 end else 3 end",
            "if a do 1 else if cond do | b -> true | else -> false end do 2 else 3 end",
            "cond do | a -> 1 | b -> 2 end",
            "cond do | a -> 1 | else -> 2 end",
            "#(cond do | % >= 90 -> \"A\" | else -> \"F\" end)",
        ] {
            assert!(
                parse_source(good_cond).is_ok(),
                "expected valid parse for `{good_cond}`"
            );
        }
        for bad_cond in [
            "cond do end",
            "cond do | else -> 1 | a -> 2 end",
            "cond do | a -> 1 | else -> 2 | else -> 3 end",
            "cond do | a end",
            "cond do | -> 1 end",
            "cond do | a -> end",
        ] {
            assert!(
                parse_source(bad_cond).is_err(),
                "expected parse rejection for `{bad_cond}`"
            );
        }
    }

    #[test]
    fn wave13b15_audit_r1_parser_regressions() {
        // R1-A-HIGH-1: large run of typed lambdas (`x :: Int -> x + 1`) followed by a
        // large comment gap and `; y = 1` parses in linear time without quadratic
        // `as_multi_header_line` or `has_semi_between_spans` rescans.
        let mut sig_dos = String::with_capacity(128 * 1024);
        for _ in 0..3000 {
            sig_dos.push_str("x :: Int -> x + 1\n");
        }
        sig_dos.push_str(";; ");
        for _ in 0..4096 {
            sig_dos.push('a');
        }
        sig_dos.push_str("\n; y = 1\n");
        assert!(
            parse_source(&sig_dos).is_ok(),
            "long run of typed lambdas must parse cleanly in linear time"
        );
        // Combining stacked signatures with `multi` is still rejected cleanly.
        assert!(parse_source("f :: Int -> Int\nf :: multi\n    | :a -> 1\n").is_err());

        // R1-A-HIGH-2: long list of `if` expressions in a single token slice
        // (both with and without `grammar`) parses in linear time without
        // unconditional `rposition` scans per `if`.
        let mut if_chain = String::from("[");
        for i in 0..1500 {
            if i > 0 {
                if_chain.push_str(", ");
            }
            if_chain.push_str("if true do 1 else 2 end");
        }
        if_chain.push(']');
        assert!(
            parse_source(&if_chain).is_ok(),
            "1500-element `if` list must parse cleanly in linear time"
        );
        let mut grammar_if_chain = String::from("[");
        for i in 0..500 {
            if i > 0 {
                grammar_if_chain.push_str(", ");
            }
            grammar_if_chain.push_str(
                "if handle b = grammar do token a { 'x' } end with do | E _ -> true end do 1 else 2 end",
            );
        }
        grammar_if_chain.push(']');
        assert!(
            parse_source(&grammar_if_chain).is_ok(),
            "500-element `if handle ... grammar ...` list must parse cleanly in linear time"
        );

        // R1-A-HIGH-3: `parse_cond` checks nesting depth BEFORE parsing each arm
        // and raises `self.depth` across arm tests, arm bodies, and `else` arms.
        let mut huge_cond = String::from("cond do\n");
        for _ in 0..5000 {
            huge_cond.push_str("    | true -> 1\n");
        }
        huge_cond.push_str("end\n");
        let huge_err = parse_source(&huge_cond)
            .expect_err("5000-arm `cond` must fail closed at MAX_PARSE_DEPTH")
            .to_string();
        assert!(
            huge_err.contains("Maximum expression nesting depth"),
            "expected nesting depth error for huge `cond`, got: {huge_err}"
        );

        let mut nested_cond = String::new();
        for _ in 0..120 {
            nested_cond.push_str("cond do | true -> 1 | false -> 2 | else -> ");
        }
        nested_cond.push('0');
        for _ in 0..120 {
            nested_cond.push_str(" end");
        }
        let nested_err = parse_source(&nested_cond)
            .expect_err("120-level nested `cond` must fail closed at MAX_PARSE_DEPTH")
            .to_string();
        assert!(
            nested_err.contains("Maximum expression nesting depth"),
            "expected nesting depth error for 120-level nested `cond`, got: {nested_err}"
        );

        // R1-B-LOW-2: SetLitKey::Display renders 1-element tuples with trailing comma `(1,)`.
        let dup_err = parse_source("#{(1,), (1,)}")
            .expect_err("duplicate 1-element tuple in set literal must be rejected")
            .to_string();
        assert!(
            dup_err.contains("(1,)"),
            "duplicate 1-element tuple set error must render `(1,)`, got: {dup_err}"
        );

        // R1-B-LOW-4: `cond` called as a user function with a plain value block
        // parses as a normal function call, while `cond do end` and `cond do true -> 1 end`
        // still dispatch to `parse_cond`.
        assert!(
            parse_source("cond = x -> x + 1\ncond do a = 10; a + 5 end").is_ok(),
            "user function `cond` applied to plain value block must parse"
        );
        let empty_cond_err = parse_source("cond do end")
            .expect_err("`cond do end` must still dispatch to `parse_cond`")
            .to_string();
        assert!(
            empty_cond_err.contains("must contain at least one arm"),
            "expected cond empty-arm diagnostic, got: {empty_cond_err}"
        );
        let nobar_cond_err = parse_source("cond do true -> 1 end")
            .expect_err("`cond do true -> 1 end` must still dispatch to `parse_cond`")
            .to_string();
        assert!(
            nobar_cond_err.contains("Expected leading `|`"),
            "expected cond missing-bar diagnostic, got: {nobar_cond_err}"
        );

        // R1-B-LOW-5: `has_semi_between_spans` returns false across distinct macro origins
        // even when raw source bytes between the two offsets contain `;`.
        let src = Source::source("a = 1; b = 2");
        let origin_a = Arc::new(crate::common::MacroOrigin {
            macro_name: "m1".to_string(),
            call_site: Span::new(&src, 0, 1),
        });
        let origin_b = Arc::new(crate::common::MacroOrigin {
            macro_name: "m2".to_string(),
            call_site: Span::new(&src, 7, 1),
        });
        let sp_plain_1 = Span::new(&src, 0, 5);
        let sp_plain_2 = Span::new(&src, 7, 5);
        assert!(Parser::has_semi_between_spans(&sp_plain_1, &sp_plain_2));
        let sp_mac_1 = sp_plain_1.with_shared_macro_origin(&origin_a);
        let sp_mac_2 = sp_plain_2.with_shared_macro_origin(&origin_b);
        assert!(!Parser::has_semi_between_spans(&sp_mac_1, &sp_mac_2));
        assert!(!Parser::has_semi_between_spans(&sp_plain_1, &sp_mac_2));
    }

    #[test]
    fn wave13b15_audit_r2_match_owner_cache_and_sig_multi_validation() {
        // R2-A-HIGH-1: 3,000 `match cond do | true -> 1 end` items sharing one
        // slice must parse in linear time via `match_owner_cache`.
        let mut list_3k = String::with_capacity(110_000);
        list_3k.push_str("cond = true\n[");
        for i in 0..3000 {
            if i > 0 {
                list_3k.push_str(", ");
            }
            list_3k.push_str("match cond do | true -> 1 end");
        }
        list_3k.push_str("]\n");
        assert!(
            parse_source(&list_3k).is_ok(),
            "3,000 match cond expressions in a list must parse cleanly"
        );

        // R2-B-MED-2: non-signature lines directly above `x :: multi` must parse.
        assert!(
            parse_source("x :: Int -> x + 1\nx :: multi\n    | 0 -> 1\n    | (n :: Int) -> n\n")
                .is_ok()
        );
        assert!(
            parse_source("x :: Int + 1\nx :: multi\n    | 0 -> 1\n    | (n :: Int) -> n\n")
                .is_ok()
        );
        assert!(
            parse_source("x :: Int -> Int\nx :: multi\n    | 0 -> 1\n    | (n :: Int) -> n\n")
                .is_err()
        );
    }
}
