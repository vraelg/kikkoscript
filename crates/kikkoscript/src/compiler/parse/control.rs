use crate::{
    common::{
        Lit,
        Span, Spanned,
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, TokenTree},
        tree::{Base, HandleArm, HandleArmKind, Lambda, MatchArm, Pattern, RestartArm, AST},
    },
};

use super::{Cursor, Parser, Prec};

type HandleCapArms = (
    Option<Spanned<SharedSymbol>>,
    Vec<HandleArm<Spanned<AST>, SharedSymbol>>,
    Span,
);
type PhaserCapBlock<'a> = (
    Option<Spanned<SharedSymbol>>,
    &'a [Spanned<Vec<Spanned<TokenTree>>>],
    Span,
);
type HandleArmHead = (
    HandleArmKind<Spanned<AST>>,
    Spanned<Pattern<SharedSymbol>>,
    Option<usize>,
);

/// Returns `true` when source text between `prev.end()` and `curr.start()`
/// contains a newline (within the same `Source` buffer).
pub(crate) fn has_newline_between_spans(prev: &Span, curr: &Span) -> bool {
    if !Arc::ptr_eq(prev.source(), curr.source()) {
        return false;
    }
    let start = prev.end();
    let end = curr.start();
    if start > end {
        return false;
    }
    prev.source()
        .contents
        .get(start..end)
        .is_some_and(|gap| gap.contains('\n'))
}

/// Splits a `match` / `handle` / `restart` arm line into `(start, end)` token
/// ranges (preserving any leading `|` at `tokens[start]`), supporting:
/// - Same-line or-patterns (`| 1 | 2 | 3 -> :small`)
/// - Stacked cross-line or-patterns (`| Tok-Plus\n| Tok-Minus -> :additive`)
/// - Pattern union annotations (`| x :: Int | String -> ...`) and parenthesized
///   typed or-patterns (`| (x :: Int) | (x :: String) -> ...`)
/// - Arm-body union annotations (`| 1 | 2 -> y :: Int | String\n| 3 | 4 -> z`)
pub(super) fn split_arm_ranges(tokens: &[Spanned<TokenTree>]) -> Vec<(usize, usize)> {
    split_arm_ranges_with_cond_bind(tokens, false, false)
}

/// Like [`split_arm_ranges`], preserving `|` alternatives inside unexpanded
/// `if-let <pat> = <expr>` / `when-match <pat> = <expr>` patterns when the
/// corresponding conditional-bind macro is active (unshadowed).
pub(crate) fn split_arm_ranges_with_cond_bind(
    tokens: &[Spanned<TokenTree>],
    allow_if_let: bool,
    allow_when_match: bool,
) -> Vec<(usize, usize)> {
    if tokens.is_empty() {
        return Vec::new();
    }
    if !tokens[1..]
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
    {
        return vec![(0, tokens.len())];
    }
    let has_type_ann = tokens
        .iter()
        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "::"));
    let last_arrow_idx = if has_type_ann {
        tokens
            .iter()
            .rposition(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
    } else {
        None
    };
    // Precompute in one O(N) right-to-left pass whether the slice strictly
    // after `tokens[i]` reaches a top-level `->` before any unannotated `|`
    // delimiter, replacing per-bar forward scans.
    let starts_after = if has_type_ann {
        let mut arr = vec![false; tokens.len()];
        let mut res_no_ann = false;
        let mut res_ann = false;
        for i in (0..tokens.len()).rev() {
            arr[i] = res_no_ann;
            match &tokens[i].item {
                TokenTree::Op(op, _) if op == "::" => res_no_ann = res_ann,
                TokenTree::Op(op, _) if op == "->" => {
                    res_no_ann = true;
                    res_ann = true;
                }
                TokenTree::Iden(kw) if kw == "if" => res_ann = res_no_ann,
                TokenTree::Op(op, _) if op == "|" => res_no_ann = false,
                _ => {}
            }
        }
        arr
    } else {
        Vec::new()
    };
    let has_cond_bind_kw = (allow_if_let || allow_when_match)
        && tokens.iter().any(|t| {
            matches!(
                &t.item,
                TokenTree::Iden(kw)
                    if (allow_if_let && kw == "if-let") || (allow_when_match && kw == "when-match")
            )
        });
    let has_eq_before_arrow_or_block = if has_cond_bind_kw {
        let mut arr = vec![false; tokens.len()];
        let mut seen_eq_pat = false;
        let mut seen_eq_guard = false;
        for i in (0..tokens.len()).rev() {
            arr[i] = seen_eq_pat;
            match &tokens[i].item {
                TokenTree::Op(op, _) if op == "=" => {
                    seen_eq_pat = true;
                    seen_eq_guard = true;
                }
                TokenTree::Op(op, _) if op == "->" => {
                    seen_eq_pat = false;
                    seen_eq_guard = false;
                }
                TokenTree::Op(op, _) if op == "," => {
                    seen_eq_guard = false;
                }
                TokenTree::Block(_) => {
                    // Inside a guard (`if`/`where ... =`), `do ... end` blocks are valid
                    // guard expressions (`seen_eq_guard` stays intact); outside a guard,
                    // a `Block` terminates any incomplete conditional-bind pattern.
                    seen_eq_pat = false;
                }
                TokenTree::Iden(kw) if kw == "if" || kw == "where" => {
                    let prev_is_dot = i > 0
                        && matches!(&tokens[i - 1].item, TokenTree::Op(op, _) if op == ".");
                    if !prev_is_dot {
                        seen_eq_pat = seen_eq_guard;
                    }
                }
                TokenTree::Iden(kw)
                    if (allow_if_let && kw == "if-let")
                        || (allow_when_match && kw == "when-match") =>
                {
                    let prev_is_dot = i > 0
                        && matches!(&tokens[i - 1].item, TokenTree::Op(op, _) if op == ".");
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
        match &tok.item {
            TokenTree::Op(op, _) if op == "::" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                in_type_ann = true;
            }
            TokenTree::Op(op, _) if op == "->" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                in_type_ann = false;
                in_cond_bind_pat = false;
                in_cond_bind_guard = false;
                in_body = true;
            }
            TokenTree::Op(op, _) if op == "=" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                if in_cond_bind_pat {
                    in_cond_bind_pat = false;
                    in_cond_bind_guard = false;
                    in_type_ann = false;
                }
            }
            TokenTree::Block(_) => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                if !in_cond_bind_guard {
                    in_cond_bind_pat = false;
                }
                in_type_ann = false;
            }
            TokenTree::Op(op, _) if op == "," && in_body => {
                in_type_ann = false;
            }
            TokenTree::Iden(kw)
                if (allow_if_let && kw == "if-let") || (allow_when_match && kw == "when-match") =>
            {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                let prev_is_dot =
                    idx > 0 && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                let next_disqualifies = tokens.get(idx + 1).is_none_or(|t| {
                    matches!(
                        &t.item,
                        TokenTree::Op(op, _)
                            if matches!(op.as_str(), "=" | "::" | "," | "->" | "|")
                    )
                });
                if !prev_is_dot && !next_disqualifies && has_eq_before_arrow_or_block[idx] {
                    in_cond_bind_pat = true;
                    in_cond_bind_guard = false;
                }
            }
            TokenTree::Iden(kw) if kw == "if" || kw == "where" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                let prev_is_dot =
                    idx > 0 && matches!(&tokens[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                if !prev_is_dot && in_cond_bind_pat {
                    in_cond_bind_guard = true;
                }
                if kw == "if" {
                    in_type_ann = false;
                }
            }
            TokenTree::Op(op, _) if op == "|" => {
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
                        && has_newline_between_spans(&tokens[idx - 1].span, &tok.span)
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

/// Splits a `match` / `handle` / `restart` / `multi` / `cond` arm line on
/// top-level arm-delimiting `|` tokens, returning `(start, end)` token index
/// ranges into `tokens` with each arm's leading `|` stripped while keeping
/// same-line and stacked cross-line pattern `|` alternatives inside their arm range.
pub(super) fn split_arms_on_bar_ranges(tokens: &[Spanned<TokenTree>]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for (start, end) in split_arm_ranges(tokens) {
        let mut s = start;
        if s < end && matches!(&tokens[s].item, TokenTree::Op(op, _) if op == "|") {
            s += 1;
        }
        if s < end {
            out.push((s, end));
        }
    }
    out
}

/// Splits comma-separated inline arms (`1 -> :a, 2 -> :b` or `1 | 2 -> :a, 3 -> :b`)
/// within `tokens[range_start..range_end]`, returning `(start, end)` index ranges
/// into `tokens` while preserving commas inside tuple patterns (`1, 2 -> ...`)
/// and tuple bodies (`1 -> a, b`).
fn split_comma_match_arm_ranges(
    tokens: &[Spanned<TokenTree>],
    range_start: usize,
    range_end: usize,
) -> Vec<(usize, usize)> {
    let slice = &tokens[range_start..range_end];
    let last_arrow_idx = slice
        .iter()
        .rposition(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
        .map(|rel| range_start + rel);
    let mut parts = Vec::new();
    let mut start = range_start;
    let mut saw_arrow = false;
    for (rel, tok) in slice.iter().enumerate() {
        let idx = range_start + rel;
        match &tok.item {
            TokenTree::Op(op, _) if op == "->" => saw_arrow = true,
            TokenTree::Op(op, _)
                if op == "," && saw_arrow && last_arrow_idx.is_some_and(|p| p > idx) =>
            {
                if idx > start {
                    parts.push((start, idx));
                }
                start = idx + 1;
                saw_arrow = false;
            }
            _ => {}
        }
    }
    if start < range_end {
        parts.push((start, range_end));
    }
    parts
}

/// Rejects bare top-level `|` tokens inside a `handle`, `on-effect`, `on-raise`,
/// `on-warn`, `restart`, or `on-restart` head (which would visually suggest
/// combining multiple effect/condition/restart heads). Payload or-patterns must
/// be parenthesized or nested inside the payload (`| Ask (1 | 2) -> ...`).
fn reject_top_level_bar_in_handler_head(
    tokens: &[Spanned<TokenTree>],
    kind_desc: &str,
) -> Result<(), Syntax> {
    let mut in_type_ann = false;
    for tok in tokens {
        match &tok.item {
            TokenTree::Op(op, _) if op == "::" => in_type_ann = true,
            TokenTree::Op(op, _) if op == "|" && !in_type_ann => {
                return Err(Syntax::error(
                    &format!(
                        "Or-patterns `|` cannot combine multiple {} heads; write separate arms or parenthesize the payload pattern (e.g. `| Ask (1 | 2) -> ...`)",
                        kind_desc
                    ),
                    &tok.span,
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ControlBarKind {
    /// Body block must not begin with `|` (`if`, `if-let`, `when-match`, `module`, `grammar`, `actions`).
    Disallow,
    /// Body block begins with `|` (`match`, `with`, `handler`, `cond`, `on-*`).
    Require,
    /// Body block may begin with `|` or a plain expression (`when-pipe`, `some-pipe`).
    Optional,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IfInnerOwner {
    HandleBeforeWith,
    BindBeforeEq,
    ExpectDo {
        min_expr_start: Option<usize>,
        bar_kind: ControlBarKind,
        tentative: Option<(usize, usize)>,
        comma_sealed: Option<(usize, usize)>,
        first_non_arm: Option<usize>,
        push_k: usize,
        last_nb_finalize_k: Option<usize>,
    },
}

impl IfInnerOwner {
    #[inline]
    fn expect(min_expr_start: Option<usize>, bar_kind: ControlBarKind, push_k: usize) -> Self {
        Self::ExpectDo {
            min_expr_start,
            bar_kind,
            tentative: None,
            comma_sealed: None,
            first_non_arm: None,
            push_k,
            last_nb_finalize_k: None,
        }
    }
}

#[inline]
fn control_bar_accepts(bar_kind: ControlBarKind, is_bar: bool) -> bool {
    match bar_kind {
        ControlBarKind::Disallow => !is_bar,
        ControlBarKind::Require => is_bar,
        ControlBarKind::Optional => true,
    }
}

/// Returns `true` when `tree` is a `TokenTree::Block` whose first token is `|`,
/// unambiguously identifying a `do | ... end` arms block (since `|` is never a
/// valid prefix expression operator).
fn block_starts_with_bar(tree: &TokenTree) -> bool {
    matches!(
        tree,
        TokenTree::Block(lines)
            if lines
                .iter()
                .find_map(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
    )
}

/// Returns `true` when `tree` is a `TokenTree::Block` that should dispatch to
/// `cond do ... end` (starts with `|`, is empty so `parse_cond` reports the
/// empty-arms diagnostic, or has arrow-arm lines so missing `|` reports the
/// `cond` diagnostic), leaving `cond do a = 1; a + 2 end` to parse as a normal
/// call to a user function named `cond`.
pub(super) fn block_is_cond_arms(tree: &TokenTree) -> bool {
    let TokenTree::Block(lines) = tree else {
        return false;
    };
    lines.iter().all(|l| l.item.is_empty())
        || block_starts_with_bar(tree)
        || block_can_be_match_arms(tree)
}

/// Returns `true` when `tree` is a `TokenTree::Block` eligible to serve as a
/// `grammar [Name] do ... end` body (must not start with `|`, must not contain
/// a top-level `else`, and must not be a barless match-arms block).
pub(super) fn block_is_eligible_grammar_body(tree: &TokenTree) -> bool {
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

/// Returns `true` when `tree` is a `TokenTree::Block` whose lines can form
/// `match` arms (starts with `|`, or every non-empty line contains `->` with no
/// top-level `else`).
pub(crate) fn block_can_be_match_arms(tree: &TokenTree) -> bool {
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

fn is_if_cond_prefix_tok(tok: &TokenTree) -> bool {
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

#[inline(never)]
fn ast_contains_direct_defer(root: &AST) -> bool {
    let mut stack = vec![root];
    while let Some(ast) = stack.pop() {
        match ast {
            AST::Base(base) => match base {
                Base::Defer(_) => return true,
                Base::Block(_)
                | Base::Module(_, _)
                | Base::Handle { .. }
                | Base::Restart { .. } => {}
                Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    stack.push(&b.item);
                    for (_, v) in fs {
                        stack.push(&v.item);
                    }
                }
                Base::Assign(_, e)
                | Base::DeclareMut(_, e)
                | Base::MutAssign(_, e)
                | Base::Field(e, _)
                | Base::UnaryOp(_, e)
                | Base::TypeAscribe(e, _)
                | Base::Raise(e)
                | Base::Warn(e) => stack.push(&e.item),
                Base::TypeUse(tu) => stack.push(&tu.0.item),
                Base::Call(a, b) | Base::BinOp(_, a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                Base::If(c, t, e) => {
                    stack.push(&c.item);
                    stack.push(&t.item);
                    stack.push(&e.item);
                }
                Base::Match(s, arms) => {
                    stack.push(&s.item);
                    for a in arms {
                        if let Some(g) = &a.guard {
                            stack.push(&g.item);
                        }
                        stack.push(&a.body.item);
                    }
                }
                _ => {}
            },
            AST::Lambda(_) => {}
            AST::Sugar(sugar) => match sugar {
                crate::construct::tree::Sugar::Group(e) => stack.push(&e.item),
                crate::construct::tree::Sugar::Form(xs) => {
                    for x in xs {
                        stack.push(&x.item);
                    }
                }
                crate::construct::tree::Sugar::Comp(a, b)
                | crate::construct::tree::Sugar::Is(a, b) => {
                    stack.push(&a.item);
                    stack.push(&b.item);
                }
                _ => {}
            },
        }
    }
    false
}

struct OwnerBlockState {
    stack: Vec<IfInnerOwner>,
    unsat_indices: Vec<(usize, usize)>,
    tentative_non_bar_indices: Vec<usize>,
    non_bar_indices: Vec<usize>,
    handle_before_with_count: usize,
    popped_require: Vec<(usize, usize)>,
    popped_disallow: Vec<(usize, usize)>,
    popped_disallow_sealed: Vec<(usize, usize)>,
    definite_closed: Vec<(usize, bool, usize)>,
}

impl OwnerBlockState {
    #[inline]
    fn is_non_bar_owner(owner: &IfInnerOwner) -> bool {
        matches!(
            owner,
            IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                ..
            }
        )
    }

    #[inline]
    fn push_unsat(&mut self, owner: IfInnerOwner, push_k: usize) {
        let idx = self.stack.len();
        if Self::is_non_bar_owner(&owner) {
            self.non_bar_indices.push(idx);
        }
        self.unsat_indices.push((idx, push_k));
        self.stack.push(owner);
    }

    #[inline]
    fn pop_frame(&mut self) -> Option<IfInnerOwner> {
        let idx = self.stack.len().checked_sub(1)?;
        if self.unsat_indices.last().is_some_and(|&(u, _)| u == idx) {
            self.unsat_indices.pop();
        }
        if self.tentative_non_bar_indices.last().copied() == Some(idx) {
            self.tentative_non_bar_indices.pop();
        }
        if self.non_bar_indices.last().copied() == Some(idx) {
            self.non_bar_indices.pop();
        }
        self.stack.pop()
    }

    #[inline]
    fn mark_top_tentative(&mut self, blk_idx: usize, count: usize) {
        let idx = self.stack.len() - 1;
        let is_non_bar = Self::is_non_bar_owner(&self.stack[idx]);
        if let IfInnerOwner::ExpectDo {
            ref mut tentative, ..
        } = self.stack[idx]
        {
            *tentative = Some((blk_idx, count));
        }
        if self.unsat_indices.last().is_some_and(|&(u, _)| u == idx) {
            self.unsat_indices.pop();
        }
        if is_non_bar && self.tentative_non_bar_indices.last().copied() != Some(idx) {
            self.tentative_non_bar_indices.push(idx);
        }
    }

    #[inline]
    fn truncate_stack(&mut self, new_len: usize) {
        while self.stack.len() > new_len {
            self.pop_frame();
        }
    }

    #[inline]
    fn invalidate_popped(&mut self, is_bar: bool, push_k: usize) {
        if is_bar {
            while self.popped_require.last().is_some_and(|&(s, _)| s > push_k) {
                self.popped_require.pop();
            }
        } else {
            while self.popped_disallow.last().is_some_and(|&(s, _)| s > push_k) {
                self.popped_disallow.pop();
            }
        }
    }

    #[inline]
    fn maybe_clear_top_comma_sealed(&mut self) {
        let unsat_top = self.unsat_indices.last().map(|&(u, _)| u);
        let Some(&idx) = self.tentative_non_bar_indices.last() else {
            return;
        };
        if unsat_top.is_some_and(|u| idx <= u) {
            return;
        }
        let sealed = match self.stack[idx] {
            IfInnerOwner::ExpectDo { comma_sealed, .. } => comma_sealed,
            _ => None,
        };
        let Some((sealed_depth, sealed_cnt)) = sealed else {
            return;
        };
        let cleared = if self.stack.len() <= sealed_depth {
            true
        } else {
            match self.stack[sealed_depth] {
                IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Require,
                    tentative: Some((_, cur_cnt)),
                    ..
                } => cur_cnt < sealed_cnt,
                _ => true,
            }
        };
        if cleared {
            if let IfInnerOwner::ExpectDo {
                ref mut comma_sealed,
                ..
            } = self.stack[idx]
            {
                *comma_sealed = None;
            }
        }
    }

    #[inline]
    fn record_definite_close(
        &mut self,
        min_expr_start: Option<usize>,
        bar_kind: ControlBarKind,
        k: usize,
        allow_require: bool,
        saw_unmatched_with: bool,
    ) {
        let Some(s) = min_expr_start else {
            return;
        };
        if bar_kind == ControlBarKind::Disallow {
            self.definite_closed.push((s, false, k));
        } else if bar_kind == ControlBarKind::Require
            && allow_require
            && !saw_unmatched_with
            && self.non_bar_indices.is_empty()
        {
            self.definite_closed.push((s, true, k));
        }
    }

    /// Resolves a non-expression `TokenTree::Block` at index `k` against the
    /// active owner stack with multi-frame tentative cascade and mixed-kind
    /// shielding in O(1) amortized time. Returns `Some(k)` when `stack[0]`
    /// is definitively closed by `trees[k]`.
    fn on_block(
        &mut self,
        tok: &TokenTree,
        k: usize,
        saw_unmatched_with: bool,
    ) -> Option<usize> {
        let is_bar = block_starts_with_bar(tok);
        let can_be_arms = is_bar || block_can_be_match_arms(tok);

        // Finalize any inner tentative `match` (`Require`) frames on a non-`|`
        // block (only when an enclosing non-bar owner exists) and any inner
        // tentative `if` (`Disallow`) frames on a `|` block, tracking
        // `popped_require` and `popped_disallow` separately. On a non-`|`
        // block, any exposed `comma_sealed` `Disallow` / `Optional` frame (and
        // any tentative non-bar frames directly beneath it) finalizes at its
        // tentative block immediately without consuming `trees[k]`.
        let mut sealed_cascade = false;
        while self.stack.len() > 1 {
            let should_finalize_inner = match self.stack.last() {
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Require,
                    tentative: Some(_),
                    ..
                }) => !is_bar && !self.non_bar_indices.is_empty(),
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Disallow,
                    tentative: Some(_),
                    comma_sealed,
                    ..
                }) => is_bar || (!is_bar && (comma_sealed.is_some() || sealed_cascade)),
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Optional,
                    tentative: Some(_),
                    comma_sealed,
                    ..
                }) => !is_bar && (comma_sealed.is_some() || sealed_cascade),
                _ => false,
            };
            if should_finalize_inner {
                if let Some(IfInnerOwner::ExpectDo {
                    min_expr_start,
                    bar_kind,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                }) = self.pop_frame()
                {
                    let was_sealed_pop = !is_bar
                        && (comma_sealed.is_some() || sealed_cascade)
                        && bar_kind != ControlBarKind::Require;
                    if was_sealed_pop {
                        sealed_cascade = true;
                    }
                    if bar_kind == ControlBarKind::Require && !is_bar {
                        if let Some(&nb_idx) = self.non_bar_indices.last() {
                            if let IfInnerOwner::ExpectDo {
                                ref mut last_nb_finalize_k,
                                ..
                            } = self.stack[nb_idx]
                            {
                                *last_nb_finalize_k = Some(k);
                            }
                        }
                    }
                    if let Some(s) = min_expr_start {
                        if self.handle_before_with_count == 0 {
                            if bar_kind == ControlBarKind::Require && !(k == t + 1 && can_be_arms) {
                                self.popped_require.push((s, t));
                            } else if bar_kind == ControlBarKind::Disallow {
                                if was_sealed_pop {
                                    self.popped_disallow_sealed.push((s, t));
                                } else {
                                    self.popped_disallow.push((s, t));
                                }
                            }
                        }
                    }
                }
            } else {
                break;
            }
        }
        if !is_bar && self.stack.len() == 1 {
            if let IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                tentative: Some((t, _)),
                comma_sealed,
                ..
            } = self.stack[0]
            {
                if comma_sealed.is_some() || sealed_cascade {
                    return Some(t);
                }
            }
        }

        if self.stack.len() > 1 {
            match self.stack.last().copied() {
                Some(IfInnerOwner::ExpectDo {
                    min_expr_start,
                    bar_kind,
                    tentative: None,
                    ..
                }) => {
                    let push_k = self.unsat_indices.last().map_or(0, |&(_, pk)| pk);
                    self.invalidate_popped(is_bar, push_k);
                    let rejected = (bar_kind == ControlBarKind::Disallow && is_bar)
                        || (bar_kind == ControlBarKind::Require
                            && min_expr_start.is_some()
                            && !can_be_arms);
                    if !rejected {
                        self.pop_frame();
                        self.record_definite_close(
                            min_expr_start,
                            bar_kind,
                            k,
                            can_be_arms,
                            saw_unmatched_with,
                        );
                    } else if bar_kind == ControlBarKind::Require && min_expr_start.is_some() {
                        if let Some(IfInnerOwner::ExpectDo {
                            ref mut first_non_arm,
                            ..
                        }) = self.stack.last_mut()
                        {
                            first_non_arm.get_or_insert(k);
                        }
                    }
                }
                Some(IfInnerOwner::ExpectDo {
                    min_expr_start,
                    bar_kind,
                    tentative: Some((top_t, top_cnt)),
                    ..
                }) => {
                    let top_accepts_unbarred = !is_bar
                        && bar_kind == ControlBarKind::Require
                        && k == top_t + 1
                        && can_be_arms;
                    let unsat_accept = self.unsat_indices.last().copied().filter(|&(a, _)| {
                        matches!(
                            self.stack[a],
                            IfInnerOwner::ExpectDo {
                                min_expr_start: Some(_),
                                bar_kind: a_bk,
                                tentative: None,
                                ..
                            } if control_bar_accepts(a_bk, is_bar)
                                || (a_bk == ControlBarKind::Require && can_be_arms)
                        )
                    });
                    if let Some((a, a_push_k)) = unsat_accept {
                        self.invalidate_popped(is_bar, a_push_k);
                        if top_cnt == 1
                            && (control_bar_accepts(bar_kind, is_bar) || top_accepts_unbarred)
                        {
                            self.record_definite_close(
                                min_expr_start,
                                bar_kind,
                                k,
                                is_bar || top_accepts_unbarred,
                                saw_unmatched_with,
                            );
                        }
                        let highest_sealed = if !is_bar {
                            self.stack[a + 1..]
                                .iter()
                                .rposition(|f| {
                                    matches!(
                                        f,
                                        IfInnerOwner::ExpectDo {
                                            comma_sealed: Some(_),
                                            ..
                                        }
                                    )
                                })
                                .map(|rel| a + 1 + rel)
                        } else {
                            None
                        };
                        let mut pending_sum = 0usize;
                        for (rel, frame) in self.stack[a + 1..].iter().enumerate() {
                            let idx = a + 1 + rel;
                            if let IfInnerOwner::ExpectDo {
                                min_expr_start: f_ms,
                                bar_kind: f_bk,
                                tentative: Some((ft, fc)),
                                ..
                            } = *frame
                            {
                                if !is_bar
                                    && f_bk != ControlBarKind::Require
                                    && highest_sealed.is_some_and(|hs| idx <= hs)
                                {
                                    if f_bk == ControlBarKind::Disallow
                                        && self.handle_before_with_count == 0
                                    {
                                        if let Some(s) = f_ms {
                                            self.popped_disallow_sealed.push((s, ft));
                                        }
                                    }
                                    continue;
                                }
                                if control_bar_accepts(f_bk, is_bar)
                                    || (!is_bar
                                        && f_bk == ControlBarKind::Require
                                        && k == ft + 1
                                        && can_be_arms)
                                {
                                    pending_sum += fc;
                                }
                            }
                        }
                        self.truncate_stack(a + 1);
                        self.mark_top_tentative(k, pending_sum.max(1));
                    } else {
                        self.invalidate_popped(is_bar, 0);
                        let parent_idx = self.stack.len() - 2;
                        let parent_accepts = matches!(
                            self.stack[parent_idx],
                            IfInnerOwner::ExpectDo {
                                bar_kind: p_bk,
                                tentative: Some(_),
                                ..
                            } if control_bar_accepts(p_bk, is_bar)
                        );
                        if parent_accepts {
                            self.pop_frame();
                            if top_cnt == 1 && control_bar_accepts(bar_kind, is_bar) {
                                self.record_definite_close(
                                    min_expr_start,
                                    bar_kind,
                                    k,
                                    is_bar,
                                    saw_unmatched_with,
                                );
                            }
                            if let Some(IfInnerOwner::ExpectDo {
                                tentative: Some((ref mut pb, ref mut pcnt)),
                                ..
                            }) = self.stack.last_mut()
                            {
                                *pb = k;
                                *pcnt = (*pcnt + top_cnt).saturating_sub(1).max(1);
                            }
                            if is_bar && bar_kind == ControlBarKind::Require {
                                self.maybe_clear_top_comma_sealed();
                            }
                        } else if control_bar_accepts(bar_kind, is_bar) || top_accepts_unbarred {
                            if top_cnt > 1 {
                                if let Some(IfInnerOwner::ExpectDo {
                                    tentative: ref mut t,
                                    ..
                                }) = self.stack.last_mut()
                                {
                                    *t = Some((k, top_cnt - 1));
                                }
                            } else {
                                self.pop_frame();
                                self.record_definite_close(
                                    min_expr_start,
                                    bar_kind,
                                    k,
                                    is_bar || top_accepts_unbarred,
                                    saw_unmatched_with,
                                );
                            }
                            if is_bar && bar_kind == ControlBarKind::Require {
                                self.maybe_clear_top_comma_sealed();
                            }
                        }
                    }
                }
                Some(IfInnerOwner::HandleBeforeWith | IfInnerOwner::BindBeforeEq) => {
                    let push_k = self.unsat_indices.last().map_or(0, |&(_, pk)| pk);
                    self.invalidate_popped(is_bar, push_k);
                }
                None => {}
            }
            return None;
        }

        self.invalidate_popped(is_bar, 0);
        let IfInnerOwner::ExpectDo {
            bar_kind,
            tentative,
            ..
        } = self.stack[0]
        else {
            unreachable!();
        };
        if bar_kind == ControlBarKind::Require {
            if let Some((t, cnt)) = tentative {
                let accepts = is_bar || (k == t + 1 && can_be_arms);
                if !accepts {
                    return None;
                }
                if cnt > 1 {
                    if let IfInnerOwner::ExpectDo {
                        tentative: ref mut st_t,
                        ..
                    } = self.stack[0]
                    {
                        *st_t = Some((k, cnt - 1));
                    }
                    return None;
                }
            } else if !can_be_arms {
                if let IfInnerOwner::ExpectDo {
                    ref mut first_non_arm,
                    ..
                } = self.stack[0]
                {
                    first_non_arm.get_or_insert(k);
                }
                return None;
            }
        } else if bar_kind == ControlBarKind::Disallow {
            if is_bar {
                return None;
            }
            if let Some((_, cnt)) = tentative {
                if cnt > 1 {
                    if let IfInnerOwner::ExpectDo {
                        tentative: ref mut st_t,
                        ..
                    } = self.stack[0]
                    {
                        *st_t = Some((k, cnt - 1));
                    }
                    return None;
                }
            }
        }
        Some(k)
    }
}

/// Unified strictly O(N) owner-aware block finder for `if` (`outer_is_match == false`)
/// and `match` (`outer_is_match == true`).
///
/// Tracks inner `do ... end` owners (`handle`/`restart`...`with`, `if-let`/`when-match`,
/// `if`, `match`, `when-pipe`, `some-pipe`, `cond`, `grammar`, `actions`, `handler`,
/// `module`, `on-effect`, `on-raise`, `on-warn`, `on-restart`) and resolves contextual
/// `cond do | ... end` and `grammar [Name] do ... end` in a single left-to-right pass
/// via exact multi-frame tentative disambiguation and O(1) unsatisfied-ancestor indexing.
#[inline(never)]
pub(crate) fn find_owner_block(
    trees: &[Spanned<TokenTree>],
    start: usize,
    outer_is_match: bool,
    slice_id: u64,
    mut owner_cache: Option<&mut super::OwnerBlockCache>,
    mut grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> Option<usize> {
    if trees.is_empty() || start >= trees.len() {
        return None;
    }
    if let Some(cache) = owner_cache.as_deref() {
        if let Some(&found) = cache.definite.get(&(slice_id, start, outer_is_match)) {
            if found < trees.len() {
                return Some(found);
            }
        }
        if let Some(&cached) = cache
            .full
            .get(&(slice_id, trees.len(), start, outer_is_match))
        {
            return cached;
        }
    }
    let mut st = OwnerBlockState {
        stack: vec![IfInnerOwner::expect(
            Some(start),
            if outer_is_match {
                ControlBarKind::Require
            } else {
                ControlBarKind::Disallow
            },
            0,
        )],
        unsat_indices: vec![(0, 0)],
        tentative_non_bar_indices: Vec::new(),
        non_bar_indices: if outer_is_match { Vec::new() } else { vec![0] },
        handle_before_with_count: 0,
        popped_require: Vec::new(),
        popped_disallow: Vec::new(),
        popped_disallow_sealed: Vec::new(),
        definite_closed: Vec::new(),
    };
    let mut saw_unmatched_with = false;
    let mut broke_at_with = false;

    let mut k = start;
    while k < trees.len() {
        let tok = &trees[k];
        let prev_is_dot =
            k > start && matches!(&trees[k - 1].item, TokenTree::Op(op, _) if op == ".");
        let next_is_field_op = matches!(
            trees.get(k + 1).map(|t| &t.item),
            Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
        );
        match &tok.item {
            TokenTree::Block(_) => {
                // Expression blocks directly following a prefix/binary operator
                // (e.g., `+ do 99 end`) or at an owner's `min_expr_start`
                // (e.g., `match do 1 end do ... end`) never close an owner.
                let is_top_expr_block = match st.stack.last() {
                    Some(&IfInnerOwner::ExpectDo { min_expr_start, .. }) => {
                        min_expr_start == Some(k)
                            || (min_expr_start.is_some()
                                && k > start
                                && is_if_cond_prefix_tok(&trees[k - 1].item))
                    }
                    _ => false,
                };
                if is_top_expr_block {
                    if st.stack.len() == 1
                        && !outer_is_match
                        && k == start
                        && k + 1 >= trees.len()
                    {
                        return None;
                    }
                    k += 1;
                    continue;
                }
                if let Some(found) = st.on_block(&tok.item, k, saw_unmatched_with) {
                    if let Some(cache) = owner_cache {
                        if found == k {
                            cache
                                .definite
                                .insert((slice_id, start, outer_is_match), found);
                        }
                        for (s, is_m, blk) in st.definite_closed {
                            cache.definite.insert((slice_id, s, is_m), blk);
                        }
                        for (s, t) in st.popped_disallow_sealed {
                            cache
                                .full
                                .insert((slice_id, trees.len(), s, false), Some(t));
                        }
                        cache
                            .full
                            .insert((slice_id, trees.len(), start, outer_is_match), Some(found));
                    }
                    return Some(found);
                }
            }
            TokenTree::Op(op, _) if op == "," => {
                let unsat_top = st.unsat_indices.last().map(|&(u, _)| u);
                while st.stack.len() > 1
                    && matches!(
                        st.stack.last(),
                        Some(IfInnerOwner::ExpectDo {
                            bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                            tentative: Some(_),
                            ..
                        })
                    )
                {
                    if let Some(IfInnerOwner::ExpectDo {
                        min_expr_start: Some(s),
                        bar_kind: ControlBarKind::Disallow,
                        tentative: Some((t, _)),
                        ..
                    }) = st.pop_frame()
                    {
                        if st.handle_before_with_count == 0 {
                            if let Some(cache) = owner_cache.as_deref_mut() {
                                cache
                                    .full
                                    .insert((slice_id, trees.len(), s, false), Some(t));
                            }
                        }
                    }
                }
                if st.stack.len() == 1 && !outer_is_match {
                    if let IfInnerOwner::ExpectDo {
                        tentative: Some((t, _)),
                        ..
                    } = st.stack[0]
                    {
                        if let Some(cache) = owner_cache {
                            for (s, is_m, blk) in st.definite_closed {
                                cache.definite.insert((slice_id, s, is_m), blk);
                            }
                            for (s, t_sealed) in st.popped_disallow_sealed {
                                cache
                                    .full
                                    .insert((slice_id, trees.len(), s, false), Some(t_sealed));
                            }
                            cache
                                .full
                                .insert((slice_id, trees.len(), start, false), Some(t));
                        }
                        return Some(t);
                    }
                } else if let Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Require,
                    tentative: Some((_, top_cnt)),
                    ..
                }) = st.stack.last()
                {
                    let seal = (st.stack.len() - 1, top_cnt);
                    if let Some(&idx) = st.tentative_non_bar_indices.last() {
                        if unsat_top.is_none_or(|u| idx > u) {
                            if let IfInnerOwner::ExpectDo {
                                ref mut comma_sealed,
                                ..
                            } = st.stack[idx]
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
            TokenTree::Op(op, _) if op == "=" => {
                if matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq)) {
                    let top = st.stack.len() - 1;
                    st.stack[top] =
                        IfInnerOwner::expect(Some(k + 1), ControlBarKind::Disallow, k);
                    st.non_bar_indices.push(top);
                }
            }
            TokenTree::Iden(s) if !prev_is_dot && !next_is_field_op => match s.as_str() {
                "handle" | "restart" => {
                    st.push_unsat(IfInnerOwner::HandleBeforeWith, k);
                    st.handle_before_with_count += 1;
                }
                "with" => {
                    if st.handle_before_with_count == 0 {
                        saw_unmatched_with = true;
                        if outer_is_match {
                            broke_at_with = true;
                            break;
                        }
                    } else if let Some(pos) = st
                        .stack
                        .iter()
                        .rposition(|o| matches!(o, IfInnerOwner::HandleBeforeWith))
                    {
                        st.truncate_stack(pos + 1);
                        *st.stack.last_mut().unwrap() =
                            IfInnerOwner::expect(None, ControlBarKind::Require, k);
                        st.handle_before_with_count -= 1;
                    }
                }
                "if-let" | "when-match" => {
                    st.push_unsat(IfInnerOwner::BindBeforeEq, k);
                }
                "if" => {
                    if !matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq)) {
                        st.push_unsat(
                            IfInnerOwner::expect(Some(k + 1), ControlBarKind::Disallow, k),
                            k,
                        );
                    }
                }
                "match" => {
                    st.push_unsat(
                        IfInnerOwner::expect(Some(k + 1), ControlBarKind::Require, k),
                        k,
                    );
                }
                "when-pipe" | "some-pipe" => {
                    st.push_unsat(
                        IfInnerOwner::expect(Some(k + 1), ControlBarKind::Optional, k),
                        k,
                    );
                }
                "cond" => {
                    if trees
                        .get(k + 1)
                        .is_some_and(|t| block_starts_with_bar(&t.item))
                    {
                        if matches!(
                            st.stack.last(),
                            Some(IfInnerOwner::ExpectDo {
                                min_expr_start: Some(_),
                                bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                                tentative: None,
                                ..
                            })
                        ) {
                            st.mark_top_tentative(k + 1, 1);
                            k += 2;
                            continue;
                        }
                        if matches!(
                            st.stack.last(),
                            Some(IfInnerOwner::ExpectDo {
                                min_expr_start: Some(_),
                                bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                                tentative: Some(_),
                                ..
                            })
                        ) {
                            k += 2;
                            continue;
                        }
                        if matches!(
                            st.stack.last(),
                            Some(IfInnerOwner::ExpectDo {
                                min_expr_start: None,
                                bar_kind: ControlBarKind::Require,
                                tentative: None,
                                ..
                            })
                        ) {
                            k += 1;
                            continue;
                        }
                        st.push_unsat(IfInnerOwner::expect(None, ControlBarKind::Require, k), k);
                    }
                }
                "grammar" => {
                    if let Some(gb) = Parser::grammar_header_block_idx_cached(
                        trees,
                        k,
                        slice_id,
                        grammar_cache.as_deref_mut(),
                    ) {
                        if matches!(
                            st.stack.last(),
                            Some(IfInnerOwner::ExpectDo {
                                min_expr_start: Some(_),
                                bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                                tentative: None,
                                ..
                            })
                        ) {
                            st.mark_top_tentative(gb, 1);
                        }
                        k = gb + 1;
                        continue;
                    }
                }
                "actions" => {
                    if Parser::actions_header_block_idx(trees, k).is_some() {
                        st.push_unsat(IfInnerOwner::expect(None, ControlBarKind::Disallow, k), k);
                    }
                }
                "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                    st.push_unsat(IfInnerOwner::expect(None, ControlBarKind::Require, k), k);
                }
                "module" => {
                    st.push_unsat(IfInnerOwner::expect(None, ControlBarKind::Disallow, k), k);
                }
                _ => {}
            },
            _ => {}
        }
        k += 1;
    }

    let result = match st.stack[0] {
        IfInnerOwner::ExpectDo {
            tentative: Some((t, _)),
            ..
        } => Some(t),
        IfInnerOwner::ExpectDo { first_non_arm, .. } => first_non_arm,
        _ => None,
    };
    if let Some(cache) = owner_cache {
        for (s, is_m, blk) in st.definite_closed {
            cache.definite.insert((slice_id, s, is_m), blk);
        }
        cache
            .full
            .insert((slice_id, trees.len(), start, outer_is_match), result);
        for (s, t) in st.popped_disallow_sealed {
            cache
                .full
                .insert((slice_id, trees.len(), s, false), Some(t));
        }
        if !saw_unmatched_with || broke_at_with {
            for (s, t) in st.popped_require {
                cache.full.insert((slice_id, trees.len(), s, true), Some(t));
            }
        }
        if !broke_at_with {
            for (s, t) in st.popped_disallow {
                cache
                    .full
                    .insert((slice_id, trees.len(), s, false), Some(t));
            }
        }
        let mut max_nb_finalize_k = match st.stack[0] {
            IfInnerOwner::ExpectDo {
                last_nb_finalize_k, ..
            } => last_nb_finalize_k,
            _ => None,
        };
        for frame in &st.stack[1..] {
            match *frame {
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Require,
                    tentative: Some((t, _)),
                    push_k,
                    ..
                } if !max_nb_finalize_k.is_some_and(|fk| fk > push_k)
                    && (!saw_unmatched_with || broke_at_with) =>
                {
                    cache.full.insert((slice_id, trees.len(), s, true), Some(t));
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Disallow,
                    tentative: Some((t, _)),
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((slice_id, trees.len(), s, false), Some(t));
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Require,
                    tentative: None,
                    first_non_arm,
                    push_k,
                    ..
                } if !max_nb_finalize_k.is_some_and(|fk| fk > push_k)
                    && (first_non_arm.is_none() || !saw_unmatched_with || broke_at_with) =>
                {
                    cache
                        .full
                        .insert((slice_id, trees.len(), s, true), first_non_arm);
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Disallow,
                    tentative: None,
                    ..
                } if !broke_at_with => {
                    cache.full.insert((slice_id, trees.len(), s, false), None);
                }
                _ => {}
            }
            if let IfInnerOwner::ExpectDo {
                last_nb_finalize_k: Some(fk),
                ..
            } = *frame
            {
                max_nb_finalize_k = Some(max_nb_finalize_k.map_or(fk, |prev| prev.max(fk)));
            }
        }
    }
    result
}

#[inline(never)]
fn find_if_body_block_with_caches(
    trees: &[Spanned<TokenTree>],
    cond_start: usize,
    kw_span: &Span,
    slice_id: u64,
    owner_cache: &mut super::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> Result<usize, Syntax> {
    if let Some(idx) = find_owner_block(
        trees,
        cond_start,
        false,
        slice_id,
        Some(owner_cache),
        Some(grammar_cache),
    ) {
        return Ok(idx);
    }
    if cond_start < trees.len() && matches!(&trees[cond_start].item, TokenTree::Block(_)) {
        return Err(Syntax::error("Expected a condition after `if`", kw_span));
    }
    let err_span = trees
        .last()
        .map(|t| t.span.clone())
        .unwrap_or_else(|| kw_span.clone());
    Err(Syntax::error(
        "Expected `do ... end` block after `if` condition",
        &err_span,
    ))
}

enum SplitIfBlock<'a> {
    SingleLine {
        then_slice: &'a [Spanned<TokenTree>],
        else_slice: Option<&'a [Spanned<TokenTree>]>,
    },
    MultiLine {
        then_lines: Vec<Spanned<Vec<Spanned<TokenTree>>>>,
        else_lines: Option<Vec<Spanned<Vec<Spanned<TokenTree>>>>>,
    },
}

#[inline(never)]
fn split_if_block_lines<'a>(
    lines: &'a [Spanned<Vec<Spanned<TokenTree>>>],
) -> Result<SplitIfBlock<'a>, Syntax> {
    if lines.len() == 1 {
        let line = &lines[0];
        let mut else_pos: Option<usize> = None;
        for (tok_idx, tok) in line.item.iter().enumerate() {
            let prev_is_dot = tok_idx > 0
                && matches!(&line.item[tok_idx - 1].item, TokenTree::Op(op, _) if op == ".");
            if !prev_is_dot && matches!(&tok.item, TokenTree::Iden(s) if s == "else") {
                if else_pos.is_some() {
                    return Err(Syntax::error(
                        "Duplicate `else` branch in `if` expression",
                        &tok.span,
                    ));
                }
                else_pos = Some(tok_idx);
            }
        }
        if let Some(pos) = else_pos {
            let else_sp = &line.item[pos].span;
            let before = &line.item[..pos];
            if before.is_empty() {
                return Err(Syntax::error(
                    "Expected an expression before `else` in `if` expression",
                    else_sp,
                ));
            }
            let after = &line.item[pos + 1..];
            if after.is_empty() {
                return Err(Syntax::error(
                    "Expected an expression after `else` in `if` expression",
                    else_sp,
                ));
            }
            return Ok(SplitIfBlock::SingleLine {
                then_slice: before,
                else_slice: Some(after),
            });
        }
        return Ok(SplitIfBlock::SingleLine {
            then_slice: &line.item,
            else_slice: None,
        });
    }

    let mut then_lines: Vec<Spanned<Vec<Spanned<TokenTree>>>> = Vec::new();
    let mut else_lines: Vec<Spanned<Vec<Spanned<TokenTree>>>> = Vec::new();
    let mut else_kw_span: Option<Span> = None;

    for line in lines {
        let mut else_pos: Option<usize> = None;
        for (tok_idx, tok) in line.item.iter().enumerate() {
            let prev_is_dot = tok_idx > 0
                && matches!(&line.item[tok_idx - 1].item, TokenTree::Op(op, _) if op == ".");
            if !prev_is_dot && matches!(&tok.item, TokenTree::Iden(s) if s == "else") {
                if else_kw_span.is_some() || else_pos.is_some() {
                    return Err(Syntax::error(
                        "Duplicate `else` branch in `if` expression",
                        &tok.span,
                    ));
                }
                else_pos = Some(tok_idx);
            }
        }

        if let Some(pos) = else_pos {
            else_kw_span = Some(line.item[pos].span.clone());
            let before = &line.item[..pos];
            if !before.is_empty() {
                let sp = Spanned::build(before).unwrap_or_else(|| line.span.clone());
                then_lines.push(Spanned::new(before.to_vec(), sp));
            }
            let after = &line.item[pos + 1..];
            if !after.is_empty() {
                let sp = Spanned::build(after).unwrap_or_else(|| line.span.clone());
                else_lines.push(Spanned::new(after.to_vec(), sp));
            }
        } else if else_kw_span.is_some() {
            else_lines.push(line.clone());
        } else {
            then_lines.push(line.clone());
        }
    }

    if let Some(else_sp) = else_kw_span {
        if then_lines.is_empty() {
            return Err(Syntax::error(
                "Expected an expression before `else` in `if` expression",
                &else_sp,
            ));
        }
        if else_lines.is_empty() {
            return Err(Syntax::error(
                "Expected an expression after `else` in `if` expression",
                &else_sp,
            ));
        }
        Ok(SplitIfBlock::MultiLine {
            then_lines,
            else_lines: Some(else_lines),
        })
    } else {
        Ok(SplitIfBlock::MultiLine {
            then_lines,
            else_lines: None,
        })
    }
}

impl Parser {
    #[inline(never)]
    fn parse_if_block_lines(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let block = self.parse_block(lines, span)?;
        let unwrap_single = matches!(
            &block.item,
            AST::Base(Base::Block(stmts))
                if stmts.len() == 1 && !ast_contains_direct_defer(&stmts[0].item)
        );
        if unwrap_single {
            if let crate::construct::tree::AstParts::Base(Base::Block(mut stmts)) =
                block.item.into_parts()
            {
                return Ok(stmts.pop().unwrap());
            }
            unreachable!();
        }
        Ok(block)
    }

    #[inline(never)]
    fn parse_if_single_slice(
        &mut self,
        slice: &[Spanned<TokenTree>],
        fallback_span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if Self::block_phaser_keyword(slice).is_none()
            && Self::as_multi_header_line(slice).is_none()
            && Self::as_standalone_sig_line(slice).is_none()
            && Self::as_fn_clause_line(slice).is_none()
        {
            let expr = self.with_lexical_schema_scope(|p| {
                p.expr_in_slice(&mut Cursor::new(slice), Prec::None)
            })?;
            if ast_contains_direct_defer(&expr.item) {
                let sp = expr.span.clone();
                return Ok(Spanned::new(AST::Base(Base::Block(vec![expr])), sp));
            }
            return Ok(expr);
        }
        let sp = Spanned::build(slice).unwrap_or_else(|| fallback_span.clone());
        let line = Spanned::new(slice.to_vec(), sp.clone());
        self.parse_if_block_lines(&[line], &sp)
    }

    #[inline(never)]
    fn parse_if_branch(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if lines.len() == 1 {
            return self.parse_if_single_slice(&lines[0].item, span);
        }
        self.parse_if_block_lines(lines, span)
    }

    /// Parses `if <cond> do <then-body> [else [if <cond2> do ...] <else-body>] end`.
    #[inline(never)]
    pub(super) fn parse_if(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `if`

        if cur.idx >= cur.trees.len()
            || matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "else")
        {
            return Err(Syntax::error("Expected a condition after `if`", &kw_span));
        }

        let cond_start = cur.idx;
        let block_idx = find_if_body_block_with_caches(
            cur.trees,
            cond_start,
            &kw_span,
            self.cur_slice_id,
            &mut self.owner_block_cache,
            &mut self.grammar_body_eligible_cache,
        )?;
        if block_idx == cond_start {
            return Err(Syntax::error("Expected a condition after `if`", &kw_span));
        }

        let mut cond_cur = cur.subslice(cond_start, block_idx);
        let cond = self.expr(&mut cond_cur, Prec::Or)?;
        if !cond_cur.is_eof() {
            return Err(Syntax::error(
                "Unexpected token in `if` condition before `do`",
                &cur.trees[cond_cur.idx].span,
            ));
        }

        let block_tree = &cur.trees[block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx = block_idx + 1;

        let (then_branch, else_branch) = match split_if_block_lines(lines)? {
            SplitIfBlock::SingleLine {
                then_slice,
                else_slice,
            } => {
                let tb = self.parse_if_single_slice(then_slice, &block_span)?;
                let eb = match else_slice {
                    Some(es) => self.parse_if_single_slice(es, &block_span)?,
                    None => Spanned::new(AST::Base(Base::Lit(Lit::Unit)), block_span.clone()),
                };
                (tb, eb)
            }
            SplitIfBlock::MultiLine {
                then_lines,
                else_lines,
            } => {
                let then_span = Spanned::build(&then_lines).unwrap_or_else(|| block_span.clone());
                let tb = self.parse_if_branch(&then_lines, &then_span)?;
                let eb = match else_lines {
                    Some(el) => {
                        let else_span = Spanned::build(&el).unwrap_or_else(|| block_span.clone());
                        self.parse_if_branch(&el, &else_span)?
                    }
                    None => Spanned::new(AST::Base(Base::Lit(Lit::Unit)), block_span.clone()),
                };
                (tb, eb)
            }
        };

        Ok(Spanned::new(
            AST::Base(Base::if_expr(cond, then_branch, else_branch)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `match <scrutinee> { [|] <pattern> -> <body> ... }`.
    ///
    /// Accepts newline-separated arms, `|`-prefixed ML-style arms, and optional
    /// trailing/inline commas between arms.
    #[inline(never)]
    fn parse_match_guarded_arm(
        &mut self,
        full_line: &[Spanned<TokenTree>],
        arm_start: usize,
        arm_end: usize,
        if_abs: usize,
        arrow_abs: usize,
    ) -> Result<MatchArm<Spanned<AST>, SharedSymbol>, Syntax> {
        if if_abs == arm_start {
            return Err(Syntax::error(
                "Expected a pattern before `if` guard in `match` arm",
                &full_line[arm_start].span,
            ));
        }
        if if_abs + 1 >= arrow_abs {
            return Err(Syntax::error(
                "Expected a boolean guard expression between `if` and `->`",
                &full_line[if_abs].span,
            ));
        }
        if arrow_abs + 1 >= arm_end {
            return Err(Syntax::error(
                "Expected an arm body expression after `->`",
                &full_line[arrow_abs].span,
            ));
        }
        if let Some(bar) = full_line[if_abs + 1..arrow_abs]
            .iter()
            .find(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|"))
        {
            return Err(Syntax::error(
                "Guard `if` must appear after the final alternative of an or-pattern",
                &bar.span,
            ));
        }
        let pat_slice = &full_line[arm_start..if_abs];
        let mut pat_cur = Cursor::new(pat_slice);
        let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
        if !pat_cur.is_eof() {
            return Err(Syntax::error(
                "Unexpected trailing token in `match` arm pattern",
                &pat_slice[pat_cur.idx].span,
            ));
        }
        let pattern = self.ast_to_pattern(pat_ast)?;
        let (guard, body) = self.with_lexical_schema_scope(|p| {
            p.shadow_pattern_symbols(&pattern.item);
            let guard =
                p.expr_in_slice(&mut Cursor::at(&full_line[..arrow_abs], if_abs + 1), Prec::None)?;
            let body =
                p.expr_in_slice(&mut Cursor::at(&full_line[..arm_end], arrow_abs + 1), Prec::None)?;
            Ok((guard, body))
        })?;
        Ok(MatchArm {
            pattern,
            guard: Some(guard),
            body,
        })
    }

    #[inline(never)]
    fn parse_match_unguarded_arm(
        &mut self,
        full_line: &[Spanned<TokenTree>],
        arm_start: usize,
        arm_end: usize,
        arms: &mut Vec<MatchArm<Spanned<AST>, SharedSymbol>>,
    ) -> Result<(), Syntax> {
        for (sub_start, sub_end) in split_comma_match_arm_ranges(full_line, arm_start, arm_end) {
            let sub = &full_line[sub_start..sub_end];
            let sub_span = Spanned::build(sub).unwrap_or_else(|| full_line[arm_start].span.clone());
            let Some(arrow_rel) = sub
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
            else {
                return Err(Syntax::error(
                    "Expected a `pattern -> body` arm inside `match`",
                    &sub_span,
                ));
            };
            if arrow_rel == 0 || arrow_rel + 1 >= sub.len() {
                return Err(Syntax::error(
                    "Expected a `pattern -> body` arm inside `match`",
                    &sub_span,
                ));
            }
            let arrow_abs = sub_start + arrow_rel;
            if let Some(if_rel) = sub[..arrow_rel]
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
            {
                arms.push(self.parse_match_guarded_arm(
                    full_line,
                    sub_start,
                    sub_end,
                    sub_start + if_rel,
                    arrow_abs,
                )?);
                continue;
            }
            let pat_slice = &full_line[sub_start..arrow_abs];
            let mut pat_cur = Cursor::new(pat_slice);
            let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
            if !pat_cur.is_eof() {
                return Err(Syntax::error(
                    "Unexpected trailing token in `match` arm pattern",
                    &pat_slice[pat_cur.idx].span,
                ));
            }
            let pattern = self.ast_to_pattern(pat_ast)?;
            let body = self.with_lexical_schema_scope(|p| {
                p.shadow_pattern_symbols(&pattern.item);
                p.expr_in_slice(&mut Cursor::at(&full_line[..sub_end], arrow_abs + 1), Prec::None)
            })?;
            arms.push(MatchArm {
                pattern,
                guard: None,
                body,
            });
        }
        Ok(())
    }

    /// Parses `cond do | <test1> -> <body1> ... [| else -> <else-body>] end`,
    /// lowering right-to-left into nested `Base::If` expressions (yielding `()`
    /// when `| else -> ...` is omitted).
    #[inline(never)]
    pub(super) fn parse_cond(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `cond`
        let block_tree = &cur.trees[cur.idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx += 1;

        let mut cond_arms: Vec<(Spanned<AST>, Spanned<AST>)> = Vec::new();
        let mut else_arm: Option<(Span, Spanned<AST>)> = None;

        for line in lines {
            let full_line = &line.item;
            for (raw_start, arm_end) in split_arm_ranges(full_line) {
                if !matches!(&full_line[raw_start].item, TokenTree::Op(op, _) if op == "|") {
                    return Err(Syntax::error(
                        "Expected leading `|` to start arm in `cond do ... end`",
                        &full_line[raw_start].span,
                    ));
                }
                let arm_start = raw_start + 1;
                if arm_start >= arm_end {
                    return Err(Syntax::error(
                        "Unexpected empty arm after `|` in `cond do ... end`",
                        &full_line[raw_start].span,
                    ));
                }
                let slice = &full_line[arm_start..arm_end];
                let arm_span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                let Some(arrow_rel) = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                else {
                    return Err(Syntax::error(
                        "Expected a `| condition -> body` arm inside `cond do ... end`",
                        &arm_span,
                    ));
                };
                if arrow_rel == 0 {
                    return Err(Syntax::error(
                        "Expected a condition expression before `->` in `cond` arm",
                        &slice[0].span,
                    ));
                }
                if arrow_rel + 1 >= slice.len() {
                    return Err(Syntax::error(
                        "Expected an arm body expression after `->` in `cond` arm",
                        &slice[arrow_rel].span,
                    ));
                }
                if let Some((prev_else_span, _)) = &else_arm {
                    let is_dup_else = arrow_rel == 1
                        && matches!(&slice[0].item, TokenTree::Iden(s) if s == "else");
                    return Err(Syntax::error(
                        if is_dup_else {
                            "Duplicate `else` arm in `cond do ... end`"
                        } else {
                            "`| else -> ...` must be the final arm of `cond do ... end`"
                        },
                        if is_dup_else {
                            &slice[0].span
                        } else {
                            prev_else_span
                        },
                    ));
                }

                let arrow_abs = arm_start + arrow_rel;
                let is_else = arrow_rel == 1
                    && matches!(&slice[0].item, TokenTree::Iden(s) if s == "else");
                if !is_else && self.depth + cond_arms.len() + 1 >= super::MAX_PARSE_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded",
                            super::MAX_PARSE_DEPTH
                        ),
                        &arm_span,
                    ));
                }
                if is_else {
                    if self.depth + cond_arms.len() >= super::MAX_PARSE_DEPTH {
                        return Err(Syntax::error(
                            &format!(
                                "Maximum expression nesting depth ({}) exceeded",
                                super::MAX_PARSE_DEPTH
                            ),
                            &arm_span,
                        ));
                    }
                    let saved_depth = self.depth;
                    self.depth = saved_depth.saturating_add(cond_arms.len());
                    let body_res = (|| {
                        let mut body_cur = Cursor::at(&full_line[..arm_end], arrow_abs + 1);
                        let body = self.expr_in_slice(&mut body_cur, Prec::None)?;
                        if body_cur.idx < arm_end {
                            return Err(Syntax::error(
                                "Unexpected trailing token in `cond` `else` arm body",
                                &full_line[body_cur.idx].span,
                            ));
                        }
                        Ok(body)
                    })();
                    self.depth = saved_depth;
                    let body = body_res?;
                    else_arm = Some((slice[0].span.clone(), body));
                } else {
                    let saved_depth = self.depth;
                    self.depth = saved_depth.saturating_add(cond_arms.len() + 1);
                    let arm_res = (|| {
                        let mut test_cur = Cursor::at(&full_line[..arrow_abs], arm_start);
                        let test = self.expr_in_slice(&mut test_cur, Prec::None)?;
                        if test_cur.idx < arrow_abs {
                            return Err(Syntax::error(
                                "Unexpected trailing token in `cond` arm condition before `->`",
                                &full_line[test_cur.idx].span,
                            ));
                        }
                        let mut body_cur = Cursor::at(&full_line[..arm_end], arrow_abs + 1);
                        let body = self.expr_in_slice(&mut body_cur, Prec::None)?;
                        if body_cur.idx < arm_end {
                            return Err(Syntax::error(
                                "Unexpected trailing token in `cond` arm body",
                                &full_line[body_cur.idx].span,
                            ));
                        }
                        Ok((test, body))
                    })();
                    self.depth = saved_depth;
                    cond_arms.push(arm_res?);
                }
            }
        }

        let full_span = Span::combine(&kw_span, &block_span);
        if cond_arms.is_empty() && else_arm.is_none() {
            return Err(Syntax::error(
                "`cond do ... end` must contain at least one arm",
                &block_span,
            ));
        }

        if self.depth + cond_arms.len() >= super::MAX_PARSE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded",
                    super::MAX_PARSE_DEPTH
                ),
                &block_span,
            ));
        }

        let mut acc = match else_arm {
            Some((_, body)) => body,
            None => Spanned::new(AST::Base(Base::Lit(Lit::Unit)), block_span.clone()),
        };
        for (test, body) in cond_arms.into_iter().rev() {
            let arm_span = Span::combine(&test.span, &acc.span);
            acc = Spanned::new(AST::Base(Base::if_expr(test, body, acc)), arm_span);
        }
        acc.span = full_span;
        Ok(acc)
    }

    /// Resolves the index of the arms `do ... end` block for a `match` starting
    /// at `scrut_start` (returning `trees.len()` when no arms block is found).
    /// Kept `#[inline(never)]` so `parse_match` retains a minimal recursive
    /// debug stack frame.
    #[inline(never)]
    fn find_match_arms_block(&mut self, trees: &[Spanned<TokenTree>], scrut_start: usize) -> usize {
        find_owner_block(
            trees,
            scrut_start,
            true,
            self.cur_slice_id,
            Some(&mut self.owner_block_cache),
            Some(&mut self.grammar_body_eligible_cache),
        )
        .unwrap_or(trees.len())
    }

    #[inline(never)]
    pub(super) fn parse_match(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `match`

        let scrut_start = cur.idx;
        let scrut_end = self.find_match_arms_block(cur.trees, scrut_start);
        if scrut_end >= cur.trees.len() {
            if scrut_start >= cur.trees.len() {
                return Err(Syntax::error(
                    "Expected a scrutinee expression after `match`",
                    &kw_span,
                ));
            }
            if block_starts_with_bar(&cur.trees[scrut_start].item) {
                return Err(Syntax::error(
                    "Expected a scrutinee expression after `match`",
                    &cur.trees[scrut_start].span,
                ));
            }
            return Err(Syntax::error(
                "Expected a `do ... end` block of match arms",
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }

        let scrutinee = self.expr(&mut cur.subslice(scrut_start, scrut_end), Prec::None)?;
        let block_tree = &cur.trees[scrut_end];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx = scrut_end + 1;

        let mut arms = Vec::new();
        for line in lines {
            let full_line = &line.item;
            for (arm_start, mut arm_end) in split_arms_on_bar_ranges(full_line) {
                if arm_end > arm_start
                    && matches!(&full_line[arm_end - 1].item, TokenTree::Op(op, _) if op == ",")
                {
                    arm_end -= 1;
                }
                if arm_start >= arm_end {
                    continue;
                }

                let slice = &full_line[arm_start..arm_end];
                let arrow_pos = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
                let has_comma_multi_arm = arrow_pos.is_some_and(|a| {
                    let rest = &slice[a + 1..];
                    rest.iter()
                        .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == ","))
                        && rest
                            .iter()
                            .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                });
                let if_pos = if has_comma_multi_arm {
                    None
                } else {
                    arrow_pos.and_then(|arrow| {
                        slice[..arrow].iter().position(|t| {
                            matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where")
                        })
                    })
                };
                if let (Some(if_rel), Some(arrow_rel)) = (if_pos, arrow_pos) {
                    arms.push(self.parse_match_guarded_arm(
                        full_line,
                        arm_start,
                        arm_end,
                        arm_start + if_rel,
                        arm_start + arrow_rel,
                    )?);
                    continue;
                }
                self.parse_match_unguarded_arm(full_line, arm_start, arm_end, &mut arms)?;
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`match` expression must contain at least one arm",
                &block_span,
            ));
        }

        let full_span = Span::combine(&kw_span, &block_span);
        Ok(Spanned::new(
            AST::Base(Base::match_expr(scrutinee, arms)),
            full_span,
        ))
    }

    /// Parses a first-class composable handler value `handler [k] do | ... end`,
    /// desugaring directly to `__thunk -> handle (__thunk ()) with [k] do | ... end`.
    pub(super) fn parse_handler(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `handler`

        let (cap_binding, arms, block_span) = self.parse_with_cap_and_handle_arms(cur, &kw_span, "handler")?;
        let full_span = Span::combine(&kw_span, &block_span);
        let thunk_sym = self.intern_symbol("__handler_thunk");
        let thunk_pat = Spanned::new(Pattern::Symbol(thunk_sym), kw_span.clone());
        let call_body = Spanned::new(
            AST::Base(Base::call(
                Spanned::new(AST::Base(Base::Symbol(thunk_sym)), kw_span.clone()),
                Spanned::new(AST::Base(Base::Lit(Lit::Unit)), kw_span),
            )),
            full_span.clone(),
        );
        let handle_ast = Spanned::new(
            AST::Base(Base::Handle {
                body: Box::new(call_body),
                arms,
                cap_binding: cap_binding.map(Box::new),
            }),
            full_span.clone(),
        );
        Ok(Spanned::new(
            AST::Lambda(Lambda::new(thunk_pat, handle_ast)),
            full_span,
        ))
    }

    /// Finds the matching top-level `with` separator for a `handle` or `restart`
    /// head while respecting nested `handle` / `restart` ... `with` pairs.
    fn find_matching_with(trees: &[Spanned<TokenTree>], start: usize) -> Option<usize> {
        let mut nest = 0usize;
        for (idx, tok) in trees.iter().enumerate().skip(start) {
            if let TokenTree::Iden(s) = &tok.item {
                if s == "handle" || s == "restart" {
                    nest += 1;
                } else if s == "with" {
                    if nest == 0 {
                        return Some(idx);
                    }
                    nest -= 1;
                }
            }
        }
        None
    }

    /// Parses optional explicit capability binder `[k]` followed by `do | ... end`
    /// handler arms for `handle ... with [k] do ... end` and `handler [k] do ... end`.
    fn parse_with_cap_and_handle_arms(
        &mut self,
        cur: &mut Cursor<'_>,
        head_span: &Span,
        form_name: &str,
    ) -> Result<HandleCapArms, Syntax> {
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected a `do ... end` handler block (or `k do ... end`) in `{}`",
                    form_name
                ),
                head_span,
            ));
        }

        let cap_binding = if let TokenTree::Iden(cap_name) = &cur.trees[cur.idx].item {
            if ResIden::try_new(cap_name).is_some()
                || matches!(
                    cap_name.as_str(),
                    "else" | "and" | "or" | "mod" | "rem" | "with" | "do" | "end" | "_"
                )
            {
                return Err(Syntax::error(
                    &format!(
                        "Cannot use keyword `{}` as handler capability name (e.g. `with k do ... end`)",
                        cap_name
                    ),
                    &cur.trees[cur.idx].span,
                ));
            }
            let cap_span = cur.trees[cur.idx].span.clone();
            let cap_sym = self.intern_user_symbol(cap_name, &cap_span)?;
            cur.idx += 1;
            Some(Spanned::new(cap_sym, cap_span))
        } else {
            None
        };

        if cur.idx >= cur.trees.len() || !matches!(cur.trees[cur.idx].item, TokenTree::Block(_)) {
            let err_span = cur.trees
                .get(cur.idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| head_span.clone());
            return Err(Syntax::error(
                &format!(
                    "Expected a `do ... end` handler arm block in `{}`",
                    form_name
                ),
                &err_span,
            ));
        }

        let block_tree = &cur.trees[cur.idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx += 1;

        let arms = self.with_lexical_schema_scope(|p| {
            if let Some(cap) = &cap_binding {
                p.shadow_symbol(cap.item);
            }
            p.parse_handle_arms(lines, &block_span)
        })?;
        Ok((cap_binding, arms, block_span))
    }

    #[inline(never)]
    fn parse_handle_arm_head(
        &mut self,
        lhs: &[Spanned<TokenTree>],
    ) -> Result<Box<HandleArmHead>, Syntax> {
        let (head_slice, guard_start) = if let Some(if_idx) = lhs
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
        {
            if if_idx == 0 {
                return Err(Syntax::error(
                    "Expected an effect or `raise`/`warn` pattern before `if` guard in handler arm",
                    &lhs[0].span,
                ));
            }
            if if_idx + 1 >= lhs.len() {
                return Err(Syntax::error(
                    "Expected a boolean guard expression between `if` and `->` in handler arm",
                    &lhs[if_idx].span,
                ));
            }
            (&lhs[..if_idx], Some(if_idx + 1))
        } else {
            (lhs, None)
        };

        reject_top_level_bar_in_handler_head(head_slice, "effect or condition")?;

        let (kind, pattern) = match &head_slice[0].item {
            TokenTree::Iden(kw) if kw == "raise" || kw == "warn" => {
                let kind = if kw == "raise" {
                    HandleArmKind::Raise
                } else {
                    HandleArmKind::Warn
                };
                let pattern = if head_slice.len() == 1 {
                    Spanned::new(Pattern::Wildcard, head_slice[0].span.clone())
                } else {
                    self.parse_condition_pattern(&head_slice[1..])?
                };
                (kind, pattern)
            }
            TokenTree::Label(_) | TokenTree::Iden(_) => {
                let mut eff = self.rule_prefix(&head_slice[0])?;
                let mut pat_start = 1;
                while pat_start + 1 < head_slice.len()
                    && matches!(
                        &head_slice[pat_start].item,
                        TokenTree::Op(op, spacing) if op == "." && (spacing.is_tight() || spacing.is_synthetic())
                    )
                {
                    let field_tok = &head_slice[pat_start + 1];
                    let field_name = match &field_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a field name after `.` in handler arm, found {}",
                                    other
                                ),
                                &field_tok.span,
                            ))
                        }
                    };
                    let combined = Span::combine(&eff.span, &field_tok.span);
                    eff = Spanned::new(AST::Base(Base::field(eff, field_name)), combined);
                    pat_start += 2;
                }
                let pattern = if pat_start >= head_slice.len() {
                    Spanned::new(Pattern::Wildcard, eff.span.clone())
                } else {
                    let mut pat_cur = Cursor::new(&head_slice[pat_start..]);
                    let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
                    if !pat_cur.is_eof() {
                        return Err(Syntax::error(
                            "Unexpected trailing token in handler payload pattern",
                            &head_slice[pat_start + pat_cur.idx].span,
                        ));
                    }
                    self.ast_to_pattern(pat_ast)?
                };
                (HandleArmKind::Effect(eff), pattern)
            }
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected an effect name, `raise`, or `warn` in handler arm, found {}",
                        other
                    ),
                    &head_slice[0].span,
                ))
            }
        };
        Ok(Box::new((kind, pattern, guard_start)))
    }

    #[inline(never)]
    fn split_handle_arm_range(
        full_line: &[Spanned<TokenTree>],
        arm_start: usize,
        mut arm_end: usize,
        block_span: &Span,
    ) -> Result<Option<(usize, usize)>, Syntax> {
        if arm_end > arm_start
            && matches!(&full_line[arm_end - 1].item, TokenTree::Op(op, _) if op == ",")
        {
            arm_end -= 1;
        }
        if arm_start >= arm_end {
            return Ok(None);
        }

        let slice = &full_line[arm_start..arm_end];
        let arrow_rel = slice
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
            .ok_or_else(|| {
                let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                Syntax::error(
                    "Expected `Effect pattern -> body` or `raise pattern -> body` inside handler arm",
                    &span,
                )
            })?;

        let arrow_abs = arm_start + arrow_rel;
        if arrow_rel == 0 || arrow_abs + 1 >= arm_end {
            let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
            return Err(Syntax::error(
                "Expected `Effect pattern -> body` or `raise pattern -> body` inside handler arm",
                &span,
            ));
        }
        Ok(Some((arrow_abs, arm_end)))
    }

    #[inline(never)]
    fn parse_handle_arms(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
    ) -> Result<Vec<HandleArm<Spanned<AST>, SharedSymbol>>, Syntax> {
        let mut arms = Vec::new();
        for line in lines {
            let full_line = &line.item;
            for (arm_start, raw_end) in split_arms_on_bar_ranges(full_line) {
                let Some((arrow_abs, arm_end)) =
                    Self::split_handle_arm_range(full_line, arm_start, raw_end, block_span)?
                else {
                    continue;
                };
                let lhs = &full_line[arm_start..arrow_abs];
                let head = self.parse_handle_arm_head(lhs)?;
                let (kind, pattern, guard_start_rel) = *head;
                let (guard, arm_body) = self.with_lexical_schema_scope(|p| {
                    p.shadow_pattern_symbols(&pattern.item);
                    let guard = match guard_start_rel {
                        Some(gs_rel) => Some(p.expr_in_slice(
                            &mut Cursor::at(&full_line[..arrow_abs], arm_start + gs_rel),
                            Prec::None,
                        )?),
                        None => None,
                    };
                    let body = p.expr_in_slice(
                        &mut Cursor::at(&full_line[..arm_end], arrow_abs + 1),
                        Prec::None,
                    )?;
                    Ok((guard, body))
                })?;
                arms.push(HandleArm {
                    kind,
                    pattern,
                    guard,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "Handler block must contain at least one arm",
                block_span,
            ));
        }

        Ok(arms)
    }

    /// Parses `handle <expr> with [k] { | <arm> [if <guard>] -> <body> }`.
    pub(super) fn parse_handle(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;

        let body_start = cur.idx;
        if body_start >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `with [k] do ... end` handler block after `handle`",
                &kw_span,
            ));
        }

        let Some(with_idx) = Self::find_matching_with(cur.trees, body_start) else {
            let err_span = cur.trees
                .get(body_start)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| kw_span.clone());
            return Err(Syntax::error(
                "Expected `with` before handler block (e.g. `handle expr with do | raise _ -> ... end` or `handle expr with k do | Ask x -> k.resume x end`)",
                &err_span,
            ));
        };
        if with_idx == body_start {
            return Err(Syntax::error(
                "Expected an expression between `handle` and `with`",
                &cur.trees[with_idx].span,
            ));
        }

        let body = if with_idx == body_start + 1
            && matches!(cur.trees[body_start].item, TokenTree::Block(_))
        {
            let lines = match &cur.trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            self.parse_block(lines, &cur.trees[body_start].span)?
        } else {
            self.with_lexical_schema_scope(|p| {
                p.expr(&mut cur.subslice(body_start, with_idx), Prec::None)
            })?
        };

        let with_span = cur.trees[with_idx].span.clone();
        cur.idx = with_idx + 1; // consume `with`

        let (cap_binding, arms, block_span) =
            self.parse_with_cap_and_handle_arms(cur, &with_span, "handle")?;

        Ok(Spanned::new(
            AST::Base(Base::Handle {
                body: Box::new(body),
                arms,
                cap_binding: cap_binding.map(Box::new),
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses a condition/warning arm pattern:
    /// - `:tag` -> `(:tag, _)`
    /// - `:tag pat` -> `(:tag, pat)`
    /// - any other pattern (`_`, `err`, `(:tag, pat) as whole`, ...) -> parsed normally.
    fn parse_condition_pattern(
        &mut self,
        pat_slice: &[Spanned<TokenTree>],
    ) -> Result<Spanned<Pattern<SharedSymbol>>, Syntax> {
        reject_top_level_bar_in_handler_head(pat_slice, "condition")?;
        if let TokenTree::Lit(Lit::Keyword(tag)) = &pat_slice[0].item {
            let tag_span = pat_slice[0].span.clone();
            let tag_pat = Spanned::new(Pattern::Lit(Lit::Keyword(tag.clone())), tag_span.clone());
            if pat_slice.len() == 1 {
                let wild = Spanned::new(Pattern::Wildcard, tag_span.clone());
                return Ok(Spanned::new(Pattern::Tuple(vec![tag_pat, wild]), tag_span));
            }
            let mut pat_cur = Cursor::new(&pat_slice[1..]);
            let payload_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
            if !pat_cur.is_eof() {
                return Err(Syntax::error(
                    "Unexpected trailing token in condition pattern",
                    &pat_slice[1 + pat_cur.idx].span,
                ));
            }
            let payload_pat = self.ast_to_pattern(payload_ast)?;
            let full_span = Span::combine(&tag_span, &payload_pat.span);
            return Ok(Spanned::new(
                Pattern::Tuple(vec![tag_pat, payload_pat]),
                full_span,
            ));
        }
        let mut pat_cur = Cursor::new(pat_slice);
        let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
        if !pat_cur.is_eof() {
            return Err(Syntax::error(
                "Unexpected trailing token in condition pattern",
                &pat_slice[pat_cur.idx].span,
            ));
        }
        self.ast_to_pattern(pat_ast)
    }

    /// Parses `raise :tag [payload]` / `raise <expr>` or `warn :tag [payload]` / `warn <expr>`.
    pub(super) fn parse_raise(
        &mut self,
        cur: &mut Cursor<'_>,
        is_warning: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            let kw = if is_warning { "warn" } else { "raise" };
            return Err(Syntax::error(
                &format!("Expected a condition expression after `{}`", kw),
                &kw_span,
            ));
        }
        let expr = if let TokenTree::Lit(Lit::Keyword(tag)) = &cur.trees[cur.idx].item {
            let tag_span = cur.trees[cur.idx].span.clone();
            let tag_ast = Spanned::new(
                AST::Base(Base::Lit(Lit::Keyword(tag.clone()))),
                tag_span.clone(),
            );
            cur.idx += 1;
            let has_payload = cur.trees.get(cur.idx).is_some_and(|next| match &next.item {
                TokenTree::Lit(_)
                | TokenTree::Label(_)
                | TokenTree::Placeholder(_)
                | TokenTree::Form(_)
                | TokenTree::FnForm(_)
                | TokenTree::List(_)
                | TokenTree::Brace(_)
                | TokenTree::Set(_)
                | TokenTree::Block(_) => true,
                TokenTree::Iden(s) => {
                    !matches!(s.as_str(), "else" | "and" | "or" | "mod" | "rem" | "with" | "as")
                }
                TokenTree::Op(op, spacing) => {
                    matches!(op.as_str(), "-" | "+" | ".")
                        && (spacing.is_prefix() || spacing.is_synthetic())
                }
            });
            if has_payload {
                let payload = self.expr(cur, Prec::Lambda)?;
                let tuple_span = Span::combine(&tag_span, &payload.span);
                Spanned::new(AST::Base(Base::Tuple(vec![tag_ast, payload])), tuple_span)
            } else {
                let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), tag_span.clone());
                Spanned::new(AST::Base(Base::Tuple(vec![tag_ast, unit])), tag_span)
            }
        } else {
            self.expr(cur, Prec::Lambda)?
        };
        let span = Span::combine(&kw_span, &expr.span);
        let node = if is_warning {
            AST::Base(Base::Warn(Box::new(expr)))
        } else {
            AST::Base(Base::Raise(Box::new(expr)))
        };
        Ok(Spanned::new(node, span))
    }

    /// Parses `defer <cleanup-expr>`.
    pub(super) fn parse_defer(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a cleanup expression after `defer` (e.g. `defer (Close h)` or `defer do ... end`)",
                &kw_span,
            ));
        }
        let expr = self.with_lexical_schema_scope(|p| p.expr(cur, Prec::None))?;
        let span = Span::combine(&kw_span, &expr.span);
        Ok(Spanned::new(AST::Base(Base::Defer(Box::new(expr))), span))
    }
}

/// Top-of-block declarative control phaser (`on-restart`, `on-raise`,
/// `on-warn`, `on-effect`) lowered inside [`Parser::parse_block`] into nested
/// [`Base::Restart`] and [`Base::Handle`] AST nodes.
pub(super) enum BlockPhaser {
    Restart {
        kw_name: &'static str,
        kw_span: Span,
        arms: Vec<RestartArm<Spanned<AST>, SharedSymbol>>,
    },
    Handle {
        kw_name: &'static str,
        kw_span: Span,
        cap_binding: Option<Spanned<SharedSymbol>>,
        arms: Vec<HandleArm<Spanned<AST>, SharedSymbol>>,
    },
}

impl BlockPhaser {
    pub(super) fn kw_name(&self) -> &'static str {
        match self {
            BlockPhaser::Restart { kw_name, .. } | BlockPhaser::Handle { kw_name, .. } => kw_name,
        }
    }

    pub(super) fn kw_span(&self) -> &Span {
        match self {
            BlockPhaser::Restart { kw_span, .. } | BlockPhaser::Handle { kw_span, .. } => kw_span,
        }
    }
}

impl Parser {
    /// Returns the phaser keyword if `line` begins with a declarative block
    /// phaser (`on-restart`, `on-raise`, `on-warn`, or `on-effect`).
    ///
    /// Context-sensitive: `{ on-raise: 1 }`, `rec.on-raise`, or assignments
    /// `on-raise = ...` are not treated as phasers.
    pub(super) fn block_phaser_keyword(line: &[Spanned<TokenTree>]) -> Option<&'static str> {
        let TokenTree::Iden(kw) = &line.first()?.item else {
            return None;
        };
        let kw_static: &'static str = match kw.as_str() {
            "on-restart" => "on-restart",
            "on-raise" => "on-raise",
            "on-warn" => "on-warn",
            "on-effect" => "on-effect",
            _ => return None,
        };
        match line.get(1) {
            None => Some(kw_static),
            Some(tok) => match &tok.item {
                TokenTree::Block(_) => Some(kw_static),
                TokenTree::Iden(_) if kw_static != "on-restart" => {
                    if line
                        .get(2)
                        .is_some_and(|t| matches!(t.item, TokenTree::Block(_)))
                    {
                        Some(kw_static)
                    } else {
                        None
                    }
                }
                _ => None,
            },
        }
    }

    /// Parses one top-of-block declarative phaser statement (`on-restart`,
    /// `on-raise`, `on-warn`, or `on-effect`).
    pub(super) fn parse_block_phaser(
        &mut self,
        line: &[Spanned<TokenTree>],
    ) -> Result<BlockPhaser, Syntax> {
        let kw_span = line[0].span.clone();
        let kw_name = Self::block_phaser_keyword(line).expect("checked by caller");
        let mut idx = 1usize;

        match kw_name {
            "on-restart" => {
                if idx >= line.len() || !matches!(line[idx].item, TokenTree::Block(_)) {
                    let err_span = line
                        .get(idx)
                        .map(|t| t.span.clone())
                        .unwrap_or_else(|| kw_span.clone());
                    return Err(Syntax::error(
                        "Expected a `do | :restart-name ... -> ... end` block after `on-restart`",
                        &err_span,
                    ));
                }
                let block_span = line[idx].span.clone();
                let arm_lines = match &line[idx].item {
                    TokenTree::Block(ls) => ls,
                    _ => unreachable!(),
                };
                idx += 1;
                if idx < line.len() {
                    return Err(Syntax::error(
                        "Place the protected body on the lines following `on-restart do ... end`",
                        &line[idx].span,
                    ));
                }
                let arms = self.parse_restart_arms(arm_lines, &block_span, "on-restart")?;
                Ok(BlockPhaser::Restart {
                    kw_name,
                    kw_span,
                    arms,
                })
            }
            "on-raise" | "on-warn" => {
                let mut line_cur = Cursor::at(line, idx);
                let (cap_binding, block_lines, block_span) =
                    self.parse_phaser_cap_and_block(&mut line_cur, &kw_span, kw_name)?;
                idx = line_cur.idx;
                if idx < line.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Place the protected body on the lines following `{} do ... end`",
                            kw_name
                        ),
                        &line[idx].span,
                    ));
                }
                let is_warn = kw_name == "on-warn";
                let arms = self.with_lexical_schema_scope(|p| {
                    if let Some(cap) = &cap_binding {
                        p.shadow_symbol(cap.item);
                    }
                    p.parse_condition_phaser_arms(block_lines, &block_span, is_warn, kw_name)
                })?;
                Ok(BlockPhaser::Handle {
                    kw_name,
                    kw_span,
                    cap_binding,
                    arms,
                })
            }
            "on-effect" => {
                let mut line_cur = Cursor::at(line, idx);
                let (cap_binding, block_lines, block_span) =
                    self.parse_phaser_cap_and_block(&mut line_cur, &kw_span, kw_name)?;
                idx = line_cur.idx;
                if idx < line.len() {
                    return Err(Syntax::error(
                        "Place the protected body on the lines following `on-effect do ... end`",
                        &line[idx].span,
                    ));
                }
                let arms = self.with_lexical_schema_scope(|p| {
                    if let Some(cap) = &cap_binding {
                        p.shadow_symbol(cap.item);
                    }
                    p.parse_handle_arms(block_lines, &block_span)
                })?;
                Ok(BlockPhaser::Handle {
                    kw_name,
                    kw_span,
                    cap_binding,
                    arms,
                })
            }
            _ => unreachable!(),
        }
    }

    fn parse_phaser_cap_and_block<'a>(
        &mut self,
        cur: &mut Cursor<'a>,
        head_span: &Span,
        form_name: &str,
    ) -> Result<PhaserCapBlock<'a>, Syntax> {
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected a `do ... end` handler block (or `err do ... end`) after `{}`",
                    form_name
                ),
                head_span,
            ));
        }

        let cap_binding = if let TokenTree::Iden(cap_name) = &cur.trees[cur.idx].item {
            if ResIden::try_new(cap_name).is_some()
                || matches!(
                    cap_name.as_str(),
                    "else" | "and" | "or" | "mod" | "rem" | "with" | "do" | "end" | "_"
                )
            {
                return Err(Syntax::error(
                    &format!(
                        "Cannot use keyword `{}` as handler capability name (e.g. `{} err do ... end`)",
                        cap_name, form_name
                    ),
                    &cur.trees[cur.idx].span,
                ));
            }
            let cap_span = cur.trees[cur.idx].span.clone();
            let cap_sym = self.intern_user_symbol(cap_name, &cap_span)?;
            cur.idx += 1;
            Some(Spanned::new(cap_sym, cap_span))
        } else {
            None
        };

        if cur.idx >= cur.trees.len() || !matches!(cur.trees[cur.idx].item, TokenTree::Block(_)) {
            let err_span = cur.trees
                .get(cur.idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| head_span.clone());
            return Err(Syntax::error(
                &format!(
                    "Expected a `do ... end` handler arm block after `{}`",
                    form_name
                ),
                &err_span,
            ));
        }

        let block_span = cur.trees[cur.idx].span.clone();
        let lines = match &cur.trees[cur.idx].item {
            TokenTree::Block(lines) => lines.as_slice(),
            _ => unreachable!(),
        };
        cur.idx += 1;
        Ok((cap_binding, lines, block_span))
    }

    fn parse_condition_phaser_arms(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
        is_warn: bool,
        form_name: &str,
    ) -> Result<Vec<HandleArm<Spanned<AST>, SharedSymbol>>, Syntax> {
        let redundant_kw = if is_warn { "warn" } else { "raise" };
        let mut arms = Vec::new();
        for line in lines {
            let full_line = &line.item;
            for (arm_start, mut arm_end) in split_arms_on_bar_ranges(full_line) {
                if arm_end > arm_start
                    && matches!(&full_line[arm_end - 1].item, TokenTree::Op(op, _) if op == ",")
                {
                    arm_end -= 1;
                }
                if arm_start >= arm_end {
                    continue;
                }

                let slice = &full_line[arm_start..arm_end];
                let arrow_rel = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            &format!("Expected `pattern -> body` inside `{}` arm", form_name),
                            &span,
                        )
                    })?;

                let arrow_abs = arm_start + arrow_rel;
                let lhs = &full_line[arm_start..arrow_abs];
                if lhs.is_empty() || arrow_abs + 1 >= arm_end {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        &format!("Expected `pattern -> body` inside `{}` arm", form_name),
                        &span,
                    ));
                }

                // Optional `if <guard>` or `where <guard>` strictly before `->`.
                let (pat_slice, guard_start_abs) = if let Some(if_idx) = lhs
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
                {
                    if if_idx == 0 {
                        return Err(Syntax::error(
                            &format!("Expected a pattern before `if` guard in `{}` arm", form_name),
                            &lhs[0].span,
                        ));
                    }
                    if if_idx + 1 >= lhs.len() {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a boolean guard expression between `if` and `->` in `{}` arm",
                                form_name
                            ),
                            &lhs[if_idx].span,
                        ));
                    }
                    (&lhs[..if_idx], Some(arm_start + if_idx + 1))
                } else {
                    (lhs, None)
                };

                if matches!(&pat_slice[0].item, TokenTree::Iden(s) if s == redundant_kw) {
                    return Err(Syntax::error(
                        &format!(
                            "Inside `{}`, match the condition pattern directly without repeating `{}` (e.g. `| :std/empty-list -> ...`)",
                            form_name, redundant_kw
                        ),
                        &pat_slice[0].span,
                    ));
                }

                let pattern = self.parse_condition_pattern(pat_slice)?;

                let (guard, arm_body) = self.with_lexical_schema_scope(|p| {
                    p.shadow_pattern_symbols(&pattern.item);
                    let guard = match guard_start_abs {
                        Some(gs_abs) => Some(p.expr_in_slice(
                            &mut Cursor::at(&full_line[..arrow_abs], gs_abs),
                            Prec::None,
                        )?),
                        None => None,
                    };
                    let body = p.expr_in_slice(
                        &mut Cursor::at(&full_line[..arm_end], arrow_abs + 1),
                        Prec::None,
                    )?;
                    Ok((guard, body))
                })?;
                arms.push(HandleArm {
                    kind: if is_warn {
                        HandleArmKind::Warn
                    } else {
                        HandleArmKind::Raise
                    },
                    pattern,
                    guard,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                &format!("`{}` block must contain at least one arm", form_name),
                block_span,
            ));
        }

        Ok(arms)
    }

    fn parse_restart_arms(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
        form_name: &str,
    ) -> Result<Vec<RestartArm<Spanned<AST>, SharedSymbol>>, Syntax> {
        let mut arms = Vec::new();
        for line in lines {
            let full_line = &line.item;
            for (arm_start, mut arm_end) in split_arms_on_bar_ranges(full_line) {
                if arm_end > arm_start
                    && matches!(&full_line[arm_end - 1].item, TokenTree::Op(op, _) if op == ",")
                {
                    arm_end -= 1;
                }
                if arm_start >= arm_end {
                    continue;
                }

                let slice = &full_line[arm_start..arm_end];
                let arrow_rel = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            &format!(
                                "Expected `:restart-name pattern -> body` inside `{}` arm",
                                form_name
                            ),
                            &span,
                        )
                    })?;

                let arrow_abs = arm_start + arrow_rel;
                let lhs = &full_line[arm_start..arrow_abs];
                if lhs.is_empty() || arrow_abs + 1 >= arm_end {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        &format!(
                            "Expected `:restart-name pattern -> body` inside `{}` arm",
                            form_name
                        ),
                        &span,
                    ));
                }

                reject_top_level_bar_in_handler_head(lhs, "restart")?;
                let name = match &lhs[0].item {
                    TokenTree::Lit(Lit::Keyword(s)) => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Restart names must be `:keyword` literals (e.g. `:use-value`, `:skip`), found {}",
                                other
                            ),
                            &lhs[0].span,
                        ))
                    }
                };

                let pattern = if lhs.len() == 1 {
                    Spanned::new(Pattern::Wildcard, lhs[0].span.clone())
                } else {
                    let mut pat_cur = Cursor::new(&lhs[1..]);
                    let pat_ast = self.parse_refutable_pattern_expr(&mut pat_cur)?;
                    if !pat_cur.is_eof() {
                        return Err(Syntax::error(
                            "Unexpected trailing token in restart payload pattern",
                            &lhs[1 + pat_cur.idx].span,
                        ));
                    }
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.with_lexical_schema_scope(|p| {
                    p.shadow_pattern_symbols(&pattern.item);
                    p.expr_in_slice(
                        &mut Cursor::at(&full_line[..arm_end], arrow_abs + 1),
                        Prec::None,
                    )
                })?;
                arms.push(RestartArm {
                    name,
                    pattern,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                &format!("`{}` block must contain at least one recovery arm", form_name),
                block_span,
            ));
        }

        Ok(arms)
    }

    /// Parses `restart <body> with do | <:restart-name> [<pattern>] -> <recovery> end`.
    pub(super) fn parse_restart(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;

        let body_start = cur.idx;
        if body_start >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `with do ... end` restart block after `restart`",
                &kw_span,
            ));
        }

        let Some(with_idx) = Self::find_matching_with(cur.trees, body_start) else {
            let err_span = cur.trees
                .get(body_start)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| kw_span.clone());
            return Err(Syntax::error(
                "Expected `with` before restart block (e.g. `restart expr with do | :use-value v -> v end`)",
                &err_span,
            ));
        };
        if with_idx == body_start {
            return Err(Syntax::error(
                "Expected an expression between `restart` and `with`",
                &cur.trees[with_idx].span,
            ));
        }

        let body = if with_idx == body_start + 1
            && matches!(cur.trees[body_start].item, TokenTree::Block(_))
        {
            let lines = match &cur.trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            self.parse_block(lines, &cur.trees[body_start].span)?
        } else {
            self.with_lexical_schema_scope(|p| {
                p.expr(&mut cur.subslice(body_start, with_idx), Prec::None)
            })?
        };

        let arms_block_idx = with_idx + 1;
        if arms_block_idx >= cur.trees.len()
            || !matches!(cur.trees[arms_block_idx].item, TokenTree::Block(_))
        {
            let err_span = cur.trees
                .get(arms_block_idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| cur.trees[with_idx].span.clone());
            return Err(Syntax::error(
                "Expected a `do ... end` restart block after `with`",
                &err_span,
            ));
        }

        let block_tree = &cur.trees[arms_block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx = arms_block_idx + 1;

        let arms = self.parse_restart_arms(lines, &block_span, "restart")?;

        Ok(Spanned::new(
            AST::Base(Base::Restart {
                body: Box::new(body),
                arms,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }
}

#[cfg(test)]
mod r9_owner_block_tests {
    use super::*;
    use crate::{
        common::Source,
        compiler::{lex::Lexer, read::Reader},
    };

    fn read_line(src: &str) -> Vec<Spanned<TokenTree>> {
        let toks = Lexer::lex(Source::source(src)).expect("lex");
        let tree = Reader::read(toks).expect("read");
        match tree.item.into_parts() {
            crate::construct::token::TokenTreeParts::Block(mut lines) => lines.remove(0).item,
            _ => panic!("expected top-level Block"),
        }
    }

    #[test]
    fn r9_find_owner_block_bar_comma_and_broke_at_with() {
        // 1. R9-A-HIGH-3 (3a) / R9-B-HIGH-5 (1): `stack[0]` `Disallow` rejects `is_bar`
        //    unconditionally even when `tentative == None`.
        let bar_in_if = read_line("f do | 1 -> 2 end do 42 else 0 end");
        // [f(0), B_bar(1), B_body(2)]
        assert_eq!(
            find_owner_block(&bar_in_if, 0, false, 1, None, None),
            Some(2),
            "Disallow stack[0] must skip bar block and find do 42 else 0 end"
        );

        // 2. R9-A-HIGH-3 (3b) / R9-B-HIGH-5 (2): inner unsat `Require` rejects non-arm block.
        let match_call = read_line("match f do 1 end do | 1 -> true | _ -> false end do 42 else 0 end");
        // [match(0), f(1), B_arg(2), B_arms(3), B_if(4)]
        assert_eq!(
            find_owner_block(&match_call, 0, false, 2, None, None),
            Some(4),
            "inner unsat match must not pop on non-arm f do 1 end"
        );

        // 3. R9-A-HIGH-3 (3a) comma preservation: nested bare-tuple match inside `if`
        //    keeps tentative `Require`, while `(if grammar == match cond, f do 99 end)` pops.
        let bare_tuple_in_if =
            read_line("match cond do | 1 -> 2 end, y do | (a, b) -> a end do 99 end");
        // [match(0), cond(1), B_cond(2), ,(3), y(4), B_arms(5), B_if(6)]
        assert_eq!(
            find_owner_block(&bare_tuple_in_if, 0, false, 3, None, None),
            Some(6),
            "comma must not pop inner tentative Require when not atop tentative Disallow/Optional"
        );
        let gram_eq_match_comma =
            read_line("grammar do () end == match cond do | _ -> () end, f do 99 end");
        // [grammar(0), B_gram(1), ==(2), match(3), cond(4), B_cond(5), ,(6), f(7), B_f(8)]
        assert_eq!(
            find_owner_block(&gram_eq_match_comma, 0, false, 4, None, None),
            Some(1),
            "comma must finalize tentative Require atop tentative Disallow"
        );

        // 4. R9-A-HIGH-4: `broke_at_with` caches inner tentative `Require` frames.
        let match_with = read_line("cond do | _ -> 1 end + match cond do | _ -> 1 end + with");
        // [cond(0), B1(1), +(2), match(3), cond(4), B2(5), +(6), with(7)]
        let mut cache = super::super::OwnerBlockCache::default();
        assert_eq!(
            find_owner_block(&match_with, 0, true, 5, Some(&mut cache), None),
            Some(1)
        );
        assert_eq!(
            cache.full.get(&(5, match_with.len(), 4, true)).copied(),
            Some(Some(5)),
            "broke_at_with must cache inner tentative Require frames"
        );

        // 5. R10-B-HIGH-2: `comma_sealed` on tentative `Disallow` under tentative `Require`.
        let r10_if_repro = read_line(
            "grammar do token a { 'a' } end != match cond do | true -> 1 | _ -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end",
        );
        // [grammar(0), B1(1), !=(2), match(3), cond(4), B2(5), ,(6), 3(7), B3(8), B4(9)]
        assert_eq!(
            find_owner_block(&r10_if_repro, 0, false, 6, None, None),
            Some(9),
            "R10-B-HIGH-2 Repro 1: B3 clears comma_sealed so B4 closes outer if"
        );
        let r10_match_repro = read_line(
            "if grammar do token a { 'a' } end != match cond do | true -> 1 | _ -> 2 end, 3 do | (1, 3) -> g | _ -> g end do 99 else 0 end do | x -> x end",
        );
        // [if(0), grammar(1), B1(2), !=(3), match(4), cond(5), B2(6), ,(7), 3(8), B3(9), B4(10), B5(11)]
        assert_eq!(
            find_owner_block(&r10_match_repro, 0, true, 7, None, None),
            Some(11),
            "R10-B-HIGH-2 Repro 2: outer match finds B5"
        );
        let r10_match_tuple = read_line(
            "if grammar do () end == match cond do | _ -> () end, f do 99 end do | (true, 99) -> 42 | _ -> 0 end",
        );
        // [if(0), grammar(1), B1(2), ==(3), match(4), cond(5), B2(6), ,(7), f(8), B_f(9), B_arms(10)]
        let mut tuple_cache = super::super::OwnerBlockCache::default();
        assert_eq!(
            find_owner_block(&r10_match_tuple, 0, true, 8, Some(&mut tuple_cache), None),
            Some(10),
            "R10-B-HIGH-2: outer match with tuple (if grammar == match cond, f do 99 end) finds B_arms"
        );
        assert_eq!(
            find_owner_block(&r10_match_tuple[..10], 1, false, 8, Some(&mut tuple_cache), None),
            Some(2),
            "R10-B-HIGH-2: inner comma_sealed if finalizes at B1 without consuming f do 99 end"
        );

        // R12-A-HIGH-5: `comma_sealed` (and downward cascade) skipped in `unsat_accept`.
        let r12_seal1 = read_line(
            "x + if grammar do 1 end + match cond do | _ -> 2 end, when-pipe cond do | _ -> 3 end do 4 end do 5 end",
        );
        let mut c_s1 = super::super::OwnerBlockCache::default();
        assert_eq!(
            find_owner_block(&r12_seal1, 0, false, 9, Some(&mut c_s1), None),
            Some(r12_seal1.len() - 1),
            "R12-A-HIGH-5: sealed inner if must not inflate unsat_accept pending_sum"
        );
        let r12_seal2 = read_line(
            "x + if grammar do 1 end + if grammar do 2 end + match cond do | _ -> 3 end, when-pipe cond do | _ -> 4 end do 5 end do 6 end",
        );
        assert_eq!(
            find_owner_block(&r12_seal2, 0, false, 10, None, None),
            Some(r12_seal2.len() - 1),
            "R12-A-HIGH-5: comma_sealed must cascade downward to earlier tentative Disallow"
        );

        // R12-B-HIGH-4: inner tentative `Require` accepts adjacent unbarred `can_be_arms`.
        let r12_b4_1 = read_line(
            "f 1 match g 2 match cond do | true -> 10 | else -> 20 end do x -> x + 1 end do y -> y + 2 end do | z -> z + 3 end",
        );
        let mut c_b4_1 = super::super::OwnerBlockCache::default();
        let last_b1 = r12_b4_1.len() - 1;
        assert_eq!(
            find_owner_block(&r12_b4_1, 0, true, 11, Some(&mut c_b4_1), None),
            Some(last_b1)
        );
        assert_eq!(
            find_owner_block(&r12_b4_1[..last_b1], 3, true, 11, Some(&mut c_b4_1), None),
            Some(last_b1 - 1)
        );
        assert_eq!(
            find_owner_block(&r12_b4_1[..last_b1 - 1], 6, true, 11, Some(&mut c_b4_1), None),
            Some(last_b1 - 2)
        );
        let r12_b4_2 = read_line("a match b match cond do | _ -> 1 end do x -> x end");
        let mut c_b4_2 = super::super::OwnerBlockCache::default();
        assert_eq!(
            find_owner_block(&r12_b4_2, 0, true, 12, Some(&mut c_b4_2), None),
            None
        );
        assert_eq!(
            find_owner_block(&r12_b4_2, 2, true, 12, Some(&mut c_b4_2), None),
            find_owner_block(&r12_b4_2, 2, true, 12, None, None)
        );
        assert_eq!(
            find_owner_block(&r12_b4_2, 4, true, 12, Some(&mut c_b4_2), None),
            find_owner_block(&r12_b4_2, 4, true, 12, None, None)
        );

        // R12-A-HIGH-3: EOF cache parity across HandleBeforeWith, unbarred arms, and
        // non-bar tentative Require finalization.
        let r12_3 = read_line(
            "if match a match cond do | _ -> 1 end do 2 end + handle match match x",
        );
        let mut c_3 = super::super::OwnerBlockCache::default();
        let _ = find_owner_block(&r12_3, 0, true, 13, Some(&mut c_3), None);
        for s in 0..r12_3.len() {
            for &is_m in &[false, true] {
                assert_eq!(
                    find_owner_block(&r12_3, s, is_m, 13, Some(&mut c_3), None),
                    find_owner_block(&r12_3, s, is_m, 13, None, None),
                    "R12-A-HIGH-3 EOF cache mismatch at start={s} is_match={is_m}"
                );
            }
        }
    }
}
