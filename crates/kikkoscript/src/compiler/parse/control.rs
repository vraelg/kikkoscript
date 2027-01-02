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
pub(crate) enum ControlBarKind {
    /// Body block must not begin with `|` (`if`, `if-let`, `when-match`, `module`, `grammar`, `actions`).
    Disallow = 0,
    /// Body block begins with `|` (`match`, `with`, `handler`, `cond`, `on-*`).
    Require = 1,
    /// Body block may begin with `|` or a plain expression (`when-pipe`, `some-pipe`).
    Optional = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OwnerStopMode {
    /// Standard parser / resolver owner lookup.
    Normal,
    /// `if-let` / `when-match` RHS end lookup: terminates a tentative outer
    /// `Disallow` frame at `else` (outside `handle`) and, when
    /// `stop_at_guard_arrow` is `true`, at `->`.
    CondBind { stop_at_guard_arrow: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OwnerBlockOpts {
    pub(crate) outer_kind: ControlBarKind,
    pub(crate) needs_expr: bool,
    pub(crate) stop_mode: OwnerStopMode,
    pub(crate) check_cond_bind_prev: bool,
}

impl OwnerBlockOpts {
    #[inline]
    pub(crate) const fn normal(outer_kind: ControlBarKind, needs_expr: bool) -> Self {
        Self {
            outer_kind,
            needs_expr,
            stop_mode: OwnerStopMode::Normal,
            check_cond_bind_prev: false,
        }
    }

    #[inline]
    pub(crate) const fn cond_bind(stop_at_guard_arrow: bool) -> Self {
        Self {
            outer_kind: ControlBarKind::Disallow,
            needs_expr: true,
            stop_mode: OwnerStopMode::CondBind {
                stop_at_guard_arrow,
            },
            check_cond_bind_prev: false,
        }
    }

    #[inline]
    pub(crate) const fn with_check_cond_bind_prev(mut self, check: bool) -> Self {
        self.check_cond_bind_prev = check;
        self
    }

    #[inline]
    pub(crate) const fn cache_tag(self) -> u8 {
        let mode_bits = match self.stop_mode {
            OwnerStopMode::Normal => 0u8,
            OwnerStopMode::CondBind {
                stop_at_guard_arrow: false,
            } => 1u8,
            OwnerStopMode::CondBind {
                stop_at_guard_arrow: true,
            } => 2u8,
        };
        (self.outer_kind as u8)
            | ((self.needs_expr as u8) << 2)
            | (mode_bits << 3)
            | ((self.check_cond_bind_prev as u8) << 5)
    }

    #[inline]
    pub(crate) const fn definite_tag(self) -> u8 {
        self.cache_tag()
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct OwnerBlockQuery {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) slice_id: u64,
    pub(crate) opts: OwnerBlockOpts,
}

/// Abstract token-sequence view shared across `parse::control::find_owner_block`,
/// `expand.rs` (`TokenTree` and `RawTree`), and `format.rs` (`FmtItem`) so all
/// engines resolve multi-block `cond` / `grammar` / `match` / `if` / `when-pipe`
/// ownership through one exact implementation.
pub(crate) trait OwnerTokenView {
    fn len(&self) -> usize;
    fn is_block(&self, idx: usize) -> bool;
    fn block_starts_with_bar(&mut self, idx: usize) -> bool;
    fn block_can_be_match_arms(&mut self, idx: usize) -> bool;
    fn block_is_eligible_grammar(&mut self, idx: usize) -> bool;
    fn iden_str(&self, idx: usize) -> Option<&str>;
    fn op_str(&self, idx: usize) -> Option<&str>;
    fn is_block_prefix(&self, idx: usize) -> bool;
    fn is_label_or_iden(&self, idx: usize) -> bool;

    #[inline]
    fn is_actions_dot(&self, idx: usize) -> bool {
        self.op_str(idx) == Some(".")
    }

    /// Recognizes `actions <Label|Iden> for <Label|Iden>(.<Label|Iden>)* <Block>`
    /// strictly within `0..end.min(self.len())` (rejecting `|`-led arm blocks),
    /// mirroring `Parser::actions_header_block_idx` across every view implementation.
    #[inline]
    fn is_actions_header(&mut self, idx: usize, end: usize) -> bool {
        let bound = end.min(self.len());
        if idx + 4 >= bound
            || !self.is_label_or_iden(idx + 1)
            || self.iden_str(idx + 2) != Some("for")
            || !self.is_label_or_iden(idx + 3)
        {
            return false;
        }
        let mut cur = idx + 4;
        while cur < bound && self.is_actions_dot(cur) {
            if cur + 1 >= bound || !self.is_label_or_iden(cur + 1) {
                return false;
            }
            cur += 2;
        }
        cur < bound && self.is_block(cur) && !self.block_starts_with_bar(cur)
    }

    #[inline]
    fn is_cond_adjacent_bar_block(&mut self, idx: usize) -> bool {
        self.block_starts_with_bar(idx)
    }

    #[inline]
    fn is_stmt_break(&self, _idx: usize) -> bool {
        false
    }

    #[inline]
    fn is_semi(&self, _idx: usize) -> bool {
        false
    }

    #[inline]
    fn prev_allows_cond_bind(&self, _idx: usize) -> bool {
        true
    }

    #[inline]
    fn has_trait_impl_owners(&self) -> bool {
        false
    }

    #[inline]
    fn is_absorbed_else_cond_bind(&self, _idx: usize) -> bool {
        false
    }
}

pub(crate) struct TokenTreeView<'a>(pub(crate) &'a [Spanned<TokenTree>]);

impl OwnerTokenView for TokenTreeView<'_> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn is_block(&self, idx: usize) -> bool {
        matches!(self.0.get(idx).map(|t| &t.item), Some(TokenTree::Block(_)))
    }

    #[inline]
    fn block_starts_with_bar(&mut self, idx: usize) -> bool {
        self.0
            .get(idx)
            .is_some_and(|t| block_starts_with_bar(&t.item))
    }

    #[inline]
    fn block_can_be_match_arms(&mut self, idx: usize) -> bool {
        self.0
            .get(idx)
            .is_some_and(|t| block_can_be_match_arms(&t.item))
    }

    #[inline]
    fn block_is_eligible_grammar(&mut self, idx: usize) -> bool {
        self.0
            .get(idx)
            .is_some_and(|t| block_is_eligible_grammar_body(&t.item))
    }

    #[inline]
    fn iden_str(&self, idx: usize) -> Option<&str> {
        match self.0.get(idx).map(|t| &t.item) {
            Some(TokenTree::Iden(s)) => Some(s.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn op_str(&self, idx: usize) -> Option<&str> {
        match self.0.get(idx).map(|t| &t.item) {
            Some(TokenTree::Op(op, _)) => Some(op.as_str()),
            _ => None,
        }
    }

    #[inline]
    fn is_block_prefix(&self, idx: usize) -> bool {
        match self.0.get(idx).map(|t| &t.item) {
            Some(TokenTree::Op(_, _)) => true,
            Some(tok @ TokenTree::Iden(_)) => {
                let prev_is_dot = idx > 0
                    && matches!(&self.0[idx - 1].item, TokenTree::Op(op, _) if op == ".");
                !prev_is_dot && is_if_cond_prefix_tok(tok)
            }
            _ => false,
        }
    }

    #[inline]
    fn is_label_or_iden(&self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.item),
            Some(TokenTree::Label(_) | TokenTree::Iden(_))
        )
    }

    #[inline]
    fn is_actions_dot(&self, idx: usize) -> bool {
        matches!(
            self.0.get(idx).map(|t| &t.item),
            Some(TokenTree::Op(op, spacing))
                if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IfInnerOwner {
    HandleBeforeWith(usize),
    BindBeforeEq(usize),
    ExpectDo {
        min_expr_start: Option<usize>,
        no_expr_start: Option<usize>,
        bar_kind: ControlBarKind,
        tentative: Option<(usize, usize)>,
        absorbed: Option<(usize, usize)>,
        comma_sealed: Option<(usize, usize, usize)>,
        first_non_arm: Option<usize>,
        push_k: usize,
        last_mutate_k: Option<usize>,
        last_nb_finalize_k: Option<usize>,
        ever_special: bool,
        ever_h0_unsafe: bool,
    },
}

impl IfInnerOwner {
    #[inline]
    fn expect(min_expr_start: Option<usize>, bar_kind: ControlBarKind, push_k: usize) -> Self {
        Self::ExpectDo {
            min_expr_start,
            no_expr_start: None,
            bar_kind,
            tentative: None,
            absorbed: None,
            comma_sealed: None,
            first_non_arm: None,
            push_k,
            last_mutate_k: None,
            last_nb_finalize_k: None,
            ever_special: false,
            ever_h0_unsafe: false,
        }
    }

    #[inline]
    fn expect_no_expr(start: usize, bar_kind: ControlBarKind, push_k: usize) -> Self {
        Self::ExpectDo {
            min_expr_start: None,
            no_expr_start: Some(start),
            bar_kind,
            tentative: None,
            absorbed: None,
            comma_sealed: None,
            first_non_arm: None,
            push_k,
            last_mutate_k: None,
            last_nb_finalize_k: None,
            ever_special: false,
            ever_h0_unsafe: false,
        }
    }

    #[inline]
    fn cache_key_start(&self) -> Option<(usize, bool)> {
        match *self {
            Self::ExpectDo {
                min_expr_start: Some(s),
                ..
            } => Some((s, true)),
            Self::ExpectDo {
                min_expr_start: None,
                no_expr_start: Some(s),
                ..
            } => Some((s, false)),
            _ => None,
        }
    }

    #[inline]
    fn last_mutate_k(&self) -> Option<usize> {
        match *self {
            Self::HandleBeforeWith(_) | Self::BindBeforeEq(_) => None,
            Self::ExpectDo { last_mutate_k, .. } => last_mutate_k,
        }
    }

    #[inline]
    fn record_mutate(&mut self, k: usize) {
        if let Self::ExpectDo {
            ref mut last_mutate_k,
            ..
        } = *self
        {
            *last_mutate_k = (*last_mutate_k).max(Some(k));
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
pub(super) fn block_starts_with_bar(tree: &TokenTree) -> bool {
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
/// `match` arms (starts with `|`, or every non-empty line before a `|`-led arm
/// contains `->` with no top-level `else`).
pub(crate) fn block_can_be_match_arms(tree: &TokenTree) -> bool {
    let TokenTree::Block(lines) = tree else {
        return false;
    };
    let mut has_non_empty = false;
    let mut bar_arm_found = false;
    for line in lines {
        if line.item.is_empty() {
            continue;
        }
        if !has_non_empty {
            has_non_empty = true;
            if matches!(&line.item[0].item, TokenTree::Op(op, _) if op == "|") {
                return true;
            }
        } else if !bar_arm_found
            && matches!(&line.item[0].item, TokenTree::Op(op, _) if op == "|")
        {
            bar_arm_found = true;
        }
        let mut has_arrow = false;
        for (idx, tok) in line.item.iter().enumerate() {
            match &tok.item {
                TokenTree::Op(op, _) if op == "->" => has_arrow = true,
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
        if !bar_arm_found && !has_arrow {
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

#[derive(Debug, Clone, Copy)]
struct AbsorbedNode {
    owner: IfInnerOwner,
    prev: Option<usize>,
}

/// Dynamic power-of-two iterative max segment tree storing `ht + 1` (0 = absent)
/// for unsealed tentative `Disallow` stack frames, supporting O(1) amortized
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

struct OwnerBlockState {
    stack: Vec<IfInnerOwner>,
    absorbed_nodes: Vec<AbsorbedNode>,
    unsat_indices: Vec<(usize, usize)>,
    tentative_non_bar_indices: BTreeSet<usize>,
    tentative_unsealed_non_bar: BTreeSet<usize>,
    tentative_unsealed_disallow_max: TentativeMaxTree,
    tentative_bar_indices: BTreeSet<usize>,
    tentative_disallow_indices: BTreeSet<usize>,
    tentative_require_indices: BTreeSet<usize>,
    comma_sealed_indices: BTreeSet<usize>,
    inplace_tentative_indices: BTreeSet<usize>,
    non_bar_indices: Vec<(usize, Option<usize>)>,
    bar_indices: Vec<(usize, Option<usize>)>,
    handle_before_with_stack: Vec<(usize, usize)>,
    popped_require: Vec<(usize, usize)>,
    popped_disallow: Vec<(usize, usize)>,
    popped_disallow_sealed: Vec<(usize, usize)>,
    popped_optional: Vec<(usize, usize)>,
    popped_optional_sealed: Vec<(usize, usize)>,
    definite_closed: Vec<(usize, ControlBarKind, bool, usize, bool)>,
    truncated_tentative: Vec<(usize, usize, ControlBarKind, usize)>,
    truncated_req_ranges: Vec<(usize, usize, usize)>,
    mutate_peaks: Vec<(usize, usize)>,
    bar_event_peaks: Vec<(usize, usize)>,
    non_bar_lowest_h_peaks: Vec<(usize, usize)>,
    lowest_h0_events: Vec<usize>,
    last_unmatched_with_k: Option<usize>,
    last_comma_seal_k: Option<usize>,
    ever_stack0_special: bool,
    saw_cond_bind_stop: bool,
}

impl OwnerBlockState {
    #[inline]
    fn new(start: usize, outer_kind: ControlBarKind, needs_expr: bool) -> Self {
        let min_expr = needs_expr.then_some(start);
        Self {
            stack: vec![IfInnerOwner::expect(min_expr, outer_kind, 0)],
            absorbed_nodes: Vec::new(),
            unsat_indices: vec![(0, 0)],
            tentative_non_bar_indices: BTreeSet::new(),
            tentative_unsealed_non_bar: BTreeSet::new(),
            tentative_unsealed_disallow_max: TentativeMaxTree::default(),
            tentative_bar_indices: BTreeSet::new(),
            tentative_disallow_indices: BTreeSet::new(),
            tentative_require_indices: BTreeSet::new(),
            comma_sealed_indices: BTreeSet::new(),
            inplace_tentative_indices: BTreeSet::new(),
            non_bar_indices: if matches!(
                outer_kind,
                ControlBarKind::Disallow | ControlBarKind::Optional
            ) {
                vec![(0, None)]
            } else {
                Vec::new()
            },
            bar_indices: if matches!(
                outer_kind,
                ControlBarKind::Require | ControlBarKind::Optional
            ) {
                vec![(0, None)]
            } else {
                Vec::new()
            },
            handle_before_with_stack: Vec::new(),
            popped_require: Vec::new(),
            popped_disallow: Vec::new(),
            popped_disallow_sealed: Vec::new(),
            popped_optional: Vec::new(),
            popped_optional_sealed: Vec::new(),
            definite_closed: Vec::new(),
            truncated_tentative: Vec::new(),
            truncated_req_ranges: Vec::new(),
            mutate_peaks: Vec::new(),
            bar_event_peaks: Vec::new(),
            non_bar_lowest_h_peaks: Vec::new(),
            lowest_h0_events: Vec::new(),
            last_unmatched_with_k: None,
            last_comma_seal_k: None,
            ever_stack0_special: !needs_expr,
            saw_cond_bind_stop: false,
        }
    }

    #[inline]
    fn mark_special_at(&mut self, idx: usize) {
        if let Some(IfInnerOwner::ExpectDo {
            ref mut ever_special,
            ref mut ever_h0_unsafe,
            ..
        }) = self.stack.get_mut(idx)
        {
            *ever_special = true;
            *ever_h0_unsafe = true;
        }
    }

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
    fn is_bar_owner(owner: &IfInnerOwner) -> bool {
        matches!(
            owner,
            IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                ..
            }
        )
    }

    #[inline]
    fn push_non_bar_idx(&mut self, idx: usize) {
        let prev_max = self.non_bar_indices.last().and_then(|&(_, fk)| fk);
        self.non_bar_indices.push((idx, prev_max));
    }

    #[inline]
    fn push_bar_idx(&mut self, idx: usize) {
        let prev_max = self.bar_indices.last().and_then(|&(_, fk)| fk);
        self.bar_indices.push((idx, prev_max));
    }

    #[inline]
    fn append_absorbed_list(
        &mut self,
        base: Option<(usize, usize)>,
        top_list: Option<(usize, usize)>,
    ) -> Option<(usize, usize)> {
        match (base, top_list) {
            (None, other) | (other, None) => other,
            (Some((b_bot, b_top)), Some((t_bot, t_top))) => {
                self.absorbed_nodes[t_bot].prev = Some(b_top);
                Some((b_bot, t_top))
            }
        }
    }

    #[inline]
    fn pop_absorbed_top(&mut self, list: &mut Option<(usize, usize)>) -> Option<IfInnerOwner> {
        let (bot, top) = (*list)?;
        let node = self.absorbed_nodes[top];
        *list = if top == bot {
            None
        } else {
            node.prev.map(|p| (bot, p))
        };
        Some(node.owner)
    }

    #[inline]
    fn pop_absorbed_at(&mut self, idx: usize) -> Option<IfInnerOwner> {
        let mut list = match self.stack[idx] {
            IfInnerOwner::ExpectDo { absorbed, .. } => absorbed,
            _ => None,
        };
        let popped = self.pop_absorbed_top(&mut list)?;
        if let IfInnerOwner::ExpectDo {
            ref mut absorbed, ..
        } = self.stack[idx]
        {
            *absorbed = list;
        }
        Some(popped)
    }

    #[inline]
    fn record_mutate_at(&mut self, idx: usize, k: usize) {
        self.stack[idx].record_mutate(k);
        while self
            .mutate_peaks
            .last()
            .is_some_and(|&(pidx, pk)| pidx >= idx && pk <= k)
        {
            self.mutate_peaks.pop();
        }
        if self
            .mutate_peaks
            .last()
            .is_none_or(|&(pidx, pk)| pidx < idx && pk < k)
        {
            self.mutate_peaks.push((idx, k));
        }
    }

    #[inline]
    fn max_ancestor_mutate_k(&self, max_idx: usize) -> Option<usize> {
        let pos = self.mutate_peaks.partition_point(|&(idx, _)| idx <= max_idx);
        pos.checked_sub(1).map(|i| self.mutate_peaks[i].1)
    }

    #[inline]
    fn record_bar_event_at(&mut self, idx: usize, k: usize) {
        while self
            .bar_event_peaks
            .last()
            .is_some_and(|&(pidx, pk)| pidx >= idx && pk <= k)
        {
            self.bar_event_peaks.pop();
        }
        if self
            .bar_event_peaks
            .last()
            .is_none_or(|&(pidx, pk)| pidx < idx && pk < k)
        {
            self.bar_event_peaks.push((idx, k));
        }
    }

    #[inline]
    fn max_bar_event_below(&self, idx: usize) -> Option<usize> {
        let pos = self.bar_event_peaks.partition_point(|&(bi, _)| bi < idx);
        pos.checked_sub(1).map(|i| self.bar_event_peaks[i].1)
    }

    #[inline]
    fn record_non_bar_lowest_h_at(&mut self, idx: usize, k: usize) {
        while self
            .non_bar_lowest_h_peaks
            .last()
            .is_some_and(|&(pidx, pk)| pidx >= idx && pk <= k)
        {
            self.non_bar_lowest_h_peaks.pop();
        }
        if self
            .non_bar_lowest_h_peaks
            .last()
            .is_none_or(|&(pidx, pk)| pidx < idx && pk < k)
        {
            self.non_bar_lowest_h_peaks.push((idx, k));
        }
    }

    #[inline]
    fn max_non_bar_lowest_h_below(&self, idx: usize) -> Option<usize> {
        let pos = self
            .non_bar_lowest_h_peaks
            .partition_point(|&(ni, _)| ni < idx);
        pos.checked_sub(1).map(|i| self.non_bar_lowest_h_peaks[i].1)
    }

    #[inline]
    fn record_nb_finalize(&mut self, k: usize) {
        if let Some(&mut (nb_idx, ref mut max_fk)) = self.non_bar_indices.last_mut() {
            *max_fk = Some(max_fk.map_or(k, |prev| prev.max(k)));
            if let IfInnerOwner::ExpectDo {
                ref mut last_nb_finalize_k,
                ..
            } = self.stack[nb_idx]
            {
                *last_nb_finalize_k = Some(last_nb_finalize_k.map_or(k, |prev| prev.max(k)));
            }
            self.record_mutate_at(nb_idx, k);
            if nb_idx == 0 {
                self.ever_stack0_special = true;
            }
        }
    }

    #[inline]
    fn record_bar_finalize(&mut self, k: usize) {
        if let Some(&mut (bi, ref mut max_fk)) = self.bar_indices.last_mut() {
            *max_fk = Some(max_fk.map_or(k, |prev| prev.max(k)));
            self.record_bar_event_at(bi, k);
            self.record_mutate_at(bi, k);
            if bi == 0 {
                self.ever_stack0_special = true;
            }
        }
    }

    #[inline]
    fn has_exposed_non_bar(&self) -> bool {
        let unsat_top = self.unsat_indices.last().map(|&(u, _)| u);
        self.non_bar_indices
            .last()
            .is_some_and(|&(nb, _)| unsat_top.is_none_or(|u| nb >= u))
    }

    #[inline]
    fn has_exposed_bar(&self) -> bool {
        let unsat_top = self.unsat_indices.last().map(|&(u, _)| u);
        self.bar_indices
            .last()
            .is_some_and(|&(bi, _)| unsat_top.is_none_or(|u| bi >= u))
    }

    #[inline]
    fn push_unsat(&mut self, owner: IfInnerOwner, push_k: usize) {
        let idx = self.stack.len();
        if Self::is_non_bar_owner(&owner) {
            self.push_non_bar_idx(idx);
        }
        if Self::is_bar_owner(&owner) {
            self.push_bar_idx(idx);
        }
        if matches!(owner, IfInnerOwner::HandleBeforeWith(_)) {
            self.handle_before_with_stack.push((idx, push_k));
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
        self.tentative_non_bar_indices.remove(&idx);
        self.tentative_unsealed_non_bar.remove(&idx);
        self.tentative_unsealed_disallow_max.set(idx, 0);
        self.tentative_bar_indices.remove(&idx);
        self.tentative_disallow_indices.remove(&idx);
        self.tentative_require_indices.remove(&idx);
        self.comma_sealed_indices.remove(&idx);
        self.inplace_tentative_indices.remove(&idx);
        if self
            .non_bar_indices
            .last()
            .is_some_and(|&(nb, _)| nb == idx)
        {
            self.non_bar_indices.pop();
        }
        if self.bar_indices.last().is_some_and(|&(bi, _)| bi == idx) {
            self.bar_indices.pop();
        }
        if self
            .handle_before_with_stack
            .last()
            .is_some_and(|&(h, _)| h == idx)
        {
            self.handle_before_with_stack.pop();
        }
        if self.mutate_peaks.last().is_some_and(|&(pidx, _)| pidx == idx) {
            self.mutate_peaks.pop();
        }
        if self
            .bar_event_peaks
            .last()
            .is_some_and(|&(pidx, _)| pidx == idx)
        {
            self.bar_event_peaks.pop();
        }
        if self
            .non_bar_lowest_h_peaks
            .last()
            .is_some_and(|&(pidx, _)| pidx == idx)
        {
            self.non_bar_lowest_h_peaks.pop();
        }
        self.stack.pop()
    }

    #[inline]
    fn mark_tentative_at(&mut self, idx: usize, blk_idx: usize, count: usize, inplace: bool) {
        let is_non_bar = Self::is_non_bar_owner(&self.stack[idx]);
        let bar_kind = match self.stack[idx] {
            IfInnerOwner::ExpectDo { bar_kind, .. } => Some(bar_kind),
            _ => None,
        };
        if let IfInnerOwner::ExpectDo {
            ref mut tentative,
            ref mut ever_special,
            ..
        } = self.stack[idx]
        {
            *tentative = Some((blk_idx, count));
            if count > 1 {
                *ever_special = true;
            }
        }
        self.record_mutate_at(idx, blk_idx);
        if self.unsat_indices.last().is_some_and(|&(u, _)| u == idx) {
            self.unsat_indices.pop();
        }
        if is_non_bar {
            self.tentative_non_bar_indices.insert(idx);
            if !self.comma_sealed_indices.contains(&idx) {
                self.tentative_unsealed_non_bar.insert(idx);
            }
        }
        if matches!(
            bar_kind,
            Some(ControlBarKind::Require | ControlBarKind::Optional)
        ) {
            self.tentative_bar_indices.insert(idx);
        }
        if bar_kind == Some(ControlBarKind::Disallow) {
            self.tentative_disallow_indices.insert(idx);
            if !self.comma_sealed_indices.contains(&idx) {
                self.tentative_unsealed_disallow_max.set(idx, blk_idx + 1);
            }
        } else if bar_kind == Some(ControlBarKind::Require) {
            self.tentative_require_indices.insert(idx);
        }
        if inplace {
            self.inplace_tentative_indices.insert(idx);
        }
    }

    #[inline]
    fn record_truncated_child(&mut self, parent_idx: usize, child_idx: usize, end_k: usize) {
        if child_idx >= self.stack.len()
            || !self.handle_before_with_stack.is_empty()
            || matches!(
                self.stack[parent_idx],
                IfInnerOwner::BindBeforeEq(_) | IfInnerOwner::HandleBeforeWith(_)
            )
        {
            return;
        }
        let IfInnerOwner::ExpectDo {
            min_expr_start: Some(s_child),
            bar_kind: child_kind,
            tentative: Some((b_child, _)),
            push_k: child_push_k,
            ..
        } = self.stack[child_idx]
        else {
            return;
        };
        if self
            .max_ancestor_mutate_k(parent_idx)
            .is_some_and(|mk| mk >= child_push_k)
        {
            return;
        }
        let nb_pos = self
            .non_bar_indices
            .partition_point(|&(nb, _)| nb <= parent_idx);
        if nb_pos > 0
            && self.non_bar_indices[nb_pos - 1]
                .1
                .is_some_and(|fk| fk >= child_push_k)
        {
            return;
        }
        if child_kind == ControlBarKind::Require
            && self
                .last_unmatched_with_k
                .is_some_and(|wk| wk >= child_push_k)
        {
            return;
        }
        self.truncated_tentative
            .push((end_k, s_child, child_kind, b_child));
    }

    #[inline]
    fn mark_top_tentative(&mut self, blk_idx: usize, count: usize) {
        let idx = self.stack.len() - 1;
        self.mark_tentative_at(idx, blk_idx, count, false);
    }

    #[inline]
    fn has_mixed_tentative_above(&self, a: usize, top: usize) -> bool {
        if a >= top {
            return false;
        }
        let range = (a + 1)..=top;
        match self.stack[a] {
            IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Require,
                ..
            } => self.tentative_non_bar_indices.range(range).next().is_some(),
            IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Disallow,
                ..
            } => {
                self.tentative_bar_indices.range(range.clone()).next().is_some()
                    || self.comma_sealed_indices.range(range).next().is_some()
            }
            IfInnerOwner::ExpectDo {
                bar_kind: ControlBarKind::Optional,
                ..
            } => {
                self.tentative_disallow_indices
                    .range(range.clone())
                    .next()
                    .is_some()
                    || self
                        .tentative_require_indices
                        .range(range.clone())
                        .next()
                        .is_some()
                    || self.comma_sealed_indices.range(range).next().is_some()
            }
            _ => true,
        }
    }

    #[inline]
    fn lowest_accepting_tentative_above(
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
            self.tentative_bar_indices
                .range(min_idx..top_idx)
                .next()
                .copied()
        } else {
            let search_start = match self.comma_sealed_indices.range(min_idx..top_idx).next_back() {
                Some(&cs_idx) => cs_idx + 1,
                None => min_idx,
            };
            let nb_cand = if search_start < top_idx {
                self.tentative_unsealed_non_bar
                    .range(search_start..top_idx)
                    .next()
                    .copied()
            } else {
                None
            };
            if can_be_arms {
                let req_cand = self
                    .tentative_require_indices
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
    fn truncate_stack(&mut self, new_len: usize) {
        while self.stack.len() > new_len {
            self.pop_frame();
        }
    }

    #[inline]
    fn invalidate_popped(&mut self, is_bar: bool, can_be_arms: bool, push_k: usize) {
        if is_bar || can_be_arms {
            while self.popped_require.last().is_some_and(|&(s, _)| s > push_k) {
                self.popped_require.pop();
            }
        }
        if !is_bar {
            while self.popped_disallow.last().is_some_and(|&(s, _)| s > push_k) {
                self.popped_disallow.pop();
            }
        }
        while self.popped_optional.last().is_some_and(|&(s, _)| s > push_k) {
            self.popped_optional.pop();
        }
    }

    #[inline]
    fn maybe_clear_top_comma_sealed(&mut self, k: usize) {
        let unsat_top = self.unsat_indices.last().map(|&(u, _)| u);
        while let Some(idx) = self.comma_sealed_indices.iter().next_back().copied() {
            if unsat_top.is_some_and(|u| idx <= u) {
                break;
            }
            let sealed = match self.stack[idx] {
                IfInnerOwner::ExpectDo { comma_sealed, .. } => comma_sealed,
                _ => None,
            };
            let Some((sealed_depth, sealed_cnt, _)) = sealed else {
                self.comma_sealed_indices.remove(&idx);
                continue;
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
            if !cleared {
                break;
            }
            if let IfInnerOwner::ExpectDo {
                ref mut comma_sealed,
                ..
            } = self.stack[idx]
            {
                *comma_sealed = None;
            }
            self.record_mutate_at(idx, k);
            self.comma_sealed_indices.remove(&idx);
            if Self::is_non_bar_owner(&self.stack[idx]) {
                self.tentative_unsealed_non_bar.insert(idx);
                if let IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Disallow,
                    tentative: Some((t, _)),
                    ..
                } = self.stack[idx]
                {
                    self.tentative_unsealed_disallow_max.set(idx, t + 1);
                }
            }
        }
    }

    #[inline]
    fn record_definite_close(
        &mut self,
        owner: IfInnerOwner,
        k: usize,
        allow_require: bool,
        saw_unmatched_with: bool,
        was_non_tentative: bool,
    ) {
        let Some((s, needs_expr)) = owner.cache_key_start() else {
            return;
        };
        let IfInnerOwner::ExpectDo {
            bar_kind,
            push_k,
            ..
        } = owner
        else {
            return;
        };
        if !self.handle_before_with_stack.is_empty() {
            return;
        }
        if bar_kind == ControlBarKind::Disallow {
            if self
                .bar_indices
                .last()
                .and_then(|&(_, fk)| fk)
                .is_none_or(|fk| fk < push_k)
            {
                self.definite_closed.push((
                    s,
                    ControlBarKind::Disallow,
                    needs_expr,
                    k,
                    was_non_tentative,
                ));
            }
        } else if bar_kind == ControlBarKind::Optional {
            self.definite_closed.push((
                s,
                ControlBarKind::Optional,
                needs_expr,
                k,
                was_non_tentative,
            ));
        } else if bar_kind == ControlBarKind::Require
            && (allow_require || !needs_expr)
            && (!saw_unmatched_with || self.last_unmatched_with_k.is_none_or(|wk| wk < push_k))
            && self
                .non_bar_indices
                .last()
                .and_then(|&(_, fk)| fk)
                .is_none_or(|fk| fk < push_k)
        {
            self.definite_closed.push((
                s,
                ControlBarKind::Require,
                needs_expr,
                k,
                was_non_tentative,
            ));
        }
    }

    /// Resolves a non-expression block at index `k` against a tentative top
    /// owner frame, keeping intervening barrier frames intact and advancing the
    /// outermost accepting tentative ancestor above any unsatisfied barrier in
    /// O(log N) time.
    fn resolve_tentative_top(
        &mut self,
        top_owner: IfInnerOwner,
        k: usize,
        is_bar: bool,
        can_be_arms: bool,
        saw_unmatched_with: bool,
    ) {
        let IfInnerOwner::ExpectDo {
            min_expr_start: top_min_expr_start,
            bar_kind,
            tentative: Some((top_t, top_cnt)),
            push_k: top_push_k,
            ever_special: top_ever_special,
            ..
        } = top_owner
        else {
            return;
        };
        let top_idx = self.stack.len() - 1;
        let top_accepts_unbarred =
            !is_bar && bar_kind == ControlBarKind::Require && can_be_arms;
        let top_accepts = control_bar_accepts(bar_kind, is_bar) || top_accepts_unbarred;
        if !top_accepts {
            self.invalidate_popped(is_bar, can_be_arms, 0);
            return;
        }
        let unsat_candidate = self.unsat_indices.last().copied().filter(|&(a, _)| {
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
        if let Some((a, a_push_k)) = unsat_candidate {
            self.record_truncated_child(a, a + 1, k);
            self.invalidate_popped(is_bar, can_be_arms, a_push_k);
            let has_barrier = !(a + 1 == top_idx && top_cnt == 1)
                && self.has_mixed_tentative_above(a, top_idx);
            if !has_barrier {
                let mut pending_sum = 0usize;
                let mut merged: Option<(usize, usize)> = None;
                for j in (a + 1)..=top_idx {
                    let frame = self.stack[j];
                    if let IfInnerOwner::ExpectDo {
                        tentative: Some((_, fc)),
                        absorbed: f_abs,
                        ..
                    } = frame
                    {
                        pending_sum += fc;
                        let id = self.absorbed_nodes.len();
                        self.absorbed_nodes.push(AbsorbedNode {
                            owner: frame,
                            prev: None,
                        });
                        merged = self.append_absorbed_list(merged, Some((id, id)));
                        merged = self.append_absorbed_list(merged, f_abs);
                    }
                }
                let popped_top = self.pop_absorbed_top(&mut merged);
                self.truncate_stack(a + 1);
                if let Some(closed_owner) = popped_top {
                    self.record_definite_close(
                        closed_owner,
                        k,
                        is_bar || top_accepts_unbarred,
                        saw_unmatched_with,
                        false,
                    );
                }
                self.mark_top_tentative(k, pending_sum.max(1));
                if let IfInnerOwner::ExpectDo {
                    ref mut absorbed, ..
                } = self.stack[a]
                {
                    *absorbed = merged;
                }
                if Self::is_bar_owner(&self.stack[a]) {
                    self.record_bar_event_at(a, k);
                }
            } else {
                if top_cnt > 1 {
                    if let Some(closed_owner) = self.pop_absorbed_at(top_idx) {
                        self.record_definite_close(
                            closed_owner,
                            k,
                            is_bar || top_accepts_unbarred,
                            saw_unmatched_with,
                            false,
                        );
                    }
                    if let Some(IfInnerOwner::ExpectDo {
                        tentative: ref mut t,
                        ..
                    }) = self.stack.last_mut()
                    {
                        *t = Some((k, top_cnt - 1));
                    }
                    if bar_kind == ControlBarKind::Disallow
                        && !self.comma_sealed_indices.contains(&top_idx)
                    {
                        self.tentative_unsealed_disallow_max.set(top_idx, k + 1);
                    }
                    self.record_mutate_at(top_idx, k);
                } else {
                    self.pop_frame();
                    self.record_definite_close(
                        top_owner,
                        k,
                        is_bar || top_accepts_unbarred,
                        saw_unmatched_with,
                        false,
                    );
                    if bar_kind == ControlBarKind::Require
                        && !top_ever_special
                        && self.handle_before_with_stack.is_empty()
                        && self
                            .inplace_tentative_indices
                            .range(..top_idx)
                            .next()
                            .is_none()
                    {
                        if let Some(s) = top_min_expr_start {
                            let isolated_req = (!saw_unmatched_with
                                || self.last_unmatched_with_k.is_none_or(|wk| wk < top_push_k))
                                && self
                                    .non_bar_indices
                                    .last()
                                    .and_then(|&(_, fk)| fk)
                                    .is_none_or(|fk| fk < top_push_k)
                                && self
                                    .max_bar_event_below(top_idx)
                                    .is_none_or(|mk| mk < top_push_k);
                            if isolated_req {
                                self.truncated_req_ranges.push((s, top_t, k));
                            }
                        }
                    }
                }
                if (is_bar || top_accepts_unbarred) && bar_kind == ControlBarKind::Require {
                    self.maybe_clear_top_comma_sealed(k);
                }
                if a == 0 {
                    self.ever_stack0_special = true;
                }
                self.mark_tentative_at(a, k, 1, true);
                if is_bar || can_be_arms || Self::is_bar_owner(&self.stack[a]) {
                    self.record_bar_event_at(a, k);
                }
                if !is_bar {
                    self.record_non_bar_lowest_h_at(a, k);
                }
            }
            return;
        }

        self.invalidate_popped(is_bar, can_be_arms, 0);
        let unsat_top = self.unsat_indices.last().map(|&(u, _)| u);
        let lowest_h = if top_accepts_unbarred {
            let lowest_bar =
                self.lowest_accepting_tentative_above(unsat_top, top_idx, true, true);
            let min_idx = unsat_top.map_or(0, |u| u + 1);
            let search_start = match self.comma_sealed_indices.range(min_idx..top_idx).next_back() {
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
            self.lowest_accepting_tentative_above(unsat_top, top_idx, is_bar, can_be_arms)
        };
        let parent_idx = self.stack.len() - 2;
        let parent_is_tentative = unsat_top.is_none_or(|u| parent_idx > u)
            && matches!(
                self.stack[parent_idx],
                IfInnerOwner::ExpectDo {
                    tentative: Some(_),
                    ..
                }
            );
        if top_cnt > 1 {
            if let Some(closed_owner) = self.pop_absorbed_at(top_idx) {
                self.record_definite_close(
                    closed_owner,
                    k,
                    is_bar || top_accepts_unbarred,
                    saw_unmatched_with,
                    false,
                );
            }
            if let Some(IfInnerOwner::ExpectDo {
                tentative: ref mut t,
                ..
            }) = self.stack.last_mut()
            {
                *t = Some((k, top_cnt - 1));
            }
            if bar_kind == ControlBarKind::Disallow
                && !self.comma_sealed_indices.contains(&top_idx)
            {
                self.tentative_unsealed_disallow_max.set(top_idx, k + 1);
            }
            self.record_mutate_at(top_idx, k);
        } else {
            self.pop_frame();
            self.record_definite_close(
                top_owner,
                k,
                is_bar || top_accepts_unbarred,
                saw_unmatched_with,
                false,
            );
            if (lowest_h.is_some() || parent_is_tentative)
                && self.handle_before_with_stack.is_empty()
            {
                if let IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: bk @ ControlBarKind::Disallow,
                    tentative: Some((top_t, _)),
                    push_k,
                    ever_special: false,
                    ..
                } = top_owner
                {
                    if self
                        .max_bar_event_below(top_idx)
                        .is_none_or(|mk| mk < push_k)
                        && self.last_comma_seal_k.is_none_or(|ck| ck < push_k)
                    {
                        let trunc_b = self
                            .max_non_bar_lowest_h_below(top_idx)
                            .filter(|&lk| lk > top_t)
                            .unwrap_or(top_t);
                        self.truncated_tentative.push((k, s, bk, trunc_b));
                    }
                }
            }
        }
        if let Some(h) = lowest_h {
            let h_is_disallow = matches!(
                self.stack[h],
                IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Disallow,
                    ..
                }
            );
            if let IfInnerOwner::ExpectDo {
                tentative: Some((ref mut hb, _)),
                ..
            } = self.stack[h]
            {
                *hb = k;
            }
            if h_is_disallow && !self.comma_sealed_indices.contains(&h) {
                self.tentative_unsealed_disallow_max.set(h, k + 1);
            }
            self.record_mutate_at(h, k);
            if is_bar || can_be_arms || Self::is_bar_owner(&self.stack[h]) {
                self.record_bar_event_at(h, k);
            }
            if !is_bar && Self::is_non_bar_owner(&self.stack[h]) {
                self.record_non_bar_lowest_h_at(h, k);
            }
            self.inplace_tentative_indices.insert(h);
            if h == 0 {
                if top_accepts_unbarred && h_is_disallow {
                    self.ever_stack0_special = true;
                } else {
                    self.lowest_h0_events.push(k);
                }
            } else {
                self.mark_special_at(h);
            }
        }
        if (is_bar || top_accepts_unbarred) && bar_kind == ControlBarKind::Require {
            self.maybe_clear_top_comma_sealed(k);
        }
    }

    /// Resolves a non-expression block at index `k` against the active owner
    /// stack with multi-frame tentative cascade and mixed-kind shielding in
    /// O(1) amortized time. Returns `Some(k)` when `stack[0]` is definitively
    /// closed.
    fn on_block(
        &mut self,
        is_bar: bool,
        can_be_arms: bool,
        k: usize,
        saw_unmatched_with: bool,
    ) -> Option<usize> {
        let mut sealed_cascade_k: Option<usize> = None;
        while self.stack.len() > 1 {
            let should_finalize_inner = match self.stack.last() {
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Require,
                    tentative: Some(_),
                    ..
                }) => !is_bar && !can_be_arms && self.has_exposed_non_bar(),
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Disallow,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                }) => {
                    (is_bar && self.has_exposed_bar())
                        || (!is_bar
                            && (comma_sealed.is_some()
                                || sealed_cascade_k.is_some_and(|ck| t < ck)))
                }
                Some(&IfInnerOwner::ExpectDo {
                    bar_kind: ControlBarKind::Optional,
                    tentative: Some((t, _)),
                    comma_sealed,
                    ..
                }) => {
                    !is_bar
                        && (comma_sealed.is_some() || sealed_cascade_k.is_some_and(|ck| t < ck))
                }
                _ => false,
            };
            if should_finalize_inner {
                let popping_idx = self.stack.len() - 1;
                let unsat_u = self.unsat_indices.last().map(|&(u, _)| u);
                if let Some(u) = unsat_u {
                    if popping_idx == u + 1 {
                        self.record_truncated_child(u, popping_idx, k);
                    }
                    let relied_on_u = match self.stack[popping_idx] {
                        IfInnerOwner::ExpectDo {
                            bar_kind: ControlBarKind::Require,
                            ..
                        } => !is_bar && self.non_bar_indices.last().is_some_and(|&(nb, _)| nb <= u),
                        IfInnerOwner::ExpectDo {
                            bar_kind: ControlBarKind::Disallow,
                            ..
                        } => is_bar && self.bar_indices.last().is_some_and(|&(bi, _)| bi <= u),
                        _ => false,
                    };
                    if relied_on_u {
                        self.record_mutate_at(u, k);
                        if u == 0 {
                            self.ever_stack0_special = true;
                        }
                    }
                } else {
                    let relied_on_0 = match self.stack[popping_idx] {
                        IfInnerOwner::ExpectDo {
                            bar_kind: ControlBarKind::Require,
                            ..
                        } => !is_bar && self.non_bar_indices.last().is_some_and(|&(nb, _)| nb == 0),
                        IfInnerOwner::ExpectDo {
                            bar_kind: ControlBarKind::Disallow,
                            ..
                        } => is_bar && self.bar_indices.last().is_some_and(|&(bi, _)| bi == 0),
                        _ => false,
                    };
                    if relied_on_0 {
                        self.ever_stack0_special = true;
                    }
                }
                if let Some(IfInnerOwner::ExpectDo {
                    min_expr_start,
                    bar_kind,
                    tentative: Some((t, cnt)),
                    comma_sealed,
                    push_k,
                    ever_special,
                    ..
                }) = self.pop_frame()
                {
                    let popped_idx = self.stack.len();
                    let was_sealed_pop = !is_bar
                        && (comma_sealed.is_some()
                            || sealed_cascade_k.is_some_and(|ck| t < ck))
                        && bar_kind != ControlBarKind::Require;
                    if let Some((_, _, ck)) = comma_sealed {
                        if was_sealed_pop {
                            sealed_cascade_k = Some(sealed_cascade_k.map_or(ck, |p| p.max(ck)));
                        }
                    }
                    if bar_kind == ControlBarKind::Disallow && is_bar {
                        self.record_bar_finalize(k);
                    }
                    if bar_kind == ControlBarKind::Require
                        && !is_bar
                        && !can_be_arms
                        && cnt == 1
                        && !ever_special
                        && self.handle_before_with_stack.is_empty()
                    {
                        if let Some(s) = min_expr_start {
                            let isolated_req = (!saw_unmatched_with
                                || self.last_unmatched_with_k.is_none_or(|wk| wk < push_k))
                                && self
                                    .non_bar_indices
                                    .last()
                                    .and_then(|&(_, fk)| fk)
                                    .is_none_or(|fk| fk < push_k)
                                && self
                                    .max_bar_event_below(popped_idx)
                                    .is_none_or(|mk| mk < push_k);
                            if isolated_req {
                                self.truncated_req_ranges.push((s, t, k));
                            }
                        }
                    }
                    if bar_kind == ControlBarKind::Require && !is_bar {
                        self.record_nb_finalize(k);
                    }
                    if let Some(s) = min_expr_start {
                        if self.handle_before_with_stack.is_empty()
                            && self
                                .inplace_tentative_indices
                                .range(..popped_idx)
                                .next()
                                .is_none()
                        {
                            if bar_kind == ControlBarKind::Require && !can_be_arms {
                                self.popped_require.push((s, t));
                            } else if bar_kind == ControlBarKind::Disallow {
                                if was_sealed_pop {
                                    self.popped_disallow_sealed.push((s, t));
                                } else {
                                    self.popped_disallow.push((s, t));
                                }
                            } else if bar_kind == ControlBarKind::Optional {
                                if was_sealed_pop {
                                    self.popped_optional_sealed.push((s, t));
                                } else {
                                    self.popped_optional.push((s, t));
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
                if comma_sealed.is_some() || sealed_cascade_k.is_some_and(|ck| t < ck) {
                    return Some(t);
                }
            }
        }

        if self.stack.len() > 1 {
            match self.stack.last().copied() {
                Some(
                    top_owner @ IfInnerOwner::ExpectDo {
                        min_expr_start,
                        bar_kind,
                        tentative: None,
                        ..
                    },
                ) => {
                    let top_idx = self.stack.len() - 1;
                    let push_k = self.unsat_indices.last().map_or(0, |&(_, pk)| pk);
                    self.invalidate_popped(is_bar, can_be_arms, push_k);
                    let rejected = (bar_kind == ControlBarKind::Disallow && is_bar)
                        || (bar_kind == ControlBarKind::Require
                            && min_expr_start.is_some()
                            && !can_be_arms);
                    if !rejected {
                        self.pop_frame();
                        self.record_definite_close(
                            top_owner,
                            k,
                            can_be_arms,
                            saw_unmatched_with,
                            true,
                        );
                    } else if bar_kind == ControlBarKind::Require && min_expr_start.is_some() {
                        let mut set_fna = false;
                        if let Some(IfInnerOwner::ExpectDo {
                            ref mut first_non_arm,
                            ..
                        }) = self.stack.last_mut()
                        {
                            if first_non_arm.is_none() {
                                *first_non_arm = Some(k);
                                set_fna = true;
                            }
                        }
                        if set_fna {
                            self.record_mutate_at(top_idx, k);
                            self.record_bar_event_at(top_idx, k);
                        }
                    }
                }
                Some(
                    top_owner @ IfInnerOwner::ExpectDo {
                        tentative: Some(_),
                        ..
                    },
                ) => {
                    self.resolve_tentative_top(
                        top_owner,
                        k,
                        is_bar,
                        can_be_arms,
                        saw_unmatched_with,
                    );
                }
                Some(IfInnerOwner::HandleBeforeWith(_) | IfInnerOwner::BindBeforeEq(_)) => {
                    let push_k = self.unsat_indices.last().map_or(0, |&(_, pk)| pk);
                    self.invalidate_popped(is_bar, can_be_arms, push_k);
                }
                None => {}
            }
            return None;
        }

        self.invalidate_popped(is_bar, can_be_arms, 0);
        let IfInnerOwner::ExpectDo {
            min_expr_start,
            bar_kind,
            tentative,
            ..
        } = self.stack[0]
        else {
            unreachable!();
        };
        if bar_kind == ControlBarKind::Require {
            if let Some((_, cnt)) = tentative {
                let accepts = is_bar || can_be_arms;
                if !accepts {
                    return None;
                }
                if cnt > 1 {
                    if let Some(closed_owner) = self.pop_absorbed_at(0) {
                        self.record_definite_close(
                            closed_owner,
                            k,
                            accepts,
                            saw_unmatched_with,
                            false,
                        );
                    }
                    if let IfInnerOwner::ExpectDo {
                        tentative: ref mut st_t,
                        ..
                    } = self.stack[0]
                    {
                        *st_t = Some((k, cnt - 1));
                    }
                    self.record_mutate_at(0, k);
                    return None;
                }
            } else if min_expr_start.is_some() && !can_be_arms {
                let mut set_fna = false;
                if let IfInnerOwner::ExpectDo {
                    ref mut first_non_arm,
                    ..
                } = self.stack[0]
                {
                    if first_non_arm.is_none() {
                        *first_non_arm = Some(k);
                        set_fna = true;
                    }
                    self.ever_stack0_special = true;
                }
                if set_fna {
                    self.record_mutate_at(0, k);
                }
                return None;
            }
        } else if bar_kind == ControlBarKind::Disallow {
            if is_bar {
                return None;
            }
            if let Some((_, cnt)) = tentative {
                if cnt > 1 {
                    if let Some(closed_owner) = self.pop_absorbed_at(0) {
                        self.record_definite_close(
                            closed_owner,
                            k,
                            false,
                            saw_unmatched_with,
                            false,
                        );
                    }
                    if let IfInnerOwner::ExpectDo {
                        tentative: ref mut st_t,
                        ..
                    } = self.stack[0]
                    {
                        *st_t = Some((k, cnt - 1));
                    }
                    if !self.comma_sealed_indices.contains(&0) {
                        self.tentative_unsealed_disallow_max.set(0, k + 1);
                    }
                    self.record_mutate_at(0, k);
                    return None;
                }
            }
        } else if let Some((_, cnt)) = tentative {
            if cnt > 1 {
                if let Some(closed_owner) = self.pop_absorbed_at(0) {
                    self.record_definite_close(
                        closed_owner,
                        k,
                        is_bar || can_be_arms,
                        saw_unmatched_with,
                        false,
                    );
                }
                if let IfInnerOwner::ExpectDo {
                    tentative: ref mut st_t,
                    ..
                } = self.stack[0]
                {
                    *st_t = Some((k, cnt - 1));
                }
                self.record_mutate_at(0, k);
                return None;
            }
        }
        Some(k)
    }

    /// Processes `cond` immediately followed by a `|`-led block at `k + 1`,
    /// returning the next scan index `k`.
    fn on_cond_bar(&mut self, k: usize) -> usize {
        if matches!(
            self.stack.last(),
            Some(IfInnerOwner::ExpectDo {
                min_expr_start: Some(_),
                bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                tentative: None,
                ..
            })
        ) {
            self.mark_top_tentative(k + 1, 1);
            return k + 2;
        }
        if matches!(
            self.stack.last(),
            Some(IfInnerOwner::ExpectDo {
                tentative: Some(_),
                ..
            })
        ) {
            if let Some(&(a, _)) = self.unsat_indices.last() {
                if matches!(
                    self.stack[a],
                    IfInnerOwner::ExpectDo {
                        min_expr_start: Some(_),
                        bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                        tentative: None,
                        ..
                    }
                ) {
                    self.record_truncated_child(a, a + 1, k + 1);
                    self.mark_tentative_at(a, k + 1, 1, true);
                    self.record_bar_event_at(a, k + 1);
                    return k + 2;
                }
            }
            if matches!(
                self.stack.last(),
                Some(IfInnerOwner::ExpectDo {
                    min_expr_start: Some(_),
                    bar_kind: ControlBarKind::Require | ControlBarKind::Optional,
                    tentative: Some(_),
                    ..
                })
            ) {
                return k + 2;
            }
        }
        if matches!(
            self.stack.last(),
            Some(IfInnerOwner::ExpectDo {
                min_expr_start: None,
                bar_kind: ControlBarKind::Require,
                tentative: None,
                ..
            })
        ) {
            return k + 1;
        }
        self.push_unsat(IfInnerOwner::expect(None, ControlBarKind::Require, k), k);
        k + 1
    }

    /// Processes an eligible `grammar [Name] do ... end` body block at `gb`.
    fn on_grammar_block(&mut self, gb: usize) {
        if matches!(
            self.stack.last(),
            Some(IfInnerOwner::ExpectDo {
                min_expr_start: Some(_),
                bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                tentative: None,
                ..
            })
        ) {
            self.mark_top_tentative(gb, 1);
        } else if matches!(
            self.stack.last(),
            Some(IfInnerOwner::ExpectDo {
                tentative: Some(_),
                ..
            })
        ) {
            if let Some(&(a, _)) = self.unsat_indices.last() {
                if matches!(
                    self.stack[a],
                    IfInnerOwner::ExpectDo {
                        min_expr_start: Some(_),
                        bar_kind: ControlBarKind::Disallow | ControlBarKind::Optional,
                        tentative: None,
                        ..
                    }
                ) {
                    self.record_truncated_child(a, a + 1, gb);
                    if a == 0 {
                        self.ever_stack0_special = true;
                    }
                    self.mark_tentative_at(a, gb, 1, true);
                    if Self::is_bar_owner(&self.stack[a]) {
                        self.record_bar_event_at(a, gb);
                    }
                }
            }
        }
    }
}

#[inline]
fn owner_tok_jump_bits<V: OwnerTokenView>(view: &V, idx: usize) -> u8 {
    // bit 0: interesting, bit 1: non-comma, bit 2: non-comma-or-eq,
    // bit 3: normal-skip-eq, bit 4: normal-skip-comma-eq, bit 5: bind-eq scan
    const ALL: u8 = 0b011111;
    const BIND_EQ: u8 = 0b100000;
    if view.is_block(idx) || view.is_stmt_break(idx) || view.is_semi(idx) {
        return ALL | BIND_EQ;
    }
    if let Some(op) = view.op_str(idx) {
        return match op {
            "," => 0b01001 | BIND_EQ,
            "=" => 0b00011 | BIND_EQ,
            "->" => 0b00111 | BIND_EQ,
            "::" | "|>" | "|?>" => BIND_EQ,
            _ => 0,
        };
    }
    if let Some(s) = view.iden_str(idx) {
        return match s {
            "if-let" | "when-match" | "if" => ALL | BIND_EQ,
            "handle" | "restart" | "with" | "match" | "when-pipe" | "some-pipe" | "handler"
            | "on-effect" | "on-raise" | "on-warn" | "on-restart" | "module" => ALL,
            "cond" if view.is_block(idx + 1) => ALL,
            "grammar" if view.is_block(idx + 1) || view.is_block(idx + 2) => ALL,
            "actions" if view.iden_str(idx + 2) == Some("for") => ALL,
            "trait" | "impl" if view.has_trait_impl_owners() => ALL,
            "else" | "where" => 0b00111 | BIND_EQ,
            _ => 0,
        };
    }
    0
}

fn ensure_owner_jumps_range<'a, V: OwnerTokenView>(
    cache: &'a mut super::OwnerBlockCache,
    view: &V,
    slice_id: u64,
    start: usize,
    end: usize,
) -> &'a super::OwnerJumpTable {
    let needs_build = cache
        .jumps
        .get(&slice_id)
        .is_none_or(|t| !t.covers(start, end));
    if needs_build {
        let base = match cache.jumps.get(&slice_id) {
            Some(t) if start < t.base => 0,
            Some(t) => t.base,
            None => start,
        };
        let build_len = view.len().max(end);
        let span_len = build_len.saturating_sub(base);
        let mut next_interesting = vec![build_len; span_len + 1];
        let mut next_non_comma = vec![build_len; span_len + 1];
        let mut next_non_comma_or_eq = vec![build_len; span_len + 1];
        let mut next_normal_skip_eq = vec![build_len; span_len + 1];
        let mut next_normal_skip_comma_eq = vec![build_len; span_len + 1];
        let mut next_stmt_split = vec![build_len; span_len + 1];
        let mut next_handle_or_restart = vec![build_len; span_len + 1];
        let mut next_semi = vec![build_len; span_len + 1];
        let mut next_bind_eq = vec![build_len; span_len + 1];
        let mut cur_int = build_len;
        let mut cur_nc = build_len;
        let mut cur_nce = build_len;
        let mut cur_nse = build_len;
        let mut cur_nsce = build_len;
        let mut cur_ss = build_len;
        let mut cur_hr = build_len;
        let mut cur_semi = build_len;
        let mut cur_beq = build_len;
        let mut last_with: Option<usize> = None;
        let mut last_eq: Option<usize> = None;
        for idx in (base..build_len).rev() {
            let bits = owner_tok_jump_bits(view, idx);
            if (bits & 1) != 0 {
                cur_int = idx;
                let iden = view.iden_str(idx);
                if last_with.is_none() && iden == Some("with") {
                    last_with = Some(idx);
                }
                if last_eq.is_none() && view.op_str(idx) == Some("=") {
                    last_eq = Some(idx);
                }
                if matches!(iden, Some("handle" | "restart")) {
                    cur_hr = idx;
                }
                if view.is_semi(idx) {
                    cur_semi = idx;
                    cur_ss = idx;
                } else if view.is_stmt_break(idx) {
                    cur_ss = idx;
                } else if matches!(iden, Some("else" | "handle" | "restart")) {
                    let prev_is_dot = idx > 0 && view.op_str(idx - 1) == Some(".");
                    let next_is_field_op = idx + 1 < build_len
                        && matches!(view.op_str(idx + 1), Some("=" | "::"));
                    if !prev_is_dot && !next_is_field_op {
                        cur_ss = idx;
                    }
                }
            }
            if (bits & 2) != 0 {
                cur_nc = idx;
            }
            if (bits & 4) != 0 {
                cur_nce = idx;
            }
            if (bits & 8) != 0 {
                cur_nse = idx;
            }
            if (bits & 16) != 0 {
                cur_nsce = idx;
            }
            if (bits & 32) != 0 {
                cur_beq = idx;
            }
            let rel = idx - base;
            next_interesting[rel] = cur_int;
            next_non_comma[rel] = cur_nc;
            next_non_comma_or_eq[rel] = cur_nce;
            next_normal_skip_eq[rel] = cur_nse;
            next_normal_skip_comma_eq[rel] = cur_nsce;
            next_stmt_split[rel] = cur_ss;
            next_handle_or_restart[rel] = cur_hr;
            next_semi[rel] = cur_semi;
            next_bind_eq[rel] = cur_beq;
        }
        cache.jumps.insert(
            slice_id,
            super::OwnerJumpTable {
                base,
                len: build_len,
                next_interesting,
                next_non_comma,
                next_non_comma_or_eq,
                next_normal_skip_eq,
                next_normal_skip_comma_eq,
                next_stmt_split,
                next_handle_or_restart,
                next_semi,
                next_bind_eq,
                last_with,
                last_eq,
                exposed_splits_built: false,
                prefix_split_count: Vec::new(),
                next_exposed_split: Vec::new(),
                match_with: Vec::new(),
                handle_depth_at: Vec::new(),
                handles_by_depth: Vec::new(),
                innermost_open_handle: Vec::new(),
            },
        );
    }
    cache.jumps.get(&slice_id).unwrap()
}

#[inline]
fn ensure_owner_jumps<'a, V: OwnerTokenView>(
    cache: &'a mut super::OwnerBlockCache,
    view: &V,
    slice_id: u64,
    end: usize,
) -> &'a super::OwnerJumpTable {
    ensure_owner_jumps_range(cache, view, slice_id, 0, end)
}

#[inline]
fn next_owner_jump_idx(
    jumps: &super::OwnerJumpTable,
    st: &OwnerBlockState,
    stop_mode: OwnerStopMode,
    k: usize,
    end: usize,
) -> usize {
    let top_unsat = st
        .unsat_indices
        .last()
        .is_some_and(|&(u, _)| u + 1 == st.stack.len());
    let req_top_comma_noop = match st.stack.last() {
        Some(&IfInnerOwner::ExpectDo {
            bar_kind: ControlBarKind::Require,
            tentative: Some((_, top_cnt)),
            push_k: top_push_k,
            ..
        }) => {
            let unsat_top = st.unsat_indices.last().map(|&(u, _)| u);
            match st.tentative_non_bar_indices.iter().next_back().copied() {
                None => true,
                Some(idx) if unsat_top.is_some_and(|u| idx <= u) => true,
                Some(idx) => matches!(
                    st.stack[idx],
                    IfInnerOwner::ExpectDo {
                        comma_sealed: Some((sd, sc, pk)),
                        last_mutate_k,
                        ..
                    } if (sd, sc) <= (st.stack.len() - 1, top_cnt)
                        && top_push_k < pk
                        && last_mutate_k.is_none_or(|mk| mk <= pk)
                        && idx
                            .checked_sub(1)
                            .and_then(|p| st.max_ancestor_mutate_k(p))
                            .is_none_or(|mk| mk < pk)
                ),
            }
        }
        _ => false,
    };
    let skip_comma =
        st.tentative_non_bar_indices.is_empty() || top_unsat || req_top_comma_noop;
    let skip_eq = !matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq(_)));
    let is_normal = stop_mode == OwnerStopMode::Normal;
    let raw = match (is_normal, skip_comma, skip_eq) {
        (true, true, true) => jumps.next_normal_skip_comma_eq_at(k),
        (true, false, true) => jumps.next_normal_skip_eq_at(k),
        (false, true, true) => jumps.next_non_comma_or_eq_at(k),
        (_, true, false) => jumps.next_non_comma_at(k),
        (_, false, _) => jumps.next_interesting_at(k),
    };
    raw.min(end)
}

#[inline]
fn is_plain_stmt_split<V: OwnerTokenView>(view: &V, idx: usize, len: usize) -> bool {
    if view.is_semi(idx) || view.is_stmt_break(idx) {
        return true;
    }
    let prev_is_dot = idx > 0 && view.op_str(idx - 1) == Some(".");
    let next_is_field_op = idx + 1 < len && matches!(view.op_str(idx + 1), Some("=" | "::"));
    !prev_is_dot && !next_is_field_op && view.iden_str(idx) == Some("else")
}

/// Computes O(N) balanced `handle ... with` skip tables once per `slice_id`
/// so `enqueue_cond_stmts` skips arbitrarily many balanced `handle ... with`
/// spans and `.else` tokens in O(1)/O(log N) per split.
fn ensure_exposed_stmt_splits<V: OwnerTokenView>(
    view: &mut V,
    slice_id: u64,
    owner_cache: &mut super::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) {
    let len = view.len();
    if owner_cache
        .jumps
        .get(&slice_id)
        .is_some_and(|j| j.exposed_splits_built && j.base == 0 && j.len >= len)
    {
        return;
    }
    let _ = ensure_owner_jumps(owner_cache, view, slice_id, len);
    let mut match_with = vec![usize::MAX; len + 1];
    let mut is_matched_with = vec![false; len + 1];
    let mut innermost_open_handle = vec![usize::MAX; len + 1];
    let mut handle_stack: Vec<usize> = Vec::new();
    let mut k = 0usize;
    let mut filled = 0usize;
    while k < len {
        let next_k = owner_cache
            .jumps
            .get(&slice_id)
            .map_or(k, |j| j.next_non_comma_at(k).min(len));
        let cur_top = handle_stack.last().copied().unwrap_or(usize::MAX);
        while filled <= next_k {
            innermost_open_handle[filled] = cur_top;
            filled += 1;
        }
        if next_k >= len {
            break;
        }
        k = next_k;
        if view.is_semi(k) {
            handle_stack.clear();
            k += 1;
            continue;
        }
        let prev_is_dot = k > 0 && view.op_str(k - 1) == Some(".");
        let next_is_field_op = k + 1 < len && matches!(view.op_str(k + 1), Some("=" | "::"));
        if !prev_is_dot && !next_is_field_op {
            match view.iden_str(k) {
                Some("grammar") => {
                    if let Some(gb) =
                        grammar_header_block_idx_view(view, k, len, slice_id, Some(grammar_cache))
                    {
                        k = gb + 1;
                        continue;
                    }
                }
                Some("handle" | "restart") => {
                    handle_stack.push(k);
                }
                Some("with") => {
                    if let Some(h) = handle_stack.pop() {
                        match_with[h] = k;
                        is_matched_with[k] = true;
                    }
                }
                _ => {}
            }
        }
        k += 1;
    }
    let cur_top = handle_stack.last().copied().unwrap_or(usize::MAX);
    while filled <= len {
        innermost_open_handle[filled] = cur_top;
        filled += 1;
    }

    let mut next_exposed_split = vec![len; len + 1];
    for idx in (0..len).rev() {
        if is_plain_stmt_split(view, idx, len) {
            next_exposed_split[idx] = idx;
        } else if match_with[idx] != usize::MAX {
            next_exposed_split[idx] = next_exposed_split[match_with[idx] + 1];
        } else {
            next_exposed_split[idx] = next_exposed_split[idx + 1];
        }
    }

    let mut handles_by_depth: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut handle_depth_at = vec![0usize; len + 1];
    let mut prefix_split_count = vec![0usize; len + 1];
    let mut open_handles: Vec<usize> = Vec::new();
    for p in 0..=len {
        if p > 0 && match_with[p - 1] != usize::MAX {
            let h = p - 1;
            let cur_depth = open_handles.len();
            if handles_by_depth.len() == cur_depth {
                handles_by_depth.push(Vec::new());
            }
            handles_by_depth[cur_depth].push((h, match_with[h]));
            prefix_split_count[h] = if let Some(&parent_h) = open_handles.last() {
                prefix_split_count[parent_h]
                    + usize::from(next_exposed_split[parent_h + 1] < h)
            } else {
                0
            };
            open_handles.push(h);
        }
        handle_depth_at[p] = open_handles.len();
        if is_matched_with[p] {
            open_handles.pop();
        }
    }

    let jt = owner_cache.jumps.get_mut(&slice_id).unwrap();
    jt.exposed_splits_built = true;
    jt.prefix_split_count = prefix_split_count;
    jt.next_exposed_split = next_exposed_split;
    jt.match_with = match_with;
    jt.handle_depth_at = handle_depth_at;
    jt.handles_by_depth = handles_by_depth;
    jt.innermost_open_handle = innermost_open_handle;
}

#[inline]
fn enclosing_handle_at_depth(
    jumps: &super::OwnerJumpTable,
    depth: usize,
    pos: usize,
) -> Option<(usize, usize)> {
    let level = jumps.handles_by_depth.get(depth)?;
    let idx = level.partition_point(|&(h, _)| h < pos);
    let &(h, w) = level.get(idx.checked_sub(1)?)?;
    (w >= pos).then_some((h, w))
}

fn next_exposed_split_in(jumps: &super::OwnerJumpTable, k: usize, end: usize) -> usize {
    if k >= end {
        return end;
    }
    let exp = jumps.next_exposed_split[k];
    if exp < end {
        return exp;
    }
    let end_depth = jumps.handle_depth_at[end];
    if end_depth == 0 {
        return end;
    }
    let mut lo = 0usize;
    let mut hi = end_depth;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let h_mid = enclosing_handle_at_depth(jumps, mid, end).map_or(0, |(h, _)| h);
        if h_mid >= k {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo >= end_depth {
        return end;
    }
    let d_first = lo;
    let (h_first, _) = enclosing_handle_at_depth(jumps, d_first, end).unwrap();
    let (h_last, _) = enclosing_handle_at_depth(jumps, end_depth - 1, end).unwrap();
    let base_cnt = jumps.prefix_split_count[h_first];
    if jumps.prefix_split_count[h_last] > base_cnt {
        let mut blo = d_first + 1;
        let mut bhi = end_depth - 1;
        while blo < bhi {
            let mid = blo + (bhi - blo) / 2;
            let (h_mid, _) = enclosing_handle_at_depth(jumps, mid, end).unwrap();
            if jumps.prefix_split_count[h_mid] > base_cnt {
                bhi = mid;
            } else {
                blo = mid + 1;
            }
        }
        let (h_owner, _) = enclosing_handle_at_depth(jumps, blo - 1, end).unwrap();
        return jumps.next_exposed_split[h_owner + 1];
    }
    let tail = jumps.next_exposed_split[h_last + 1];
    if tail < end {
        tail
    } else {
        end
    }
}

#[inline]
fn grammar_header_block_idx_view<V: OwnerTokenView>(
    view: &mut V,
    start: usize,
    end: usize,
    slice_id: u64,
    grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> Option<usize> {
    let after_kw = start + 1;
    let blk_idx = if after_kw < end && view.is_block(after_kw) {
        after_kw
    } else if after_kw + 1 < end && view.is_label_or_iden(after_kw) && view.is_block(after_kw + 1)
    {
        after_kw + 1
    } else {
        return None;
    };
    let eligible = if let Some(cache) = grammar_cache {
        *cache
            .entry((slice_id, blk_idx))
            .or_insert_with(|| view.block_is_eligible_grammar(blk_idx))
    } else {
        view.block_is_eligible_grammar(blk_idx)
    };
    eligible.then_some(blk_idx)
}

#[inline]
fn handle_with_end_reinterpreted<V: OwnerTokenView>(
    view: &mut V,
    after_with: usize,
    end: usize,
    slice_id: u64,
    grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> bool {
    let field_op = after_with < end && matches!(view.op_str(after_with), Some("=" | "::"));
    if field_op {
        return true;
    }
    after_with >= 2
        && after_with < end
        && view.iden_str(after_with - 2) == Some("grammar")
        && !(after_with >= 3 && view.op_str(after_with - 3) == Some("."))
        && view.is_block(after_with)
        && grammar_header_block_idx_view(view, after_with - 2, end, slice_id, grammar_cache)
            == Some(after_with)
}

fn commit_cond_bind_stop_stack(
    cache: &mut super::OwnerBlockCache,
    query: OwnerBlockQuery,
    st: &OwnerBlockState,
    tag: u8,
) {
    let mut max_mutate_below = st.stack[0].last_mutate_k();
    for (idx, frame) in st.stack.iter().enumerate().skip(1) {
        if let IfInnerOwner::ExpectDo {
            min_expr_start: Some(s),
            bar_kind: ControlBarKind::Disallow,
            tentative: Some((t, _)),
            push_k,
            ..
        } = *frame
        {
            if max_mutate_below.is_none_or(|mk| mk < push_k)
                && st.inplace_tentative_indices.range(..idx).next().is_none()
            {
                cache
                    .full
                    .insert((query.slice_id, query.end, s, tag), Some(t));
            }
        }
        max_mutate_below = max_mutate_below.max(frame.last_mutate_k());
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OwnerEofBreak {
    None,
    AtWith,
    Unclosed,
}

fn commit_owner_block_hit(
    cache: &mut super::OwnerBlockCache,
    query: OwnerBlockQuery,
    st: &OwnerBlockState,
    found: usize,
    is_definite: bool,
) {
    let tag = query.opts.cache_tag();
    cache
        .full
        .insert((query.slice_id, query.end, query.start, tag), Some(found));
    if query.opts.stop_mode != OwnerStopMode::Normal {
        let def_tag = query.opts.definite_tag();
        if is_definite {
            cache
                .definite
                .insert((query.slice_id, query.start, def_tag), found);
        }
        for &(s, bk, needs_expr, blk, was_non_tentative) in &st.definite_closed {
            if needs_expr
                && bk == ControlBarKind::Disallow
                && (was_non_tentative || !st.saw_cond_bind_stop)
            {
                cache.definite.insert((query.slice_id, s, def_tag), blk);
            }
        }
        return;
    }
    let cb_prev = query.opts.check_cond_bind_prev;
    if is_definite {
        cache.definite.insert(
            (query.slice_id, query.start, query.opts.definite_tag()),
            found,
        );
    }
    for &(s, bk, needs_expr, blk, _) in &st.definite_closed {
        cache.definite.insert(
            (
                query.slice_id,
                s,
                OwnerBlockOpts::normal(bk, needs_expr)
                    .with_check_cond_bind_prev(cb_prev)
                    .definite_tag(),
            ),
            blk,
        );
    }
    for &(end_k, s, bk, blk) in &st.truncated_tentative {
        cache.full.insert(
            (
                query.slice_id,
                end_k,
                s,
                OwnerBlockOpts::normal(bk, true)
                    .with_check_cond_bind_prev(cb_prev)
                    .cache_tag(),
            ),
            Some(blk),
        );
    }
    let req_tag = OwnerBlockOpts::normal(ControlBarKind::Require, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    for &(s, t, end_k) in &st.truncated_req_ranges {
        cache
            .tentative_req_range
            .entry((query.slice_id, s, req_tag))
            .and_modify(|e| {
                if e.0 == t && end_k > e.1 {
                    e.1 = end_k;
                }
            })
            .or_insert((t, end_k));
    }
    let dis_tag = OwnerBlockOpts::normal(ControlBarKind::Disallow, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    let opt_tag = OwnerBlockOpts::normal(ControlBarKind::Optional, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    for &(s, t) in &st.popped_disallow_sealed {
        cache
            .full
            .insert((query.slice_id, query.end, s, dis_tag), Some(t));
    }
    for &(s, t) in &st.popped_optional_sealed {
        cache
            .full
            .insert((query.slice_id, query.end, s, opt_tag), Some(t));
    }
}

fn commit_owner_block_eof(
    cache: &mut super::OwnerBlockCache,
    query: OwnerBlockQuery,
    st: &OwnerBlockState,
    result: Option<usize>,
    saw_unmatched_with: bool,
    eof_break: OwnerEofBreak,
) {
    let tag = query.opts.cache_tag();
    cache
        .full
        .insert((query.slice_id, query.end, query.start, tag), result);
    if eof_break == OwnerEofBreak::Unclosed {
        let cb_prev = query.opts.check_cond_bind_prev;
        for &(s, bk, needs_expr, blk, _) in &st.definite_closed {
            cache.definite.insert(
                (
                    query.slice_id,
                    s,
                    OwnerBlockOpts::normal(bk, needs_expr)
                        .with_check_cond_bind_prev(cb_prev)
                        .definite_tag(),
                ),
                blk,
            );
        }
        return;
    }
    let broke_at_with = eof_break == OwnerEofBreak::AtWith;
    if query.opts.stop_mode != OwnerStopMode::Normal {
        let def_tag = query.opts.definite_tag();
        for &(s, bk, needs_expr, blk, was_non_tentative) in &st.definite_closed {
            if needs_expr
                && bk == ControlBarKind::Disallow
                && (was_non_tentative || !st.saw_cond_bind_stop)
            {
                cache.definite.insert((query.slice_id, s, def_tag), blk);
            }
        }
        let mut max_mutate_below = st.stack[0].last_mutate_k();
        for frame in &st.stack[1..] {
            if let IfInnerOwner::ExpectDo {
                min_expr_start: Some(s),
                bar_kind: ControlBarKind::Disallow,
                tentative: None,
                push_k,
                ..
            } = *frame
            {
                if max_mutate_below.is_none_or(|mk| mk < push_k) {
                    cache.full.insert((query.slice_id, query.end, s, tag), None);
                }
            }
            max_mutate_below = max_mutate_below.max(frame.last_mutate_k());
        }
        return;
    }
    let cb_prev = query.opts.check_cond_bind_prev;
    for &(s, bk, needs_expr, blk, _) in &st.definite_closed {
        cache.definite.insert(
            (
                query.slice_id,
                s,
                OwnerBlockOpts::normal(bk, needs_expr)
                    .with_check_cond_bind_prev(cb_prev)
                    .definite_tag(),
            ),
            blk,
        );
    }
    for &(end_k, s, bk, blk) in &st.truncated_tentative {
        cache.full.insert(
            (
                query.slice_id,
                end_k,
                s,
                OwnerBlockOpts::normal(bk, true)
                    .with_check_cond_bind_prev(cb_prev)
                    .cache_tag(),
            ),
            Some(blk),
        );
    }
    let req_tag = OwnerBlockOpts::normal(ControlBarKind::Require, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    for &(s, t, end_k) in &st.truncated_req_ranges {
        cache
            .tentative_req_range
            .entry((query.slice_id, s, req_tag))
            .and_modify(|e| {
                if e.0 == t && end_k > e.1 {
                    e.1 = end_k;
                }
            })
            .or_insert((t, end_k));
    }
    let dis_tag = OwnerBlockOpts::normal(ControlBarKind::Disallow, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    let opt_tag = OwnerBlockOpts::normal(ControlBarKind::Optional, true)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    for &(s, t) in &st.popped_disallow_sealed {
        cache
            .full
            .insert((query.slice_id, query.end, s, dis_tag), Some(t));
    }
    for &(s, t) in &st.popped_optional_sealed {
        cache
            .full
            .insert((query.slice_id, query.end, s, opt_tag), Some(t));
    }
    if !saw_unmatched_with || broke_at_with {
        for &(s, t) in &st.popped_require {
            cache
                .full
                .insert((query.slice_id, query.end, s, req_tag), Some(t));
        }
    }
    if !broke_at_with {
        for &(s, t) in &st.popped_disallow {
            cache
                .full
                .insert((query.slice_id, query.end, s, dis_tag), Some(t));
        }
        for &(s, t) in &st.popped_optional {
            cache
                .full
                .insert((query.slice_id, query.end, s, opt_tag), Some(t));
        }
    }
    let dis_no_expr_tag = OwnerBlockOpts::normal(ControlBarKind::Disallow, false)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    let req_no_expr_tag = OwnerBlockOpts::normal(ControlBarKind::Require, false)
        .with_check_cond_bind_prev(cb_prev)
        .cache_tag();
    let mut max_nb_finalize_k = match st.stack[0] {
        IfInnerOwner::ExpectDo {
            last_nb_finalize_k, ..
        } => last_nb_finalize_k,
        _ => None,
    };
    let mut max_mutate_below = st.stack[0].last_mutate_k();
    for frame in &st.stack[1..] {
        let isolated = match *frame {
            IfInnerOwner::ExpectDo { push_k, .. } => max_mutate_below.is_none_or(|mk| mk < push_k),
            _ => false,
        };
        if isolated {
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
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, req_tag), Some(t));
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Disallow,
                    tentative: Some((t, _)),
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, dis_tag), Some(t));
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Optional,
                    tentative: Some((t, _)),
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, opt_tag), Some(t));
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
                        .insert((query.slice_id, query.end, s, req_tag), first_non_arm);
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Disallow,
                    tentative: None,
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, dis_tag), None);
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: Some(s),
                    bar_kind: ControlBarKind::Optional,
                    tentative: None,
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, opt_tag), None);
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: None,
                    no_expr_start: Some(s),
                    bar_kind: ControlBarKind::Disallow,
                    tentative: None,
                    ..
                } if !broke_at_with => {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, dis_no_expr_tag), None);
                }
                IfInnerOwner::ExpectDo {
                    min_expr_start: None,
                    no_expr_start: Some(s),
                    bar_kind: ControlBarKind::Require,
                    tentative: None,
                    push_k,
                    ..
                } if !max_nb_finalize_k.is_some_and(|fk| fk > push_k)
                    && (!saw_unmatched_with
                        || broke_at_with
                        || st.last_unmatched_with_k.is_none_or(|wk| wk < push_k)) =>
                {
                    cache
                        .full
                        .insert((query.slice_id, query.end, s, req_no_expr_tag), None);
                }
                _ => {}
            }
        }
        if let IfInnerOwner::ExpectDo {
            last_nb_finalize_k: Some(fk),
            ..
        } = *frame
        {
            max_nb_finalize_k = Some(max_nb_finalize_k.map_or(fk, |prev| prev.max(fk)));
        }
        max_mutate_below = max_mutate_below.max(frame.last_mutate_k());
    }
    if !broke_at_with {
        let no_open_handle = st.handle_before_with_stack.is_empty();
        for frame in &st.stack[1..] {
            match *frame {
                IfInnerOwner::HandleBeforeWith(hk) => {
                    let entry = cache
                        .handle_unclosed_len
                        .entry((query.slice_id, hk))
                        .or_insert(0);
                    *entry = (*entry).max(query.end);
                }
                IfInnerOwner::BindBeforeEq(bk) if no_open_handle => {
                    let entry = cache
                        .bind_unclosed_len
                        .entry((query.slice_id, bk))
                        .or_insert(0);
                    *entry = (*entry).max(query.end);
                }
                _ => {}
            }
        }
    }
    if !saw_unmatched_with
        && !broke_at_with
        && st.unsat_indices.is_empty()
        && st.handle_before_with_stack.is_empty()
        && !st.ever_stack0_special
        && !st.lowest_h0_events.is_empty()
    {
        if let IfInnerOwner::ExpectDo {
            bar_kind: bk0,
            tentative: Some((b0, 1)),
            ever_h0_unsafe: false,
            ..
        } = st.stack[0]
        {
            let tag0 = OwnerBlockOpts::normal(bk0, true)
                .with_check_cond_bind_prev(cb_prev)
                .cache_tag();
            let mut cur_end = b0;
            let mut ev_idx = st.lowest_h0_events.len();
            for frame in &st.stack[1..] {
                let IfInnerOwner::ExpectDo {
                    min_expr_start: Some(sj),
                    bar_kind: bkj,
                    tentative: Some((tj, 1)),
                    comma_sealed: None,
                    push_k: pj,
                    ever_h0_unsafe: false,
                    ..
                } = *frame
                else {
                    break;
                };
                if bkj != bk0 || pj >= cur_end || tj >= cur_end {
                    break;
                }
                while ev_idx > 0 && st.lowest_h0_events[ev_idx - 1] >= cur_end {
                    ev_idx -= 1;
                }
                let next_b = if ev_idx > 0 && st.lowest_h0_events[ev_idx - 1] > tj {
                    st.lowest_h0_events[ev_idx - 1]
                } else {
                    tj
                };
                cache
                    .full
                    .insert((query.slice_id, cur_end, sj, tag0), Some(next_b));
                cur_end = next_b;
            }
        }
    }
}

/// Unified strictly O(N) owner-aware block finder parameterized over any
/// `OwnerTokenView`, supporting `Disallow` (`if` / `if-let` / `module` / `actions`),
/// `Require` (`match` / `with` / `handler` / `on-*`), and `Optional`
/// (`when-pipe` / `some-pipe`) owners with O(1) inert-token/comma jump tables
/// and prefix-invariant memoization.
#[inline(never)]
pub(crate) fn find_owner_block_view<V: OwnerTokenView>(
    view: &mut V,
    query: OwnerBlockQuery,
    mut owner_cache: Option<&mut super::OwnerBlockCache>,
    mut grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> Option<usize> {
    let end = query.end.min(view.len());
    let start = query.start;
    if end == 0 || start >= end {
        return None;
    }
    let query = OwnerBlockQuery { end, ..query };
    let opts = query.opts;
    let slice_id = query.slice_id;
    let outer_kind = opts.outer_kind;
    let tag = opts.cache_tag();
    if let Some(cache) = owner_cache.as_deref() {
        if let Some(&found) = cache
            .definite
            .get(&(slice_id, start, opts.definite_tag()))
        {
            if found < end {
                return Some(found);
            }
        }
        if let Some(&cached) = cache.full.get(&(slice_id, end, start, tag)) {
            return cached;
        }
        if outer_kind == ControlBarKind::Require && opts.stop_mode == OwnerStopMode::Normal {
            if let Some(&(t, max_end)) = cache.tentative_req_range.get(&(slice_id, start, tag)) {
                if t < end && end <= max_end {
                    return Some(t);
                }
            }
        }
    }
    if end - start > 32 {
        if let Some(cache) = owner_cache.as_deref_mut() {
            let _ = ensure_owner_jumps_range(cache, view, slice_id, start, end);
        }
    }

    let mut st = OwnerBlockState::new(start, outer_kind, opts.needs_expr);
    let mut saw_unmatched_with = false;
    let mut eof_break = OwnerEofBreak::None;

    let mut k = start;
    while k < end {
        if let Some(jumps) = owner_cache
            .as_deref()
            .and_then(|c| c.jumps.get(&slice_id))
            .filter(|j| j.covers(k, end))
        {
            let next_k = next_owner_jump_idx(jumps, &st, opts.stop_mode, k, end);
            if next_k >= end {
                break;
            }
            k = next_k;
        }

        if view.is_block(k) {
            let is_top_expr_block = match st.stack.last() {
                Some(&IfInnerOwner::ExpectDo { min_expr_start, .. }) => {
                    min_expr_start == Some(k)
                        || (min_expr_start.is_some() && k > start && view.is_block_prefix(k - 1))
                }
                _ => false,
            };
            if is_top_expr_block {
                if st.stack.len() == 1
                    && outer_kind != ControlBarKind::Require
                    && k == start
                    && k + 1 >= end
                {
                    return None;
                }
                k += 1;
                continue;
            }
            let is_bar = view.block_starts_with_bar(k);
            let can_be_arms = is_bar || view.block_can_be_match_arms(k);
            if let Some(found) = st.on_block(is_bar, can_be_arms, k, saw_unmatched_with) {
                if let Some(cache) = owner_cache {
                    commit_owner_block_hit(cache, query, &st, found, found == k);
                }
                return Some(found);
            }
            k += 1;
            continue;
        }

        if let Some(op) = view.op_str(k) {
            match op {
                "," => {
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
                            bar_kind,
                            tentative: Some((t, _)),
                            ..
                        }) = st.pop_frame()
                        {
                            st.mark_special_at(unsat_top.unwrap_or(0));
                            let popped_idx = st.stack.len();
                            if opts.stop_mode == OwnerStopMode::Normal
                                && st.handle_before_with_stack.is_empty()
                                && st
                                    .inplace_tentative_indices
                                    .range(..popped_idx)
                                    .next()
                                    .is_none()
                            {
                                if let Some(cache) = owner_cache.as_deref_mut() {
                                    let bk_tag = OwnerBlockOpts::normal(bar_kind, true)
                                        .with_check_cond_bind_prev(opts.check_cond_bind_prev)
                                        .cache_tag();
                                    cache.full.insert((slice_id, end, s, bk_tag), Some(t));
                                }
                            }
                        }
                    }
                    if st.stack.len() == 1 && outer_kind != ControlBarKind::Require {
                        if let IfInnerOwner::ExpectDo {
                            tentative: Some((t, _)),
                            ..
                        } = st.stack[0]
                        {
                            if let Some(cache) = owner_cache {
                                commit_owner_block_hit(cache, query, &st, t, false);
                            }
                            return Some(t);
                        }
                    } else if let Some(&IfInnerOwner::ExpectDo {
                        bar_kind: ControlBarKind::Require,
                        tentative: Some((_, top_cnt)),
                        ..
                    }) = st.stack.last()
                    {
                        let seal_depth = st.stack.len() - 1;
                        let seal = (seal_depth, top_cnt, k);
                        if let Some(idx) = st.tentative_non_bar_indices.iter().next_back().copied()
                        {
                            if unsat_top.is_none_or(|u| idx > u) {
                                let mut sealed_now = false;
                                if let IfInnerOwner::ExpectDo {
                                    ref mut comma_sealed,
                                    ..
                                } = st.stack[idx]
                                {
                                    *comma_sealed = Some(match *comma_sealed {
                                        Some((pd, pc, pk)) if (pd, pc) < (seal_depth, top_cnt) => {
                                            (pd, pc, pk.max(k))
                                        }
                                        _ => seal,
                                    });
                                    sealed_now = true;
                                }
                                if sealed_now {
                                    st.record_mutate_at(idx, k);
                                    st.comma_sealed_indices.insert(idx);
                                    st.last_comma_seal_k = Some(k);
                                    st.tentative_unsealed_non_bar.remove(&idx);
                                    st.tentative_unsealed_disallow_max.set(idx, 0);
                                    st.mark_special_at(idx);
                                }
                            }
                        }
                    }
                }
                "=" => {
                    if matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq(_))) {
                        let top = st.stack.len() - 1;
                        st.stack[top] =
                            IfInnerOwner::expect(Some(k + 1), ControlBarKind::Disallow, k);
                        st.push_non_bar_idx(top);
                    }
                }
                "->" => {
                    if let OwnerStopMode::CondBind {
                        stop_at_guard_arrow,
                    } = opts.stop_mode
                    {
                        if matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq(_))) {
                            st.pop_frame();
                        } else if stop_at_guard_arrow {
                            let first_stop = !st.saw_cond_bind_stop;
                            st.saw_cond_bind_stop = true;
                            if st.unsat_indices.is_empty() {
                                if let IfInnerOwner::ExpectDo {
                                    tentative: Some((t, _)),
                                    ..
                                } = st.stack[0]
                                {
                                    if let Some(cache) = owner_cache {
                                        cache.full.insert((slice_id, end, start, tag), Some(t));
                                        if first_stop && st.handle_before_with_stack.is_empty() {
                                            commit_cond_bind_stop_stack(
                                                cache, query, &st, tag,
                                            );
                                        }
                                    }
                                    return Some(t);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            k += 1;
            continue;
        }

        let prev_is_dot = k > start && view.op_str(k - 1) == Some(".");
        let next_is_field_op =
            k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
        if !prev_is_dot && !next_is_field_op {
            if let Some(s) = view.iden_str(k) {
                match s {
                    "else" if opts.stop_mode != OwnerStopMode::Normal => {
                        let first_stop = !st.saw_cond_bind_stop;
                        st.saw_cond_bind_stop = true;
                        if st.handle_before_with_stack.is_empty() && st.unsat_indices.is_empty() {
                            if let IfInnerOwner::ExpectDo {
                                tentative: Some((t, _)),
                                ..
                            } = st.stack[0]
                            {
                                if let Some(cache) = owner_cache {
                                    cache.full.insert((slice_id, end, start, tag), Some(t));
                                    if first_stop {
                                        commit_cond_bind_stop_stack(cache, query, &st, tag);
                                    }
                                }
                                return Some(t);
                            }
                        }
                    }
                    "handle" | "restart" => {
                        if let Some(&after_with) = owner_cache
                            .as_deref()
                            .and_then(|c| c.handle_with_end.get(&(slice_id, k)))
                            .filter(|&&e| e <= end)
                        {
                            if !handle_with_end_reinterpreted(
                                view,
                                after_with,
                                end,
                                slice_id,
                                grammar_cache.as_deref_mut(),
                            ) {
                                st.push_unsat(
                                    IfInnerOwner::expect_no_expr(
                                        after_with,
                                        ControlBarKind::Require,
                                        after_with,
                                    ),
                                    k,
                                );
                                k = after_with;
                                continue;
                            }
                        }
                        st.push_unsat(IfInnerOwner::HandleBeforeWith(k), k);
                        if opts.stop_mode == OwnerStopMode::Normal {
                            let unclosed = owner_cache.as_deref().is_some_and(|c| {
                                c.jumps
                                    .get(&slice_id)
                                    .is_some_and(|j| {
                                        j.covers(k, end) && j.last_with.is_none_or(|lw| lw <= k)
                                    })
                                    || c.handle_unclosed_len
                                        .get(&(slice_id, k))
                                        .is_some_and(|&max_l| end <= max_l)
                            });
                            if unclosed {
                                eof_break = OwnerEofBreak::Unclosed;
                                break;
                            }
                        }
                    }
                    "with" => {
                        if let Some((pos, hk)) = st.handle_before_with_stack.pop() {
                            let boundary_reinterp = k + 1 == end
                                && end < view.len()
                                && handle_with_end_reinterpreted(
                                    view,
                                    k + 1,
                                    view.len(),
                                    slice_id,
                                    grammar_cache.as_deref_mut(),
                                );
                            if !boundary_reinterp {
                                if let Some(cache) = owner_cache.as_deref_mut() {
                                    cache.handle_with_end.insert((slice_id, hk), k + 1);
                                }
                            }
                            st.truncate_stack(pos + 1);
                            *st.stack.last_mut().unwrap() = IfInnerOwner::expect_no_expr(
                                k + 1,
                                ControlBarKind::Require,
                                k + 1,
                            );
                            st.push_bar_idx(pos);
                        } else {
                            saw_unmatched_with = true;
                            st.last_unmatched_with_k = Some(k);
                            if outer_kind == ControlBarKind::Require {
                                eof_break = OwnerEofBreak::AtWith;
                                break;
                            }
                        }
                    }
                    "if-let" | "when-match" => {
                        if !cond_bind_next_disqualifies(view, k, end)
                            && (!opts.check_cond_bind_prev || view.prev_allows_cond_bind(k))
                        {
                            st.push_unsat(IfInnerOwner::BindBeforeEq(k), k);
                            if opts.stop_mode == OwnerStopMode::Normal
                                && st.handle_before_with_stack.is_empty()
                            {
                                let unclosed = owner_cache.as_deref().is_some_and(|c| {
                                    c.jumps
                                        .get(&slice_id)
                                        .is_some_and(|jt| {
                                            jt.covers(k, end)
                                                && jt.last_eq.is_none_or(|le| le <= k)
                                        })
                                        || c.bind_unclosed_len
                                            .get(&(slice_id, k))
                                            .is_some_and(|&ul| ul >= end)
                                });
                                if unclosed {
                                    eof_break = OwnerEofBreak::Unclosed;
                                    break;
                                }
                            }
                        }
                    }
                    "if" => {
                        if !matches!(st.stack.last(), Some(IfInnerOwner::BindBeforeEq(_))) {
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
                        if k + 1 < end && view.is_cond_adjacent_bar_block(k + 1) {
                            k = st.on_cond_bar(k);
                            continue;
                        }
                    }
                    "grammar" => {
                        if let Some(gb) = grammar_header_block_idx_view(
                            view,
                            k,
                            end,
                            slice_id,
                            grammar_cache.as_deref_mut(),
                        ) {
                            st.on_grammar_block(gb);
                            k = gb + 1;
                            continue;
                        }
                    }
                    "actions" => {
                        if view.is_actions_header(k, end) {
                            st.push_unsat(
                                IfInnerOwner::expect_no_expr(k + 1, ControlBarKind::Disallow, k),
                                k,
                            );
                        }
                    }
                    "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                        st.push_unsat(
                            IfInnerOwner::expect_no_expr(k + 1, ControlBarKind::Require, k),
                            k,
                        );
                    }
                    "module" => {
                        st.push_unsat(
                            IfInnerOwner::expect_no_expr(k + 1, ControlBarKind::Disallow, k),
                            k,
                        );
                    }
                    "trait" | "impl" if view.has_trait_impl_owners() => {
                        st.push_unsat(
                            IfInnerOwner::expect_no_expr(k + 1, ControlBarKind::Disallow, k),
                            k,
                        );
                    }
                    _ => {}
                }
            }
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
        commit_owner_block_eof(cache, query, &st, result, saw_unmatched_with, eof_break);
    }
    result
}

/// Unified strictly O(N) owner-aware block finder for `if` (`outer_is_match == false`)
/// and `match` (`outer_is_match == true`).
#[inline(never)]
pub(crate) fn find_owner_block(
    trees: &[Spanned<TokenTree>],
    start: usize,
    outer_is_match: bool,
    slice_id: u64,
    owner_cache: Option<&mut super::OwnerBlockCache>,
    grammar_cache: Option<&mut HashMap<(u64, usize), bool>>,
) -> Option<usize> {
    let mut view = TokenTreeView(trees);
    let kind = if outer_is_match {
        ControlBarKind::Require
    } else {
        ControlBarKind::Disallow
    };
    find_owner_block_view(
        &mut view,
        OwnerBlockQuery {
            start,
            end: trees.len(),
            slice_id,
            opts: OwnerBlockOpts::normal(kind, true),
        },
        owner_cache,
        grammar_cache,
    )
}

#[derive(Debug, Default)]
pub(crate) struct ResolveCondOut {
    pub(crate) cond_forms: Vec<(usize, usize)>,
    pub(crate) grammar_forms: Vec<(usize, usize)>,
    pub(crate) arm_blocks: Vec<usize>,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ResolveCondOpts {
    pub(crate) slice_id: u64,
    pub(crate) hard_comma: bool,
    pub(crate) check_cond_bind_prev: bool,
    pub(crate) in_arm_block: bool,
}

fn resolve_boundary_with_after_none<V: OwnerTokenView>(
    view: &mut V,
    handle_idx: usize,
    end: usize,
    slice_id: u64,
    owner_cache: &mut super::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> Option<usize> {
    if end <= handle_idx + 1
        || view.iden_str(end - 1) != Some("with")
        || (end - 1 > handle_idx + 1 && view.op_str(end - 2) == Some("."))
    {
        return None;
    }
    let next_semi = owner_cache
        .jumps
        .get(&slice_id)
        .filter(|j| j.covers(handle_idx + 1, end))
        .map_or(end, |j| j.next_semi_at(handle_idx + 1));
    if next_semi < end - 1 {
        return None;
    }
    let mut cur = handle_idx + 1;
    while cur < end - 1 {
        let h = owner_cache
            .jumps
            .get(&slice_id)
            .filter(|j| j.covers(cur, end))
            .map_or(end, |j| j.next_handle_or_restart_at(cur));
        if h >= end - 1 {
            break;
        }
        let prev_is_dot = h > handle_idx + 1 && view.op_str(h - 1) == Some(".");
        let next_is_field_op = h + 1 < end && matches!(view.op_str(h + 1), Some("=" | "::"));
        if prev_is_dot || next_is_field_op {
            cur = h + 1;
            continue;
        }
        if h > handle_idx + 1
            && view.iden_str(h - 1) == Some("grammar")
            && !(h >= handle_idx + 3 && view.op_str(h - 2) == Some("."))
            && grammar_header_block_idx_view(view, h - 1, end, slice_id, Some(grammar_cache))
                == Some(h + 1)
        {
            cur = h + 2;
            continue;
        }
        if let Some(&after_with) = owner_cache.handle_with_end.get(&(slice_id, h)) {
            if after_with < end
                && !handle_with_end_reinterpreted(
                    view,
                    after_with,
                    end,
                    slice_id,
                    Some(grammar_cache),
                )
            {
                cur = after_with;
                continue;
            }
        }
        return None;
    }
    Some(end - 1)
}

fn find_matching_with_view<V: OwnerTokenView>(
    view: &mut V,
    handle_idx: usize,
    end: usize,
    slice_id: u64,
    owner_cache: &mut super::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> Option<usize> {
    let _ = ensure_owner_jumps_range(owner_cache, view, slice_id, handle_idx, end);
    if let Some(&after_with) = owner_cache.handle_with_end.get(&(slice_id, handle_idx)) {
        if after_with <= end
            && !handle_with_end_reinterpreted(view, after_with, end, slice_id, Some(grammar_cache))
        {
            return Some(after_with - 1);
        }
    }
    if owner_cache
        .handle_with_none_len
        .get(&(slice_id, handle_idx))
        .is_some_and(|&max_len| end <= max_len)
    {
        return resolve_boundary_with_after_none(
            view,
            handle_idx,
            end,
            slice_id,
            owner_cache,
            grammar_cache,
        );
    }
    let last_with = owner_cache.jumps.get(&slice_id).and_then(|j| j.last_with);
    if last_with.is_none_or(|lw| lw <= handle_idx) {
        let entry = owner_cache
            .handle_with_none_len
            .entry((slice_id, handle_idx))
            .or_insert(0);
        *entry = (*entry).max(end);
        return None;
    }
    let mut stack: Vec<usize> = vec![handle_idx];
    let mut k = handle_idx + 1;
    while k < end {
        let next_k = owner_cache
            .jumps
            .get(&slice_id)
            .map_or(k, |j| j.next_non_comma_at(k).min(end));
        if next_k >= end {
            break;
        }
        k = next_k;
        if view.is_semi(k) {
            break;
        }
        let prev_is_dot = k > handle_idx + 1 && view.op_str(k - 1) == Some(".");
        let next_is_field_op =
            k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
        if !prev_is_dot && !next_is_field_op {
            match view.iden_str(k) {
                Some("grammar") => {
                    if let Some(gb) =
                        grammar_header_block_idx_view(view, k, end, slice_id, Some(grammar_cache))
                    {
                        k = gb + 1;
                        continue;
                    }
                }
                Some("handle" | "restart") => {
                    if let Some(&after_with) = owner_cache.handle_with_end.get(&(slice_id, k)) {
                        if after_with <= end
                            && !handle_with_end_reinterpreted(
                                view,
                                after_with,
                                end,
                                slice_id,
                                Some(grammar_cache),
                            )
                        {
                            k = after_with;
                            continue;
                        }
                    }
                    stack.push(k);
                }
                Some("with") => {
                    if let Some(h) = stack.pop() {
                        let boundary_reinterp = k + 1 == end
                            && end < view.len()
                            && handle_with_end_reinterpreted(
                                view,
                                k + 1,
                                view.len(),
                                slice_id,
                                Some(grammar_cache),
                            );
                        if !boundary_reinterp {
                            owner_cache.handle_with_end.insert((slice_id, h), k + 1);
                        }
                        if stack.is_empty() {
                            return Some(k);
                        }
                    }
                }
                _ => {}
            }
        }
        k += 1;
    }
    for h in stack {
        let entry = owner_cache
            .handle_with_none_len
            .entry((slice_id, h))
            .or_insert(0);
        *entry = (*entry).max(end);
    }
    None
}

#[inline]
fn cond_bind_next_disqualifies<V: OwnerTokenView>(view: &V, kw_idx: usize, end: usize) -> bool {
    kw_idx + 1 < end
        && (matches!(view.op_str(kw_idx + 1), Some("," | "->"))
            || (matches!(view.iden_str(kw_idx + 1), Some("where" | "if"))
                && !(kw_idx + 2 < end && matches!(view.op_str(kw_idx + 2), Some("=" | "::")))))
}

fn find_bind_eq_idx<V: OwnerTokenView>(
    view: &V,
    kw_idx: usize,
    end: usize,
    slice_id: u64,
    check_cond_bind_prev: bool,
    owner_cache: &mut super::OwnerBlockCache,
) -> Option<(usize, Option<usize>)> {
    if let Some(&(eq_idx, guard_kw)) = owner_cache.bind_eq_end.get(&(slice_id, kw_idx)) {
        return (eq_idx < end).then_some((eq_idx, guard_kw));
    }
    if owner_cache
        .bind_eq_none_len
        .get(&(slice_id, kw_idx))
        .is_some_and(|&none_len| none_len >= end)
    {
        return None;
    }
    if cond_bind_next_disqualifies(view, kw_idx, end) {
        let e = owner_cache
            .bind_eq_none_len
            .entry((slice_id, kw_idx))
            .or_insert(0);
        *e = (*e).max(end);
        return None;
    }
    if owner_cache
        .jumps
        .get(&slice_id)
        .is_some_and(|j| j.covers(kw_idx, end) && j.last_eq.is_none_or(|le| le <= kw_idx))
    {
        let e = owner_cache
            .bind_eq_none_len
            .entry((slice_id, kw_idx))
            .or_insert(0);
        *e = (*e).max(end);
        return None;
    }
    struct BindEqFrame {
        open_kw: usize,
        guard_kw: Option<usize>,
        in_type_ann: bool,
        in_pipe_guard: bool,
    }
    let mut stack: Vec<BindEqFrame> = vec![BindEqFrame {
        open_kw: kw_idx,
        guard_kw: None,
        in_type_ann: false,
        in_pipe_guard: false,
    }];
    let mut k = kw_idx + 1;
    while k < end {
        let next_k = owner_cache
            .jumps
            .get(&slice_id)
            .filter(|j| j.covers(k, end))
            .map_or(k, |j| j.next_bind_eq_at(k).min(end));
        if next_k >= end {
            break;
        }
        k = next_k;
        if view.is_semi(k) || view.is_stmt_break(k) {
            break;
        }
        if view.is_block(k) {
            if let Some(top) = stack.last_mut() {
                top.in_type_ann = false;
            }
            k += 1;
            continue;
        }
        match view.op_str(k) {
            Some("=") => {
                if let Some(frame) = stack.pop() {
                    owner_cache
                        .bind_eq_end
                        .insert((slice_id, frame.open_kw), (k, frame.guard_kw));
                    if stack.is_empty() {
                        return Some((k, frame.guard_kw));
                    }
                }
            }
            Some("::") => {
                if let Some(top) = stack.last_mut() {
                    top.in_type_ann = true;
                }
            }
            Some(",") => {
                if let Some(top) = stack.last_mut() {
                    top.in_type_ann = false;
                }
            }
            Some("|>" | "|?>") => {
                if let Some(top) = stack.last_mut() {
                    top.in_type_ann = false;
                    if top.guard_kw.is_some() {
                        top.in_pipe_guard = true;
                    }
                }
            }
            Some("->") => {
                let keep = stack
                    .last()
                    .is_some_and(|top| top.in_type_ann || top.in_pipe_guard);
                if !keep {
                    if let Some(frame) = stack.pop() {
                        let e = owner_cache
                            .bind_eq_none_len
                            .entry((slice_id, frame.open_kw))
                            .or_insert(0);
                        *e = (*e).max(end);
                        if stack.is_empty() {
                            return None;
                        }
                    }
                }
            }
            _ => {
                let prev_is_dot = k > kw_idx + 1 && view.op_str(k - 1) == Some(".");
                let next_is_field_op =
                    k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
                if !prev_is_dot && !next_is_field_op {
                    match view.iden_str(k) {
                        Some("if-let" | "when-match") => {
                            if !cond_bind_next_disqualifies(view, k, end)
                                && (!check_cond_bind_prev || view.prev_allows_cond_bind(k))
                            {
                                if let Some(top) = stack.last_mut() {
                                    top.in_type_ann = false;
                                }
                                stack.push(BindEqFrame {
                                    open_kw: k,
                                    guard_kw: None,
                                    in_type_ann: false,
                                    in_pipe_guard: false,
                                });
                            }
                        }
                        Some("if" | "where") => {
                            if let Some(top) = stack.last_mut() {
                                top.in_type_ann = false;
                                if top.guard_kw.is_none() && k > top.open_kw + 1 {
                                    top.guard_kw = Some(k);
                                }
                            }
                        }
                        Some("else") => {
                            if let Some(top) = stack.last_mut() {
                                top.in_type_ann = false;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        k += 1;
    }
    for frame in stack {
        let e = owner_cache
            .bind_eq_none_len
            .entry((slice_id, frame.open_kw))
            .or_insert(0);
        *e = (*e).max(end);
    }
    None
}

#[inline]
fn where_guard_cache_key(slice_id: u64, guard_start: usize, stop_at_arrow: bool) -> (u64, usize) {
    (slice_id, (guard_start << 1) | usize::from(stop_at_arrow))
}

#[inline]
fn is_type_or_record_decl_where_head<V: OwnerTokenView>(
    view: &V,
    start: usize,
    where_idx: usize,
) -> bool {
    let mut p = start;
    if p < where_idx && view.iden_str(p) == Some("pub") {
        p += 1;
    }
    if p < where_idx && view.iden_str(p) == Some("opaque") {
        p += 1;
    }
    p + 1 < where_idx
        && matches!(view.iden_str(p), Some("type" | "record"))
        && view.is_label_or_iden(p + 1)
        && view.iden_str(p + 1).is_none()
}

fn is_fn_clause_where_head<V: OwnerTokenView>(
    view: &V,
    start: usize,
    where_idx: usize,
) -> bool {
    if where_idx < start + 2 {
        return false;
    }
    let Some(name) = view.iden_str(start) else {
        return false;
    };
    if name == "pub"
        && matches!(
            view.iden_str(start + 1),
            Some(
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
        )
    {
        return false;
    }
    if name == "_"
        || ResIden::try_new(name).is_some()
        || matches!(
            name,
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
        return false;
    }
    if view.iden_str(start + 1) == Some("as") {
        return false;
    }
    for k in (start + 1)..where_idx {
        if view.is_block(k) || view.is_semi(k) || view.is_stmt_break(k) {
            return false;
        }
        if let Some(op) = view.op_str(k) {
            if op != "-" && op != "+" {
                return false;
            }
        }
        if let Some(kw) = view.iden_str(k) {
            if matches!(kw, "and" | "or" | "mod" | "rem" | "else" | "if" | "where") {
                return false;
            }
        }
    }
    true
}

fn find_where_guard_end<V: OwnerTokenView>(
    view: &V,
    guard_start: usize,
    end: usize,
    slice_id: u64,
    check_cond_bind_prev: bool,
    stop_at_arrow: bool,
    owner_cache: &mut super::OwnerBlockCache,
) -> Option<usize> {
    let boundary_reinterp = end < view.len()
        && matches!(view.op_str(end), Some("=" | "::"))
        && end > guard_start
        && view.iden_str(end - 1) == Some("else");
    let boundary_else_hit = || -> Option<usize> {
        let prev_is_dot = end - 1 > guard_start && view.op_str(end - 2) == Some(".");
        (!prev_is_dot).then_some(end - 1)
    };
    let start_key = where_guard_cache_key(slice_id, guard_start, stop_at_arrow);
    if let Some(&found) = owner_cache.where_guard_end.get(&start_key) {
        if found < end {
            return Some(found);
        }
        return if boundary_reinterp {
            boundary_else_hit()
        } else {
            None
        };
    }
    if let Some(&none_len) = owner_cache.where_guard_none_len.get(&start_key) {
        if none_len >= end {
            return if boundary_reinterp {
                boundary_else_hit()
            } else {
                None
            };
        }
        if boundary_reinterp && none_len >= end - 1 {
            return boundary_else_hit();
        }
    }

    let mut bind_pat_depth = 0usize;
    let mut where_stack: Vec<(usize, usize)> = vec![(guard_start, 0)];
    let mut k = guard_start;
    let mut found_end: Option<usize> = None;
    while k < end {
        let next_k = owner_cache
            .jumps
            .get(&slice_id)
            .filter(|j| j.covers(k, end))
            .map_or(k, |j| j.next_bind_eq_at(k).min(end));
        if next_k >= end {
            break;
        }
        k = next_k;
        if view.is_semi(k) || view.is_stmt_break(k) {
            found_end = Some(k);
            break;
        }
        match view.op_str(k) {
            Some("->") if stop_at_arrow => {
                found_end = Some(k);
                break;
            }
            Some("=") => {
                if bind_pat_depth > 0 {
                    while where_stack
                        .last()
                        .is_some_and(|&(_, d)| d == bind_pat_depth)
                    {
                        let (w, _) = where_stack.pop().unwrap();
                        owner_cache
                            .where_guard_end
                            .insert(where_guard_cache_key(slice_id, w, stop_at_arrow), k);
                    }
                    bind_pat_depth -= 1;
                } else {
                    found_end = Some(k);
                    break;
                }
            }
            _ => {
                let prev_is_dot = k > guard_start && view.op_str(k - 1) == Some(".");
                let next_is_field_op =
                    k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
                if !prev_is_dot && !next_is_field_op {
                    match view.iden_str(k) {
                        Some("else") => {
                            found_end = Some(k);
                            break;
                        }
                        Some("if-let" | "when-match") => {
                            if !cond_bind_next_disqualifies(view, k, end)
                                && (!check_cond_bind_prev || view.prev_allows_cond_bind(k))
                            {
                                bind_pat_depth += 1;
                            }
                        }
                        Some("where") => {
                            let inner_g = k + 1;
                            let next_is_arrow =
                                stop_at_arrow && inner_g < end && view.op_str(inner_g) == Some("->");
                            if inner_g < end && !next_is_arrow {
                                let inner_key =
                                    where_guard_cache_key(slice_id, inner_g, stop_at_arrow);
                                if let Some(&cached) = owner_cache.where_guard_end.get(&inner_key) {
                                    if cached < end {
                                        if bind_pat_depth == 0
                                            || view.op_str(cached) != Some("=")
                                        {
                                            found_end = Some(cached);
                                            break;
                                        }
                                        k = cached;
                                        continue;
                                    }
                                    if boundary_reinterp {
                                        found_end = boundary_else_hit();
                                    }
                                    break;
                                } else if let Some(&nl) =
                                    owner_cache.where_guard_none_len.get(&inner_key)
                                {
                                    if nl >= end || (boundary_reinterp && nl >= end - 1) {
                                        if boundary_reinterp {
                                            found_end = boundary_else_hit();
                                        }
                                        break;
                                    }
                                }
                                where_stack.push((inner_g, bind_pat_depth));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        k += 1;
    }

    if let Some(found) = found_end {
        let found_reinterp = found + 1 == end
            && end < view.len()
            && matches!(view.op_str(end), Some("=" | "::"));
        if !found_reinterp {
            for (g, _) in where_stack {
                owner_cache
                    .where_guard_end
                    .insert(where_guard_cache_key(slice_id, g, stop_at_arrow), found);
            }
        } else {
            let safe_none_end = end - 1;
            for (g, _) in where_stack {
                if g <= safe_none_end {
                    let entry = owner_cache
                        .where_guard_none_len
                        .entry(where_guard_cache_key(slice_id, g, stop_at_arrow))
                        .or_insert(0);
                    *entry = (*entry).max(safe_none_end);
                }
            }
        }
    } else {
        let safe_none_end = if boundary_reinterp { end - 1 } else { end };
        for (g, _) in where_stack {
            if g <= safe_none_end {
                let entry = owner_cache
                    .where_guard_none_len
                    .entry(where_guard_cache_key(slice_id, g, stop_at_arrow))
                    .or_insert(0);
                *entry = (*entry).max(safe_none_end);
            }
        }
    }
    found_end
}

fn split_hard_comma_segments<V: OwnerTokenView>(
    view: &V,
    start: usize,
    end: usize,
    check_cond_bind_prev: bool,
) -> Vec<(usize, usize)> {
    let mut segs = Vec::new();
    let mut seg_start = start;
    let mut in_bind_pat: Option<(usize, bool)> = None;
    for k in start..end {
        if view.is_block(k) || view.is_semi(k) || view.is_stmt_break(k) {
            in_bind_pat = None;
            continue;
        }
        if let Some(op) = view.op_str(k) {
            match op {
                "," => {
                    if !matches!(in_bind_pat, Some((_, false))) {
                        if k > seg_start {
                            segs.push((seg_start, k));
                        }
                        seg_start = k + 1;
                        in_bind_pat = None;
                    }
                }
                "=" | "->" => {
                    in_bind_pat = None;
                }
                _ => {}
            }
            continue;
        }
        let prev_is_dot = k > seg_start && view.op_str(k - 1) == Some(".");
        let next_is_field_op =
            k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
        if !prev_is_dot && !next_is_field_op {
            match view.iden_str(k) {
                Some("if-let" | "when-match") => {
                    if !cond_bind_next_disqualifies(view, k, end)
                        && (!check_cond_bind_prev || view.prev_allows_cond_bind(k))
                    {
                        in_bind_pat = Some((k, false));
                    }
                }
                Some("if" | "where") => {
                    if let Some((kw, ref mut in_guard)) = in_bind_pat {
                        if k > kw + 1 {
                            *in_guard = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if seg_start < end {
        segs.push((seg_start, end));
    }
    segs
}

struct ResolveCondState<'a> {
    opts: ResolveCondOpts,
    owner_cache: &'a mut super::OwnerBlockCache,
    grammar_cache: &'a mut HashMap<(u64, usize), bool>,
    worklist: Vec<(usize, usize)>,
    out: ResolveCondOut,
}

fn enqueue_cond_stmts<V: OwnerTokenView>(
    view: &mut V,
    start: usize,
    end: usize,
    ctx: &mut ResolveCondState<'_>,
) {
    if start >= end {
        return;
    }
    let slice_id = ctx.opts.slice_id;
    let boundary_reinterp = end < view.len()
        && ((matches!(view.op_str(end), Some("=" | "::"))
            && end > start
            && view.iden_str(end - 1) == Some("with"))
            || (view.is_block(end)
                && end >= start + 2
                && view.iden_str(end - 2) == Some("grammar")
                && view.iden_str(end - 1) == Some("with")));
    if let Some(jumps) = ctx
        .owner_cache
        .jumps
        .get(&slice_id)
        .filter(|j| j.exposed_splits_built && j.base == 0 && j.len >= end)
    {
        let eff_end = if boundary_reinterp
            && !(end - 1 > start && view.op_str(end - 2) == Some("."))
        {
            let h_match = jumps.innermost_open_handle[end - 1];
            if h_match != usize::MAX && h_match >= start {
                h_match
            } else {
                end
            }
        } else {
            end
        };
        let mut seg_start = start;
        let mut k = start;
        while k < eff_end {
            let split = next_exposed_split_in(jumps, k, eff_end);
            if split >= eff_end {
                break;
            }
            if split > seg_start {
                ctx.worklist.push((seg_start, split));
            }
            seg_start = split + 1;
            k = split + 1;
        }
        if seg_start < end {
            ctx.worklist.push((seg_start, end));
        }
        return;
    }
    let first_split = ctx
        .owner_cache
        .jumps
        .get(&slice_id)
        .filter(|j| j.covers(start, end))
        .map_or(start, |j| j.next_stmt_split_at(start).min(end));
    if first_split >= end {
        ctx.worklist.push((start, end));
        return;
    }
    let mut seg_start = start;
    let mut k = first_split;
    while k < end {
        let next_k = ctx
            .owner_cache
            .jumps
            .get(&slice_id)
            .filter(|j| j.covers(k, end))
            .map_or(k, |j| j.next_stmt_split_at(k).min(end));
        if next_k >= end {
            break;
        }
        k = next_k;
        if view.is_semi(k) || view.is_stmt_break(k) {
            if k > seg_start {
                ctx.worklist.push((seg_start, k));
            }
            seg_start = k + 1;
            k += 1;
            continue;
        }
        let prev_is_dot = k > seg_start && view.op_str(k - 1) == Some(".");
        let next_is_field_op =
            k + 1 < end && matches!(view.op_str(k + 1), Some("=" | "::"));
        if !prev_is_dot && !next_is_field_op {
            match view.iden_str(k) {
                Some("handle" | "restart") => {
                    if let Some(w) = find_matching_with_view(
                        view,
                        k,
                        end,
                        slice_id,
                        ctx.owner_cache,
                        ctx.grammar_cache,
                    ) {
                        k = w + 1;
                        continue;
                    }
                }
                Some("else") => {
                    if k > seg_start {
                        ctx.worklist.push((seg_start, k));
                    }
                    seg_start = k + 1;
                }
                _ => {}
            }
        }
        k += 1;
    }
    if seg_start < end {
        ctx.worklist.push((seg_start, end));
    }
}

#[inline(never)]
fn resolve_cond_and_grammar_inner<V: OwnerTokenView>(
    view: &mut V,
    start: usize,
    end: usize,
    ctx: &mut ResolveCondState<'_>,
) {
    if start >= end {
        return;
    }
    let slice_id = ctx.opts.slice_id;
    let check_cond_bind_prev = ctx.opts.check_cond_bind_prev;
    let mut can_be_fn_where = !ctx.opts.in_arm_block;
    let mut i = start;
    while i < end {
        let next_i = ctx
            .owner_cache
            .jumps
            .get(&slice_id)
            .filter(|j| j.covers(i, end))
            .map_or(i, |j| j.next_non_comma_at(i).min(end));
        if next_i >= end {
            break;
        }
        i = next_i;
        let prev_is_dot = i > start && view.op_str(i - 1) == Some(".");
        let next_is_field_op =
            i + 1 < end && matches!(view.op_str(i + 1), Some("=" | "::"));
        if prev_is_dot || next_is_field_op {
            i += 1;
            continue;
        }
        let Some(kw) = view.iden_str(i) else {
            i += 1;
            continue;
        };
        match kw {
            "where" => {
                if can_be_fn_where && is_type_or_record_decl_where_head(view, start, i) {
                    can_be_fn_where = false;
                    i += 1;
                    continue;
                }
                let try_fn_clause =
                    can_be_fn_where && is_fn_clause_where_head(view, start, i);
                can_be_fn_where = false;
                let g_end = if try_fn_clause {
                    find_where_guard_end(
                        view,
                        i + 1,
                        end,
                        slice_id,
                        check_cond_bind_prev,
                        false,
                        ctx.owner_cache,
                    )
                    .filter(|&eq_pos| view.op_str(eq_pos) == Some("="))
                    .or_else(|| {
                        find_where_guard_end(
                            view,
                            i + 1,
                            end,
                            slice_id,
                            check_cond_bind_prev,
                            true,
                            ctx.owner_cache,
                        )
                    })
                } else {
                    find_where_guard_end(
                        view,
                        i + 1,
                        end,
                        slice_id,
                        check_cond_bind_prev,
                        true,
                        ctx.owner_cache,
                    )
                };
                if let Some(g_end) = g_end {
                    enqueue_cond_stmts(view, i + 1, g_end, ctx);
                    i = g_end + 1;
                    continue;
                }
            }
            "cond" => {
                if i + 1 < end && view.is_cond_adjacent_bar_block(i + 1) {
                    can_be_fn_where = false;
                    ctx.out.cond_forms.push((i, i + 1));
                    i += 2;
                    continue;
                }
            }
            "grammar" => {
                if let Some(gb) = grammar_header_block_idx_view(
                    view,
                    i,
                    end,
                    slice_id,
                    Some(ctx.grammar_cache),
                ) {
                    can_be_fn_where = false;
                    ctx.out.grammar_forms.push((i, gb));
                    i = gb + 1;
                    continue;
                }
            }
            "if" | "match" | "when-pipe" | "some-pipe" => {
                let kind = match kw {
                    "if" => ControlBarKind::Disallow,
                    "match" => ControlBarKind::Require,
                    _ => ControlBarKind::Optional,
                };
                if let Some(b) = find_owner_block_view(
                    view,
                    OwnerBlockQuery {
                        start: i + 1,
                        end,
                        slice_id,
                        opts: OwnerBlockOpts::normal(kind, true)
                            .with_check_cond_bind_prev(check_cond_bind_prev),
                    },
                    Some(ctx.owner_cache),
                    Some(ctx.grammar_cache),
                ) {
                    can_be_fn_where = false;
                    if kind == ControlBarKind::Require && view.block_can_be_match_arms(b) {
                        ctx.out.arm_blocks.push(b);
                    }
                    enqueue_cond_stmts(view, i + 1, b, ctx);
                    i = b + 1;
                    continue;
                }
            }
            "if-let" | "when-match" => {
                if !cond_bind_next_disqualifies(view, i, end)
                    && (!check_cond_bind_prev || view.prev_allows_cond_bind(i))
                {
                    if let Some((eq_idx, guard_kw_idx)) = find_bind_eq_idx(
                        view,
                        i,
                        end,
                        slice_id,
                        check_cond_bind_prev,
                        ctx.owner_cache,
                    ) {
                        can_be_fn_where = false;
                        if let Some(g_idx) = guard_kw_idx {
                            enqueue_cond_stmts(view, i + 1, g_idx, ctx);
                            enqueue_cond_stmts(view, g_idx + 1, eq_idx, ctx);
                        } else {
                            enqueue_cond_stmts(view, i + 1, eq_idx, ctx);
                        }
                        if view.is_absorbed_else_cond_bind(i) {
                            i = eq_idx + 1;
                            continue;
                        }
                        if let Some(b) = find_owner_block_view(
                            view,
                            OwnerBlockQuery {
                                start: eq_idx + 1,
                                end,
                                slice_id,
                                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true)
                                    .with_check_cond_bind_prev(check_cond_bind_prev),
                            },
                            Some(ctx.owner_cache),
                            Some(ctx.grammar_cache),
                        ) {
                            enqueue_cond_stmts(view, eq_idx + 1, b, ctx);
                            i = b + 1;
                            continue;
                        }
                        i = eq_idx + 1;
                        continue;
                    }
                }
            }
            "handle" | "restart" => {
                if let Some(with_idx) = find_matching_with_view(
                    view,
                    i,
                    end,
                    slice_id,
                    ctx.owner_cache,
                    ctx.grammar_cache,
                ) {
                    can_be_fn_where = false;
                    enqueue_cond_stmts(view, i + 1, with_idx, ctx);
                    if let Some(b) = find_owner_block_view(
                        view,
                        OwnerBlockQuery {
                            start: with_idx + 1,
                            end,
                            slice_id,
                            opts: OwnerBlockOpts::normal(ControlBarKind::Require, false)
                                .with_check_cond_bind_prev(check_cond_bind_prev),
                        },
                        Some(ctx.owner_cache),
                        Some(ctx.grammar_cache),
                    ) {
                        ctx.out.arm_blocks.push(b);
                        enqueue_cond_stmts(view, with_idx + 1, b, ctx);
                        i = b + 1;
                        continue;
                    }
                    i = with_idx + 1;
                    continue;
                }
            }
            "handler" | "on-effect" | "on-raise" | "on-warn" | "on-restart" => {
                if let Some(b) = find_owner_block_view(
                    view,
                    OwnerBlockQuery {
                        start: i + 1,
                        end,
                        slice_id,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Require, false)
                            .with_check_cond_bind_prev(check_cond_bind_prev),
                    },
                    Some(ctx.owner_cache),
                    Some(ctx.grammar_cache),
                ) {
                    can_be_fn_where = false;
                    ctx.out.arm_blocks.push(b);
                    enqueue_cond_stmts(view, i + 1, b, ctx);
                    i = b + 1;
                    continue;
                }
            }
            "module" => {
                if let Some(b) = find_owner_block_view(
                    view,
                    OwnerBlockQuery {
                        start: i + 1,
                        end,
                        slice_id,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, false)
                            .with_check_cond_bind_prev(check_cond_bind_prev),
                    },
                    Some(ctx.owner_cache),
                    Some(ctx.grammar_cache),
                ) {
                    can_be_fn_where = false;
                    enqueue_cond_stmts(view, i + 1, b, ctx);
                    i = b + 1;
                    continue;
                }
            }
            "actions" => {
                if view.is_actions_header(i, end) {
                    if let Some(b) = find_owner_block_view(
                        view,
                        OwnerBlockQuery {
                            start: i + 1,
                            end,
                            slice_id,
                            opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, false)
                                .with_check_cond_bind_prev(check_cond_bind_prev),
                        },
                        Some(ctx.owner_cache),
                        Some(ctx.grammar_cache),
                    ) {
                        can_be_fn_where = false;
                        enqueue_cond_stmts(view, i + 1, b, ctx);
                        i = b + 1;
                        continue;
                    }
                }
            }
            "trait" | "impl" if view.has_trait_impl_owners() => {
                if let Some(b) = find_owner_block_view(
                    view,
                    OwnerBlockQuery {
                        start: i + 1,
                        end,
                        slice_id,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, false)
                            .with_check_cond_bind_prev(check_cond_bind_prev),
                    },
                    Some(ctx.owner_cache),
                    Some(ctx.grammar_cache),
                ) {
                    can_be_fn_where = false;
                    enqueue_cond_stmts(view, i + 1, b, ctx);
                    i = b + 1;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
}

/// Exact top-down resolver identifying every standalone `cond do | ... end`,
/// standalone `grammar [Name] do ... end`, and `match` / `handle...with` /
/// `handler` / `on-*` arm block via `find_owner_block_view` and
/// `OwnerBlockCache`, guaranteeing 100% parity with the recursive-descent parser.
pub(crate) fn resolve_cond_and_grammar_exact<V: OwnerTokenView>(
    view: &mut V,
    opts: ResolveCondOpts,
    owner_cache: &mut super::OwnerBlockCache,
    grammar_cache: &mut HashMap<(u64, usize), bool>,
) -> ResolveCondOut {
    let len = view.len();
    if len == 0 {
        return ResolveCondOut::default();
    }
    ensure_exposed_stmt_splits(view, opts.slice_id, owner_cache, grammar_cache);
    let mut ctx = ResolveCondState {
        opts,
        owner_cache,
        grammar_cache,
        worklist: Vec::new(),
        out: ResolveCondOut::default(),
    };
    if opts.hard_comma {
        let segs = split_hard_comma_segments(view, 0, len, opts.check_cond_bind_prev);
        for (s, e) in segs {
            enqueue_cond_stmts(view, s, e, &mut ctx);
        }
    } else {
        enqueue_cond_stmts(view, 0, len, &mut ctx);
    }
    while let Some((s, e)) = ctx.worklist.pop() {
        resolve_cond_and_grammar_inner(view, s, e, &mut ctx);
    }
    ctx.out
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
            cache
                .full
                .get(&(
                    5,
                    match_with.len(),
                    4,
                    OwnerBlockOpts::normal(ControlBarKind::Require, true).cache_tag()
                ))
                .copied(),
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

        // R13-B-CRIT-1: mixed-kind tentative barrier and `top_accepts_unbarred`
        // (1A, 1A-short, 1B, 1B-short, 1C).
        let r13_1a = read_line(
            "if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do 4 end do | _ -> 5 end",
        );
        assert_eq!(
            find_owner_block(&r13_1a, 0, true, 14, None, None),
            Some(r13_1a.len() - 1),
            "R13-B-CRIT-1 1A: outer match must close at final bar block do | _ -> 5 end"
        );
        let r13_1a_short = read_line(
            "if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end do | _ -> 4 end",
        );
        assert_eq!(
            find_owner_block(&r13_1a_short, 0, true, 15, None, None),
            Some(r13_1a_short.len() - 1),
            "R13-B-CRIT-1 1A-short: outer match must close at do | _ -> 4 end"
        );
        let r13_1b = read_line(
            "match cond do | _ -> 1 end + if grammar do 2 end do 3 end do | _ -> 4 end do 5 end",
        );
        assert_eq!(
            find_owner_block(&r13_1b, 0, false, 16, None, None),
            Some(r13_1b.len() - 1),
            "R13-B-CRIT-1 1B: outer if must close at final non-bar block do 5 end"
        );
        let r13_1b_short = read_line(
            "match cond do | _ -> 1 end + if grammar do 2 end do 3 end do 4 end",
        );
        assert_eq!(
            find_owner_block(&r13_1b_short, 0, false, 17, None, None),
            Some(r13_1b_short.len() - 1),
            "R13-B-CRIT-1 1B-short: outer if must close at do 4 end"
        );
        let r13_1c = read_line(
            "a match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end do | y -> y end do | z -> z end",
        );
        assert_eq!(
            find_owner_block(&r13_1c, 0, true, 18, None, None),
            Some(r13_1c.len() - 1),
            "R13-B-CRIT-1 1C: outer match must not undercount across Require barrier on top_accepts_unbarred"
        );

        // R14-B-CRIT-1: 3-block barrier reproducers (Disallow barrier under match,
        // Require barrier under if, Require barrier on unbarred can_be_arms under match,
        // comma_sealed 4-block & 5-block, and 6-block top_cnt > 1 barrier).
        let r14_repro1 = read_line(
            "if grammar do 1 end + match cond do | _ -> 2 end do | _ -> 3 end",
        );
        assert_eq!(
            find_owner_block(&r14_repro1, 0, true, 19, None, None),
            Some(r14_repro1.len() - 1),
            "R14-B-CRIT-1 Repro 1: 3-block Disallow barrier under match must close at B3"
        );
        let r14_repro2 = read_line(
            "match cond do | _ -> 1 end + if grammar do 2 end do 3 end",
        );
        assert_eq!(
            find_owner_block(&r14_repro2, 0, false, 20, None, None),
            Some(r14_repro2.len() - 1),
            "R14-B-CRIT-1 Repro 2: 3-block Require barrier under if must close at B3"
        );
        let r14_repro3 = read_line(
            "a match cond do | _ -> 1 end + match cond do | _ -> 2 end do x -> x end",
        );
        assert_eq!(
            find_owner_block(&r14_repro3, 0, true, 21, None, None),
            Some(r14_repro3.len() - 1),
            "R14-B-CRIT-1 Repro 3: 3-block Require barrier on unbarred arms under match must close at B3"
        );
        let r14_repro3_nonadj = read_line(
            "a match cond do | _ -> 1 end + match cond do | _ -> 2 end + x do y -> y end",
        );
        assert_eq!(
            find_owner_block(&r14_repro3_nonadj, 0, true, 22, None, None),
            Some(r14_repro3_nonadj.len() - 1),
            "R14-B-CRIT-1: non-adjacent unbarred arms under match must close at B3"
        );
        let r14_comma_4blk = read_line(
            "x + if grammar do 1 end + match cond do | _ -> 2 end, when-pipe cond do | _ -> 3 end do 4 end",
        );
        assert_eq!(
            find_owner_block(&r14_comma_4blk, 0, false, 23, None, None),
            Some(r14_comma_4blk.len() - 1),
            "R12-A-HIGH-5 Repro 3: 4-block comma_sealed barrier must close outer if at do 4 end"
        );
        let r14_top_cnt2_6blk = read_line(
            "if grammar do 1 end + match match cond do | _ -> 2 end + match cond do | _ -> 3 end do | _ -> 4 end do | _ -> 5 end do | _ -> 6 end",
        );
        assert_eq!(
            find_owner_block(&r14_top_cnt2_6blk, 0, true, 24, None, None),
            Some(r14_top_cnt2_6blk.len() - 1),
            "R14-B-CRIT-1: top_cnt > 1 across Disallow barrier must advance outer match to B6"
        );
        let r14_top_cnt2_8blk = read_line(
            "if grammar do 1 end + match match cond do | _ -> 2 end + match cond do | _ -> 3 end do | _ -> 4 end do | _ -> 5 end do | _ -> 6 end do 7 end do | _ -> 8 end",
        );
        assert_eq!(
            find_owner_block(&r14_top_cnt2_8blk, 0, true, 25, None, None),
            Some(r14_top_cnt2_8blk.len() - 1),
            "R14-B-CRIT-1: top_cnt > 1 across Disallow barrier 8-block must close outer match at B8"
        );

        // R14-B-LOW-2: growing-slice guard on `OwnerBlockCache::handle_with_end`
        // prevents `grammar with do ... end` reinterpretation when a caller grows `trees`.
        let grow_toks = read_line("handle grammar with do 1 end with do | _ -> 2 end");
        let mut grow_cache = super::super::OwnerBlockCache::default();
        assert_eq!(
            find_owner_block(&grow_toks[..3], 0, true, 26, Some(&mut grow_cache), None),
            None
        );
        assert_eq!(
            find_owner_block(&grow_toks, 0, true, 26, Some(&mut grow_cache), None),
            find_owner_block(&grow_toks, 0, true, 26, None, None),
            "R14-B-LOW-2: growing slice must not reuse stale handle_with_end across grammar with do"
        );

        // R14-A-HIGH-5: `non_bar_indices` must not suppress `record_definite_close`
        // for inner `match` owners when no non-bar finalization occurred.
        let r14_h5_src = format!(
            "{}{}{}",
            "match when |> if ".repeat(300),
            "a ".repeat(4500),
            "do end do | end ".repeat(300)
        );
        assert!(r14_h5_src.len() < 20_000);
        let r14_h5_toks = read_line(&r14_h5_src);
        #[cfg(feature = "std")]
        let t_h5 = std::time::Instant::now();
        let mut c_h5 = super::super::OwnerBlockCache::default();
        let outer_blk = find_owner_block(&r14_h5_toks, 1, true, 27, Some(&mut c_h5), None);
        assert!(outer_blk.is_some());
        for (idx, tok) in r14_h5_toks.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Iden(s) if s == "match") {
                let _ = find_owner_block(&r14_h5_toks, idx + 1, true, 27, Some(&mut c_h5), None);
            } else if matches!(&tok.item, TokenTree::Iden(s) if s == "if") {
                let _ = find_owner_block(&r14_h5_toks, idx + 1, false, 27, Some(&mut c_h5), None);
            }
        }
        #[cfg(feature = "std")]
        assert!(
            t_h5.elapsed() < std::time::Duration::from_secs(2),
            "R14-A-HIGH-5 find_owner_block took {:?}",
            t_h5.elapsed()
        );

        // R13-A-HIGH-4 / R14-A-HIGH-5 / R14-B-CRIT-1: randomized cache-vs-uncached
        // differential parity for `find_owner_block` (3,000 random streams across
        // ALL starts, outer_is_match, AND all prefix sub-slices).
        let vocab_toks: Vec<Spanned<TokenTree>> = [
            "if",
            "if-let",
            "when-pipe",
            "match",
            "cond",
            "grammar",
            "handle",
            "restart",
            "with",
            "=",
            ",",
            "+",
            "x",
            "do 1 end",
            "do | _ -> 1 end",
            "do x -> x end",
        ]
        .iter()
        .map(|s| read_line(s).into_iter().next().unwrap())
        .collect();
        let mut seed: u64 = 0xD1B5_4A32_D192_ED03;
        let next_rng = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        for case_idx in 0..3_000usize {
            let len = 4 + (next_rng(&mut seed) % 14);
            let mut trees = Vec::with_capacity(len);
            for _ in 0..len {
                trees.push(vocab_toks[next_rng(&mut seed) % vocab_toks.len()].clone());
            }
            let mut cache = super::super::OwnerBlockCache::default();
            let sid = 1_000 + case_idx as u64;
            // Walk non-growing prefix lengths down from `len` to `1` (matching parser usage).
            for sub_len in (1..=trees.len()).rev() {
                for s in 0..sub_len {
                    for &is_m in &[false, true] {
                        let cached = find_owner_block(
                            &trees[..sub_len],
                            s,
                            is_m,
                            sid,
                            Some(&mut cache),
                            None,
                        );
                        let uncached =
                            find_owner_block(&trees[..sub_len], s, is_m, sid, None, None);
                        assert_eq!(
                            cached, uncached,
                            "R14 OwnerBlockCache parity mismatch case={case_idx} sub_len={sub_len} start={s} is_match={is_m} trees={:?}",
                            &trees[..sub_len]
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn r15_owner_block_cache_and_perf_tests() {
        // 1. R15-B-HIGH-1 & R15-A-C1 item 2: `OwnerBlockCache::full` must not be poisoned
        //    when an ancestor is in `inplace_tentative_indices`.
        let poison_cases = [
            "match if grammar do 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end do | _ -> 4 end",
            "if match cond do | _ -> 1 end + if grammar do 2 end + if grammar do 3 end do 4 end",
            "match cond do | _ -> 1 end if grammar do 2 end if grammar do 3 end do 4 end",
            "match cond do | _ -> 1 end if grammar do 2 end if grammar do 3 end do 4 end do | _ -> 5 end",
            "if grammar do 1 end + if grammar do 2 end + if grammar do 3 end do 4 end",
            "match cond do | _ -> 1 end + match cond do | _ -> 2 end + match cond do | _ -> 3 end do | _ -> 4 end",
        ];
        for (idx, src) in poison_cases.iter().enumerate() {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let sid = 5_000 + idx as u64;
            for sub_len in (1..=trees.len()).rev() {
                for s in 0..sub_len {
                    for &is_m in &[false, true] {
                        let cached = find_owner_block(
                            &trees[..sub_len],
                            s,
                            is_m,
                            sid,
                            Some(&mut cache),
                            None,
                        );
                        let uncached =
                            find_owner_block(&trees[..sub_len], s, is_m, sid, None, None);
                        assert_eq!(
                            cached, uncached,
                            "R15-B-HIGH-1 cache poisoning mismatch case={idx} sub_len={sub_len} s={s} is_m={is_m} src={src:?}"
                        );
                    }
                }
            }
        }

        // 2. R15-A-H2: 19.9 KB O(N) perf test with per-`non_bar_indices` finalize tracking.
        let dos_src = format!(
            "{}if if match cond do | _ -> 1 end do 2 end {}do end {}",
            "match when |> ".repeat(550),
            "1,".repeat(3600),
            "do | end ".repeat(550)
        );
        assert!(dos_src.len() < 20_000, "R15-A-H2 payload < 20 KB");
        let dos_toks = read_line(&dos_src);
        let mut dos_cache = super::super::OwnerBlockCache::default();
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();
        let mut match_calls = 0usize;
        for (i, t) in dos_toks.iter().enumerate() {
            if matches!(&t.item, TokenTree::Iden(s) if s == "match") {
                let _ = find_owner_block(&dos_toks, i + 1, true, 6_000, Some(&mut dos_cache), None);
                match_calls += 1;
            }
        }
        assert!(match_calls >= 550);
        #[cfg(feature = "std")]
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(1),
            "R15-A-H2 find_owner_block took {:?}",
            t0.elapsed()
        );

        // 3. R15-A-L2: growing-slice `OwnerBlockCache::handle_with_end` guard checks
        //    `block_is_eligible_grammar_body` on `grammar with do ... end`.
        for (idx, src) in [
            "handle grammar with do 1 end with do | _ -> 2 end",
            "handle grammar with do 1 else 2 end with do | _ -> 3 end",
            "handle grammar with do rule a { 'x' } end with do | _ -> 4 end",
        ]
        .iter()
        .enumerate()
        {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let sid = 7_000 + idx as u64;
            assert_eq!(
                find_owner_block(&trees[..3], 0, true, sid, Some(&mut cache), Some(&mut gcache)),
                find_owner_block(&trees[..3], 0, true, sid, None, None)
            );
            assert_eq!(
                find_owner_block(&trees, 0, true, sid, Some(&mut cache), Some(&mut gcache)),
                find_owner_block(&trees, 0, true, sid, None, None),
                "R15-A-L2 growing-slice handle_with_end mismatch on {src:?}"
            );
        }
    }

    #[test]
    fn r16_owner_block_cache_parity_and_perf_tests() {
        // 1. R16-B-LOW-1: growing-slice `OwnerBlockCache::handle_with_end` guard rejects
        //    `with =` and `with ::` when a prefix slice cached `with` at EOF.
        for (idx, src) in [
            "handle with = 1 with do | _ -> 2 end",
            "handle with :: Int with do | _ -> 2 end",
        ]
        .iter()
        .enumerate()
        {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let sid = 8_000 + idx as u64;
            assert_eq!(
                find_owner_block(&trees[..2], 0, true, sid, Some(&mut cache), Some(&mut gcache)),
                find_owner_block(&trees[..2], 0, true, sid, None, None)
            );
            assert_eq!(
                find_owner_block(&trees, 0, true, sid, Some(&mut cache), Some(&mut gcache)),
                find_owner_block(&trees, 0, true, sid, None, None),
                "R16-B-LOW-1 growing-slice handle_with_end field-op mismatch on {src:?}"
            );
        }

        // 2. R16-A-HIGH-3: O(N) perf on inert-token + mixed-barrier payloads (< 20 KB).
        let r16_h3_2 = format!(
            "{}{}1 {}",
            "if match cond do | end grammar do end ".repeat(225),
            "1+".repeat(4850),
            "do end ".repeat(225)
        );
        assert!(r16_h3_2.len() < 20_000, "R16-A-HIGH-3 Repro 2 < 20 KB");
        let h3_toks = read_line(&r16_h3_2);
        let mut h3_cache = super::super::OwnerBlockCache::default();
        let mut h3_gcache = Default::default();
        #[cfg(feature = "std")]
        let t_h3 = std::time::Instant::now();
        let mut if_calls = 0usize;
        for (i, t) in h3_toks.iter().enumerate() {
            if matches!(&t.item, TokenTree::Iden(s) if s == "if") {
                let _ = find_owner_block(
                    &h3_toks,
                    i + 1,
                    false,
                    8_100,
                    Some(&mut h3_cache),
                    Some(&mut h3_gcache),
                );
                if_calls += 1;
            }
        }
        assert_eq!(if_calls, 225);
        #[cfg(feature = "std")]
        assert!(
            t_h3.elapsed() < std::time::Duration::from_millis(500),
            "R16-A-HIGH-3 Repro 2 took {:?}",
            t_h3.elapsed()
        );

        let r16_h3_dormant = "match if grammar do end cond do | end ".repeat(500);
        assert!(r16_h3_dormant.len() < 20_000);
        let dorm_toks = read_line(&r16_h3_dormant);
        let mut dorm_cache = super::super::OwnerBlockCache::default();
        let mut dorm_gcache = Default::default();
        #[cfg(feature = "std")]
        let t_dorm = std::time::Instant::now();
        for (i, t) in dorm_toks.iter().enumerate() {
            if matches!(&t.item, TokenTree::Iden(s) if s == "match") {
                let _ = find_owner_block(
                    &dorm_toks,
                    i + 1,
                    true,
                    8_101,
                    Some(&mut dorm_cache),
                    Some(&mut dorm_gcache),
                );
            }
        }
        #[cfg(feature = "std")]
        assert!(
            t_dorm.elapsed() < std::time::Duration::from_millis(500),
            "R16 dormant inplace match repeat took {:?}",
            t_dorm.elapsed()
        );

        // 3. 5,000-trial `OwnerBlockCache` differential parity across ALL THREE
        //    `ControlBarKind`s (`Disallow`, `Require`, `Optional`), including
        //    `,`, `with`, `if-let`, `handle`, `grammar`, `cond`, and `do x -> x end`.
        let vocab: Vec<Spanned<TokenTree>> = [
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
            "::",
            "x",
            "do 1 end",
            "do | _ -> 1 end",
            "do x -> x end",
            "do 1 else 2 end",
        ]
        .iter()
        .map(|s| read_line(s).remove(0))
        .collect();
        let mut rng: u64 = 0xD1B5_4A32_D192_ED03;
        let next_u = |s: &mut u64| -> usize {
            *s ^= *s << 13;
            *s ^= *s >> 7;
            *s ^= *s << 17;
            *s as usize
        };
        let kinds = [
            ControlBarKind::Disallow,
            ControlBarKind::Require,
            ControlBarKind::Optional,
        ];
        for trial in 0..5_000usize {
            let len = 4 + (next_u(&mut rng) % 14);
            let mut trees = Vec::with_capacity(len);
            for _ in 0..len {
                trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
            }
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let sid = 9_000 + trial as u64;
            let mut view = TokenTreeView(&trees);
            // Exercise monotonic non-growing prefix lengths plus sampled starts.
            let sub_lens = [len, (len * 3) / 4, len / 2];
            for &sub_len in &sub_lens {
                if sub_len == 0 {
                    continue;
                }
                for _ in 0..3 {
                    let s = next_u(&mut rng) % sub_len;
                    let kind = kinds[next_u(&mut rng) % kinds.len()];
                    let q = OwnerBlockQuery {
                        start: s,
                        end: sub_len,
                        slice_id: sid,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let cached =
                        find_owner_block_view(&mut view, q, Some(&mut cache), Some(&mut gcache));
                    let uncached = find_owner_block_view(&mut view, q, None, None);
                    assert_eq!(
                        cached, uncached,
                        "5000-trial OwnerBlockCache parity mismatch trial={trial} sub_len={sub_len} s={s} kind={kind:?}"
                    );
                    let mut cur_s = s;
                    let mut cur_b = cached;
                    for depth in 0..3usize {
                        let Some(b) = cur_b else {
                            break;
                        };
                        if b <= cur_s + 1 {
                            break;
                        }
                        let inner_s = cur_s + 1 + (next_u(&mut rng) % (b - cur_s - 1));
                        let inner_kind = if depth == 0 {
                            kind
                        } else {
                            kinds[next_u(&mut rng) % kinds.len()]
                        };
                        let iq = OwnerBlockQuery {
                            start: inner_s,
                            end: b,
                            slice_id: sid,
                            opts: OwnerBlockOpts::normal(inner_kind, true),
                        };
                        let i_cached = find_owner_block_view(
                            &mut view,
                            iq,
                            Some(&mut cache),
                            Some(&mut gcache),
                        );
                        let i_uncached = find_owner_block_view(&mut view, iq, None, None);
                        assert_eq!(
                            i_cached, i_uncached,
                            "5000-trial OwnerBlockCache nested depth={depth} parity mismatch trial={trial} end={b} s={inner_s} kind={inner_kind:?}"
                        );
                        cur_s = inner_s;
                        cur_b = i_cached;
                    }
                }
            }
        }
    }

    #[test]
    fn r17_owner_block_cache_parity_and_perf_tests() {
        // 1. R17-A-CRIT-2 & R17-B-HIGH-1: all 4 cache-poisoning reproducers across all
        //    shrinking prefix lengths, starts, and ControlBarKinds.
        let r17_poison_cases = [
            "if a + if b + if grammar do 1 end + match cond do | _ -> 2 end do 4 end do | _ -> 5 end",
            "match a + match b + match cond do | _ -> 1 end + if grammar do 2 end do | _ -> 3 end do 4 end",
            "if if-let , = match cond do | _ -> 1 end + a do 2 end + if grammar do token a { \"x\" } end do | _ -> 3 end",
            "if match match match match cond do | _ -> 1 end + a do x -> 2 end + a do 3 end + cond do | _ -> 4 end do | _ -> 5 end do 7 end",
        ];
        let kinds = [
            ControlBarKind::Disallow,
            ControlBarKind::Require,
            ControlBarKind::Optional,
        ];
        for (idx, src) in r17_poison_cases.iter().enumerate() {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let sid = 17_000 + idx as u64;
            let mut view = TokenTreeView(&trees);
            for sub_len in (1..=trees.len()).rev() {
                for s in 0..sub_len {
                    for &kind in &kinds {
                        let q = OwnerBlockQuery {
                            start: s,
                            end: sub_len,
                            slice_id: sid,
                            opts: OwnerBlockOpts::normal(kind, true),
                        };
                        let cached = find_owner_block_view(
                            &mut view,
                            q,
                            Some(&mut cache),
                            Some(&mut gcache),
                        );
                        let uncached = find_owner_block_view(&mut view, q, None, None);
                        assert_eq!(
                            cached, uncached,
                            "R17-A-CRIT-2/B-HIGH-1 parity mismatch case={idx} sub_len={sub_len} s={s} kind={kind:?} src={src:?}"
                        );
                    }
                }
            }
        }

        // 2. R17-B-MED-1: `handle_unclosed_len` and `handle_with_none_len` must not cache
        //    past a `with =` / `with ::` or `grammar with do ... end` reinterpretation boundary.
        {
            let src1 = "if-let handle a else b with = 1 do 2 end";
            let trees1 = read_line(src1);
            let mut cache1 = super::super::OwnerBlockCache::default();
            let mut gcache1 = Default::default();
            let mut view1 = TokenTreeView(&trees1);
            let q_full = OwnerBlockQuery {
                start: 1,
                end: trees1.len(),
                slice_id: 17_100,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            assert_eq!(
                find_owner_block_view(&mut view1, q_full, Some(&mut cache1), Some(&mut gcache1)),
                find_owner_block_view(&mut view1, q_full, None, None)
            );
            let q_sub = OwnerBlockQuery {
                start: 1,
                end: 6,
                slice_id: 17_100,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            assert_eq!(
                find_owner_block_view(&mut view1, q_sub, Some(&mut cache1), Some(&mut gcache1)),
                find_owner_block_view(&mut view1, q_sub, None, None),
                "R17-B-MED-1 handle_unclosed_len with = mismatch"
            );
            let _ = ensure_owner_jumps(&mut cache1, &view1, 17_101, trees1.len());
            let _ = find_matching_with_view(&mut view1, 1, trees1.len(), 17_101, &mut cache1, &mut gcache1);
            let mut fresh_c = super::super::OwnerBlockCache::default();
            let mut fresh_g = Default::default();
            let _ = ensure_owner_jumps(&mut fresh_c, &view1, 17_102, 6);
            assert_eq!(
                find_matching_with_view(&mut view1, 1, 6, 17_101, &mut cache1, &mut gcache1),
                find_matching_with_view(&mut view1, 1, 6, 17_102, &mut fresh_c, &mut fresh_g),
                "R17-B-MED-1 find_matching_with_view with = mismatch"
            );

            let src2 = "handle grammar with do 1 end";
            let trees2 = read_line(src2);
            let mut cache2 = super::super::OwnerBlockCache::default();
            let mut gcache2 = Default::default();
            let mut view2 = TokenTreeView(&trees2);
            let q2_full = OwnerBlockQuery {
                start: 0,
                end: trees2.len(),
                slice_id: 17_110,
                opts: OwnerBlockOpts::normal(ControlBarKind::Require, false),
            };
            assert_eq!(
                find_owner_block_view(&mut view2, q2_full, Some(&mut cache2), Some(&mut gcache2)),
                find_owner_block_view(&mut view2, q2_full, None, None)
            );
            let q2_sub = OwnerBlockQuery {
                start: 0,
                end: 3,
                slice_id: 17_110,
                opts: OwnerBlockOpts::normal(ControlBarKind::Require, false),
            };
            assert_eq!(
                find_owner_block_view(&mut view2, q2_sub, Some(&mut cache2), Some(&mut gcache2)),
                find_owner_block_view(&mut view2, q2_sub, None, None),
                "R17-B-MED-1 handle grammar with do ... end owner mismatch"
            );
            let _ = ensure_owner_jumps(&mut cache2, &view2, 17_111, trees2.len());
            let _ = find_matching_with_view(&mut view2, 0, trees2.len(), 17_111, &mut cache2, &mut gcache2);
            let mut fresh_c2 = super::super::OwnerBlockCache::default();
            let mut fresh_g2 = Default::default();
            let _ = ensure_owner_jumps(&mut fresh_c2, &view2, 17_112, 3);
            assert_eq!(
                find_matching_with_view(&mut view2, 0, 3, 17_111, &mut cache2, &mut gcache2),
                find_matching_with_view(&mut view2, 0, 3, 17_112, &mut fresh_c2, &mut fresh_g2),
                "R17-B-MED-1 find_matching_with_view grammar with mismatch"
            );
        }

        // 3. R17-B-LOW-2: `find_bind_eq_idx` skips pipe-lambda arrows `|> z ->` / `|?> z ->`.
        {
            for src in [
                "if-let x where x |> z -> z > 0 = grammar do 1 end",
                "if-let x where x |?> z -> z > 0 = grammar do 1 end",
            ] {
                let trees = read_line(src);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let mut view = TokenTreeView(&trees);
                let out = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: 17_120,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
                // `if-let` binds `=` and owns `do 1 end`, so `grammar` is NOT a standalone form.
                assert!(
                    out.grammar_forms.is_empty(),
                    "R17-B-LOW-2: `if-let` with pipe-lambda in guard must find `=` and own `do 1 end`: {src:?} got {:?}",
                    out.grammar_forms
                );
            }
        }

        // 4. R17-A-HIGH-4: 2,000-trial `OwnerStopMode::CondBind` cached vs uncached parity fuzzer
        //    covering BOTH `stop_at_guard_arrow = false` and `true`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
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
                "::",
                "x",
                "do 1 end",
                "do | _ -> 1 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0xC0AD_B1AD_1717_9999;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 4 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 17_200 + trial as u64;
                let mut view = TokenTreeView(&trees);
                for &sub_len in &[len, (len * 3) / 4, len / 2] {
                    if sub_len == 0 {
                        continue;
                    }
                    for &guard_arrow in &[false, true] {
                        for _ in 0..2 {
                            let s = next_u(&mut rng) % sub_len;
                            let q = OwnerBlockQuery {
                                start: s,
                                end: sub_len,
                                slice_id: sid,
                                opts: OwnerBlockOpts::cond_bind(guard_arrow),
                            };
                            let cached = find_owner_block_view(
                                &mut view,
                                q,
                                Some(&mut cache),
                                Some(&mut gcache),
                            );
                            let uncached = find_owner_block_view(&mut view, q, None, None);
                            assert_eq!(
                                cached, uncached,
                                "2000-trial CondBind parity mismatch trial={trial} sub_len={sub_len} s={s} guard_arrow={guard_arrow}"
                            );
                        }
                    }
                }
            }
        }

        // 5. R17-A-HIGH-3: 2,000-trial differential parity fuzzer for `next_exposed_split_in`
        //    vs brute-force statement splitter across nested/straddling `handle ... with`, `else`,
        //    `.else`, `with =`, `grammar with do ... end`, and `;`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "handle",
                "restart",
                "with",
                "else",
                ".",
                "=",
                "::",
                "grammar",
                "a",
                "do 1 end",
                "do | _ -> 1 end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x5911_7E57_1717_4242;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 4 + (next_u(&mut rng) % 16);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 17_500 + trial as u64;
                ensure_exposed_stmt_splits(&mut view, sid, &mut cache, &mut gcache);
                for _ in 0..3 {
                    let a = next_u(&mut rng) % len;
                    let b = a + 1 + (next_u(&mut rng) % (len - a));
                    // Reference brute-force enqueue (completely independent of OwnerJumpTable):
                    let mut ref_segs: Vec<(usize, usize)> = Vec::new();
                    let mut seg_start = a;
                    let mut k = a;
                    while k < b {
                        let prev_is_dot = k > seg_start && view.op_str(k - 1) == Some(".");
                        let next_is_field_op =
                            k + 1 < b && matches!(view.op_str(k + 1), Some("=" | "::"));
                        if !prev_is_dot && !next_is_field_op {
                            match view.iden_str(k) {
                                Some("handle" | "restart") => {
                                    let mut depth = 1usize;
                                    let mut j = k + 1;
                                    let mut matched_w = None;
                                    while j < b {
                                        let j_dot = j > k + 1 && view.op_str(j - 1) == Some(".");
                                        let j_fop = j + 1 < b
                                            && matches!(view.op_str(j + 1), Some("=" | "::"));
                                        if !j_dot && !j_fop {
                                            match view.iden_str(j) {
                                                Some("grammar") => {
                                                    if let Some(gb) = grammar_header_block_idx_view(
                                                        &mut view,
                                                        j,
                                                        b,
                                                        99_000,
                                                        None,
                                                    ) {
                                                        j = gb + 1;
                                                        continue;
                                                    }
                                                }
                                                Some("handle" | "restart") => depth += 1,
                                                Some("with") => {
                                                    depth -= 1;
                                                    if depth == 0 {
                                                        matched_w = Some(j);
                                                        break;
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                        j += 1;
                                    }
                                    if let Some(w) = matched_w {
                                        k = w + 1;
                                        continue;
                                    }
                                }
                                Some("else") => {
                                    if k > seg_start {
                                        ref_segs.push((seg_start, k));
                                    }
                                    seg_start = k + 1;
                                }
                                _ => {}
                            }
                        }
                        k += 1;
                    }
                    if seg_start < b {
                        ref_segs.push((seg_start, b));
                    }
                    // Fast `enqueue_cond_stmts`:
                    let mut ctx = ResolveCondState {
                        opts: ResolveCondOpts {
                            slice_id: sid,
                            hard_comma: false,
                            check_cond_bind_prev: false,
                            in_arm_block: false,
                        },
                        owner_cache: &mut cache,
                        grammar_cache: &mut gcache,
                        worklist: Vec::new(),
                        out: ResolveCondOut::default(),
                    };
                    enqueue_cond_stmts(&mut view, a, b, &mut ctx);
                    // Only compare when `a == 0 || view.op_str(a - 1) != Some(".")` (real call precondition)
                    // and `!(b < len && op_str(b) == Some("=" | "::") && iden_str(b - 1) == Some("else"))`.
                    let real_start = a == 0 || view.op_str(a - 1) != Some(".");
                    let else_cut_field = b < len
                        && matches!(view.op_str(b), Some("=" | "::"))
                        && view.iden_str(b - 1) == Some("else");
                    if real_start && !else_cut_field {
                        assert_eq!(
                            ctx.worklist, ref_segs,
                            "R17-A-HIGH-3 enqueue_cond_stmts mismatch trial={trial} range={a}..{b}"
                        );
                    }
                }
            }
        }

        // 6. R17-A-HIGH-2, HIGH-3, HIGH-4, HIGH-5: < 20 KB O(N) perf tests in control.rs.
        let r17_dos_resolve: &[(&str, String)] = &[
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
                "R17-A-HIGH-3 handle-else-with",
                format!(
                    "{}{}{}",
                    "if ".repeat(500),
                    "handle a else b with do | _ -> 1 end ".repeat(400),
                    "do end ".repeat(500)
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
            (
                "R17-A-HIGH-5 comma-popped gadget",
                format!(
                    "{}if if grammar do end , 1 do end {}{}",
                    "if grammar do end ".repeat(220),
                    "cond ".repeat(2000),
                    "if grammar do end do end ".repeat(220)
                ),
            ),
            (
                "R17-A-HIGH-2 nested where-if-let",
                format!(
                    "{}{}{}",
                    "if where if-let ".repeat(400),
                    "cond ".repeat(2000),
                    "do end ".repeat(400)
                ),
            ),
        ];
        for (idx, (label, payload)) in r17_dos_resolve.iter().enumerate() {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB");
            let trees = read_line(payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 17_900 + idx as u64,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "{label} resolve_cond_and_grammar_exact took {:?}",
                t0.elapsed()
            );
        }

        // Also verify R17-A-HIGH-5 direct `find_owner_block` loop (Parser path).
        {
            let h5 = format!(
                "{}if if grammar do end if grammar do end do end do end do end {}{}",
                "if grammar do end ".repeat(220),
                "cond ".repeat(2000),
                "if grammar do end do end ".repeat(220)
            );
            let trees = read_line(&h5);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut cur_end = trees.len();
            for (i, t) in trees.iter().enumerate() {
                if matches!(&t.item, TokenTree::Iden(s) if s == "if") && i + 1 < cur_end {
                    if let Some(b) = find_owner_block(
                        &trees[..cur_end],
                        i + 1,
                        false,
                        17_950,
                        Some(&mut cache),
                        Some(&mut gcache),
                    ) {
                        cur_end = b;
                    }
                }
            }
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "R17-A-HIGH-5 direct find_owner_block took {:?}",
                t0.elapsed()
            );
        }

        // Verify R17-A-HIGH-4 Way A, Way B, and tentative-before-else directly on `OwnerStopMode::CondBind`.
        for (idx, payload) in [
            format!("{}1 {}", "if-let x = ".repeat(1050), "do end ".repeat(1050)),
            format!("{}else 1", "if-let x = ".repeat(1700)),
            format!(
                "{}{}else 1",
                "if-let x = grammar do end ".repeat(400),
                "cond ".repeat(1500)
            ),
        ]
        .iter()
        .enumerate()
        {
            assert!(payload.len() < 20_000, "R17-A-HIGH-4 payload {idx} < 20 KB");
            let trees = read_line(payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            for (i, t) in trees.iter().enumerate() {
                if matches!(&t.item, TokenTree::Op(op, _) if op == "=") && i + 1 < trees.len() {
                    let _ = find_owner_block_view(
                        &mut view,
                        OwnerBlockQuery {
                            start: i + 1,
                            end: trees.len(),
                            slice_id: 17_960 + idx as u64,
                            opts: OwnerBlockOpts::cond_bind(false),
                        },
                        Some(&mut cache),
                        Some(&mut gcache),
                    );
                }
            }
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(500),
                "R17-A-HIGH-4 CondBind payload {idx} took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn r18_owner_block_cache_parity_and_perf_tests() {
        // 1. R18-B-HIGH-2: exact 18-token `resolve_tentative_top` `!top_accepts` under-invalidation
        //    reproducer (`cached == uncached == Some(17)` across all starts, kinds, and prefixes).
        {
            let repro = "match match match cond do | _ -> 0 end + if grammar do 1 end do | _ -> 2 end + match match cond do | _ -> 3 end x do y -> 4 end do 5 end";
            let trees = read_line(repro);
            assert_eq!(trees.len(), 18, "exact 18-token R18-B-HIGH-2 reproducer");
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let _ = find_owner_block(&trees, 1, true, 18_001, Some(&mut cache), Some(&mut gcache));
            let cached =
                find_owner_block(&trees, 7, false, 18_001, Some(&mut cache), Some(&mut gcache));
            let uncached = find_owner_block(&trees, 7, false, 18_001, None, None);
            assert_eq!(cached, uncached, "R18-B-HIGH-2 cached vs uncached mismatch at s=7");
            assert_eq!(cached, Some(17), "R18-B-HIGH-2 must return Some(17)");

            let mut full_cache = super::super::OwnerBlockCache::default();
            let mut full_gc = Default::default();
            for sub_len in (1..=trees.len()).rev() {
                let mut view = TokenTreeView(&trees[..sub_len]);
                for s in 0..sub_len {
                    for &kind in &[
                        ControlBarKind::Disallow,
                        ControlBarKind::Require,
                        ControlBarKind::Optional,
                    ] {
                        let c = find_owner_block_view(
                            &mut view,
                            OwnerBlockQuery {
                                start: s,
                                end: sub_len,
                                slice_id: 18_002,
                                opts: OwnerBlockOpts::normal(kind, true),
                            },
                            Some(&mut full_cache),
                            Some(&mut full_gc),
                        );
                        let u = find_owner_block_view(
                            &mut view,
                            OwnerBlockQuery {
                                start: s,
                                end: sub_len,
                                slice_id: 18_002,
                                opts: OwnerBlockOpts::normal(kind, true),
                            },
                            None,
                            None,
                        );
                        assert_eq!(
                            c, u,
                            "R18-B-HIGH-2 full-prefix mismatch sub_len={sub_len} s={s} kind={kind:?}"
                        );
                    }
                }
            }
        }

        // 2. R18-A-HIGH-2: 2,000-trial differential parity fuzzer including `needs_expr = false`
        //    owners (`module`, `impl`, `trait`, `handler`, `on-effect`, `handle ... with`, `actions`).
        {
            struct TraitImplView<'a>(&'a [Spanned<TokenTree>]);
            impl OwnerTokenView for TraitImplView<'_> {
                fn len(&self) -> usize {
                    self.0.len()
                }
                fn is_block(&self, idx: usize) -> bool {
                    TokenTreeView(self.0).is_block(idx)
                }
                fn block_starts_with_bar(&mut self, idx: usize) -> bool {
                    TokenTreeView(self.0).block_starts_with_bar(idx)
                }
                fn block_can_be_match_arms(&mut self, idx: usize) -> bool {
                    TokenTreeView(self.0).block_can_be_match_arms(idx)
                }
                fn block_is_eligible_grammar(&mut self, idx: usize) -> bool {
                    TokenTreeView(self.0).block_is_eligible_grammar(idx)
                }
                fn iden_str(&self, idx: usize) -> Option<&str> {
                    match self.0.get(idx).map(|t| &t.item) {
                        Some(TokenTree::Iden(s)) => Some(s.as_str()),
                        _ => None,
                    }
                }
                fn op_str(&self, idx: usize) -> Option<&str> {
                    match self.0.get(idx).map(|t| &t.item) {
                        Some(TokenTree::Op(op, _)) => Some(op.as_str()),
                        _ => None,
                    }
                }
                fn is_block_prefix(&self, idx: usize) -> bool {
                    TokenTreeView(self.0).is_block_prefix(idx)
                }
                fn is_label_or_iden(&self, idx: usize) -> bool {
                    TokenTreeView(self.0).is_label_or_iden(idx)
                }
                fn is_actions_dot(&self, idx: usize) -> bool {
                    TokenTreeView(self.0).is_actions_dot(idx)
                }
                fn has_trait_impl_owners(&self) -> bool {
                    true
                }
            }

            let vocab: Vec<Spanned<TokenTree>> = [
                "module",
                "impl",
                "trait",
                "handler",
                "on-effect",
                "handle",
                "with",
                "actions",
                "for",
                "if",
                "match",
                "when-pipe",
                "grammar",
                "cond",
                "x",
                ",",
                "=",
                "do 1 end",
                "do | _ -> 1 end",
                "do y -> 2 end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x18A2_B007_CAFE_1234;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 6 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 18_100 + trial as u64;
                let mut cur_end = len;
                for _ in 0..6 {
                    if cur_end == 0 {
                        break;
                    }
                    let mut view = TraitImplView(&trees[..cur_end]);
                    let s = next_u(&mut rng) % cur_end;
                    let kind = match next_u(&mut rng) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let needs_expr = (next_u(&mut rng) & 1) != 0;
                    let opts = OwnerBlockOpts::normal(kind, needs_expr);
                    let c = find_owner_block_view(
                        &mut view,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        Some(&mut cache),
                        Some(&mut gcache),
                    );
                    let u = find_owner_block_view(
                        &mut view,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        None,
                        None,
                    );
                    assert_eq!(
                        c, u,
                        "R18 2000-trial needs_expr={needs_expr} parity mismatch trial={trial} end={cur_end} s={s} kind={kind:?}"
                    );
                    if (next_u(&mut rng) % 3) == 0 && cur_end > 1 {
                        cur_end = 1 + (next_u(&mut rng) % (cur_end - 1));
                    }
                }
            }
        }

        // 3. R18-A-HIGH-5: 2,000-trial randomized `find_where_guard_end` cached vs uncached parity fuzzer.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "where",
                "if-let",
                "when-match",
                "=",
                "->",
                "|>",
                "|?>",
                "else",
                ".",
                "::",
                ",",
                "a",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x18A5_BEEF_9999_7777;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 5 + (next_u(&mut rng) % 16);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let sid = 18_500 + trial as u64;
                let _ = ensure_owner_jumps(&mut cache, &view, sid, len);
                let mut cur_end = len;
                for _ in 0..6 {
                    let s = next_u(&mut rng) % cur_end;
                    let stop_at_arrow = (next_u(&mut rng) & 1) == 0;
                    let cached = find_where_guard_end(
                        &view,
                        s,
                        cur_end,
                        sid,
                        false,
                        stop_at_arrow,
                        &mut cache,
                    );
                    let mut fresh = super::super::OwnerBlockCache::default();
                    let _ = ensure_owner_jumps(&mut fresh, &view, sid, cur_end);
                    let uncached = find_where_guard_end(
                        &view,
                        s,
                        cur_end,
                        sid,
                        false,
                        stop_at_arrow,
                        &mut fresh,
                    );
                    assert_eq!(
                        cached, uncached,
                        "R18 2000-trial find_where_guard_end mismatch trial={trial} end={cur_end} s={s} stop_arrow={stop_at_arrow}"
                    );
                    if (next_u(&mut rng) % 3) == 0 && cur_end > 1 {
                        cur_end = 1 + (next_u(&mut rng) % (cur_end - 1));
                    }
                }
            }
        }

        // 4. R18-A-HIGH-2 / HIGH-3 / HIGH-4 / HIGH-5: < 20 KB O(N) perf verification in control.rs.
        let r18_dos: &[(&str, String)] = &[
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
        for (idx, (label, payload)) in r18_dos.iter().enumerate() {
            assert!(payload.len() < 20_000, "{label} payload < 20 KB");
            let trees = read_line(payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 18_900 + idx as u64,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "{label} resolve_cond_and_grammar_exact took {:?}",
                t0.elapsed()
            );
        }
    }

    #[test]
    fn r19_owner_block_cache_parity_and_perf_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r19_ctrl>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };

        // 1. R19-B-HIGH-3: exact 13-token `where_none_after` reproducer (constructed directly
        //    so `B2` is immediately followed by `=`, plus source form with `B2 + 0 = 3`).
        {
            let b1 = read_line("do | _ -> 1 end").remove(0);
            let b2 = read_line("do | _ -> 2 end").remove(0);
            let b3 = read_line("do | _ -> 4 end").remove(0);
            let sp = b1.span.clone();
            let id = |s: &str| Spanned::new(TokenTree::Iden(s.into()), sp.clone());
            let eq = Spanned::new(
                TokenTree::Op("=".into(), crate::construct::token::OpSpacing::Spaced),
                sp.clone(),
            );
            let lit3 = Spanned::new(TokenTree::Lit(Lit::Integer(3)), sp.clone());
            let trees = vec![
                id("where"),
                id("handle"),
                id("if-let"),
                id("x"),
                id("with"),
                b1,
                id("where"),
                id("match"),
                id("cond"),
                b2,
                eq,
                lit3,
                b3,
            ];
            assert_eq!(trees.len(), 13, "expected 13 top-level token trees");
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let out = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 19_001,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            assert!(
                out.cond_forms.is_empty(),
                "R19-B-HIGH-3: `match` must claim B2 so cond_forms is empty, got {:?}",
                out.cond_forms
            );
            assert!(
                out.arm_blocks.contains(&9),
                "R19-B-HIGH-3: B2 (idx 9) must be marked as match arm block, got {:?}",
                out.arm_blocks
            );

            // Also verify valid lexed/read source form where `end` is not immediately before `=`.
            let src2 = "where handle if-let x with do | _ -> 1 end where match cond do | _ -> 2 end + 0 = 3 do | _ -> 4 end";
            let trees2 = read_line(src2);
            let mut view2 = TokenTreeView(&trees2);
            let mut cache2 = super::super::OwnerBlockCache::default();
            let mut gcache2 = Default::default();
            let out2 = resolve_cond_and_grammar_exact(
                &mut view2,
                ResolveCondOpts {
                    slice_id: 19_004,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache2,
                &mut gcache2,
            );
            assert!(
                out2.cond_forms.is_empty(),
                "R19-B-HIGH-3 source form: cond_forms must be empty, got {:?}",
                out2.cond_forms
            );
            assert!(
                out2.arm_blocks.contains(&9),
                "R19-B-HIGH-3 source form: B2 (idx 9) must be in arm_blocks, got {:?}",
                out2.arm_blocks
            );
        }

        // 2. R19-B-MED-1: `if if handle with = 1` across `end = 6 -> 6 -> 4`.
        {
            let trees = read_line("if if handle with = 1");
            assert_eq!(trees.len(), 6);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            for &(s, end) in &[(1usize, 6usize), (2, 6), (1, 4), (2, 4)] {
                let mut v1 = TokenTreeView(&trees);
                let cached = find_owner_block_view(
                    &mut v1,
                    OwnerBlockQuery {
                        start: s,
                        end,
                        slice_id: 19_002,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
                    },
                    Some(&mut cache),
                    Some(&mut gcache),
                );
                let mut v2 = TokenTreeView(&trees);
                let uncached = find_owner_block_view(
                    &mut v2,
                    OwnerBlockQuery {
                        start: s,
                        end,
                        slice_id: 19_002,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
                    },
                    None,
                    None,
                );
                assert_eq!(cached, uncached, "R19-B-MED-1 owner mismatch s={s} end={end}");
            }
            let mut v1 = TokenTreeView(&trees);
            let mut fcache = super::super::OwnerBlockCache::default();
            let mut fgcache = Default::default();
            assert_eq!(
                find_matching_with_view(&mut v1, 2, 6, 19_003, &mut fcache, &mut fgcache),
                None
            );
            assert_eq!(
                find_matching_with_view(&mut v1, 2, 4, 19_003, &mut fcache, &mut fgcache),
                Some(3),
                "R19-B-MED-1: shrinking end to 4 must expose trailing `with` at idx 3"
            );
        }

        // 3. R19-A-LOW-1: `actions A for G do | _ -> 1 end` rejected by `is_actions_header`
        //    and `Parser::actions_header_block_idx`.
        {
            let trees = read_line("actions A for G do | _ -> 1 end");
            let mut view = TokenTreeView(&trees);
            assert!(
                !view.is_actions_header(0, trees.len()),
                "R19-A-LOW-1: `is_actions_header` must reject bar-led block"
            );
            assert!(
                super::super::Parser::actions_header_block_idx(&trees, 0).is_none(),
                "R19-A-LOW-1: `Parser::actions_header_block_idx` must reject bar-led block"
            );
        }

        // 4. 5,000-trial `OwnerBlockCache` + `find_matching_with_view` shrinking-`end` parity fuzzer
        //    biased toward `handle`/`restart`/`with`/`=`/`::`/`grammar`/`,`/`if-let`/`if`/`match`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "handle",
                "restart",
                "with",
                "if-let",
                "if",
                "match",
                "when-pipe",
                "cond",
                "grammar",
                "where",
                "else",
                "=",
                "::",
                ",",
                "->",
                ".",
                "do 1 end",
                "do | _ -> 1 end",
                "do x -> x end",
                "a",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x1919_A1B2_C3D4_E5F6;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..5_000usize {
                let len = 6 + (next_u(&mut rng) % 16);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 19_100 + trial as u64;
                let mut cur_end = len;
                for _ in 0..6 {
                    let s = next_u(&mut rng) % cur_end;
                    let kind = match next_u(&mut rng) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let needs_expr = (next_u(&mut rng) & 1) == 0;
                    let stop_mode = match next_u(&mut rng) % 4 {
                        0 => OwnerStopMode::CondBind {
                            stop_at_guard_arrow: true,
                        },
                        1 => OwnerStopMode::CondBind {
                            stop_at_guard_arrow: false,
                        },
                        _ => OwnerStopMode::Normal,
                    };
                    let opts = if stop_mode == OwnerStopMode::Normal {
                        OwnerBlockOpts::normal(kind, needs_expr)
                    } else {
                        OwnerBlockOpts {
                            outer_kind: ControlBarKind::Disallow,
                            needs_expr: true,
                            stop_mode,
                            check_cond_bind_prev: false,
                        }
                    };
                    let mut v1 = TokenTreeView(&trees);
                    let cached = find_owner_block_view(
                        &mut v1,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        Some(&mut cache),
                        Some(&mut gcache),
                    );
                    let mut v2 = TokenTreeView(&trees);
                    let uncached = find_owner_block_view(
                        &mut v2,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        None,
                        None,
                    );
                    assert_eq!(
                        cached, uncached,
                        "R19 5000-trial OwnerBlockCache mismatch trial={trial} end={cur_end} s={s}"
                    );
                    if matches!(v1.iden_str(s), Some("handle" | "restart")) {
                        let mut v3 = TokenTreeView(&trees);
                        let cmw = find_matching_with_view(
                            &mut v3,
                            s,
                            cur_end,
                            sid,
                            &mut cache,
                            &mut gcache,
                        );
                        let mut fresh_c = super::super::OwnerBlockCache::default();
                        let mut fresh_g = Default::default();
                        let mut v4 = TokenTreeView(&trees);
                        let umw = find_matching_with_view(
                            &mut v4,
                            s,
                            cur_end,
                            sid,
                            &mut fresh_c,
                            &mut fresh_g,
                        );
                        assert_eq!(
                            cmw, umw,
                            "R19 5000-trial find_matching_with_view mismatch trial={trial} end={cur_end} s={s}"
                        );
                    }
                    if (next_u(&mut rng) % 2) == 0 && cur_end > 1 {
                        // Prefer shrinking directly onto a `with` boundary when present.
                        let next_e = (1..cur_end)
                            .rev()
                            .find(|&p| {
                                matches!(&trees[p - 1].item, TokenTree::Iden(w) if w == "with")
                            })
                            .unwrap_or_else(|| 1 + (next_u(&mut rng) % (cur_end - 1)));
                        cur_end = next_e;
                    }
                }
            }

            // Additional 5,000-trial high-density fuzzer targeting `tentative_req_range`,
            // `bar_event_peaks`, `non_bar_lowest_h_peaks`, and `resolve_tentative_top`
            // definite/truncated caching under shrinking `end`.
            let dense_vocab: Vec<Spanned<TokenTree>> = [
                "if",
                "match",
                "when-pipe",
                "cond",
                "grammar",
                ",",
                "do 1 end",
                "do 1 end",
                "do | _ -> 1 end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng2: u64 = 0x1919_D3E5_5555_AAAA;
            for trial in 0..5_000usize {
                let len = 6 + (next_u(&mut rng2) % 14);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(dense_vocab[next_u(&mut rng2) % dense_vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 29_100 + trial as u64;
                let mut cur_end = len;
                for _ in 0..6 {
                    let s = next_u(&mut rng2) % cur_end;
                    let kind = match next_u(&mut rng2) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let opts = OwnerBlockOpts::normal(kind, true);
                    let mut v1 = TokenTreeView(&trees);
                    let cached = find_owner_block_view(
                        &mut v1,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        Some(&mut cache),
                        Some(&mut gcache),
                    );
                    let mut v2 = TokenTreeView(&trees);
                    let uncached = find_owner_block_view(
                        &mut v2,
                        OwnerBlockQuery {
                            start: s,
                            end: cur_end,
                            slice_id: sid,
                            opts,
                        },
                        None,
                        None,
                    );
                    assert_eq!(
                        cached, uncached,
                        "R19 5000-trial dense OwnerBlockCache mismatch trial={trial} end={cur_end} s={s} kind={kind:?}"
                    );
                    if (next_u(&mut rng2) % 2) == 0 && cur_end > 1 {
                        cur_end = 1 + (next_u(&mut rng2) % (cur_end - 1));
                    }
                }
            }
        }

        // 5. R19-A-HIGH-1 & R19-A-HIGH-2: < 20 KB O(N) CPU + O(N) heap DoS regressions.
        let r19_dos: &[(&str, String)] = &[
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
            (
                "R19-A-HIGH-2 tentative if arrows",
                format!(
                    "{}if {}{}",
                    "if match cond do|end grammar do end ".repeat(220),
                    "-> ".repeat(3500),
                    "do end ".repeat(221)
                ),
            ),
            (
                "R19-A-HIGH-2 pure 440 tentative if-match",
                format!(
                    "{}{}",
                    "if match cond do|end grammar do end ".repeat(440),
                    "do end ".repeat(440)
                ),
            ),
        ];
        for (idx, (label, payload)) in r19_dos.iter().enumerate() {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            let trees = read_line(payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 19_900 + idx as u64,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(250),
                "{label} resolve_cond_and_grammar_exact took {:?}",
                t0.elapsed()
            );
            assert!(
                cache.full.len() <= trees.len() * 6,
                "{label} cache.full heap blowup: {} entries for {} tokens",
                cache.full.len(),
                trees.len()
            );
        }

        // Range-scoped OwnerJumpTable parity across reverse-start and distinct-slice_id
        // high-start sub-slices (`Cursor::at(&trees[..end], start)` pattern).
        let rs_trees = read_line(&format!(
            "{}if x do 1 end",
            "if a do 1 end , ".repeat(400)
        ));
        let mut rs_view = TokenTreeView(&rs_trees);
        let mut rs_cache = super::super::OwnerBlockCache::default();
        let mut rs_gcache = Default::default();
        // Same slice_id queried from high start down to 0 (triggers base->0 rebuild at most once).
        for &(s, e) in &[
            (rs_trees.len() - 40, rs_trees.len()),
            (rs_trees.len() - 80, rs_trees.len()),
            (0, rs_trees.len()),
        ] {
            let q = OwnerBlockQuery {
                start: s,
                end: e,
                slice_id: 19_950,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let c = find_owner_block_view(&mut rs_view, q, Some(&mut rs_cache), Some(&mut rs_gcache));
            let u = find_owner_block_view(&mut rs_view, q, None, None);
            assert_eq!(c, u, "range-scoped OwnerJumpTable mismatch at ({s}..{e})");
        }
        // Distinct slice_id per short tail sub-slice must remain O(N) without O(N^2) jump builds.
        #[cfg(feature = "std")]
        let t_sub = std::time::Instant::now();
        let mut sub_cache = super::super::OwnerBlockCache::default();
        let mut sub_gcache = Default::default();
        for (idx, chunk_start) in (0..rs_trees.len()).step_by(4).enumerate() {
            let chunk_end = (chunk_start + 4).min(rs_trees.len());
            let q = OwnerBlockQuery {
                start: chunk_start,
                end: chunk_end,
                slice_id: 20_000 + idx as u64,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let _ = find_owner_block_view(
                &mut rs_view,
                q,
                Some(&mut sub_cache),
                Some(&mut sub_gcache),
            );
        }
        #[cfg(feature = "std")]
        assert!(
            t_sub.elapsed() < std::time::Duration::from_millis(50),
            "distinct-slice_id tail sub-slice queries took {:?}",
            t_sub.elapsed()
        );
    }

    #[test]
    fn r20_control_remediation_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r20_ctrl>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };

        // 1. R20-B-HIGH-1: `.grammar with <Block>` must not trigger grammar reinterpretation
        //    in `handle_with_end_reinterpreted`.
        {
            let trees = read_line("handle handle x . grammar with do end with = 1");
            assert_eq!(trees.len(), 10, "expected 10 top-level tokens");
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let mut v = TokenTreeView(&trees);
            assert_eq!(
                find_matching_with_view(&mut v, 0, 10, 20_001, &mut cache, &mut gcache),
                None
            );
            let cached_8 = find_matching_with_view(&mut v, 0, 8, 20_001, &mut cache, &mut gcache);
            let mut fresh_c = super::super::OwnerBlockCache::default();
            let mut fresh_g = Default::default();
            let uncached_8 =
                find_matching_with_view(&mut v, 0, 8, 20_001, &mut fresh_c, &mut fresh_g);
            assert_eq!(uncached_8, Some(7), "uncached must match trailing with at idx 7");
            assert_eq!(cached_8, uncached_8, "R20-B-HIGH-1 cached vs uncached mismatch");

            for &(s, end) in &[(0usize, 10usize), (1, 10), (0, 8), (1, 8)] {
                let q = OwnerBlockQuery {
                    start: s,
                    end,
                    slice_id: 20_002,
                    opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
                };
                let mut v1 = TokenTreeView(&trees);
                let c = find_owner_block_view(&mut v1, q, Some(&mut cache), Some(&mut gcache));
                let mut v2 = TokenTreeView(&trees);
                let u = find_owner_block_view(&mut v2, q, None, None);
                assert_eq!(c, u, "R20-B-HIGH-1 owner mismatch s={s} end={end}");
            }
        }

        // 2. R20-A-HIGH-1: < 20 KB O(N) `find_where_guard_end` DoS regressions (`if-let = 1`
        //    and `else = 1`) + 2,000-trial boundary-reinterp parity fuzzer.
        for (idx, (label, payload)) in [
            (
                "R20-A-HIGH-1 where if-let = 1",
                format!(
                    "if-let x where {}if-let = 1 cond do | _ -> 1 end",
                    "where ".repeat(3195)
                ),
            ),
            (
                "R20-A-HIGH-1 where else = 1",
                format!(
                    "if-let x where {}else = 1 cond do | _ -> 1 end",
                    "where ".repeat(3195)
                ),
            ),
        ]
        .iter()
        .enumerate()
        {
            assert!(
                payload.len() < 20_000,
                "{label} payload < 20 KB ({} bytes)",
                payload.len()
            );
            let trees = read_line(payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 20_100 + idx as u64,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "{label} took {:?}",
                t0.elapsed()
            );
        }

        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "where",
                "else",
                "if-let",
                "when-match",
                "=",
                "::",
                ".",
                "->",
                "|>",
                "|?>",
                "a",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x20A1_E15E_BEEF_1234;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 6 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len + 2);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                // Bias tail with `else =` or `if-let =` / `else ::` boundary patterns.
                let tail_kw = match next_u(&mut rng) % 3 {
                    0 => &vocab[1], // else
                    1 => &vocab[2], // if-let
                    _ => &vocab[3], // when-match
                };
                let tail_op = if (next_u(&mut rng) & 1) == 0 {
                    &vocab[4] // =
                } else {
                    &vocab[5] // ::
                };
                trees.push(tail_kw.clone());
                trees.push(tail_op.clone());

                let view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let sid = 20_200 + trial as u64;
                let _ = ensure_owner_jumps(&mut cache, &view, sid, trees.len());
                // Exercise shrinking ends including directly before `=`/`::`.
                let ends = [trees.len(), trees.len() - 1, trees.len() - 2];
                for &cur_end in &ends {
                    for _ in 0..4 {
                        let s = next_u(&mut rng) % cur_end;
                        let stop_at_arrow = (next_u(&mut rng) & 1) == 0;
                        let cached = find_where_guard_end(
                            &view,
                            s,
                            cur_end,
                            sid,
                            false,
                            stop_at_arrow,
                            &mut cache,
                        );
                        let mut fresh = super::super::OwnerBlockCache::default();
                        let _ = ensure_owner_jumps(&mut fresh, &view, sid, cur_end);
                        let uncached = find_where_guard_end(
                            &view,
                            s,
                            cur_end,
                            sid,
                            false,
                            stop_at_arrow,
                            &mut fresh,
                        );
                        assert_eq!(
                            cached, uncached,
                            "R20 2000-trial find_where_guard_end mismatch trial={trial} end={cur_end} s={s} stop_arrow={stop_at_arrow}"
                        );
                    }
                }
            }
        }

        // 3. R20-A-HIGH-2: 19.37 KB `inplace_tentative` `if` + `match` comma cascade O(N) perf
        //    + subtle comma re-seal after bar mutation parity check.
        {
            let payload = format!(
                "{}{} do end",
                "if match cond do|end grammar do end ".repeat(260),
                ",".repeat(10_000)
            );
            assert!(
                payload.len() < 20_000,
                "R20-A-HIGH-2 payload < 20 KB ({} bytes)",
                payload.len()
            );
            let trees = read_line(&payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 20_900,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R20-A-HIGH-2 comma cascade took {:?}",
                t0.elapsed()
            );

            // Subtle comma re-seal after bar-block mutation of an ancestor `Optional` frame.
            let subtle = read_line(
                "when-pipe grammar do end if grammar do end match cond do | _ -> 1 end , match cond do | _ -> 2 end do | _ -> 3 end , do 4 end",
            );
            let mut scache = super::super::OwnerBlockCache::default();
            let mut sgcache = Default::default();
            for s in 0..subtle.len() {
                for &kind in &[
                    ControlBarKind::Disallow,
                    ControlBarKind::Require,
                    ControlBarKind::Optional,
                ] {
                    let q = OwnerBlockQuery {
                        start: s,
                        end: subtle.len(),
                        slice_id: 20_901,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let mut v1 = TokenTreeView(&subtle);
                    let c = find_owner_block_view(&mut v1, q, Some(&mut scache), Some(&mut sgcache));
                    let mut v2 = TokenTreeView(&subtle);
                    let u = find_owner_block_view(&mut v2, q, None, None);
                    assert_eq!(
                        c, u,
                        "R20-A-HIGH-2 subtle comma re-seal mismatch s={s} kind={kind:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r21_control_remediation_tests() {
        let read_line = |src: &str| -> crate::construct::token::TokenTrees {
            let lexed =
                crate::compiler::lex::Lexer::lex(crate::common::Source::named(src, "<r21_ctrl>"))
                    .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            let TokenTree::Block(lines) = &tree.item else {
                panic!("expected root Block");
            };
            lines[0].item.clone()
        };

        // 1. R21-B-HIGH-1: barless arms accepted after intervening tokens, comma-seal clearing,
        //    and popped-require invalidation on barless arms.
        {
            let m1 = read_line(
                "match cond do | true -> 1 | else -> 0 end + 1 do 2 -> 42; _ -> 0 end",
            );
            assert_eq!(
                find_owner_block(&m1, 1, true, 0, None, None),
                Some(m1.len() - 1),
                "R21-B-HIGH-1: match cond + 1 must own trailing barless arms"
            );

            let m2 = read_line(
                "if grammar do 1 end + match cond do | true -> 1 end , 2 do 1 -> true; _ -> false end do 42 end",
            );
            assert_eq!(
                find_owner_block(&m2, 1, false, 0, None, None),
                Some(m2.len() - 1),
                "R21-B-HIGH-1: barless arms closing match must clear comma_sealed on outer if"
            );

            let pop_inv = read_line("if match cond do | true -> 1 end do 2 end do x -> x end");
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            for s in 0..pop_inv.len() {
                for &kind in &[
                    ControlBarKind::Disallow,
                    ControlBarKind::Require,
                    ControlBarKind::Optional,
                ] {
                    let q = OwnerBlockQuery {
                        start: s,
                        end: pop_inv.len(),
                        slice_id: 21_001,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let mut v1 = TokenTreeView(&pop_inv);
                    let c = find_owner_block_view(&mut v1, q, Some(&mut cache), Some(&mut gcache));
                    let mut v2 = TokenTreeView(&pop_inv);
                    let u = find_owner_block_view(&mut v2, q, None, None);
                    assert_eq!(c, u, "R21 popped_require invalidation mismatch s={s} kind={kind:?}");
                }
            }
        }

        // 2. R21-B-HIGH-3: `find_bind_eq_idx` handles `:: T -> U`, multi-token/curried/thunk
        //    pipe lambdas, and rejects shadowed `if-let where x |> f -> y = ...`.
        {
            for src in [
                "if-let f :: Int -> Int = grammar do 1 end",
                "if-let f :: Int -> Int -> Int = grammar do 1 end",
                "if-let f :: Int -> Int if f 1 == 2 = grammar do 1 end",
                "if-let x if x |> a b -> a + b == 1 = grammar do 1 end",
                "if-let x if x |> a -> b -> a + b == 1 = grammar do 1 end",
                "if-let x if x |> -> 1 = grammar do 1 end",
                "if-let x where x |?> (a, b) -> a == b = grammar do 1 end",
            ] {
                let trees = read_line(src);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let mut view = TokenTreeView(&trees);
                let out = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: 21_010,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
                assert!(
                    out.grammar_forms.is_empty(),
                    "R21-B-HIGH-3: if-let must find `=` and own `do 1 end` on {src:?}, got {:?}",
                    out.grammar_forms
                );
            }

            // Shadowed `if-let where x |> f -> y = match z do a -> a end` must NOT match `=`.
            let shadowed = read_line("| if-let where x |> f -> y = match z do a -> a end");
            let view = TokenTreeView(&shadowed);
            let mut cache = super::super::OwnerBlockCache::default();
            let _ = ensure_owner_jumps(&mut cache, &view, 21_011, shadowed.len());
            assert_eq!(
                find_bind_eq_idx(&view, 1, shadowed.len(), 21_011, false, &mut cache),
                None,
                "R21-B-HIGH-3: shadowed `if-let where` must not bind `=` across `->`"
            );

            // Adversarial < 20 KB `if-let` without `=` stress test runs in linear time.
            let payload = format!("{}cond do | _ -> 1 end", "if-let a ".repeat(2000));
            assert!(payload.len() < 20_000, "payload < 20 KB ({})", payload.len());
            let trees = read_line(&payload);
            let mut view = TokenTreeView(&trees);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let _ = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: 21_012,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R21-B-HIGH-3 control stress test took {:?}",
                t0.elapsed()
            );
        }

        // 3. 4,000-trial `OwnerBlockCache` cached-vs-uncached fuzzer biased toward barless
        //    arms, commas, `match`, `cond`, `if`, `grammar`, `when-pipe`, and shrinking `end`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "if",
                "match",
                "cond",
                "when-pipe",
                "grammar",
                "if-let",
                "handle",
                "with",
                "=",
                ",",
                "+",
                "a",
                "do 0 end",
                "do | _ -> 1 end",
                "do x -> x end",
                "do 1 else 2 end",
                "do token t = \"t\" end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x21C0_FFEE_1234_5678;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..4_000usize {
                let len = 8 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 21_100 + trial as u64;
                let mut cur_end = len;
                for _ in 0..5 {
                    let s = next_u(&mut rng) % cur_end;
                    let kind = match next_u(&mut rng) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let q = OwnerBlockQuery {
                        start: s,
                        end: cur_end,
                        slice_id: sid,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let mut v1 = TokenTreeView(&trees);
                    let c = find_owner_block_view(&mut v1, q, Some(&mut cache), Some(&mut gcache));
                    let mut v2 = TokenTreeView(&trees);
                    let u = find_owner_block_view(&mut v2, q, None, None);
                    assert_eq!(
                        c, u,
                        "R21 4k OwnerBlockCache mismatch trial={trial} end={cur_end} s={s} kind={kind:?}"
                    );
                    if (next_u(&mut rng) & 1) == 0 && cur_end > 2 {
                        cur_end = 1 + (next_u(&mut rng) % (cur_end - 1));
                    }
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r22_control_remediation_tests() {
        let check_all_parity = |src: &str, sid: u64, label: &str| {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            for end in (1..=trees.len()).rev().chain(1..=trees.len()) {
                for s in 0..end {
                    for &kind in &[
                        ControlBarKind::Disallow,
                        ControlBarKind::Require,
                        ControlBarKind::Optional,
                    ] {
                        let q = OwnerBlockQuery {
                            start: s,
                            end,
                            slice_id: sid,
                            opts: OwnerBlockOpts::normal(kind, true),
                        };
                        let mut v1 = TokenTreeView(&trees);
                        let c =
                            find_owner_block_view(&mut v1, q, Some(&mut cache), Some(&mut gcache));
                        let mut v2 = TokenTreeView(&trees);
                        let u = find_owner_block_view(&mut v2, q, None, None);
                        assert_eq!(
                            c, u,
                            "{label}: OwnerBlockCache mismatch end={end} s={s} kind={kind:?}"
                        );
                    }
                }
            }
        };

        // 1. R22-B-HIGH-1: barless match arms (`can_be_arms == true`) honor
        //    `lowest_accepting_tentative_above` identically to barred `do | ... end`.
        {
            let barless =
                "match cond do | true -> 1 end + match cond do | true -> 2 end + x do y -> y * 10 end";
            let barred =
                "match cond do | true -> 1 end + match cond do | true -> 2 end + x do | y -> y * 10 end";
            let barless_else =
                "match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 end + x do y -> y * 10 end";
            let run_conds = |src: &str, sid: u64| -> Vec<bool> {
                let trees = read_line(src);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let mut view = TokenTreeView(&trees);
                let out = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: sid,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
                trees
                    .iter()
                    .enumerate()
                    .filter_map(|(i, t)| {
                        matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                            .then_some(out.cond_forms.iter().any(|&(ci, _)| ci == i))
                    })
                    .collect()
            };
            let c_barless = run_conds(barless, 22_001);
            let c_barred = run_conds(barred, 22_002);
            let c_else = run_conds(barless_else, 22_003);
            assert_eq!(c_barless, vec![true, false], "R22-B-HIGH-1 barless cond_forms");
            assert_eq!(c_barless, c_barred, "R22-B-HIGH-1 barless must match barred");
            assert_eq!(c_else, vec![true, false], "R22-B-HIGH-1 barless else variant");
            check_all_parity(barless, 22_004, "R22-B-HIGH-1 barless");
            check_all_parity(barless_else, 22_005, "R22-B-HIGH-1 barless else");
        }

        // 2. R22-B-HIGH-3: Panel B Cases A, B, and C mixed-kind tentative shielding.
        {
            let case_a = "if match a + if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do z -> z end do 3 end do | _ -> true end do 5 end";
            let case_b = "if false do 0 else if if match a + match cond do | _ -> 1 end + match cond do | _ -> 2 end do | _ -> 3 end do y -> y end do | _ -> 4 end do 5 end do 6 end";
            let case_c = "when-pipe if grammar do token x { \"x\" } end + if grammar do token y { \"y\" } end do 1 end do | _ -> 2 end";
            for (idx, (label, src)) in [
                ("R22-B-HIGH-3 Case A", case_a),
                ("R22-B-HIGH-3 Case B", case_b),
                ("R22-B-HIGH-3 Case C", case_c),
            ]
            .iter()
            .enumerate()
            {
                check_all_parity(src, 22_010 + idx as u64, label);
            }

            let t_a = read_line(case_a);
            let mut v_a = TokenTreeView(&t_a);
            assert_eq!(
                find_owner_block_view(
                    &mut v_a,
                    OwnerBlockQuery {
                        start: 1,
                        end: t_a.len(),
                        slice_id: 22_015,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
                    },
                    None,
                    None,
                ),
                Some(t_a.len() - 1),
                "R22-B-HIGH-3 Case A outer `if` must own final `do 5 end`"
            );

            let t_c = read_line(case_c);
            let mut v_c = TokenTreeView(&t_c);
            assert_eq!(
                find_owner_block_view(
                    &mut v_c,
                    OwnerBlockQuery {
                        start: 1,
                        end: t_c.len(),
                        slice_id: 22_016,
                        opts: OwnerBlockOpts::normal(ControlBarKind::Optional, true),
                    },
                    None,
                    None,
                ),
                Some(t_c.len() - 1),
                "R22-B-HIGH-3 Case C outer `when-pipe` must own final `do | _ -> 2 end`"
            );
        }

        // 3. R22-B-MED-1: `truncated_req_ranges` must not poison cached queries when
        //    an ancestor stole a `can_be_arms` block (exact `end = 9` reproducer).
        {
            let repro = "if match cond do | _ -> 1 end + if grammar do 2 end do a -> a end do 4 end";
            check_all_parity(repro, 22_020, "R22-B-MED-1");
            let trees = read_line(repro);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let q_full = OwnerBlockQuery {
                start: 1,
                end: trees.len(),
                slice_id: 22_021,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let mut v_full = TokenTreeView(&trees);
            let _ = find_owner_block_view(&mut v_full, q_full, Some(&mut cache), Some(&mut gcache));
            let q_9 = OwnerBlockQuery {
                start: 2,
                end: 9.min(trees.len()),
                slice_id: 22_021,
                opts: OwnerBlockOpts::normal(ControlBarKind::Require, true),
            };
            let mut v_c = TokenTreeView(&trees);
            let got_c = find_owner_block_view(&mut v_c, q_9, Some(&mut cache), Some(&mut gcache));
            let mut v_u = TokenTreeView(&trees);
            let got_u = find_owner_block_view(&mut v_u, q_9, None, None);
            assert_eq!(got_c, got_u, "R22-B-MED-1 exact end=9 parity");
        }

        // 4. R22-A-HIGH-4: < 20 KB pure-Require and mixed if/match barless-arms DoS
        //    must stay strictly linear (< 100 ms debug).
        {
            let pure_req = format!(
                "{}{}",
                "match match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            let mixed_if_match = format!(
                "{}{}",
                "if match cond do | _ -> 1 end ".repeat(320),
                "do a -> b end ".repeat(640)
            );
            let mixed_match_if = format!(
                "{}{}",
                "match if grammar do token x { \"x\" } end ".repeat(240),
                "do a -> b end ".repeat(480)
            );
            for (idx, (label, payload)) in [
                ("R22-A-HIGH-4 pure Require", pure_req),
                ("R22-A-HIGH-4 mixed if/match", mixed_if_match),
                ("R22-A-HIGH-4 mixed match/if", mixed_match_if),
            ]
            .into_iter()
            .enumerate()
            {
                assert!(
                    payload.len() < 20_000,
                    "{label} payload must be < 20 KB ({} bytes)",
                    payload.len()
                );
                let trees = read_line(&payload);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let mut view = TokenTreeView(&trees);
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let _ = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: 22_030 + idx as u64,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(100),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 5. R22-B-LOW-1: `block_can_be_match_arms` rejects top-level `else` on
        //    non-`|`-led blocks while allowing `|`-led blocks and `.else`.
        {
            let check_arms = |src: &str, expected: bool| {
                let trees = read_line(src);
                assert_eq!(
                    block_can_be_match_arms(&trees[0].item),
                    expected,
                    "R22-B-LOW-1 block_can_be_match_arms mismatch on {src:?}"
                );
            };
            check_arms("do a -> 1; | b -> 2; else 3 end", false);
            check_arms("do | b -> 2; else 3 end", true);
            check_arms("do a -> 1; | b -> 2 end", true);
            check_arms("do a -> 1; x.else -> 2 end", true);
        }

        // 6. R22-B-LOW-2 / R23-B-HIGH-1 / R23-A-MED-1: `find_where_guard_end` stops
        //    at the first `->` for arrow-terminated arm guards (preserving ordinary pipe
        //    calls and parenthesized pipe lambdas) and at `=` for function clause guards
        //    (allowing multi-token, curried, thunk, and identifier-body pipe lambdas).
        {
            for (idx, src) in [
                "| x where match cond do | true -> x | false -> 0 end |> is-even -> cond do | true -> 42 | else -> 0 end",
                "| x where match cond do | true -> x | false -> 0 end |> (a -> a == 4) -> cond do | true -> 42 | else -> 0 end",
                "| x where x |> is-even -> cond do | true -> 42 | else -> 0 end | _ -> 0",
                "| x where x |> a -> is-pos a -> cond do | true -> 42 | else -> 0 end",
            ]
            .iter()
            .enumerate()
            {
                let trees = read_line(src);
                let view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let sid = 22_040 + idx as u64;
                let _ = ensure_owner_jumps(&mut cache, &view, sid, trees.len());
                let where_idx = trees
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Iden(w) if w == "where"))
                    .unwrap();
                let first_arrow = trees
                    .iter()
                    .enumerate()
                    .skip(where_idx + 1)
                    .find_map(|(k, t)| matches!(&t.item, TokenTree::Op(op, _) if op == "->").then_some(k))
                    .unwrap();
                let got = find_where_guard_end(
                    &view,
                    where_idx + 1,
                    trees.len(),
                    sid,
                    false,
                    true,
                    &mut cache,
                );
                assert_eq!(
                    got,
                    Some(first_arrow),
                    "R23-B-HIGH-1/A-MED-1 arm `where` guard must stop at first `->` on {src:?}"
                );
                let mut fresh_cache = super::super::OwnerBlockCache::default();
                let got_fresh = find_where_guard_end(
                    &view,
                    where_idx + 1,
                    trees.len(),
                    sid,
                    false,
                    true,
                    &mut fresh_cache,
                );
                assert_eq!(got, got_fresh, "R23 arm guard cache parity on {src:?}");
            }
            for (idx, src) in [
                "f x where x |> a b -> a + b == 1 = cond do | true -> 42 | else -> 0 end",
                "f x where x |> a -> b -> a + b == 1 = cond do | true -> 42 | else -> 0 end",
                "f x where x |> -> true = cond do | true -> 42 | else -> 0 end",
                "f x where x |> a -> is-pos a = cond do | true -> 42 | else -> 0 end",
            ]
            .iter()
            .enumerate()
            {
                let trees = read_line(src);
                let view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let sid = 22_050 + idx as u64;
                let _ = ensure_owner_jumps(&mut cache, &view, sid, trees.len());
                let where_idx = trees
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Iden(w) if w == "where"))
                    .unwrap();
                let eq_pos = trees
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))
                    .unwrap();
                let got = find_where_guard_end(
                    &view,
                    where_idx + 1,
                    trees.len(),
                    sid,
                    false,
                    false,
                    &mut cache,
                );
                assert_eq!(
                    got,
                    Some(eq_pos),
                    "R23 fn-clause `where` guard must reach `=` across pipe lambdas on {src:?}"
                );
            }
        }

        // 7. 5,000-trial growing and shrinking `end` `OwnerBlockCache` parity fuzzer.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "if",
                "match",
                "cond",
                "when-pipe",
                "grammar",
                "if-let",
                "handle",
                "with",
                "=",
                ",",
                "+",
                "a",
                "do 0 end",
                "do | _ -> 1 end",
                "do x -> x end",
                "do 1 else 2 end",
                "do a -> 1; | b -> 2; else 3 end",
                "do token t { \"t\" } end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x22C0_FFEE_A1B2_C3D4;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..5_000usize {
                let len = 8 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let sid = 22_100 + trial as u64;
                let mut cur_end = 1 + (next_u(&mut rng) % len);
                for step in 0..6 {
                    let s = next_u(&mut rng) % cur_end;
                    let kind = match next_u(&mut rng) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let q = OwnerBlockQuery {
                        start: s,
                        end: cur_end,
                        slice_id: sid,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let mut v1 = TokenTreeView(&trees);
                    let c = find_owner_block_view(&mut v1, q, Some(&mut cache), Some(&mut gcache));
                    let mut v2 = TokenTreeView(&trees);
                    let u = find_owner_block_view(&mut v2, q, None, None);
                    assert_eq!(
                        c, u,
                        "R22 5k OwnerBlockCache mismatch trial={trial} step={step} end={cur_end} s={s} kind={kind:?}"
                    );
                    cur_end = 1 + (next_u(&mut rng) % len);
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r23_control_remediation_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r23_ctrl>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };
        let run_conds = |src: &str, hard_comma: bool, sid: u64| -> Vec<bool> {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let mut view = TokenTreeView(&trees);
            let out = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: sid,
                    hard_comma,
                    check_cond_bind_prev: hard_comma,
                    in_arm_block: false,
                },
                &mut cache,
                &mut gcache,
            );
            trees
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                        .then_some(out.cond_forms.iter().any(|&(ci, _)| ci == i))
                })
                .collect()
        };

        // 1. R23-B-HIGH-2: tentative `Disallow` + tentative `Require` + barless match arms
        //    must agree with barred arms and between top-level `if` and `else if`.
        {
            let repro1_barless = "if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end";
            let repro1_barred = "if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do | 2 -> true | _ -> false end";
            assert_eq!(
                run_conds(repro1_barless, false, 23_001),
                vec![true],
                "R23-B-HIGH-2 repro 1 barless must resolve cond as cond form"
            );
            assert_eq!(
                run_conds(repro1_barless, false, 23_002),
                run_conds(repro1_barred, false, 23_003),
                "R23-B-HIGH-2 repro 1 barless must match barred"
            );
            // Also verify the outer `else if` body line inside `do 0 else if ... end`.
            let else_if_full = read_line(
                "if false do 0 else if if grammar do 1 end + match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end do 42 else 0 end",
            );
            let else_if_inner = match &else_if_full[2].item {
                TokenTree::Block(lines) => &lines[0].item,
                other => panic!("expected Block for outer if, got {other:?}"),
            };
            let mut v_ei = TokenTreeView(else_if_inner);
            let mut c_ei = super::super::OwnerBlockCache::default();
            let mut g_ei = Default::default();
            let out_ei = resolve_cond_and_grammar_exact(
                &mut v_ei,
                ResolveCondOpts {
                    slice_id: 23_008,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut c_ei,
                &mut g_ei,
            );
            let ei_conds: Vec<bool> = else_if_inner
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                        .then_some(out_ei.cond_forms.iter().any(|&(ci, _)| ci == i))
                })
                .collect();
            assert_eq!(
                ei_conds,
                vec![true],
                "R23-B-HIGH-2 else-if branch must resolve cond as cond form"
            );

            let repro2 = "f if grammar do () end match cond do | true -> 1 | else -> 0 end + 1 do 2 -> true; _ -> false end";
            let repro2_trees = read_line(repro2);
            let mut v2 = TokenTreeView(&repro2_trees);
            let mut c2 = super::super::OwnerBlockCache::default();
            let mut g2 = Default::default();
            let q2 = OwnerBlockQuery {
                start: 2,
                end: repro2_trees.len(),
                slice_id: 23_004,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let got_c = find_owner_block_view(&mut v2, q2, Some(&mut c2), Some(&mut g2));
            let mut v2u = TokenTreeView(&repro2_trees);
            let got_u = find_owner_block_view(&mut v2u, q2, None, None);
            assert_eq!(got_u, Some(3), "R23-B-HIGH-2 top-level if must keep `do () end` at idx 3");
            assert_eq!(got_c, got_u, "R23-B-HIGH-2 cache parity");
            assert_eq!(run_conds(repro2, false, 23_005), vec![true]);

            // Converse: `do 1 |> _ -> res := 42 end` agrees between top-level `if` and `else if`.
            let conv_top = "if grammar do () end + match cond do | true -> 1 | else -> 0 end do 1 |> _ -> res := 42 end";
            let conv_else_full = read_line(
                "if false do 0 else if if grammar do () end + match cond do | true -> 1 | else -> 0 end do 1 |> _ -> res := 42 end do 42 else 0 end",
            );
            let conv_else_inner = match &conv_else_full[2].item {
                TokenTree::Block(lines) => &lines[0].item,
                other => panic!("expected Block for converse else-if, got {other:?}"),
            };
            let mut v_ce = TokenTreeView(conv_else_inner);
            let mut c_ce = super::super::OwnerBlockCache::default();
            let mut g_ce = Default::default();
            let out_ce = resolve_cond_and_grammar_exact(
                &mut v_ce,
                ResolveCondOpts {
                    slice_id: 23_009,
                    hard_comma: false,
                    check_cond_bind_prev: false,
                    in_arm_block: false,
                },
                &mut c_ce,
                &mut g_ce,
            );
            let ce_conds: Vec<bool> = conv_else_inner
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                        .then_some(out_ce.cond_forms.iter().any(|&(ci, _)| ci == i))
                })
                .collect();
            assert_eq!(
                run_conds(conv_top, false, 23_006),
                ce_conds,
                "R23-B-HIGH-2 converse must agree between top-level if and else if"
            );
        }

        // 2. R23-B-HIGH-1 & R23-A-MED-1: `where` guards in match/handler arms stop at first `->`
        //    (preserving ordinary pipe calls and parenthesized pipe lambdas), while `=`-terminated
        //    function clause `where` guards allow unparenthesized pipe lambdas before `=`.
        {
            assert_eq!(
                run_conds(
                    "| x where match cond do | true -> x | false -> 0 end |> is-even -> cond do | true -> 42 | else -> 0 end",
                    false,
                    23_010
                ),
                vec![false, true],
                "R23-B-HIGH-1 ordinary pipe call in match arm where guard"
            );
            assert_eq!(
                run_conds(
                    "| x where match cond do | true -> x | false -> 0 end |> (a -> a == 4) -> cond do | true -> 42 | else -> 0 end",
                    false,
                    23_011
                ),
                vec![false, true],
                "R23-B-HIGH-1 parenthesized pipe lambda in match arm where guard"
            );
            assert_eq!(
                run_conds(
                    "| x where x |> is-even -> cond do | true -> 42 | else -> 0 end | _ -> 0",
                    false,
                    23_012
                ),
                vec![true],
                "R23-B-HIGH-1 inline second arm after pipe call"
            );
            assert_eq!(
                run_conds(
                    "f x where x |> a -> match cond do | true -> a | false -> 0 end == 1 = cond do | true -> 42 | else -> 0 end",
                    false,
                    23_013
                ),
                vec![false, true],
                "R23-B-HIGH-1 fn-clause where guard with unparenthesized pipe lambda"
            );

            // < 20 KB O(N) timing check on `f a where ...` and `| x where ...`.
            for (idx, (label, payload)) in [
                (
                    "R23-B-HIGH-1 fn-clause where chain",
                    format!("f a {}cond do | _ -> 1 end", "where ".repeat(3200)),
                ),
                (
                    "R23-B-HIGH-1 arm where pipe chain",
                    format!("| x {}cond do | _ -> 1 end", "where x |> a ".repeat(1450)),
                ),
            ]
            .iter()
            .enumerate()
            {
                assert!(payload.len() < 20_000, "{label} < 20 KB ({})", payload.len());
                let trees = read_line(payload);
                let mut view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                #[cfg(feature = "std")]
                let t0 = std::time::Instant::now();
                let _ = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: 23_020 + idx as u64,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
                #[cfg(feature = "std")]
                assert!(
                    t0.elapsed() < std::time::Duration::from_millis(100),
                    "{label} took {:?}",
                    t0.elapsed()
                );
            }
        }

        // 3. R23-B-MED-1: `cond_bind_next_disqualifies` parity across `find_owner_block_view`,
        //    `find_where_guard_end`, and `split_hard_comma_segments`.
        {
            // Repro 1: `if if-let if true do true else false end do 42 else 0 end`
            let t1 = read_line("if if-let if true do true else false end do 42 else 0 end");
            let mut v1 = TokenTreeView(&t1);
            let b1 = find_owner_block_view(
                &mut v1,
                OwnerBlockQuery {
                    start: 1,
                    end: t1.len(),
                    slice_id: 23_030,
                    opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
                },
                None,
                None,
            );
            assert_eq!(
                b1,
                Some(t1.len() - 1),
                "R23-B-MED-1 repro 1 outer if must own final `do 42 else 0 end`"
            );

            // Repro 2: `f x where if-let if true do true else false end == true = cond do | true -> 1 | else -> 0 end`
            let t2 = read_line(
                "f x where if-let if true do true else false end == true = cond do | true -> 1 | else -> 0 end",
            );
            let v2 = TokenTreeView(&t2);
            let mut c2 = super::super::OwnerBlockCache::default();
            let _ = ensure_owner_jumps(&mut c2, &v2, 23_031, t2.len());
            let eq_idx = t2
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="))
                .unwrap();
            let g2 = find_where_guard_end(&v2, 3, t2.len(), 23_031, false, false, &mut c2);
            assert_eq!(
                g2,
                Some(eq_idx),
                "R23-B-MED-1 repro 2 `where` guard must stop at `=` when `if-let if` is disqualified"
            );
            assert_eq!(
                run_conds(
                    "f x where if-let if true do true else false end == true = cond do | true -> 1 | else -> 0 end",
                    false,
                    23_033
                ),
                vec![true],
                "R23-B-MED-1 repro 2 body after `=` must resolve `cond`"
            );

            // Repro 3: `[if-let if true do 1 else 0 end, cond do | true -> 2 | else -> 0 end]`
            let t3 = read_line("if-let if true do 1 else 0 end, cond do | true -> 2 | else -> 0 end");
            let v3 = TokenTreeView(&t3);
            let segs = split_hard_comma_segments(&v3, 0, t3.len(), true);
            assert_eq!(
                segs.len(),
                2,
                "R23-B-MED-1 repro 3 hard-comma list must split into 2 segments"
            );
            assert_eq!(
                run_conds(
                    "if-let if true do 1 else 0 end, cond do | true -> 2 | else -> 0 end",
                    true,
                    23_032
                ),
                vec![true],
                "R23-B-MED-1 repro 3 second list element must resolve `cond`"
            );
        }

        // 4. 2,000-trial boundary-biased `find_where_guard_end` parity fuzzer covering BOTH
        //    `stop_at_arrow = true` and `stop_at_arrow = false` plus `if-let if =` / `where =`.
        {
            let vocab: Vec<Spanned<TokenTree>> = [
                "where",
                "else",
                "if-let",
                "when-match",
                "if",
                "=",
                "::",
                ".",
                "->",
                "|>",
                "|?>",
                "a",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x23B1_ABCD_5566_7788;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..2_000usize {
                let len = 6 + (next_u(&mut rng) % 14);
                let mut trees = Vec::with_capacity(len + 3);
                for _ in 0..len {
                    trees.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                trees.push(vocab[2].clone()); // if-let
                trees.push(vocab[if (next_u(&mut rng) & 1) == 0 { 4 } else { 0 }].clone()); // if / where
                trees.push(vocab[if (next_u(&mut rng) & 1) == 0 { 5 } else { 6 }].clone()); // = / ::
                let view = TokenTreeView(&trees);
                let mut cache = super::super::OwnerBlockCache::default();
                let sid = 23_100 + trial as u64;
                let _ = ensure_owner_jumps(&mut cache, &view, sid, trees.len());
                for &cur_end in &[trees.len(), trees.len() - 1, trees.len() - 2] {
                    for &stop_at_arrow in &[false, true] {
                        for _ in 0..3 {
                            let s = next_u(&mut rng) % cur_end;
                            let cached = find_where_guard_end(
                                &view,
                                s,
                                cur_end,
                                sid,
                                false,
                                stop_at_arrow,
                                &mut cache,
                            );
                            let mut fresh = super::super::OwnerBlockCache::default();
                            let _ = ensure_owner_jumps(&mut fresh, &view, sid, cur_end);
                            let uncached = find_where_guard_end(
                                &view,
                                s,
                                cur_end,
                                sid,
                                false,
                                stop_at_arrow,
                                &mut fresh,
                            );
                            assert_eq!(
                                cached, uncached,
                                "R23 2k find_where_guard_end mismatch trial={trial} end={cur_end} stop_arrow={stop_at_arrow} s={s}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn wave13b15_audit_r24_control_remediation_tests() {
        let read_line = |src: &str| -> Vec<Spanned<TokenTree>> {
            let lexed = crate::compiler::lex::Lexer::lex(crate::common::Source::named(
                src,
                "<r24_ctrl>",
            ))
            .expect("lex");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read");
            match &tree.item {
                TokenTree::Block(lines) => lines[0].item.clone(),
                _ => panic!("expected root Block"),
            }
        };
        let run_conds_in = |src: &str, hard_comma: bool, in_arm_block: bool, sid: u64| -> Vec<bool> {
            let trees = read_line(src);
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            let mut view = TokenTreeView(&trees);
            let out = resolve_cond_and_grammar_exact(
                &mut view,
                ResolveCondOpts {
                    slice_id: sid,
                    hard_comma,
                    check_cond_bind_prev: hard_comma,
                    in_arm_block,
                },
                &mut cache,
                &mut gcache,
            );
            trees
                .iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    matches!(&t.item, TokenTree::Iden(w) if w == "cond")
                        .then_some(out.cond_forms.iter().any(|&(ci, _)| ci == i))
                })
                .collect()
        };

        // 1. R24-A-HIGH-1: O(N) CPU timing on < 20 KB `f handle ... with where ...` reproducer
        //    and preservation of contextual `f handle where handle > 0 = ...`.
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
                "<r24_a_h1>",
            ))
            .expect("lex R24-A-HIGH-1");
            let tree = crate::compiler::read::Reader::read(lexed).expect("read R24-A-HIGH-1");
            let lines = match &tree.item {
                TokenTree::Block(ls) => ls,
                _ => panic!("expected root Block"),
            };
            #[cfg(feature = "std")]
            let t0 = std::time::Instant::now();
            let mut cache = super::super::OwnerBlockCache::default();
            let mut gcache = Default::default();
            for (li, line) in lines.iter().enumerate() {
                let mut view = TokenTreeView(&line.item);
                let _ = resolve_cond_and_grammar_exact(
                    &mut view,
                    ResolveCondOpts {
                        slice_id: 24_000 + li as u64,
                        hard_comma: false,
                        check_cond_bind_prev: false,
                        in_arm_block: false,
                    },
                    &mut cache,
                    &mut gcache,
                );
            }
            #[cfg(feature = "std")]
            assert!(
                t0.elapsed() < std::time::Duration::from_millis(100),
                "R24-A-HIGH-1 control.rs took {:?}",
                t0.elapsed()
            );

            assert_eq!(
                run_conds_in(
                    "f handle where handle |> a -> match cond do | true -> a | false -> 0 end > 0 = cond do | true -> 1 | else -> 0 end",
                    false,
                    false,
                    24_010
                ),
                vec![false, true],
                "R24-A-HIGH-1 valid `f handle where ...` fn clause must keep working"
            );
        }

        // 2. R24-B-HIGH-1: barless arm blocks (`raise`, `warn`, lowercase effect vars) must not
        //    be classified as function clauses, while shadowed `import` fn clauses remain valid.
        {
            let form_a_arm = "raise x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | raise _ -> y = 0";
            let form_b_arm = "ask x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | ask _ -> y = 0";
            assert_eq!(
                run_conds_in(form_a_arm, false, false, 24_020),
                vec![false],
                "R24-B-HIGH-1 Form A `raise` rejected via ResIden even outside arm block"
            );
            assert_eq!(
                run_conds_in(form_a_arm, false, true, 24_021),
                vec![false],
                "R24-B-HIGH-1 Form A `raise` inside arm block"
            );
            assert_eq!(
                run_conds_in(form_b_arm, false, true, 24_022),
                vec![false],
                "R24-B-HIGH-1 Form B lowercase effect var `ask` inside arm block"
            );
            assert_eq!(
                run_conds_in(
                    "warn x where match cond do | true -> x > 0 | else -> false end -> f do a -> a end | warn _ -> y = 0",
                    false,
                    false,
                    24_023
                ),
                vec![false],
                "R24-B-HIGH-1 `warn` rejected via ResIden"
            );
            assert_eq!(
                run_conds_in(
                    "import x where x |> a -> match cond do | true -> a | false -> 0 end > 0 = cond do | true -> 42 | else -> 0 end",
                    false,
                    false,
                    24_024
                ),
                vec![false, true],
                "R24-B-HIGH-1 shadowed `import` fn clause must not be falsely rejected"
            );
        }

        // 3. R24-B-HIGH-2: `[pub] [opaque] (type | record)` trailing `where` predicate must not
        //    split at `->`.
        {
            for (idx, src) in [
                "type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end",
                "opaque type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end",
                "pub type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end",
                "pub opaque type Pos = Int where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z > 0) end",
                "record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end",
                "opaque record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end",
                "pub record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end",
                "pub opaque record R = { v :: Int } where match x -> match cond do | true -> 1 | else -> 0 end do | _ -> (z -> z.v > 0) end",
            ]
            .iter()
            .enumerate()
            {
                assert_eq!(
                    run_conds_in(src, false, false, 24_030 + idx as u64),
                    vec![false],
                    "R24-B-HIGH-2 type/record trailing where must not split at `->`: {src}"
                );
            }
        }

        // 4. R24-B-HIGH-3: post-`top` in-place tentative `Disallow` below tentative `Require`
        //    (`ht > top_push_k`) vs pre-`top` `Disallow` (`ht <= top_push_k`), plus 5,000-trial
        //    `OwnerBlockCache` parity fuzzer.
        {
            // Repro A: outer `else if` must own final `do x -> x end`.
            let repro_a_full = read_line(
                "if false do 0 else if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end",
            );
            let repro_a_inner = match &repro_a_full[2].item {
                TokenTree::Block(lines) => &lines[0].item,
                other => panic!("expected Block for Repro A, got {other:?}"),
            };
            let if_idx = repro_a_inner
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Iden(w) if w == "if"))
                .unwrap();
            let mut v_a = TokenTreeView(repro_a_inner);
            let mut c_a = super::super::OwnerBlockCache::default();
            let mut g_a = Default::default();
            let q_a = OwnerBlockQuery {
                start: if_idx + 1,
                end: repro_a_inner.len(),
                slice_id: 24_040,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let got_ac = find_owner_block_view(&mut v_a, q_a, Some(&mut c_a), Some(&mut g_a));
            let mut v_au = TokenTreeView(repro_a_inner);
            let got_au = find_owner_block_view(&mut v_au, q_a, None, None);
            assert_eq!(
                got_au,
                Some(repro_a_inner.len() - 1),
                "R24-B-HIGH-3 Repro A outer if must own final `do x -> x end`"
            );
            assert_eq!(got_ac, got_au, "R24-B-HIGH-3 Repro A cache parity");

            // Repro B: outer `else if` must own final `do x -> x end`.
            let repro_b_full = read_line(
                "if false do 0 else if match if grammar do () end + if grammar do () end + 1 do 2 -> true end do 3 -> false end do x -> x end",
            );
            let repro_b_inner = match &repro_b_full[2].item {
                TokenTree::Block(lines) => &lines[0].item,
                other => panic!("expected Block for Repro B, got {other:?}"),
            };
            let if_idx_b = repro_b_inner
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Iden(w) if w == "if"))
                .unwrap();
            let mut v_b = TokenTreeView(repro_b_inner);
            let mut c_b = super::super::OwnerBlockCache::default();
            let mut g_b = Default::default();
            let q_b = OwnerBlockQuery {
                start: if_idx_b + 1,
                end: repro_b_inner.len(),
                slice_id: 24_041,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let got_bc = find_owner_block_view(&mut v_b, q_b, Some(&mut c_b), Some(&mut g_b));
            let mut v_bu = TokenTreeView(repro_b_inner);
            let got_bu = find_owner_block_view(&mut v_bu, q_b, None, None);
            assert_eq!(
                got_bu,
                Some(repro_b_inner.len() - 1),
                "R24-B-HIGH-3 Repro B outer if must own final `do x -> x end`"
            );
            assert_eq!(got_bc, got_bu, "R24-B-HIGH-3 Repro B cache parity");

            // Nested pre-top Disallow(B0 < k1) below post-top Disallow(B3 > k1) below Req(B1, k1) + B4:
            // outer `if` stays at B0 (index 2), inner `if` advances to B4 (final block).
            let nested = read_line(
                "if grammar do () end + if match cond do | true -> 1 | else -> 0 end + match cond do | true -> 2 | else -> 0 end + 1 do 2 -> true; _ -> false end do x -> x end",
            );
            let inner_if_pos = nested
                .iter()
                .enumerate()
                .skip(1)
                .find_map(|(idx, t)| matches!(&t.item, TokenTree::Iden(w) if w == "if").then_some(idx))
                .unwrap();
            let mut v_n = TokenTreeView(&nested);
            let mut c_n = super::super::OwnerBlockCache::default();
            let mut g_n = Default::default();
            let q_outer = OwnerBlockQuery {
                start: 1,
                end: nested.len(),
                slice_id: 24_042,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let q_inner = OwnerBlockQuery {
                start: inner_if_pos + 1,
                end: nested.len(),
                slice_id: 24_042,
                opts: OwnerBlockOpts::normal(ControlBarKind::Disallow, true),
            };
            let out_c = find_owner_block_view(&mut v_n, q_outer, Some(&mut c_n), Some(&mut g_n));
            let in_c = find_owner_block_view(&mut v_n, q_inner, Some(&mut c_n), Some(&mut g_n));
            let mut v_nu = TokenTreeView(&nested);
            let out_u = find_owner_block_view(&mut v_nu, q_outer, None, None);
            let in_u = find_owner_block_view(&mut v_nu, q_inner, None, None);
            assert_eq!(out_u, Some(2), "nested pre-top outer if keeps B0");
            assert_eq!(in_u, Some(nested.len() - 1), "nested post-top inner if advances to B4");
            assert_eq!(out_c, out_u, "nested outer cache parity");
            assert_eq!(in_c, in_u, "nested inner cache parity");

            // 5,000-trial OwnerBlockCache parity fuzzer focused on post-top Disallow + Req + barless arms.
            let vocab: Vec<Spanned<TokenTree>> = [
                "if",
                "match",
                "when-pipe",
                "cond",
                "grammar",
                "if-let",
                "handle",
                "with",
                "=",
                ",",
                "+",
                "do 0 end",
                "do () end",
                "do | _ -> 1 end",
                "do 2 -> true; _ -> false end",
                "do x -> x end",
            ]
            .iter()
            .map(|s| read_line(s).remove(0))
            .collect();
            let mut rng: u64 = 0x24B3_FEED_FACE_1357;
            let next_u = |s: &mut u64| -> usize {
                *s ^= *s << 13;
                *s ^= *s >> 7;
                *s ^= *s << 17;
                *s as usize
            };
            for trial in 0..5_000usize {
                let len = 6 + (next_u(&mut rng) % 14);
                let mut stream = Vec::with_capacity(len);
                for _ in 0..len {
                    stream.push(vocab[next_u(&mut rng) % vocab.len()].clone());
                }
                let sid = 24_100 + trial as u64;
                let mut cache = super::super::OwnerBlockCache::default();
                let mut gcache = Default::default();
                let mut cur_end = len;
                for step in 0..6 {
                    let s = if step == 0 {
                        0
                    } else {
                        next_u(&mut rng) % cur_end
                    };
                    let kind = match next_u(&mut rng) % 3 {
                        0 => ControlBarKind::Disallow,
                        1 => ControlBarKind::Require,
                        _ => ControlBarKind::Optional,
                    };
                    let q = OwnerBlockQuery {
                        start: s,
                        end: cur_end,
                        slice_id: sid,
                        opts: OwnerBlockOpts::normal(kind, true),
                    };
                    let mut vc = TokenTreeView(&stream);
                    let cached =
                        find_owner_block_view(&mut vc, q, Some(&mut cache), Some(&mut gcache));
                    let mut vu = TokenTreeView(&stream);
                    let uncached = find_owner_block_view(&mut vu, q, None, None);
                    assert_eq!(
                        cached, uncached,
                        "R24 5k OwnerBlockCache mismatch trial={trial} step={step} end={cur_end} s={s} kind={kind:?}"
                    );
                    cur_end = 1 + (next_u(&mut rng) % len);
                }
            }
        }
    }
}
