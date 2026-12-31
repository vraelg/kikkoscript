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
fn has_newline_between_spans(prev: &Span, curr: &Span) -> bool {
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
pub(crate) fn split_arm_ranges(tokens: &[Spanned<TokenTree>]) -> Vec<(usize, usize)> {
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
    let mut arm_ranges: Vec<(usize, usize)> = Vec::new();
    let mut cur_start: Option<usize> = None;
    let mut in_type_ann = false;
    let mut in_body = false;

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
                in_body = true;
            }
            TokenTree::Op(op, _) if op == "," && in_body => {
                in_type_ann = false;
            }
            TokenTree::Iden(kw) if kw == "if" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                }
                in_type_ann = false;
            }
            TokenTree::Op(op, _) if op == "|" => {
                if cur_start.is_none() {
                    cur_start = Some(idx);
                    in_type_ann = false;
                    in_body = false;
                } else if in_body {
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

/// Splits a `match` / `handle` / `restart` arm line on top-level arm-delimiting
/// `|` tokens, returning `(start, end)` token index ranges into `tokens` with
/// each arm's leading `|` stripped while keeping same-line and stacked
/// cross-line pattern `|` alternatives inside their arm range.
fn split_arms_on_bar_ranges(tokens: &[Spanned<TokenTree>]) -> Vec<(usize, usize)> {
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
enum IfInnerOwner {
    HandleBeforeWith,
    BindBeforeEq,
    Match {
        min_expr_start: usize,
        first_barless_block: Option<usize>,
    },
    ExpectDo { min_expr_start: Option<usize> },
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

#[inline(never)]
fn find_if_body_block(
    trees: &[Spanned<TokenTree>],
    cond_start: usize,
    kw_span: &Span,
) -> Result<usize, Syntax> {
    let mut inner: Vec<IfInnerOwner> = Vec::new();
    let mut handle_before_with_count = 0usize;
    for (k, tok) in trees.iter().enumerate().skip(cond_start) {
        let prev_is_dot =
            k > cond_start && matches!(&trees[k - 1].item, TokenTree::Op(op, _) if op == ".");
        let next_is_field_op = matches!(
            trees.get(k + 1).map(|t| &t.item),
            Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
        );
        match &tok.item {
            TokenTree::Block(_) => {
                if let Some(&IfInnerOwner::Match { min_expr_start, .. }) = inner.last() {
                    let is_point_free_arms =
                        k == min_expr_start && block_starts_with_bar(&tok.item);
                    let is_inner_expr_block = !is_point_free_arms
                        && (k == min_expr_start
                            || (k > cond_start && is_if_cond_prefix_tok(&trees[k - 1].item)));
                    if !is_inner_expr_block {
                        inner.pop();
                    }
                    continue;
                }
                if let Some(&IfInnerOwner::ExpectDo { min_expr_start }) = inner.last() {
                    let is_inner_expr_block = min_expr_start == Some(k)
                        || (min_expr_start.is_some()
                            && k > cond_start
                            && is_if_cond_prefix_tok(&trees[k - 1].item));
                    if !is_inner_expr_block {
                        inner.pop();
                    }
                    continue;
                }
                if !inner.is_empty() {
                    continue;
                }
                if k == cond_start {
                    if k + 1 >= trees.len() {
                        return Err(Syntax::error("Expected a condition after `if`", kw_span));
                    }
                    continue;
                }
                if is_if_cond_prefix_tok(&trees[k - 1].item) {
                    continue;
                }
                return Ok(k);
            }
            TokenTree::Op(op, _) if op == "=" => {
                if matches!(inner.last(), Some(IfInnerOwner::BindBeforeEq)) {
                    *inner.last_mut().unwrap() = IfInnerOwner::ExpectDo {
                        min_expr_start: Some(k + 1),
                    };
                }
            }
            TokenTree::Iden(s) if !prev_is_dot && !next_is_field_op => match s.as_str() {
                "handle" | "restart" => {
                    inner.push(IfInnerOwner::HandleBeforeWith);
                    handle_before_with_count += 1;
                }
                "with" => {
                    if handle_before_with_count > 0 {
                        if let Some(pos) = inner
                            .iter()
                            .rposition(|o| matches!(o, IfInnerOwner::HandleBeforeWith))
                        {
                            inner.truncate(pos + 1);
                            *inner.last_mut().unwrap() = IfInnerOwner::ExpectDo {
                                min_expr_start: None,
                            };
                            handle_before_with_count -= 1;
                        }
                    }
                }
                "if-let" | "when-match" => inner.push(IfInnerOwner::BindBeforeEq),
                "if" => {
                    if !matches!(inner.last(), Some(IfInnerOwner::BindBeforeEq)) {
                        inner.push(IfInnerOwner::ExpectDo {
                            min_expr_start: Some(k + 1),
                        });
                    }
                }
                "match" => {
                    inner.push(IfInnerOwner::Match {
                        min_expr_start: k + 1,
                        first_barless_block: None,
                    });
                }
                "when-pipe" | "some-pipe" => {
                    inner.push(IfInnerOwner::ExpectDo {
                        min_expr_start: Some(k + 1),
                    });
                }
                "grammar" => {
                    if let Some(gb) = Parser::grammar_header_block_idx(trees, k) {
                        if trees[gb + 1..]
                            .iter()
                            .any(|t| matches!(t.item, TokenTree::Block(_)))
                        {
                            inner.push(IfInnerOwner::ExpectDo {
                                min_expr_start: None,
                            });
                        }
                    }
                }
                "actions" => {
                    if Parser::actions_header_block_idx(trees, k).is_some() {
                        inner.push(IfInnerOwner::ExpectDo {
                            min_expr_start: None,
                        });
                    }
                }
                "handler" | "module" => {
                    inner.push(IfInnerOwner::ExpectDo {
                        min_expr_start: None,
                    });
                }
                _ => {}
            },
            _ => {}
        }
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
            && Self::as_standalone_sig_line(slice).is_none()
            && Self::as_fn_clause_line(slice).is_none()
        {
            let expr = self.with_lexical_schema_scope(|p| {
                p.expr(&mut Cursor::new(slice), Prec::None)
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
        let block_idx = find_if_body_block(cur.trees, cond_start, &kw_span)?;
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
            let guard = p.expr(&mut Cursor::at(&full_line[..arrow_abs], if_abs + 1), Prec::None)?;
            let body = p.expr(&mut Cursor::at(&full_line[..arm_end], arrow_abs + 1), Prec::None)?;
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
                p.expr(&mut Cursor::at(&full_line[..sub_end], arrow_abs + 1), Prec::None)
            })?;
            arms.push(MatchArm {
                pattern,
                guard: None,
                body,
            });
        }
        Ok(())
    }

    /// Resolves the index of the arms `do ... end` block for a `match` starting
    /// at `scrut_start` (returning `scrut_start` for point-free `match do ... end`,
    /// or `trees.len()` when no arms block is found). Kept `#[inline(never)]` so
    /// `parse_match` retains a minimal recursive debug stack frame.
    #[inline(never)]
    fn find_match_arms_block(
        &mut self,
        trees: &[Spanned<TokenTree>],
        scrut_start: usize,
    ) -> usize {
        let first_is_block =
            matches!(trees.get(scrut_start).map(|t| &t.item), Some(TokenTree::Block(_)));
        if first_is_block && block_starts_with_bar(&trees[scrut_start].item) {
            return scrut_start;
        }
        let slice_key = if first_is_block {
            Some((
                trees.as_ptr() as usize,
                trees.len(),
                trees[0].span.key(),
                trees[trees.len() - 1].span.key(),
            ))
        } else {
            None
        };
        if let Some((ptr, len, first_k, last_k)) = slice_key {
            if let Some(&cached) = self
                .barless_match_cache
                .get(&(ptr, len, first_k, last_k, scrut_start))
            {
                return cached.unwrap_or(scrut_start);
            }
        }

        let mut inner: Vec<IfInnerOwner> = Vec::new();
        let mut handle_before_with_count = 0usize;
        let mut pending_cache: Vec<(usize, Option<usize>)> = Vec::new();
        let mut found = trees.len();
        for (k, tok) in trees.iter().enumerate().skip(scrut_start) {
            let prev_is_dot = k > scrut_start
                && matches!(&trees[k - 1].item, TokenTree::Op(op, _) if op == ".");
            let next_is_field_op = matches!(
                trees.get(k + 1).map(|t| &t.item),
                Some(TokenTree::Op(op, _)) if op == "=" || op == "::"
            );
            match &tok.item {
                TokenTree::Block(_) => {
                    if let Some(IfInnerOwner::Match {
                        min_expr_start,
                        first_barless_block,
                    }) = inner.last_mut()
                    {
                        let min_start = *min_expr_start;
                        let is_point_free_arms =
                            k == min_start && block_starts_with_bar(&tok.item);
                        let is_inner_expr_block = !is_point_free_arms
                            && (k == min_start
                                || (k > scrut_start
                                    && is_if_cond_prefix_tok(&trees[k - 1].item)));
                        if !is_inner_expr_block {
                            if let Some(b) = *first_barless_block {
                                if slice_key.is_some() {
                                    pending_cache.push((b, Some(k)));
                                }
                            }
                            inner.pop();
                        } else if k == min_start && !is_point_free_arms {
                            *first_barless_block = Some(k);
                        }
                        continue;
                    }
                    if let Some(&IfInnerOwner::ExpectDo { min_expr_start }) = inner.last() {
                        let is_inner_expr_block = min_expr_start == Some(k)
                            || (min_expr_start.is_some()
                                && k > scrut_start
                                && is_if_cond_prefix_tok(&trees[k - 1].item));
                        if !is_inner_expr_block {
                            inner.pop();
                        }
                        continue;
                    }
                    if !inner.is_empty() {
                        continue;
                    }
                    if k == scrut_start {
                        continue;
                    }
                    if is_if_cond_prefix_tok(&trees[k - 1].item) {
                        continue;
                    }
                    found = k;
                    break;
                }
                TokenTree::Op(op, _) if op == "=" => {
                    if matches!(inner.last(), Some(IfInnerOwner::BindBeforeEq)) {
                        *inner.last_mut().unwrap() = IfInnerOwner::ExpectDo {
                            min_expr_start: Some(k + 1),
                        };
                    }
                }
                TokenTree::Iden(s) if !prev_is_dot && !next_is_field_op => match s.as_str() {
                    "handle" | "restart" => {
                        inner.push(IfInnerOwner::HandleBeforeWith);
                        handle_before_with_count += 1;
                    }
                    "with" => {
                        if handle_before_with_count == 0 {
                            break;
                        }
                        if let Some(pos) = inner
                            .iter()
                            .rposition(|o| matches!(o, IfInnerOwner::HandleBeforeWith))
                        {
                            for popped in inner.drain(pos + 1..) {
                                if let IfInnerOwner::Match {
                                    first_barless_block: Some(b),
                                    ..
                                } = popped
                                {
                                    if slice_key.is_some() {
                                        pending_cache.push((b, None));
                                    }
                                }
                            }
                            *inner.last_mut().unwrap() = IfInnerOwner::ExpectDo {
                                min_expr_start: None,
                            };
                            handle_before_with_count -= 1;
                        } else {
                            break;
                        }
                    }
                    "if-let" | "when-match" => inner.push(IfInnerOwner::BindBeforeEq),
                    "if" => {
                        if !matches!(inner.last(), Some(IfInnerOwner::BindBeforeEq)) {
                            inner.push(IfInnerOwner::ExpectDo {
                                min_expr_start: Some(k + 1),
                            });
                        }
                    }
                    "match" => {
                        inner.push(IfInnerOwner::Match {
                            min_expr_start: k + 1,
                            first_barless_block: None,
                        });
                    }
                    "when-pipe" | "some-pipe" => {
                        inner.push(IfInnerOwner::ExpectDo {
                            min_expr_start: Some(k + 1),
                        });
                    }
                    "handler" | "module" => {
                        inner.push(IfInnerOwner::ExpectDo {
                            min_expr_start: None,
                        });
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        if let Some((ptr, len, first_k, last_k)) = slice_key {
            if found < trees.len() {
                self.barless_match_cache
                    .insert((ptr, len, first_k, last_k, scrut_start), Some(found));
            } else {
                self.barless_match_cache
                    .insert((ptr, len, first_k, last_k, scrut_start), None);
                for (b, res) in pending_cache {
                    self.barless_match_cache
                        .insert((ptr, len, first_k, last_k, b), res);
                }
                for owner in &inner {
                    if let IfInnerOwner::Match {
                        first_barless_block: Some(b),
                        ..
                    } = *owner
                    {
                        self.barless_match_cache
                            .insert((ptr, len, first_k, last_k, b), None);
                    }
                }
            }
        }
        if found < trees.len() {
            found
        } else if first_is_block {
            scrut_start
        } else {
            trees.len()
        }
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
            let err_span = if scrut_end == scrut_start {
                &kw_span
            } else {
                &cur.trees[scrut_end - 1].span
            };
            return Err(Syntax::error(
                "Expected a `do ... end` block of match arms",
                err_span,
            ));
        }

        let is_point_free = scrut_end == scrut_start;
        let scrutinee_opt = if is_point_free {
            None
        } else {
            Some(self.expr(&mut cur.subslice(scrut_start, scrut_end), Prec::None)?)
        };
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
                let if_pos = arrow_pos.and_then(|arrow| {
                    slice[..arrow]
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
                });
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
        if let Some(scrutinee) = scrutinee_opt {
            Ok(Spanned::new(
                AST::Base(Base::match_expr(scrutinee, arms)),
                full_span,
            ))
        } else {
            let param_sym = self.intern_symbol("__match_arg");
            let scrutinee = Spanned::new(AST::Base(Base::Symbol(param_sym)), kw_span.clone());
            let match_node = Spanned::new(
                AST::Base(Base::match_expr(scrutinee, arms)),
                full_span.clone(),
            );
            let pat = Spanned::new(Pattern::Symbol(param_sym), kw_span);
            Ok(Spanned::new(
                AST::Lambda(Lambda::new(pat, match_node)),
                full_span,
            ))
        }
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
                        Some(gs_rel) => Some(p.expr(
                            &mut Cursor::at(&full_line[..arrow_abs], arm_start + gs_rel),
                            Prec::None,
                        )?),
                        None => None,
                    };
                    let body = p.expr(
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
                        Some(gs_abs) => Some(p.expr(
                            &mut Cursor::at(&full_line[..arrow_abs], gs_abs),
                            Prec::None,
                        )?),
                        None => None,
                    };
                    let body = p.expr(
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
                    p.expr(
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
