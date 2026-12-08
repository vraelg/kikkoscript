use crate::{
    common::{
        lit::Lit,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        token::TokenTree,
        tree::{Base, HandleArm, HandleCapabilities, Lambda, MatchArm, Pattern, RestartArm, AST},
    },
};

use super::{Parser, Prec};

/// Returns `true` when a `TokenTree::Block` looks like a record literal or
/// record update (`{ k: v, ... }`, `{ ..base, ... }`, or `{}`) rather than a
/// control-flow or `match`/`handle` arm block.
fn is_record_shaped_block(tt: &TokenTree) -> bool {
    let TokenTree::Block(lines) = tt else {
        return false;
    };
    if lines.is_empty() {
        return true;
    }
    if lines.iter().any(|l| {
        l.item
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op) if op == "->" || op == "="))
    }) {
        return false;
    }
    let first = &lines[0].item;
    matches!(first.first().map(|t| &t.item), Some(TokenTree::Op(op)) if op == "..")
        || matches!(
            (first.first().map(|t| &t.item), first.get(1).map(|t| &t.item)),
            (Some(TokenTree::Iden(_)), Some(TokenTree::Op(op))) if op == ":"
        )
}

/// Splits a `match` / `handle` / `restart` arm line on top-level `|` arm
/// delimiters while preserving `|` inside inline union type annotations
/// (`| x: Int | String -> ...`) before `->`.
fn split_arms_on_bar(tokens: &[Spanned<TokenTree>]) -> Vec<&[Spanned<TokenTree>]> {
    let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
    let mut slice_start = 0usize;
    let mut in_type_ann = false;
    for (idx, tok) in tokens.iter().enumerate() {
        match &tok.item {
            TokenTree::Op(op) if op == ":" => {
                in_type_ann = true;
            }
            TokenTree::Op(op) if op == "->" => {
                in_type_ann = false;
            }
            TokenTree::Iden(kw) if kw == "if" => {
                in_type_ann = false;
            }
            TokenTree::Op(op) if op == "|" && !in_type_ann => {
                if idx > slice_start {
                    arm_slices.push(&tokens[slice_start..idx]);
                }
                slice_start = idx + 1;
            }
            _ => {}
        }
    }
    if slice_start < tokens.len() {
        arm_slices.push(&tokens[slice_start..]);
    }
    arm_slices
}

impl Parser {
    /// Parses `if <cond> { <then> } [else { <otherwise> } | else if ...]`.
    pub(super) fn parse_if(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1; // consume `if`

        let cond_start = *trees_idx;
        let mut cond_end = cond_start;
        while cond_end < trees.len() {
            if matches!(trees[cond_end].item, TokenTree::Block(_)) {
                let has_later_then_block = trees[cond_end + 1..]
                    .iter()
                    .take_while(|t| !matches!(&t.item, TokenTree::Iden(s) if s == "else"))
                    .any(|t| matches!(t.item, TokenTree::Block(_)));
                if has_later_then_block && is_record_shaped_block(&trees[cond_end].item) {
                    cond_end += 1;
                    continue;
                }
                break;
            }
            cond_end += 1;
        }
        if cond_end == cond_start {
            return Err(Syntax::error("Expected a condition after `if`", &kw_span));
        }
        if cond_end >= trees.len() {
            return Err(Syntax::error(
                "Expected a `{ ... }` block after `if` condition",
                &trees[cond_end - 1].span,
            ));
        }

        let cond = self.expr(&trees[cond_start..cond_end], &mut 0, Prec::None)?;
        *trees_idx = cond_end;

        let then_branch = self.rule_prefix(&trees[*trees_idx])?;
        *trees_idx += 1;

        let (else_branch, end_span) = if *trees_idx < trees.len()
            && matches!(&trees[*trees_idx].item, TokenTree::Iden(s) if s == "else")
        {
            let else_kw_span = trees[*trees_idx].span.clone();
            *trees_idx += 1; // consume `else`
            if *trees_idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected `if` or `{ ... }` block after `else`",
                    &else_kw_span,
                ));
            }
            let branch = match &trees[*trees_idx].item {
                TokenTree::Iden(s) if s == "if" => self.parse_if(trees, trees_idx)?,
                TokenTree::Block(_) => {
                    let b = self.rule_prefix(&trees[*trees_idx])?;
                    *trees_idx += 1;
                    b
                }
                other => {
                    return Err(Syntax::error(
                        &format!("Expected `if` or block after `else`, found {}", other),
                        &trees[*trees_idx].span,
                    ))
                }
            };
            let span = branch.span.clone();
            (branch, span)
        } else {
            let span = then_branch.span.clone();
            (
                Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone()),
                span,
            )
        };

        Ok(Spanned::new(
            AST::Base(Base::if_expr(cond, then_branch, else_branch)),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses `match <scrutinee> { [|] <pattern> -> <body> ... }`.
    ///
    /// Accepts newline-separated arms, `|`-prefixed ML-style arms, and optional
    /// trailing/inline commas between arms.
    pub(super) fn parse_match(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1; // consume `match`

        let scrut_start = *trees_idx;
        let mut scrut_end = scrut_start;
        while scrut_end < trees.len() {
            if matches!(trees[scrut_end].item, TokenTree::Block(_)) {
                let has_later_block = trees[scrut_end + 1..]
                    .iter()
                    .any(|t| matches!(t.item, TokenTree::Block(_)));
                if has_later_block && is_record_shaped_block(&trees[scrut_end].item) {
                    scrut_end += 1;
                    continue;
                }
                break;
            }
            scrut_end += 1;
        }
        if scrut_end == scrut_start {
            return Err(Syntax::error(
                "Expected a value to match on after `match`",
                &kw_span,
            ));
        }
        if scrut_end >= trees.len() {
            return Err(Syntax::error(
                "Expected a `{ ... }` block of match arms",
                &trees[scrut_end - 1].span,
            ));
        }

        let scrutinee = self.expr(&trees[scrut_start..scrut_end], &mut 0, Prec::None)?;
        let block_tree = &trees[scrut_end];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = scrut_end + 1;

        let mut arms = Vec::new();
        for line in lines {
            // Split each line on top-level `|` delimiters (preserving union `|`
            // inside type annotations such as `| x: Int | String -> ...`).
            let arm_slices = split_arms_on_bar(&line.item);

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                // Check for a `match` guard (`| pat if cond -> body`): a top-level
                // `if` keyword appearing strictly before the first top-level `->`.
                let arrow_pos = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"));
                let if_pos = arrow_pos.and_then(|arrow| {
                    slice[..arrow]
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if"))
                });
                if let (Some(if_idx), Some(arrow_idx)) = (if_pos, arrow_pos) {
                    if if_idx == 0 {
                        return Err(Syntax::error(
                            "Expected a pattern before `if` guard in `match` arm",
                            &slice[0].span,
                        ));
                    }
                    if if_idx + 1 >= arrow_idx {
                        return Err(Syntax::error(
                            "Expected a boolean guard expression between `if` and `->`",
                            &slice[if_idx].span,
                        ));
                    }
                    if arrow_idx + 1 >= slice.len() {
                        return Err(Syntax::error(
                            "Expected an arm body expression after `->`",
                            &slice[arrow_idx].span,
                        ));
                    }
                    let pat_ast = self.expr(&slice[..if_idx], &mut 0, Prec::None)?;
                    let pattern = self.ast_to_pattern(pat_ast)?;
                    let guard = self.expr(&slice[if_idx + 1..arrow_idx], &mut 0, Prec::None)?;
                    let body = self.expr(&slice[arrow_idx + 1..], &mut 0, Prec::None)?;
                    arms.push(MatchArm {
                        pattern,
                        guard: Some(guard),
                        body,
                    });
                    continue;
                }

                let arm_ast = self.expr(slice, &mut 0, Prec::None)?;
                let arm_span = arm_ast.span.clone();
                match arm_ast.item {
                    AST::Lambda(Lambda { arg, body }) => {
                        arms.push(MatchArm {
                            pattern: arg,
                            guard: None,
                            body: *body,
                        });
                    }
                    AST::Base(Base::Tuple(elems))
                        if !elems.is_empty()
                            && elems.iter().all(|e| matches!(e.item, AST::Lambda(_))) =>
                    {
                        for elem in elems {
                            if let AST::Lambda(Lambda { arg, body }) = elem.item {
                                arms.push(MatchArm {
                                    pattern: arg,
                                    guard: None,
                                    body: *body,
                                });
                            }
                        }
                    }
                    _ => {
                        return Err(Syntax::error(
                            "Expected a `pattern -> body` arm inside `match`",
                            &arm_span,
                        ))
                    }
                }
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`match` expression must contain at least one arm",
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::match_expr(scrutinee, arms)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `handle <expr> { | <EffectExpr> <pattern> -> <body> }`.
    pub(super) fn parse_handle(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        let body_start = *trees_idx;
        if body_start >= trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `{ ... }` handler block after `handle`",
                &kw_span,
            ));
        }

        let (body, arms_block_idx) = if matches!(trees[body_start].item, TokenTree::Block(_))
            && trees
                .get(body_start + 1)
                .is_some_and(|next| matches!(next.item, TokenTree::Block(_)))
        {
            let lines = match &trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let body = self.parse_block(lines, &trees[body_start].span)?;
            (body, body_start + 1)
        } else {
            let mut idx = body_start + 1;
            while idx < trees.len() && !matches!(trees[idx].item, TokenTree::Block(_)) {
                idx += 1;
            }
            if idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a `{ ... }` handler block after `handle` expression",
                    &trees[trees.len() - 1].span,
                ));
            }
            let body = self.expr(&trees[body_start..idx], &mut 0, Prec::None)?;
            (body, idx)
        };

        let block_tree = &trees[arms_block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = arms_block_idx + 1;

        let mut arms = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                    if idx > slice_start {
                        arm_slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                arm_slices.push(&tokens[slice_start..]);
            }

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            "Expected `Effect pattern -> body` inside `handle` arm",
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Expected `Effect pattern -> body` inside `handle` arm",
                        &span,
                    ));
                }

                // Parse effect path: `Ask`, `m1.Read`, `outer.inner.Ask`
                let mut eff = match &lhs[0].item {
                    TokenTree::Label(_) | TokenTree::Iden(_) => self.rule_prefix(&lhs[0])?,
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected an effect name or module path in `handle` arm, found {}",
                                other
                            ),
                            &lhs[0].span,
                        ))
                    }
                };
                let mut pat_start = 1;
                while pat_start + 1 < lhs.len()
                    && matches!(&lhs[pat_start].item, TokenTree::Op(op) if op == ".")
                {
                    let field_tok = &lhs[pat_start + 1];
                    let field_name = match &field_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a field name after `.` in `handle` arm, found {}",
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

                let pattern = if pat_start >= lhs.len() {
                    Spanned::new(Pattern::Wildcard, eff.span.clone())
                } else {
                    let pat_ast = self.expr(&lhs[pat_start..], &mut 0, Prec::None)?;
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.expr(rhs, &mut 0, Prec::None)?;
                arms.push(HandleArm {
                    effect: eff,
                    pattern,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`handle` block must contain at least one handler arm",
                &block_span,
            ));
        }

        let caps = HandleCapabilities {
            resume: self.intern_symbol("resume"),
            invoke_restart: self.intern_symbol("invoke-restart"),
            has_restart: self.intern_symbol("has-restart"),
            available_restarts: self.intern_symbol("available-restarts"),
            decline: self.intern_symbol("decline"),
        };
        Ok(Spanned::new(
            AST::Base(Base::Handle {
                body: Box::new(body),
                arms,
                caps,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `raise <expr>` or `warn <expr>` condition signaling expressions.
    pub(super) fn parse_raise(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        is_warning: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            let kw = if is_warning { "warn" } else { "raise" };
            return Err(Syntax::error(
                &format!("Expected a condition expression after `{}`", kw),
                &kw_span,
            ));
        }
        let expr = self.expr(trees, trees_idx, Prec::Lambda)?;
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
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a cleanup expression after `defer` (e.g. `defer (Close h)` or `defer { ... }`)",
                &kw_span,
            ));
        }
        let expr = self.expr(trees, trees_idx, Prec::None)?;
        let span = Span::combine(&kw_span, &expr.span);
        Ok(Spanned::new(AST::Base(Base::Defer(Box::new(expr))), span))
    }

    /// Parses `restart <body> { | <restart-name> <pattern> -> <recovery> }`.
    pub(super) fn parse_restart(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        let body_start = *trees_idx;
        if body_start >= trees.len() {
            return Err(Syntax::error(
                "Expected an expression and `{ ... }` restart block after `restart`",
                &kw_span,
            ));
        }

        let (body, arms_block_idx) = if matches!(trees[body_start].item, TokenTree::Block(_))
            && trees
                .get(body_start + 1)
                .is_some_and(|next| matches!(next.item, TokenTree::Block(_)))
        {
            let lines = match &trees[body_start].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let body = self.parse_block(lines, &trees[body_start].span)?;
            (body, body_start + 1)
        } else {
            let mut idx = body_start + 1;
            while idx < trees.len() && !matches!(trees[idx].item, TokenTree::Block(_)) {
                idx += 1;
            }
            if idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a `{ ... }` restart block after `restart` expression",
                    &trees[trees.len() - 1].span,
                ));
            }
            let body = self.expr(&trees[body_start..idx], &mut 0, Prec::None)?;
            (body, idx)
        };

        let block_tree = &trees[arms_block_idx];
        let block_span = block_tree.span.clone();
        let lines = match &block_tree.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = arms_block_idx + 1;

        let mut arms = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
                    if idx > slice_start {
                        arm_slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                arm_slices.push(&tokens[slice_start..]);
            }

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            "Expected `restart-name pattern -> body` inside `restart` arm",
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Expected `restart-name pattern -> body` inside `restart` arm",
                        &span,
                    ));
                }

                let name = match &lhs[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a restart name identifier in `restart` arm, found {}",
                                other
                            ),
                            &lhs[0].span,
                        ))
                    }
                };

                let pattern = if lhs.len() == 1 {
                    Spanned::new(Pattern::Wildcard, lhs[0].span.clone())
                } else {
                    let pat_ast = self.expr(&lhs[1..], &mut 0, Prec::None)?;
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.expr(rhs, &mut 0, Prec::None)?;
                arms.push(RestartArm {
                    name,
                    pattern,
                    body: arm_body,
                });
            }
        }

        if arms.is_empty() {
            return Err(Syntax::error(
                "`restart` block must contain at least one recovery arm",
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::Restart {
                body: Box::new(body),
                arms,
            }),
            Span::combine(&kw_span, &block_span),
        ))
    }
}
