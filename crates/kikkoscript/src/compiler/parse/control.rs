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

/// Returns `true` when the token slice immediately following a top-level `|`
/// begins a new `match` / `handle` / `restart` arm (reaching a top-level `->`
/// before any unannotated `|` delimiter) rather than continuing a union type
/// annotation (`expr :: Int | String`) in an arm body.
fn starts_new_arm(rest: &[Spanned<TokenTree>]) -> bool {
    let mut pat_ann = false;
    for tok in rest {
        match &tok.item {
            TokenTree::Op(op, _) if op == "::" => pat_ann = true,
            TokenTree::Op(op, _) if op == "->" => return true,
            TokenTree::Iden(kw) if kw == "if" => pat_ann = false,
            TokenTree::Op(op, _) if op == "|" && !pat_ann => return false,
            _ => {}
        }
    }
    false
}

/// Splits a `match` / `handle` / `restart` arm line on top-level `|` arm
/// delimiters while preserving `|` inside inline union type annotations
/// (`| x :: Int | String -> ...`) before `->` as well as body union annotations
/// (`| 1 -> y :: Int | String | 2 -> 3`).
fn split_arms_on_bar(tokens: &[Spanned<TokenTree>]) -> Vec<&[Spanned<TokenTree>]> {
    let mut arm_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
    let mut slice_start = 0usize;
    let mut in_type_ann = false;
    let mut in_body = false;
    for (idx, tok) in tokens.iter().enumerate() {
        match &tok.item {
            TokenTree::Op(op, _) if op == "::" => {
                in_type_ann = true;
            }
            TokenTree::Op(op, _) if op == "->" => {
                in_type_ann = false;
                in_body = true;
            }
            TokenTree::Iden(kw) if kw == "if" => {
                in_type_ann = false;
            }
            TokenTree::Op(op, _)
                if op == "|"
                    && (!in_type_ann || (in_body && starts_new_arm(&tokens[idx + 1..]))) =>
            {
                if idx > slice_start {
                    arm_slices.push(&tokens[slice_start..idx]);
                }
                slice_start = idx + 1;
                in_type_ann = false;
                in_body = false;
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
    /// Parses ML-style `if <cond> then <then-expr> [else <else-expr>]`.
    pub(super) fn parse_if(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `if`

        if cur.idx >= cur.trees.len()
            || matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "then" || s == "else")
        {
            return Err(Syntax::error("Expected a condition after `if`", &kw_span));
        }

        let cond = self.expr(cur, Prec::Or)?;

        if cur.idx >= cur.trees.len()
            || !matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "then")
        {
            let err_span = cur.trees
                .get(cur.idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| cond.span.clone());
            return Err(Syntax::error(
                "Expected `then` after `if` condition (e.g. `if cond then expr else other`)",
                &err_span,
            ));
        }
        let then_kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `then`

        if cur.idx >= cur.trees.len()
            || matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "else")
        {
            return Err(Syntax::error(
                "Expected an expression after `then`",
                &then_kw_span,
            ));
        }

        let then_branch = self.expr_in_branch_or_lambda(cur)?;

        let (else_branch, end_span) = if cur.idx < cur.trees.len()
            && matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "else")
        {
            let else_kw_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1; // consume `else`
            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error(
                    "Expected an expression after `else`",
                    &else_kw_span,
                ));
            }
            let branch = self.expr_in_branch_or_lambda(cur)?;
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
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // consume `match`

        let scrut_start = cur.idx;
        let mut scrut_end = scrut_start;
        while scrut_end < cur.trees.len() {
            if matches!(cur.trees[scrut_end].item, TokenTree::Block(_)) {
                break;
            }
            scrut_end += 1;
        }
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
            Some(self.expr(&mut Cursor::new(&cur.trees[scrut_start..scrut_end]), Prec::None)?)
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
            // Split each line on top-level `|` delimiters (preserving union `|`
            // inside type annotations such as `| x: Int | String -> ...`).
            let arm_slices = split_arms_on_bar(&line.item);

            for mut slice in arm_slices {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op, _) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                // Check for a `match` guard (`| pat if cond -> body` or `| pat where cond -> body`):
                // a top-level `if` or `where` keyword appearing strictly before the first top-level `->`.
                let arrow_pos = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"));
                let if_pos = arrow_pos.and_then(|arrow| {
                    slice[..arrow]
                        .iter()
                        .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if" || s == "where"))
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
                    let pat_ast = self.expr(&mut Cursor::new(&slice[..if_idx]), Prec::None)?;
                    let pattern = self.ast_to_pattern(pat_ast)?;
                    let guard = self.expr(&mut Cursor::new(&slice[if_idx + 1..arrow_idx]), Prec::None)?;
                    let body = self.expr(&mut Cursor::new(&slice[arrow_idx + 1..]), Prec::None)?;
                    arms.push(MatchArm {
                        pattern,
                        guard: Some(guard),
                        body,
                    });
                    continue;
                }

                let arm_ast = self.expr(&mut Cursor::new(slice), Prec::None)?;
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
                    "then" | "else" | "and" | "or" | "with" | "do" | "end" | "_"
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

        let arms = self.parse_handle_arms(lines, &block_span)?;
        Ok((cap_binding, arms, block_span))
    }

    fn parse_handle_arms(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
    ) -> Result<Vec<HandleArm<Spanned<AST>, SharedSymbol>>, Syntax> {
        let mut arms = Vec::new();
        for line in lines {
            for mut slice in split_arms_on_bar(&line.item) {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op, _) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            "Expected `Effect pattern -> body` or `raise pattern -> body` inside handler arm",
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Expected `Effect pattern -> body` or `raise pattern -> body` inside handler arm",
                        &span,
                    ));
                }

                // Optional `if <guard>` or `where <guard>` strictly before `->` (symmetric with `match` guards).
                let (head_slice, guard) = if let Some(if_idx) = lhs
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
                    let g = self.expr(&mut Cursor::new(&lhs[if_idx + 1..]), Prec::None)?;
                    (&lhs[..if_idx], Some(g))
                } else {
                    (lhs, None)
                };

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
                        // Parse generative effect path: `Ask`, `m1.Read`, `outer.inner.Ask`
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
                            let pat_ast = self.expr(&mut Cursor::new(&head_slice[pat_start..]), Prec::None)?;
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

                let arm_body = self.expr(&mut Cursor::new(rhs), Prec::None)?;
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
            self.expr(&mut Cursor::new(&cur.trees[body_start..with_idx]), Prec::None)?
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
        if let TokenTree::Lit(Lit::Keyword(tag)) = &pat_slice[0].item {
            let tag_span = pat_slice[0].span.clone();
            let tag_pat = Spanned::new(Pattern::Lit(Lit::Keyword(tag.clone())), tag_span.clone());
            if pat_slice.len() == 1 {
                let wild = Spanned::new(Pattern::Wildcard, tag_span.clone());
                return Ok(Spanned::new(Pattern::Tuple(vec![tag_pat, wild]), tag_span));
            }
            let mut pat_cur = Cursor::new(&pat_slice[1..]);
            let payload_ast = self.expr(&mut pat_cur, Prec::None)?;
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
        let pat_ast = self.expr(&mut Cursor::new(pat_slice), Prec::None)?;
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
                | TokenTree::Form(_)
                | TokenTree::List(_)
                | TokenTree::Brace(_)
                | TokenTree::NsBrace(_, _)
                | TokenTree::Set(_)
                | TokenTree::Block(_) => true,
                TokenTree::Iden(s) => {
                    !matches!(s.as_str(), "then" | "else" | "and" | "or" | "with" | "as")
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
        let expr = self.expr(cur, Prec::None)?;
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
                let arms =
                    self.parse_condition_phaser_arms(block_lines, &block_span, is_warn, kw_name)?;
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
                let arms = self.parse_handle_arms(block_lines, &block_span)?;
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
                    "then" | "else" | "and" | "or" | "with" | "do" | "end" | "_"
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
            for mut slice in split_arms_on_bar(&line.item) {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op, _) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                    .ok_or_else(|| {
                        let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                        Syntax::error(
                            &format!("Expected `pattern -> body` inside `{}` arm", form_name),
                            &span,
                        )
                    })?;

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        &format!("Expected `pattern -> body` inside `{}` arm", form_name),
                        &span,
                    ));
                }

                // Optional `if <guard>` or `where <guard>` strictly before `->`.
                let (pat_slice, guard) = if let Some(if_idx) = lhs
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
                    let g = self.expr(&mut Cursor::new(&lhs[if_idx + 1..]), Prec::None)?;
                    (&lhs[..if_idx], Some(g))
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

                let arm_body = self.expr(&mut Cursor::new(rhs), Prec::None)?;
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
            for mut slice in split_arms_on_bar(&line.item) {
                if let Some(last) = slice.last() {
                    if matches!(&last.item, TokenTree::Op(op, _) if op == ",") {
                        slice = &slice[..slice.len() - 1];
                    }
                }
                if slice.is_empty() {
                    continue;
                }

                let arrow_idx = slice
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

                let lhs = &slice[..arrow_idx];
                let rhs = &slice[arrow_idx + 1..];
                if lhs.is_empty() || rhs.is_empty() {
                    let span = Spanned::build(slice).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        &format!(
                            "Expected `:restart-name pattern -> body` inside `{}` arm",
                            form_name
                        ),
                        &span,
                    ));
                }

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
                    let pat_ast = self.expr(&mut Cursor::new(&lhs[1..]), Prec::None)?;
                    self.ast_to_pattern(pat_ast)?
                };

                let arm_body = self.expr(&mut Cursor::new(rhs), Prec::None)?;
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
            self.expr(&mut Cursor::new(&cur.trees[body_start..with_idx]), Prec::None)?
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
