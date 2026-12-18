use crate::{
    common::{
        Span, Spanned,
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, TokenTree},
        tree::{
            parse_trait_constraints, Base, BinOp, ImplDecl, Pattern, RecordContract, Sugar,
            TraitDecl, TraitMethodSig, TypeDecl, TypeDeclBody, TypeExpr, UseImport, UseItems,
            VariantDef, AST,
        },
    },
};

use super::{Cursor, Parser, Prec};

type PubExportEntries = Vec<(Spanned<String>, Spanned<String>)>;

impl Parser {
    /// Parses `[opaque] type Name [a b ...] = | Ctor1 Payload | Ctor2` (closed ADT),
    /// `[opaque] type Name [a ...] = TypeExpr` (alias), or
    /// `[opaque] type Name [a ...] = BaseType where predicate-or-regex` (boundary contract).
    pub(super) fn parse_type_decl(
        &mut self,
        cur: &mut Cursor<'_>,
        is_opaque: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if is_opaque {
            // Consume the `type` token immediately following contextual `opaque`.
            cur.idx += 1;
        }
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized type name after `type`",
                &kw_span,
            ));
        }

        let name = match &cur.trees[cur.idx].item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a capitalized type name after `type`, found {}", other),
                    &cur.trees[cur.idx].span,
                ))
            }
        };
        cur.idx += 1;

        let mut params = Vec::new();
        let mut seen_params = HashSet::new();
        while cur.idx < cur.trees.len() {
            match &cur.trees[cur.idx].item {
                TokenTree::Op(op, _) if op == "=" => {
                    cur.idx += 1;
                    break;
                }
                TokenTree::Iden(param_name) => {
                    if !seen_params.insert(param_name.clone()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate type parameter `{}` in `type {}`",
                                param_name, name
                            ),
                            &cur.trees[cur.idx].span,
                        ));
                    }
                    params.push(self.intern_user_symbol(param_name, &cur.trees[cur.idx].span)?);
                    cur.idx += 1;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase type parameter or `=` in `type {}`, found {}",
                            name, other
                        ),
                        &cur.trees[cur.idx].span,
                    ))
                }
            }
        }

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!("Expected type definition after `=` in `type {}`", name),
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }

        let rhs = &cur.trees[cur.idx..];
        let end_span = rhs.last().unwrap().span.clone();
        cur.idx = cur.trees.len();

        let is_braced_adt = rhs.len() == 1
            && matches!(&rhs[0].item, TokenTree::Block(lines) if lines
                .iter()
                .find(|l| !l.item.is_empty())
                .and_then(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|")));

        let body = if is_braced_adt {
            let lines = match &rhs[0].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };
            let mut variants = Vec::new();
            let mut seen_ctors = HashSet::new();
            for line in lines {
                self.parse_variant_line(&line.item, &name, &mut seen_ctors, &mut variants)?;
            }
            if variants.is_empty() {
                return Err(Syntax::error(
                    &format!("`type {}` must declare at least one constructor", name),
                    &rhs[0].span,
                ));
            }
            TypeDeclBody::Adt(variants)
        } else if matches!(&rhs[0].item, TokenTree::Op(op, _) if op == "|") {
            let mut variants = Vec::new();
            let mut seen_ctors = HashSet::new();
            self.parse_variant_line(rhs, &name, &mut seen_ctors, &mut variants)?;
            if variants.is_empty() {
                return Err(Syntax::error(
                    &format!("`type {}` must declare at least one constructor", name),
                    &rhs[0].span,
                ));
            }
            TypeDeclBody::Adt(variants)
        } else if let Some(where_pos) = rhs
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "where"))
        {
            let base_slice = &rhs[..where_pos];
            let pred_slice = &rhs[where_pos + 1..];
            if base_slice.is_empty() {
                return Err(Syntax::error(
                    &format!("Expected a base type before `where` in `type {}`", name),
                    &rhs[where_pos].span,
                ));
            }
            if pred_slice.is_empty() {
                return Err(Syntax::error(
                    &format!(
                        "Expected a predicate function or regex after `where` in `type {}`",
                        name
                    ),
                    &rhs[where_pos].span,
                ));
            }
            let mut base_cur = Cursor::new(base_slice);
            let base_ast = self.expr_in_type_mode(&mut base_cur, Prec::None)?;
            if base_cur.idx < base_slice.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens before `where` in contract type definition",
                    &base_slice[base_cur.idx].span,
                ));
            }
            let base = TypeExpr::try_from_ast(base_ast)
                .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;

            let mut pred_cur = Cursor::new(pred_slice);
            let pred_ast = self.expr(&mut pred_cur, Prec::None)?;
            if pred_cur.idx < pred_slice.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in `where` contract predicate",
                    &pred_slice[pred_cur.idx].span,
                ));
            }

            let mut suffix = 0usize;
            let check_field_name = loop {
                let candidate = format!("__contract_{}_{}", name, suffix);
                if !self.symbols.contains_key(&candidate) {
                    break candidate;
                }
                suffix += 1;
            };
            let check_sym = self.intern_symbol(&check_field_name);
            TypeDeclBody::Contract {
                base,
                predicate: Box::new(pred_ast),
                check_sym,
                check_field_name,
            }
        } else {
            let mut rhs_cur = Cursor::new(rhs);
            let rhs_ast = self.expr_in_type_mode(&mut rhs_cur, Prec::None)?;
            if rhs_cur.idx < rhs.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in `type` alias definition",
                    &rhs[rhs_cur.idx].span,
                ));
            }
            let ty_expr = TypeExpr::try_from_ast(rhs_ast)
                .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
            TypeDeclBody::Alias(ty_expr)
        };

        Ok(Spanned::new(
            AST::Base(Base::TypeDecl(Box::new(TypeDecl {
                name,
                params,
                is_opaque,
                body,
            }))),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses `[opaque] record Name [a b ...] = { field :: Type, ... } [where pred]`.
    pub(super) fn parse_record_decl(
        &mut self,
        cur: &mut Cursor<'_>,
        is_opaque: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if is_opaque {
            // Consume `record` immediately following contextual `opaque`.
            cur.idx += 1;
        }
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized record name after `record`",
                &kw_span,
            ));
        }

        let name = match &cur.trees[cur.idx].item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized record name after `record`, found {}",
                        other
                    ),
                    &cur.trees[cur.idx].span,
                ))
            }
        };
        cur.idx += 1;

        let mut params = Vec::new();
        let mut seen_params = HashSet::new();
        let mut saw_eq = false;
        while cur.idx < cur.trees.len() {
            match &cur.trees[cur.idx].item {
                TokenTree::Op(op, _) if op == "=" => {
                    cur.idx += 1;
                    saw_eq = true;
                    break;
                }
                TokenTree::Iden(param_name) => {
                    if !seen_params.insert(param_name.clone()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate type parameter `{}` in `record {}`",
                                param_name, name
                            ),
                            &cur.trees[cur.idx].span,
                        ));
                    }
                    params.push(self.intern_user_symbol(param_name, &cur.trees[cur.idx].span)?);
                    cur.idx += 1;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase type parameter or `=` in `record {}`, found {}",
                            name, other
                        ),
                        &cur.trees[cur.idx].span,
                    ))
                }
            }
        }
        if !saw_eq || cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected `= {{ field :: Type, ... }}` in `record {}` declaration",
                    name
                ),
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }

        let brace_tok = &cur.trees[cur.idx];
        let brace_span = brace_tok.span.clone();
        let lines = match &brace_tok.item {
            TokenTree::Brace(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `{{ field :: Type, ... }}` field list in `record {}`, found {}",
                        name, other
                    ),
                    &brace_span,
                ))
            }
        };
        cur.idx += 1;

        let mut fields = Vec::new();
        let mut seen_fields = HashSet::new();
        for line in lines {
            for entry in Parser::split_top_level_commas(&line.item, true) {
                if entry.is_empty() {
                    continue;
                }
                let field_name = match &entry[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a field name inside `record {}`, found {}",
                                name, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen_fields.insert(field_name.clone()) {
                    return Err(Syntax::error(
                        &format!("Duplicate field `{}` in `record {}`", field_name, name),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op, _) if op == "::") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `{} :: Type` inside `record {}`",
                            field_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                let ty_slice = &entry[2..];
                let mut ty_cur = Cursor::new(ty_slice);
                let ty_ast = self.expr_in_type_mode(&mut ty_cur, Prec::None)?;
                if ty_cur.idx < ty_slice.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in type of field `{}` in `record {}`",
                            field_name, name
                        ),
                        &ty_slice[ty_cur.idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                fields.push((field_name, ty_expr));
            }
        }

        if fields.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "`record {}` must declare at least one field (use `type {} = | {}` for empty nominal markers)",
                    name, name, name
                ),
                &brace_span,
            ));
        }

        // Optional trailing `where <predicate>` boundary contract on the record.
        let mut end_span = brace_span;
        let contract = if cur.idx < cur.trees.len()
            && matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "where")
        {
            let where_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;
            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error(
                    &format!("Expected a predicate function after `where` in `record {}`", name),
                    &where_span,
                ));
            }
            let pred_slice = &cur.trees[cur.idx..];
            let mut pred_cur = Cursor::new(pred_slice);
            let pred_ast = self.expr(&mut pred_cur, Prec::None)?;
            if pred_cur.idx < pred_slice.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in `where` record contract predicate",
                    &pred_slice[pred_cur.idx].span,
                ));
            }
            end_span = pred_ast.span.clone();
            cur.idx = cur.trees.len();

            let mut suffix = 0usize;
            let check_field_name = loop {
                let candidate = format!("__contract_{}_{}", name, suffix);
                if !self.symbols.contains_key(&candidate) {
                    break candidate;
                }
                suffix += 1;
            };
            let check_sym = self.intern_symbol(&check_field_name);
            Some(Box::new(RecordContract {
                predicate: Box::new(pred_ast),
                check_sym,
                check_field_name,
            }))
        } else {
            None
        };

        Ok(Spanned::new(
            AST::Base(Base::TypeDecl(Box::new(TypeDecl {
                name,
                params,
                is_opaque,
                body: TypeDeclBody::Record { fields, contract },
            }))),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses a Raku-inspired `grammar [Name] do [include Base] [token|rule|regex name { ... }]+ end`
    /// declaration, lowering directly onto KK's Raku S05 grammar record representation
    /// (binding `Name` in scope when named so `Name.rule` exports every rule directly).
    pub(super) fn parse_grammar(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a grammar name and `do ... end` block after `grammar`",
                &kw_span,
            ));
        }

        let binding_name = match &cur.trees[cur.idx].item {
            TokenTree::Label(n) | TokenTree::Iden(n) => {
                let sp = cur.trees[cur.idx].span.clone();
                let n = n.clone();
                cur.idx += 1;
                Some((n, sp))
            }
            TokenTree::Block(_) => None,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected grammar name or `do ... end` block after `grammar`, found {}",
                        other
                    ),
                    &cur.trees[cur.idx].span,
                ))
            }
        };

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected `do ... end` body block for `grammar`",
                &kw_span,
            ));
        }
        let block_tok = &cur.trees[cur.idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `do ... end` body block for `grammar`, found {}",
                        other
                    ),
                    &block_span,
                ))
            }
        };
        cur.idx += 1;

        let mut includes: Vec<Spanned<AST>> = Vec::new();
        let mut rules: Vec<(String, Spanned<AST>)> = Vec::new();
        let mut seen_rules: HashSet<String> = HashSet::new();

        for line in lines {
            let toks = &line.item;
            if toks.is_empty() {
                continue;
            }
            match &toks[0].item {
                TokenTree::Iden(kw) if kw == "include" => {
                    if toks.len() < 2 {
                        return Err(Syntax::error(
                            "Expected a base grammar expression after `include`",
                            &toks[0].span,
                        ));
                    }
                    let mut cur = Cursor::at(toks, 1);
                    let base_expr = self.expr(&mut cur, Prec::None)?;
                    if !cur.is_eof() {
                        return Err(Syntax::error(
                            "Unexpected trailing tokens after `include` inside `grammar`",
                            &toks[cur.idx].span,
                        ));
                    }
                    includes.push(base_expr);
                }
                TokenTree::Iden(kw) if matches!(kw.as_str(), "token" | "rule" | "regex") => {
                    if toks.len() != 3 {
                        return Err(Syntax::error(
                            &format!(
                                "Expected `{} <name> {{ <pattern> }}` inside `grammar`",
                                kw
                            ),
                            &line.span,
                        ));
                    }
                    let rule_name = match &toks[1].item {
                        TokenTree::Iden(n) | TokenTree::Label(n) => n.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected rule identifier after `{}`, found {}",
                                    kw, other
                                ),
                                &toks[1].span,
                            ))
                        }
                    };
                    if !seen_rules.insert(rule_name.clone()) {
                        return Err(Syntax::error(
                            &format!("Duplicate grammar rule `{}` in `grammar` block", rule_name),
                            &toks[1].span,
                        ));
                    }
                    let rx_ast = match &toks[2].item {
                        TokenTree::Lit(lit @ crate::common::Lit::Regex(_)) => {
                            Spanned::new(AST::Base(Base::Lit(lit.clone())), toks[2].span.clone())
                        }
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected compiled regex body `{{ ... }}` for `{} {}`, found {}",
                                    kw, rule_name, other
                                ),
                                &toks[2].span,
                            ))
                        }
                    };
                    rules.push((rule_name, rx_ast));
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `token`, `rule`, `regex`, or `include` inside `grammar`, found {}",
                            other
                        ),
                        &toks[0].span,
                    ))
                }
            }
        }

        if includes.is_empty() && rules.is_empty() {
            return Err(Syntax::error(
                "`grammar` block must declare at least one rule or `include` a base grammar",
                &block_span,
            ));
        }

        let full_span = Span::combine(&kw_span, &block_span);
        let grammar_expr = if includes.is_empty() {
            Spanned::new(AST::Base(Base::Record(rules)), full_span.clone())
        } else {
            let mut iter = includes.into_iter();
            let mut acc = iter.next().unwrap();
            for next_inc in iter {
                let sp = Span::combine(&acc.span, &next_inc.span);
                let merge_fn = Spanned::new(
                    AST::Base(Base::Builtin(crate::common::Builtin::RecordMerge)),
                    sp.clone(),
                );
                let partial = Spanned::new(
                    AST::Base(Base::Call(Box::new(merge_fn), Box::new(acc))),
                    sp.clone(),
                );
                acc = Spanned::new(
                    AST::Base(Base::Call(Box::new(partial), Box::new(next_inc))),
                    sp,
                );
            }
            if rules.is_empty() {
                acc
            } else {
                Spanned::new(
                    AST::Base(Base::RecordUpdate(Box::new(acc), rules)),
                    full_span.clone(),
                )
            }
        };

        if let Some((gname, gspan)) = binding_name {
            let sym = self.intern_user_symbol(&gname, &gspan)?;
            let pat = Spanned::new(Pattern::Symbol(sym), gspan);
            Ok(Spanned::new(
                AST::Base(Base::assign(pat, grammar_expr)),
                full_span,
            ))
        } else {
            Ok(grammar_expr)
        }
    }

    /// Parses a static single-parameter trait declaration:
    /// `trait Describe a = { describe: a -> String }` (with optional `=`).
    pub(super) fn parse_trait(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized trait name after `trait`",
                &kw_span,
            ));
        }

        let name_tok = &cur.trees[cur.idx];
        let name = match &name_tok.item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized trait name after `trait`, found {}",
                        other
                    ),
                    &name_tok.span,
                ))
            }
        };
        let trait_sym = Spanned::new(
            self.intern_user_symbol(&name, &name_tok.span)?,
            name_tok.span.clone(),
        );
        cur.idx += 1;

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected at least one lowercase type parameter after `trait {}` (e.g. `trait {} a = do ... end`)",
                    name, name
                ),
                &name_tok.span,
            ));
        }
        let mut params: Vec<(SharedSymbol, String)> = Vec::new();
        while cur.idx < cur.trees.len() {
            match &cur.trees[cur.idx].item {
                TokenTree::Iden(kw) if kw == "can" => break,
                TokenTree::Iden(p) if ResIden::try_new(p).is_none() => {
                    if params.iter().any(|(_, existing)| existing == p) {
                        return Err(Syntax::error(
                            &format!("Duplicate type parameter `{}` in `trait {}`", p, name),
                            &cur.trees[cur.idx].span,
                        ));
                    }
                    let sym = self.intern_user_symbol(p, &cur.trees[cur.idx].span)?;
                    let pname = p.clone();
                    cur.idx += 1;
                    params.push((sym, pname));
                }
                _ => break,
            }
        }
        if params.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "Expected at least one lowercase type parameter for `trait {}` (e.g. `a`), found {}",
                    name, cur.trees[cur.idx].item
                ),
                &cur.trees[cur.idx].span,
            ));
        }
        let param_summary = params
            .iter()
            .map(|(_, p)| p.as_str())
            .collect::<Vec<_>>()
            .join(" ");

        // Optional effect-row parameter: `trait Render a can e = do ... end`.
        let effect_param = if matches!(
            cur.trees.get(cur.idx).map(|t| &t.item),
            Some(TokenTree::Iden(kw)) if kw == "can"
        ) {
            let can_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;
            match cur.trees.get(cur.idx).map(|t| (&t.item, &t.span)) {
                Some((TokenTree::Iden(ep), sp)) if ResIden::try_new(ep).is_none() => {
                    let sym = self.intern_user_symbol(ep, sp)?;
                    let ep_name = ep.clone();
                    cur.idx += 1;
                    Some((sym, ep_name))
                }
                Some((other, sp)) => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase effect variable after `can` in `trait {} {}` (e.g. `can e`), found {}",
                            name, param_summary, other
                        ),
                        sp,
                    ));
                }
                None => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase effect variable after `can` in `trait {} {}` (e.g. `can e`)",
                            name, param_summary
                        ),
                        &can_span,
                    ));
                }
            }
        } else {
            None
        };

        // Accept optional `=` (`trait Describe a = do ... end` or `trait Describe a do ... end`).
        if cur.idx < cur.trees.len()
            && matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "=")
        {
            cur.idx += 1;
        }

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected `do method :: Type ... end` body for `trait {} {}`",
                    name, param_summary
                ),
                &kw_span,
            ));
        }

        let block_tok = &cur.trees[cur.idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `do ... end` method signature block for `trait {} {}`, found {}",
                        name, param_summary, other
                    ),
                    &block_span,
                ))
            }
        };
        cur.idx += 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let slices = Parser::split_top_level_commas(&line.item, true);
            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a lowercase method name in `trait {}`, found {}",
                                name, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!("Duplicate method `{}` in `trait {}`", method_name, name),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op, _) if op == "::") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `method :: Type` signature for `{}` in `trait {}`",
                            method_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                let ty_tokens = &entry[2..];
                let mut ty_cur = Cursor::new(ty_tokens);
                let ty_ast = self.expr_in_type_mode(&mut ty_cur, Prec::None)?;
                if ty_cur.idx < ty_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in type signature of `{}.{}`",
                            name, method_name
                        ),
                        &ty_tokens[ty_cur.idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                let method_sym = Spanned::new(
                    self.intern_user_symbol(&method_name, &entry[0].span)?,
                    entry[0].span.clone(),
                );
                methods.push(TraitMethodSig {
                    name: method_name,
                    sym: method_sym,
                    ty: ty_expr,
                });
            }
        }

        if methods.is_empty() {
            return Err(Syntax::error(
                &format!("`trait {}` must declare at least one method", name),
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::Trait(Box::new(TraitDecl {
                name,
                sym: trait_sym,
                params,
                effect_param,
                methods,
            }))),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses a static trait implementation:
    /// `impl [Constraints =>] Trait Target = { method = fn, ... }` (with optional `=`).
    pub(super) fn parse_impl(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected `<Trait> <Type> = { method = fn, ... }` after `impl`",
                &kw_span,
            ));
        }

        // Scan header tokens up to the `=` (if present) or `{ ... }` body block.
        // Note: a structural record target `{ name: String }` may itself be a
        // `TokenTree::Block`, so find the LAST `TokenTree::Block` in `cur.trees[cur.idx..]`.
        let header_start = cur.idx;
        let mut block_idx = None;
        for idx in (header_start..cur.trees.len()).rev() {
            if matches!(cur.trees[idx].item, TokenTree::Block(_)) {
                block_idx = Some(idx);
                break;
            }
        }
        let Some(block_idx) = block_idx else {
            return Err(Syntax::error(
                "Expected `{ method = fn, ... }` body in `impl` declaration",
                &cur.trees[header_start].span,
            ));
        };

        let mut header_end = block_idx;
        if header_end > header_start
            && matches!(&cur.trees[header_end - 1].item, TokenTree::Op(op, _) if op == "=")
        {
            header_end -= 1;
        }
        let header = &cur.trees[header_start..header_end];
        if header.is_empty() {
            return Err(Syntax::error(
                "Expected `<Trait> <Type>` header before `{ ... }` in `impl`",
                &cur.trees[block_idx].span,
            ));
        }

        // Split optional `Constraints => Trait [for] Target` OR
        // `Trait [for] Target where Constraints`.
        let fat_arrow_pos = header
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "=>"));
        let where_pos = header
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "where"));
        if let (Some(_), Some(wp)) = (fat_arrow_pos, where_pos) {
            return Err(Syntax::error(
                "Use either `impl Constraint => Trait for Type { ... }` or `impl Trait for Type where Constraint { ... }`, not both",
                &header[wp].span,
            ));
        }
        let (constraints, head_slice) = match (fat_arrow_pos, where_pos) {
            (Some(pos), None) => {
                let lhs_tokens = &header[..pos];
                let rhs_tokens = &header[pos + 1..];
                if lhs_tokens.is_empty() || rhs_tokens.is_empty() {
                    return Err(Syntax::error(
                        "Expected `Constraint => Trait for Type` in `impl` header",
                        &header[pos].span,
                    ));
                }
                let mut lhs_cur = Cursor::new(lhs_tokens);
                let lhs_ast = self.expr_in_type_mode(&mut lhs_cur, Prec::None)?;
                if lhs_cur.idx < lhs_tokens.len() {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in `impl` constraints before `=>`",
                        &lhs_tokens[lhs_cur.idx].span,
                    ));
                }
                let cs = parse_trait_constraints(lhs_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                (cs, rhs_tokens)
            }
            (None, Some(pos)) => {
                let lhs_tokens = &header[..pos];
                let rhs_tokens = &header[pos + 1..];
                if lhs_tokens.is_empty() || rhs_tokens.is_empty() {
                    return Err(Syntax::error(
                        "Expected `Trait for Type where Constraint` in `impl` header",
                        &header[pos].span,
                    ));
                }
                let mut rhs_cur = Cursor::new(rhs_tokens);
                let rhs_ast = self.expr_in_type_mode(&mut rhs_cur, Prec::None)?;
                if rhs_cur.idx < rhs_tokens.len() {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in `impl` constraints after `where`",
                        &rhs_tokens[rhs_cur.idx].span,
                    ));
                }
                let cs = parse_trait_constraints(rhs_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                (cs, lhs_tokens)
            }
            _ => (Vec::new(), header),
        };

        let trait_tok = &head_slice[0];
        let trait_span = trait_tok.span.clone();
        let trait_name = match &trait_tok.item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized trait name in `impl` header, found {}",
                        other
                    ),
                    &trait_span,
                ))
            }
        };

        // Accept optional `for` separator: `impl To-String for Int do ... end` or `impl To-String Int do ... end`.
        let target_start = if matches!(
            head_slice.get(1).map(|t| &t.item),
            Some(TokenTree::Iden(kw)) if kw == "for"
        ) {
            2
        } else {
            1
        };
        let target_tokens = &head_slice[target_start..];
        if target_tokens.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "Expected a target type after `impl {}` (e.g. `impl {} for Int {{ ... }}`)",
                    trait_name, trait_name
                ),
                &trait_span,
            ));
        }
        let mut target_cur = Cursor::new(target_tokens);
        let target_ast = self.expr_in_type_mode(&mut target_cur, Prec::None)?;
        if target_cur.idx < target_tokens.len() {
            return Err(Syntax::error(
                &format!(
                    "Unexpected trailing tokens in target type of `impl {}`",
                    trait_name
                ),
                &target_tokens[target_cur.idx].span,
            ));
        }
        let (target_ast, impl_effect) = match target_ast.item {
            AST::Base(Base::BinOp(BinOp::Div, left, rhs))
                if matches!(rhs.item, AST::Sugar(Sugar::EffectRow(_))) =>
            {
                let eff_row = match rhs.item {
                    AST::Sugar(Sugar::EffectRow(r)) => r,
                    _ => unreachable!(),
                };
                (*left, Some(eff_row))
            }
            _ => (target_ast, None),
        };
        let target = TypeExpr::try_from_ast(target_ast)
            .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;

        let block_tok = &cur.trees[block_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx = block_idx + 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let slices = Parser::split_top_level_commas(&line.item, false);
            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a method definition `name = fn` inside `impl {}`, found {}",
                                trait_name, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if crate::compiler::interface::is_reserved_compiler_ident(&method_name) {
                    return Err(Syntax::error(
                        &format!(
                            "Identifier `{}` uses a compiler-reserved internal prefix",
                            method_name
                        ),
                        &entry[0].span,
                    ));
                }
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate method `{}` inside `impl {}`",
                            method_name, trait_name
                        ),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `{} = <function>` inside `impl {}`",
                            method_name, trait_name
                        ),
                        &entry[0].span,
                    ));
                }
                let impl_tokens = &entry[2..];
                let mut impl_cur = Cursor::new(impl_tokens);
                let impl_ast = self.expr(&mut impl_cur, Prec::None)?;
                if impl_cur.idx < impl_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in implementation of `{}` inside `impl {}`",
                            method_name, trait_name
                        ),
                        &impl_tokens[impl_cur.idx].span,
                    ));
                }
                methods.push((method_name, entry[0].span.clone(), impl_ast));
            }
        }

        if methods.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "`impl {}` must implement at least one method",
                    trait_name
                ),
                &block_span,
            ));
        }

        let mut suffix = self.symbols.len();
        let dict_field_name = loop {
            let candidate = format!("__impl_{}_{}", trait_name, suffix);
            if !self.symbols.contains_key(&candidate) {
                break candidate;
            }
            suffix += 1;
        };
        let dict_sym = self.intern_symbol(&dict_field_name);

        Ok(Spanned::new(
            AST::Base(Base::Impl(Box::new(ImplDecl {
                constraints,
                trait_name,
                trait_span,
                target,
                effect: impl_effect,
                dict_sym,
                dict_field_name,
                methods,
            }))),
            Span::combine(&kw_span, &block_span),
        ))
    }

    fn parse_variant_line(
        &mut self,
        tokens: &[Spanned<TokenTree>],
        type_name: &str,
        seen_ctors: &mut HashSet<String>,
        out: &mut Vec<VariantDef>,
    ) -> Result<(), Syntax> {
        let mut slice_start = 0;
        let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op, _) if op == "|") {
                if idx > slice_start {
                    slices.push(&tokens[slice_start..idx]);
                }
                slice_start = idx + 1;
            }
        }
        if slice_start < tokens.len() {
            slices.push(&tokens[slice_start..]);
        }

        for slice in slices {
            if slice.is_empty() {
                continue;
            }
            let ctor_span = Spanned::build(slice).unwrap();
            let ctor_name = match &slice[0].item {
                TokenTree::Label(label) => label.clone(),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a capitalized constructor name after `|` in `type {}`, found {}",
                            type_name, other
                        ),
                        &slice[0].span,
                    ))
                }
            };
            if !seen_ctors.insert(ctor_name.clone()) {
                return Err(Syntax::error(
                    &format!(
                        "Duplicate constructor `{}` in `type {}`",
                        ctor_name, type_name
                    ),
                    &slice[0].span,
                ));
            }
            let payload = if slice.len() == 1 {
                None
            } else {
                let mut payload_cur = Cursor::new(&slice[1..]);
                let payload_ast =
                    self.expr_in_type_mode(&mut payload_cur, Prec::None)?;
                if payload_cur.idx < slice.len() - 1 {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in variant constructor payload type",
                        &slice[1 + payload_cur.idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(payload_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                Some(ty_expr)
            };
            out.push(VariantDef {
                name: ctor_name,
                payload,
                span: ctor_span,
            });
        }
        Ok(())
    }

    pub(super) fn parse_effect(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected an effect label after `effect`",
                &kw_span,
            ));
        }
        let target = &cur.trees[cur.idx];
        match &target.item {
            TokenTree::Label(label_name) => {
                let name = label_name.clone();
                let label_span = target.span.clone();
                cur.idx += 1;
                if matches!(
                    cur.trees.get(cur.idx).map(|t| &t.item),
                    Some(TokenTree::Op(op, _)) if op == "="
                ) {
                    let eq_span = cur.trees[cur.idx].span.clone();
                    cur.idx += 1;
                    let (row, rhs_span) =
                        self.parse_can_effect_spec(cur, &eq_span, false)?;
                    return Ok(Spanned::new(
                        AST::Base(Base::EffectAlias(name, Box::new(row))),
                        Span::combine(&kw_span, &rhs_span),
                    ));
                }
                if matches!(
                    cur.trees.get(cur.idx).map(|t| &t.item),
                    Some(TokenTree::Op(op, _)) if op == "::"
                ) {
                    let sig_span = cur.trees[cur.idx].span.clone();
                    return Err(Syntax::error_with_note(
                        &format!(
                            "Effect declarations do not take inline `::` type signatures; write `effect {}`",
                            name
                        ),
                        crate::compiler::syntax::Note::new_with_hint(
                            &format!(
                                "Payload and return types for `effect {}` are inferred from perform/handle sites (or use `effect {} = (Eff1, Eff2)` for an effect alias)",
                                name, name
                            ),
                            &Span::combine(&kw_span, &sig_span),
                        ),
                    ));
                }
                let sym = self.intern_user_symbol(&name, &label_span)?;
                Ok(Spanned::new(
                    AST::Base(Base::Effect(sym, name)),
                    Span::combine(&kw_span, &label_span),
                ))
            }
            other => Err(Syntax::error(
                &format!("Expected a capitalized effect label, found {}", other),
                &target.span,
            )),
        }
    }

    /// Parses `mod { ... }` module definitions.
    pub(super) fn parse_mod(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error("Expected `{ ... }` block after `mod`", &kw_span));
        }
        let block_tok = &cur.trees[cur.idx];
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!("Expected `{{ ... }}` block after `mod`, found {}", other),
                    &block_tok.span,
                ))
            }
        };
        let block_span = block_tok.span.clone();
        cur.idx += 1;
        let block = self.parse_block(lines, &block_span)?;
        Ok(Spanned::new(
            AST::Base(Base::module(block)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `@pub { Name, local as exported, ... }` or `@pub use ...`.
    pub(super) fn parse_pub(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let at_span = cur.trees[cur.idx].span.clone();
        let pub_span = cur.trees[cur.idx + 1].span.clone();
        let head_span = Span::combine(&at_span, &pub_span);
        cur.idx += 2;

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected `{ Name, ... }` or `use ...` after `@pub`",
                &head_span,
            ));
        }

        if matches!(&cur.trees[cur.idx].item, TokenTree::Iden(s) if s == "use") {
            let mut parsed = self.parse_use(cur, true)?;
            parsed.span = Span::combine(&head_span, &parsed.span);
            return Ok(parsed);
        }

        if let TokenTree::Brace(lines) = &cur.trees[cur.idx].item {
            let brace_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;
            let entries = self.parse_pub_block(lines, &brace_span)?;
            return Ok(Spanned::new(
                AST::Base(Base::Pub(Box::new(entries))),
                Span::combine(&head_span, &brace_span),
            ));
        }

        Err(Syntax::error(
            "Use `@pub { Name, ... }` or `@pub use ...` to declare module exports (do not attach `@pub` directly to a declaration)",
            &Span::combine(&head_span, &cur.trees[cur.idx].span),
        ))
    }

    fn parse_pub_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
    ) -> Result<PubExportEntries, Syntax> {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut start = 0;
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
                    if idx > start {
                        entries.push(&tokens[start..idx]);
                    }
                    start = idx + 1;
                }
            }
            if start < tokens.len() {
                entries.push(&tokens[start..]);
            }
        }

        let mut out = Vec::with_capacity(entries.len());
        for entry in entries {
            match entry {
                [tok] => {
                    let name = match &tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an export name in `@pub {{ ... }}`, found {}", other),
                                &tok.span,
                            ))
                        }
                    };
                    if crate::compiler::interface::is_reserved_compiler_ident(&name) {
                        return Err(Syntax::error(
                            &format!(
                                "Identifier `{}` uses a compiler-reserved internal prefix",
                                name
                            ),
                            &tok.span,
                        ));
                    }
                    out.push((
                        Spanned::new(name.clone(), tok.span.clone()),
                        Spanned::new(name, tok.span.clone()),
                    ));
                }
                [local_tok, as_tok, exp_tok]
                    if matches!(&as_tok.item, TokenTree::Iden(kw) if kw == "as") =>
                {
                    let local_name = match &local_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected a local name before `as` in `@pub {{ ... }}`, found {}", other),
                                &local_tok.span,
                            ))
                        }
                    };
                    let exp_name = match &exp_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an exported alias after `as` in `@pub {{ ... }}`, found {}", other),
                                &exp_tok.span,
                            ))
                        }
                    };
                    if crate::compiler::interface::is_reserved_compiler_ident(&local_name) {
                        return Err(Syntax::error(
                            &format!(
                                "Identifier `{}` uses a compiler-reserved internal prefix",
                                local_name
                            ),
                            &local_tok.span,
                        ));
                    }
                    if crate::compiler::interface::is_reserved_compiler_ident(&exp_name) {
                        return Err(Syntax::error(
                            &format!(
                                "Identifier `{}` uses a compiler-reserved internal prefix",
                                exp_name
                            ),
                            &exp_tok.span,
                        ));
                    }
                    out.push((
                        Spanned::new(local_name, local_tok.span.clone()),
                        Spanned::new(exp_name, exp_tok.span.clone()),
                    ));
                }
                _ => {
                    let span = Spanned::build(entry).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Invalid `@pub` export entry; expected `name` or `local as exported`",
                        &span,
                    ));
                }
            }
        }
        Ok(out)
    }

    /// Parses `use` (and `@pub use`) module/record imports:
    /// - `use db` / `use db as database`
    /// - `use net.http` / `use net.http as web`
    /// - `use math.square`
    /// - `use outer.inner.{pi, square as sq}`
    /// - `use math.{..}`
    pub(super) fn parse_use(
        &mut self,
        cur: &mut Cursor<'_>,
        is_pub: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected a module path after `use` (e.g. `use db` or `use math.{pi, square}`)",
                &kw_span,
            ));
        }

        let root_tok = &cur.trees[cur.idx];
        let root_name = match &root_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a module identifier after `use`, found {}", other),
                    &root_tok.span,
                ))
            }
        };
        let root_sym = self.intern_user_symbol(&root_name, &root_tok.span)?;
        let root = Spanned::new(root_sym, root_tok.span.clone());
        let mut last_span = root_tok.span.clone();
        cur.idx += 1;

        let mut path: Vec<Spanned<String>> = Vec::new();
        let mut block_items: Option<UseItems<SharedSymbol>> = None;

        while cur.idx < cur.trees.len() {
            if !matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == ".") {
                break;
            }
            let dot_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;

            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error(
                    "Expected a field name or `{ ... }` import list after `.`",
                    &dot_span,
                ));
            }

            let next_tok = &cur.trees[cur.idx];
            match &next_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    path.push(Spanned::new(s.clone(), next_tok.span.clone()));
                    last_span = next_tok.span.clone();
                    cur.idx += 1;
                }
                TokenTree::Brace(lines) => {
                    block_items = Some(self.parse_use_block(lines, &next_tok.span)?);
                    last_span = next_tok.span.clone();
                    cur.idx += 1;
                    break;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a module segment or `{{ ... }}` after `.`, found {}",
                            other
                        ),
                        &next_tok.span,
                    ))
                }
            }
        }

        // Optional trailing `as <alias>` for `use db as database` or `use net.http as web`.
        let trailing_alias = if block_items.is_none()
            && cur.idx < cur.trees.len()
            && matches!(&cur.trees[cur.idx].item, TokenTree::Iden(kw) if kw == "as")
        {
            let as_span = cur.trees[cur.idx].span.clone();
            cur.idx += 1;
            if cur.idx >= cur.trees.len() {
                return Err(Syntax::error(
                    "Expected an alias identifier after `as` in `use` import",
                    &as_span,
                ));
            }
            let alias_tok = &cur.trees[cur.idx];
            let alias_name = match &alias_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                other => {
                    return Err(Syntax::error(
                        &format!("Expected an alias identifier after `as`, found {}", other),
                        &alias_tok.span,
                    ))
                }
            };
            last_span = alias_tok.span.clone();
            cur.idx += 1;
            let alias_sym = self.intern_user_symbol(&alias_name, &alias_tok.span)?;
            Some(Spanned::new(alias_sym, alias_tok.span.clone()))
        } else {
            None
        };

        let items = if let Some(items) = block_items {
            items
        } else if let Some(leaf) = path.pop() {
            let local_sym = match trailing_alias {
                Some(alias) => alias,
                None => Spanned::new(self.intern_user_symbol(&leaf.item, &leaf.span)?, leaf.span),
            };
            UseItems::Named(vec![(leaf.item, local_sym)])
        } else {
            let local_sym = match trailing_alias {
                Some(alias) => alias,
                None => root.clone(),
            };
            UseItems::Whole(local_sym)
        };

        Ok(Spanned::new(
            AST::Base(Base::Use(Box::new(UseImport {
                is_pub,
                root_name,
                root,
                path,
                items,
            }))),
            Span::combine(&kw_span, &last_span),
        ))
    }

    pub(super) fn parse_use_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        block_span: &Span,
    ) -> Result<UseItems<SharedSymbol>, Syntax> {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            let tokens = &line.item;
            let mut start = 0;
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op, _) if op == ",") {
                    if idx > start {
                        entries.push(&tokens[start..idx]);
                    }
                    start = idx + 1;
                }
            }
            if start < tokens.len() {
                entries.push(&tokens[start..]);
            }
        }

        if entries.is_empty() {
            return Err(Syntax::error(
                "Import list `{}` cannot be empty; specify names or `{..}`",
                block_span,
            ));
        }

        if entries.len() == 1
            && entries[0].len() == 1
            && matches!(&entries[0][0].item, TokenTree::Op(op, _) if op == "..")
        {
            return Ok(UseItems::Wildcard);
        }

        let mut named = Vec::with_capacity(entries.len());
        for entry in entries {
            match entry {
                [tok] => {
                    let name = match &tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an import name, found {}", other),
                                &tok.span,
                            ))
                        }
                    };
                    let sym = self.intern_user_symbol(&name, &tok.span)?;
                    named.push((name, Spanned::new(sym, tok.span.clone())));
                }
                [src_tok, as_tok, alias_tok]
                    if matches!(&as_tok.item, TokenTree::Iden(kw) if kw == "as") =>
                {
                    let src_name = match &src_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an imported field name, found {}", other),
                                &src_tok.span,
                            ))
                        }
                    };
                    let alias_name = match &alias_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected an alias identifier after `as`, found {}", other),
                                &alias_tok.span,
                            ))
                        }
                    };
                    let alias_sym = self.intern_user_symbol(&alias_name, &alias_tok.span)?;
                    named.push((src_name, Spanned::new(alias_sym, alias_tok.span.clone())));
                }
                _ => {
                    let span = Spanned::build(entry).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Invalid import entry; expected `name`, `name as alias`, or `..`",
                        &span,
                    ));
                }
            }
        }

        Ok(UseItems::Named(named))
    }

}
