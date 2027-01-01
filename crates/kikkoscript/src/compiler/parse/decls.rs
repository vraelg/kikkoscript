use crate::{
    common::{
        Span, Spanned,
    },
    compat::*,
    compiler::{
        interface::{grammar_str_cost, rule_schema_cost_capped, GrammarRuleSchemas},
        syntax::Syntax,
    },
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

use super::{Cursor, FnClauseEntry, ModuleSchemaFrame, ParsedExprSchema, Parser, Prec};

type PubExportEntries = Vec<(Spanned<String>, Spanned<String>)>;

fn apply_grammar_flag_keyword(
    kw: &str,
    span: &Span,
    flags: &mut crate::common::regex::RegexFlags,
) -> Result<(), Syntax> {
    if kw.contains('/') {
        return Err(Syntax::error(
            &format!(
                "Namespaced keyword `:{}` is not a valid grammar flag (expected `:a`, `:ascii`, `:i`, or `:ignorecase`)",
                kw
            ),
            span,
        ));
    }
    match kw {
        "a" | "ascii" => {
            if flags.ascii {
                return Err(Syntax::error(
                    &format!("Duplicate grammar flag `:{}` in `flags #{{...}}`", kw),
                    span,
                ));
            }
            flags.ascii = true;
            Ok(())
        }
        "i" | "ignorecase" => {
            if flags.ignore_case {
                return Err(Syntax::error(
                    &format!("Duplicate grammar flag `:{}` in `flags #{{...}}`", kw),
                    span,
                ));
            }
            flags.ignore_case = true;
            Ok(())
        }
        "r" | "ratchet" | "s" | "sigspace" | "token" | "rule" => Err(Syntax::error(
            &format!(
                "Rule-kind flag `:{}` is not allowed in grammar-level `flags #{{...}}` (expected `:a`, `:ascii`, `:i`, or `:ignorecase`; use `token`, `rule`, or `regex` declarations or in-body modifiers)",
                kw
            ),
            span,
        )),
        other => Err(Syntax::error(
            &format!(
                "Unknown grammar flag `:{}` in `flags #{{...}}` (expected `:a`, `:ascii`, `:i`, or `:ignorecase`)",
                other
            ),
            span,
        )),
    }
}

fn format_grammar_flags_set(flags: crate::common::regex::RegexFlags) -> String {
    let mut parts = Vec::new();
    if flags.ascii {
        parts.push(":a");
    }
    if flags.ignore_case {
        parts.push(":i");
    }
    if parts.is_empty() {
        "#{ }".to_string()
    } else {
        format!("#{{{}}}", parts.join(", "))
    }
}

/// Validates the parsed `TokenTree::Set` items of a grammar-level `flags #{...}`
/// directive, shared identically by the lexer (`lex_grammar_flags`) and parser
/// (`parse_grammar`).
pub(crate) fn validate_grammar_flag_set(
    items: &[Spanned<TokenTree>],
    _set_span: Span,
) -> Result<crate::common::regex::RegexFlags, Syntax> {
    let mut parsed_flags = crate::common::regex::RegexFlags::default();
    for slice in Parser::split_strict_top_level_commas(items)? {
        if slice.len() != 1 {
            return Err(Syntax::error(
                "Expected `,` between flags in `flags #{...}` directive",
                &slice[1].span,
            ));
        }
        match &slice[0].item {
            TokenTree::Lit(crate::common::Lit::Keyword(kw_name)) => {
                apply_grammar_flag_keyword(kw_name, &slice[0].span, &mut parsed_flags)?;
            }
            _ => {
                return Err(Syntax::error(
                    "Expected a bare flag keyword (`:a`, `:ascii`, `:i`, or `:ignorecase`) inside `flags #{...}`",
                    &slice[0].span,
                ));
            }
        }
    }
    Ok(parsed_flags)
}

impl Parser {
    /// Parses a non-empty bracketed list of lowercase type parameter names
    /// `[a, b, ...]` for generic `type`, `record`, and `trait` declarations.
    fn parse_type_params_bracketed(
        &mut self,
        items: &[Spanned<TokenTree>],
        list_span: &Span,
        decl_kind: &str,
        decl_name: &str,
    ) -> Result<Vec<(SharedSymbol, String)>, Syntax> {
        if items.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "Type parameter list `[]` in `{} {}` cannot be empty",
                    decl_kind, decl_name
                ),
                list_span,
            ));
        }
        let entries = Parser::split_strict_top_level_commas(items)?;
        let mut params = Vec::with_capacity(entries.len());
        let mut seen = HashSet::new();
        for entry in entries {
            if entry.len() != 1 {
                return Err(Syntax::error(
                    &format!(
                        "Expected `,` between type parameters in `{} {}[...]`",
                        decl_kind, decl_name
                    ),
                    &entry[1].span,
                ));
            }
            match &entry[0].item {
                TokenTree::Iden(p) if p != "_" && ResIden::try_new(p).is_none() => {
                    if !seen.insert(p.clone()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate type parameter `{}` in `{} {}`",
                                p, decl_kind, decl_name
                            ),
                            &entry[0].span,
                        ));
                    }
                    let sym = self.intern_user_symbol(p, &entry[0].span)?;
                    params.push((sym, p.clone()));
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase type parameter name inside `[...]` for `{} {}`, found {}",
                            decl_kind, decl_name, other
                        ),
                        &entry[0].span,
                    ))
                }
            }
        }
        Ok(params)
    }

    fn is_union_alias_branch(s: &[Spanned<TokenTree>]) -> bool {
        let Some(first) = s.first() else {
            return false;
        };
        // 1. Branch does not start with a capitalized `Label` (e.g. `:ok`, `"a"`, `0`, `-1`,
        //    `()`, `true`, `(Int, String)`, `{ x :: Int }`, `not Int`, `a`, `mod.Type`).
        let TokenTree::Label(lbl) = &first.item else {
            return true;
        };
        // 2. Generic type application (`Option[Int]`, `List[String]`).
        if s.len() >= 2 && matches!(s[1].item, TokenTree::List(_)) {
            return true;
        }
        // 3. Compound type operator after leading label (`String & not ""`, `Int -> String`, etc.).
        if s.len() >= 2
            && (matches!(
                &s[1].item,
                TokenTree::Op(op, _) if matches!(op.as_str(), "->" | "&" | "=>")
            ) || matches!(
                &s[1].item,
                TokenTree::Iden(kw) if matches!(kw.as_str(), "has" | "can")
            ))
        {
            return true;
        }
        // 4. Bare reserved built-in type name (`Int`, `Float`, `Rat`, `Bool`, `String`,
        //    `Keyword`, `Bytes`, `Secret-Bytes`, `F64Array`, `Regex`, `UserData`, `Never`).
        s.len() == 1 && crate::common::is_reserved_builtin_type_name(lbl)
    }

    /// Parses `[opaque] type Name[a, b] = | Ctor1 Payload | Ctor2` (closed ADT),
    /// `type Name[a, ...] = [|] TypeExpr` (alias / optional leading-`|` union), or
    /// `type Name[a, ...] = [|] BaseType where predicate-or-regex` (boundary contract).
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

        let params: Vec<SharedSymbol> = if let Some(tok) = cur.trees.get(cur.idx) {
            if let TokenTree::List(items) = &tok.item {
                let list_span = tok.span.clone();
                let parsed = self.parse_type_params_bracketed(items, &list_span, "type", &name)?;
                cur.idx += 1;
                parsed.into_iter().map(|(s, _)| s).collect()
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!("Expected `=` in `type {}` declaration", name),
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }
        match &cur.trees[cur.idx].item {
            TokenTree::Op(op, _) if op == "=" => {
                cur.idx += 1;
            }
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `[a, ...]` type parameters or `=` in `type {}`, found {}",
                        name, other
                    ),
                    &cur.trees[cur.idx].span,
                ))
            }
        }

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!("Expected type definition after `=` in `type {}`", name),
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }

        let rhs_start = cur.idx;
        let rhs = &cur.trees[rhs_start..];
        let end_span = rhs.last().unwrap().span.clone();
        cur.idx = cur.trees.len();

        let is_braced_adt = rhs.len() == 1
            && matches!(&rhs[0].item, TokenTree::Block(lines) if lines
                .iter()
                .find(|l| !l.item.is_empty())
                .and_then(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "|")));

        let leading_bar = matches!(&rhs[0].item, TokenTree::Op(op, _) if op == "|");
        let is_leading_bar_union = if !is_braced_adt && !is_opaque && leading_bar {
            let where_pos = rhs
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "where"));
            let type_part = where_pos.map_or(rhs, |w| &rhs[..w]);
            let mut branches: Vec<&[Spanned<TokenTree>]> = Vec::new();
            let mut bar_spans: Vec<&Span> = vec![&type_part[0].span];
            let mut b_start = 1usize;
            for (i, tok) in type_part.iter().enumerate().skip(1) {
                if matches!(&tok.item, TokenTree::Op(op, _) if op == "|") {
                    branches.push(&type_part[b_start..i]);
                    bar_spans.push(&tok.span);
                    b_start = i + 1;
                }
            }
            branches.push(&type_part[b_start..]);
            if let Some(empty_idx) = branches.iter().position(|b| b.is_empty()) {
                return Err(Syntax::error(
                    &format!("Expected a type or constructor after `|` in `type {}`", name),
                    bar_spans[empty_idx],
                ));
            }
            branches.iter().any(|s| Self::is_union_alias_branch(s))
        } else {
            false
        };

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
        } else if leading_bar && !is_leading_bar_union {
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
        } else if is_opaque {
            return Err(Syntax::error(
                &format!(
                    "`opaque type {}` must declare at least one `|` constructor",
                    name
                ),
                &rhs[0].span,
            ));
        } else {
            let (alias_rhs, alias_rhs_start) = if is_leading_bar_union {
                (&rhs[1..], rhs_start + 1)
            } else {
                (rhs, rhs_start)
            };
            if let Some(where_pos) = alias_rhs
                .iter()
                .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "where"))
            {
                let base_slice = &alias_rhs[..where_pos];
                let pred_slice = &alias_rhs[where_pos + 1..];
                if base_slice.is_empty() {
                    return Err(Syntax::error(
                        &format!("Expected a base type before `where` in `type {}`", name),
                        &alias_rhs[where_pos].span,
                    ));
                }
                if pred_slice.is_empty() {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a predicate function or regex after `where` in `type {}`",
                            name
                        ),
                        &alias_rhs[where_pos].span,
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

                let pred_ast = self.with_lexical_schema_scope(|p| {
                    let mut pred_cur =
                        cur.subslice(alias_rhs_start + where_pos + 1, cur.trees.len());
                    let pred = p.expr(&mut pred_cur, Prec::None)?;
                    if !pred_cur.is_eof() {
                        return Err(Syntax::error(
                            "Unexpected trailing tokens in `where` contract predicate",
                            &cur.trees[pred_cur.idx].span,
                        ));
                    }
                    Ok(pred)
                })?;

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
                let mut rhs_cur = Cursor::new(alias_rhs);
                let rhs_ast = self.expr_in_type_mode(&mut rhs_cur, Prec::None)?;
                if rhs_cur.idx < alias_rhs.len() {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in `type` alias definition",
                        &alias_rhs[rhs_cur.idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(rhs_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                TypeDeclBody::Alias(ty_expr)
            }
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

    /// Parses `[opaque] record Name[a, b] = { field :: Type [= default], ... } [where pred]`.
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

        let params: Vec<SharedSymbol> = if let Some(tok) = cur.trees.get(cur.idx) {
            if let TokenTree::List(items) = &tok.item {
                let list_span = tok.span.clone();
                let parsed = self.parse_type_params_bracketed(items, &list_span, "record", &name)?;
                cur.idx += 1;
                parsed.into_iter().map(|(s, _)| s).collect()
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected `= {{ field :: Type, ... }}` in `record {}` declaration",
                    name
                ),
                &cur.trees[cur.trees.len() - 1].span,
            ));
        }
        match &cur.trees[cur.idx].item {
            TokenTree::Op(op, _) if op == "=" => {
                cur.idx += 1;
            }
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `[a, ...]` type parameters or `=` in `record {}`, found {}",
                        name, other
                    ),
                    &cur.trees[cur.idx].span,
                ))
            }
        }
        if cur.idx >= cur.trees.len() {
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
        let mut defaults = Vec::new();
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
                let after_colon = &entry[2..];
                let eq_pos = after_colon
                    .iter()
                    .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "="));
                let (ty_slice, default_slice_opt) = match eq_pos {
                    Some(eq_idx) => {
                        if eq_idx == 0 {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a field type before `=` for field `{}` in `record {}`",
                                    field_name, name
                                ),
                                &after_colon[0].span,
                            ));
                        }
                        let def_slice = &after_colon[eq_idx + 1..];
                        if def_slice.is_empty() {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a default value expression after `=` for field `{}` in `record {}`",
                                    field_name, name
                                ),
                                &after_colon[eq_idx].span,
                            ));
                        }
                        (&after_colon[..eq_idx], Some(def_slice))
                    }
                    None => (after_colon, None),
                };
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
                if let Some(def_slice) = default_slice_opt {
                    let default_ast = self.with_lexical_schema_scope(|p| {
                        let prev_type = p.in_type_expr;
                        let prev_pat = p.in_pattern;
                        p.in_type_expr = false;
                        p.in_pattern = false;
                        let mut def_cur = Cursor::new(def_slice);
                        let res = p.expr_in_slice(&mut def_cur, Prec::None).and_then(|expr| {
                            if !def_cur.is_eof() {
                                return Err(Syntax::error(
                                    &format!(
                                        "Unexpected trailing tokens in default value of field `{}` in `record {}`",
                                        field_name, name
                                    ),
                                    &def_slice[def_cur.idx].span,
                                ));
                            }
                            Ok(expr)
                        });
                        p.in_type_expr = prev_type;
                        p.in_pattern = prev_pat;
                        res
                    })?;
                    defaults.push((field_name.clone(), default_ast));
                }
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
            let pred_start = cur.idx;
            let pred_ast = self.with_lexical_schema_scope(|p| {
                let mut pred_cur = cur.subslice(pred_start, cur.trees.len());
                let pred = p.expr(&mut pred_cur, Prec::None)?;
                if !pred_cur.is_eof() {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in `where` record contract predicate",
                        &cur.trees[pred_cur.idx].span,
                    ));
                }
                Ok(pred)
            })?;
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
                body: TypeDeclBody::Record {
                    fields,
                    defaults,
                    contract,
                },
            }))),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses a Raku-inspired `grammar [Name] do [..Base] [token|rule|regex name { ... }]+ end`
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
        let mut include_paths: Vec<Vec<String>> = Vec::new();
        let mut rules: Vec<(String, Spanned<AST>)> = Vec::new();
        let mut compiled_rules: BTreeMap<String, Arc<crate::common::regex::RegexProgram>> =
            BTreeMap::new();
        let mut seen_rules: HashSet<String> = HashSet::new();
        let mut saw_flags = false;
        let mut declared_flags = crate::common::regex::RegexFlags::default();

        for line in lines {
            let toks = &line.item;
            if toks.is_empty() {
                continue;
            }
            match &toks[0].item {
                TokenTree::Iden(kw) if kw == "flags" => {
                    if toks.len() != 2 {
                        return Err(Syntax::error(
                            "Expected `flags #{...}` directive inside `grammar`",
                            &line.span,
                        ));
                    }
                    if saw_flags {
                        return Err(Syntax::error(
                            "Duplicate `flags` directive in `grammar` block",
                            &toks[0].span,
                        ));
                    }
                    if !rules.is_empty() {
                        return Err(Syntax::error(
                            "`flags #{...}` directive must appear before any rule in a `grammar` block",
                            &toks[0].span,
                        ));
                    }
                    let items = match &toks[1].item {
                        TokenTree::Set(items) => items,
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected `flags #{{...}}` set literal inside `grammar`, found {}",
                                    other
                                ),
                                &toks[1].span,
                            ))
                        }
                    };
                    declared_flags = validate_grammar_flag_set(items, toks[1].span.clone())?;
                    saw_flags = true;
                }
                TokenTree::Op(op, _) if op == ".." => {
                    if toks.len() < 2 {
                        return Err(Syntax::error(
                            "Expected a base grammar expression after `..`",
                            &toks[0].span,
                        ));
                    }
                    let mut cur = Cursor::at(toks, 1);
                    let base_expr = self.expr_in_slice(&mut cur, Prec::None)?;
                    if !cur.is_eof() {
                        return Err(Syntax::error(
                            "Unexpected trailing tokens after `..` grammar spread",
                            &toks[cur.idx].span,
                        ));
                    }
                    if let Some(path) = self.extract_ast_dotted_path(&base_expr.item) {
                        include_paths.push(path);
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
                    let expected_kind = match kw.as_str() {
                        "token" => crate::common::regex::GrammarRuleKind::Token,
                        "rule" => crate::common::regex::GrammarRuleKind::Rule,
                        _ => crate::common::regex::GrammarRuleKind::Regex,
                    };
                    let rx_ast = match &toks[2].item {
                        TokenTree::Lit(lit @ crate::common::Lit::Regex(rx)) => {
                            let Some((origin_kind, compiled_flags)) = rx.grammar_origin() else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected `{{ ... }}` pattern body for `{} {}` inside `grammar`, found ad-hoc `/.../` regex literal",
                                        kw, rule_name
                                    ),
                                    &toks[2].span,
                                ));
                            };
                            if origin_kind != expected_kind {
                                return Err(Syntax::error(
                                    &format!(
                                        "Grammar rule `{} {}` body was compiled as `{}` rather than `{}`",
                                        kw,
                                        rule_name,
                                        origin_kind.as_str(),
                                        kw
                                    ),
                                    &toks[2].span,
                                ));
                            }
                            if compiled_flags != declared_flags {
                                return Err(Syntax::error(
                                    &format!(
                                        "Grammar rule `{} {}` was compiled with grammar flags `{}` that do not match the enclosing `flags` directive (`{}`; `flags #{{...}}` must be statically visible inside the `grammar` block)",
                                        kw,
                                        rule_name,
                                        format_grammar_flags_set(compiled_flags),
                                        format_grammar_flags_set(declared_flags),
                                    ),
                                    &toks[2].span,
                                ));
                            }
                            compiled_rules.insert(rule_name.clone(), Arc::clone(rx));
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
                            "Expected `flags #{{...}}`, `token`, `rule`, `regex`, or `..Base` spread inside `grammar`, found {}",
                            other
                        ),
                        &toks[0].span,
                    ))
                }
            }
        }

        if includes.is_empty() && rules.is_empty() {
            return Err(Syntax::error(
                "`grammar` block must declare at least one rule or spread (`..Base`) a base grammar",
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
                    AST::Base(Base::Call(Box::new(merge_fn), Box::new(next_inc))),
                    sp.clone(),
                );
                acc = Spanned::new(
                    AST::Base(Base::Call(Box::new(partial), Box::new(acc))),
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

        // Merge any known base schemas from `..Base` (or `..mod.Base`) spreads and
        // extract full static rule schemas over the combined rule-name set for
        // `actions Name for G`.
        let mut schema_map: BTreeMap<String, crate::common::regex::RuleSchema> = BTreeMap::new();
        let mut single_shared_base: Option<GrammarRuleSchemas> = None;
        if include_paths.len() == 1 && compiled_rules.is_empty() {
            let refs: Vec<&str> = include_paths[0].iter().map(String::as_str).collect();
            single_shared_base = self.lookup_and_bill_grammar_schema(&refs, &full_span)?;
        } else {
            for path in &include_paths {
                let refs: Vec<&str> = path.iter().map(String::as_str).collect();
                if let Some(base_schema) = self.lookup_and_bill_grammar_schema(&refs, &full_span)? {
                    for (rk, rs) in base_schema.iter() {
                        schema_map.insert(rk.clone(), rs.clone());
                    }
                }
            }
        }

        let schema_map: GrammarRuleSchemas = if let Some(shared) = single_shared_base {
            shared
        } else {
            if compiled_rules.len() > self.schema_budget {
                self.debit_schema_budget(compiled_rules.len(), &full_span)?;
            }
            let mut all_rule_names: alloc::collections::BTreeSet<String> =
                schema_map.keys().cloned().collect();
            for rk in compiled_rules.keys() {
                all_rule_names.insert(rk.clone());
            }
            for (rk, rx) in &compiled_rules {
                // Pre-charge a conservative structural bound BEFORE calling
                // `extract_rule_schema`, then reconcile against exact cost so a
                // pathological rule cannot allocate unbounded schema maps first.
                let angle_markers = rx.source().as_bytes().iter().filter(|&&b| b == b'<').count();
                let pre_cost = grammar_str_cost(rk)
                    .saturating_add(1)
                    .saturating_add(angle_markers.saturating_mul(2))
                    .saturating_add(rx.source().len() / 64);
                self.debit_schema_budget(pre_cost, &full_span)?;
                let rs = rx.extract_rule_schema(&all_rule_names);
                let actual_cost = grammar_str_cost(rk).saturating_add(rule_schema_cost_capped(
                    &rs,
                    self.schema_budget
                        .saturating_add(pre_cost)
                        .saturating_add(1),
                ));
                if actual_cost > pre_cost {
                    self.debit_schema_budget(actual_cost - pre_cost, &full_span)?;
                } else {
                    self.schema_budget = self.schema_budget.saturating_add(pre_cost - actual_cost);
                }
                schema_map.insert(rk.clone(), rs);
            }
            Arc::new(schema_map)
        };

        if let Some((gname, gspan)) = binding_name {
            self.set_local_grammar(gname.clone(), schema_map);
            let sym = self.intern_user_symbol(&gname, &gspan)?;
            let pat = Spanned::new(Pattern::Symbol(sym), gspan);
            let assign_ast = Spanned::new(AST::Base(Base::assign(pat, grammar_expr)), full_span);
            self.last_expr_schema = None;
            Ok(assign_ast)
        } else {
            self.last_expr_schema = Some((
                grammar_expr.span.key(),
                ParsedExprSchema::Grammar(schema_map),
            ));
            Ok(grammar_expr)
        }
    }

    /// Parses a statically typed, heterogeneous grammar `actions` block:
    /// `actions Name for Grammar do rule = ctx -> body ... end`
    ///
    /// Lowers directly into pure, mutually recursive Hindley-Milner functions
    /// over `Parse-Node` with exact static per-rule return types and static
    /// cardinality (`T`, `Option T`, `[T]`) for every declared subrule, alias,
    /// and named capture.
    pub(super) fn parse_actions(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        use crate::common::regex::RuleCard;
        use crate::common::Lit;
        use crate::construct::tree::{Lambda, MatchArm};

        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1; // skip `actions`

        let (actions_name, actions_span) = match &cur.trees[cur.idx].item {
            TokenTree::Label(n) | TokenTree::Iden(n) => {
                let sp = cur.trees[cur.idx].span.clone();
                let n = n.clone();
                cur.idx += 1;
                (n, sp)
            }
            _ => unreachable!("parse_actions lookahead verified action name"),
        };

        cur.idx += 1; // skip `for`

        let mut grammar_path: Vec<(String, Span)> = Vec::new();
        match &cur.trees[cur.idx].item {
            TokenTree::Label(n) | TokenTree::Iden(n) => {
                grammar_path.push((n.clone(), cur.trees[cur.idx].span.clone()));
                cur.idx += 1;
            }
            _ => unreachable!("parse_actions lookahead verified grammar name"),
        }
        while matches!(
            cur.trees.get(cur.idx).map(|t| &t.item),
            Some(TokenTree::Op(op, spacing))
                if op == "." && (spacing.is_tight() || spacing.is_synthetic())
        ) {
            cur.idx += 1; // skip `.`
            match &cur.trees[cur.idx].item {
                TokenTree::Label(n) | TokenTree::Iden(n) => {
                    grammar_path.push((n.clone(), cur.trees[cur.idx].span.clone()));
                    cur.idx += 1;
                }
                _ => unreachable!("parse_actions lookahead verified dotted grammar segment"),
            }
        }
        let grammar_span = Span::combine(&grammar_path[0].1, &grammar_path.last().unwrap().1);
        let grammar_refs: Vec<&str> = grammar_path.iter().map(|(s, _)| s.as_str()).collect();
        let grammar_name = grammar_refs.join(".");

        let block_tok = &cur.trees[cur.idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!("parse_actions lookahead verified block"),
        };
        cur.idx += 1;

        let Some(schema_map) = self.lookup_grammar_schema(&grammar_refs).map(Arc::clone) else {
            let hint = if grammar_path.len() > 1 {
                format!(
                    "import the module with `use {}` and ensure the grammar is exported via `@pub`",
                    grammar_path[0].0
                )
            } else {
                format!(
                    "declare `grammar {} do ... end` or import it via `use <mod>.{{ {} }}` before `actions`",
                    grammar_name, grammar_name
                )
            };
            return Err(Syntax::error(
                &format!(
                    "Unknown grammar `{}` in `actions {} for {}` ({})",
                    grammar_name, actions_name, grammar_name, hint
                ),
                &grammar_span,
            ));
        };

        let mut user_actions: BTreeMap<String, (Spanned<AST>, Span)> = BTreeMap::new();
        for line in lines {
            let toks = &line.item;
            if toks.is_empty() {
                continue;
            }
            let (rule_name, rule_span) = match &toks[0].item {
                TokenTree::Iden(n) | TokenTree::Label(n) => (n.clone(), toks[0].span.clone()),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected rule name (e.g. `rule` or `rule:sym<variant>`) in `actions {} for {}`, found {}",
                            actions_name, grammar_name, other
                        ),
                        &toks[0].span,
                    ))
                }
            };
            if toks.len() < 3 || !matches!(&toks[1].item, TokenTree::Op(op, _) if op == "=") {
                return Err(Syntax::error(
                    &format!(
                        "Expected `{} = ctx -> ...` in `actions {} for {}`",
                        rule_name, actions_name, grammar_name
                    ),
                    &line.span,
                ));
            }
            if !schema_map.contains_key(&rule_name) {
                let avail: Vec<&str> = schema_map.keys().map(String::as_str).collect();
                return Err(Syntax::error(
                    &format!(
                        "Unknown grammar rule `{}` in `actions {} for {}` (declared rules: {})",
                        rule_name,
                        actions_name,
                        grammar_name,
                        avail.join(", ")
                    ),
                    &rule_span,
                ));
            }
            if user_actions.contains_key(&rule_name) {
                return Err(Syntax::error(
                    &format!(
                        "Duplicate action for rule `{}` in `actions {} for {}`",
                        rule_name, actions_name, grammar_name
                    ),
                    &rule_span,
                ));
            }
            let rhs_expr = self.with_lexical_schema_scope(|p| {
                let mut rhs_cur = Cursor::at(toks, 2);
                let rhs = p.expr_in_slice(&mut rhs_cur, Prec::None)?;
                if !rhs_cur.is_eof() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in action `{}` of `actions {} for {}`",
                            rule_name, actions_name, grammar_name
                        ),
                        &toks[rhs_cur.idx].span,
                    ));
                }
                Ok(rhs)
            })?;
            user_actions.insert(rule_name, (rhs_expr, rule_span));
        }

        let full_span = Span::combine(&kw_span, &block_span);
        let gen_id = self.synth_counter;
        self.synth_counter += 1;

        // Assign deterministic hygienic internal symbols per rule.
        let rule_names: Vec<String> = schema_map.keys().cloned().collect();
        let mut red_syms: BTreeMap<String, SharedSymbol> = BTreeMap::new();
        let mut act_syms: BTreeMap<String, SharedSymbol> = BTreeMap::new();
        for (idx, rname) in rule_names.iter().enumerate() {
            red_syms.insert(
                rname.clone(),
                self.intern_symbol(&format!("__kikko_act_red_{}_{}", gen_id, idx)),
            );
            if user_actions.contains_key(rname) {
                act_syms.insert(
                    rname.clone(),
                    self.intern_symbol(&format!("__kikko_act_fn_{}_{}", gen_id, idx)),
                );
            }
        }

        // Pre-intern std.grammar / prelude helpers used by lowered reducers.
        let sym_bind = self.intern_symbol("__grammar-typed-bind");
        let sym_one = self.intern_symbol("__grammar-typed-one");
        let sym_opt = self.intern_symbol("__grammar-typed-opt");
        let sym_many = self.intern_symbol("__grammar-typed-many");
        let sym_cap_one = self.intern_symbol("__grammar-typed-cap-one");
        let sym_cap_many = self.intern_symbol("__grammar-typed-cap-many");
        let sym_ok = self.intern_symbol("Ok");
        let sym_err = self.intern_symbol("Err");
        let sym_some = self.intern_symbol("Some");
        let sym_none = self.intern_symbol("None");
        let sym_grammar_root = self.intern_symbol(&grammar_path[0].0);

        let sp = full_span.clone();
        let ast_sym = |sym: SharedSymbol, s: &Span| Spanned::new(AST::Base(Base::Symbol(sym)), s.clone());
        let ast_str = |val: &str, s: &Span| {
            Spanned::new(AST::Base(Base::Lit(Lit::String(val.to_string()))), s.clone())
        };
        let ast_int = |val: i64, s: &Span| {
            Spanned::new(AST::Base(Base::Lit(Lit::Integer(val))), s.clone())
        };
        let ast_bool = |val: bool, s: &Span| {
            Spanned::new(AST::Base(Base::Lit(Lit::Boolean(val))), s.clone())
        };
        let ast_call = |f: Spanned<AST>, a: Spanned<AST>, s: &Span| {
            Spanned::new(AST::Base(Base::call(f, a)), s.clone())
        };
        let ast_field = |base: Spanned<AST>, name: &str, s: &Span| {
            Spanned::new(AST::Base(Base::Field(Box::new(base), name.to_string())), s.clone())
        };
        let ast_ok = |val: Spanned<AST>, s: &Span| {
            ast_call(
                Spanned::new(AST::Base(Base::Label(sym_ok, "Ok".to_string())), s.clone()),
                val,
                s,
            )
        };
        let ast_err = |val: Spanned<AST>, s: &Span| {
            ast_call(
                Spanned::new(AST::Base(Base::Label(sym_err, "Err".to_string())), s.clone()),
                val,
                s,
            )
        };
        let ast_some = |val: Spanned<AST>, s: &Span| {
            ast_call(
                Spanned::new(AST::Base(Base::Label(sym_some, "Some".to_string())), s.clone()),
                val,
                s,
            )
        };
        let ast_none = |s: &Span| {
            Spanned::new(AST::Base(Base::Label(sym_none, "None".to_string())), s.clone())
        };
        let ast_lam = |param: SharedSymbol, body: Spanned<AST>, s: &Span| {
            Spanned::new(
                AST::Lambda(Lambda::new(
                    Spanned::new(Pattern::Symbol(param), s.clone()),
                    body,
                )),
                s.clone(),
            )
        };

        let mut stmts: Vec<Spanned<AST>> = Vec::new();
        let mut needs_children_map: BTreeMap<String, bool> = BTreeMap::new();

        // 1. Bind user action expressions once at the top of the `actions` block.
        for rname in &rule_names {
            if let Some((rhs_expr, rspan)) = user_actions.remove(rname) {
                let needs_kids = ast_may_need_children(&rhs_expr);
                needs_children_map.insert(rname.clone(), needs_kids);
                let asym = act_syms[rname];
                stmts.push(Spanned::new(
                    AST::Base(Base::assign(
                        Spanned::new(Pattern::Symbol(asym), rspan.clone()),
                        rhs_expr,
                    )),
                    rspan,
                ));
            }
        }

        // 2. Emit mutually recursive typed `Parse-Node -> Result t_r String` reducers
        //    (keeping `Name.reduce.<rule>` 100% intact) while collecting each
        //    rule's compact `SchemaPlan` tuple for `Builtin::GrammarReduceFlat`.
        const RESERVED_CTX_FIELDS: &[&str] =
            &["rule", "text", "start", "end", "captures", "children"];

        let mut proto_variants_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut plan_entries_map: BTreeMap<String, Spanned<AST>> = BTreeMap::new();
        let card_code = |c: RuleCard| -> i64 {
            match c {
                RuleCard::One => 0,
                RuleCard::ZeroOrOne => 1,
                RuleCard::Many => 2,
            }
        };

        for (r_idx, rname) in rule_names.iter().enumerate() {
            let schema = &schema_map[rname];
            let rsym = red_syms[rname];
            let node_sym = self.intern_symbol(&format!("__kikko_node_{}_{}", gen_id, r_idx));
            let info_sym = self.intern_symbol(&format!("__kikko_info_{}_{}", gen_id, r_idx));

            let has_user_act = act_syms.contains_key(rname);

            // Check if this is a `proto` rule (`<*>`) with omitted action and `:sym<...>` variants.
            let proto_prefix = format!("{}:sym<", rname);
            let proto_variants: Vec<&String> = if schema.has_proto_dispatch && !has_user_act {
                rule_names
                    .iter()
                    .filter(|cand| cand.starts_with(&proto_prefix))
                    .collect()
            } else {
                Vec::new()
            };

            let inner_body = if !proto_variants.is_empty() {
                proto_variants_map.insert(
                    rname.clone(),
                    proto_variants.iter().map(|s| (*s).clone()).collect(),
                );
                let pv_ast: Vec<Spanned<AST>> = proto_variants
                    .iter()
                    .map(|v| ast_str(v, &sp))
                    .collect();
                plan_entries_map.insert(
                    rname.clone(),
                    Spanned::new(
                        AST::Base(Base::Tuple(vec![
                            ast_str(rname, &sp),
                            ast_int(1, &sp),
                            ast_bool(false, &sp),
                            Spanned::new(AST::Base(Base::List(pv_ast)), sp.clone()),
                            Spanned::new(AST::Base(Base::List(Vec::new())), sp.clone()),
                            Spanned::new(AST::Base(Base::List(Vec::new())), sp.clone()),
                        ])),
                        sp.clone(),
                    ),
                );
                // Auto-dispatch `proto` rule to its matched `multi` `:sym<...>` child reducer.
                let kid_sym = self.intern_symbol(&format!("__kikko_pkid_{}_{}", gen_id, r_idx));
                let kinfo_sym = self.intern_symbol(&format!("__kikko_pkinfo_{}_{}", gen_id, r_idx));
                let mut rule_arms: Vec<MatchArm<Spanned<AST>, SharedSymbol>> = Vec::new();
                for vname in proto_variants {
                    let vsym = red_syms[vname];
                    rule_arms.push(MatchArm {
                        pattern: Spanned::new(Pattern::Lit(Lit::String(vname.clone())), sp.clone()),
                        guard: None,
                        body: ast_call(ast_sym(vsym, &sp), ast_sym(kid_sym, &sp), &sp),
                    });
                }
                rule_arms.push(MatchArm {
                    pattern: Spanned::new(Pattern::Wildcard, sp.clone()),
                    guard: None,
                    body: ast_err(
                        ast_str(
                            &format!("No matching `:sym` variant for proto rule `{}`", rname),
                            &sp,
                        ),
                        &sp,
                    ),
                });
                let dispatch_kid = Spanned::new(
                    AST::Base(Base::match_expr(
                        ast_sym(kid_sym, &sp),
                        vec![MatchArm {
                            pattern: Spanned::new(
                                Pattern::Label(
                                    "Parse-Node".to_string(),
                                    Box::new(Spanned::new(Pattern::Symbol(kinfo_sym), sp.clone())),
                                ),
                                sp.clone(),
                            ),
                            guard: None,
                            body: Spanned::new(
                                AST::Base(Base::match_expr(
                                    ast_field(ast_sym(kinfo_sym, &sp), "rule", &sp),
                                    rule_arms,
                                )),
                                sp.clone(),
                            ),
                        }],
                    )),
                    sp.clone(),
                );
                let rest_pat = Spanned::new(Pattern::Wildcard, sp.clone());
                Spanned::new(
                    AST::Base(Base::match_expr(
                        ast_field(ast_sym(info_sym, &sp), "children", &sp),
                        vec![
                            MatchArm {
                                pattern: Spanned::new(
                                    Pattern::List {
                                        head: vec![Spanned::new(
                                            Pattern::Symbol(kid_sym),
                                            sp.clone(),
                                        )],
                                        rest: Some(Box::new(rest_pat)),
                                    },
                                    sp.clone(),
                                ),
                                guard: None,
                                body: dispatch_kid,
                            },
                            MatchArm {
                                pattern: Spanned::new(Pattern::Wildcard, sp.clone()),
                                guard: None,
                                body: ast_err(
                                    ast_str(
                                        &format!("Proto rule `{}` matched without variant child", rname),
                                        &sp,
                                    ),
                                    &sp,
                                ),
                            },
                        ],
                    )),
                    sp.clone(),
                )
            } else if !has_user_act {
                // Omitted non-proto rule defaults to returning `info.text :: String`.
                ast_ok(ast_field(ast_sym(info_sym, &sp), "text", &sp), &sp)
            } else {
                // User-provided action: build typed `ctx` record using monadic `__grammar-typed-bind`
                // chain for fallible `Result` extractions (subrules + `RuleCard::One` captures).
                let mut steps: Vec<(SharedSymbol, Spanned<AST>)> = Vec::new();
                let mut cap_record_fields: Vec<(String, Spanned<AST>)> = Vec::new();
                let mut sub_record_fields: Vec<(String, Spanned<AST>)> = Vec::new();

                // Captures: One -> bind(__grammar-typed-cap-one), ZeroOrOne -> map-get, Many -> cap-many.
                for (c_idx, (cname, card)) in schema.captures.iter().enumerate() {
                    if !is_valid_record_field_ident(cname) {
                        continue;
                    }
                    match card {
                        RuleCard::One => {
                            let csym = self.intern_symbol(&format!(
                                "__kikko_cap_{}_{}_{}",
                                gen_id, r_idx, c_idx
                            ));
                            let call = ast_call(
                                ast_call(
                                    ast_sym(sym_cap_one, &sp),
                                    ast_str(cname, &sp),
                                    &sp,
                                ),
                                ast_field(ast_sym(info_sym, &sp), "captures", &sp),
                                &sp,
                            );
                            steps.push((csym, call));
                            cap_record_fields.push((cname.clone(), ast_sym(csym, &sp)));
                        }
                        RuleCard::ZeroOrOne => {
                            let map_get_fn = Spanned::new(
                                AST::Base(Base::Builtin(crate::common::Builtin::MapGet)),
                                sp.clone(),
                            );
                            let call = ast_call(
                                ast_call(map_get_fn, ast_str(cname, &sp), &sp),
                                ast_field(ast_sym(info_sym, &sp), "captures", &sp),
                                &sp,
                            );
                            cap_record_fields.push((cname.clone(), call));
                        }
                        RuleCard::Many => {
                            let call = ast_call(
                                ast_call(
                                    ast_sym(sym_cap_many, &sp),
                                    ast_str(cname, &sp),
                                    &sp,
                                ),
                                ast_field(ast_sym(info_sym, &sp), "captures-all", &sp),
                                &sp,
                            );
                            cap_record_fields.push((cname.clone(), call));
                        }
                    }
                }

                // Subrules & aliases: dispatch directly to target rule's typed reducer.
                for (s_idx, (fname, (target_rule, card))) in schema.subrules.iter().enumerate() {
                    if RESERVED_CTX_FIELDS.contains(&fname.as_str())
                        || !is_valid_record_field_ident(fname)
                    {
                        continue;
                    }
                    let Some(&target_rsym) = red_syms.get(target_rule) else {
                        continue;
                    };
                    let helper_sym = match card {
                        RuleCard::One => sym_one,
                        RuleCard::ZeroOrOne => sym_opt,
                        RuleCard::Many => sym_many,
                    };
                    let alias_ast = if fname == target_rule {
                        ast_none(&sp)
                    } else {
                        ast_some(ast_str(fname, &sp), &sp)
                    };
                    let ssym = self.intern_symbol(&format!(
                        "__kikko_sub_{}_{}_{}",
                        gen_id, r_idx, s_idx
                    ));
                    let call = ast_call(
                        ast_call(
                            ast_call(
                                ast_call(
                                    ast_sym(helper_sym, &sp),
                                    ast_sym(target_rsym, &sp),
                                    &sp,
                                ),
                                ast_str(target_rule, &sp),
                                &sp,
                            ),
                            alias_ast,
                            &sp,
                        ),
                        ast_field(ast_sym(info_sym, &sp), "children", &sp),
                        &sp,
                    );
                    steps.push((ssym, call));
                    sub_record_fields.push((fname.clone(), ast_sym(ssym, &sp)));
                }

                let mut ctx_fields: Vec<(String, Spanned<AST>)> = vec![
                    ("rule".to_string(), ast_field(ast_sym(info_sym, &sp), "rule", &sp)),
                    ("text".to_string(), ast_field(ast_sym(info_sym, &sp), "text", &sp)),
                    ("start".to_string(), ast_field(ast_sym(info_sym, &sp), "start", &sp)),
                    ("end".to_string(), ast_field(ast_sym(info_sym, &sp), "end", &sp)),
                    (
                        "children".to_string(),
                        ast_field(ast_sym(info_sym, &sp), "children", &sp),
                    ),
                    (
                        "captures".to_string(),
                        Spanned::new(AST::Base(Base::Record(cap_record_fields)), sp.clone()),
                    ),
                ];
                ctx_fields.extend(sub_record_fields);

                let ctx_record = Spanned::new(AST::Base(Base::Record(ctx_fields)), sp.clone());
                let asym = act_syms[rname];
                let mut body = ast_ok(ast_call(ast_sym(asym, &sp), ctx_record, &sp), &sp);
                for (bind_sym, step_expr) in steps.into_iter().rev() {
                    let cont = ast_lam(bind_sym, body, &sp);
                    body = ast_call(
                        ast_call(ast_sym(sym_bind, &sp), step_expr, &sp),
                        cont,
                        &sp,
                    );
                }

                let plan_caps_ast: Vec<Spanned<AST>> = schema
                    .captures
                    .iter()
                    .filter(|(cname, _)| is_valid_record_field_ident(cname))
                    .map(|(cname, &card)| {
                        Spanned::new(
                            AST::Base(Base::Tuple(vec![
                                ast_str(cname, &sp),
                                ast_int(card_code(card), &sp),
                            ])),
                            sp.clone(),
                        )
                    })
                    .collect();
                let plan_subs_ast: Vec<Spanned<AST>> = schema
                    .subrules
                    .iter()
                    .filter(|(fname, (target_rule, _))| {
                        !RESERVED_CTX_FIELDS.contains(&fname.as_str())
                            && is_valid_record_field_ident(fname)
                            && red_syms.contains_key(target_rule)
                    })
                    .map(|(fname, (target_rule, card))| {
                        Spanned::new(
                            AST::Base(Base::Tuple(vec![
                                ast_str(fname, &sp),
                                ast_str(target_rule, &sp),
                                ast_int(card_code(*card), &sp),
                            ])),
                            sp.clone(),
                        )
                    })
                    .collect();
                let needs_kids = needs_children_map.get(rname).copied().unwrap_or(true);
                plan_entries_map.insert(
                    rname.clone(),
                    Spanned::new(
                        AST::Base(Base::Tuple(vec![
                            ast_str(rname, &sp),
                            ast_int(2, &sp),
                            ast_bool(needs_kids, &sp),
                            Spanned::new(AST::Base(Base::List(Vec::new())), sp.clone()),
                            Spanned::new(AST::Base(Base::List(plan_caps_ast)), sp.clone()),
                            Spanned::new(AST::Base(Base::List(plan_subs_ast)), sp.clone()),
                        ])),
                        sp.clone(),
                    ),
                );
                body
            };

            let match_node = Spanned::new(
                AST::Base(Base::match_expr(
                    ast_sym(node_sym, &sp),
                    vec![MatchArm {
                        pattern: Spanned::new(
                            Pattern::Label(
                                "Parse-Node".to_string(),
                                Box::new(Spanned::new(Pattern::Symbol(info_sym), sp.clone())),
                            ),
                            sp.clone(),
                        ),
                        guard: None,
                        body: inner_body,
                    }],
                )),
                sp.clone(),
            );
            let red_fn = ast_lam(node_sym, match_node, &sp);
            stmts.push(Spanned::new(
                AST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(rsym), sp.clone()),
                    red_fn,
                )),
                sp.clone(),
            ));
        }

        // 3. Precompute per-entry-point reachability over `UserAction` and
        //    `ProtoAuto` rules so each `Name.parse.<rule>` carries only its
        //    reachable reducers and schema entries (keeping pure rules isolated
        //    from unrelated effectful rules and bounding total AST size).
        let mut per_rule_reach: Vec<(usize, &String, Vec<String>, Vec<String>)> = Vec::new();
        let mut total_plan_refs = 0usize;
        for (r_idx, rname) in rule_names.iter().enumerate() {
            if !is_valid_record_field_ident(rname) {
                continue;
            }
            let mut visited: BTreeSet<&str> = BTreeSet::new();
            let mut queue: Vec<&str> = vec![rname.as_str()];
            let mut reachable_actions: Vec<String> = Vec::new();
            let mut reachable_plan_rules: Vec<String> = Vec::new();
            while let Some(cur_rule) = queue.pop() {
                if !visited.insert(cur_rule) {
                    continue;
                }
                if act_syms.contains_key(cur_rule) {
                    reachable_actions.push(cur_rule.to_string());
                    reachable_plan_rules.push(cur_rule.to_string());
                    if let Some(schema) = schema_map.get(cur_rule) {
                        for (fname, (target_rule, _)) in &schema.subrules {
                            if !RESERVED_CTX_FIELDS.contains(&fname.as_str())
                                && is_valid_record_field_ident(fname)
                                && schema_map.contains_key(target_rule)
                            {
                                queue.push(target_rule.as_str());
                            }
                        }
                    }
                } else if let Some(variants) = proto_variants_map.get(cur_rule) {
                    reachable_plan_rules.push(cur_rule.to_string());
                    for v in variants {
                        queue.push(v.as_str());
                    }
                }
            }
            reachable_actions.sort();
            reachable_plan_rules.sort();
            total_plan_refs = total_plan_refs.saturating_add(reachable_plan_rules.len());
            per_rule_reach.push((r_idx, rname, reachable_actions, reachable_plan_rules));
        }

        const INLINE_PLAN_ENTRY_BUDGET: usize = 4096;
        let inline_per_rule_plan = total_plan_refs <= INLINE_PLAN_ENTRY_BUDGET;
        let sym_default_opts =
            inline_per_rule_plan.then(|| self.intern_symbol("__grammar-typed-default-opts"));
        let sym_parse = (!inline_per_rule_plan).then(|| self.intern_symbol("__grammar-typed-parse"));
        let sym_parse_opts =
            (!inline_per_rule_plan).then(|| self.intern_symbol("__grammar-typed-parse-opts"));

        // 4. Export typed `{ parse = { ... }, parse-opts = { ... }, reduce = { ... } }`
        //    record for all valid-ident rules, lowering `Name.parse-opts.<rule>` and
        //    `Name.parse.<rule>` through a shared `Builtin::GrammarReduceFlatOpts`
        //    helper over compact `FlatCst` when the per-rule inline plan fits within
        //    `INLINE_PLAN_ENTRY_BUDGET`, and falling back cleanly to
        //    `__grammar-typed-parse` / `__grammar-typed-parse-opts` over the
        //    already-typed `Parse-Node` reducers otherwise so static typing stays exact.
        let mut reduce_fields: Vec<(String, Spanned<AST>)> = Vec::new();
        let mut parse_fields: Vec<(String, Spanned<AST>)> = Vec::new();
        let mut parse_opts_fields: Vec<(String, Spanned<AST>)> = Vec::new();
        let build_grammar_ref = || {
            let mut grammar_ref = ast_sym(sym_grammar_root, &grammar_path[0].1);
            for (seg, seg_sp) in &grammar_path[1..] {
                let combined = Span::combine(&grammar_ref.span, seg_sp);
                grammar_ref = ast_field(grammar_ref, seg, &combined);
            }
            grammar_ref
        };
        for (r_idx, rname, reachable_actions, reachable_plan_rules) in per_rule_reach {
            let rsym = red_syms[rname];
            reduce_fields.push((rname.clone(), ast_sym(rsym, &sp)));

            let in_sym = self.intern_symbol(&format!("__kikko_in_{}_{}", gen_id, r_idx));
            let opts_sym = self.intern_symbol(&format!("__kikko_opts_{}_{}", gen_id, r_idx));
            let in_po_sym = self.intern_symbol(&format!("__kikko_in_po_{}_{}", gen_id, r_idx));
            if let (Some(parse_fn_sym), Some(parse_opts_fn_sym)) = (sym_parse, sym_parse_opts) {
                let parse_body = ast_call(
                    ast_call(
                        ast_call(
                            ast_call(ast_sym(parse_fn_sym, &sp), build_grammar_ref(), &sp),
                            ast_str(rname, &sp),
                            &sp,
                        ),
                        ast_sym(rsym, &sp),
                        &sp,
                    ),
                    ast_sym(in_sym, &sp),
                    &sp,
                );
                parse_fields.push((rname.clone(), ast_lam(in_sym, parse_body, &sp)));

                let parse_opts_body = ast_call(
                    ast_call(
                        ast_call(
                            ast_call(
                                ast_call(
                                    ast_sym(parse_opts_fn_sym, &sp),
                                    ast_sym(opts_sym, &sp),
                                    &sp,
                                ),
                                build_grammar_ref(),
                                &sp,
                            ),
                            ast_str(rname, &sp),
                            &sp,
                        ),
                        ast_sym(rsym, &sp),
                        &sp,
                    ),
                    ast_sym(in_po_sym, &sp),
                    &sp,
                );
                parse_opts_fields.push((
                    rname.clone(),
                    ast_lam(opts_sym, ast_lam(in_po_sym, parse_opts_body, &sp), &sp),
                ));
            } else {
                let reducers_expr = if reachable_actions.is_empty() {
                    Spanned::new(AST::Base(Base::Record(Vec::new())), sp.clone())
                } else {
                    let subset: Vec<(String, Spanned<AST>)> = reachable_actions
                        .iter()
                        .map(|k| (k.clone(), ast_sym(act_syms[k], &sp)))
                        .collect();
                    Spanned::new(AST::Base(Base::Record(subset)), sp.clone())
                };

                let plan_expr = if reachable_plan_rules.is_empty() {
                    Spanned::new(AST::Base(Base::List(Vec::new())), sp.clone())
                } else {
                    let subset: Vec<Spanned<AST>> = reachable_plan_rules
                        .iter()
                        .filter_map(|k| plan_entries_map.get(k).cloned())
                        .collect();
                    Spanned::new(AST::Base(Base::List(subset)), sp.clone())
                };

                let po_sym =
                    self.intern_symbol(&format!("__kikko_act_po_{}_{}", gen_id, r_idx));
                let reduce_flat_opts_fn = Spanned::new(
                    AST::Base(Base::Builtin(
                        crate::common::Builtin::GrammarReduceFlatOpts,
                    )),
                    sp.clone(),
                );
                let po_body = ast_call(
                    ast_call(
                        ast_call(
                            ast_call(
                                ast_call(
                                    ast_call(reduce_flat_opts_fn, ast_sym(opts_sym, &sp), &sp),
                                    build_grammar_ref(),
                                    &sp,
                                ),
                                ast_str(rname, &sp),
                                &sp,
                            ),
                            reducers_expr,
                            &sp,
                        ),
                        plan_expr,
                        &sp,
                    ),
                    ast_sym(in_po_sym, &sp),
                    &sp,
                );
                stmts.push(Spanned::new(
                    AST::Base(Base::assign(
                        Spanned::new(Pattern::Symbol(po_sym), sp.clone()),
                        ast_lam(opts_sym, ast_lam(in_po_sym, po_body, &sp), &sp),
                    )),
                    sp.clone(),
                ));
                parse_opts_fields.push((rname.clone(), ast_sym(po_sym, &sp)));

                let parse_body = ast_call(
                    ast_call(
                        ast_sym(po_sym, &sp),
                        ast_sym(sym_default_opts.unwrap(), &sp),
                        &sp,
                    ),
                    ast_sym(in_sym, &sp),
                    &sp,
                );
                parse_fields.push((rname.clone(), ast_lam(in_sym, parse_body, &sp)));
            }
        }

        let exported_record = Spanned::new(
            AST::Base(Base::Record(vec![
                (
                    "reduce".to_string(),
                    Spanned::new(AST::Base(Base::Record(reduce_fields)), sp.clone()),
                ),
                (
                    "parse".to_string(),
                    Spanned::new(AST::Base(Base::Record(parse_fields)), sp.clone()),
                ),
                (
                    "parse-opts".to_string(),
                    Spanned::new(AST::Base(Base::Record(parse_opts_fields)), sp.clone()),
                ),
            ])),
            sp.clone(),
        );
        stmts.push(exported_record);

        let block_expr = Spanned::new(AST::Base(Base::Block(stmts)), full_span.clone());
        let name_sym = self.intern_user_symbol(&actions_name, &actions_span)?;
        let name_pat = Spanned::new(Pattern::Symbol(name_sym), actions_span);
        self.shadow_local_value(&actions_name);
        Ok(Spanned::new(
            AST::Base(Base::assign(name_pat, block_expr)),
            full_span,
        ))
    }

    /// Parses a static trait declaration:
    /// `trait Describe[a] = do describe :: a -> String end` (with optional `=`).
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
                    "Expected `[a, ...]` type parameter list after `trait {}` (e.g. `trait {}[a] = do ... end`)",
                    name, name
                ),
                &name_tok.span,
            ));
        }
        let params: Vec<(SharedSymbol, String)> = match &cur.trees[cur.idx].item {
            TokenTree::List(items) => {
                let list_span = cur.trees[cur.idx].span.clone();
                let parsed = self.parse_type_params_bracketed(items, &list_span, "trait", &name)?;
                cur.idx += 1;
                parsed
            }
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `[a, ...]` type parameter list for `trait {}` (e.g. `trait {}[a] = do ... end`), found {}",
                        name, name, other
                    ),
                    &cur.trees[cur.idx].span,
                ))
            }
        };
        let param_summary = format!(
            "[{}]",
            params
                .iter()
                .map(|(_, p)| p.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );

        // Optional effect-row parameter: `trait Render[a] can e = do ... end`.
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
                            "Expected a lowercase effect variable after `can` in `trait {}{}` (e.g. `can e`), found {}",
                            name, param_summary, other
                        ),
                        sp,
                    ));
                }
                None => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase effect variable after `can` in `trait {}{}` (e.g. `can e`)",
                            name, param_summary
                        ),
                        &can_span,
                    ));
                }
            }
        } else {
            None
        };

        // Accept optional `=` (`trait Describe[a] = do ... end` or `trait Describe[a] do ... end`).
        if cur.idx < cur.trees.len()
            && matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "=")
        {
            cur.idx += 1;
        }

        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                &format!(
                    "Expected `do method :: Type ... end` body for `trait {}{}`",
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
                        "Expected `do ... end` method signature block for `trait {}{}`, found {}",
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

    /// Parses a static trait implementation with mandatory `for`:
    /// `impl [Constraints =>] Trait for Target [can Eff] [where Constraints] [=] do method = fn, ... end`.
    /// Multi-parameter traits enclose their target types in brackets:
    /// `impl Into for [List[a], Set[a]] do ... end`.
    pub(super) fn parse_impl(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected `<Trait> for <Type> do method = fn, ... end` after `impl`",
                &kw_span,
            ));
        }

        // Scan header tokens up to the `=` (if present) or `do ... end` body block.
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
                "Expected `do method = fn, ... end` body in `impl` declaration",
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
                "Expected `<Trait> for <Type>` header before `do ... end` in `impl`",
                &cur.trees[block_idx].span,
            ));
        }

        // Split optional `Constraints => Trait for Target` OR
        // `Trait for Target where Constraints`.
        let fat_arrow_pos = header
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "=>"));
        let where_pos = header
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Iden(s) if s == "where"));
        if let (Some(_), Some(wp)) = (fat_arrow_pos, where_pos) {
            return Err(Syntax::error(
                "Use either `impl Constraint => Trait for Type do ... end` or `impl Trait for Type where Constraint do ... end`, not both",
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

        // Mandatory `for` separator: `impl To-String for Int do ... end` or
        // `impl Into for [List[a], Set[a]] do ... end`.
        if !matches!(
            head_slice.get(1).map(|t| &t.item),
            Some(TokenTree::Iden(kw)) if kw == "for"
        ) {
            let err_span = head_slice
                .get(1)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| trait_span.clone());
            return Err(Syntax::error(
                &format!(
                    "Expected `for` after trait name in `impl {}` (e.g. `impl {} for Int do ... end`)",
                    trait_name, trait_name
                ),
                &err_span,
            ));
        }

        let target_tokens = &head_slice[2..];
        if target_tokens.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "Expected a target type after `impl {} for` (e.g. `impl {} for Int do ... end`)",
                    trait_name, trait_name
                ),
                &head_slice[1].span,
            ));
        }

        let (target, target_is_multi, impl_effect) =
            if let TokenTree::List(items) = &target_tokens[0].item {
                let list_span = target_tokens[0].span.clone();
                let entries = Parser::split_strict_top_level_commas(items)?;
                if entries.len() < 2 {
                    return Err(Syntax::error(
                        "Multi-parameter `impl` target `[T1, T2, ...]` requires at least two comma-separated types",
                        &list_span,
                    ));
                }
                let mut targets = Vec::with_capacity(entries.len());
                for entry in entries {
                    let mut entry_cur = Cursor::new(entry);
                    let entry_ast = self.expr_in_type_mode(&mut entry_cur, Prec::None)?;
                    if !entry_cur.is_eof() {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected trailing tokens in target type of `impl {}`",
                                trait_name
                            ),
                            &entry[entry_cur.idx].span,
                        ));
                    }
                    let ty_expr = TypeExpr::try_from_ast(entry_ast)
                        .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                    targets.push(ty_expr);
                }
                let eff = if target_tokens.len() == 1 {
                    None
                } else if matches!(&target_tokens[1].item, TokenTree::Iden(kw) if kw == "can") {
                    let can_span = target_tokens[1].span.clone();
                    let mut eff_cur = Cursor::at(target_tokens, 2);
                    let (eff_row, _) = self.parse_can_effect_spec(&mut eff_cur, &can_span, true)?;
                    if !eff_cur.is_eof() {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected trailing tokens after `can` effect clause in `impl {}`",
                                trait_name
                            ),
                            &target_tokens[eff_cur.idx].span,
                        ));
                    }
                    Some(eff_row)
                } else {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in target type of `impl {}`",
                            trait_name
                        ),
                        &target_tokens[1].span,
                    ));
                };
                (Spanned::new(TypeExpr::Tuple(targets), list_span), true, eff)
            } else {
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
                let (target_ast, impl_effect) = if matches!(
                    &target_ast.item,
                    AST::Base(Base::BinOp(BinOp::Div, _, rhs))
                        if matches!(rhs.item, AST::Sugar(Sugar::EffectRow(_)))
                ) {
                    match target_ast.item.into_parts() {
                        crate::construct::tree::AstParts::Base(Base::BinOp(
                            BinOp::Div,
                            left,
                            rhs,
                        )) => {
                            let eff_row = match rhs.item.into_parts() {
                                crate::construct::tree::AstParts::Sugar(Sugar::EffectRow(r)) => r,
                                _ => unreachable!(),
                            };
                            (*left, Some(eff_row))
                        }
                        _ => unreachable!(),
                    }
                } else {
                    (target_ast, None)
                };
                let target = TypeExpr::try_from_ast(target_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                (target, false, impl_effect)
            };

        let block_tok = &cur.trees[block_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        cur.idx = block_idx + 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        let mut flat_entries: Vec<FnClauseEntry<'_>> = Vec::new();
        for line in lines {
            for (start, end) in Parser::split_top_level_comma_ranges(&line.item) {
                let slice = &line.item[start..end];
                if !slice.is_empty() {
                    let sp = Spanned::build(slice).unwrap_or_else(|| line.span.clone());
                    flat_entries.push(FnClauseEntry {
                        line: &line.item[..end],
                        entry_start: start,
                        span: sp,
                    });
                }
            }
        }

        let mut ei = 0usize;
        while ei < flat_entries.len() {
            let line = flat_entries[ei].line;
            let start = flat_entries[ei].entry_start;
            let entry = &line[start..];
            let method_name = match &entry[0].item {
                TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a method definition `name = fn` or `name x = body` inside `impl {}`, found {}",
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

            if Self::as_fn_clause_line_at(line, start).is_some() {
                let mut end = ei + 1;
                while end < flat_entries.len()
                    && Self::as_fn_clause_line_at(
                        flat_entries[end].line,
                        flat_entries[end].entry_start,
                    )
                    .is_some_and(|(next_name, _, _, _)| next_name == method_name)
                {
                    end += 1;
                }
                let start_span = flat_entries[ei].span.clone();
                let name_span = entry[0].span.clone();
                let (impl_ast, _) = self.build_fn_clauses_body(
                    &method_name,
                    &start_span,
                    &name_span,
                    &flat_entries[ei..end],
                )?;
                methods.push((method_name, name_span, impl_ast));
                ei = end;
                continue;
            }

            if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op, _) if op == "=") {
                return Err(Syntax::error(
                    &format!(
                        "Expected `{0} = <function>` or `{0} <params> = <body>` inside `impl {1}`",
                        method_name, trait_name
                    ),
                    &entry[0].span,
                ));
            }
            let impl_ast = self.with_lexical_schema_scope(|p| {
                let mut impl_cur = Cursor::at(line, start + 2);
                let ast = p.expr_in_slice(&mut impl_cur, Prec::None)?;
                if !impl_cur.is_eof() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in implementation of `{}` inside `impl {}`",
                            method_name, trait_name
                        ),
                        &line[impl_cur.idx].span,
                    ));
                }
                Ok(ast)
            })?;
            methods.push((method_name, entry[0].span.clone(), impl_ast));
            ei += 1;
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

        let mut suffix = 0usize;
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
                target_is_multi,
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
                self.shadow_local_value(&name);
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

    /// Parses `module do ... end` module definitions.
    pub(super) fn parse_mod(
        &mut self,
        cur: &mut Cursor<'_>,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = cur.trees[cur.idx].span.clone();
        cur.idx += 1;
        if cur.idx >= cur.trees.len() {
            return Err(Syntax::error(
                "Expected `do ... end` block after `module`",
                &kw_span,
            ));
        }
        let block_tok = &cur.trees[cur.idx];
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `do ... end` block after `module`, found {}",
                        other
                    ),
                    &block_tok.span,
                ))
            }
        };
        let block_span = block_tok.span.clone();
        cur.idx += 1;
        let undo_mark = self.schema_undo.len();
        let prev_non_mod_depth = self.non_mod_block_depth;
        self.last_expr_schema = None;
        self.module_frames.push(ModuleSchemaFrame {
            is_private_by_default: true,
            ..Default::default()
        });
        self.non_mod_block_depth = 0;
        let block_res = self.parse_block_in_current_frame(lines, &block_span);
        let frame = self.module_frames.pop().unwrap_or_default();
        self.non_mod_block_depth = prev_non_mod_depth;
        self.last_expr_schema = None;
        let block = match block_res {
            Ok(b) => b,
            Err(err) => {
                self.unwind_schema_undo(undo_mark);
                return Err(err);
            }
        };
        let exported_res = self.finish_module_frame(frame, &block_span);
        self.unwind_schema_undo(undo_mark);
        let exported = exported_res?;
        let full_span = Span::combine(&kw_span, &block_span);
        let mod_ast = Spanned::new(AST::Base(Base::module(block)), full_span);
        if !exported.is_empty() {
            self.last_expr_schema = Some((
                mod_ast.span.key(),
                ParsedExprSchema::Module(Arc::new(exported)),
            ));
        }
        Ok(mod_ast)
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
            if self.non_mod_block_depth == 0 {
                if let Some(frame) = self.module_frames.last_mut() {
                    frame.has_pub = true;
                    for (local, exported) in &entries {
                        frame
                            .pub_entries
                            .push((local.item.clone(), exported.item.clone()));
                    }
                }
            }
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
            if matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == "::") {
                return Err(Syntax::error(
                    "KikkoScript uses `.` rather than `::` in `use` module paths (write `use a.b` or `use a.{ b }`)",
                    &cur.trees[cur.idx].span,
                ));
            }
            if matches!(&cur.trees[cur.idx].item, TokenTree::Op(op, _) if op == ".*") {
                return Err(Syntax::error(
                    "KikkoScript uses `{ .. }` rather than `*` for wildcard imports (write `use a.{ .. }`)",
                    &cur.trees[cur.idx].span,
                ));
            }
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
                TokenTree::Op(op, _) if op == "*" => {
                    return Err(Syntax::error(
                        "KikkoScript uses `{ .. }` rather than `*` for wildcard imports (write `use a.{ .. }`)",
                        &next_tok.span,
                    ));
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

        let use_span = Span::combine(&kw_span, &last_span);
        if is_pub && self.non_mod_block_depth == 0 {
            if let Some(frame) = self.module_frames.last_mut() {
                frame.has_pub = true;
            }
        }
        match &items {
            UseItems::Whole(local_sym) => {
                if let Some(local_name) = self.symbol_name(local_sym.item).map(str::to_string) {
                    if let Some(ms) =
                        self.lookup_and_bill_use_target(&root_name, &path, &use_span)?
                    {
                        self.set_local_module(local_name.clone(), ms);
                    } else {
                        self.shadow_local_value(&local_name);
                    }
                    if is_pub && self.non_mod_block_depth == 0 {
                        if let Some(frame) = self.module_frames.last_mut() {
                            frame.pub_entries.push((local_name.clone(), local_name));
                        }
                    }
                }
            }
            UseItems::Named(entries) => {
                let target = self.lookup_use_target(&root_name, &path).map(Arc::clone);
                for (src_name, local_sym) in entries {
                    let Some(local_name) =
                        self.symbol_name(local_sym.item).map(str::to_string)
                    else {
                        continue;
                    };
                    if let Some(gs) = target.as_ref().and_then(|t| t.grammars.get(src_name)) {
                        let shared = self.bill_grammar_schema(gs, &use_span)?;
                        self.set_local_grammar(local_name.clone(), shared);
                    } else if let Some(ms) = target
                        .as_ref()
                        .and_then(|t| t.nested.get(src_name))
                        .filter(|m| !m.is_empty())
                    {
                        let shared = self.bill_module_schemas(ms, &use_span)?;
                        self.set_local_module(local_name.clone(), shared);
                    } else {
                        self.shadow_local_value(&local_name);
                    }
                    if is_pub && self.non_mod_block_depth == 0 {
                        if let Some(frame) = self.module_frames.last_mut() {
                            frame.pub_entries.push((local_name.clone(), local_name));
                        }
                    }
                }
            }
            UseItems::Wildcard => {
                if let Some(target) =
                    self.lookup_and_bill_use_target(&root_name, &path, &use_span)?
                {
                    for (gname, gs) in &target.grammars {
                        self.set_local_grammar(gname.clone(), Arc::clone(gs));
                        if is_pub && self.non_mod_block_depth == 0 {
                            if let Some(frame) = self.module_frames.last_mut() {
                                frame.pub_entries.push((gname.clone(), gname.clone()));
                            }
                        }
                    }
                    for (mname, ms) in &target.nested {
                        if !ms.is_empty() {
                            self.set_local_module(mname.clone(), Arc::clone(ms));
                            if is_pub && self.non_mod_block_depth == 0 {
                                if let Some(frame) = self.module_frames.last_mut() {
                                    frame.pub_entries.push((mname.clone(), mname.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }

        Ok(Spanned::new(
            AST::Base(Base::Use(Box::new(UseImport {
                is_pub,
                root_name,
                root,
                path,
                items,
            }))),
            use_span,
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
                        TokenTree::Op(op, _) if op == "*" => {
                            return Err(Syntax::error(
                                "KikkoScript uses `..` rather than `*` for wildcard imports (write `use a.{ .. }`)",
                                &tok.span,
                            ));
                        }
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

fn is_valid_record_field_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_alphanumeric() || c == '_' || c == '-')
}

fn unwrap_ast_groups(mut expr: &Spanned<AST>) -> &Spanned<AST> {
    while let AST::Sugar(Sugar::Group(inner)) = &expr.item {
        expr = inner;
    }
    expr
}

fn pattern_binds_sym(pat: &Pattern<SharedSymbol>, target: SharedSymbol) -> bool {
    let mut stack: Vec<&Pattern<SharedSymbol>> = vec![pat];
    while let Some(cur) = stack.pop() {
        match cur {
            Pattern::Wildcard | Pattern::Lit(_) => {}
            Pattern::Symbol(s) => {
                if *s == target {
                    return true;
                }
            }
            Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
                stack.push(&inner.item);
            }
            Pattern::As(alias, inner) => {
                if alias.item == target {
                    return true;
                }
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
                for (_, fpat) in fields {
                    stack.push(&fpat.item);
                }
            }
        }
    }
    false
}

/// Conservatively determines whether an action RHS expression may inspect
/// `ctx.children` (or allow `ctx` to escape whole). Returns `false` only when
/// statically proven that `ctx.children` cannot be observed, allowing
/// `GrammarReduceFlat` to skip `Parse-Node` child materialization completely.
fn ast_may_need_children(expr: &Spanned<AST>) -> bool {
    let AST::Lambda(lam) = &unwrap_ast_groups(expr).item else {
        return true;
    };
    let mut pat = &lam.arg.item;
    while let Pattern::Typed(inner, _) = pat {
        pat = &inner.item;
    }
    match pat {
        Pattern::Wildcard => false,
        Pattern::Record { fields, .. } => fields.iter().any(|(k, _)| k == "children"),
        Pattern::Symbol(ctx_sym) => ast_sym_escapes_or_reads_children(&lam.body, *ctx_sym),
        _ => true,
    }
}

fn ast_sym_escapes_or_reads_children(root: &Spanned<AST>, ctx_sym: SharedSymbol) -> bool {
    let mut stack: Vec<&Spanned<AST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            AST::Base(base) => match base {
                Base::Wildcard
                | Base::Label(_, _)
                | Base::Lit(_)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Builtin(_)
                | Base::Trait(_)
                | Base::Use(_)
                | Base::Pub(_) => {}
                Base::Symbol(s) => {
                    if *s == ctx_sym {
                        return true;
                    }
                }
                Base::Field(base_expr, fname) => {
                    if let AST::Base(Base::Symbol(s)) = &unwrap_ast_groups(base_expr).item {
                        if *s == ctx_sym {
                            if fname == "children" {
                                return true;
                            }
                            continue;
                        }
                    }
                    stack.push(base_expr);
                }
                Base::Tuple(elems) | Base::List(elems) => {
                    for e in elems {
                        stack.push(e);
                    }
                }
                Base::Record(fields)
                | Base::NominalRecord(_, fields)
                | Base::NominalRecordDefaults(_, fields) => {
                    for (_, v) in fields {
                        stack.push(v);
                    }
                }
                Base::RecordUpdate(base_expr, fields)
                | Base::NominalRecordUpdate(_, base_expr, fields) => {
                    stack.push(base_expr);
                    for (_, v) in fields {
                        stack.push(v);
                    }
                }
                Base::Block(stmts) => {
                    for stmt in stmts {
                        match &stmt.item {
                            AST::Base(Base::Assign(pat, rhs))
                            | AST::Base(Base::DeclareMut(pat, rhs)) => {
                                stack.push(rhs);
                                if pattern_binds_sym(&pat.item, ctx_sym) {
                                    break;
                                }
                            }
                            _ => stack.push(stmt),
                        }
                    }
                }
                Base::Call(f, a) | Base::BinOp(_, f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                Base::Assign(_, rhs)
                | Base::DeclareMut(_, rhs)
                | Base::MutAssign(_, rhs)
                | Base::UnaryOp(_, rhs)
                | Base::TypeAscribe(rhs, _)
                | Base::Raise(rhs)
                | Base::Warn(rhs)
                | Base::Defer(rhs)
                | Base::Module(rhs, _) => {
                    stack.push(rhs);
                }
                Base::TypeUse(tu) => {
                    stack.push(&tu.0);
                }
                Base::If(c, t, e) => {
                    stack.push(c);
                    stack.push(t);
                    stack.push(e);
                }
                Base::Match(scrut, arms) => {
                    stack.push(scrut);
                    for arm in arms {
                        if !pattern_binds_sym(&arm.pattern.item, ctx_sym) {
                            if let Some(ref g) = arm.guard {
                                stack.push(g);
                            }
                            stack.push(&arm.body);
                        }
                    }
                }
                Base::Restart { body, arms } => {
                    stack.push(body);
                    for arm in arms {
                        if !pattern_binds_sym(&arm.pattern.item, ctx_sym) {
                            stack.push(&arm.body);
                        }
                    }
                }
                Base::Handle {
                    body,
                    arms,
                    cap_binding,
                } => {
                    stack.push(body);
                    let cap_shadows = cap_binding.as_ref().is_some_and(|c| c.item == ctx_sym);
                    for arm in arms {
                        if let crate::construct::tree::HandleArmKind::Effect(ref eff_expr) =
                            arm.kind
                        {
                            stack.push(eff_expr);
                        }
                        let arm_shadows =
                            cap_shadows || pattern_binds_sym(&arm.pattern.item, ctx_sym);
                        if !arm_shadows {
                            if let Some(ref g) = arm.guard {
                                stack.push(g);
                            }
                            stack.push(&arm.body);
                        }
                    }
                }
                Base::TypeDecl(_) | Base::Impl(_) => return true,
            },
            AST::Lambda(inner) => {
                if !pattern_binds_sym(&inner.arg.item, ctx_sym) {
                    stack.push(&inner.body);
                }
            }
            AST::Sugar(sugar) => match sugar {
                Sugar::Group(inner) => stack.push(inner),
                Sugar::Comp(arg, fun) => {
                    stack.push(arg);
                    stack.push(fun);
                }
                Sugar::Spread(Some(inner)) => stack.push(inner),
                Sugar::Spread(None) => {}
                Sugar::Is(lhs, _) => stack.push(lhs),
                _ => return true,
            },
        }
    }
    false
}
