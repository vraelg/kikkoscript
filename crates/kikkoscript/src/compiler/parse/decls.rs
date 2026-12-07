use crate::{
    common::{
        lit::Lit,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, TokenTree},
        tree::{
            Base, ProtocolDecl, ProtocolMethodSig, TypeDecl, TypeDeclBody, TypeExpr, UseImport,
            UseItems, VariantDef, AST,
        },
    },
};

use super::{Parser, Prec};

impl Parser {
    /// Parses `type Name [a b ...] = | Ctor1 Payload | Ctor2` (closed ADT)
    /// or `type Name [a ...] = TypeExpr` (transparent type alias).
    pub(super) fn parse_type_decl(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized type name after `type`",
                &kw_span,
            ));
        }

        let name = match &trees[*trees_idx].item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a capitalized type name after `type`, found {}", other),
                    &trees[*trees_idx].span,
                ))
            }
        };
        *trees_idx += 1;

        let mut params = Vec::new();
        let mut seen_params = HashSet::new();
        while *trees_idx < trees.len() {
            match &trees[*trees_idx].item {
                TokenTree::Op(op) if op == "=" => {
                    *trees_idx += 1;
                    break;
                }
                TokenTree::Iden(param_name) => {
                    if !seen_params.insert(param_name.clone()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate type parameter `{}` in `type {}`",
                                param_name, name
                            ),
                            &trees[*trees_idx].span,
                        ));
                    }
                    params.push(self.intern_symbol(param_name));
                    *trees_idx += 1;
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Expected a lowercase type parameter or `=` in `type {}`, found {}",
                            name, other
                        ),
                        &trees[*trees_idx].span,
                    ))
                }
            }
        }

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                &format!("Expected type definition after `=` in `type {}`", name),
                &trees[trees.len() - 1].span,
            ));
        }

        let rhs = &trees[*trees_idx..];
        let end_span = rhs.last().unwrap().span.clone();
        *trees_idx = trees.len();

        let is_braced_adt = rhs.len() == 1
            && matches!(&rhs[0].item, TokenTree::Block(lines) if lines
                .iter()
                .find(|l| !l.item.is_empty())
                .and_then(|l| l.item.first())
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op) if op == "|")));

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
        } else if matches!(&rhs[0].item, TokenTree::Op(op) if op == "|") {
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
        } else {
            let mut rhs_idx = 0;
            let rhs_ast = self.expr_in_type_mode(rhs, &mut rhs_idx, Prec::None)?;
            if rhs_idx < rhs.len() {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in `type` alias definition",
                    &rhs[rhs_idx].span,
                ));
            }
            let ty_expr = TypeExpr::try_from_ast(rhs_ast)
                .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
            TypeDeclBody::Alias(ty_expr)
        };

        Ok(Spanned::new(
            AST::Base(Base::TypeDecl(TypeDecl { name, params, body })),
            Span::combine(&kw_span, &end_span),
        ))
    }

    /// Parses `protocol Name = { method: Type, ... }` (with optional `=`).
    pub(super) fn parse_protocol(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a capitalized protocol name after `protocol`",
                &kw_span,
            ));
        }

        let name_tok = &trees[*trees_idx];
        let name = match &name_tok.item {
            TokenTree::Label(label) => label.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized protocol name after `protocol`, found {}",
                        other
                    ),
                    &name_tok.span,
                ))
            }
        };
        let proto_sym = Spanned::new(self.intern_symbol(&name), name_tok.span.clone());
        *trees_idx += 1;

        // Accept optional `=` (`protocol Describe = { ... }` or `protocol Describe { ... }`).
        if *trees_idx < trees.len()
            && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == "=")
        {
            *trees_idx += 1;
        }

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                &format!("Expected `{{ method: Type, ... }}` body for `protocol {}`", name),
                &kw_span,
            ));
        }

        let block_tok = &trees[*trees_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected `{{ ... }}` method signature block for `protocol {}`, found {}",
                        name, other
                    ),
                    &block_span,
                ))
            }
        };
        *trees_idx += 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > slice_start {
                        slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                slices.push(&tokens[slice_start..]);
            }

            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a lowercase method name in `protocol {}`, found {}",
                                name, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate method `{}` in `protocol {}`",
                            method_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op) if op == ":") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `method: Type` signature for `{}` in `protocol {}`",
                            method_name, name
                        ),
                        &entry[0].span,
                    ));
                }
                let ty_tokens = &entry[2..];
                let mut ty_idx = 0;
                let ty_ast = self.expr_in_type_mode(ty_tokens, &mut ty_idx, Prec::None)?;
                if ty_idx < ty_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in type signature of `{}.{}`",
                            name, method_name
                        ),
                        &ty_tokens[ty_idx].span,
                    ));
                }
                let ty_expr = TypeExpr::try_from_ast(ty_ast)
                    .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                let method_sym = Spanned::new(self.intern_symbol(&method_name), entry[0].span.clone());
                methods.push(ProtocolMethodSig {
                    name: method_name,
                    sym: method_sym,
                    ty: ty_expr,
                });
            }
        }

        if methods.is_empty() {
            return Err(Syntax::error(
                &format!("`protocol {}` must declare at least one method", name),
                &block_span,
            ));
        }

        Ok(Spanned::new(
            AST::Base(Base::Protocol(ProtocolDecl {
                name,
                sym: proto_sym,
                methods,
            })),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `extend Target with Proto { method = fn, ... }`.
    pub(super) fn parse_extend(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a target type or label name after `extend`",
                &kw_span,
            ));
        }

        let target_tok = &trees[*trees_idx];
        let target_span = target_tok.span.clone();
        let target = match &target_tok.item {
            TokenTree::Label(label) => label.clone(),
            TokenTree::Lit(Lit::Unit) => "Unit".to_string(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a capitalized type or label name after `extend` (e.g. `Int`, `String`, `Tree`, `Db-Pool`, `Any`), found {}",
                        other
                    ),
                    &target_span,
                ))
            }
        };
        *trees_idx += 1;

        if *trees_idx >= trees.len()
            || !matches!(&trees[*trees_idx].item, TokenTree::Iden(s) if s == "with")
        {
            let err_span = trees
                .get(*trees_idx)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| target_span.clone());
            return Err(Syntax::error(
                &format!("Expected `with <Protocol>` after `extend {}`", target),
                &err_span,
            ));
        }
        *trees_idx += 1;

        let proto_start = *trees_idx;
        let mut block_idx = proto_start;
        while block_idx < trees.len() && !matches!(trees[block_idx].item, TokenTree::Block(_)) {
            block_idx += 1;
        }
        if block_idx == proto_start || block_idx >= trees.len() {
            let err_span = trees
                .get(proto_start)
                .map(|t| t.span.clone())
                .unwrap_or_else(|| target_span.clone());
            return Err(Syntax::error(
                &format!(
                    "Expected `<Protocol> {{ method = fn, ... }}` after `extend {} with`",
                    target
                ),
                &err_span,
            ));
        }

        let mut p_idx = 0;
        let proto_slice = &trees[proto_start..block_idx];
        let protocol = self.expr(proto_slice, &mut p_idx, Prec::None)?;
        if p_idx < proto_slice.len() {
            return Err(Syntax::error(
                "Unexpected tokens between protocol name and `{ ... }` in `extend`",
                &proto_slice[p_idx].span,
            ));
        }

        let block_tok = &trees[block_idx];
        let block_span = block_tok.span.clone();
        let lines = match &block_tok.item {
            TokenTree::Block(lines) => lines,
            _ => unreachable!(),
        };
        *trees_idx = block_idx + 1;

        let mut methods = Vec::new();
        let mut seen = HashSet::new();

        for line in lines {
            let tokens = &line.item;
            let mut slice_start = 0;
            let mut slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for (idx, tok) in tokens.iter().enumerate() {
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                    if idx > slice_start {
                        slices.push(&tokens[slice_start..idx]);
                    }
                    slice_start = idx + 1;
                }
            }
            if slice_start < tokens.len() {
                slices.push(&tokens[slice_start..]);
            }

            for entry in slices {
                if entry.is_empty() {
                    continue;
                }
                let method_name = match &entry[0].item {
                    TokenTree::Iden(s) if ResIden::try_new(s).is_none() => s.clone(),
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "Expected a method name `name = fn` inside `extend {}`, found {}",
                                target, other
                            ),
                            &entry[0].span,
                        ))
                    }
                };
                if !seen.insert(method_name.clone()) {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate method `{}` inside `extend {}`",
                            method_name, target
                        ),
                        &entry[0].span,
                    ));
                }
                if entry.len() < 3 || !matches!(&entry[1].item, TokenTree::Op(op) if op == "=") {
                    return Err(Syntax::error(
                        &format!(
                            "Expected `{} = <function>` inside `extend {}`",
                            method_name, target
                        ),
                        &entry[0].span,
                    ));
                }
                let impl_tokens = &entry[2..];
                let mut impl_idx = 0;
                let impl_ast = self.expr(impl_tokens, &mut impl_idx, Prec::None)?;
                if impl_idx < impl_tokens.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Unexpected trailing tokens in implementation of `{}` inside `extend {}`",
                            method_name, target
                        ),
                        &impl_tokens[impl_idx].span,
                    ));
                }
                methods.push((method_name, impl_ast));
            }
        }

        Ok(Spanned::new(
            AST::Base(Base::Extend {
                target,
                target_span,
                protocol: Box::new(protocol),
                methods,
            }),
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
            if matches!(&tok.item, TokenTree::Op(op) if op == "|") {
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
                let mut payload_idx = 0;
                let payload_ast =
                    self.expr_in_type_mode(&slice[1..], &mut payload_idx, Prec::None)?;
                if payload_idx < slice.len() - 1 {
                    return Err(Syntax::error(
                        "Unexpected trailing tokens in variant constructor payload type",
                        &slice[1 + payload_idx].span,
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
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected an effect label after `effect`",
                &kw_span,
            ));
        }
        let target = &trees[*trees_idx];
        match &target.item {
            TokenTree::Label(label_name) => {
                let name = label_name.clone();
                let label_span = target.span.clone();
                let sym = self.intern_symbol(&name);
                *trees_idx += 1;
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
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error("Expected `{ ... }` block after `mod`", &kw_span));
        }
        let block_tok = &trees[*trees_idx];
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
        *trees_idx += 1;
        let block = self.parse_block(lines, &block_span)?;
        Ok(Spanned::new(
            AST::Base(Base::module(block)),
            Span::combine(&kw_span, &block_span),
        ))
    }

    /// Parses `use` module/record imports:
    /// - `use math.square`
    /// - `use outer.inner.{pi, square: sq}`
    /// - `use math.{..}`
    pub(super) fn parse_use(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;

        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a module path after `use` (e.g. `use math.{pi, square}`)",
                &kw_span,
            ));
        }

        let root_tok = &trees[*trees_idx];
        let root_name = match &root_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a module identifier after `use`, found {}", other),
                    &root_tok.span,
                ))
            }
        };
        let root_sym = self.intern_symbol(&root_name);
        let root = Spanned::new(root_sym, root_tok.span.clone());
        let mut last_span = root_tok.span.clone();
        *trees_idx += 1;

        let mut path: Vec<Spanned<String>> = Vec::new();
        let mut block_items: Option<UseItems<SharedSymbol>> = None;

        while *trees_idx < trees.len() {
            if !matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ".") {
                break;
            }
            let dot_span = trees[*trees_idx].span.clone();
            *trees_idx += 1;

            if *trees_idx >= trees.len() {
                return Err(Syntax::error(
                    "Expected a field name or `{ ... }` import list after `.`",
                    &dot_span,
                ));
            }

            let next_tok = &trees[*trees_idx];
            match &next_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    path.push(Spanned::new(s.clone(), next_tok.span.clone()));
                    last_span = next_tok.span.clone();
                    *trees_idx += 1;
                }
                TokenTree::Block(lines) => {
                    block_items = Some(self.parse_use_block(lines, &next_tok.span)?);
                    last_span = next_tok.span.clone();
                    *trees_idx += 1;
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

        let items = if let Some(items) = block_items {
            items
        } else if let Some(leaf) = path.pop() {
            let local_sym = self.intern_symbol(&leaf.item);
            UseItems::Named(vec![(leaf.item, Spanned::new(local_sym, leaf.span))])
        } else {
            return Err(Syntax::error(
                "Expected `.item` or `.{ ... }` in `use` import (e.g. `use math.{..}`)",
                &Span::combine(&kw_span, &last_span),
            ));
        };

        Ok(Spanned::new(
            AST::Base(Base::Use(UseImport {
                root_name,
                root,
                path,
                items,
            })),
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
                if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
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
            && matches!(&entries[0][0].item, TokenTree::Op(op) if op == "..")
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
                    let sym = self.intern_symbol(&name);
                    named.push((name, Spanned::new(sym, tok.span.clone())));
                }
                [src_tok, colon_tok, alias_tok]
                    if matches!(&colon_tok.item, TokenTree::Op(op) if op == ":") =>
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
                                &format!("Expected an alias identifier after `:`, found {}", other),
                                &alias_tok.span,
                            ))
                        }
                    };
                    let alias_sym = self.intern_symbol(&alias_name);
                    named.push((src_name, Spanned::new(alias_sym, alias_tok.span.clone())));
                }
                _ => {
                    let span = Spanned::build(entry).unwrap_or_else(|| block_span.clone());
                    return Err(Syntax::error(
                        "Invalid import entry; expected `name`, `name: alias`, or `..`",
                        &span,
                    ));
                }
            }
        }

        Ok(UseItems::Named(named))
    }

}
