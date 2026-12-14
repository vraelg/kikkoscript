mod atoms;
mod control;
mod decls;

use crate::{
    common::{
        lit::Lit,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::SharedSymbol,
        token::{ResIden, ResOp, TokenTree},
        tree::{
            Base, BinOp, Lambda, Pattern, Sugar, TypeEffectRow, TypeEffectTail, TypeExpr, UnaryOp,
            AST,
        },
    },
};

// TODO: Document how parser advances
// perhaps move tree idx into struct itself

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
    /// `@` whole-pattern alias (`cfg @ { host, port, .. }`)
    At,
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
    /// Panics if you try to associate left on `Prec::End`,
    /// as this is the highest precedence.
    pub fn left(&self) -> Prec {
        match self {
            Prec::None => Prec::Assign,
            Prec::Assign => Prec::Pair,
            Prec::Pair => Prec::Or,
            Prec::Or => Prec::And,
            Prec::And => Prec::Compose,
            Prec::Compose => Prec::Lambda,
            Prec::Lambda => Prec::Logic,
            Prec::Logic => Prec::AddSub,
            Prec::AddSub => Prec::MulDiv,
            Prec::MulDiv => Prec::Pow,
            Prec::Pow => Prec::Is,
            Prec::Is => Prec::Union,
            Prec::Union => Prec::Inter,
            Prec::Inter => Prec::At,
            Prec::At => Prec::Call,
            Prec::Call => Prec::Field,
            Prec::Field => Prec::End,
            Prec::End => panic!("Can not associate further left"),
        }
    }
}

const MAX_PARSE_DEPTH: usize = 128;

#[derive(Debug)]
pub struct Parser {
    /// Symbols with the same name are interned.
    /// We don't do this during lexing so that token-based
    /// macros can work with strings.
    symbols: HashMap<String, SharedSymbol>,
    /// Current expression recursion depth (guards against flat unary/right-assoc stack overflow).
    depth: usize,
    /// When `true`, `->` parses into `Sugar::Arrow` preserving full type ASTs
    /// (e.g. `Map String Int -> Int`, `(Int -> Int) -> Int`, `{ x: Int, .. } -> Int`).
    in_type_expr: bool,
}

impl Parser {
    fn symbol_name(&self, sym: SharedSymbol) -> Option<&str> {
        self.symbols
            .iter()
            .find_map(|(name, &id)| (id == sym).then_some(name.as_str()))
    }

    pub(super) fn expr_in_type_mode(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        let prev = self.in_type_expr;
        self.in_type_expr = true;
        let res = self.expr(trees, trees_idx, prec);
        self.in_type_expr = prev;
        res
    }

    pub(super) fn ast_to_pattern(
        &self,
        ast: Spanned<AST>,
    ) -> Result<Spanned<Pattern<SharedSymbol>>, Syntax> {
        Pattern::try_from_spanned_with(ast, &|sym| self.symbol_name(sym))
            .map_err(|(msg, sp)| Syntax::error(&msg, &sp))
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
        let mut parser = Parser {
            symbols: core::mem::take(symbols),
            depth: 0,
            in_type_expr: false,
        };

        let result = match &token_tree.item {
            TokenTree::Block(lines) => parser.parse_block(lines, &token_tree.span),
            _ => parser.rule_prefix(&token_tree),
        };

        *symbols = parser.symbols;
        result
    }

    pub(super) fn parse_block(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut phasers = Vec::new();
        let mut idx = 0usize;
        while idx < lines.len() && Self::block_phaser_keyword(&lines[idx].item).is_some() {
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
            // Standalone type signature line (`name :: Type`) immediately above
            // `[mut] name = expr`: merge into `Assign(Pattern::Typed(Symbol(name), ty), rhs)`.
            if let Some((sig_name, ty_tokens)) = Self::as_standalone_sig_line(&line.item) {
                if let Some(next_line) = lines.get(line_i + 1) {
                    if Self::line_binds_name(&next_line.item, sig_name) {
                        let mut ty_idx = 0;
                        let ty_ast = self.expr_in_type_mode(ty_tokens, &mut ty_idx, Prec::None)?;
                        if ty_idx < ty_tokens.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Unexpected trailing tokens in type signature for `{}`",
                                    sig_name
                                ),
                                &ty_tokens[ty_idx].span,
                            ));
                        }
                        let ty_expr = TypeExpr::try_from_ast(ty_ast)
                            .map_err(|(msg, sp)| Syntax::error(&msg, &sp))?;
                        let next_expr = self.expr(&next_line.item, &mut 0, Prec::None)?;
                        let combined_span = Span::combine(&line.span, &next_expr.span);
                        let merged = match next_expr.item {
                            AST::Base(Base::Assign(pat, rhs)) => {
                                let pat_span = Span::combine(&line.item[0].span, &pat.span);
                                let typed_pat = Spanned::new(
                                    Pattern::Typed(Box::new(pat), ty_expr),
                                    pat_span,
                                );
                                Spanned::new(AST::Base(Base::Assign(typed_pat, rhs)), combined_span)
                            }
                            AST::Base(Base::DeclareMut(pat, rhs)) => {
                                let pat_span = Span::combine(&line.item[0].span, &pat.span);
                                let typed_pat = Spanned::new(
                                    Pattern::Typed(Box::new(pat), ty_expr),
                                    pat_span,
                                );
                                Spanned::new(
                                    AST::Base(Base::DeclareMut(typed_pat, rhs)),
                                    combined_span,
                                )
                            }
                            _ => unreachable!("checked by line_binds_name"),
                        };
                        expressions.push(merged);
                        line_i += 2;
                        continue;
                    }
                }
            }
            expressions.push(self.expr(&line.item, &mut 0, Prec::None)?);
            line_i += 1;
        }

        if phasers.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::Block(expressions)), span.clone()));
        }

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
                        cap_binding,
                    }),
                    full_span,
                ),
            };
        }

        Ok(wrapped)
    }

    fn as_standalone_sig_line<'a>(
        tokens: &'a [Spanned<TokenTree>],
    ) -> Option<(&'a str, &'a [Spanned<TokenTree>])> {
        if tokens.len() < 3 {
            return None;
        }
        let TokenTree::Iden(name) = &tokens[0].item else {
            return None;
        };
        if name == "_"
            || ResIden::try_new(name).is_some()
            || matches!(name.as_str(), "then" | "else" | "and" | "or" | "with" | "do" | "end")
        {
            return None;
        }
        if !matches!(&tokens[1].item, TokenTree::Op(op) if op == "::") {
            return None;
        }
        if tokens[2..]
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op) if op == "=" || op == ":="))
        {
            return None;
        }
        Some((name.as_str(), &tokens[2..]))
    }

    fn line_binds_name(tokens: &[Spanned<TokenTree>], name: &str) -> bool {
        if tokens.len() >= 3
            && matches!(&tokens[0].item, TokenTree::Iden(s) if s == name)
            && matches!(&tokens[1].item, TokenTree::Op(op) if op == "=")
        {
            return true;
        }
        if tokens.len() >= 4
            && matches!(&tokens[0].item, TokenTree::Iden(s) if s == "mut")
            && matches!(&tokens[1].item, TokenTree::Iden(s) if s == name)
            && matches!(&tokens[2].item, TokenTree::Op(op) if op == "=")
        {
            return true;
        }
        false
    }

    /// Splits `tokens` on top-level `,` separators, ignoring commas inside
    /// `/ <Eff1, Eff2 | e>` effect rows when `in_type_expr` is `true`.
    pub(super) fn split_top_level_commas<'a>(
        tokens: &'a [Spanned<TokenTree>],
        in_type_expr: bool,
    ) -> Vec<&'a [Spanned<TokenTree>]> {
        let mut entries = Vec::new();
        let mut start = 0;
        let mut in_eff_angle = false;
        for (idx, tok) in tokens.iter().enumerate() {
            if in_type_expr {
                if !in_eff_angle
                    && matches!(&tok.item, TokenTree::Op(op) if op == "<")
                    && idx > 0
                    && matches!(&tokens[idx - 1].item, TokenTree::Op(op) if op == "/")
                {
                    in_eff_angle = true;
                    continue;
                }
                if in_eff_angle {
                    if matches!(&tok.item, TokenTree::Op(op) if op == ">") {
                        in_eff_angle = false;
                    }
                    continue;
                }
            }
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
        entries
    }

    /// Parses a structural record type `{ field :: Type, ... }` or open row
    /// `{ field :: Type, .. }` when in type annotation mode.
    fn parse_type_record_brace(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            entries.extend(Self::split_top_level_commas(&line.item, true));
        }
        if entries.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::Record(Vec::new())), span.clone()));
        }

        let is_open_tail = entries
            .last()
            .is_some_and(|last| last.len() == 1 && matches!(&last[0].item, TokenTree::Op(op) if op == ".."));
        let field_entries = if is_open_tail {
            &entries[..entries.len() - 1]
        } else {
            &entries[..]
        };

        let mut fields = Vec::with_capacity(field_entries.len());
        for entry in field_entries {
            if entry.len() < 3
                || !matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
                || !matches!(&entry[1].item, TokenTree::Op(op) if op == "::")
            {
                let esp = Spanned::build(entry).unwrap_or_else(|| span.clone());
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
            let val = self.expr_in_type_mode(&entry[2..], &mut idx, Prec::None)?;
            if idx < entry.len() - 2 {
                return Err(Syntax::error(
                    "Unexpected trailing tokens in record field type annotation",
                    &entry[2 + idx].span,
                ));
            }
            fields.push((key, val));
        }

        let node = if is_open_tail {
            AST::Sugar(Sugar::OpenRecord(fields, None))
        } else {
            AST::Base(Base::Record(fields))
        };
        Ok(Spanned::new(node, span.clone()))
    }

    /// Parses bare `{ ... }` exclusively as a persistent `Map` literal:
    /// - `{}` -> `map-empty ()`
    /// - `{ :host "kikko.local", :ports [80, 443] }` (commas inline, optional across newlines)
    ///   -> `map-from [(:host, "kikko.local"), (:ports, [80, 443])]`
    /// - `{ ..base, :port 8443 }` / `{ ..m1, ..m2, :k v }`
    ///   -> `map-merge` / `map-assoc` chain (rightmost entries override earlier ones).
    fn parse_map_literal(
        &mut self,
        lines: &[Spanned<Vec<Spanned<TokenTree>>>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            entries.extend(Self::split_top_level_commas(&line.item, false));
        }

        if entries.is_empty() {
            let empty_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::data::Builtin::MapEmpty)),
                span.clone(),
            );
            let unit = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone());
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(empty_fn), Box::new(unit))),
                span.clone(),
            ));
        }

        let is_spread = |entry: &[Spanned<TokenTree>]| {
            entry.len() >= 2 && matches!(&entry[0].item, TokenTree::Op(op) if op == "..")
        };

        let parse_kv_entry = |p: &mut Self,
                              entry: &[Spanned<TokenTree>]|
         -> Result<(Spanned<AST>, Spanned<AST>), Syntax> {
            let esp = Spanned::build(entry).unwrap_or_else(|| span.clone());
            if entry.len() < 2 {
                return Err(Syntax::error(
                    "Expected `key value` pair inside `{ ... }` map literal (or `Record-Name { field = value }` for a declared record)",
                    &esp,
                ));
            }
            if matches!(&entry[1].item, TokenTree::Op(op) if op == "=" || op == "::") {
                return Err(Syntax::error(
                    "Anonymous record literals are not permitted; declare `record Name = { ... }` and construct `Name { field = value }`, or write a map `{ :key value }`",
                    &esp,
                ));
            }
            let mut key_idx = 0;
            let key = p.expr(entry, &mut key_idx, Prec::Field)?;
            if key_idx >= entry.len() {
                return Err(Syntax::error(
                    "Expected a value expression after map key inside `{ ... }`",
                    &key.span,
                ));
            }
            let mut val_idx = key_idx;
            let val = p.expr(entry, &mut val_idx, Prec::None)?;
            if val_idx < entry.len() {
                return Err(Syntax::error(
                    "Unexpected trailing token inside `{ ... }` map entry (separate multiple entries on the same line with `,`)",
                    &entry[val_idx].span,
                ));
            }
            Ok((key, val))
        };

        let has_spread = entries.iter().any(|e| is_spread(e));
        if !has_spread {
            let mut pairs = Vec::with_capacity(entries.len());
            for entry in entries {
                let (k, v) = parse_kv_entry(self, entry)?;
                let pair_span = Span::combine(&k.span, &v.span);
                pairs.push(Spanned::new(AST::Base(Base::Tuple(vec![k, v])), pair_span));
            }
            let list_ast = Spanned::new(AST::Base(Base::List(pairs)), span.clone());
            let from_fn = Spanned::new(
                AST::Base(Base::Builtin(crate::common::data::Builtin::MapFrom)),
                span.clone(),
            );
            return Ok(Spanned::new(
                AST::Base(Base::Call(Box::new(from_fn), Box::new(list_ast))),
                span.clone(),
            ));
        }

        // Map literal with one or more `..base` spreads: `{ ..base, :port 8443 }`
        // Note: `map-merge override base` takes the overriding map first and base second.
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
                AST::Base(Base::Builtin(crate::common::data::Builtin::MapFrom)),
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
                        AST::Base(Base::Builtin(crate::common::data::Builtin::MapMerge)),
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

        for entry in entries {
            if is_spread(entry) {
                flush_pairs(&mut acc, &mut pending_pairs, span);
                let mut i = 1;
                let mixin = self.expr(entry, &mut i, Prec::None)?;
                if i < entry.len() {
                    return Err(Syntax::error(
                        "Unexpected trailing token after `..` spread in `{ ... }` map literal",
                        &entry[i].span,
                    ));
                }
                acc = Some(match acc.take() {
                    None => mixin,
                    Some(prev) => {
                        let merge_fn = Spanned::new(
                            AST::Base(Base::Builtin(crate::common::data::Builtin::MapMerge)),
                            entry[0].span.clone(),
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
                let (k, v) = parse_kv_entry(self, entry)?;
                let pair_span = Span::combine(&k.span, &v.span);
                pending_pairs.push(Spanned::new(AST::Base(Base::Tuple(vec![k, v])), pair_span));
            }
        }
        flush_pairs(&mut acc, &mut pending_pairs, span);
        Ok(acc.unwrap())
    }

    fn is_record_field_entry(entry: &[Spanned<TokenTree>]) -> bool {
        let is_eq = entry.len() >= 3
            && matches!(entry[0].item, TokenTree::Iden(_) | TokenTree::Label(_))
            && matches!(&entry[1].item, TokenTree::Op(op) if op == "=");
        let is_pun = entry.len() == 1
            && matches!(
                &entry[0].item,
                TokenTree::Iden(s)
                    if s != "_"
                        && !matches!(s.as_str(), "then" | "else" | "and" | "or" | "with" | "do" | "end")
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
            e.len() >= 2 && matches!(&e[0].item, TokenTree::Op(op) if op == "..")
        };
        let is_open_dots = |e: &[Spanned<TokenTree>]| {
            e.len() == 1 && matches!(&e[0].item, TokenTree::Op(op) if op == "..")
        };

        // Functional update: `Name { ..base, field = val, punned }`
        if entries.len() >= 2
            && is_spread(entries[0])
            && entries[1..].iter().all(|e| Self::is_record_field_entry(e))
        {
            return true;
        }
        // Open destructuring pattern: `Name { field, .. }` or `Name { field = p, ..rest }`
        if let Some(last) = entries.last() {
            if (is_open_dots(last) || is_spread(last))
                && entries[..entries.len() - 1]
                    .iter()
                    .all(|e| Self::is_record_field_entry(e))
            {
                return true;
            }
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
        let mut entries: Vec<&[Spanned<TokenTree>]> = Vec::new();
        for line in lines {
            entries.extend(Self::split_top_level_commas(&line.item, false));
        }

        let is_spread = |e: &[Spanned<TokenTree>]| {
            e.len() >= 2 && matches!(&e[0].item, TokenTree::Op(op) if op == "..")
        };
        let is_open_dots = |e: &[Spanned<TokenTree>]| {
            e.len() == 1 && matches!(&e[0].item, TokenTree::Op(op) if op == "..")
        };

        let parse_field = |p: &mut Self,
                           entry: &[Spanned<TokenTree>]|
         -> Result<(String, Spanned<AST>), Syntax> {
            if entry.len() == 1 {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) => s.clone(),
                    _ => unreachable!(),
                };
                let sym = p.intern_symbol(&key);
                Ok((
                    key,
                    Spanned::new(AST::Base(Base::Symbol(sym)), entry[0].span.clone()),
                ))
            } else {
                let key = match &entry[0].item {
                    TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                    _ => unreachable!(),
                };
                let mut i = 0;
                let val = p.expr(&entry[2..], &mut i, Prec::None)?;
                if i < entry.len() - 2 {
                    return Err(Syntax::error(
                        "Unexpected trailing token inside record field entry",
                        &entry[2 + i].span,
                    ));
                }
                Ok((key, val))
            }
        };

        // Functional update: `Name { ..base, field = val, ... }`
        if entries.len() >= 2
            && is_spread(entries[0])
            && entries[1..].iter().all(|e| Self::is_record_field_entry(e))
        {
            let mut bi = 0;
            let base = self.expr(&entries[0][1..], &mut bi, Prec::None)?;
            if bi < entries[0].len() - 1 {
                return Err(Syntax::error(
                    "Unexpected trailing token after `..base` in record update",
                    &entries[0][1 + bi].span,
                ));
            }
            let mut fields = Vec::with_capacity(entries.len() - 1);
            for entry in &entries[1..] {
                fields.push(parse_field(self, entry)?);
            }
            return Ok(Spanned::new(
                AST::Base(Base::NominalRecordUpdate(rec_name, Box::new(base), fields)),
                span.clone(),
            ));
        }

        // Open destructuring pattern: `Name { field, .. }` or `Name { field, ..rest }`
        if let Some(last) = entries.last() {
            if is_open_dots(last) || is_spread(last) {
                let mut fields = Vec::with_capacity(entries.len() - 1);
                for entry in &entries[..entries.len() - 1] {
                    fields.push(parse_field(self, entry)?);
                }
                let rest = if is_spread(last) {
                    let mut ri = 0;
                    let r = self.expr(&last[1..], &mut ri, Prec::None)?;
                    if ri < last.len() - 1 {
                        return Err(Syntax::error(
                            "Unexpected trailing token after `..rest` in record pattern",
                            &last[1 + ri].span,
                        ));
                    }
                    Some(Box::new(r))
                } else {
                    None
                };
                return Ok(Spanned::new(
                    AST::Sugar(Sugar::NominalOpenRecord(rec_name, fields, rest)),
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

    fn parse_list(
        &mut self,
        trees: &[Spanned<TokenTree>],
        span: &Span,
    ) -> Result<Spanned<AST>, Syntax> {
        if trees.is_empty() {
            return Ok(Spanned::new(AST::Base(Base::List(vec![])), span.clone()));
        }

        if self.in_type_expr && !trees.is_empty() {
            if trees.len() == 1 {
                if let TokenTree::Op(op) = &trees[0].item {
                    if op == "&" || op == "|" {
                        return Ok(Spanned::new(
                            AST::Sugar(Sugar::TypeReduce(op == "&")),
                            span.clone(),
                        ));
                    }
                }
            }
            let mut idx = 0;
            let elem = self.expr(trees, &mut idx, Prec::None)?;
            if idx < trees.len() {
                return Err(Syntax::error(
                    "List type annotation must contain a single element type (e.g. `[Int]`)",
                    &trees[idx].span,
                ));
            }
            return Ok(Spanned::new(AST::Base(Base::List(vec![elem])), span.clone()));
        }

        let slices = Self::split_top_level_commas(trees, self.in_type_expr);

        let mut items = Vec::with_capacity(slices.len());
        for slice in slices {
            if let Some(first) = slice.first() {
                if matches!(&first.item, TokenTree::Op(op) if op == "..") {
                    if slice.len() < 2 {
                        return Err(Syntax::error(
                            "Expected a pattern after `..`",
                            &first.span,
                        ));
                    }
                    let inner = self.expr(&slice[1..], &mut 0, Prec::None)?;
                    let combined = Span::combine(&first.span, &inner.span);
                    items.push(Spanned::new(
                        AST::Sugar(Sugar::Spread(Box::new(inner))),
                        combined,
                    ));
                    continue;
                }
            }
            items.push(self.expr(slice, &mut 0, Prec::None)?);
        }

        Ok(Spanned::new(AST::Base(Base::List(items)), span.clone()))
    }

    // TODO: rename to `walk` or something?
    /// Entry point to parse a token tree into an AST
    pub(super) fn rule_prefix(&mut self, token_tree: &Spanned<TokenTree>) -> Result<Spanned<AST>, Syntax> {
        let result = match &token_tree.item {
            TokenTree::Lit(_) => self.literal(token_tree)?,
            TokenTree::Op(name) => {
                return Err(Syntax::error(
                    &format!("Unexpected operator `{}`", name),
                    &token_tree.span,
                ));
            }
            TokenTree::Label(_) => self.label(token_tree)?,
            TokenTree::Iden(_) => self.symbol(token_tree)?,
            TokenTree::Form(trees) => {
                if trees.is_empty() {
                    Spanned::new(AST::Base(Base::Lit(Lit::Unit)), token_tree.span.clone())
                } else {
                    let inner = self.expr(trees, &mut 0, Prec::None)?;
                    if matches!(inner.item, AST::Base(Base::Tuple(_))) {
                        Spanned::new(
                            AST::Sugar(Sugar::Group(Box::new(inner))),
                            token_tree.span.clone(),
                        )
                    } else {
                        inner
                    }
                }
            }
            TokenTree::Block(lines) => self.parse_block(lines, &token_tree.span)?,
            TokenTree::Brace(lines) => {
                if self.in_type_expr {
                    self.parse_type_record_brace(lines, &token_tree.span)?
                } else {
                    self.parse_map_literal(lines, &token_tree.span)?
                }
            }
            TokenTree::List(trees) => self.parse_list(trees, &token_tree.span)?,
        };
        Ok(result)
    }

    // TODO: replace hacky trees/trees_idx
    pub(super) fn expr(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {
        if *trees_idx >= trees.len() {
            let span = trees
                .last()
                .map(|t| t.span.clone())
                .unwrap_or_else(|| Span::point(&crate::common::source::Source::source(""), 0));
            return Err(Syntax::error("Expected an expression", &span));
        }
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded",
                    MAX_PARSE_DEPTH
                ),
                &trees[*trees_idx].span,
            ));
        }
        self.depth += 1;
        let res = self.expr_inner(trees, trees_idx, prec);
        self.depth -= 1;
        res
    }

    #[cold]
    #[inline(never)]
    fn prefix_keyword_error(iden: &str, span: &Span) -> Syntax {
        if iden == "then" || iden == "else" {
            Syntax::error(
                &format!("Unexpected `{}` without a matching `if`", iden),
                span,
            )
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
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        is_and: bool,
    ) -> Result<Spanned<AST>, Syntax> {
        let kw_str = if is_and { "and" } else { "or" };
        let rhs_prec = if is_and {
            Prec::And.left()
        } else {
            Prec::Or.left()
        };
        let mut operands = vec![left];
        let mut kw_spans = Vec::new();
        loop {
            let kw_span = trees[*trees_idx].span.clone();
            if self.depth + operands.len() >= MAX_PARSE_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Maximum expression nesting depth ({}) exceeded",
                        MAX_PARSE_DEPTH
                    ),
                    &kw_span,
                ));
            }
            *trees_idx += 1;
            if *trees_idx >= trees.len() {
                return Err(Syntax::error(
                    &format!("Expected an expression after `{}`", kw_str),
                    &kw_span,
                ));
            }
            kw_spans.push(kw_span);
            operands.push(self.expr(trees, trees_idx, rhs_prec)?);
            if *trees_idx >= trees.len()
                || !matches!(&trees[*trees_idx].item, TokenTree::Iden(s) if s == kw_str)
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
    fn parse_iden_prefix(
        &mut self,
        iden: &str,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        if self.in_type_expr && iden == "not" && *trees_idx + 1 < trees.len() {
            let not_span = trees[*trees_idx].span.clone();
            *trees_idx += 1;
            let operand = self.expr(trees, trees_idx, Prec::Call)?;
            let combined = Span::combine(&not_span, &operand.span);
            Ok(Spanned::new(
                AST::Sugar(Sugar::TypeNot(Box::new(operand))),
                combined,
            ))
        } else if iden == "opaque"
            && matches!(
                trees.get(*trees_idx + 1).map(|t| &t.item),
                Some(TokenTree::Iden(next)) if next == "type"
            )
        {
            self.parse_type_decl(trees, trees_idx, true)
        } else if iden == "opaque"
            && matches!(
                trees.get(*trees_idx + 1).map(|t| &t.item),
                Some(TokenTree::Iden(next)) if next == "record"
            )
        {
            self.parse_record_decl(trees, trees_idx, true)
        } else if !self.in_type_expr
            && Self::block_phaser_keyword(&trees[*trees_idx..]).is_some()
        {
            Err(Syntax::error(
                &format!(
                    "Block phaser `{}` must appear at the top of an enclosing `do ... end` block",
                    iden
                ),
                &trees[*trees_idx].span,
            ))
        } else if iden == "then"
            || iden == "else"
            || (!self.in_type_expr && (iden == "and" || iden == "or"))
        {
            Err(Self::prefix_keyword_error(iden, &trees[*trees_idx].span))
        } else if iden == "record"
            && matches!(trees.get(*trees_idx + 1).map(|t| &t.item), Some(TokenTree::Label(_)))
        {
            self.parse_record_decl(trees, trees_idx, false)
        } else if iden == "grammar"
            && (matches!(trees.get(*trees_idx + 1).map(|t| &t.item), Some(TokenTree::Block(_)))
                || (matches!(
                    trees.get(*trees_idx + 1).map(|t| &t.item),
                    Some(TokenTree::Label(_) | TokenTree::Iden(_))
                ) && matches!(
                    trees.get(*trees_idx + 2).map(|t| &t.item),
                    Some(TokenTree::Block(_))
                )))
        {
            self.parse_grammar(trees, trees_idx)
        } else {
            match ResIden::try_new(iden) {
                Some(ResIden::Type) => self.parse_type_decl(trees, trees_idx, false),
                Some(ResIden::Trait) => self.parse_trait(trees, trees_idx),
                Some(ResIden::Impl) => self.parse_impl(trees, trees_idx),
                Some(ResIden::Effect) => self.parse_effect(trees, trees_idx),
                Some(ResIden::Handle) => self.parse_handle(trees, trees_idx),
                Some(ResIden::Handler) => self.parse_handler(trees, trees_idx),
                Some(ResIden::Raise) => self.parse_raise(trees, trees_idx, false),
                Some(ResIden::Warn) => self.parse_raise(trees, trees_idx, true),
                Some(ResIden::Restart) => self.parse_restart(trees, trees_idx),
                Some(ResIden::Defer) => self.parse_defer(trees, trees_idx),
                Some(ResIden::Mut) => self.parse_mut(trees, trees_idx),
                Some(ResIden::If) => self.parse_if(trees, trees_idx),
                Some(ResIden::Match) => self.parse_match(trees, trees_idx),
                Some(ResIden::Mod) => self.parse_mod(trees, trees_idx),
                Some(ResIden::Use) => self.parse_use(trees, trees_idx),
                Some(ResIden::Macro) => Err(Syntax::error(
                    "Unexpected `macro` keyword; declare macros at statement level as `macro name = args -> body`",
                    &trees[*trees_idx].span,
                )),
                _ => {
                    let prefix = self.rule_prefix(&trees[*trees_idx])?;
                    *trees_idx += 1;
                    Ok(prefix)
                }
            }
        }
    }

    pub(super) fn expr_inner(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        prec: Prec,
    ) -> Result<Spanned<AST>, Syntax> {

        let mut left = if let TokenTree::Op(name) = &trees[*trees_idx].item {
            if !self.in_type_expr && name == "->" {
                // Promoted zero-argument thunk shorthand: `-> expr` or `-> do ... end`
                let arrow_span = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                let body = self.expr(trees, trees_idx, Prec::Or)?;
                let full_span = Span::combine(&arrow_span, &body.span);
                let unit_pat = Spanned::new(Pattern::Lit(Lit::Unit), arrow_span);
                Spanned::new(AST::Lambda(Lambda::new(unit_pat, body)), full_span)
            } else if let ResOp::Sub = Parser::to_op(name, &trees[*trees_idx].span)? {
                let op_span = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                let neg_prec = if self.in_type_expr {
                    Prec::Field
                } else {
                    Prec::Pow
                };
                let operand = self.expr(trees, trees_idx, neg_prec)?;
                let span = Span::combine(&op_span, &operand.span);
                Spanned::new(AST::Base(Base::unary_op(UnaryOp::Neg, operand)), span)
            } else if !self.in_type_expr && name == "." {
                self.parse_field_section(trees, trees_idx)?
            } else {
                return Err(Syntax::error(
                    &format!("Unexpected operator `{}`", name),
                    &trees[*trees_idx].span,
                ));
            }
        } else if let TokenTree::Iden(iden) = &trees[*trees_idx].item {
            self.parse_iden_prefix(iden, trees, trees_idx)?
        } else if !self.in_type_expr
            && matches!(trees[*trees_idx].item, TokenTree::Label(_))
            && matches!(
                trees.get(*trees_idx + 1).map(|t| &t.item),
                Some(TokenTree::Brace(lines)) if Self::is_nominal_record_brace(lines)
            )
        {
            let rec_name = match &trees[*trees_idx].item {
                TokenTree::Label(n) => n.clone(),
                _ => unreachable!(),
            };
            let label_span = trees[*trees_idx].span.clone();
            let brace_tok = &trees[*trees_idx + 1];
            let full_span = Span::combine(&label_span, &brace_tok.span);
            let lines = match &brace_tok.item {
                TokenTree::Brace(lines) => lines,
                _ => unreachable!(),
            };
            *trees_idx += 2;
            self.parse_nominal_record(rec_name, lines, &full_span)?
        } else {
            let prefix = self.rule_prefix(&trees[*trees_idx])?;
            *trees_idx += 1;
            prefix
        };

        while *trees_idx < trees.len() {
            if matches!(&trees[*trees_idx].item, TokenTree::Iden(kw) if kw == "then" || kw == "else")
            {
                break;
            }
            if self.prec(&trees[*trees_idx])? < prec {
                break;
            }
            left = self.rule_infix(left, trees, trees_idx)?;
        }

        Ok(left)
    }

    /// Looks at the current token and parses an infix
    /// expression like an operator. Because an operator
    /// can be used to split an expression across multiple
    /// lines, this function ignores separator tokens
    /// around the operator.
    fn rule_infix(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        use ResOp::*;
        let tree: &Spanned<TokenTree> = &trees[*trees_idx];
        match &tree.item {
            TokenTree::Op(name) if self.in_type_expr && name == "|" => {
                *trees_idx += 1;
                let right = self.expr(trees, trees_idx, Prec::Union.left())?;
                let combined = Span::combine(&left.span, &right.span);
                Ok(Spanned::new(
                    AST::Sugar(Sugar::TypeUnion(Box::new(left), Box::new(right))),
                    combined,
                ))
            }
            TokenTree::Op(name) if self.in_type_expr && name == "&" => {
                *trees_idx += 1;
                let right = self.expr(trees, trees_idx, Prec::Inter.left())?;
                let combined = Span::combine(&left.span, &right.span);
                Ok(Spanned::new(
                    AST::Sugar(Sugar::TypeIntersection(Box::new(left), Box::new(right))),
                    combined,
                ))
            }
            TokenTree::Op(name) if self.in_type_expr && name == "=>" => {
                *trees_idx += 1;
                let right = self.expr(trees, trees_idx, Prec::Compose)?;
                let combined = Span::combine(&left.span, &right.span);
                Ok(Spanned::new(
                    AST::Sugar(Sugar::TypeConstrained(Box::new(left), Box::new(right))),
                    combined,
                ))
            }
            TokenTree::Op(name) => match Parser::to_op(name, &tree.span)? {
                // Pattern-based
                Assign => self.assign(left, trees, trees_idx),
                MutAssign => self.mut_assign(left, trees, trees_idx),
                Lambda => self.lambda(left, trees, trees_idx),

                // Simple binops
                Compose => self.binop(left, trees, trees_idx, true, Compose, |l, r| {
                    AST::Sugar(Sugar::comp(l, r))
                }),
                Is => {
                    let prev = self.in_type_expr;
                    let has_assign_ahead = !prev
                        && trees[*trees_idx + 1..]
                            .iter()
                            .any(|t| matches!(&t.item, TokenTree::Op(op) if op == "="));
                    self.in_type_expr = true;
                    let res = if prev || has_assign_ahead {
                        // Top-level binding annotation (`raw: Port -> Int = ...`,
                        // `make: Int -> Port can Condition = ...`) or record type
                        // field (`{ f: Int -> Int, g: Bool }`): allow `=>`, `->`,
                        // `can`, `|`, `&` directly without mandatory outer parens.
                        *trees_idx += 1;
                        if *trees_idx >= trees.len() {
                            Err(Syntax::error(
                                "Expected a type expression after `::`",
                                &tree.span,
                            ))
                        } else {
                            let right = self.expr(trees, trees_idx, Prec::Pair.left());
                            right.map(|r| {
                                let combined = Span::combine(&left.span, &r.span);
                                Spanned::new(AST::Sugar(Sugar::is(left, r)), combined)
                            })
                        }
                    } else {
                        self.binop(left, trees, trees_idx, true, Is, |l, r| {
                            AST::Sugar(Sugar::is(l, r))
                        })
                    };
                    self.in_type_expr = prev;
                    res
                }
                At => self.binop(left, trees, trees_idx, false, At, |l, r| {
                    AST::Sugar(Sugar::At(Box::new(l), Box::new(r)))
                }),
                Field if !self.in_type_expr && is_prefix_dot(&tree.span) => {
                    self.call(left, trees, trees_idx)
                }
                Field => {
                    let dot_span = tree.span.clone();
                    *trees_idx += 1;
                    if *trees_idx >= trees.len() {
                        return Err(Syntax::error("Expected a field name after `.`", &dot_span));
                    }
                    let field_tok = &trees[*trees_idx];
                    let field_name = match &field_tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                        other => {
                            return Err(Syntax::error(
                                &format!("Expected a field identifier after `.`, found {}", other),
                                &field_tok.span,
                            ))
                        }
                    };
                    let span = Span::combine(&left.span, &field_tok.span);
                    *trees_idx += 1;
                    Ok(Spanned::new(
                        AST::Base(Base::field(left, field_name)),
                        span,
                    ))
                }

                // Tuples
                Pair => {
                    // no expressions left to build
                    // handle the trailing comma
                    if trees.len() == *trees_idx + 1 {
                        *trees_idx += 1;
                        return Ok(left);
                    }

                    self.binop(left, trees, trees_idx, true, Pair, |l, r| {
                        let mut tuple = match l.item {
                            AST::Base(Base::Tuple(t)) => t,
                            _ => vec![l],
                        };
                        tuple.push(r);
                        AST::Base(Base::Tuple(tuple))
                    })
                }

                // Builtins
                Add => self.binop(left, trees, trees_idx, true, Add, |l, r| {
                    AST::Base(Base::binop(BinOp::Add, l, r))
                }),
                Sub => self.binop(left, trees, trees_idx, true, Sub, |l, r| {
                    AST::Base(Base::binop(BinOp::Sub, l, r))
                }),
                Mul => self.binop(left, trees, trees_idx, true, Mul, |l, r| {
                    AST::Base(Base::binop(BinOp::Mul, l, r))
                }),
                Div if self.in_type_expr => self.parse_type_effect_row(left, trees, trees_idx),
                Div => self.binop(left, trees, trees_idx, true, Div, |l, r| {
                    AST::Base(Base::binop(BinOp::Div, l, r))
                }),
                Rem => self.binop(left, trees, trees_idx, true, Rem, |l, r| {
                    AST::Base(Base::binop(BinOp::Rem, l, r))
                }),
                Pow => self.binop(left, trees, trees_idx, false, Pow, |l, r| {
                    AST::Base(Base::binop(BinOp::Pow, l, r))
                }),
                Equal => self.binop(left, trees, trees_idx, true, Equal, |l, r| {
                    AST::Base(Base::binop(BinOp::Equal, l, r))
                }),
                NotEqual => self.binop(left, trees, trees_idx, true, NotEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::NotEqual, l, r))
                }),
                Less => self.binop(left, trees, trees_idx, true, Less, |l, r| {
                    AST::Base(Base::binop(BinOp::Less, l, r))
                }),
                Greater => self.binop(left, trees, trees_idx, true, Greater, |l, r| {
                    AST::Base(Base::binop(BinOp::Greater, l, r))
                }),
                LessEqual => self.binop(left, trees, trees_idx, true, LessEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::LessEqual, l, r))
                }),
                GreaterEqual => self.binop(left, trees, trees_idx, true, GreaterEqual, |l, r| {
                    AST::Base(Base::binop(BinOp::GreaterEqual, l, r))
                }),
            },

            TokenTree::Iden(name) if self.in_type_expr && name == "can" => {
                self.parse_can_effect_row(left, trees, trees_idx)
            }

            TokenTree::Iden(name) if !self.in_type_expr && (name == "and" || name == "or") => {
                let is_and = name == "and";
                self.parse_short_circuit_logic(left, trees, trees_idx, is_and)
            }

            _ => self.call(left, trees, trees_idx),
        }
    }

    /// Parses a surface effect-row annotation following `/` inside type position:
    /// - `/ {}` or `/ <>` (closed pure effect row)
    /// - `/ <Ask>`, `/ <Ask, Write>` (exact closed effect row)
    /// - `/ <Ask | e>`, `/ <Ask, Write | e>`, `/ <e>`, `/ e` (open named row var)
    /// - `/ <Ask | ..>`, `/ <..>` (open anonymous row)
    /// - `/ Condition`, `/ (Ask, Write)` (exact closed shorthand)
    fn parse_type_effect_row(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let div_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected an effect row after `/` (e.g. `{}`, `<Ask>`, `<Ask | e>`, or `e`)",
                &div_span,
            ));
        }

        let start_span = trees[*trees_idx].span.clone();
        let (row, end_span) = match &trees[*trees_idx].item {
            TokenTree::Brace(lines) if lines.is_empty() => {
                let sp = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                (
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                )
            }
            TokenTree::Op(op) if op == "<>" => {
                let sp = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                (
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                )
            }
            TokenTree::Op(op) if op == "<" => {
                *trees_idx += 1;
                let mut tags = Vec::new();
                let mut tail = TypeEffectTail::Closed;
                let mut closed = false;
                let mut close_span = start_span.clone();

                while *trees_idx < trees.len() {
                    match &trees[*trees_idx].item {
                        TokenTree::Op(op) if op == ">" => {
                            close_span = trees[*trees_idx].span.clone();
                            *trees_idx += 1;
                            closed = true;
                            break;
                        }
                        TokenTree::Op(op) if op == ".." => {
                            return Err(Syntax::error(
                                "Anonymous `..` is not permitted in effect rows; use a closed row (`can Ask`, which subtypes covariantly) or a named effect variable (`can e` or `can (Ask, ..e)`)",
                                &trees[*trees_idx].span,
                            ));
                        }
                        TokenTree::Op(op) if op == "|" => {
                            *trees_idx += 1;
                            if *trees_idx >= trees.len() {
                                return Err(Syntax::error(
                                    "Expected a named effect row variable (e.g. `e`) after `|` in effect row",
                                    &trees[*trees_idx - 1].span,
                                ));
                            }
                            match &trees[*trees_idx].item {
                                TokenTree::Iden(var) if var == "_" => {
                                    return Err(Syntax::error(
                                        "Anonymous `_` is not permitted in effect rows; name the effect variable explicitly (e.g. `can e` or `can (Ask, ..e)`)",
                                        &trees[*trees_idx].span,
                                    ));
                                }
                                TokenTree::Iden(var) => {
                                    let sym = self.intern_symbol(var);
                                    tail = TypeEffectTail::OpenVar(sym);
                                    *trees_idx += 1;
                                }
                                TokenTree::Op(op) if op == ".." => {
                                    return Err(Syntax::error(
                                        "Anonymous `..` is not permitted in effect rows; use a closed row (`can Ask`, which subtypes covariantly) or a named effect variable (`can e` or `can (Ask, ..e)`)",
                                        &trees[*trees_idx].span,
                                    ));
                                }
                                other => {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Expected a named lowercase effect row variable after `|`, found {}",
                                            other
                                        ),
                                        &trees[*trees_idx].span,
                                    ))
                                }
                            }
                            if *trees_idx < trees.len()
                                && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ">")
                            {
                                close_span = trees[*trees_idx].span.clone();
                                *trees_idx += 1;
                                closed = true;
                                break;
                            }
                            return Err(Syntax::error(
                                "Expected `>` to close effect row after tail variable",
                                &trees[trees_idx.saturating_sub(1)].span,
                            ));
                        }
                        TokenTree::Iden(kw) if kw == "raise" || kw == "warn" => {
                            let kw = kw.clone();
                            let kw_span = trees[*trees_idx].span.clone();
                            *trees_idx += 1;
                            match trees.get(*trees_idx).map(|t| &t.item) {
                                Some(TokenTree::Label(label)) => {
                                    tags.push(format!("{} {}", kw, label));
                                    *trees_idx += 1;
                                    if *trees_idx < trees.len()
                                        && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ",")
                                    {
                                        *trees_idx += 1;
                                    }
                                }
                                other => {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Expected a capitalized label after `{}` in effect row (e.g. `<{} Invalid-Port>`), found {}",
                                            kw,
                                            kw,
                                            other.map(|t| t.to_string()).unwrap_or_else(|| "end of row".to_string())
                                        ),
                                        &kw_span,
                                    ))
                                }
                            }
                        }
                        TokenTree::Iden(var) if tags.is_empty() => {
                            if var == "_" {
                                return Err(Syntax::error(
                                    "Anonymous `_` is not permitted in effect rows; name the effect variable explicitly (e.g. `can e` or `can (Ask, ..e)`)",
                                    &trees[*trees_idx].span,
                                ));
                            }
                            let sym = self.intern_symbol(var);
                            tail = TypeEffectTail::OpenVar(sym);
                            *trees_idx += 1;
                            if *trees_idx < trees.len()
                                && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ">")
                            {
                                close_span = trees[*trees_idx].span.clone();
                                *trees_idx += 1;
                                closed = true;
                                break;
                            }
                            return Err(Syntax::error(
                                "Expected `>` after row variable in effect row (or capitalize effect names like `<Ask>`)",
                                &trees[trees_idx.saturating_sub(1)].span,
                            ));
                        }
                        TokenTree::Label(name) => {
                            tags.push(name.clone());
                            *trees_idx += 1;
                            if *trees_idx < trees.len()
                                && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ",")
                            {
                                *trees_idx += 1;
                            }
                        }
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected a capitalized effect name, `|`, or `>` inside `<...>` effect row, found {}",
                                    other
                                ),
                                &trees[*trees_idx].span,
                            ))
                        }
                    }
                }

                if !closed {
                    return Err(Syntax::error(
                        "Unclosed `<...>` effect row annotation (missing `>`)",
                        &start_span,
                    ));
                }
                (TypeEffectRow { tags, tail }, close_span)
            }
            TokenTree::Label(name) => {
                let sp = trees[*trees_idx].span.clone();
                let name = name.clone();
                *trees_idx += 1;
                (
                    TypeEffectRow {
                        tags: vec![name],
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                )
            }
            TokenTree::Iden(kw)
                if (kw == "raise" || kw == "warn")
                    && matches!(
                        trees.get(*trees_idx + 1).map(|t| &t.item),
                        Some(TokenTree::Label(_))
                    ) =>
            {
                let kw = kw.clone();
                let label_tok = &trees[*trees_idx + 1];
                let label = match &label_tok.item {
                    TokenTree::Label(l) => l.clone(),
                    _ => unreachable!(),
                };
                let sp = Span::combine(&trees[*trees_idx].span, &label_tok.span);
                *trees_idx += 2;
                (
                    TypeEffectRow {
                        tags: vec![format!("{} {}", kw, label)],
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                )
            }
            TokenTree::Iden(var) => {
                let sp = trees[*trees_idx].span.clone();
                if var == "_" {
                    return Err(Syntax::error(
                        "Anonymous `_` is not permitted in effect rows; name the effect variable explicitly (e.g. `can e` or `can (Ask, ..e)`)",
                        &sp,
                    ));
                }
                let sym = self.intern_symbol(var);
                *trees_idx += 1;
                (
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::OpenVar(sym),
                    },
                    sp,
                )
            }
            TokenTree::Form(_) => {
                let right = self.expr(trees, trees_idx, Prec::MulDiv.left())?;
                let sp = right.span.clone();
                let combined = Span::combine(&left.span, &sp);
                return Ok(Spanned::new(
                    AST::Base(Base::binop(BinOp::Div, left, right)),
                    combined,
                ));
            }
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected an effect row (`{{}}`, `<>`, `<Ask>`, `<Ask | e>`, `Condition`, or `e`) after `/`, found {}",
                        other
                    ),
                    &trees[*trees_idx].span,
                ))
            }
        };

        let eff_span = Span::combine(&start_span, &end_span);
        let combined = Span::combine(&left.span, &eff_span);
        let eff_ast = Spanned::new(AST::Sugar(Sugar::EffectRow(row)), eff_span);
        Ok(Spanned::new(
            AST::Base(Base::binop(BinOp::Div, left, eff_ast)),
            combined,
        ))
    }

    /// Parses a Design 3 effect clause following `can` in type position:
    /// - `can Condition` / `can Ask-Config` / `can Net-IO`
    /// - `can raise Invalid-Port` / `can raise (Invalid-Port, Empty-Input)`
    /// - `can warn Slow-Lookup` / `can warn (A, B)`
    /// - `can e` / `can ..` / `can ..e`
    /// - `can ()` / `can {}` (explicit pure)
    /// - `can (Ask-Config, raise Invalid-Port, ..e)`
    fn parse_can_effect_row(
        &mut self,
        left: Spanned<AST>,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let can_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        let (row, eff_span) = self.parse_can_effect_spec(trees, trees_idx, &can_span, true)?;
        let combined = Span::combine(&left.span, &eff_span);
        let eff_ast = Spanned::new(AST::Sugar(Sugar::EffectRow(row)), eff_span);
        Ok(Spanned::new(
            AST::Base(Base::binop(BinOp::Div, left, eff_ast)),
            combined,
        ))
    }

    /// Shared parser for Design 3 effect specifications used by both `can <spec>`
    /// and structural effect aliases `effect Net-IO = <spec>`.
    pub(super) fn parse_can_effect_spec(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
        intro_span: &Span,
        allow_open: bool,
    ) -> Result<(TypeEffectRow, Span), Syntax> {
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected an effect specification (e.g. `Condition`, `raise Invalid-Port`, `(Ask-Config, ..e)`, or `e`)",
                intro_span,
            ));
        }

        let start_span = trees[*trees_idx].span.clone();
        match &trees[*trees_idx].item {
            TokenTree::Lit(Lit::Unit) => {
                let sp = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                Ok((
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                ))
            }
            TokenTree::Brace(lines) if lines.is_empty() => {
                let sp = trees[*trees_idx].span.clone();
                *trees_idx += 1;
                Ok((
                    TypeEffectRow {
                        tags: Vec::new(),
                        tail: TypeEffectTail::Closed,
                    },
                    sp,
                ))
            }
            TokenTree::Op(op) if op == ".." => {
                if !allow_open {
                    return Err(Syntax::error(
                        "Effect alias cannot contain an open `..` tail; list concrete effects instead",
                        &trees[*trees_idx].span,
                    ));
                }
                *trees_idx += 1;
                if let Some(TokenTree::Iden(var)) = trees.get(*trees_idx).map(|t| &t.item) {
                    let var_span = trees[*trees_idx].span.clone();
                    if var == "_" {
                        return Err(Syntax::error(
                            "Anonymous `_` is not permitted in `can` effect rows; use a named effect variable (e.g. `can e` or `can (Io, ..e)`)",
                            &var_span,
                        ));
                    }
                    let sym = self.intern_symbol(var);
                    *trees_idx += 1;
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
                *trees_idx += 1;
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
                let end_span = self.parse_raise_or_warn_tags(&kw, trees, trees_idx, &mut tags)?;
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
                let sym = self.intern_symbol(var);
                *trees_idx += 1;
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
                *trees_idx += 1;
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
                        TokenTree::Op(op) if op == ".." => {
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
                                let sym = self.intern_symbol(var);
                                tail = TypeEffectTail::OpenVar(sym);
                                i += 1;
                            } else {
                                return Err(Syntax::error(
                                    "Anonymous `..` is not permitted in `can` effect rows; use a closed row (`can Io`, which subtypes covariantly) or a named effect variable (`can e` or `can (Io, ..e)`)",
                                    &dots_span,
                                ));
                            }
                        }
                        TokenTree::Op(op) if op == "|" => {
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
                                    let sym = self.intern_symbol(var);
                                    tail = TypeEffectTail::OpenVar(sym);
                                    i += 1;
                                }
                                Some(TokenTree::Op(op)) if op == ".." => {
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
                            let _ = self.parse_raise_or_warn_tags(&kw, items, &mut i, &mut tags)?;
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
                            let sym = self.intern_symbol(var);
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
                        if matches!(&items[i].item, TokenTree::Op(op) if op == ",") {
                            i += 1;
                        } else if !matches!(&items[i].item, TokenTree::Op(op) if op == "|") {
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
        trees: &[Spanned<TokenTree>],
        idx: &mut usize,
        tags: &mut Vec<String>,
    ) -> Result<Span, Syntax> {
        let kw_span = trees[*idx].span.clone();
        *idx += 1;
        match trees.get(*idx) {
            Some(tok) => match &tok.item {
                TokenTree::Label(label) => {
                    tags.push(format!("{} {}", kw, label));
                    let sp = tok.span.clone();
                    *idx += 1;
                    Ok(sp)
                }
                TokenTree::Form(inner) if !inner.is_empty() => {
                    let sp = tok.span.clone();
                    *idx += 1;
                    let mut j = 0usize;
                    while j < inner.len() {
                        match &inner[j].item {
                            TokenTree::Label(label) => {
                                tags.push(format!("{} {}", kw, label));
                                j += 1;
                            }
                            other => {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected a capitalized label inside `{} (...)`, found {}",
                                        kw, other
                                    ),
                                    &inner[j].span,
                                ))
                            }
                        }
                        if j < inner.len() {
                            if matches!(&inner[j].item, TokenTree::Op(op) if op == ",") {
                                j += 1;
                            } else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Expected `,` between labels inside `{} (...)`, found {}",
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
                        "Expected a capitalized label or `(Label1, Label2)` after `{}`, found {}",
                        kw, other
                    ),
                    &tok.span,
                )),
            },
            None => Err(Syntax::error(
                &format!(
                    "Expected a capitalized label after `{}` (e.g. `{} Invalid-Port`)",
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
        ResOp::try_new(name)
            .ok_or_else(|| Syntax::error(&format!("Invalid operator `{}`", name), span))
    }

    fn op_prec(op: ResOp) -> Prec {
        match op {
            ResOp::Assign | ResOp::MutAssign => Prec::Assign,
            ResOp::Lambda => Prec::Lambda,
            ResOp::Pair => Prec::Pair,
            ResOp::Field => Prec::Field,
            ResOp::Compose => Prec::Compose,
            ResOp::Is => Prec::Is,
            ResOp::At => Prec::At,

            ResOp::Add | ResOp::Sub => Prec::AddSub,
            ResOp::Mul | ResOp::Div | ResOp::Rem => Prec::MulDiv,

            ResOp::Equal
            | ResOp::NotEqual
            | ResOp::Less
            | ResOp::Greater
            | ResOp::LessEqual
            | ResOp::GreaterEqual => Prec::Logic,
            ResOp::Pow => Prec::Pow,
        }
    }

    /// Returns the precedence of the current non-sep token
    /// being parsed.
    fn prec(&mut self, tree: &Spanned<TokenTree>) -> Result<Prec, Syntax> {
        let result = match &tree.item {
            // Infix keyword operators (`and`, `or`, type-mode `can`)
            TokenTree::Iden(name) if self.in_type_expr && name == "can" => Prec::MulDiv,
            TokenTree::Iden(name) if !self.in_type_expr && name == "or" => Prec::Or,
            TokenTree::Iden(name) if !self.in_type_expr && name == "and" => Prec::And,

            // Prefix
            TokenTree::Label(_)
            | TokenTree::Iden(_)
            | TokenTree::Lit(_)
            | TokenTree::Block(_)
            | TokenTree::Brace(_)
            | TokenTree::List(_)
            | TokenTree::Form(_) => Prec::Call,

            // Infix ops
            TokenTree::Op(name) if self.in_type_expr && name == "|" => Prec::Union,
            TokenTree::Op(name) if self.in_type_expr && name == "&" => Prec::Inter,
            TokenTree::Op(name) if self.in_type_expr && name == "=>" => Prec::Compose,
            TokenTree::Op(name) if !self.in_type_expr && name == "." && is_prefix_dot(&tree.span) => {
                Prec::Call
            }
            TokenTree::Op(name) => Parser::op_prec(Parser::to_op(name, &tree.span)?),
        };

        Ok(result)
    }

    /// Parses a prefix field-accessor section `.field` (or chained `.a.b.c`),
    /// lowering cleanly to `__rec -> __rec.field` (or `__rec -> __rec.a.b.c`).
    fn parse_field_section(
        &mut self,
        trees: &[Spanned<TokenTree>],
        trees_idx: &mut usize,
    ) -> Result<Spanned<AST>, Syntax> {
        let start_span = trees[*trees_idx].span.clone();
        *trees_idx += 1;
        if *trees_idx >= trees.len() {
            return Err(Syntax::error(
                "Expected a field identifier after `.` (e.g. `.host` or `.db.port`)",
                &start_span,
            ));
        }
        let first_tok = &trees[*trees_idx];
        let first_field = match &first_tok.item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a field identifier after `.`, found {}",
                        other
                    ),
                    &first_tok.span,
                ))
            }
        };
        let mut end_span = first_tok.span.clone();
        *trees_idx += 1;

        let param_sym = self.intern_symbol("__field_sec");
        let mut body = Spanned::new(
            AST::Base(Base::field(
                Spanned::new(AST::Base(Base::Symbol(param_sym)), start_span.clone()),
                first_field,
            )),
            Span::combine(&start_span, &end_span),
        );

        // Chain immediately adjacent `.sub` projections inside the same section (`.db.port`).
        while *trees_idx + 1 < trees.len()
            && matches!(&trees[*trees_idx].item, TokenTree::Op(op) if op == ".")
            && !is_prefix_dot(&trees[*trees_idx].span)
        {
            *trees_idx += 1; // consume `.`
            let seg_tok = &trees[*trees_idx];
            let seg_name = match &seg_tok.item {
                TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
                other => {
                    return Err(Syntax::error(
                        &format!("Expected a field identifier after `.`, found {}", other),
                        &seg_tok.span,
                    ))
                }
            };
            end_span = seg_tok.span.clone();
            *trees_idx += 1;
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

/// Returns `true` when a `.` operator token begins a prefix field-accessor
/// section (preceded by start-of-source, whitespace, or an opening delimiter/comma)
/// rather than postfix field projection (`rec.field`, `(f x).field`, `$rec.field`).
fn is_prefix_dot(dot_span: &Span) -> bool {
    if dot_span.len() == 0 || dot_span.macro_origin().is_some() {
        return false;
    }
    let start = dot_span.start();
    if start == 0 {
        return true;
    }
    let bytes = dot_span.source().contents.as_bytes();
    match bytes.get(start - 1) {
        None => true,
        Some(b) => b.is_ascii_whitespace() || matches!(b, b'(' | b'[' | b'{' | b',' | b';'),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        common::source::Source,
        compiler::{lex::Lexer, read::Reader},
    };

    fn test_source(source: &str) {
        let tokens = Lexer::lex(Source::source(source)).unwrap();
        let token_tree = Reader::read(tokens).unwrap();
        let result = Parser::parse(token_tree);
        dbg!(&result);
        if let Err(e) = result {
            eprintln!("{}", e);
            panic!();
        }
        // let (_ast, _symbols) = result.unwrap();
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
        test_source("((),)")
    }

    // TODO: once effects are in place
    // #[test]
    // fn negation() {
    //     test_source("- 1")
    // }
}
