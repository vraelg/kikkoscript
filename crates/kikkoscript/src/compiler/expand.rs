//! Compile-time hygienic token-tree macro expansion (`Expander`).
//!
//! `Expander` runs directly between [`Reader`](crate::compiler::Reader) and
//! [`Parser`](crate::compiler::Parser):
//!
//! ```text
//! Source -> Lexer -> Reader -> Expander -> Parser -> Desugarer -> Hoister -> Compiler
//! ```
//!
//! ## Macro Model
//! A KikkoScript macro is a pure KikkoScript function declared with:
//!
//! ```kikkoscript
//! macro do_twice = [expr] -> Block [expr, expr]
//! ```
//!
//! At compile time:
//! 1. Each argument token tree is encoded as a structural record
//!    `{ item: <TokenTree>, span: <Int> }` matching `std/mod.kk`, where
//!    `<TokenTree>` is one of the nominal labels `Block`, `List`, `Form`,
//!    `Iden`, `Label`, `Op`, or `Lit`.
//! 2. The macro function is invoked in a fresh, pure [`Fiber`] (macros cannot
//!    perform runtime I/O effects).
//! 3. The returned `Data` is decoded back into a [`Spanned<TokenTree>`]. Both
//!    bare `TokenTree` labels and `{ item, span }` / `Spanned { item, span }`
//!    records are accepted; `Ok tree` unwraps cleanly, and `Err msg` raises a
//!    compile-time [`Syntax`] error at the macro call site.
//!
//! ## Automatic Hygiene
//! Caller-supplied tokens carry a valid caller `span` handle into the
//! invocation's span table (`is_macro_origin = false`), whereas tokens freshly
//! synthesized by the macro have `is_macro_origin = true`. Before splicing the
//! expanded tree back into the program, `Expander` alpha-renames every
//! macro-origin binder (assignments, lambda parameters, `match` arm bindings)
//! to `<name>#m<id>`, a name that cannot be lexed from user source code. This
//! guarantees that macro temporaries (such as `tmp` in `swap tmp y`) never
//! collide with caller bindings while caller-supplied identifiers (such as
//! `name` in a defining macro `defconst answer 42`) bind intentionally in the
//! caller's scope.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::{
    common::{closure::Closure, data::Data, lit::Lit, span::Span, Spanned},
    compiler::{compile_token_tree, Syntax},
    construct::token::{ResIden, TokenTree, TokenTrees},
    vm::fiber::Fiber,
};

/// Upper bound on nested / recursive macro expansions to prevent runaway
/// compile-time recursion.
const MAX_EXPANSION_DEPTH: usize = 64;

/// Intermediate expanded token tree carrying provenance (`is_macro_origin`) on
/// every identifier so hygiene can distinguish caller-supplied identifiers from
/// macro-synthesized temporaries even when both share the same spelling.
#[derive(Debug, Clone)]
enum RawKind {
    Block(Vec<Spanned<Vec<RawTree>>>),
    List(Vec<RawTree>),
    Form(Vec<RawTree>),
    Iden { name: String, is_macro_origin: bool },
    Label(String),
    Op(String),
    Lit(Lit),
}

#[derive(Debug, Clone)]
struct RawTree {
    kind: RawKind,
    span: Span,
}

pub struct Expander {
    /// Stack of lexically scoped macro definitions (`macro name = fn`).
    scopes: Vec<HashMap<String, Closure>>,
    /// Monotonic counter tagging each macro expansion for hygienic renaming.
    next_expansion_id: usize,
}

impl Expander {
    /// Expands all `macro` definitions and invocations in `token_tree`.
    pub fn expand(token_tree: Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
        let mut expander = Expander {
            scopes: vec![HashMap::new()],
            next_expansion_id: 1,
        };
        expander.walk(token_tree, 0)
    }

    fn lookup(&self, name: &str) -> Option<Closure> {
        for scope in self.scopes.iter().rev() {
            if let Some(closure) = scope.get(name) {
                return Some(closure.clone());
            }
        }
        None
    }

    fn define(&mut self, name: String, closure: Closure) {
        self.scopes
            .last_mut()
            .expect("expander always has at least one macro scope")
            .insert(name, closure);
    }

    fn walk(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        let Spanned { item, span } = token_tree;

        match item {
            TokenTree::Block(lines) => {
                self.scopes.push(HashMap::new());
                let result = self.expand_block(lines, span, depth);
                self.scopes.pop();
                result
            }
            TokenTree::Form(form) => self.expand_form(form, span, depth),
            TokenTree::List(trees) => {
                let mut out = Vec::with_capacity(trees.len());
                for tree in trees {
                    out.push(self.walk(tree, depth)?);
                }
                Ok(Spanned::new(TokenTree::List(out), span))
            }
            leaf @ (TokenTree::Iden(_)
            | TokenTree::Label(_)
            | TokenTree::Op(_)
            | TokenTree::Lit(_)) => Ok(Spanned::new(leaf, span)),
        }
    }

    fn expand_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        let mut out_lines = Vec::with_capacity(lines.len());

        for line in lines {
            let Spanned {
                item: tokens,
                span: line_span,
            } = line;

            if tokens.is_empty() {
                continue;
            }

            // `macro <name> = <fn_expr>`
            if matches!(&tokens[0].item, TokenTree::Iden(s) if s == "macro") {
                self.register_macro(tokens, &line_span, depth)?;
                continue;
            }

            // Line-head macro invocation: `swap a b`, `do_twice { ... }`, `defconst x 42`
            if let TokenTree::Iden(name) = &tokens[0].item {
                if let Some(macro_fn) = self.lookup(name) {
                    let expanded = self.invoke_macro(
                        name,
                        macro_fn,
                        &tokens[1..],
                        &line_span,
                        depth,
                    )?;
                    let expanded = self.walk(expanded, depth + 1)?;
                    let exp_span = expanded.span.clone();
                    match expanded.item {
                        TokenTree::Form(inner) if !inner.is_empty() => {
                            out_lines.push(Spanned::new(inner, exp_span));
                        }
                        _ => {
                            out_lines.push(Spanned::new(vec![expanded], exp_span));
                        }
                    }
                    continue;
                }
            }

            // RHS macro invocation after `=` or `->` (e.g. `res = unless False { 42 }`
            // or `f = x -> double_ast x`).
            if let Some(split_idx) = self.find_rhs_macro_split(&tokens) {
                let mut prefix = Vec::with_capacity(split_idx + 2);
                for tok in &tokens[..=split_idx] {
                    prefix.push(self.walk(tok.clone(), depth)?);
                }
                let call_tokens = &tokens[split_idx + 1..];
                let call_span = Spanned::build(call_tokens).unwrap_or_else(|| line_span.clone());
                let name = match &call_tokens[0].item {
                    TokenTree::Iden(s) => s.clone(),
                    _ => unreachable!(),
                };
                let macro_fn = self.lookup(&name).unwrap();
                let expanded = self.invoke_macro(
                    &name,
                    macro_fn,
                    &call_tokens[1..],
                    &call_span,
                    depth,
                )?;
                let expanded = self.walk(expanded, depth + 1)?;
                prefix.push(expanded);
                out_lines.push(Spanned::new(prefix, line_span));
                continue;
            }

            // Ordinary statement line: recursively walk nested trees.
            let mut walked = Vec::with_capacity(tokens.len());
            for tok in tokens {
                walked.push(self.walk(tok, depth)?);
            }
            out_lines.push(Spanned::new(walked, line_span));
        }

        Ok(Spanned::new(TokenTree::Block(out_lines), block_span))
    }

    /// Finds the rightmost `=` or `->` in a statement line whose immediately
    /// following token invokes a registered macro.
    fn find_rhs_macro_split(&self, tokens: &[Spanned<TokenTree>]) -> Option<usize> {
        let mut candidate = None;
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(&tok.item, TokenTree::Op(op) if op == "=" || op == "->") {
                if let Some(next) = tokens.get(idx + 1) {
                    if let TokenTree::Iden(name) = &next.item {
                        if self.lookup(name).is_some() {
                            candidate = Some(idx);
                        }
                    }
                }
            }
        }
        candidate
    }

    fn expand_form(
        &mut self,
        form: TokenTrees,
        span: Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if let Some(first) = form.first() {
            if let TokenTree::Iden(name) = &first.item {
                if let Some(macro_fn) = self.lookup(name) {
                    let expanded = self.invoke_macro(name, macro_fn, &form[1..], &span, depth)?;
                    return self.walk(expanded, depth + 1);
                }
            }
        }

        let mut walked = Vec::with_capacity(form.len());
        for tok in form {
            walked.push(self.walk(tok, depth)?);
        }
        Ok(Spanned::new(TokenTree::Form(walked), span))
    }

    fn register_macro(
        &mut self,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<(), Syntax> {
        if tokens.len() < 4 {
            return Err(Syntax::error(
                "Expected `macro <name> = <args> -> <body>`",
                line_span,
            ));
        }

        let name = match &tokens[1].item {
            TokenTree::Iden(name) => name.clone(),
            other => {
                return Err(Syntax::error(
                    &format!("Expected a macro name after `macro`, found {}", other),
                    &tokens[1].span,
                ))
            }
        };

        if !matches!(&tokens[2].item, TokenTree::Op(op) if op == "=") {
            return Err(Syntax::error(
                "Expected `=` after macro name (e.g. `macro foo = [x] -> ...`)",
                &tokens[2].span,
            ));
        }

        let rhs_tokens = tokens[3..].to_vec();
        let rhs_span = Spanned::build(&rhs_tokens).unwrap_or_else(|| line_span.clone());

        // Allow a macro body to use previously defined macros.
        let rhs_block = Spanned::new(
            TokenTree::Block(vec![Spanned::new(rhs_tokens, rhs_span.clone())]),
            rhs_span.clone(),
        );
        let expanded_rhs = self.walk(rhs_block, depth)?;

        let lambda = compile_token_tree(expanded_rhs)?;
        let evaluated = Fiber::init(Closure::wrap(lambda)).eval().map_err(|trace| {
            Syntax::error(
                &format!("Error while evaluating macro `{}` definition:\n{}", name, trace),
                &rhs_span,
            )
        })?;

        match evaluated {
            Data::Closure(closure) => {
                self.define(name, *closure);
                Ok(())
            }
            other => Err(Syntax::error(
                &format!(
                    "Macro `{}` definition must evaluate to a function, found '{}'",
                    name, other
                ),
                &rhs_span,
            )),
        }
    }

    fn invoke_macro(
        &mut self,
        name: &str,
        macro_fn: Closure,
        args: &[Spanned<TokenTree>],
        call_span: &Span,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if depth >= MAX_EXPANSION_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Macro `{}` exceeded maximum expansion depth ({})",
                    name, MAX_EXPANSION_DEPTH
                ),
                call_span,
            ));
        }

        let mut span_table: Vec<Span> = Vec::new();
        let encoded_args = Data::list(
            args.iter()
                .map(|arg| encode_spanned_tree(arg, &mut span_table))
                .collect(),
        );

        let result_data = Fiber::call_closure(macro_fn, encoded_args, call_span.clone()).map_err(
            |trace| {
                Syntax::error(
                    &format!("Error while expanding macro `{}`:\n{}", name, trace),
                    call_span,
                )
            },
        )?;

        let raw = decode_raw_tree(result_data, &span_table, call_span, false)?;
        let expansion_id = self.next_expansion_id;
        self.next_expansion_id += 1;

        let mut binders = HashSet::new();
        collect_macro_binders(&raw, &mut binders);
        Ok(apply_hygiene(raw, &binders, expansion_id))
    }
}

/// Encodes a caller [`Spanned<TokenTree>`] into KikkoScript runtime [`Data`]
/// as `{ item: <TokenTree>, span: <span_id> }`, recording the original [`Span`]
/// in `span_table` so diagnostics and hygiene survive macro round-trips.
fn encode_spanned_tree(tree: &Spanned<TokenTree>, span_table: &mut Vec<Span>) -> Data {
    let span_id = span_table.len() as i64;
    span_table.push(tree.span.clone());

    let item = match &tree.item {
        TokenTree::Block(lines) => Data::Label(
            "Block".into(),
            Box::new(Data::list(
                lines
                    .iter()
                    .map(|line| {
                        Data::list(
                            line.item
                                .iter()
                                .map(|tok| encode_spanned_tree(tok, span_table))
                                .collect(),
                        )
                    })
                    .collect(),
            )),
        ),
        TokenTree::List(items) => Data::Label(
            "List".into(),
            Box::new(Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            )),
        ),
        TokenTree::Form(items) => Data::Label(
            "Form".into(),
            Box::new(Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            )),
        ),
        TokenTree::Iden(s) => Data::Label("Iden".into(), Box::new(Data::String(s.clone()))),
        TokenTree::Label(s) => Data::Label("Label".into(), Box::new(Data::String(s.clone()))),
        TokenTree::Op(s) => Data::Label("Op".into(), Box::new(Data::String(s.clone()))),
        TokenTree::Lit(lit) => Data::Label("Lit".into(), Box::new(lit_to_data(lit))),
    };

    let mut fields = BTreeMap::new();
    fields.insert("item".into(), item);
    fields.insert("span".into(), Data::Integer(span_id));
    Data::record(fields)
}

/// Decodes a KikkoScript [`Data`] value returned by a macro into a [`RawTree`].
///
/// Accepts bare `TokenTree` labels (`Iden "x"`, `Block [...]`, ...), spanned
/// records `{ item, span }`, labeled `Spanned { item, span }`, `Ok tree`, and
/// `Err msg` (which raises a compile-time [`Syntax`] error at `call_span`).
fn decode_raw_tree(
    data: Data,
    span_table: &[Span],
    call_span: &Span,
    is_caller_origin: bool,
) -> Result<RawTree, Syntax> {
    match data {
        Data::Label(tag, inner) if tag == "Ok" => {
            decode_raw_tree(*inner, span_table, call_span, is_caller_origin)
        }
        Data::Label(tag, inner) if tag == "Err" => {
            let msg = match *inner {
                Data::String(s) => s,
                other => format!("{}", other),
            };
            Err(Syntax::error(&msg, call_span))
        }
        Data::Label(tag, inner) if tag == "Spanned" => {
            decode_raw_tree(*inner, span_table, call_span, is_caller_origin)
        }
        Data::Record(map) => {
            let item = map.get("item").cloned().ok_or_else(|| {
                Syntax::error(
                    "Macro returned a record without an `item` field",
                    call_span,
                )
            })?;
            let (node_span, caller) = match map.get("span") {
                Some(Data::Integer(id)) if *id >= 0 && (*id as usize) < span_table.len() => {
                    (span_table[*id as usize].clone(), true)
                }
                _ => (call_span.clone(), false),
            };
            decode_raw_tree(item, span_table, &node_span, caller)
        }
        Data::Label(tag, inner) => match tag.as_str() {
            "Block" => {
                let lines_data = match *inner {
                    Data::List(items) => items,
                    other => {
                        return Err(Syntax::error(
                            &format!("`Block` expects a List of lines, found '{}'", other),
                            call_span,
                        ))
                    }
                };
                let mut lines = Vec::with_capacity(lines_data.len());
                for line_val in lines_data.iter() {
                    match line_val {
                        Data::List(toks) => {
                            let mut line = Vec::with_capacity(toks.len());
                            for tok in toks.iter() {
                                // Each child determines its own caller provenance.
                                line.push(decode_raw_tree(
                                    tok.clone(),
                                    span_table,
                                    call_span,
                                    false,
                                )?);
                            }
                            let lspan = raw_span_union(&line, call_span);
                            lines.push(Spanned::new(line, lspan));
                        }
                        single => {
                            let tok =
                                decode_raw_tree(single.clone(), span_table, call_span, false)?;
                            let lspan = tok.span.clone();
                            lines.push(Spanned::new(vec![tok], lspan));
                        }
                    }
                }
                Ok(RawTree {
                    kind: RawKind::Block(lines),
                    span: call_span.clone(),
                })
            }
            "List" => {
                let items = decode_raw_list(*inner, "List", span_table, call_span)?;
                Ok(RawTree {
                    kind: RawKind::List(items),
                    span: call_span.clone(),
                })
            }
            "Form" => {
                let items = decode_raw_list(*inner, "Form", span_table, call_span)?;
                Ok(RawTree {
                    kind: RawKind::Form(items),
                    span: call_span.clone(),
                })
            }
            "Iden" => match *inner {
                Data::String(name) => Ok(RawTree {
                    kind: RawKind::Iden {
                        name,
                        is_macro_origin: !is_caller_origin,
                    },
                    span: call_span.clone(),
                }),
                other => Err(Syntax::error(
                    &format!("`Iden` expects a String, found '{}'", other),
                    call_span,
                )),
            },
            "Label" => match *inner {
                Data::String(name) => Ok(RawTree {
                    kind: RawKind::Label(name),
                    span: call_span.clone(),
                }),
                other => Err(Syntax::error(
                    &format!("`Label` expects a String, found '{}'", other),
                    call_span,
                )),
            },
            "Op" => match *inner {
                Data::String(op) => Ok(RawTree {
                    kind: RawKind::Op(op),
                    span: call_span.clone(),
                }),
                other => Err(Syntax::error(
                    &format!("`Op` expects a String, found '{}'", other),
                    call_span,
                )),
            },
            "Lit" => {
                let lit = data_to_lit(*inner, call_span)?;
                Ok(RawTree {
                    kind: RawKind::Lit(lit),
                    span: call_span.clone(),
                })
            }
            other => Err(Syntax::error(
                &format!("Unknown TokenTree tag `{}` returned by macro", other),
                call_span,
            )),
        },
        other => Err(Syntax::error(
            &format!(
                "Macro must return a TokenTree (Block, List, Form, Iden, Label, Op, Lit, Ok, or Err), found '{}'",
                other
            ),
            call_span,
        )),
    }
}

fn decode_raw_list(
    data: Data,
    tag: &str,
    span_table: &[Span],
    call_span: &Span,
) -> Result<Vec<RawTree>, Syntax> {
    let items = match data {
        Data::List(items) => items,
        other => {
            return Err(Syntax::error(
                &format!("`{}` expects a List of TokenTrees, found '{}'", tag, other),
                call_span,
            ))
        }
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items.iter() {
        out.push(decode_raw_tree(item.clone(), span_table, call_span, false)?);
    }
    Ok(out)
}

fn lit_to_data(lit: &Lit) -> Data {
    match lit {
        Lit::Integer(n) => Data::Integer(*n),
        Lit::Float(f) => Data::Float(*f),
        Lit::Boolean(b) => Data::Boolean(*b),
        Lit::String(s) => Data::String(s.clone()),
        Lit::Unit => Data::Unit,
        Lit::Label(id, inner) => Data::Tuple(vec![Data::Integer(*id as i64), lit_to_data(inner)]),
    }
}

fn data_to_lit(data: Data, span: &Span) -> Result<Lit, Syntax> {
    match data {
        Data::Integer(n) => Ok(Lit::Integer(n)),
        Data::Float(f) => Ok(Lit::Float(f)),
        Data::Boolean(b) => Ok(Lit::Boolean(b)),
        Data::String(s) => Ok(Lit::String(s)),
        Data::Unit => Ok(Lit::Unit),
        other => Err(Syntax::error(
            &format!(
                "`Lit` expects Integer, Float, Boolean, String, or (), found '{}'",
                other
            ),
            span,
        )),
    }
}

fn raw_span_union(nodes: &[RawTree], fallback: &Span) -> Span {
    match (nodes.first(), nodes.last()) {
        (Some(first), Some(last)) if first.span.same_source(&last.span) => {
            Span::combine(&first.span, &last.span)
        }
        (Some(first), _) => first.span.clone(),
        _ => fallback.clone(),
    }
}

fn is_non_renameable(name: &str) -> bool {
    name == "_" || name == "else" || ResIden::try_new(name).is_some()
}

/// Collects every macro-origin identifier that is introduced as a binding
/// (assignment target, lambda parameter, or `match` arm pattern) inside `tree`.
fn collect_macro_binders(tree: &RawTree, binders: &mut HashSet<String>) {
    match &tree.kind {
        RawKind::Block(lines) => {
            for line in lines {
                collect_binders_in_seq(&line.item, binders);
            }
        }
        RawKind::List(items) => {
            for item in items {
                collect_macro_binders(item, binders);
            }
        }
        RawKind::Form(items) => {
            collect_binders_in_seq(items, binders);
        }
        RawKind::Iden { .. } | RawKind::Label(_) | RawKind::Op(_) | RawKind::Lit(_) => {}
    }
}

fn collect_binders_in_seq(seq: &[RawTree], binders: &mut HashSet<String>) {
    // Recurse into nested groups (skipping top-level export names of generated `mod { ... }`).
    for (idx, item) in seq.iter().enumerate() {
        let is_mod_block = matches!(item.kind, RawKind::Block(_))
            && idx > 0
            && matches!(&seq[idx - 1].kind, RawKind::Iden { name, .. } if name == "mod");
        if is_mod_block {
            if let RawKind::Block(lines) = &item.kind {
                for line in lines {
                    // Preserve direct module export names; only inspect RHS expressions.
                    if let Some(eq) = find_op(&line.item, "=") {
                        collect_binders_in_seq(&line.item[eq + 1..], binders);
                    } else {
                        collect_binders_in_seq(&line.item, binders);
                    }
                }
            }
        } else {
            collect_macro_binders(item, binders);
        }
    }

    if let Some(eq) = find_op(seq, "=") {
        collect_pattern_binders(&seq[..eq], binders);
        if let Some(arrow) = find_op(&seq[eq + 1..], "->") {
            collect_pattern_binders(&seq[eq + 1..eq + 1 + arrow], binders);
        }
    } else if let Some(arrow) = find_op(seq, "->") {
        collect_pattern_binders(&seq[..arrow], binders);
    }
}

fn find_op(seq: &[RawTree], target: &str) -> Option<usize> {
    seq.iter()
        .position(|tok| matches!(&tok.kind, RawKind::Op(op) if op == target))
}

fn collect_pattern_binders(pat_tokens: &[RawTree], binders: &mut HashSet<String>) {
    for (idx, tok) in pat_tokens.iter().enumerate() {
        let after_dot = idx > 0 && matches!(&pat_tokens[idx - 1].kind, RawKind::Op(op) if op == ".");
        let before_colon = pat_tokens
            .get(idx + 1)
            .is_some_and(|next| matches!(&next.kind, RawKind::Op(op) if op == ":"));

        match &tok.kind {
            RawKind::Iden {
                name,
                is_macro_origin: true,
            } if !after_dot && !before_colon && !is_non_renameable(name) => {
                binders.insert(name.clone());
            }
            RawKind::Form(inner) | RawKind::List(inner) => {
                collect_pattern_binders(inner, binders);
            }
            RawKind::Block(lines) => {
                // Record pattern `{ field: binder, ... }`: only value side binds.
                for line in lines {
                    collect_pattern_binders(&line.item, binders);
                }
            }
            _ => {}
        }
    }
}

/// Applies hygienic renaming to macro-origin occurrences of identifiers in
/// `binders` and converts the [`RawTree`] back into a [`Spanned<TokenTree>`].
fn apply_hygiene(
    tree: RawTree,
    binders: &HashSet<String>,
    expansion_id: usize,
) -> Spanned<TokenTree> {
    let span = tree.span;
    let item = match tree.kind {
        RawKind::Block(lines) => {
            let new_lines = lines
                .into_iter()
                .map(|line| {
                    let lspan = line.span;
                    Spanned::new(
                        apply_hygiene_seq(line.item, binders, expansion_id),
                        lspan,
                    )
                })
                .collect();
            TokenTree::Block(new_lines)
        }
        RawKind::List(items) => {
            TokenTree::List(apply_hygiene_seq(items, binders, expansion_id))
        }
        RawKind::Form(items) => {
            TokenTree::Form(apply_hygiene_seq(items, binders, expansion_id))
        }
        RawKind::Iden {
            name,
            is_macro_origin,
        } => {
            let final_name = if is_macro_origin && binders.contains(&name) {
                format!("{}#m{}", name, expansion_id)
            } else {
                name
            };
            TokenTree::Iden(final_name)
        }
        RawKind::Label(name) => TokenTree::Label(name),
        RawKind::Op(op) => TokenTree::Op(op),
        RawKind::Lit(lit) => TokenTree::Lit(lit),
    };
    Spanned::new(item, span)
}

fn apply_hygiene_seq(
    seq: Vec<RawTree>,
    binders: &HashSet<String>,
    expansion_id: usize,
) -> Vec<Spanned<TokenTree>> {
    let mut out = Vec::with_capacity(seq.len());
    let len = seq.len();
    let is_colon_next: Vec<bool> = (0..len)
        .map(|i| {
            i + 1 < len && matches!(&seq[i + 1].kind, RawKind::Op(op) if op == ":")
        })
        .collect();
    let mut prev_was_dot = false;

    for (idx, item) in seq.into_iter().enumerate() {
        let is_dot = matches!(&item.kind, RawKind::Op(op) if op == ".");
        let renamed = match item.kind {
            RawKind::Iden {
                name,
                is_macro_origin,
            } => {
                // Never rename field names after `.` or record keys before `:`.
                let final_name = if is_macro_origin
                    && !prev_was_dot
                    && !is_colon_next[idx]
                    && binders.contains(&name)
                {
                    format!("{}#m{}", name, expansion_id)
                } else {
                    name
                };
                Spanned::new(TokenTree::Iden(final_name), item.span)
            }
            other => apply_hygiene(
                RawTree {
                    kind: other,
                    span: item.span,
                },
                binders,
                expansion_id,
            ),
        };
        prev_was_dot = is_dot;
        out.push(renamed);
    }

    out
}
