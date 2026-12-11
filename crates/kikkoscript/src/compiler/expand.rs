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
//!    `{ item: <TokenTree>, span: <Int> }`, where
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

use crate::{
    common::{closure::Closure, data::Data, lit::Lit, span::Span, Spanned},
    compat::*,
    compiler::{compile_token_tree, Syntax},
    construct::token::{ResIden, TokenTree, TokenTrees},
    vm::fiber::Fiber,
};

/// Maximum nested macro expansion depth before failing with a compile error.
const MAX_EXPANSION_DEPTH: usize = 64;
/// Maximum total macro invocations per compilation unit (stops macro-bomb loops).
const MAX_TOTAL_EXPANSIONS: usize = 4_096;
/// Maximum AST/token nodes decoded from a single macro result (stops DAG amplification).
const MAX_DECODED_NODES: usize = 100_000;
/// Maximum structural nesting depth during expansion or macro decoding.
const MAX_TREE_DEPTH: usize = 128;
/// Maximum VM call-frame depth permitted while evaluating a single macro call.
const MAX_MACRO_FRAMES: usize = 256;
/// Maximum VM instruction steps permitted per macro invocation (prevents
/// compile-time infinite-loop DoS in `Host::sandbox`).
const MAX_MACRO_STEPS: usize = 250_000;
/// Maximum cumulative heap allocation bytes permitted per macro invocation.
const MAX_MACRO_MEMORY_BYTES: usize = 8 * 1024 * 1024;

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

/// Compile-time macro exports produced by a `mod { ... }` block, a file module
/// (`foo.kk` / `bar/main.kk`), or a prelude/REPL environment.
#[derive(Debug, Clone, Default)]
pub struct MacroModule {
    /// Macros directly declared at top level (`macro name = ...`).
    pub macros: HashMap<String, Closure>,
    /// Nested submodules exporting macros (`m = mod { ... }` or child `.kk` files).
    pub submodules: HashMap<String, MacroModule>,
}

impl MacroModule {
    pub fn is_empty(&self) -> bool {
        self.macros.is_empty() && self.submodules.is_empty()
    }

    pub fn lookup_path(&self, path: &[String]) -> Option<&MacroModule> {
        let mut cur = self;
        for seg in path {
            cur = cur.submodules.get(seg)?;
        }
        Some(cur)
    }
}

pub struct Expander {
    /// Stack of lexically scoped macro definitions (`macro name = fn`).
    scopes: Vec<HashMap<String, Closure>>,
    /// Stack of lexically scoped module macro tables (`m = mod { ... }` / siblings).
    module_scopes: Vec<HashMap<String, MacroModule>>,
    /// Monotonic counter tagging each macro expansion for hygienic renaming.
    next_expansion_id: usize,
    /// Cumulative number of macro invocations executed in this compilation.
    total_expansions: usize,
    /// Current structural tree recursion depth.
    tree_depth: usize,
}

impl Expander {
    /// Expands all `macro` definitions and invocations in `token_tree`.
    pub fn expand(token_tree: Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
        let (expanded, _) = Expander::expand_with_env(token_tree, &MacroModule::default())?;
        Ok(expanded)
    }

    /// Expands `token_tree` with pre-populated macros and submodules from `env`,
    /// returning both the expanded [`TokenTree`] and the [`MacroModule`] of
    /// top-level macros and submodules defined by `token_tree`.
    pub fn expand_with_env(
        token_tree: Spanned<TokenTree>,
        env: &MacroModule,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        let mut expander = Expander {
            scopes: vec![env.macros.clone()],
            module_scopes: vec![env.submodules.clone()],
            next_expansion_id: 1,
            total_expansions: 0,
            tree_depth: 0,
        };

        let Spanned { item, span } = token_tree;
        match item {
            TokenTree::Block(lines) => {
                let (expanded, exported) = expander.expand_scoped_block(lines, span, 0)?;
                Ok((expanded, exported))
            }
            other => {
                let expanded = expander.walk(Spanned::new(other, span), 0)?;
                Ok((expanded, MacroModule::default()))
            }
        }
    }

    fn lookup(&self, name: &str) -> Option<Closure> {
        for scope in self.scopes.iter().rev() {
            if let Some(closure) = scope.get(name) {
                return Some(closure.clone());
            }
        }
        None
    }

    fn lookup_module(&self, name: &str) -> Option<MacroModule> {
        for scope in self.module_scopes.iter().rev() {
            if let Some(m) = scope.get(name) {
                return Some(m.clone());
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

    fn define_module(&mut self, name: String, module: MacroModule) {
        self.module_scopes
            .last_mut()
            .expect("expander always has at least one module scope")
            .insert(name, module);
    }

    fn expand_scoped_block(
        &mut self,
        lines: Vec<Spanned<TokenTrees>>,
        block_span: Span,
        depth: usize,
    ) -> Result<(Spanned<TokenTree>, MacroModule), Syntax> {
        self.scopes.push(HashMap::new());
        self.module_scopes.push(HashMap::new());
        let result = self.expand_block(lines, block_span, depth);
        let macros = self.scopes.pop().unwrap_or_default();
        let submodules = self.module_scopes.pop().unwrap_or_default();
        Ok((result?, MacroModule { macros, submodules }))
    }

    fn walk(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        if self.tree_depth >= MAX_TREE_DEPTH {
            return Err(Syntax::error(
                &format!("Maximum syntax nesting depth ({}) exceeded", MAX_TREE_DEPTH),
                &token_tree.span,
            ));
        }
        self.tree_depth += 1;
        let res = self.walk_inner(token_tree, depth);
        self.tree_depth -= 1;
        res
    }

    fn walk_inner(
        &mut self,
        token_tree: Spanned<TokenTree>,
        depth: usize,
    ) -> Result<Spanned<TokenTree>, Syntax> {
        let Spanned { item, span } = token_tree;

        match item {
            TokenTree::Block(lines) => {
                let (expanded, _) = self.expand_scoped_block(lines, span, depth)?;
                Ok(expanded)
            }
            TokenTree::Form(form) => self.expand_form(form, span, depth),
            TokenTree::List(trees) => {
                let lowered = self.lower_quotes_in_tokens(trees)?;
                let mut out = Vec::with_capacity(lowered.len());
                for tree in lowered {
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

            // `use m.mac` / `use m.{mac, val}` / `use m.{..}`: import compile-time
            // macros from known modules and strip macro-only items before parsing.
            if matches!(&tokens[0].item, TokenTree::Iden(s) if s == "use") {
                if let Some(remaining) = self.process_use_line(tokens, &line_span)? {
                    out_lines.push(Spanned::new(remaining, line_span));
                }
                continue;
            }

            // `<name> = mod { ... }`: expand module body and export its top-level macros.
            if tokens.len() == 4
                && matches!(&tokens[1].item, TokenTree::Op(op) if op == "=")
                && matches!(&tokens[2].item, TokenTree::Iden(s) if s == "mod")
                && matches!(&tokens[3].item, TokenTree::Block(_))
            {
                if let TokenTree::Iden(mod_name) = &tokens[0].item {
                    let mod_name = mod_name.clone();
                    let mut iter = tokens.into_iter();
                    let name_tok = iter.next().unwrap();
                    let eq_tok = iter.next().unwrap();
                    let mod_kw = iter.next().unwrap();
                    let block_tok = iter.next().unwrap();
                    let inner_lines = match block_tok.item {
                        TokenTree::Block(ls) => ls,
                        _ => unreachable!(),
                    };
                    let (expanded_block, exported) =
                        self.expand_scoped_block(inner_lines, block_tok.span, depth)?;
                    if !exported.is_empty() {
                        self.define_module(mod_name, exported);
                    }
                    out_lines.push(Spanned::new(
                        vec![name_tok, eq_tok, mod_kw, expanded_block],
                        line_span,
                    ));
                    continue;
                }
            }

            // `<alias> = <known_mod>`: propagate compile-time module macro exports across aliases.
            if tokens.len() == 3
                && matches!(&tokens[1].item, TokenTree::Op(op) if op == "=")
            {
                if let (TokenTree::Iden(alias), TokenTree::Iden(src)) =
                    (&tokens[0].item, &tokens[2].item)
                {
                    if let Some(m) = self.lookup_module(src) {
                        self.define_module(alias.clone(), m);
                    }
                }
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

            // Ordinary statement line: lower `quote { ... }`, expand inline macros
            // after `if`, `else`, `defer`, `=`, `:=`, `->`, and recursively walk.
            let walked = self.expand_inline_macros(tokens, &line_span, depth)?;
            out_lines.push(Spanned::new(walked, line_span));
        }

        Ok(Spanned::new(TokenTree::Block(out_lines), block_span))
    }

    /// Processes a `use <root>[.<seg>]*.(<item> | { ... })` line during macro
    /// expansion. Imports any matching macros/submodules into the current
    /// expander scope, and returns `None` when every imported entry was a
    /// compile-time-only macro (or returns the filtered runtime `use` line).
    fn process_use_line(
        &mut self,
        tokens: TokenTrees,
        _line_span: &Span,
    ) -> Result<Option<TokenTrees>, Syntax> {
        if tokens.len() < 4 {
            return Ok(Some(tokens));
        }

        let root_name = match &tokens[1].item {
            TokenTree::Iden(s) | TokenTree::Label(s) => s.clone(),
            _ => return Ok(Some(tokens)),
        };

        let Some(root_mod) = self.lookup_module(&root_name) else {
            return Ok(Some(tokens));
        };

        // Parse `.seg1.seg2...` ending in either a single identifier or a `{ ... }` block.
        let mut path: Vec<String> = Vec::new();
        let mut idx = 2;
        let mut block_idx: Option<usize> = None;

        while idx + 1 < tokens.len()
            && matches!(&tokens[idx].item, TokenTree::Op(op) if op == ".")
        {
            match &tokens[idx + 1].item {
                TokenTree::Iden(s) | TokenTree::Label(s) => {
                    path.push(s.clone());
                    idx += 2;
                }
                TokenTree::Block(_) => {
                    block_idx = Some(idx + 1);
                    idx += 2;
                    break;
                }
                _ => return Ok(Some(tokens)),
            }
        }

        // Trailing tokens after a valid `use` path — let Parser diagnose syntax errors.
        if idx != tokens.len() {
            return Ok(Some(tokens));
        }

        if let Some(b_idx) = block_idx {
            let Some(target_mod) = root_mod.lookup_path(&path).cloned() else {
                return Ok(Some(tokens));
            };

            let block_span = tokens[b_idx].span.clone();
            let block_lines = match &tokens[b_idx].item {
                TokenTree::Block(lines) => lines,
                _ => unreachable!(),
            };

            // Flatten comma-separated entries inside `{ ... }`.
            let mut entries: Vec<Vec<Spanned<TokenTree>>> = Vec::new();
            for line in block_lines {
                let mut start = 0;
                for (i, tok) in line.item.iter().enumerate() {
                    if matches!(&tok.item, TokenTree::Op(op) if op == ",") {
                        if i > start {
                            entries.push(line.item[start..i].to_vec());
                        }
                        start = i + 1;
                    }
                }
                if start < line.item.len() {
                    entries.push(line.item[start..].to_vec());
                }
            }

            // Wildcard `use m.{..}`: import all compile-time macros & submodules,
            // and keep the `use` line so `Hoister` imports all runtime exports too.
            if entries.len() == 1
                && entries[0].len() == 1
                && matches!(&entries[0][0].item, TokenTree::Op(op) if op == "..")
            {
                for (k, v) in target_mod.macros {
                    self.define(k, v);
                }
                for (k, sub) in target_mod.submodules {
                    self.define_module(k, sub);
                }
                return Ok(Some(tokens));
            }

            let mut remaining_entries: Vec<Vec<Spanned<TokenTree>>> = Vec::new();
            let mut imported_any_macro = false;

            for entry in entries {
                let parsed_entry = match entry.as_slice() {
                    [tok] => match &tok.item {
                        TokenTree::Iden(s) | TokenTree::Label(s) => Some((s.clone(), s.clone())),
                        _ => None,
                    },
                    [orig, colon, alias]
                        if matches!(&colon.item, TokenTree::Op(op) if op == ":") =>
                    {
                        match (&orig.item, &alias.item) {
                            (
                                TokenTree::Iden(o) | TokenTree::Label(o),
                                TokenTree::Iden(a) | TokenTree::Label(a),
                            ) => Some((o.clone(), a.clone())),
                            _ => None,
                        }
                    }
                    _ => None,
                };

                if let Some((orig, local)) = parsed_entry {
                    if let Some(mac) = target_mod.macros.get(&orig) {
                        self.define(local, mac.clone());
                        imported_any_macro = true;
                        continue;
                    }
                    if let Some(sub) = target_mod.submodules.get(&orig) {
                        self.define_module(local, sub.clone());
                    }
                }
                remaining_entries.push(entry);
            }

            if !imported_any_macro {
                return Ok(Some(tokens));
            }
            if remaining_entries.is_empty() {
                return Ok(None);
            }

            // Rebuild `{ ... }` block containing only the remaining runtime items.
            let rebuilt_lines: Vec<Spanned<TokenTrees>> = remaining_entries
                .into_iter()
                .map(|entry| {
                    let s = Spanned::build(&entry).unwrap_or_else(|| block_span.clone());
                    Spanned::new(entry, s)
                })
                .collect();
            let mut out = tokens;
            out[b_idx] = Spanned::new(TokenTree::Block(rebuilt_lines), block_span);
            Ok(Some(out))
        } else if let Some(leaf) = path.pop() {
            let Some(target_mod) = root_mod.lookup_path(&path).cloned() else {
                return Ok(Some(tokens));
            };
            if let Some(mac) = target_mod.macros.get(&leaf) {
                self.define(leaf, mac.clone());
                return Ok(None);
            }
            if let Some(sub) = target_mod.submodules.get(&leaf) {
                self.define_module(leaf, sub.clone());
            }
            Ok(Some(tokens))
        } else {
            Ok(Some(tokens))
        }
    }

    /// Lowers `quote { ... }` templates and expands unambiguous inline macros
    /// within a token sequence:
    /// - `if <macro> <args...> then ...` and match guards `| pat if <macro> <args...> -> ...`
    /// - `then <macro> <args...>` and `else <macro> <args...>`
    /// - `defer <macro> <args...>`
    /// - RHS of `=`, `:=`, `:`, and `->` (e.g., `res = unless False { 42 }`, `f = x -> if-not x 0 1`)
    fn expand_inline_macros(
        &mut self,
        tokens: TokenTrees,
        line_span: &Span,
        depth: usize,
    ) -> Result<TokenTrees, Syntax> {
        let lowered = self.lower_quotes_in_tokens(tokens)?;
        let mut out = Vec::with_capacity(lowered.len());
        let mut i = 0;

        while i < lowered.len() {
            // 1. `if <macro> <args...> ("then" | "->" | "and" | "or")`: unambiguous condition
            //    boundary for inline macros inside `if` conditions and match guards.
            if matches!(&lowered[i].item, TokenTree::Iden(s) if s == "if") && i + 1 < lowered.len() {
                if let TokenTree::Iden(name) = &lowered[i + 1].item {
                    if let Some(macro_fn) = self.lookup(name) {
                        if let Some(end_rel) = lowered[i + 2..].iter().position(|t| {
                            matches!(&t.item, TokenTree::Iden(kw) if matches!(kw.as_str(), "then" | "and" | "or"))
                                || matches!(&t.item, TokenTree::Op(op) if op == "->")
                        }) {
                            let end_idx = i + 2 + end_rel;
                            let call_slice = &lowered[i + 1..end_idx];
                            let call_span =
                                Spanned::build(call_slice).unwrap_or_else(|| line_span.clone());
                            let expanded = self.invoke_macro(
                                name,
                                macro_fn,
                                &lowered[i + 2..end_idx],
                                &call_span,
                                depth,
                            )?;
                            let expanded = self.walk(expanded, depth + 1)?;
                            out.push(lowered[i].clone());
                            out.push(expanded);
                            i = end_idx;
                            continue;
                        }
                    }
                }
            }

            // 2. `then <macro> <args...>` / `else <macro> <args...>`:
            //    stop before `else` (for `then`) or `,` so inline macros work in both branches.
            if matches!(&lowered[i].item, TokenTree::Iden(s) if s == "then" || s == "else")
                && i + 1 < lowered.len()
            {
                let is_then = matches!(&lowered[i].item, TokenTree::Iden(s) if s == "then");
                if let TokenTree::Iden(name) = &lowered[i + 1].item {
                    if let Some(macro_fn) = self.lookup(name) {
                        let end_idx = lowered[i + 1..]
                            .iter()
                            .position(|t| {
                                matches!(&t.item, TokenTree::Op(op) if op == ",")
                                    || (is_then
                                        && matches!(&t.item, TokenTree::Iden(kw) if kw == "else"))
                            })
                            .map(|rel| i + 1 + rel)
                            .unwrap_or(lowered.len());
                        let call_tokens = &lowered[i + 1..end_idx];
                        let call_span =
                            Spanned::build(call_tokens).unwrap_or_else(|| line_span.clone());
                        let expanded = self.invoke_macro(
                            name,
                            macro_fn,
                            &call_tokens[1..],
                            &call_span,
                            depth,
                        )?;
                        let expanded = self.walk(expanded, depth + 1)?;
                        out.push(lowered[i].clone());
                        match expanded.item {
                            TokenTree::Form(inner)
                                if inner
                                    .first()
                                    .is_some_and(|t| matches!(&t.item, TokenTree::Iden(s) if s == "if")) =>
                            {
                                out.extend(inner);
                            }
                            _ => out.push(expanded),
                        }
                        i = end_idx;
                        continue;
                    }
                }
            }

            // 3. `=`, `:=`, `->`, `:`, or `defer` followed immediately by a macro invocation.
            //    Stop at the next top-level `,` so tuples `(x -> and x True, 2)` and
            //    record literals `{ a: and x y, b: or p q }` expand each element cleanly.
            let is_rhs_trigger = matches!(&lowered[i].item, TokenTree::Op(op) if op == "=" || op == ":=" || op == "->" || op == ":")
                || matches!(&lowered[i].item, TokenTree::Iden(s) if s == "defer");
            if is_rhs_trigger && i + 1 < lowered.len() {
                if let TokenTree::Iden(name) = &lowered[i + 1].item {
                    if let Some(macro_fn) = self.lookup(name) {
                        let end_idx = lowered[i + 1..]
                            .iter()
                            .position(|t| matches!(&t.item, TokenTree::Op(op) if op == ","))
                            .map(|rel| i + 1 + rel)
                            .unwrap_or(lowered.len());
                        let call_tokens = &lowered[i + 1..end_idx];
                        let call_span =
                            Spanned::build(call_tokens).unwrap_or_else(|| line_span.clone());
                        let expanded = self.invoke_macro(
                            name,
                            macro_fn,
                            &call_tokens[1..],
                            &call_span,
                            depth,
                        )?;
                        let expanded = self.walk(expanded, depth + 1)?;
                        out.push(lowered[i].clone());
                        out.push(expanded);
                        i = end_idx;
                        continue;
                    }
                }
            }

            out.push(self.walk(lowered[i].clone(), depth)?);
            i += 1;
        }

        Ok(out)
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

        let walked = self.expand_inline_macros(form, &span, depth)?;
        Ok(Spanned::new(TokenTree::Form(walked), span))
    }

    /// Lowers compile-time `quote { ... }` / `quote (...)` / `quote [...]`
    /// quasiquote templates inside `tokens` into explicit `TokenTree`
    /// constructor expressions supporting `$var`, `$(expr)`, and `..$list`
    /// splicing while preserving caller vs. macro hygiene.
    fn lower_quotes_in_tokens(&self, tokens: TokenTrees) -> Result<TokenTrees, Syntax> {
        let mut out = Vec::with_capacity(tokens.len());
        let mut i = 0;
        while i < tokens.len() {
            if matches!(&tokens[i].item, TokenTree::Iden(s) if s == "quote")
                && i + 1 < tokens.len()
                && matches!(
                    &tokens[i + 1].item,
                    TokenTree::Block(_) | TokenTree::Form(_) | TokenTree::List(_)
                )
            {
                let q_span = Span::combine(&tokens[i].span, &tokens[i + 1].span);
                let lowered = lower_quote_root(&tokens[i + 1], &q_span)?;
                out.push(lowered);
                i += 2;
            } else {
                out.push(tokens[i].clone());
                i += 1;
            }
        }
        Ok(out)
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
        let evaluated = Fiber::init(Closure::wrap(lambda))
            .with_max_frames(MAX_MACRO_FRAMES)
            .with_step_budget(MAX_MACRO_STEPS)
            .with_memory_budget(MAX_MACRO_MEMORY_BYTES)
            .eval()
            .map_err(|trace| {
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
        self.total_expansions += 1;
        if self.total_expansions > MAX_TOTAL_EXPANSIONS {
            return Err(Syntax::error(
                &format!(
                    "Macro expansion limit ({}) exceeded while expanding `{}`",
                    MAX_TOTAL_EXPANSIONS, name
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

        let result_data = Fiber::call_closure_bounded(
            macro_fn,
            encoded_args,
            call_span.clone(),
            MAX_MACRO_FRAMES,
            MAX_MACRO_STEPS,
            MAX_MACRO_MEMORY_BYTES,
        )
        .map_err(|trace| {
            Syntax::error(
                &format!("Error while expanding macro `{}`:\n{}", name, trace),
                call_span,
            )
        })?;

        let mut remaining_nodes = MAX_DECODED_NODES;
        let raw = decode_raw_tree(
            result_data,
            &span_table,
            call_span,
            false,
            &mut remaining_nodes,
            0,
        )?;
        let expansion_id = self.next_expansion_id;
        self.next_expansion_id += 1;

        let mut binders = HashSet::new();
        collect_macro_binders(&raw, &mut binders);
        Ok(apply_hygiene(raw, &binders, expansion_id, false))
    }
}

/// Encodes a caller [`Spanned<TokenTree>`] into KikkoScript runtime [`Data`]
/// as `{ item: <TokenTree>, span: <span_id> }`, recording the original [`Span`]
/// in `span_table` so diagnostics and hygiene survive macro round-trips.
fn encode_spanned_tree(tree: &Spanned<TokenTree>, span_table: &mut Vec<Span>) -> Data {
    let span_id = span_table.len() as i64;
    span_table.push(tree.span.clone());

    let item = match &tree.item {
        TokenTree::Block(lines) => Data::label(
            "Block",
            Data::list(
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
            ),
        ),
        TokenTree::List(items) => Data::label(
            "List",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::Form(items) => Data::label(
            "Form",
            Data::list(
                items
                    .iter()
                    .map(|tok| encode_spanned_tree(tok, span_table))
                    .collect(),
            ),
        ),
        TokenTree::Iden(s) => Data::label("Iden", Data::string(s.clone())),
        TokenTree::Label(s) => Data::label("Label", Data::string(s.clone())),
        TokenTree::Op(s) => Data::label("Op", Data::string(s.clone())),
        TokenTree::Lit(lit) => Data::label("Lit", lit_to_data(lit)),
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
    remaining_nodes: &mut usize,
    depth: usize,
) -> Result<RawTree, Syntax> {
    if depth >= MAX_TREE_DEPTH {
        return Err(Syntax::error(
            &format!(
                "Macro output exceeded maximum syntax nesting depth ({})",
                MAX_TREE_DEPTH
            ),
            call_span,
        ));
    }
    if *remaining_nodes == 0 {
        return Err(Syntax::error(
            &format!(
                "Macro output exceeded maximum decoded token node limit ({})",
                MAX_DECODED_NODES
            ),
            call_span,
        ));
    }
    *remaining_nodes -= 1;

    match data {
        Data::Label(lbl) if lbl.0 == "Ok" => decode_raw_tree(
            lbl.into_parts().1,
            span_table,
            call_span,
            is_caller_origin,
            remaining_nodes,
            depth + 1,
        ),
        Data::Label(lbl) if lbl.0 == "Err" => {
            let msg = match lbl.into_parts().1 {
                Data::String(s) => s.into_string(),
                other => format!("{}", other),
            };
            Err(Syntax::error(&msg, call_span))
        }
        Data::Label(lbl) if lbl.0 == "Spanned" => decode_raw_tree(
            lbl.into_parts().1,
            span_table,
            call_span,
            is_caller_origin,
            remaining_nodes,
            depth + 1,
        ),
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
            decode_raw_tree(
                item,
                span_table,
                &node_span,
                caller,
                remaining_nodes,
                depth + 1,
            )
        }
        Data::Label(lbl) => {
            let (tag, inner) = lbl.into_parts();
            match tag.as_str() {
                "Block" => {
                    let lines_data = match inner {
                        Data::List(items) => items,
                        other => {
                            return Err(Syntax::error(
                                &format!("`Block` expects a List of lines, found '{}'", other),
                                call_span,
                            ))
                        }
                    };
                    let mut lines = Vec::with_capacity(lines_data.len().min(*remaining_nodes));
                    for line_val in lines_data.iter() {
                        match line_val {
                            Data::List(toks) => {
                                let mut line = Vec::with_capacity(toks.len().min(*remaining_nodes));
                                for tok in toks.iter() {
                                    // Each child determines its own caller provenance.
                                    line.push(decode_raw_tree(
                                        tok.clone(),
                                        span_table,
                                        call_span,
                                        false,
                                        remaining_nodes,
                                        depth + 1,
                                    )?);
                                }
                                let lspan = raw_span_union(&line, call_span);
                                lines.push(Spanned::new(line, lspan));
                            }
                            single => {
                                let tok = decode_raw_tree(
                                    single.clone(),
                                    span_table,
                                    call_span,
                                    false,
                                    remaining_nodes,
                                    depth + 1,
                                )?;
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
                    let items = decode_raw_list(
                        inner,
                        "List",
                        span_table,
                        call_span,
                        remaining_nodes,
                        depth + 1,
                    )?;
                    Ok(RawTree {
                        kind: RawKind::List(items),
                        span: call_span.clone(),
                    })
                }
                "Form" => {
                    let items = decode_raw_list(
                        inner,
                        "Form",
                        span_table,
                        call_span,
                        remaining_nodes,
                        depth + 1,
                    )?;
                    Ok(RawTree {
                        kind: RawKind::Form(items),
                        span: call_span.clone(),
                    })
                }
                "Iden" => match inner {
                    Data::String(name) => Ok(RawTree {
                        kind: RawKind::Iden {
                            name: name.into_string(),
                            is_macro_origin: !is_caller_origin,
                        },
                        span: call_span.clone(),
                    }),
                    other => Err(Syntax::error(
                        &format!("`Iden` expects a String, found '{}'", other),
                        call_span,
                    )),
                },
                "Label" => match inner {
                    Data::String(name) => Ok(RawTree {
                        kind: RawKind::Label(name.into_string()),
                        span: call_span.clone(),
                    }),
                    other => Err(Syntax::error(
                        &format!("`Label` expects a String, found '{}'", other),
                        call_span,
                    )),
                },
                "Op" => match inner {
                    Data::String(op) => Ok(RawTree {
                        kind: RawKind::Op(op.into_string()),
                        span: call_span.clone(),
                    }),
                    other => Err(Syntax::error(
                        &format!("`Op` expects a String, found '{}'", other),
                        call_span,
                    )),
                },
                "Lit" => {
                    let lit = data_to_lit(inner, call_span)?;
                    Ok(RawTree {
                        kind: RawKind::Lit(lit),
                        span: call_span.clone(),
                    })
                }
                other => Err(Syntax::error(
                    &format!("Unknown TokenTree tag `{}` returned by macro", other),
                    call_span,
                )),
            }
        }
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
    remaining_nodes: &mut usize,
    depth: usize,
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
    let mut out = Vec::with_capacity(items.len().min(*remaining_nodes));
    for item in items.iter() {
        out.push(decode_raw_tree(
            item.clone(),
            span_table,
            call_span,
            false,
            remaining_nodes,
            depth,
        )?);
    }
    Ok(out)
}

fn lit_to_data(lit: &Lit) -> Data {
    match lit {
        Lit::Integer(n) => Data::Integer(*n),
        Lit::Float(f) => Data::Float(*f),
        Lit::Rat(r) => Data::rat(**r),
        Lit::Decimal(pair) => Data::rat(pair.0),
        Lit::Regex(rx) => Data::Regex(Arc::clone(rx)),
        Lit::Boolean(b) => Data::Boolean(*b),
        Lit::String(s) => Data::string(s.clone()),
        Lit::Unit => Data::Unit,
    }
}

fn data_to_lit(data: Data, span: &Span) -> Result<Lit, Syntax> {
    match data {
        Data::Integer(n) => Ok(Lit::Integer(n)),
        Data::Float(f) => Ok(Lit::Float(f)),
        Data::Rat(r) => Ok(Lit::Rat(r)),
        Data::Regex(rx) => Ok(Lit::Regex(rx)),
        Data::Boolean(b) => Ok(Lit::Boolean(b)),
        Data::String(s) => Ok(Lit::String(s.into_string())),
        Data::Unit => Ok(Lit::Unit),
        other => Err(Syntax::error(
            &format!(
                "`Lit` expects Integer, Float, Rat, Boolean, String, or (), found '{}'",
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
    matches!(name, "_" | "then" | "else" | "and" | "or") || ResIden::try_new(name).is_some()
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
    // Recurse into nested groups (skipping top-level export names of generated `mod { ... }`,
    // and skipping effect/restart heads in `handle` / `restart` arm blocks).
    for (idx, item) in seq.iter().enumerate() {
        let is_mod_block = matches!(item.kind, RawKind::Block(_))
            && idx > 0
            && matches!(&seq[idx - 1].kind, RawKind::Iden { name, .. } if name == "mod");
        // Detect the trailing arm block of `handle <body...> { | eff pat -> ... }` or
        // `restart <body...> { | name pat -> ... }` so effect paths (`io.Read`) and
        // restart labels (`retry`) are never mistaken for local pattern binders.
        let is_handle_or_restart_arms = matches!(item.kind, RawKind::Block(_))
            && idx > 0
            && seq[..idx]
                .iter()
                .any(|t| matches!(&t.kind, RawKind::Iden { name, .. } if name == "handle" || name == "restart"))
            && matches!(&item.kind, RawKind::Block(lines) if lines.iter().any(|l| find_op(&l.item, "->").is_some()));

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
        } else if is_handle_or_restart_arms {
            if let RawKind::Block(lines) = &item.kind {
                for line in lines {
                    collect_binders_in_handle_or_restart_line(&line.item, binders);
                }
            }
        } else {
            collect_macro_binders(item, binders);
        }
    }

    if let Some(eq) = find_op(seq, "=") {
        collect_pattern_binders(&seq[..eq], binders, false);
        if let Some(arrow) = find_op(&seq[eq + 1..], "->") {
            let pat_slice = match_arm_pattern_prefix(&seq[eq + 1..eq + 1 + arrow]);
            collect_pattern_binders(pat_slice, binders, false);
        }
    } else if let Some(arrow) = find_op(seq, "->") {
        // For match arms `| pat if guard -> body`, stop extracting binders at `if`
        // so functions/variables referenced inside the guard are never treated as binders.
        let pat_slice = match_arm_pattern_prefix(&seq[..arrow]);
        collect_pattern_binders(pat_slice, binders, false);
    }
}

/// Collects binders from a `handle` or `restart` arm line such as
/// `| io.Read x -> body` or `| retry v -> body`, skipping the leading
/// effect path / restart name head so it is never alpha-renamed.
fn collect_binders_in_handle_or_restart_line(seq: &[RawTree], binders: &mut HashSet<String>) {
    if let Some(arrow) = find_op(seq, "->") {
        let mut head_start = 0usize;
        if matches!(seq.first().map(|t| &t.kind), Some(RawKind::Op(op)) if op == "|") {
            head_start = 1;
        }
        // Skip the head token (and any `.Field` segments like `io.Read` or `Condition`).
        let mut pat_start = head_start;
        if pat_start < arrow {
            pat_start += 1;
            while pat_start + 1 < arrow
                && matches!(&seq[pat_start].kind, RawKind::Op(op) if op == ".")
            {
                pat_start += 2;
            }
        }
        if pat_start < arrow {
            let pat_slice = match_arm_pattern_prefix(&seq[pat_start..arrow]);
            collect_pattern_binders(pat_slice, binders, false);
        }
        collect_binders_in_seq(&seq[arrow + 1..], binders);
    } else {
        collect_binders_in_seq(seq, binders);
    }
}

fn match_arm_pattern_prefix(before_arrow: &[RawTree]) -> &[RawTree] {
    if let Some(if_pos) = before_arrow
        .iter()
        .position(|tok| matches!(&tok.kind, RawKind::Iden { name, .. } if name == "if"))
    {
        &before_arrow[..if_pos]
    } else {
        before_arrow
    }
}

fn find_op(seq: &[RawTree], target: &str) -> Option<usize> {
    seq.iter()
        .position(|tok| matches!(&tok.kind, RawKind::Op(op) if op == target))
}

fn is_record_update_lines(lines: &[Spanned<Vec<RawTree>>]) -> bool {
    lines
        .first()
        .and_then(|l| l.item.first())
        .is_some_and(|t| matches!(&t.kind, RawKind::Op(op) if op == ".."))
}

fn collect_pattern_binders(
    pat_tokens: &[RawTree],
    binders: &mut HashSet<String>,
    in_record_block: bool,
) {
    let mut skip_type_ann = false;
    for (idx, tok) in pat_tokens.iter().enumerate() {
        if !in_record_block {
            if matches!(&tok.kind, RawKind::Op(op) if op == ":") {
                skip_type_ann = true;
                continue;
            }
            if matches!(&tok.kind, RawKind::Op(op) if op == ",") {
                skip_type_ann = false;
                continue;
            }
            if skip_type_ann {
                continue;
            }
        }
        let after_dot = idx > 0 && matches!(&pat_tokens[idx - 1].kind, RawKind::Op(op) if op == ".");
        let before_colon = in_record_block
            && pat_tokens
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
                collect_pattern_binders(inner, binders, false);
            }
            RawKind::Block(lines) => {
                // Record pattern `{ field: binder, punned, .. }`: explicit keys before `:`
                // are skipped; punned bare identifiers are recorded as binders and later
                // expanded to `punned: punned#mN` by `apply_hygiene_record_block`.
                for line in lines {
                    collect_pattern_binders(&line.item, binders, true);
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
    in_pattern: bool,
) -> Spanned<TokenTree> {
    let span = tree.span;
    let item = match tree.kind {
        RawKind::Block(lines) => {
            if in_pattern || is_record_update_lines(&lines) {
                TokenTree::Block(apply_hygiene_record_block(
                    lines,
                    binders,
                    expansion_id,
                    in_pattern,
                ))
            } else {
                let new_lines = lines
                    .into_iter()
                    .map(|line| {
                        let lspan = line.span;
                        Spanned::new(
                            apply_hygiene_seq(line.item, binders, expansion_id, false),
                            lspan,
                        )
                    })
                    .collect();
                TokenTree::Block(new_lines)
            }
        }
        RawKind::List(items) => {
            TokenTree::List(apply_hygiene_seq(items, binders, expansion_id, in_pattern))
        }
        RawKind::Form(items) => {
            TokenTree::Form(apply_hygiene_seq(items, binders, expansion_id, in_pattern))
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

/// Hygienically renames a record pattern (`{ target, a: b }`) or record update
/// (`{ ..base, target }`) block: bare punned macro-origin identifiers `target`
/// expand into `target: target#mN` so the structural field name `"target"` is
/// preserved while the local binding / value reference is hygienically renamed.
fn apply_hygiene_record_block(
    lines: Vec<Spanned<Vec<RawTree>>>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
) -> Vec<Spanned<Vec<Spanned<TokenTree>>>> {
    lines
        .into_iter()
        .map(|line| {
            let lspan = line.span;
            let mut out = Vec::with_capacity(line.item.len());
            let mut entries: Vec<Vec<RawTree>> = Vec::new();
            let mut cur: Vec<RawTree> = Vec::new();
            for tok in line.item {
                if matches!(&tok.kind, RawKind::Op(op) if op == ",") {
                    entries.push(core::mem::take(&mut cur));
                    entries.push(vec![tok]);
                } else {
                    cur.push(tok);
                }
            }
            if !cur.is_empty() {
                entries.push(cur);
            }

            for entry in entries {
                if entry.len() == 1 && matches!(&entry[0].kind, RawKind::Op(op) if op == ",") {
                    out.push(Spanned::new(TokenTree::Op(",".to_string()), entry[0].span.clone()));
                    continue;
                }
                if entry.len() == 1 {
                    if let RawKind::Iden {
                        name,
                        is_macro_origin: true,
                    } = &entry[0].kind
                    {
                        if binders.contains(name) {
                            let sp = entry[0].span.clone();
                            out.push(Spanned::new(TokenTree::Iden(name.clone()), sp.clone()));
                            out.push(Spanned::new(TokenTree::Op(":".to_string()), sp.clone()));
                            out.push(Spanned::new(
                                TokenTree::Iden(format!("{}#m{}", name, expansion_id)),
                                sp,
                            ));
                            continue;
                        }
                    }
                }
                out.extend(apply_hygiene_seq(entry, binders, expansion_id, in_pattern));
            }
            Spanned::new(out, lspan)
        })
        .collect()
}

fn apply_hygiene_seq(
    seq: Vec<RawTree>,
    binders: &HashSet<String>,
    expansion_id: usize,
    in_pattern: bool,
) -> Vec<Spanned<TokenTree>> {
    // Identify pattern prefix ranges within statement / lambda / match-arm sequences
    // so record patterns `{ target }` inside `pat = expr`, `pat -> body`, and
    // `| pat if guard -> body` expand punned binders while preserving field names.
    let eq_pos = if !in_pattern { find_op(&seq, "=") } else { None };
    let arrow_pos = if !in_pattern {
        let search_from = eq_pos.map(|p| p + 1).unwrap_or(0);
        find_op(&seq[search_from..], "->").map(|rel| search_from + rel)
    } else {
        None
    };
    let arrow_pat_end = arrow_pos.map(|ap| {
        let start = eq_pos.map(|p| p + 1).unwrap_or(0);
        start + match_arm_pattern_prefix(&seq[start..ap]).len()
    });

    let mut out = Vec::with_capacity(seq.len());
    let mut prev_was_dot = false;

    for (idx, item) in seq.into_iter().enumerate() {
        let is_dot = matches!(&item.kind, RawKind::Op(op) if op == ".");
        let elem_in_pattern = in_pattern
            || eq_pos.is_some_and(|eq| idx < eq)
            || arrow_pat_end.is_some_and(|pe| {
                let start = eq_pos.map(|p| p + 1).unwrap_or(0);
                idx >= start && idx < pe
            });
        let renamed = match item.kind {
            RawKind::Iden {
                name,
                is_macro_origin,
            } => {
                // Never rename field names after `.`. Record keys inside
                // `{ key: val }` are preserved by `apply_hygiene_record_block`;
                // outside record blocks, typed binders (`tmp: Int = 1`) and
                // ascribed variables (`x: Int`) rename cleanly.
                let final_name = if is_macro_origin && !prev_was_dot && binders.contains(&name) {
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
                elem_in_pattern,
            ),
        };
        prev_was_dot = is_dot;
        out.push(renamed);
    }

    out
}

/// Builds a comma-separated KikkoScript list literal `TokenTree::List` from
/// element expressions (`[e0, e1, ...]`).
fn make_quoted_list_literal(items: Vec<Spanned<TokenTree>>, span: &Span) -> Spanned<TokenTree> {
    let mut inner = Vec::with_capacity(items.len().saturating_mul(2));
    for (idx, item) in items.into_iter().enumerate() {
        if idx > 0 {
            inner.push(Spanned::new(TokenTree::Op(",".to_string()), span.clone()));
        }
        inner.push(item);
    }
    Spanned::new(TokenTree::List(inner), span.clone())
}

/// Builds a parenthesized constructor application `(Tag arg)` so it composes
/// safely inside lists, binary expressions, and function arguments.
fn make_tag_app(tag: &str, arg: Spanned<TokenTree>, span: &Span) -> Spanned<TokenTree> {
    Spanned::new(
        TokenTree::Form(vec![
            Spanned::new(TokenTree::Label(tag.to_string()), span.clone()),
            arg,
        ]),
        span.clone(),
    )
}

/// Detects a standalone `..$var` or `..$(expr)` line inside a quoted block so
/// it splices a list of lines directly into `Block`.
fn extract_line_splice(tokens: &[Spanned<TokenTree>]) -> Result<Option<Spanned<TokenTree>>, Syntax> {
    if tokens.len() == 2 && matches!(&tokens[0].item, TokenTree::Op(op) if op == "..$") {
        return Ok(Some(lower_unquote_target(&tokens[1])?));
    }
    if tokens.len() == 3
        && matches!(&tokens[0].item, TokenTree::Op(op) if op == "..")
        && matches!(&tokens[1].item, TokenTree::Op(op) if op == "$")
    {
        return Ok(Some(lower_unquote_target(&tokens[2])?));
    }
    Ok(None)
}

/// Lowers block lines inside `quote { ... }` or nested `{ ... }`, supporting
/// whole-line `..$lines` splicing cleanly via list concatenation (`+`).
fn lower_quote_block_lines(
    lines: &[&Spanned<TokenTrees>],
    span: &Span,
) -> Result<Spanned<TokenTree>, Syntax> {
    let mut chunks: Vec<Spanned<TokenTree>> = Vec::new();
    let mut cur_lines: Vec<Spanned<TokenTree>> = Vec::new();

    for line in lines {
        if let Some(splice_expr) = extract_line_splice(&line.item)? {
            if !cur_lines.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_lines), span));
            }
            chunks.push(splice_expr);
        } else {
            cur_lines.push(lower_quote_seq(&line.item, &line.span)?);
        }
    }

    if !cur_lines.is_empty() || chunks.is_empty() {
        chunks.push(make_quoted_list_literal(cur_lines, span));
    }

    if chunks.len() == 1 {
        Ok(chunks.pop().unwrap())
    } else {
        let mut concat = Vec::with_capacity(chunks.len() * 2 - 1);
        for (idx, chunk) in chunks.into_iter().enumerate() {
            if idx > 0 {
                concat.push(Spanned::new(TokenTree::Op("+".to_string()), span.clone()));
            }
            concat.push(chunk);
        }
        Ok(Spanned::new(TokenTree::Form(concat), span.clone()))
    }
}

/// Lowers the argument of `quote <tree>` into a runtime KikkoScript expression
/// constructing a `TokenTree` value with `$var` / `$(expr)` unquoting,
/// `..$list` / `..$(expr)` splicing (both inline tokens and whole block lines),
/// and `$$` literal `$` escaping.
///
/// Delimiters map uniformly 1-to-1 to their `TokenTree` constructors:
/// - `quote { ... }` always yields `Block [[...], ...]` (regardless of line count),
/// - `quote ( ... )` always yields `Form [...]`,
/// - `quote [ ... ]` always yields `List [...]`,
/// - `quote atom` (such as `quote $$` or `quote foo`) yields that single token.
fn lower_quote_root(arg: &Spanned<TokenTree>, span: &Span) -> Result<Spanned<TokenTree>, Syntax> {
    match &arg.item {
        TokenTree::Block(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            if non_empty.is_empty() {
                return Ok(make_tag_app(
                    "Block",
                    make_quoted_list_literal(Vec::new(), span),
                    span,
                ));
            }
            let block_expr = lower_quote_block_lines(&non_empty, span)?;
            Ok(make_tag_app("Block", block_expr, span))
        }
        TokenTree::Form(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("Form", seq_expr, span))
        }
        TokenTree::List(items) => {
            let seq_expr = lower_quote_seq(items, &arg.span)?;
            Ok(make_tag_app("List", seq_expr, span))
        }
        _ => lower_quote_node(arg),
    }
}

fn lower_unquote_target(tok: &Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
    match &tok.item {
        TokenTree::Iden(_) | TokenTree::Form(_) => Ok(tok.clone()),
        other => Err(Syntax::error(
            &format!(
                "Expected identifier or `(expr)` after `$` inside `quote`, found {}",
                other
            ),
            &tok.span,
        )),
    }
}

/// Lowers a sequence of tokens inside a quoted `Form`, `List`, or `Block` line
/// into an expression evaluating to `[TokenTree]`, joining literal chunks and
/// `..$list` splice expressions with `+`.
fn lower_quote_seq(tokens: &[Spanned<TokenTree>], span: &Span) -> Result<Spanned<TokenTree>, Syntax> {
    let mut chunks: Vec<Spanned<TokenTree>> = Vec::new();
    let mut cur_items: Vec<Spanned<TokenTree>> = Vec::new();
    let mut i = 0;

    while i < tokens.len() {
        // List splice: `..$var` or `..$(expr)`
        if matches!(&tokens[i].item, TokenTree::Op(op) if op == "..$") {
            let Some(target) = tokens.get(i + 1) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `..$` splice inside `quote`",
                    &tokens[i].span,
                ));
            };
            if !cur_items.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_items), span));
            }
            chunks.push(lower_unquote_target(target)?);
            i += 2;
            continue;
        }
        if matches!(&tokens[i].item, TokenTree::Op(op) if op == "..")
            && tokens
                .get(i + 1)
                .is_some_and(|t| matches!(&t.item, TokenTree::Op(op) if op == "$"))
        {
            let Some(target) = tokens.get(i + 2) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `..$` splice inside `quote`",
                    &tokens[i].span,
                ));
            };
            if !cur_items.is_empty() {
                chunks.push(make_quoted_list_literal(core::mem::take(&mut cur_items), span));
            }
            chunks.push(lower_unquote_target(target)?);
            i += 3;
            continue;
        }

        // Literal dollar escape: `$$` emits `Op "$"`
        if matches!(&tokens[i].item, TokenTree::Op(op) if op == "$$") {
            let sp = &tokens[i].span;
            cur_items.push(make_tag_app(
                "Op",
                Spanned::new(TokenTree::Lit(Lit::String("$".to_string())), sp.clone()),
                sp,
            ));
            i += 1;
            continue;
        }

        // Single-node unquote: `$var` or `$(expr)`
        if matches!(&tokens[i].item, TokenTree::Op(op) if op == "$") {
            let Some(target) = tokens.get(i + 1) else {
                return Err(Syntax::error(
                    "Expected identifier or `(expr)` after `$` unquote inside `quote`",
                    &tokens[i].span,
                ));
            };
            cur_items.push(lower_unquote_target(target)?);
            i += 2;
            continue;
        }

        cur_items.push(lower_quote_node(&tokens[i])?);
        i += 1;
    }

    if !cur_items.is_empty() || chunks.is_empty() {
        chunks.push(make_quoted_list_literal(cur_items, span));
    }

    if chunks.len() == 1 {
        Ok(chunks.pop().unwrap())
    } else {
        let mut concat = Vec::with_capacity(chunks.len() * 2 - 1);
        for (idx, chunk) in chunks.into_iter().enumerate() {
            if idx > 0 {
                concat.push(Spanned::new(TokenTree::Op("+".to_string()), span.clone()));
            }
            concat.push(chunk);
        }
        Ok(Spanned::new(TokenTree::Form(concat), span.clone()))
    }
}

fn lower_quote_node(node: &Spanned<TokenTree>) -> Result<Spanned<TokenTree>, Syntax> {
    let sp = &node.span;
    match &node.item {
        TokenTree::Iden(s) => Ok(make_tag_app(
            "Iden",
            Spanned::new(TokenTree::Lit(Lit::String(s.clone())), sp.clone()),
            sp,
        )),
        TokenTree::Label(s) => Ok(make_tag_app(
            "Label",
            Spanned::new(TokenTree::Lit(Lit::String(s.clone())), sp.clone()),
            sp,
        )),
        TokenTree::Op(s) => {
            let rendered = if s == "$$" {
                "$".to_string()
            } else {
                s.clone()
            };
            Ok(make_tag_app(
                "Op",
                Spanned::new(TokenTree::Lit(Lit::String(rendered)), sp.clone()),
                sp,
            ))
        }
        TokenTree::Lit(lit) => Ok(make_tag_app(
            "Lit",
            Spanned::new(TokenTree::Lit(lit.clone()), sp.clone()),
            sp,
        )),
        TokenTree::Form(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("Form", seq, sp))
        }
        TokenTree::List(items) => {
            let seq = lower_quote_seq(items, sp)?;
            Ok(make_tag_app("List", seq, sp))
        }
        TokenTree::Block(lines) => {
            let non_empty: Vec<&Spanned<TokenTrees>> =
                lines.iter().filter(|l| !l.item.is_empty()).collect();
            let block_expr = lower_quote_block_lines(&non_empty, sp)?;
            Ok(make_tag_app("Block", block_expr, sp))
        }
    }
}
