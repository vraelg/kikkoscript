//! Incremental persistent evaluation [`Session`] for REPLs and interactive
//! Rust hosts.
//!
//! Unlike naive source-replay REPLs, [`Session`] evaluates each definition
//! **once**, persists its resulting [`Data`] values, mutable binding flags,
//! algebraic effect handles (preserving generative [`EffectId`](crate::common::effect::EffectId)s),
//! and compiled compile-time macros ([`MacroModule`]) across prompts, and
//! supports Lisp-style interactive condition & restart recovery via
//! [`ResumeSignal`].

use core::fmt;

use crate::{
    common::{
        closure::Closure,
        data::Data,
        effect::Effect as RaisedEffect,
        lit::Lit,
        ty::{EffectRow, FieldRow, InferredType, RowVarId, Scheme, Ty, TyVarId},
        Source, Spanned,
    },
    compat::*,
    compiler::{
        compile_session_wrapper, typecheck_ast, Expander, Lexer, MacroModule, Parser, Reader,
        Syntax,
    },
    construct::{
        symbol::SharedSymbol,
        tree::{Base, Pattern, TypeDeclBody, UseItems, AST},
    },
    prelude::{build_combined_std_source, prelude_source, tokens_std_needs, StdNeeds},
    vm::{
        fiber::{Fiber, ResumeSignal, Step},
        trace::Trace,
    },
};

/// Error produced while compiling or evaluating a snippet inside a [`Session`].
#[derive(Debug)]
pub enum SessionError {
    Syntax(Syntax),
    Trace(Trace),
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SessionError::Syntax(s) => write!(f, "{}", s),
            SessionError::Trace(t) => write!(f, "{}", t),
        }
    }
}

impl core::error::Error for SessionError {}

impl From<Syntax> for SessionError {
    fn from(s: Syntax) -> Self {
        SessionError::Syntax(s)
    }
}

impl From<Trace> for SessionError {
    fn from(t: Trace) -> Self {
        SessionError::Trace(t)
    }
}

/// Persistent incremental evaluation environment holding evaluated top-level
/// bindings, explicit `mut` tracking, and compiled compile-time macros.
#[derive(Debug, Clone, Default)]
pub struct Session {
    values: BTreeMap<String, Data>,
    mutable_names: HashSet<String>,
    macros: MacroModule,
    /// Committed declaration prompt sources containing `type`, `trait`, `impl`,
    /// or constrained polymorphic function definitions, re-parsed into each
    /// prompt's symbol table when static trait elaboration is needed.
    decl_sources: Vec<Arc<Source>>,
    /// Maps declared ADT constructor names (`"Boxed-Val"`) to their ADT name (`"Boxed"`).
    adt_ctors: HashMap<String, String>,
    /// Trait and trait-method names currently declared in the session.
    trait_bound_names: HashSet<String>,
    /// Constrained polymorphic function names persisted across prompts.
    constrained_fn_names: HashSet<String>,
    /// Whether any boundary contract (`type T = Base where ...`) or `opaque type`
    /// has been declared in this session.
    has_persisted_contracts: bool,
    /// Polymorphic schemes for persisted prelude functions so static trait and
    /// boundary-contract elaboration preserves full polymorphism across calls.
    env_schemes: HashMap<String, Scheme>,
    /// Committed declaration sources kept purely for zero-execution static
    /// `:type` inference across prompts, paired with the live top-level
    /// function name when the prompt was a single pure function definition.
    type_history: Vec<(Option<String>, Arc<Source>)>,
    /// Names populated by the built-in prelude or lazy `std` modules (excluded
    /// from [`Session::user_bindings`] unless shadowed by user code).
    prelude_names: HashSet<String>,
    /// Ordered pure single-statement top-level user function definitions
    /// (`f = pat -> ...`) tracked so redefining `f` automatically rebinds
    /// dependent REPL functions without replaying any side effects.
    live_fn_defs: Vec<(String, Arc<Source>)>,
    /// Re-entrancy guard while rebinding dependent functions after a live
    /// function redefinition.
    rebind_in_progress: bool,
}

impl Session {
    /// Creates an empty [`Session`] without the standard prelude.
    pub fn new() -> Self {
        Session::default()
    }

    /// Creates a [`Session`] with KikkoScript's built-in standard prelude
    /// compiled and evaluated once into the persistent environment.
    ///
    /// Under `feature = "std"`, clones an immutable `OnceLock`-cached post-prelude
    /// snapshot in microseconds instead of re-compiling and re-running `prelude.kk`.
    pub fn with_prelude() -> Result<Self, SessionError> {
        #[cfg(feature = "std")]
        {
            use std::sync::OnceLock;
            static PRELUDE_SESSION: OnceLock<Box<Session>> = OnceLock::new();
            let cached = PRELUDE_SESSION.get_or_init(|| {
                let mut session = Session::new();
                session
                    .eval_source(prelude_source(), |eff, _| {
                        if eff.is_warning() {
                            Ok(ResumeSignal::Value(Data::Unit))
                        } else {
                            Err(eff.format_unhandled())
                        }
                    })
                    .expect("built-in prelude.kk must evaluate cleanly into Session");
                session.env_schemes = crate::prelude::prelude_binding_schemes();
                session.prelude_names = session.values.keys().cloned().collect();
                session.live_fn_defs.clear();
                Box::new(session)
            });
            return Ok((**cached).clone());
        }

        #[cfg(not(feature = "std"))]
        {
            let mut session = Session::new();
            session.eval_source(prelude_source(), |eff, _| {
                if eff.is_warning() {
                    Ok(ResumeSignal::Value(Data::Unit))
                } else {
                    Err(eff.format_unhandled())
                }
            })?;
            session.env_schemes = crate::prelude::prelude_binding_schemes();
            session.prelude_names = session.values.keys().cloned().collect();
            session.live_fn_defs.clear();
            Ok(session)
        }
    }

    #[cfg(feature = "std")]
    fn cached_std_session(needs: StdNeeds) -> &'static Session {
        use std::sync::OnceLock;
        static STD_SESSIONS: [OnceLock<Box<Session>>; 16] = [
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
        ];
        STD_SESSIONS[needs.cache_slot()].get_or_init(|| {
            let mut session = Session::with_prelude()
                .expect("built-in prelude.kk must evaluate cleanly into Session");
            if needs.any() {
                let std_src = build_combined_std_source(needs);
                let std_tokens = Lexer::lex(Arc::clone(&std_src))
                    .expect("built-in std module must lex cleanly");
                let mut default_handler = |eff: RaisedEffect, _: &Session| {
                    if eff.is_warning() {
                        Ok(ResumeSignal::Value(Data::Unit))
                    } else {
                        Err(eff.format_unhandled())
                    }
                };
                session
                    .eval_tokens_inner(std_src, std_tokens, None, None, &mut default_handler)
                    .expect("built-in std module must evaluate cleanly into Session");
            }
            Box::new(session)
        })
    }

    fn loaded_std_needs(&self) -> StdNeeds {
        match self.values.get("std") {
            Some(Data::Record(rec)) => StdNeeds {
                concurrency: rec.contains_key("concurrency"),
                json: rec.contains_key("json"),
                par: rec.contains_key("par"),
                os: rec.contains_key("os"),
            },
            _ => StdNeeds::default(),
        }
    }

    /// Clears all persisted values, mutable bindings, and macros.
    pub fn clear(&mut self) {
        self.values.clear();
        self.mutable_names.clear();
        self.macros = MacroModule::default();
        self.decl_sources.clear();
        self.adt_ctors.clear();
        self.trait_bound_names.clear();
        self.constrained_fn_names.clear();
        self.has_persisted_contracts = false;
        self.env_schemes.clear();
        self.type_history.clear();
        self.prelude_names.clear();
        self.live_fn_defs.clear();
        self.rebind_in_progress = false;
    }

    /// Resets this session back to a clean standard prelude environment.
    pub fn reset_with_prelude(&mut self) -> Result<(), SessionError> {
        *self = Session::with_prelude()?;
        Ok(())
    }

    /// Returns the persisted top-level runtime bindings.
    pub fn values(&self) -> &BTreeMap<String, Data> {
        &self.values
    }

    /// Returns sorted user-defined top-level binding names (excluding built-in
    /// prelude and lazy `std` bindings unless shadowed by user code).
    pub fn user_bindings(&self) -> Vec<String> {
        self.values
            .keys()
            .filter(|name| !self.prelude_names.contains(*name))
            .cloned()
            .collect()
    }

    /// Returns `true` if `name` is currently bound as a mutable (`mut`) session
    /// binding.
    pub fn is_mutable(&self, name: &str) -> bool {
        self.mutable_names.contains(name)
    }

    /// Returns the persisted compile-time macros and module macro exports.
    pub fn macros(&self) -> &MacroModule {
        &self.macros
    }

    /// Purely evaluates a snippet string, persisting any top-level bindings and
    /// macros. Advisory `warn` conditions auto-resume with `()`; unhandled
    /// effects or serious conditions return a [`SessionError::Trace`].
    pub fn eval_str(&mut self, code: &str) -> Result<Data, SessionError> {
        self.eval_source(Source::source(code), |eff, _| {
            if eff.is_warning() {
                Ok(ResumeSignal::Value(Data::Unit))
            } else {
                Err(eff.format_unhandled())
            }
        })
    }

    /// Evaluates an expression against this session's current bindings and
    /// macros **without** mutating the session state. Useful for evaluating
    /// interactive restart arguments inside a condition debugger prompt.
    pub fn eval_expr_readonly(&self, code: &str) -> Result<Data, SessionError> {
        let mut sandbox = self.clone();
        sandbox.eval_str(code)
    }

    /// Statically infers the Hindley-Milner + Rémy row + effect-row type of
    /// `expr` in the context of this session’s persisted bindings and macros
    /// **without** executing any runtime code.
    pub fn type_of(&self, expr: &str) -> Result<InferredType, SessionError> {
        self.typecheck_with_tail(None, Source::source(expr))
    }

    fn typecheck_with_tail(
        &self,
        replace_live_fn: Option<&str>,
        tail_src: Arc<Source>,
    ) -> Result<InferredType, SessionError> {
        let expr_toks = Lexer::lex(tail_src)?;
        let req_std = tokens_std_needs(&expr_toks);
        let cur_std = self.loaded_std_needs();
        let added_std = StdNeeds {
            concurrency: req_std.concurrency && !cur_std.concurrency,
            json: req_std.json && !cur_std.json,
            par: req_std.par && !cur_std.par,
            os: req_std.os && !cur_std.os,
        };
        let combined_std = StdNeeds {
            concurrency: req_std.concurrency || cur_std.concurrency,
            json: req_std.json || cur_std.json,
            par: req_std.par || cur_std.par,
            os: req_std.os || cur_std.os,
        };

        let mut symbols: HashMap<String, SharedSymbol> = HashMap::new();
        let mut macro_env = MacroModule::default();
        let mut stmts: Vec<Spanned<AST>> = Vec::new();
        let mut shadow_id = 0usize;
        let mut injected_std = false;

        for (live_fn_name, hist_src) in &self.type_history {
            let is_std_hist = matches!(
                hist_src.path_display().as_str(),
                "<std>" | "<std.concurrency>" | "<std.json>" | "<std.par>" | "<std.os>"
            );
            if added_std.any() && is_std_hist {
                if !injected_std {
                    injected_std = true;
                    let std_toks = Lexer::lex(build_combined_std_source(combined_std))?;
                    let std_tree = Reader::read(std_toks)?;
                    let (std_expanded, _) = Expander::expand_with_env(std_tree, &macro_env)?;
                    let std_parsed = Parser::parse_with_symbols(std_expanded, &mut symbols)?;
                    match std_parsed.item {
                        AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
                        other => stmts.push(Spanned::new(other, std_parsed.span)),
                    }
                }
                continue;
            }
            if let Some(fname) = live_fn_name {
                // Redefining a top-level function in a REPL replaces the prior
                // function binding rather than closing over it recursively.
                // Retain a tombstone key so `symbols.len()` stays monotonic and
                // newly interned SharedSymbols never collide with earlier ones.
                if let Some(old_sym) = symbols.remove(fname) {
                    symbols.insert(format!("{}#shadow{}", fname, shadow_id), old_sym);
                    shadow_id += 1;
                }
            }
            let toks = Lexer::lex(Arc::clone(hist_src))?;
            let tree = Reader::read(toks)?;
            let (expanded, new_macs) = Expander::expand_with_env(tree, &macro_env)?;
            merge_macro_module(&mut macro_env, new_macs);
            let parsed = Parser::parse_with_symbols(expanded, &mut symbols)?;
            match parsed.item {
                AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
                other => stmts.push(Spanned::new(other, parsed.span)),
            }
        }

        if let Some(fname) = replace_live_fn {
            if let Some(old_sym) = symbols.remove(fname) {
                symbols.insert(format!("{}#shadow{}", fname, shadow_id), old_sym);
            }
        }

        if added_std.any() && !injected_std {
            let std_toks = Lexer::lex(build_combined_std_source(combined_std))?;
            let std_tree = Reader::read(std_toks)?;
            let (std_expanded, _) = Expander::expand_with_env(std_tree, &macro_env)?;
            let std_parsed = Parser::parse_with_symbols(std_expanded, &mut symbols)?;
            match std_parsed.item {
                AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
                other => stmts.push(Spanned::new(other, std_parsed.span)),
            }
        }
        let expr_tree = Reader::read(expr_toks)?;
        let (expr_expanded, _) = Expander::expand_with_env(expr_tree, &macro_env)?;
        let expr_ast = Parser::parse_with_symbols(expr_expanded, &mut symbols)?;
        let expr_span = expr_ast.span.clone();
        match expr_ast.item {
            AST::Base(Base::Block(mut s)) => stmts.append(&mut s),
            other => stmts.push(Spanned::new(other, expr_ast.span)),
        }

        let combined = Spanned::new(AST::Base(Base::Block(stmts)), expr_span);
        Ok(typecheck_ast(combined, symbols)?)
    }

    /// Compiles and evaluates `source` incrementally against this session,
    /// delegating any yielded effects or conditions to `on_effect` (which
    /// receives a read-only reference to `&Session` and may reply with either
    /// [`ResumeSignal::Value`] or [`ResumeSignal::InvokeRestart`]).
    ///
    /// If compilation fails or evaluation aborts with an error, the session's
    /// persisted state remains completely unchanged.
    pub fn eval_source<F>(&mut self, source: Arc<Source>, mut on_effect: F) -> Result<Data, SessionError>
    where
        F: FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    {
        self.eval_source_entry(source, None, None, &mut on_effect)
    }

    pub(crate) fn eval_source_with_limits_and_floats<F>(
        &mut self,
        source: Arc<Source>,
        step_budget: usize,
        max_frames: usize,
        float_spans: Option<Arc<HashSet<(usize, usize, usize)>>>,
        mut on_effect: F,
    ) -> Result<Data, SessionError>
    where
        F: FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    {
        self.eval_source_entry(source, Some((step_budget, max_frames)), float_spans, &mut on_effect)
    }

    fn eval_source_entry(
        &mut self,
        source: Arc<Source>,
        limits: Option<(usize, usize)>,
        float_spans: Option<Arc<HashSet<(usize, usize, usize)>>>,
        on_effect: &mut dyn FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    ) -> Result<Data, SessionError> {
        let tokens = Lexer::lex(Arc::clone(&source))?;
        let is_builtin_std = matches!(
            source.path_display().as_str(),
            "<prelude>" | "<std>" | "<std.concurrency>" | "<std.json>" | "<std.par>" | "<std.os>"
        );
        let req_std = if is_builtin_std {
            StdNeeds::default()
        } else {
            tokens_std_needs(&tokens)
        };
        let cur_std = self.loaded_std_needs();
        let added_std = StdNeeds {
            concurrency: req_std.concurrency && !cur_std.concurrency,
            json: req_std.json && !cur_std.json,
            par: req_std.par && !cur_std.par,
            os: req_std.os && !cur_std.os,
        };
        let rollback_snapshot = if added_std.any() {
            Some(self.clone())
        } else {
            None
        };
        if added_std.any() {
            let target_std = StdNeeds {
                concurrency: req_std.concurrency || cur_std.concurrency,
                json: req_std.json || cur_std.json,
                par: req_std.par || cur_std.par,
                os: req_std.os || cur_std.os,
            };
            let singles = [
                (
                    added_std.concurrency,
                    StdNeeds {
                        concurrency: true,
                        json: false,
                        par: false,
                        os: false,
                    },
                ),
                (
                    added_std.json,
                    StdNeeds {
                        concurrency: false,
                        json: true,
                        par: false,
                        os: false,
                    },
                ),
                (
                    added_std.par,
                    StdNeeds {
                        concurrency: false,
                        json: false,
                        par: true,
                        os: false,
                    },
                ),
                (
                    added_std.os,
                    StdNeeds {
                        concurrency: false,
                        json: false,
                        par: false,
                        os: true,
                    },
                ),
            ];
            let mut merged_std_fields: BTreeMap<String, Data> = match self.values.get("std") {
                Some(Data::Record(rec)) => {
                    rec.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
                }
                _ => BTreeMap::new(),
            };
            #[cfg(feature = "std")]
            {
                // Diff each single-submodule snapshot against the pure baseline
                // prelude snapshot so user-shadowed prelude names (or bare
                // `Session::new()` sessions) are never overwritten by prelude
                // bindings while new std top-level items (e.g. `Par-Map`) and
                // `std.*` subfields are merged cleanly without touching existing
                // submodules' generative `EffectId`s.
                let base_prelude = Self::cached_std_session(StdNeeds::default());
                for (needed, single_need) in singles {
                    if !needed {
                        continue;
                    }
                    let cached = Self::cached_std_session(single_need);
                    if let Some(Data::Record(std_rec)) = cached.values.get("std") {
                        for (sub_k, sub_v) in std_rec.iter() {
                            merged_std_fields.insert(sub_k.clone(), sub_v.clone());
                        }
                    }
                    for (k, v) in &cached.values {
                        if k != "std"
                            && !base_prelude.values.contains_key(k)
                            && !self.values.contains_key(k)
                        {
                            self.values.insert(k.clone(), v.clone());
                            self.prelude_names.insert(k.clone());
                        }
                    }
                    for decl in &cached.decl_sources {
                        let is_base = base_prelude
                            .decl_sources
                            .iter()
                            .any(|b| b.contents == decl.contents);
                        if !is_base
                            && !self.decl_sources.iter().any(|d| d.contents == decl.contents)
                        {
                            self.decl_sources.push(Arc::clone(decl));
                        }
                    }
                    for (ctor, adt_name) in &cached.adt_ctors {
                        if !base_prelude.adt_ctors.contains_key(ctor) {
                            self.adt_ctors.insert(ctor.clone(), adt_name.clone());
                        }
                    }
                }
            }
            #[cfg(not(feature = "std"))]
            {
                let mut default_handler = |eff: RaisedEffect, _: &Session| {
                    if eff.is_warning() {
                        Ok(ResumeSignal::Value(Data::Unit))
                    } else {
                        Err(eff.format_unhandled())
                    }
                };
                // Evaluate newly requested std submodules inside an isolated
                // fresh prelude session so user-shadowed prelude helpers never
                // break stdlib compilation or leak into `user_bindings()`.
                let base_prelude = Session::with_prelude()?;
                for (needed, single_need) in singles {
                    if !needed {
                        continue;
                    }
                    let mut isolated = base_prelude.clone();
                    let std_src = build_combined_std_source(single_need);
                    let std_tokens = Lexer::lex(Arc::clone(&std_src))?;
                    isolated.eval_tokens_inner(
                        std_src,
                        std_tokens,
                        None,
                        None,
                        &mut default_handler,
                    )?;
                    if let Some(Data::Record(std_rec)) = isolated.values.get("std") {
                        for (sub_k, sub_v) in std_rec.iter() {
                            merged_std_fields.insert(sub_k.clone(), sub_v.clone());
                        }
                    }
                    for (k, v) in &isolated.values {
                        if k != "std"
                            && !base_prelude.values.contains_key(k)
                            && !self.values.contains_key(k)
                        {
                            self.values.insert(k.clone(), v.clone());
                            self.prelude_names.insert(k.clone());
                        }
                    }
                    for decl in &isolated.decl_sources {
                        let is_base = base_prelude
                            .decl_sources
                            .iter()
                            .any(|b| b.contents == decl.contents);
                        if !is_base
                            && !self.decl_sources.iter().any(|d| d.contents == decl.contents)
                        {
                            self.decl_sources.push(Arc::clone(decl));
                        }
                    }
                    for (ctor, adt_name) in &isolated.adt_ctors {
                        if !base_prelude.adt_ctors.contains_key(ctor) {
                            self.adt_ctors.insert(ctor.clone(), adt_name.clone());
                        }
                    }
                }
            }
            self.values
                .insert("std".to_string(), Data::record(merged_std_fields));
            self.prelude_names.insert("std".to_string());
            // Replace any prior `<std*>` type_history entry IN PLACE with the unified
            // combined std source so `effect Par-Map` / `type Json` are never duplicated
            // and stay ahead of all earlier user prompts that referenced `std`.
            let insert_idx = self
                .type_history
                .iter()
                .position(|(_, src)| {
                    matches!(
                        src.path_display().as_str(),
                        "<std>" | "<std.concurrency>" | "<std.json>" | "<std.par>" | "<std.os>"
                    )
                })
                .unwrap_or(self.type_history.len());
            self.type_history.retain(|(_, src)| {
                !matches!(
                    src.path_display().as_str(),
                    "<std>" | "<std.concurrency>" | "<std.json>" | "<std.par>" | "<std.os>"
                )
            });
            let clamped = insert_idx.min(self.type_history.len());
            self.type_history
                .insert(clamped, (None, build_combined_std_source(target_std)));
        }
        let res = self.eval_tokens_inner(source, tokens, limits, float_spans, on_effect);
        if res.is_err() {
            if let Some(prev) = rollback_snapshot {
                *self = prev;
            }
        }
        res
    }

    #[inline(never)]
    fn eval_tokens_inner(
        &mut self,
        source: Arc<Source>,
        tokens: Spanned<crate::construct::token::Tokens>,
        limits: Option<(usize, usize)>,
        float_spans: Option<Arc<HashSet<(usize, usize, usize)>>>,
        on_effect: &mut dyn FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    ) -> Result<Data, SessionError> {
        let tree = Reader::read(tokens)?;
        let (expanded, new_macros) = Expander::expand_with_env(tree, &self.macros)?;

        let mut symbols: HashMap<String, SharedSymbol> = HashMap::new();
        let user_ast = Parser::parse_with_symbols(expanded, &mut symbols)?;
        let user_span = user_ast.span.clone();

        let raw_stmts = match user_ast.item {
            AST::Base(Base::Block(stmts)) => stmts,
            other => vec![Spanned::new(other, user_ast.span)],
        };

        // Purely macro-only or comment-only input: persist macros and finish.
        if raw_stmts.is_empty() {
            if !new_macros.is_empty() {
                self.type_history.push((None, source));
            }
            merge_macro_module(&mut self.macros, new_macros);
            return Ok(Data::Unit);
        }

        let single_stmt = raw_stmts.len() == 1;

        // Expand any top-level `use <persisted_mod>.{..}` wildcards against the
        // persisted `Data::Record` keys so wildcard imports work across prompts.
        let mut stmts = Vec::with_capacity(raw_stmts.len());
        for stmt in raw_stmts {
            stmts.push(self.expand_persisted_wildcard_use(stmt, &mut symbols));
        }

        // Map SharedSymbol -> name for collecting newly bound top-level names.
        let sym_to_name: HashMap<SharedSymbol, String> =
            symbols.iter().map(|(k, v)| (*v, k.clone())).collect();

        // Collect newly bound top-level variables (`name -> is_mut`) and detect
        // top-level recursive function redefinitions (`f = pat -> ...` or
        // `f: T = pat -> ...`).
        let mut newly_bound: BTreeMap<String, bool> = BTreeMap::new();
        let mut top_level_lambda_defs: HashSet<String> = HashSet::new();
        let mut new_adt_ctors: Vec<(String, String)> = Vec::new();
        let mut new_trait_names: Vec<String> = Vec::new();
        let mut introduced_decls = false;
        let mut prompt_has_traits = false;
        let mut prompt_has_contracts = false;

        for stmt in &stmts {
            match &stmt.item {
                AST::Base(Base::Assign(pat, rhs)) => {
                    let mut unwrapped = &pat.item;
                    while let Pattern::Typed(inner, _) = unwrapped {
                        unwrapped = &inner.item;
                    }
                    if let (Pattern::Symbol(sym), AST::Lambda(_)) = (unwrapped, &rhs.item) {
                        if let Some(name) = sym_to_name.get(sym) {
                            top_level_lambda_defs.insert(name.clone());
                        }
                    }
                    collect_pattern_names(&pat.item, &sym_to_name, false, &mut newly_bound);
                }
                AST::Base(Base::DeclareMut(pat, _)) => {
                    collect_pattern_names(&pat.item, &sym_to_name, true, &mut newly_bound);
                }
                AST::Base(Base::Effect(_, name)) => {
                    newly_bound.insert(name.clone(), false);
                }
                AST::Base(Base::EffectAlias(_, _)) => {
                    introduced_decls = true;
                }
                AST::Base(Base::Trait(decl)) => {
                    introduced_decls = true;
                    prompt_has_traits = true;
                    new_trait_names.push(decl.name.clone());
                    for m in &decl.methods {
                        new_trait_names.push(m.name.clone());
                    }
                }
                AST::Base(Base::TypeDecl(td)) => {
                    introduced_decls = true;
                    if td.is_opaque
                        || matches!(
                            td.body,
                            TypeDeclBody::Contract { .. }
                                | TypeDeclBody::Record {
                                    contract: Some(_),
                                    ..
                                }
                        )
                    {
                        prompt_has_traits = true;
                        prompt_has_contracts = true;
                    }
                    if let TypeDeclBody::Adt(variants) = &td.body {
                        for v in variants {
                            new_adt_ctors.push((v.name.clone(), td.name.clone()));
                        }
                    }
                }
                AST::Base(Base::Impl(_)) => {
                    introduced_decls = true;
                    prompt_has_traits = true;
                }
                AST::Base(Base::Use(spec)) => {
                    if let UseItems::Named(entries) = &spec.items {
                        for (_, local_sym) in entries {
                            if let Some(name) = sym_to_name.get(&local_sym.item) {
                                newly_bound.insert(name.clone(), false);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Re-parse persisted `type`, `trait`, `impl`, and constrained function
        // declarations directly into this prompt's `symbols` table when static
        // traits are active so SharedSymbols never alias across prompts.
        let needs_trait_context = prompt_has_traits
            || !self.trait_bound_names.is_empty()
            || self.has_persisted_contracts;
        let mut hist_type_decls: Vec<Spanned<AST>> = Vec::new();
        let mut hist_trait_and_impl_decls: Vec<Spanned<AST>> = Vec::new();
        if needs_trait_context && !self.decl_sources.is_empty() {
            let mut hist_impl_counter = 0usize;
            let mut hist_contract_counter = 0usize;
            for decl_src in &self.decl_sources {
                let d_toks = Lexer::lex(Arc::clone(decl_src))?;
                let d_tree = Reader::read(d_toks)?;
                let (d_expanded, _) = Expander::expand_with_env(d_tree, &self.macros)?;
                let d_ast = Parser::parse_with_symbols(d_expanded, &mut symbols)?;
                let d_stmts = match d_ast.item {
                    AST::Base(Base::Block(s)) => s,
                    other => vec![Spanned::new(other, d_ast.span)],
                };
                let d_sym_to_name: HashMap<SharedSymbol, String> =
                    symbols.iter().map(|(k, v)| (*v, k.clone())).collect();
                for s in d_stmts {
                    match s.item {
                        AST::Base(Base::TypeDecl(mut td)) => {
                            if let TypeDeclBody::Contract {
                                ref mut check_sym,
                                ref mut check_field_name,
                                ..
                            } = td.body
                            {
                                let uniq_name = format!(
                                    "__contract_{}_hist_{}",
                                    td.name, hist_contract_counter
                                );
                                hist_contract_counter += 1;
                                *check_sym = intern_sym(&mut symbols, &uniq_name);
                                *check_field_name = uniq_name;
                                hist_trait_and_impl_decls
                                    .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s.span));
                            } else if let TypeDeclBody::Record {
                                contract: Some(ref mut c),
                                ..
                            } = td.body
                            {
                                let uniq_name = format!(
                                    "__contract_{}_hist_{}",
                                    td.name, hist_contract_counter
                                );
                                hist_contract_counter += 1;
                                c.check_sym = intern_sym(&mut symbols, &uniq_name);
                                c.check_field_name = uniq_name;
                                hist_trait_and_impl_decls
                                    .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s.span));
                            } else {
                                hist_type_decls
                                    .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s.span));
                            }
                        }
                        AST::Base(Base::Trait(_)) => hist_trait_and_impl_decls.push(s),
                        AST::Base(Base::Impl(mut imp)) => {
                            let uniq_name = format!(
                                "__impl_{}_hist_{}",
                                imp.trait_name, hist_impl_counter
                            );
                            hist_impl_counter += 1;
                            imp.dict_sym = intern_sym(&mut symbols, &uniq_name);
                            imp.dict_field_name = uniq_name;
                            hist_trait_and_impl_decls
                                .push(Spanned::new(AST::Base(Base::Impl(imp)), s.span));
                        }
                        AST::Base(Base::Assign(ref pat, _)) => {
                            let mut unwrapped = &pat.item;
                            while let Pattern::Typed(inner, _) = unwrapped {
                                unwrapped = &inner.item;
                            }
                            if let Pattern::Symbol(psym) = unwrapped {
                                if let Some(name) = d_sym_to_name.get(psym) {
                                    if self.constrained_fn_names.contains(name)
                                        && !top_level_lambda_defs.contains(name)
                                    {
                                        hist_trait_and_impl_decls.push(s);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Build wrapper lambda:
        // `__repl_env -> {
        //     <persisted type decls>
        //     <unpack persisted bindings>
        //     <persisted trait/impl/constrained fn decls>
        //     <user statements>
        //     (__repl_result, { <updated bindings> })
        // }`
        let env_sym = intern_sym(&mut symbols, "__repl_env");
        let res_sym = intern_sym(&mut symbols, "__repl_result");

        let mut wrapper_stmts: Vec<Spanned<AST>> = Vec::new();
        wrapper_stmts.extend(hist_type_decls);
        for name in self.values.keys() {
            // Skip pre-loading names redefined as top-level functions or
            // re-injected as static traits/constrained functions.
            if top_level_lambda_defs.contains(name)
                || (needs_trait_context
                    && (self.trait_bound_names.contains(name)
                        || self.constrained_fn_names.contains(name)))
            {
                continue;
            }
            let var_sym = intern_sym(&mut symbols, name);
            let env_ref = Spanned::new(AST::Base(Base::Symbol(env_sym)), user_span.clone());
            let field_read = Spanned::new(
                AST::Base(Base::field(env_ref, name.clone())),
                user_span.clone(),
            );
            let pat = Spanned::new(Pattern::Symbol(var_sym), user_span.clone());
            let bind_node = if self.mutable_names.contains(name) {
                Base::declare_mut(pat, field_read)
            } else {
                Base::assign(pat, field_read)
            };
            wrapper_stmts.push(Spanned::new(AST::Base(bind_node), user_span.clone()));
        }
        wrapper_stmts.extend(hist_trait_and_impl_decls);

        let last_stmt = stmts.pop().unwrap();
        wrapper_stmts.extend(stmts);

        let last_is_statement = matches!(
            &last_stmt.item,
            AST::Base(
                Base::Assign(_, _)
                    | Base::DeclareMut(_, _)
                    | Base::MutAssign(_, _)
                    | Base::Effect(_, _)
                    | Base::EffectAlias(_, _)
                    | Base::TypeDecl(_)
                    | Base::Trait(_)
                    | Base::Impl(_)
                    | Base::Use(_)
            )
        );
        if last_is_statement {
            wrapper_stmts.push(last_stmt);
            let res_pat = Spanned::new(Pattern::Symbol(res_sym), user_span.clone());
            let unit_expr = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), user_span.clone());
            wrapper_stmts.push(Spanned::new(
                AST::Base(Base::assign(res_pat, unit_expr)),
                user_span.clone(),
            ));
        } else {
            let last_span = last_stmt.span.clone();
            let res_pat = Spanned::new(Pattern::Symbol(res_sym), last_span.clone());
            wrapper_stmts.push(Spanned::new(
                AST::Base(Base::assign(res_pat, last_stmt)),
                last_span,
            ));
        }

        // Export every newly bound name PLUS every previously persisted `mut`
        // variable (in case the snippet mutated it via `:=`).
        let mut export_names_map: BTreeMap<String, ()> = BTreeMap::new();
        for name in newly_bound.keys() {
            if !self.trait_bound_names.contains(name)
                && !new_trait_names.iter().any(|t| t == name)
            {
                export_names_map.insert(name.clone(), ());
            }
        }
        for name in &self.mutable_names {
            export_names_map.insert(name.clone(), ());
        }
        let export_names: Vec<String> = export_names_map.into_keys().collect();

        let mut global_tys = BTreeMap::new();
        if needs_trait_context {
            global_tys.insert(
                "__repl_env".to_string(),
                infer_session_env_ty(&self.values, &self.adt_ctors),
            );
        }
        let (outer_lambda, newly_constrained) = compile_session_wrapper(
            wrapper_stmts,
            export_names,
            env_sym,
            res_sym,
            user_span.clone(),
            symbols,
            &global_tys,
            &self.env_schemes,
            float_spans,
        )?;
        let wrapper_closure = match Fiber::init(Closure::wrap(outer_lambda)).eval()? {
            Data::Closure(c) => *c,
            other => unreachable!("Expected compiled REPL wrapper Closure, found {:?}", other),
        };

        // Evaluate inside a fresh Fiber passing the current persisted record.
        let mut fiber = Fiber::init_call(
            wrapper_closure,
            Data::record(self.values.clone()),
            user_span.clone(),
        );
        if let Some((step_budget, max_frames)) = limits {
            fiber = fiber
                .with_step_budget(step_budget)
                .with_max_frames(max_frames);
        }
        let mut step = fiber.resume_signal(None)?;
        let final_val = loop {
            match step {
                Step::Done(val) => break val,
                Step::Effect(eff) => {
                    let eff_kind = if eff.is_warning() {
                        "Warning"
                    } else if eff.is_condition() {
                        "Condition"
                    } else {
                        "Effect"
                    };
                    let response = match on_effect(eff, self) {
                        Ok(sig) => sig,
                        Err(msg) => {
                            let trace = Trace::error(eff_kind, &msg, vec![user_span.clone()]);
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    };
                    step = fiber.resume_signal(Some(response))?;
                }
            }
        };

        // Commit updated bindings and macros only after clean completion.
        let (result, updated_map) = match final_val {
            Data::Tuple(elems) if elems.len() == 2 => {
                let mut elems = elems.into_vec();
                let rec = match elems.pop().unwrap() {
                    Data::Record(map) => map,
                    other => unreachable!("Expected REPL export Record, found {:?}", other),
                };
                let res = elems.pop().unwrap();
                (res, rec)
            }
            other => unreachable!("Expected REPL (result, exports) Tuple, found {:?}", other),
        };

        let mut newly_constrained_user: Vec<String> = Vec::new();
        for cname in newly_constrained {
            if newly_bound.contains_key(&cname) {
                newly_constrained_user.push(cname);
            }
        }
        for (ctor, adt) in new_adt_ctors {
            self.adt_ctors.insert(ctor, adt);
        }
        for tname in new_trait_names {
            self.trait_bound_names.insert(tname);
        }
        if prompt_has_contracts {
            self.has_persisted_contracts = true;
        }
        let had_decl_to_persist = introduced_decls || !newly_constrained_user.is_empty();
        for cname in newly_constrained_user {
            self.constrained_fn_names.insert(cname);
        }
        if had_decl_to_persist {
            self.decl_sources.push(Arc::clone(&source));
        }

        let introduced_bindings =
            !newly_bound.is_empty() || !new_macros.is_empty() || introduced_decls;
        let pure_live_fn_name = if single_stmt
            && top_level_lambda_defs.len() == 1
            && newly_bound.len() == 1
            && !had_decl_to_persist
            && new_macros.is_empty()
            && !newly_bound.values().next().copied().unwrap_or(true)
        {
            top_level_lambda_defs.iter().next().cloned()
        } else {
            None
        };
        for (k, v) in updated_map.iter() {
            if !self.constrained_fn_names.contains(k) {
                self.values.insert(k.clone(), v.clone());
            }
        }
        let rebound_names: Vec<String> = newly_bound.keys().cloned().collect();
        for (name, is_mut) in newly_bound {
            self.prelude_names.remove(&name);
            if is_mut {
                self.mutable_names.insert(name);
            } else {
                self.mutable_names.remove(&name);
            }
        }
        merge_macro_module(&mut self.macros, new_macros);
        if introduced_bindings {
            self.type_history
                .push((pure_live_fn_name.clone(), Arc::clone(&source)));
        }

        if !self.rebind_in_progress {
            if let Some(fn_name) = pure_live_fn_name {
                if let Some(pos) = self.live_fn_defs.iter().position(|(n, _)| n == &fn_name) {
                    self.live_fn_defs[pos].1 = Arc::clone(&source);
                    let dependents: Vec<(String, Arc<Source>)> = self
                        .live_fn_defs
                        .iter()
                        .filter(|(n, _)| n != &fn_name)
                        .map(|(n, s)| (n.clone(), Arc::clone(s)))
                        .collect();
                    self.rebind_in_progress = true;
                    let mut pure_handler = |eff: RaisedEffect, _: &Session| {
                        if eff.is_warning() {
                            Ok(ResumeSignal::Value(Data::Unit))
                        } else {
                            Err(eff.format_unhandled())
                        }
                    };
                    for (dep_name, dep_src) in dependents {
                        if self
                            .typecheck_with_tail(Some(&dep_name), Arc::clone(&dep_src))
                            .is_ok()
                        {
                            let _ =
                                self.eval_source_entry(dep_src, limits, None, &mut pure_handler);
                        }
                    }
                    self.rebind_in_progress = false;
                } else {
                    self.live_fn_defs.push((fn_name, Arc::clone(&source)));
                }
            } else if !rebound_names.is_empty() {
                self.live_fn_defs
                    .retain(|(n, _)| !rebound_names.iter().any(|r| r == n));
            }
        }

        Ok(result)
    }

    /// Rewrites `use <persisted_mod>[.<seg>]*.{..}` into an explicit named
    /// import using the persisted `Data::Record`'s keys so wildcard imports
    /// work seamlessly across REPL prompts.
    fn expand_persisted_wildcard_use(
        &self,
        stmt: Spanned<AST>,
        symbols: &mut HashMap<String, SharedSymbol>,
    ) -> Spanned<AST> {
        let span = stmt.span.clone();
        match stmt.item {
            AST::Base(Base::Use(mut spec)) if matches!(spec.items, UseItems::Wildcard) => {
                let mut cur = self.values.get(&spec.root_name);
                for seg in &spec.path {
                    cur = match cur {
                        Some(Data::Record(map)) => map.get(&seg.item),
                        _ => None,
                    };
                }
                if let Some(Data::Record(map)) = cur {
                    if !map.is_empty() {
                        let entries = map
                            .keys()
                            .map(|k| {
                                let sym = intern_sym(symbols, k);
                                (k.clone(), Spanned::new(sym, span.clone()))
                            })
                            .collect();
                        spec.items = UseItems::Named(entries);
                    }
                }
                Spanned::new(AST::Base(Base::Use(spec)), span)
            }
            other => Spanned::new(other, span),
        }
    }
}

fn intern_sym(symbols: &mut HashMap<String, SharedSymbol>, name: &str) -> SharedSymbol {
    if let Some(&sym) = symbols.get(name) {
        sym
    } else {
        let sym = SharedSymbol(symbols.len());
        symbols.insert(name.to_owned(), sym);
        sym
    }
}

fn collect_pattern_names(
    pattern: &Pattern<SharedSymbol>,
    sym_to_name: &HashMap<SharedSymbol, String>,
    is_mut: bool,
    out: &mut BTreeMap<String, bool>,
) {
    match pattern {
        Pattern::Symbol(sym) => {
            if let Some(name) = sym_to_name.get(sym) {
                out.insert(name.clone(), is_mut);
            }
        }
        Pattern::Label(_, inner) => collect_pattern_names(&inner.item, sym_to_name, is_mut, out),
        Pattern::Tuple(elems) => {
            for elem in elems {
                collect_pattern_names(&elem.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::List { head, rest } => {
            for elem in head {
                collect_pattern_names(&elem.item, sym_to_name, is_mut, out);
            }
            if let Some(r) = rest {
                collect_pattern_names(&r.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::Record { fields, rest, .. } => {
            for (_, p) in fields {
                collect_pattern_names(&p.item, sym_to_name, is_mut, out);
            }
            if let Some(r) = rest {
                collect_pattern_names(&r.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::Typed(inner, _) => collect_pattern_names(&inner.item, sym_to_name, is_mut, out),
        Pattern::As(alias, inner) => {
            if let Some(name) = sym_to_name.get(&alias.item) {
                out.insert(name.clone(), is_mut);
            }
            collect_pattern_names(&inner.item, sym_to_name, is_mut, out);
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn merge_macro_module(target: &mut MacroModule, incoming: MacroModule) {
    for (k, v) in incoming.macros {
        target.macros.insert(k, v);
    }
    for (k, sub) in incoming.submodules {
        target.submodules.insert(k, sub);
    }
}

/// Derives a template `Ty::Record` describing persisted [`Session`] bindings so
/// static trait resolution works seamlessly on previously bound values (such as
/// `Int`, `String`, records, lists, and declared ADT values) and standard
/// prelude higher-order functions (`map`, `filter`, `fold`, etc.).
fn infer_session_env_ty(
    values: &BTreeMap<String, Data>,
    adt_ctors: &HashMap<String, String>,
) -> Ty {
    let mut fields = BTreeMap::new();
    for (name, val) in values {
        let ty = match name.as_str() {
            "map" => {
                let a = Ty::Var(TyVarId(1));
                let b = Ty::Var(TyVarId(2));
                let f = Ty::Function {
                    arg: Box::new(a.clone()),
                    ret: Box::new(b.clone()),
                    effect: EffectRow::Var(RowVarId(1)),
                };
                Ty::Function {
                    arg: Box::new(Ty::Tuple(vec![f, Ty::List(Box::new(a))])),
                    ret: Box::new(Ty::List(Box::new(b))),
                    effect: EffectRow::Var(RowVarId(1)),
                }
            }
            "filter" => {
                let a = Ty::Var(TyVarId(1));
                let p = Ty::Function {
                    arg: Box::new(a.clone()),
                    ret: Box::new(Ty::Bool),
                    effect: EffectRow::Var(RowVarId(1)),
                };
                Ty::Function {
                    arg: Box::new(Ty::Tuple(vec![p, Ty::List(Box::new(a.clone()))])),
                    ret: Box::new(Ty::List(Box::new(a))),
                    effect: EffectRow::Var(RowVarId(1)),
                }
            }
            "fold" => {
                let acc = Ty::Var(TyVarId(1));
                let a = Ty::Var(TyVarId(2));
                let step = Ty::Function {
                    arg: Box::new(Ty::Tuple(vec![acc.clone(), a.clone()])),
                    ret: Box::new(acc.clone()),
                    effect: EffectRow::Var(RowVarId(1)),
                };
                Ty::Function {
                    arg: Box::new(Ty::Tuple(vec![acc.clone(), step, Ty::List(Box::new(a))])),
                    ret: Box::new(acc),
                    effect: EffectRow::Var(RowVarId(1)),
                }
            }
            _ => infer_data_template_ty(val, adt_ctors),
        };
        fields.insert(name.clone(), ty);
    }
    Ty::Record(FieldRow::from_fields(fields, None))
}

fn infer_data_template_ty(data: &Data, adt_ctors: &HashMap<String, String>) -> Ty {
    match data {
        Data::Unit => Ty::Unit,
        Data::Integer(_) => Ty::Int,
        Data::Float(_) => Ty::Float,
        Data::Rat(_) => Ty::Rat,
        Data::Boolean(_) => Ty::Bool,
        Data::String(_) => Ty::String,
        Data::Keyword(_) => Ty::Keyword,
        Data::Bytes(_) => Ty::Bytes,
        Data::FloatArray(_) => Ty::FloatArray,
        Data::Regex(_) => Ty::Regex,
        Data::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| infer_data_template_ty(e, adt_ctors))
                .collect(),
        ),
        Data::List(elems) => {
            let elem_ty = elems
                .first()
                .map(|e| infer_data_template_ty(e, adt_ctors))
                .unwrap_or(Ty::Var(TyVarId(0)));
            Ty::List(Box::new(elem_ty))
        }
        Data::Record(map) => {
            let fields = map
                .iter()
                .map(|(k, v)| (k.clone(), infer_data_template_ty(v, adt_ctors)))
                .collect();
            Ty::Record(FieldRow::from_fields(fields, None))
        }
        Data::Label(lbl) => {
            if let Some(adt_name) = adt_ctors.get(lbl.0.as_str()) {
                Ty::Named(adt_name.clone(), Vec::new())
            } else {
                Ty::Var(TyVarId(0))
            }
        }
        _ => Ty::Var(TyVarId(0)),
    }
}
