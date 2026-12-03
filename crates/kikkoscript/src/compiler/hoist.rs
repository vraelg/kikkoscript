use std::collections::HashMap;

use crate::{
    common::span::{Span, Spanned},
    compiler::syntax::{Note, Syntax},
    construct::{
        scope::Scope,
        symbol::{SharedSymbol, SymbolTable, UniqueSymbol},
        tree::{
            Base, HandleArm, HandleArmMatch, HandleCapabilities, Lambda, MatchArm, Pattern,
            RestartArm, ScopedHandle, ScopedHandleArm, ScopedLambda, ScopedModule, ScopedRestart,
            UseImport, UseItems, CST, SST,
        },
    },
};

// TODO: hoisting before expansion??
// TODO: hoist labels? how are labels declared? types?

// TODO: add a hoisting method to finalize hoists.

// TODO: keep track of syntax, do hoisting before macro expansion??

// TLDR: shouldn't the scope for types and macros be determined?

// NOTE: two goals:
// 1. replace all same-reference symbols with a unique
// integer 2. Build up a table of which symbols are
// accessible in what scopes.

/// Compile-time export layout of a statically known `mod { ... }` binding,
/// enabling wildcard imports (`use math.{..}`, `use outer.inner.{..}`) and
/// re-exported submodules while preserving 100% static lexical scoping.
#[derive(Debug, Clone)]
struct ModuleShape {
    exports: Vec<(String, SharedSymbol, Option<ModuleShape>)>,
}

impl ModuleShape {
    fn find_field(&self, name: &str) -> Option<ModuleShape> {
        self.exports
            .iter()
            .find(|(field, _, _)| field == name)
            .and_then(|(_, _, sub)| sub.clone())
    }
}

/// Keeps track of:
/// 1. Local and nonlocal variables in each scope.
/// 2. All variables declared.
/// 3. Variables that have been used but not declared.
pub struct Hoister {
    /// The unique local symbols in the current scope.
    scopes: Vec<Scope>,
    /// Maps integers (index in vector) to string
    /// representation of symbol.
    symbol_table: SymbolTable,
    /// Reverse lookup from `SharedSymbol` to its original source name (used
    /// for exporting named bindings from `mod { ... }` scopes).
    shared_names: HashMap<SharedSymbol, String>,
    /// Static export layouts of known module bindings (used for `use m.{..}`).
    module_shapes: HashMap<UniqueSymbol, ModuleShape>,
    /// Keeps track of variables that were referenced before
    /// assignment.
    unresolved_hoists: HashMap<SharedSymbol, Spanned<UniqueSymbol>>,
}

impl Hoister {
    /// Creates a new hoister in a root scope.
    /// Note that the hoister will always have a root scope.
    fn new(symbols: HashMap<String, SharedSymbol>) -> Hoister {
        let shared_names = symbols.into_iter().map(|(k, v)| (v, k)).collect();
        Hoister {
            scopes: vec![Scope::new()],
            symbol_table: SymbolTable::new(),
            shared_names,
            module_shapes: HashMap::new(),
            unresolved_hoists: HashMap::new(),
        }
    }

    /// Simple function that produces a scoped syntax tree (`SST`)
    /// from a `CST`. Replaces all symbols with unique
    /// identifiers; symbols by the same name in
    /// different scopes will get different identifiers.
    /// Also resolves closure captures and closure hoisting.
    pub fn hoist(
        tree: Spanned<CST>,
        symbols: HashMap<String, SharedSymbol>,
    ) -> Result<(Spanned<SST>, Scope), Syntax> {
        let mut hoister = Hoister::new(symbols);

        let sst = hoister.walk(tree)?;
        let scope = hoister.scopes.pop().unwrap();

        if !hoister.unresolved_hoists.is_empty() {
            let num_unresolved = hoister.unresolved_hoists.len();

            let mut error = Syntax::error_no_note(&format!(
                "{} variable{} referenced before assignment",
                num_unresolved,
                if num_unresolved == 1 { "" } else { "s" }
            ));

            // TODO: sort by occurence, earliest first?
            for (symbol, spanned) in hoister.unresolved_hoists.iter() {
                let note = match hoister.shared_names.get(symbol) {
                    Some(name) if name.contains('-') => {
                        let spaced = name.replace('-', " - ");
                        Note::new_with_hint(
                            &format!(
                                "Identifiers support kebab-case (`{}`); put spaces around `-` for subtraction (`{}`)",
                                name, spaced
                            ),
                            &spanned.span,
                        )
                    }
                    _ => Note::new(spanned.span.clone()),
                };
                error = error.add_note(note);
            }

            Err(error)
        } else {
            Ok((sst, scope))
        }
    }

    /// Enters a new scope, called when entering a new
    /// function.
    fn enter_scope(&mut self) {
        self.scopes.push(Scope::new());
    }
    /// Enters an existing scope, called when resolving
    /// variables.
    fn reenter_scope(&mut self, scope: Scope) {
        self.scopes.push(scope)
    }

    /// Exits the current scope, returning it.
    /// If there are no enclosing scopes, returns `None`.
    fn exit_scope(&mut self) -> Option<Scope> {
        if self.scopes.len() == 1 {
            return None;
        }
        if let Some(mut scope) = self.scopes.pop() {
            for local in scope.locals.items() {
                let name = self.symbol_table.name(&local);
                if self.unresolved_hoists.contains_key(&name) {
                    scope.locals.remove(&local);
                }
            }
            Some(scope)
        } else {
            unreachable!("no scopes left on stack?");
        }
    }

    /// Returns the topmost, i.e. local, scope, mutably.
    fn local_scope(&mut self) -> &mut Scope {
        let last = self.scopes.len() - 1;
        &mut self.scopes[last]
    }

    /// Returns the topmost scope immutably.
    fn borrow_local_scope(&self) -> &Scope {
        let last = self.scopes.len() - 1;
        &self.scopes[last]
    }

    /// Walks a `CST` to produce an `SST`.
    /// This is fairly standard - hoisting happens in
    /// `self.assign`, `self.lambda`, and `self.symbol`.
    fn walk(&mut self, tree: Spanned<CST>) -> Result<Spanned<SST>, Syntax> {
        let sst: SST = match tree.item {
            CST::Base(Base::Wildcard) => {
                return Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    &tree.span,
                ));
            }
            CST::Base(Base::Lit(data)) => SST::Base(Base::Lit(data)),
            CST::Base(Base::Symbol(name)) => self.symbol(name, tree.span.clone()),
            CST::Base(Base::Block(block)) => self.block(block)?,
            // A capitalized `Label` resolves to a lexical binding if declared
            // in scope (such as `effect Write`); otherwise it remains an
            // unbound structural nominal tag (such as `Some`, `None`, `Ok`).
            CST::Base(Base::Label(sym, name)) => {
                if let Some(unique) = self
                    .unresolved_hoists
                    .get(&sym)
                    .map(|u| u.item)
                    .or_else(|| self.try_resolve(sym))
                {
                    SST::Base(Base::Symbol(unique))
                } else {
                    SST::Base(Base::Label(UniqueSymbol(0), name))
                }
            }
            CST::Base(Base::Tuple(tuple)) => self.tuple(tuple)?,
            CST::Base(Base::List(items)) => {
                let mut sst_items = Vec::with_capacity(items.len());
                for item in items {
                    sst_items.push(self.walk(item)?);
                }
                SST::Base(Base::List(sst_items))
            }
            CST::Base(Base::Record(fields)) => {
                let mut sst_fields = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    sst_fields.push((name, self.walk(val)?));
                }
                SST::Base(Base::Record(sst_fields))
            }
            CST::Base(Base::Field(rec, name)) => SST::Base(Base::field(self.walk(*rec)?, name)),
            CST::Base(Base::Assign(pattern, expression)) => self.assign(pattern, *expression)?,
            CST::Lambda(Lambda { arg, body }) => self.lambda(arg, *body)?,
            CST::Base(Base::Call(fun, arg)) => self.call(*fun, *arg)?,
            CST::Base(Base::BinOp(op, left, right)) => {
                SST::Base(Base::binop(op, self.walk(*left)?, self.walk(*right)?))
            }
            CST::Base(Base::UnaryOp(op, expr)) => {
                SST::Base(Base::unary_op(op, self.walk(*expr)?))
            }
            CST::Base(Base::If(cond, then_branch, else_branch)) => SST::Base(Base::if_expr(
                self.walk(*cond)?,
                self.walk(*then_branch)?,
                self.walk(*else_branch)?,
            )),
            CST::Base(Base::Match(scrutinee, arms)) => self.match_expr(*scrutinee, arms)?,
            CST::Base(Base::Module(body)) => self.module(*body)?,
            CST::Base(Base::Use(spec)) => self.use_import(spec, tree.span.clone())?,
            CST::Base(Base::Effect(symbol, name)) => {
                let unique = self.resolve_assign(symbol, false);
                SST::Base(Base::Effect(unique, name))
            }
            CST::Base(Base::Raise(expr)) => SST::Base(Base::Raise(Box::new(self.walk(*expr)?))),
            CST::Base(Base::Warn(expr)) => SST::Base(Base::Warn(Box::new(self.walk(*expr)?))),
            CST::Base(Base::Restart { body, arms }) => self.restart_expr(*body, arms)?,
            CST::Base(Base::Handle { body, arms, caps }) => {
                self.handle_expr(*body, arms, caps)?
            }
        };

        return Ok(Spanned::new(sst, tree.span));
    }

    /// Walks a pattern. If `declare` is true, we shadow
    /// variables in existing scopes and creates a new
    /// variable in the local scope.
    fn walk_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        declare: bool,
    ) -> Spanned<Pattern<UniqueSymbol>> {
        let item = match pattern.item {
            Pattern::Wildcard => Pattern::Wildcard,
            Pattern::Symbol(name) => Pattern::Symbol(self.resolve_assign(name, declare)),
            Pattern::Lit(l) => Pattern::Lit(l),
            Pattern::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_pattern(*p, declare)))
            }
            Pattern::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_pattern(c, declare))
                    .collect::<Vec<_>>(),
            ),
            Pattern::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_pattern(c, declare))
                    .collect(),
                rest: rest.map(|r| Box::new(self.walk_pattern(*r, declare))),
            },
            Pattern::Record(fields) => Pattern::Record(
                fields
                    .into_iter()
                    .map(|(k, p)| (k, self.walk_pattern(p, declare)))
                    .collect(),
            ),
            Pattern::Chain(_) => todo!("Chained Patterns not yet implemented"),
        };

        return Spanned::new(item, pattern.span);
    }

    /// Walks a `match` arm pattern, allocating fresh arm-scoped `UniqueSymbol`s
    /// that shadow outer bindings only for the duration of this arm.
    fn walk_match_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Spanned<Pattern<UniqueSymbol>> {
        let item = match pattern.item {
            Pattern::Wildcard => Pattern::Wildcard,
            Pattern::Symbol(shared) => {
                let unique = self.symbol_table.push(shared);
                self.local_scope().bind_arm_local(shared, unique);
                Pattern::Symbol(unique)
            }
            Pattern::Lit(l) => Pattern::Lit(l),
            Pattern::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_match_pattern(*p)))
            }
            Pattern::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_match_pattern(c))
                    .collect::<Vec<_>>(),
            ),
            Pattern::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_match_pattern(c))
                    .collect(),
                rest: rest.map(|r| Box::new(self.walk_match_pattern(*r))),
            },
            Pattern::Record(fields) => Pattern::Record(
                fields
                    .into_iter()
                    .map(|(k, p)| (k, self.walk_match_pattern(p)))
                    .collect(),
            ),
            Pattern::Chain(_) => todo!("Chained Patterns not yet implemented"),
        };

        Spanned::new(item, pattern.span)
    }

    /// Resolves an assignment target inside a `mod { ... }` top-level scope.
    ///
    /// Unlike ordinary assignments (which can capture and mutate a binding from
    /// an enclosing function), top-level definitions inside `mod { ... }` are
    /// always scoped to the module itself so they export cleanly and never
    /// clobber identically named bindings in outer scopes:
    /// 1. If a sibling function inside the module already referenced `name`
    ///    before its definition, resolve that pending hoist into this module.
    /// 2. If `name` is already local to this module, reuse the existing slot
    ///    (so re-binding `x = 1; x = x + 1` exports `x` once).
    /// 3. Otherwise allocate a fresh module-local symbol, shadowing any outer
    ///    binding of the same name.
    fn resolve_assign_module_local(&mut self, name: SharedSymbol) -> UniqueSymbol {
        if let Some(unique_symbol) = self.unresolved_hoists.get(&name) {
            if self.local_symbol(name).is_none() {
                let unique_symbol = unique_symbol.item;
                self.uncapture_all(unique_symbol);
                self.unresolved_hoists.remove(&name);
                self.local_scope().locals.push(unique_symbol);
                return unique_symbol;
            }
        }

        if let Some(unique_symbol) = self.local_symbol(name) {
            return unique_symbol;
        }

        let unique_symbol = self.symbol_table.push(name);
        self.local_scope().locals.push(unique_symbol);
        unique_symbol
    }

    fn walk_module_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Spanned<Pattern<UniqueSymbol>> {
        let item = match pattern.item {
            Pattern::Wildcard => Pattern::Wildcard,
            Pattern::Symbol(name) => Pattern::Symbol(self.resolve_assign_module_local(name)),
            Pattern::Lit(l) => Pattern::Lit(l),
            Pattern::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_module_pattern(*p)))
            }
            Pattern::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_module_pattern(c))
                    .collect(),
            ),
            Pattern::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_module_pattern(c))
                    .collect(),
                rest: rest.map(|r| Box::new(self.walk_module_pattern(*r))),
            },
            Pattern::Record(fields) => Pattern::Record(
                fields
                    .into_iter()
                    .map(|(k, p)| (k, self.walk_module_pattern(p)))
                    .collect(),
            ),
            Pattern::Chain(_) => todo!("Chained Patterns not yet implemented"),
        };

        Spanned::new(item, pattern.span)
    }

    /// Computes the compile-time [`ModuleShape`] of a hoisted expression when
    /// it refers to a statically known `mod { ... }` (directly, via an alias,
    /// or via nested field projections such as `outer.inner`).
    fn shape_of_sst(&self, sst: &SST) -> Option<ModuleShape> {
        match sst {
            SST::ScopedModule(module) => {
                let exports = module
                    .exports
                    .iter()
                    .map(|(name, unique)| {
                        let shared = self.symbol_table.name(unique);
                        let sub = self.module_shapes.get(unique).cloned();
                        (name.clone(), shared, sub)
                    })
                    .collect();
                Some(ModuleShape { exports })
            }
            SST::Base(Base::Symbol(unique)) => self.module_shapes.get(unique).cloned(),
            SST::Base(Base::Field(rec, field)) => {
                self.shape_of_sst(&rec.item)?.find_field(field)
            }
            _ => None,
        }
    }

    fn record_shape(&mut self, pattern: &Pattern<UniqueSymbol>, rhs: &SST) {
        if let Pattern::Symbol(unique) = pattern {
            if let Some(shape) = self.shape_of_sst(rhs) {
                self.module_shapes.insert(*unique, shape);
            }
        }
    }

    /// Lowers a `use` import into a local structural record destructuring
    /// (`Base::Assign(Pattern::Record(...), target_expr)`).
    ///
    /// Imported names are always bound locally via `resolve_assign_module_local`
    /// so `use` inside a function or `mod { ... }` never mutates an identically
    /// named binding in an enclosing scope. Wildcard imports (`use m.{..}`)
    /// expand against `self.module_shapes` at hoist time, requiring zero runtime
    /// dynamic scope lookup.
    fn use_import(&mut self, spec: UseImport<SharedSymbol>, span: Span) -> Result<SST, Syntax> {
        let root_unique = self.resolve_symbol(spec.root.item, spec.root.span.clone());
        let mut target = Spanned::new(SST::Base(Base::Symbol(root_unique)), spec.root.span);
        for seg in spec.path {
            let combined = Span::combine(&target.span, &seg.span);
            target = Spanned::new(SST::Base(Base::field(target, seg.item)), combined);
        }

        let target_shape = self.shape_of_sst(&target.item);

        match spec.items {
            UseItems::Named(entries) => {
                let mut record_pats = Vec::with_capacity(entries.len());
                for (field_name, local_sym) in entries {
                    let unique = self.resolve_assign_module_local(local_sym.item);
                    if let Some(sub) = target_shape
                        .as_ref()
                        .and_then(|s| s.find_field(&field_name))
                    {
                        self.module_shapes.insert(unique, sub);
                    }
                    record_pats.push((field_name, Spanned::new(Pattern::Symbol(unique), local_sym.span)));
                }
                Ok(SST::Base(Base::assign(
                    Spanned::new(Pattern::Record(record_pats), span),
                    target,
                )))
            }
            UseItems::Wildcard => {
                let shape = target_shape.ok_or_else(|| {
                    Syntax::error(
                        "Wildcard import `use ...{..}` requires a statically known module; list fields explicitly like `use m.{a, b}`",
                        &span,
                    )
                })?;

                if shape.exports.is_empty() {
                    return Ok(SST::Base(Base::assign(
                        Spanned::new(Pattern::Wildcard, span),
                        target,
                    )));
                }

                let mut record_pats = Vec::with_capacity(shape.exports.len());
                for (field_name, shared, sub) in shape.exports {
                    let unique = self.resolve_assign_module_local(shared);
                    if let Some(sub_shape) = sub {
                        self.module_shapes.insert(unique, sub_shape);
                    }
                    record_pats.push((field_name, Spanned::new(Pattern::Symbol(unique), span.clone())));
                }
                Ok(SST::Base(Base::assign(
                    Spanned::new(Pattern::Record(record_pats), span),
                    target,
                )))
            }
        }
    }

    /// Hoists a `mod { ... }` block into an isolated [`ScopedModule`].
    ///
    /// Top-level `pattern = expr` bindings and `effect` declarations inside the
    /// module body are bound module-locally and collected into `exports` (while
    /// skipping transient `match`-arm bindings). Expressions inside the module
    /// may still read and capture variables from enclosing lexical scopes,
    /// enabling ML-style parameterized modules (functors).
    fn module(&mut self, body: Spanned<CST>) -> Result<SST, Syntax> {
        self.enter_scope();
        let sst_body = match body.item {
            CST::Base(Base::Block(stmts)) => {
                let mut sst_stmts = Vec::with_capacity(stmts.len());
                for stmt in stmts {
                    let span = stmt.span;
                    let item = match stmt.item {
                        CST::Base(Base::Assign(pattern, expression)) => {
                            let sst_pattern = self.walk_module_pattern(pattern);
                            let sst_expression = self.walk(*expression)?;
                            self.record_shape(&sst_pattern.item, &sst_expression.item);
                            SST::Base(Base::assign(sst_pattern, sst_expression))
                        }
                        CST::Base(Base::Effect(symbol, name)) => {
                            let unique = self.resolve_assign_module_local(symbol);
                            SST::Base(Base::Effect(unique, name))
                        }
                        other => self.walk(Spanned::new(other, span.clone()))?.item,
                    };
                    sst_stmts.push(Spanned::new(item, span));
                }
                Spanned::new(SST::Base(Base::Block(sst_stmts)), body.span)
            }
            _ => self.walk(body)?,
        };
        let scope = self.exit_scope().unwrap();

        let mut exports = Vec::new();
        for local in scope.locals.items() {
            if scope.is_expired_arm_local(local) {
                continue;
            }
            let shared = self.symbol_table.name(&local);
            if let Some(name) = self.shared_names.get(&shared) {
                exports.push((name.clone(), local));
            }
        }

        Ok(SST::ScopedModule(ScopedModule {
            body: Box::new(sst_body),
            scope,
            exports,
        }))
    }

    fn match_expr(
        &mut self,
        scrutinee: Spanned<CST>,
        arms: Vec<MatchArm<Spanned<CST>, SharedSymbol>>,
    ) -> Result<SST, Syntax> {
        let sst_scrutinee = self.walk(scrutinee)?;
        let mut sst_arms = Vec::with_capacity(arms.len());

        for arm in arms {
            self.local_scope().enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let body = self.walk(arm.body);
            self.local_scope().exit_arm();
            sst_arms.push(MatchArm {
                pattern,
                body: body?,
            });
        }

        Ok(SST::Base(Base::match_expr(sst_scrutinee, sst_arms)))
    }

    /// Hoists `handle <body> { | <eff> <pat> -> <arm_body> }` into a
    /// [`ScopedHandle`] consisting of:
    /// 1. A 0-arg body thunk scope capturing outer bindings accessed in `body`.
    /// 2. A dispatch closure scope binding `(raised_eff, payload, resume,
    ///    invoke-restart, has-restart, available-restarts, decline)` and
    ///    hoisting each handler arm with arm-isolated pattern shadowing.
    fn handle_expr(
        &mut self,
        body: Spanned<CST>,
        arms: Vec<HandleArm<Spanned<CST>, SharedSymbol>>,
        caps: HandleCapabilities<SharedSymbol>,
    ) -> Result<SST, Syntax> {
        // 1. Body thunk scope
        self.enter_scope();
        let sst_body = self.walk(body)?;
        let body_scope = self.exit_scope().unwrap();

        // 2. Dispatch closure scope
        self.enter_scope();
        let raised_eff_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 1));
        self.local_scope().locals.push(raised_eff_sym);
        let payload_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 2));
        self.local_scope().locals.push(payload_sym);
        let scoped_caps = HandleCapabilities {
            resume: self.resolve_assign(caps.resume, true),
            invoke_restart: self.resolve_assign(caps.invoke_restart, true),
            has_restart: self.resolve_assign(caps.has_restart, true),
            available_restarts: self.resolve_assign(caps.available_restarts, true),
            decline: self.resolve_assign(caps.decline, true),
        };

        let mut sst_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let matcher = match &arm.effect.item {
                CST::Base(Base::Label(sym, name))
                    if !self.unresolved_hoists.contains_key(sym)
                        && self.try_resolve(*sym).is_none() =>
                {
                    if name == "Condition" {
                        HandleArmMatch::AnyCondition
                    } else if name == "Warning" {
                        HandleArmMatch::AnyWarning
                    } else {
                        HandleArmMatch::ConditionLabel(name.clone())
                    }
                }
                _ => HandleArmMatch::Effect(self.walk(arm.effect)?),
            };
            self.local_scope().enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let arm_body = self.walk(arm.body);
            self.local_scope().exit_arm();
            sst_arms.push(ScopedHandleArm {
                matcher,
                pattern,
                body: arm_body?,
            });
        }
        let dispatch_scope = self.exit_scope().unwrap();

        Ok(SST::ScopedHandle(ScopedHandle {
            body: Box::new(sst_body),
            body_scope,
            arms: sst_arms,
            dispatch_scope,
            raised_eff_sym,
            payload_sym,
            caps: scoped_caps,
        }))
    }

    /// Hoists `restart <body> { | <name> <pat> -> <recovery> }` into a
    /// [`ScopedRestart`] with an isolated body thunk and a `(name, arg)`
    /// recovery dispatch closure.
    fn restart_expr(
        &mut self,
        body: Spanned<CST>,
        arms: Vec<RestartArm<Spanned<CST>, SharedSymbol>>,
    ) -> Result<SST, Syntax> {
        self.enter_scope();
        let sst_body = self.walk(body)?;
        let body_scope = self.exit_scope().unwrap();

        self.enter_scope();
        let name_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 3));
        self.local_scope().locals.push(name_sym);
        let arg_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 4));
        self.local_scope().locals.push(arg_sym);

        let mut sst_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            self.local_scope().enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let arm_body = self.walk(arm.body);
            self.local_scope().exit_arm();
            sst_arms.push(RestartArm {
                name: arm.name,
                pattern,
                body: arm_body?,
            });
        }
        let dispatch_scope = self.exit_scope().unwrap();

        Ok(SST::ScopedRestart(ScopedRestart {
            body: Box::new(sst_body),
            body_scope,
            arms: sst_arms,
            dispatch_scope,
            name_sym,
            arg_sym,
        }))
    }

    // TODO: local_symbol and nonlocal_symbol are so bad, I can't even.

    /// Looks to see whether a name is defined as a local in
    /// the current scope (checking active `match`-arm shadows first and
    /// skipping expired bindings from finished sibling arms).
    fn local_symbol(&self, name: SharedSymbol) -> Option<UniqueSymbol> {
        let scope = self.borrow_local_scope();
        if let Some(unique) = scope.lookup_arm_shadow(name) {
            return Some(unique);
        }
        for local in scope.locals.items().iter() {
            if scope.is_expired_arm_local(*local) {
                continue;
            }
            let local_name = self.symbol_table.name(local);
            if local_name == name {
                return Some(*local);
            }
        }

        return None;
    }

    /// Looks to see whether a name is used as a nonlocal in
    /// the current scope.
    fn nonlocal_symbol(&self, name: SharedSymbol) -> Option<UniqueSymbol> {
        for nonlocal in self.borrow_local_scope().nonlocals.items().iter() {
            let nonlocal_name = self.symbol_table.name(nonlocal);
            if nonlocal_name == name {
                return Some(*nonlocal);
            }
        }

        return None;
    }

    /// Adds a symbol as a captured variable in all scopes.
    /// Used in conjunction with `uncapture_all` to build
    /// hoisting chains.
    fn capture_all(&mut self, unique_symbol: UniqueSymbol) {
        for scope in self.scopes.iter_mut() {
            scope.nonlocals.push(unique_symbol);
        }
    }

    /// Removes a symbol as a captured variable in all
    /// scopes. This ensures that the hoisting chain
    /// only goes back to the most recent declaration.
    fn uncapture_all(&mut self, unique_symbol: UniqueSymbol) {
        for scope in self.scopes.iter_mut() {
            scope.nonlocals.remove(&unique_symbol);
        }
    }

    /// Tries to resolve a variable lookup:
    /// 1. If this variable is local or nonlocal to this
    /// scope, use it. 2. If this variable is defined in
    /// an enclosing scope, capture it and use it. 3. If
    /// this variable is not defined, return `None`.
    fn try_resolve(&mut self, name: SharedSymbol) -> Option<UniqueSymbol> {
        if let Some(unique_symbol) = self.local_symbol(name) {
            return Some(unique_symbol);
        }
        if let Some(unique_symbol) = self.nonlocal_symbol(name) {
            return Some(unique_symbol);
        }

        if let Some(scope) = self.exit_scope() {
            let resolved = self.try_resolve(name);
            self.reenter_scope(scope);
            if let Some(unique_symbol) = resolved {
                self.local_scope().nonlocals.push(unique_symbol);
                return Some(unique_symbol);
            }
        }

        // variable is not defined in this or enclosing scopes
        return None;
    }

    /// Returns the unique usize of a local symbol.
    /// If a variable is referenced before assignment,
    /// this function will define it in all lexical scopes
    /// once this variable is discovered, we remove the
    /// definitions in all scopes below this one.
    fn resolve_assign(&mut self, name: SharedSymbol, redeclare: bool) -> UniqueSymbol {
        // if we've seen the symbol before but don't know where it's
        // defined
        if let Some(unique_symbol) = self.unresolved_hoists.get(&name) {
            if self.local_symbol(name).is_none() {
                // dbg!(self.nonlocal_symbol(name));
                // dbg!(&name);
                // dbg!(&self.symbol_table);
                // dbg!(&self.scopes);
                // // dbg!(&self.try_resolve(name));
                // // panic!();
                // // this is a definition; we've resolved it!
                let unique_symbol = unique_symbol.item;
                self.uncapture_all(unique_symbol);
                self.unresolved_hoists.remove(&name);
                self.local_scope().locals.push(unique_symbol);
                return unique_symbol;
            }
        }

        // if we haven't seen the symbol before,
        // we search backwards through scopes and build a hoisting
        // chain
        if !redeclare {
            if let Some(unique_symbol) = self.try_resolve(name) {
                return unique_symbol;
            }
        }

        // if we didn't find it by searching backwards, we declare
        // it in the current scope
        let unique_symbol = self.symbol_table.push(name);
        self.local_scope().locals.push(unique_symbol);
        return unique_symbol;
    }

    /// This function wraps try_resolve,
    /// but checks that the symbol is unresolved first.
    fn resolve_symbol(&mut self, name: SharedSymbol, span: Span) -> UniqueSymbol {
        // if we've seen the symbol before but don't know where it's
        // defined
        if let Some(unique_symbol) = self.unresolved_hoists.get(&name) {
            return unique_symbol.item;
        }

        // if we haven't seen the symbol before,
        // we search backwards through scopes and build a hoisting
        // chain
        if let Some(unique_symbol) = self.try_resolve(name) {
            return unique_symbol;
        }

        // if we didn't find it by searching backwards, we mark it
        // as unresolved
        let unique_symbol = self.symbol_table.push(name);
        self.capture_all(unique_symbol);
        self.unresolved_hoists
            .insert(name, Spanned::new(unique_symbol, span));

        // put it in the local scope so we can check for use before
        self.local_scope().locals.push(unique_symbol);
        return unique_symbol;
    }

    /// Replaces a symbol name with a unique identifier for
    /// that symbol
    fn symbol(&mut self, name: SharedSymbol, span: Span) -> SST {
        // if we are hoisting the variable,
        // mark the variable as being used before its lexical
        // definition
        return SST::Base(Base::Symbol(self.resolve_symbol(name, span)));
    }

    /// Walks a block, nothing fancy here.
    fn block(&mut self, block: Vec<Spanned<CST>>) -> Result<SST, Syntax> {
        let mut expressions = vec![];
        for expression in block {
            expressions.push(self.walk(expression)?)
        }

        Ok(SST::Base(Base::Block(expressions)))
    }

    /// Walks a tuple, nothing fancy here.
    fn tuple(&mut self, tuple: Vec<Spanned<CST>>) -> Result<SST, Syntax> {
        let mut expressions = vec![];
        for expression in tuple {
            expressions.push(self.walk(expression)?)
        }

        Ok(SST::Base(Base::Tuple(expressions)))
    }

    /// Walks an assignment.
    /// Delegates to `walk_pattern` for capturing.
    /// Assignments can capture existing variables
    fn assign(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        expression: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        let sst_pattern = self.walk_pattern(pattern, false);
        let sst_expression = self.walk(expression)?;
        self.record_shape(&sst_pattern.item, &sst_expression.item);

        return Ok(SST::Base(Base::assign(sst_pattern, sst_expression)));
    }

    /// Walks a function definition.
    /// Like `assign`, delegates to `walk_pattern` for
    /// capturing. But any paramaters will shadow those
    /// in outer scopes.
    fn lambda(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        expression: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        self.enter_scope();
        let arg = self.walk_pattern(pattern, true);
        let body = Box::new(self.walk(expression)?);
        let scope = self.exit_scope().unwrap();

        return Ok(SST::ScopedLambda(ScopedLambda { arg, body, scope }));
    }

    /// Walks a function call.
    fn call(&mut self, fun: Spanned<CST>, arg: Spanned<CST>) -> Result<SST, Syntax> {
        return Ok(SST::Base(Base::call(self.walk(fun)?, self.walk(arg)?)));
    }
}

#[cfg(test)]
mod test_super {
    use std::ops::Not;

    use super::*;
    use crate::{
        common::Source,
        compiler::{Desugarer, Lexer, Parser, Reader},
    };

    fn test_source(source: &str) -> bool {
        let tokens = Lexer::lex(Source::source(source)).unwrap();
        let token_tree = Reader::read(tokens).unwrap();
        let (ast, symbols) = Parser::parse(token_tree).unwrap();
        let cst = Desugarer::desugar(ast).unwrap();
        let result = Hoister::hoist(cst, symbols);
        dbg!(&result);
        return result.is_ok();
    }

    #[test]
    fn use_before() {
        assert!(test_source("x; x = 0").not());
    }

    #[test]
    fn use_capture_after() {
        assert!(test_source("() -> x; x = 7"));
    }

    #[test]
    fn use_before_capture_after() {
        assert!(test_source("x; () -> x; x = 0").not());
    }

    #[test]
    fn nested_capture() {
        assert!(test_source("_ -> { x = _ -> pi; pi = 3 }; pi = 3.14"));
    }
}
