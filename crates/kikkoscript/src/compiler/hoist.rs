use crate::{
    common::{
        Builtin,
        Span, Spanned,
    },
    compat::*,
    compiler::{
        interface::{PortableModuleShape, DEP_PARAM_PREFIX},
        syntax::{Note, Syntax},
    },
    construct::{
        scope::Scope,
        symbol::{SharedSymbol, SymbolTable, UniqueSymbol},
        tree::{
            Base, HandleArm, HandleArmKind, HandleArmMatch, ImplDecl, Lambda, MatchArm, Pattern,
            RestartArm, ScopedHandle, ScopedHandleArm, ScopedLambda, ScopedModule, ScopedRestart,
            TraitDecl, TraitMethodSig, TypeDecl, TypeDeclBody, UseImport, UseItems, CST, SST,
        },
    },
};

type ModulePubExports = (Vec<(String, UniqueSymbol)>, Vec<(String, String)>);

/// Compile-time export layout of a statically known `mod do ... end` or file
/// module binding, enabling wildcard imports (`use math.{..}`), type-only
/// imports (`use db.{ User }`), and re-exported submodules with 100% static
/// lexical scoping.
#[derive(Debug, Clone)]
struct ModuleShape {
    exports: Vec<(String, SharedSymbol, Option<ModuleShape>)>,
    type_exports: BTreeSet<String>,
}

impl ModuleShape {
    fn find_field(&self, name: &str) -> Option<ModuleShape> {
        self.exports
            .iter()
            .find(|(field, _, _)| field == name)
            .and_then(|(_, _, sub)| sub.clone())
    }

    fn has_runtime_export(&self, name: &str) -> bool {
        self.exports.iter().any(|(field, _, _)| field == name)
    }

    fn has_type_export(&self, name: &str) -> bool {
        self.type_exports.contains(name)
    }

    fn to_portable(&self) -> PortableModuleShape {
        PortableModuleShape {
            exports: self
                .exports
                .iter()
                .map(|(name, _, sub)| (name.clone(), sub.as_ref().map(|s| s.to_portable())))
                .collect(),
            type_exports: self.type_exports.clone(),
        }
    }
}

/// Per-module export tracking for `@pub { ... }` and `@pub use ...`.
#[derive(Debug, Clone, Default)]
struct ModulePubContext {
    scope_depth: usize,
    has_pub: bool,
    pub_entries: Vec<(Spanned<String>, Spanned<String>)>,
    declared_types: BTreeSet<String>,
    imported_types: HashMap<String, String>,
    contract_fields: HashMap<String, (String, UniqueSymbol)>,
    imported_contracts: Vec<(String, UniqueSymbol)>,
    impl_dicts: Vec<(String, UniqueSymbol)>,
}

/// Metadata produced alongside a hoisted [`SST`] for downstream static
/// analysis (`Unifier` and `inspect`).
#[derive(Debug, Clone, Default)]
pub struct HoistMeta {
    /// Every `UniqueSymbol` declared explicitly mutable via `mut pat = expr`.
    pub mutable_symbols: HashSet<UniqueSymbol>,
    /// Human-readable source name for each `UniqueSymbol` (used in type errors).
    pub symbol_names: HashMap<UniqueSymbol, String>,
    /// Next unused `UniqueSymbol` ID so post-typecheck elaboration (`elaborate.rs`)
    /// can allocate fresh synthetic dictionary/method locals without collisions.
    pub next_unique_id: usize,
    /// Symbols introduced by `use` or `@pub use` import bindings.
    pub use_import_syms: HashSet<UniqueSymbol>,
    /// Symbols introduced specifically by `@pub use` re-export bindings.
    pub pub_use_import_syms: HashSet<UniqueSymbol>,
    /// `true` if the root document declared any `@pub` or `@pub use` directive.
    pub root_has_pub: bool,
    /// Local binding names exported by root-level `@pub` / `@pub use` directives
    /// (excluding internal `<name>#mh` macro helper slots).
    pub root_pub_locals: HashSet<String>,
    /// Source-spanned `(local, exported)` entries from root-level `@pub { ... }` directives
    /// (excluding internal `<name>#mh` macro helper slots).
    pub root_pub_entry_spans: Vec<(Spanned<String>, Spanned<String>)>,
}

/// Transient O(1) lexical name index maintained per active scope on [`Hoister`]
/// (never stored on [`Scope`] or [`SST`], keeping `SST` compact).
#[derive(Debug, Clone, Default)]
struct ScopeNameIndex {
    locals_by_name: HashMap<SharedSymbol, Vec<UniqueSymbol>>,
    nonlocals_by_name: HashMap<SharedSymbol, Vec<UniqueSymbol>>,
}

impl ScopeNameIndex {
    fn insert_local(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        self.locals_by_name.entry(shared).or_default().push(unique);
    }

    fn insert_nonlocal(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        self.nonlocals_by_name.entry(shared).or_default().push(unique);
    }

    fn remove_nonlocal(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        if let Some(stack) = self.nonlocals_by_name.get_mut(&shared) {
            stack.retain(|u| *u != unique);
            if stack.is_empty() {
                self.nonlocals_by_name.remove(&shared);
            }
        }
    }

    fn lookup_local(&self, scope: &Scope, shared: SharedSymbol) -> Option<UniqueSymbol> {
        self.lookup_local_excluding(scope, shared, None)
    }

    fn lookup_local_excluding(
        &self,
        scope: &Scope,
        shared: SharedSymbol,
        exclude: Option<UniqueSymbol>,
    ) -> Option<UniqueSymbol> {
        if let Some(unique) = scope.lookup_arm_shadow(shared) {
            if exclude != Some(unique) {
                return Some(unique);
            }
        }
        self.locals_by_name.get(&shared).and_then(|stack| {
            stack
                .iter()
                .rev()
                .find(|&&u| exclude != Some(u) && !scope.is_expired_arm_local(u))
                .copied()
        })
    }

    fn lookup_nonlocal_excluding(
        &self,
        shared: SharedSymbol,
        exclude: Option<UniqueSymbol>,
    ) -> Option<UniqueSymbol> {
        self.nonlocals_by_name.get(&shared).and_then(|stack| {
            stack
                .iter()
                .rev()
                .find(|&&u| exclude != Some(u))
                .copied()
        })
    }
}

/// Tracks a forward-referenced symbol waiting for a later lexical binding.
#[derive(Debug, Clone)]
struct UnresolvedHoist {
    spanned: Spanned<UniqueSymbol>,
    /// Deepest scope index (`0..scopes.len()`) at which this forward reference
    /// may still be resolved. Clamped whenever a child scope exits while
    /// capturing `spanned.item` so a sibling closure can never steal a pending
    /// capture from an already-exited sibling scope.
    max_def_depth: usize,
    /// Active `(scope_depth, arm_id)` in which this forward reference may still
    /// be resolved (`None` once it escapes outside any branch/arm).
    origin_arm: Option<(usize, u64)>,
}

/// Keeps track of:
/// 1. Local and nonlocal variables in each scope.
/// 2. All variables declared.
/// 3. Variables that have been used but not declared.
#[derive(Debug, Clone)]
pub struct Hoister {
    /// The unique local symbols in the current scope.
    scopes: Vec<Scope>,
    /// Transient O(1) per-scope name indices pushed/popped in lockstep with `scopes`.
    scope_indices: Vec<ScopeNameIndex>,
    /// Maps integers (index in vector) to string
    /// representation of symbol.
    symbol_table: SymbolTable,
    /// Reverse lookup from `SharedSymbol` to its original source name (used
    /// for exporting named bindings from `mod do ... end` scopes).
    shared_names: HashMap<SharedSymbol, String>,
    /// Forward lookup from source name to interned `SharedSymbol` (used to
    /// resolve hidden `<name>#mod` sibling module bindings in `use` statements).
    name_to_shared: HashMap<String, SharedSymbol>,
    /// Static export layouts of known module bindings (used for `use m.{..}`).
    module_shapes: HashMap<UniqueSymbol, ModuleShape>,
    /// Pre-compiled external dependency module shapes keyed by synthetic wrapper
    /// parameter name (`__kikko_dep_*` / `<name>#mod`).
    external_shapes: HashMap<String, PortableModuleShape>,
    /// Explicitly marks whether the root AST is wrapped in a compiler-generated
    /// outer dependency/global lambda so user lambdas can never spoof wrappers.
    has_synthetic_outer_lambda: bool,
    /// Active stack of module-level `@pub` contexts (root + nested modules).
    module_pub_stack: Vec<ModulePubContext>,
    /// Stack of scope depths where an isolated external dependency module
    /// (`ModuleVisibility::PrivateIsolated`) began; `#mod` bindings at strictly
    /// shallower depths are hidden inside isolated dependencies.
    isolated_mod_floor: Vec<usize>,
    /// Root `@pub` summary captured from a synthetic top-level wrapper lambda
    /// (`__kikko_dep_*` / `<name>#mod`) so `HoistMeta` preserves `@pub` lint
    /// metadata after the wrapper scope exits.
    wrapper_root_has_pub: bool,
    wrapper_root_pub_locals: HashSet<String>,
    wrapper_root_pub_entries: Vec<(Spanned<String>, Spanned<String>)>,
    /// Bindings explicitly declared mutable via `mut pattern = expr`.
    mutable_symbols: HashSet<UniqueSymbol>,
    /// Symbols introduced by `use` / `@pub use` bindings (used by `inspect`).
    use_import_syms: HashSet<UniqueSymbol>,
    /// Symbols introduced by `@pub use` re-exports (used by `inspect`).
    pub_use_import_syms: HashSet<UniqueSymbol>,
    /// Keeps track of variables that were referenced before
    /// assignment.
    unresolved_hoists: HashMap<SharedSymbol, UnresolvedHoist>,
    /// Active branch/arm stack `(scope_depth, arm_id)` guarding cross-arm
    /// forward-reference resolution.
    arm_id_stack: Vec<(usize, u64)>,
    next_arm_id: u64,
}

impl Hoister {
    /// Creates a new hoister in a root scope.
    /// Note that the hoister will always have a root scope.
    fn new(symbols: HashMap<String, SharedSymbol>) -> Hoister {
        let name_to_shared = symbols.clone();
        let shared_names = symbols.into_iter().map(|(k, v)| (v, k)).collect();
        let root_pub = ModulePubContext {
            scope_depth: 1,
            ..ModulePubContext::default()
        };
        Hoister {
            scopes: vec![Scope::new()],
            scope_indices: vec![ScopeNameIndex::default()],
            symbol_table: SymbolTable::new(),
            shared_names,
            name_to_shared,
            module_shapes: HashMap::new(),
            external_shapes: HashMap::new(),
            has_synthetic_outer_lambda: false,
            module_pub_stack: vec![root_pub],
            isolated_mod_floor: Vec::new(),
            wrapper_root_has_pub: false,
            wrapper_root_pub_locals: HashSet::new(),
            wrapper_root_pub_entries: Vec::new(),
            mutable_symbols: HashSet::new(),
            use_import_syms: HashSet::new(),
            pub_use_import_syms: HashSet::new(),
            unresolved_hoists: HashMap::new(),
            arm_id_stack: Vec::new(),
            next_arm_id: 0,
        }
    }

    /// Hoists `tree` into a scoped syntax tree (`SST`), returning its root
    /// [`Scope`] and [`HoistMeta`] (`mutable_symbols` + `symbol_names`) for
    /// Hindley-Milner type & effect inference (`Unifier`).
    pub fn hoist_with_meta(
        tree: Spanned<CST>,
        symbols: HashMap<String, SharedSymbol>,
    ) -> Result<(Spanned<SST>, Scope, HoistMeta), Syntax> {
        let (sst, scope, meta, _) =
            Hoister::hoist_with_external_shapes(tree, symbols, HashMap::new(), true)?;
        Ok((sst, scope, meta))
    }

    /// Hoists `tree` with pre-compiled external module shapes (for separate
    /// compilation against cached [`ModuleInterface`](crate::compiler::interface::ModuleInterface)s),
    /// also returning the portable [`PortableModuleShape`] when the root body is
    /// a `ScopedModule`.
    #[allow(clippy::type_complexity)]
    pub(crate) fn hoist_with_external_shapes(
        tree: Spanned<CST>,
        symbols: HashMap<String, SharedSymbol>,
        external_shapes: HashMap<String, PortableModuleShape>,
        has_synthetic_outer_lambda: bool,
    ) -> Result<(Spanned<SST>, Scope, HoistMeta, Option<PortableModuleShape>), Syntax> {
        let mut hoister = Hoister::new(symbols);
        hoister.external_shapes = external_shapes;
        hoister.has_synthetic_outer_lambda = has_synthetic_outer_lambda;

        let sst = hoister.walk(tree)?;
        let scope = hoister.scopes.pop().unwrap();
        let root_pub = hoister.module_pub_stack.pop().unwrap_or_default();
        if root_pub.has_pub {
            hoister.validate_module_pub_entries(&scope, &root_pub)?;
        }

        if !hoister.unresolved_hoists.is_empty() {
            Err(hoister.format_unresolved_hoists_error(&scope, &hoister.unresolved_hoists))
        } else {
            let exported_shape = hoister.extract_root_module_shape(&sst);
            let mut symbol_names = HashMap::new();
            for (unique, shared) in hoister.symbol_table.iter() {
                if let Some(name) = hoister.shared_names.get(shared) {
                    symbol_names.insert(unique, name.clone());
                }
            }
            let mut root_pub_entry_spans: Vec<(Spanned<String>, Spanned<String>)> = Vec::new();
            let mut root_pub_locals: HashSet<String> = HashSet::new();
            for (local, exported) in root_pub.pub_entries {
                if !exported.item.ends_with("#mh") {
                    root_pub_locals.insert(local.item.clone());
                    root_pub_entry_spans.push((local, exported));
                }
            }
            let root_has_pub = root_pub.has_pub || hoister.wrapper_root_has_pub;
            if hoister.wrapper_root_has_pub {
                root_pub_locals.extend(hoister.wrapper_root_pub_locals);
                root_pub_entry_spans.extend(hoister.wrapper_root_pub_entries);
            }
            let meta = HoistMeta {
                mutable_symbols: hoister.mutable_symbols,
                symbol_names,
                next_unique_id: hoister.symbol_table.len(),
                use_import_syms: hoister.use_import_syms,
                pub_use_import_syms: hoister.pub_use_import_syms,
                root_has_pub,
                root_pub_locals,
                root_pub_entry_spans,
            };
            Ok((sst, scope, meta, exported_shape))
        }
    }

    fn format_unresolved_hoists_error(
        &self,
        root_scope: &Scope,
        unresolved: &HashMap<SharedSymbol, UnresolvedHoist>,
    ) -> Syntax {
        let mut entries: Vec<(String, &Spanned<UniqueSymbol>)> = unresolved
            .iter()
            .map(|(symbol, entry)| {
                let name = self
                    .shared_names
                    .get(symbol)
                    .cloned()
                    .unwrap_or_else(|| "<unknown>".to_string());
                (name, &entry.spanned)
            })
            .collect();
        entries.sort_by(|(a_name, a_sp), (b_name, b_sp)| {
            a_sp.span
                .start()
                .cmp(&b_sp.span.start())
                .then_with(|| a_name.cmp(b_name))
        });

        let mut known_names: BTreeSet<&str> = BTreeSet::new();
        for sc in self.scopes.iter().chain(core::iter::once(root_scope)) {
            for unique in sc.locals.as_slice() {
                let shared = self.symbol_table.name(unique);
                if !unresolved.contains_key(&shared) {
                    if let Some(name) = self.shared_names.get(&shared) {
                        if !name.starts_with("__") && !name.contains('#') {
                            known_names.insert(name.as_str());
                        }
                    }
                }
            }
        }
        // When invoked at the end of hoisting, the synthetic outer prelude/root
        // lambda scope has already been popped, so also collect all bound
        // symbols from `self.symbol_table` (excluding any unresolved names).
        for (_, shared) in self.symbol_table.iter() {
            if !unresolved.contains_key(shared) {
                if let Some(name) = self.shared_names.get(shared) {
                    if !name.starts_with("__") && !name.contains('#') {
                        known_names.insert(name.as_str());
                    }
                }
            }
        }
        // Include prelude exports from `external_shapes` so typos like `fliter`
        // suggest `filter` even under separate compilation where unreferenced
        // prelude bindings are not materialized into local scope.
        for (dep_name, shape) in &self.external_shapes {
            if dep_name.ends_with("prelude") {
                for (exp_name, _) in &shape.exports {
                    if !exp_name.starts_with("__") && !exp_name.contains('#') {
                        known_names.insert(exp_name.as_str());
                    }
                }
            }
        }
        for spec in crate::common::Builtin::public_specs() {
            known_names.insert(spec.name);
        }

        let num_unresolved = entries.len();
        let reason = if num_unresolved == 1 {
            format!("Variable `{}` referenced before assignment", entries[0].0)
        } else {
            let listed: Vec<String> = entries
                .iter()
                .take(4)
                .map(|(n, _)| format!("`{}`", n))
                .collect();
            let suffix = if num_unresolved > 4 { ", ..." } else { "" };
            format!(
                "{} variables referenced before assignment: {}{}",
                num_unresolved,
                listed.join(", "),
                suffix
            )
        };
        let mut error = Syntax::error_no_note(&reason);
        for (name, spanned) in entries {
            let suggestion = crate::compiler::syntax::closest_ident_suggestion(
                &name,
                known_names.iter().copied(),
            );
            let note = match (suggestion, name.contains('-')) {
                (Some(best), _) => Note::new_with_hint(
                    &format!("did you mean `{}`?", best),
                    &spanned.span,
                ),
                (None, true) => {
                    let spaced = name.replace('-', " - ");
                    Note::new_with_hint(
                        &format!(
                            "Identifiers support kebab-case (`{}`); put spaces around `-` for subtraction (`{}`)",
                            name, spaced
                        ),
                        &spanned.span,
                    )
                }
                (None, false) => Note::new(spanned.span.clone()),
            };
            error = error.add_note(note);
        }
        error
    }

    fn portable_to_shape(&mut self, p: &PortableModuleShape) -> ModuleShape {
        let exports = p
            .exports
            .iter()
            .map(|(name, sub)| {
                let shared = self.intern_shared_name(name);
                let sub_shape = sub.as_ref().map(|s| self.portable_to_shape(s));
                (name.clone(), shared, sub_shape)
            })
            .collect();
        ModuleShape {
            exports,
            type_exports: p.type_exports.clone(),
        }
    }

    fn bind_external_wrapper_shapes(&mut self, pat: &Pattern<UniqueSymbol>) {
        match pat {
            Pattern::Symbol(unique) => {
                let shared = self.symbol_table.name(unique);
                let name = self.shared_names.get(&shared).cloned();
                if let Some(name) = name {
                    if let Some(p_shape) = self.external_shapes.get(&name).cloned() {
                        let shape = self.portable_to_shape(&p_shape);
                        self.module_shapes.insert(*unique, shape);
                    }
                }
            }
            Pattern::Tuple(elems) => {
                for e in elems {
                    self.bind_external_wrapper_shapes(&e.item);
                }
            }
            Pattern::Typed(inner, _) => self.bind_external_wrapper_shapes(&inner.item),
            Pattern::As(alias, inner) => {
                self.bind_external_wrapper_shapes(&Pattern::Symbol(alias.item));
                self.bind_external_wrapper_shapes(&inner.item);
            }
            _ => {}
        }
    }

    fn extract_root_module_shape(&self, sst: &Spanned<SST>) -> Option<PortableModuleShape> {
        match &sst.item {
            SST::ScopedModule(_) => self.shape_of_sst(&sst.item).map(|s| s.to_portable()),
            SST::ScopedLambda(sl) => self.extract_root_module_shape(&sl.body),
            SST::Base(Base::Block(stmts)) => stmts
                .last()
                .and_then(|last| self.extract_root_module_shape(last)),
            _ => None,
        }
    }

    /// Enters a new scope, called when entering a new
    /// function.
    fn enter_scope(&mut self) {
        self.scopes.push(Scope::new());
        self.scope_indices.push(ScopeNameIndex::default());
    }

    fn current_arm_at_depth(&self, depth: usize) -> Option<(usize, u64)> {
        self.arm_id_stack
            .iter()
            .rev()
            .find(|(d, _)| *d == depth)
            .copied()
    }

    fn enter_arm(&mut self) {
        self.next_arm_id += 1;
        let depth = self.scopes.len() - 1;
        self.arm_id_stack.push((depth, self.next_arm_id));
        self.local_scope().enter_arm();
    }

    fn exit_arm(&mut self) {
        self.local_scope().exit_arm();
        let popped = self.arm_id_stack.pop();
        if let Some((pop_depth, _)) = popped {
            let parent_arm = self.current_arm_at_depth(pop_depth);
            for entry in self.unresolved_hoists.values_mut() {
                if entry.origin_arm == popped {
                    entry.origin_arm = parent_arm;
                }
            }
        }
    }

    /// Exits the current scope, returning it.
    /// If there are no enclosing scopes, returns `None`.
    fn exit_scope(&mut self) -> Option<Scope> {
        self.exit_scope_inner(false)
    }

    /// Exits an immediately-evaluated scope (`mod` body, `handle` body/dispatch,
    /// `restart` body/dispatch, `defer`), propagating any eager unresolved
    /// references into the enclosing scope's locals so a subsequent assignment
    /// in the enclosing scope cannot resolve an eager use-before-assignment.
    fn exit_eager_scope(&mut self) -> Option<Scope> {
        self.exit_scope_inner(true)
    }

    fn exit_scope_inner(&mut self, propagate_unresolved_to_parent: bool) -> Option<Scope> {
        if self.scopes.len() == 1 {
            return None;
        }
        self.scope_indices.pop();
        if let Some(mut scope) = self.scopes.pop() {
            let new_top = self.scopes.len() - 1;
            let new_top_arm = self.current_arm_at_depth(new_top);
            let to_remove: Vec<(SharedSymbol, UniqueSymbol)> = scope
                .locals
                .as_slice()
                .iter()
                .copied()
                .filter_map(|local| {
                    let name = self.symbol_table.name(&local);
                    if self.unresolved_hoists.get(&name).map(|u| u.spanned.item) == Some(local) {
                        Some((name, local))
                    } else {
                        None
                    }
                })
                .collect();
            for (name, local) in to_remove {
                scope.locals.remove(&local);
                if propagate_unresolved_to_parent {
                    self.bind_local_current(name, local);
                }
            }
            for entry in self.unresolved_hoists.values_mut() {
                if entry.max_def_depth > new_top {
                    entry.max_def_depth = new_top;
                    entry.origin_arm = new_top_arm;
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

    /// Walks a `CST` to produce an `SST`.
    /// This is fairly standard - hoisting happens in
    /// `self.assign`, `self.lambda`, and `self.symbol`.
    fn walk(&mut self, tree: Spanned<CST>) -> Result<Spanned<SST>, Syntax> {
        let sst: SST = match tree.item {
            CST::Base(Base::Wildcard) => {
                return Err(Syntax::error(
                    "`_` is only valid as a wildcard pattern (e.g. `_ -> ...` or `| _ -> ...`) and cannot be read as a value",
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
                let cur_depth = self.scopes.len() - 1;
                let cur_arm = self.current_arm_at_depth(cur_depth);
                if let Some(unresolved_u) = self.unresolved_hoists.get(&sym).map(|e| e.spanned.item)
                {
                    if let Some(bound) = self.try_resolve_excluding(sym, Some(unresolved_u)) {
                        SST::Base(Base::Symbol(bound))
                    } else {
                        let entry = self.unresolved_hoists.get_mut(&sym).unwrap();
                        let unique = entry.spanned.item;
                        if entry.max_def_depth > cur_depth {
                            entry.max_def_depth = cur_depth;
                            entry.origin_arm = cur_arm;
                        }
                        self.capture_all(sym, unique);
                        self.bind_local_current(sym, unique);
                        SST::Base(Base::Symbol(unique))
                    }
                } else if let Some(unique) = self.try_resolve(sym) {
                    SST::Base(Base::Symbol(unique))
                } else {
                    SST::Base(Base::Label(UniqueSymbol(0), name))
                }
            }
            CST::Base(Base::Tuple(tuple)) => self.tuple(tuple)?,
            CST::Base(Base::List(items)) => self.hoist_list(items)?,
            CST::Base(Base::Record(fields)) => self.hoist_record(fields)?,
            CST::Base(Base::NominalRecord(name, fields)) => {
                self.hoist_nominal_record(name, fields)?
            }
            CST::Base(Base::RecordUpdate(base, fields)) => {
                self.hoist_record_update(*base, fields)?
            }
            CST::Base(Base::NominalRecordUpdate(name, base, fields)) => {
                self.hoist_nominal_record_update(name, *base, fields)?
            }
            CST::Base(Base::Field(rec, name)) => self.hoist_field(*rec, name)?,
            CST::Base(Base::Assign(pattern, expression)) => {
                self.assign(*pattern, *expression, false)?
            }
            CST::Base(Base::DeclareMut(pattern, expression)) => {
                self.assign(*pattern, *expression, true)?
            }
            CST::Base(Base::MutAssign(pattern, expression)) => {
                self.mut_assign(*pattern, *expression)?
            }
            CST::Lambda(Lambda { arg, body }) => self.lambda(arg, *body)?,
            CST::Base(Base::Call(fun, arg)) => self.call(*fun, *arg)?,
            CST::Base(Base::BinOp(op, left, right)) => self.hoist_binop(op, *left, *right)?,
            CST::Base(Base::UnaryOp(op, expr)) => self.hoist_unary_op(op, *expr)?,
            CST::Base(Base::If(cond, then_branch, else_branch)) => {
                self.hoist_if(*cond, *then_branch, *else_branch)?
            }
            CST::Base(Base::Match(scrutinee, arms)) => self.match_expr(*scrutinee, arms)?,
            CST::Base(Base::Module(body, visibility)) => {
                self.module(*body, visibility)?
            }
            CST::Base(Base::Use(spec)) => self.use_import(*spec, tree.span.clone())?,
            CST::Base(Base::Pub(entries)) => self.pub_decl(*entries, tree.span.clone())?,
            CST::Base(Base::TypeUse(tu)) => self.hoist_type_use(*tu)?,
            CST::Base(Base::Effect(symbol, name)) => {
                let unique = self.resolve_bind(symbol, false, false);
                SST::Base(Base::Effect(unique, name))
            }
            CST::Base(Base::EffectAlias(name, row)) => {
                let depth = self.scopes.len();
                if let Some(ctx) = self.module_pub_stack.last_mut() {
                    if depth == ctx.scope_depth {
                        ctx.declared_types.insert(name.clone());
                    }
                }
                SST::Base(Base::EffectAlias(name, row))
            }
            CST::Base(Base::Builtin(b)) => SST::Base(Base::Builtin(b)),
            CST::Base(Base::TypeDecl(td)) => self.hoist_type_decl(*td)?,
            CST::Base(Base::Trait(decl)) => self.hoist_trait(*decl),
            CST::Base(Base::Impl(decl)) => self.hoist_impl(*decl)?,
            CST::Base(Base::TypeAscribe(expr, ty)) => self.hoist_type_ascribe(*expr, *ty)?,
            CST::Base(Base::Raise(expr)) => self.hoist_raise(*expr)?,
            CST::Base(Base::Warn(expr)) => self.hoist_warn(*expr)?,
            CST::Base(Base::Defer(expr)) => self.hoist_defer(*expr)?,
            CST::Base(Base::Restart { body, arms }) => self.restart_expr(*body, arms)?,
            CST::Base(Base::Handle {
                body,
                arms,
                cap_binding,
            }) => self.handle_expr(*body, arms, cap_binding.map(|b| *b))?,
        };

        Ok(Spanned::new(sst, tree.span))
    }

    #[inline(never)]
    fn hoist_nominal_record(
        &mut self,
        name: String,
        fields: Vec<(String, Spanned<CST>)>,
    ) -> Result<SST, Syntax> {
        let mut sst_fields = Vec::with_capacity(fields.len());
        for (k, val) in fields {
            sst_fields.push((k, self.walk(val)?));
        }
        Ok(SST::Base(Base::NominalRecord(name, sst_fields)))
    }

    #[inline(never)]
    fn hoist_nominal_record_update(
        &mut self,
        name: String,
        base: Spanned<CST>,
        fields: Vec<(String, Spanned<CST>)>,
    ) -> Result<SST, Syntax> {
        let sst_base = self.walk(base)?;
        let mut sst_fields = Vec::with_capacity(fields.len());
        for (k, val) in fields {
            sst_fields.push((k, self.walk(val)?));
        }
        Ok(SST::Base(Base::NominalRecordUpdate(
            name,
            Box::new(sst_base),
            sst_fields,
        )))
    }

    #[inline(never)]
    fn hoist_field(&mut self, rec: Spanned<CST>, name: String) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::field(self.walk(rec)?, name)))
    }

    #[inline(never)]
    fn hoist_unary_op(
        &mut self,
        op: crate::construct::tree::UnaryOp,
        expr: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::unary_op(op, self.walk(expr)?)))
    }

    #[inline(never)]
    fn hoist_type_ascribe(
        &mut self,
        expr: Spanned<CST>,
        ty: Spanned<crate::construct::tree::TypeExpr>,
    ) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::TypeAscribe(
            Box::new(self.walk(expr)?),
            Box::new(ty),
        )))
    }

    #[inline(never)]
    fn hoist_raise(&mut self, expr: Spanned<CST>) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::Raise(Box::new(self.walk(expr)?))))
    }

    #[inline(never)]
    fn hoist_warn(&mut self, expr: Spanned<CST>) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::Warn(Box::new(self.walk(expr)?))))
    }

    #[inline(never)]
    fn hoist_list(&mut self, items: Vec<Spanned<CST>>) -> Result<SST, Syntax> {
        let mut sst_items = Vec::with_capacity(items.len());
        for item in items {
            sst_items.push(self.walk(item)?);
        }
        Ok(SST::Base(Base::List(sst_items)))
    }

    #[inline(never)]
    fn hoist_record(&mut self, fields: Vec<(String, Spanned<CST>)>) -> Result<SST, Syntax> {
        let mut sst_fields = Vec::with_capacity(fields.len());
        for (name, val) in fields {
            sst_fields.push((name, self.walk(val)?));
        }
        Ok(SST::Base(Base::Record(sst_fields)))
    }

    #[inline(never)]
    fn hoist_record_update(
        &mut self,
        base: Spanned<CST>,
        fields: Vec<(String, Spanned<CST>)>,
    ) -> Result<SST, Syntax> {
        let sst_base = self.walk(base)?;
        let mut sst_fields = Vec::with_capacity(fields.len());
        for (name, val) in fields {
            sst_fields.push((name, self.walk(val)?));
        }
        Ok(SST::Base(Base::RecordUpdate(Box::new(sst_base), sst_fields)))
    }

    #[inline(never)]
    fn hoist_binop(
        &mut self,
        op: crate::construct::tree::BinOp,
        left: Spanned<CST>,
        right: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::binop(op, self.walk(left)?, self.walk(right)?)))
    }

    #[inline(never)]
    fn hoist_if(
        &mut self,
        cond: Spanned<CST>,
        then_branch: Spanned<CST>,
        else_branch: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        let sst_cond = self.walk(cond)?;
        self.enter_arm();
        let sst_then = self.walk(then_branch);
        self.exit_arm();
        self.enter_arm();
        let sst_else = self.walk(else_branch);
        self.exit_arm();
        Ok(SST::Base(Base::if_expr(sst_cond, sst_then?, sst_else?)))
    }

    #[inline(never)]
    fn hoist_type_decl(
        &mut self,
        td: TypeDecl<Spanned<CST>, SharedSymbol>,
    ) -> Result<SST, Syntax> {
        let mut contract_entry: Option<(String, UniqueSymbol)> = None;
        let body = match td.body {
            TypeDeclBody::Adt(vs) => TypeDeclBody::Adt(vs),
            TypeDeclBody::Alias(te) => TypeDeclBody::Alias(te),
            TypeDeclBody::Contract {
                base,
                predicate,
                check_sym,
                check_field_name,
            } => {
                let pred_sst = self.walk(*predicate)?;
                let check_unique = self.resolve_bind(check_sym, false, false);
                contract_entry = Some((check_field_name.clone(), check_unique));
                TypeDeclBody::Contract {
                    base,
                    predicate: Box::new(pred_sst),
                    check_sym: check_unique,
                    check_field_name,
                }
            }
            TypeDeclBody::Record { fields, contract } => {
                let contract = match contract {
                    Some(c) => {
                        let pred_sst = self.walk(*c.predicate)?;
                        let check_unique = self.resolve_bind(c.check_sym, false, false);
                        contract_entry = Some((c.check_field_name.clone(), check_unique));
                        Some(Box::new(crate::construct::tree::RecordContract {
                            predicate: Box::new(pred_sst),
                            check_sym: check_unique,
                            check_field_name: c.check_field_name,
                        }))
                    }
                    None => None,
                };
                TypeDeclBody::Record { fields, contract }
            }
        };
        let depth = self.scopes.len();
        if let Some(ctx) = self.module_pub_stack.last_mut() {
            if depth == ctx.scope_depth {
                ctx.declared_types.insert(td.name.clone());
                if let Some(ce) = contract_entry {
                    ctx.contract_fields.insert(td.name.clone(), ce);
                }
            }
        }
        Ok(SST::Base(Base::TypeDecl(Box::new(TypeDecl {
            name: td.name,
            params: td.params,
            is_opaque: td.is_opaque,
            body,
        }))))
    }

    #[inline(never)]
    fn hoist_trait(&mut self, decl: TraitDecl<SharedSymbol>) -> SST {
        let trait_unique = self.resolve_bind(decl.sym.item, false, false);
        let depth = self.scopes.len();
        if let Some(ctx) = self.module_pub_stack.last_mut() {
            if depth == ctx.scope_depth {
                ctx.declared_types.insert(decl.name.clone());
            }
        }
        let mut methods = Vec::with_capacity(decl.methods.len());
        for m in decl.methods {
            let m_unique = self.resolve_bind(m.sym.item, false, false);
            methods.push(TraitMethodSig {
                name: m.name,
                sym: Spanned::new(m_unique, m.sym.span),
                ty: m.ty,
            });
        }
        SST::Base(Base::Trait(Box::new(TraitDecl {
            name: decl.name,
            sym: Spanned::new(trait_unique, decl.sym.span),
            params: decl.params,
            effect_param: decl.effect_param,
            methods,
        })))
    }

    #[inline(never)]
    fn hoist_impl(&mut self, mut decl: ImplDecl<Spanned<CST>, SharedSymbol>) -> Result<SST, Syntax> {
        let dict_unique = self.resolve_bind(decl.dict_sym, false, false);
        let depth = self.scopes.len();
        if let Some(ctx) = self.module_pub_stack.last_mut() {
            if depth == ctx.scope_depth {
                if ctx.impl_dicts.iter().any(|(n, _)| n == &decl.dict_field_name) {
                    let base = decl.dict_field_name.clone();
                    let mut suffix = 1usize;
                    while ctx
                        .impl_dicts
                        .iter()
                        .any(|(n, _)| *n == format!("{}_{}", base, suffix))
                    {
                        suffix += 1;
                    }
                    decl.dict_field_name = format!("{}_{}", base, suffix);
                }
                ctx.impl_dicts
                    .push((decl.dict_field_name.clone(), dict_unique));
            }
        }
        let mut sst_methods = Vec::with_capacity(decl.methods.len());
        for (m_name, m_span, m_expr) in decl.methods {
            sst_methods.push((m_name, m_span, self.walk(m_expr)?));
        }
        Ok(SST::Base(Base::Impl(Box::new(ImplDecl {
            constraints: decl.constraints,
            trait_name: decl.trait_name,
            trait_span: decl.trait_span,
            target: decl.target,
            effect: decl.effect,
            dict_sym: dict_unique,
            dict_field_name: decl.dict_field_name,
            methods: sst_methods,
        }))))
    }

    #[inline(never)]
    fn hoist_defer(&mut self, expr: Spanned<CST>) -> Result<SST, Syntax> {
        let body_span = expr.span.clone();
        self.enter_scope();
        let sst_body = self.walk(expr)?;
        let scope = self.exit_eager_scope().unwrap();
        Ok(SST::ScopedDefer(Box::new(ScopedLambda::new(
            Spanned::new(Pattern::Wildcard, body_span),
            sst_body,
            scope,
        ))))
    }

    /// Rejects an immutable `=` binding that shadows an active `mut` variable
    /// in the same function scope, guiding the user toward `:=`.
    fn check_not_shadowing_mut(&self, shared: SharedSymbol, span: &Span) -> Result<(), Syntax> {
        if let Some(existing) = self.local_symbol(shared) {
            if self.mutable_symbols.contains(&existing) {
                let name = self
                    .shared_names
                    .get(&shared)
                    .map(|s| s.as_str())
                    .unwrap_or("variable");
                return Err(Syntax::error(
                    &format!(
                        "Cannot shadow mutable variable `{}` with `=` in the same scope",
                        name
                    ),
                    span,
                )
                .with_hint(format!(
                    "use `{} := ...` to mutate it, or choose a distinct name",
                    name
                )));
            }
        }
        Ok(())
    }

    /// Walks a binding pattern, allocating fresh local `UniqueSymbol`s in the
    /// current scope (shadowing any earlier or outer binding without mutating
    /// it). When `is_mut` is `true`, newly bound symbols are registered in
    /// `self.mutable_symbols` so `:=` may mutate them. When
    /// `forbid_shadowing_mut` is `true`, shadowing an active `mut` binding in
    /// the same scope with `=` is rejected with a hint suggesting `:=`.
    fn walk_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        is_mut: bool,
        always_fresh: bool,
        forbid_shadowing_mut: bool,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        let span = pattern.span;
        let item = match pattern.item {
            Pattern::Wildcard => Pattern::Wildcard,
            Pattern::Symbol(name) => {
                if forbid_shadowing_mut {
                    self.check_not_shadowing_mut(name, &span)?;
                }
                Pattern::Symbol(self.resolve_bind(name, is_mut, always_fresh))
            }
            Pattern::Lit(l) => Pattern::Lit(l),
            Pattern::Label(name, p) => Pattern::Label(
                name,
                Box::new(self.walk_pattern(*p, is_mut, always_fresh, forbid_shadowing_mut)?),
            ),
            Pattern::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_pattern(c, is_mut, always_fresh, forbid_shadowing_mut))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Pattern::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_pattern(c, is_mut, always_fresh, forbid_shadowing_mut))
                    .collect::<Result<Vec<_>, _>>()?,
                rest: match rest {
                    Some(r) => Some(Box::new(self.walk_pattern(
                        *r,
                        is_mut,
                        always_fresh,
                        forbid_shadowing_mut,
                    )?)),
                    None => None,
                },
            },
            Pattern::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| {
                        Ok((
                            k,
                            self.walk_pattern(p, is_mut, always_fresh, forbid_shadowing_mut)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                open,
            },
            Pattern::Typed(inner, ty) => Pattern::Typed(
                Box::new(self.walk_pattern(
                    *inner,
                    is_mut,
                    always_fresh,
                    forbid_shadowing_mut,
                )?),
                ty,
            ),
            Pattern::As(alias, inner) => {
                if forbid_shadowing_mut {
                    self.check_not_shadowing_mut(alias.item, &alias.span)?;
                }
                let bound = self.resolve_bind(alias.item, is_mut, always_fresh);
                Pattern::As(
                    Spanned::new(bound, alias.span),
                    Box::new(self.walk_pattern(
                        *inner,
                        is_mut,
                        always_fresh,
                        forbid_shadowing_mut,
                    )?),
                )
            }
        };

        Ok(Spanned::new(item, span))
    }

    /// Walks the LHS pattern of an explicit mutation (`pattern := expr`),
    /// verifying that every bound target resolves to an existing `mut` binding.
    fn walk_mut_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        let span = pattern.span;
        let item = match pattern.item {
            Pattern::Wildcard => Pattern::Wildcard,
            Pattern::Symbol(shared) => {
                let name = self
                    .shared_names
                    .get(&shared)
                    .map(|s| s.as_str())
                    .unwrap_or("variable")
                    .to_string();
                match self.try_resolve(shared) {
                    Some(unique) if self.mutable_symbols.contains(&unique) => {
                        Pattern::Symbol(unique)
                    }
                    Some(_) => {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot mutate immutable variable `{}`; declare it with `mut {} = ...` or model state with an algebraic effect",
                                name, name
                            ),
                            &span,
                        ))
                    }
                    None => {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot mutate undeclared variable `{}`; declare it first with `mut {} = ...`",
                                name, name
                            ),
                            &span,
                        ))
                    }
                }
            }
            Pattern::Lit(l) => Pattern::Lit(l),
            Pattern::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_mut_pattern(*p)?))
            }
            Pattern::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_mut_pattern(c))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Pattern::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_mut_pattern(c))
                    .collect::<Result<Vec<_>, _>>()?,
                rest: match rest {
                    Some(r) => Some(Box::new(self.walk_mut_pattern(*r)?)),
                    None => None,
                },
            },
            Pattern::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| Ok((k, self.walk_mut_pattern(p)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
                open,
            },
            Pattern::Typed(inner, ty) => {
                Pattern::Typed(Box::new(self.walk_mut_pattern(*inner)?), ty)
            }
            Pattern::As(alias, inner) => {
                let shared = alias.item;
                let name = self
                    .shared_names
                    .get(&shared)
                    .map(|s| s.as_str())
                    .unwrap_or("variable")
                    .to_string();
                let bound = match self.try_resolve(shared) {
                    Some(unique) if self.mutable_symbols.contains(&unique) => unique,
                    Some(_) => {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot mutate immutable variable `{}`; declare it with `mut {} = ...` or model state with an algebraic effect",
                                name, name
                            ),
                            &alias.span,
                        ))
                    }
                    None => {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot mutate undeclared variable `{}`; declare it first with `mut {} = ...`",
                                name, name
                            ),
                            &alias.span,
                        ))
                    }
                };
                Pattern::As(
                    Spanned::new(bound, alias.span),
                    Box::new(self.walk_mut_pattern(*inner)?),
                )
            }
        };

        Ok(Spanned::new(item, span))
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
            Pattern::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| (k, self.walk_match_pattern(p)))
                    .collect(),
                open,
            },
            Pattern::Typed(inner, ty) => {
                Pattern::Typed(Box::new(self.walk_match_pattern(*inner)), ty)
            }
            Pattern::As(alias, inner) => {
                let bound = self.resolve_bind(alias.item, false, true);
                Pattern::As(
                    Spanned::new(bound, alias.span),
                    Box::new(self.walk_match_pattern(*inner)),
                )
            }
        };

        Spanned::new(item, pattern.span)
    }

    /// Interns or looks up a `SharedSymbol` for `name` (used when expanding
    /// renamed exports via wildcard `use m.{..}`).
    fn intern_shared_name(&mut self, name: &str) -> SharedSymbol {
        if let Some(&shared) = self.name_to_shared.get(name) {
            shared
        } else {
            let shared = SharedSymbol(self.shared_names.len());
            self.shared_names.insert(shared, name.to_string());
            self.name_to_shared.insert(name.to_string(), shared);
            shared
        }
    }

    /// Checks whether `name` is currently bound in scope at `depth` (ignoring
    /// expired match-arm locals) in O(1) time.
    fn scope_has_symbol_at(&self, depth: usize, name: SharedSymbol) -> bool {
        self.scope_indices[depth]
            .lookup_local(&self.scopes[depth], name)
            .is_some()
    }

    fn is_hidden_mod_symbol(&self, sym: SharedSymbol) -> bool {
        self.shared_names
            .get(&sym)
            .is_some_and(|name| name.ends_with("#mod"))
    }

    fn hidden_mod_visible_floor(&self) -> usize {
        self.isolated_mod_floor.last().copied().unwrap_or(0)
    }

    /// Resolves the root identifier of a `use` import. Walks lexical scopes
    /// innermost-to-outermost, preferring an explicit local binding `name` at a
    /// given scope over a compiler-injected hidden sibling module `<name>#mod`,
    /// while respecting [`ModuleVisibility::PrivateIsolated`] boundaries.
    fn resolve_use_root(
        &mut self,
        root_name: &str,
        root_shared: SharedSymbol,
        span: Span,
    ) -> UniqueSymbol {
        let hidden_shared = self
            .name_to_shared
            .get(&crate::compiler::hidden_mod_name(root_name))
            .copied();
        let mod_floor = self.hidden_mod_visible_floor();
        if let Some(hs) = hidden_shared {
            for depth in (0..self.scopes.len()).rev() {
                if self.scope_has_symbol_at(depth, root_shared) {
                    return self.resolve_symbol(root_shared, span);
                }
                if depth >= mod_floor && self.scope_has_symbol_at(depth, hs) {
                    return self.resolve_symbol(hs, span);
                }
            }
        }
        self.resolve_symbol(root_shared, span)
    }

    /// Computes the compile-time [`ModuleShape`] of a hoisted expression when
    /// it refers to a statically known `mod do ... end` or file module
    /// (directly, via an alias, or via nested field projections such as
    /// `outer.inner`).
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
                let type_exports = module
                    .type_exports
                    .as_ref()
                    .map(|ts| ts.iter().map(|(exp, _)| exp.clone()).collect())
                    .unwrap_or_default();
                Some(ModuleShape {
                    exports,
                    type_exports,
                })
            }
            SST::Base(Base::Symbol(unique)) => self.module_shapes.get(unique).cloned(),
            SST::Base(Base::Field(rec, field)) => {
                self.shape_of_sst(&rec.item)?.find_field(field)
            }
            _ => None,
        }
    }

    fn record_shape(&mut self, pattern: &Pattern<UniqueSymbol>, rhs: &SST) {
        match pattern {
            Pattern::Symbol(unique) => {
                if let Some(shape) = self.shape_of_sst(rhs) {
                    self.module_shapes.insert(*unique, shape);
                }
            }
            Pattern::Typed(inner, _) => self.record_shape(&inner.item, rhs),
            Pattern::As(alias, inner) => {
                if let Some(shape) = self.shape_of_sst(rhs) {
                    self.module_shapes.insert(alias.item, shape);
                }
                self.record_shape(&inner.item, rhs);
            }
            _ => {}
        }
    }

    #[inline(never)]
    fn hoist_type_use(
        &mut self,
        tu: (Spanned<CST>, Vec<(String, String)>),
    ) -> Result<SST, Syntax> {
        let (module_expr, imports) = tu;
        Ok(SST::Base(Base::TypeUse(Box::new((
            self.walk(module_expr)?,
            imports,
        )))))
    }

    #[inline(never)]
    fn pub_decl(
        &mut self,
        entries: Vec<(Spanned<String>, Spanned<String>)>,
        span: Span,
    ) -> Result<SST, Syntax> {
        let depth = self.scopes.len();
        let ctx = self.module_pub_stack.last_mut().ok_or_else(|| {
            Syntax::error("`@pub` export directives are only allowed at module top level", &span)
        })?;
        if depth != ctx.scope_depth {
            return Err(Syntax::error(
                "`@pub` export directives are only allowed at module top level",
                &span,
            ));
        }
        ctx.has_pub = true;
        ctx.pub_entries.extend(entries);
        Ok(SST::Base(Base::Lit(crate::common::Lit::Unit)))
    }

    /// Lowers a `use` (or `@pub use`) import into a local lexical binding,
    /// structural record destructuring, and/or compile-time [`Base::TypeUse`].
    #[inline(never)]
    fn use_import(&mut self, spec: UseImport<SharedSymbol>, span: Span) -> Result<SST, Syntax> {
        if spec.is_pub {
            let depth = self.scopes.len();
            let valid_depth = self
                .module_pub_stack
                .last()
                .is_some_and(|ctx| ctx.scope_depth == depth);
            if !valid_depth {
                return Err(Syntax::error(
                    "`@pub use` is only allowed at module top level",
                    &span,
                ));
            }
            if let Some(ctx) = self.module_pub_stack.last_mut() {
                ctx.has_pub = true;
            }
        }

        let root_unique = self.resolve_use_root(&spec.root_name, spec.root.item, spec.root.span.clone());
        let mut target = Spanned::new(SST::Base(Base::Symbol(root_unique)), spec.root.span);
        for seg in spec.path {
            let combined = Span::combine(&target.span, &seg.span);
            target = Spanned::new(SST::Base(Base::field(target, seg.item)), combined);
        }

        let target_shape = self.shape_of_sst(&target.item);
        let depth = self.scopes.len();

        match spec.items {
            UseItems::Whole(local_sym) => {
                let unique = self.resolve_bind(local_sym.item, false, false);
                self.use_import_syms.insert(unique);
                if spec.is_pub {
                    self.pub_use_import_syms.insert(unique);
                }
                if let Some(shape) = target_shape {
                    self.module_shapes.insert(unique, shape);
                }
                if spec.is_pub {
                    if let Some(local_name) = self.shared_names.get(&local_sym.item).cloned() {
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            ctx.pub_entries.push((
                                Spanned::new(local_name.clone(), local_sym.span.clone()),
                                Spanned::new(local_name, local_sym.span.clone()),
                            ));
                        }
                    }
                }
                Ok(SST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(unique), local_sym.span),
                    target,
                )))
            }
            UseItems::Named(entries) => {
                let mut record_pats = Vec::with_capacity(entries.len());
                let mut type_imports: Vec<(String, String)> = Vec::new();
                for (field_name, local_sym) in entries {
                    let local_name = self
                        .shared_names
                        .get(&local_sym.item)
                        .cloned()
                        .unwrap_or_else(|| field_name.clone());
                    if let Some(ref shape) = target_shape {
                        let is_runtime = shape.has_runtime_export(&field_name);
                        let is_type = shape.has_type_export(&field_name);
                        if !is_runtime && !is_type {
                            let mut public_names: Vec<&str> = shape
                                .exports
                                .iter()
                                .map(|(n, _, _)| n.as_str())
                                .filter(|n| !n.starts_with("__") && !n.contains('#'))
                                .collect();
                            for exported_ty in &shape.type_exports {
                                if !exported_ty.starts_with("__") && !exported_ty.contains('#') {
                                    public_names.push(exported_ty.as_str());
                                }
                            }
                            public_names.sort_unstable();
                            public_names.dedup();
                            let hint = if let Some(best) =
                                crate::compiler::syntax::closest_ident_suggestion(
                                    &field_name,
                                    public_names.iter().copied(),
                                )
                            {
                                Some(format!("did you mean `{}`?", best))
                            } else if !public_names.is_empty() {
                                let preview: Vec<String> = public_names
                                    .iter()
                                    .take(6)
                                    .map(|n| format!("`{}`", n))
                                    .collect();
                                let more = if public_names.len() > 6 { ", ..." } else { "" };
                                Some(format!(
                                    "exported by `{}`: {}{} (if `{}` is private, add it to `@pub {{ ... }}`)",
                                    spec.root_name,
                                    preview.join(", "),
                                    more,
                                    field_name
                                ))
                            } else {
                                None
                            };
                            let msg = format!(
                                "Module `{}` does not export `{}`",
                                spec.root_name, field_name
                            );
                            return Err(match hint {
                                Some(h) => Syntax::error_with_note(
                                    &msg,
                                    Note::new_with_hint(&h, &local_sym.span),
                                ),
                                None => Syntax::error(&msg, &local_sym.span),
                            });
                        }
                        if is_runtime {
                            let unique = self.resolve_bind(local_sym.item, false, false);
                            self.use_import_syms.insert(unique);
                            if spec.is_pub {
                                self.pub_use_import_syms.insert(unique);
                            }
                            if let Some(sub) = shape.find_field(&field_name) {
                                self.module_shapes.insert(unique, sub);
                            }
                            record_pats.push((
                                field_name.clone(),
                                Spanned::new(Pattern::Symbol(unique), local_sym.span.clone()),
                            ));
                        }
                        if is_type {
                            type_imports.push((field_name.clone(), local_name.clone()));
                            if let Some(ctx) = self.module_pub_stack.last_mut() {
                                if depth == ctx.scope_depth {
                                    ctx.imported_types
                                        .insert(local_name.clone(), field_name.clone());
                                }
                            }
                        }
                        if spec.is_pub {
                            if let Some(ctx) = self.module_pub_stack.last_mut() {
                                ctx.pub_entries.push((
                                    Spanned::new(local_name.clone(), local_sym.span.clone()),
                                    Spanned::new(local_name, local_sym.span.clone()),
                                ));
                            }
                        }
                    } else {
                        let unique = self.resolve_bind(local_sym.item, false, false);
                        self.use_import_syms.insert(unique);
                        if spec.is_pub {
                            self.pub_use_import_syms.insert(unique);
                        }
                        record_pats.push((
                            field_name,
                            Spanned::new(Pattern::Symbol(unique), local_sym.span.clone()),
                        ));
                        if spec.is_pub {
                            if let Some(ctx) = self.module_pub_stack.last_mut() {
                                ctx.pub_entries.push((
                                    Spanned::new(local_name.clone(), local_sym.span.clone()),
                                    Spanned::new(local_name, local_sym.span.clone()),
                                ));
                            }
                        }
                    }
                }
                if let Some(ref shape) = target_shape {
                    let at_mod_top = self
                        .module_pub_stack
                        .last()
                        .is_some_and(|ctx| depth == ctx.scope_depth);
                    let bind_contracts = spec.is_pub || (at_mod_top && !type_imports.is_empty());
                    if spec.is_pub || bind_contracts {
                        for (field_name, _, _) in &shape.exports {
                            let is_impl = field_name.starts_with("__impl_");
                            let is_contract = field_name.starts_with("__contract_");
                            if ((spec.is_pub && is_impl) || (bind_contracts && is_contract))
                                && !record_pats.iter().any(|(f, _)| f == field_name)
                            {
                                let shared = self.intern_shared_name(field_name);
                                let unique = self.resolve_bind(shared, false, true);
                                record_pats.push((
                                    field_name.clone(),
                                    Spanned::new(Pattern::Symbol(unique), span.clone()),
                                ));
                                if let Some(ctx) = self.module_pub_stack.last_mut() {
                                    if depth == ctx.scope_depth {
                                        if spec.is_pub {
                                            ctx.impl_dicts.push((field_name.clone(), unique));
                                        } else if is_contract {
                                            ctx.imported_contracts
                                                .push((field_name.clone(), unique));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if record_pats.is_empty() && !type_imports.is_empty() {
                    return Ok(SST::Base(Base::TypeUse(Box::new((target, type_imports)))));
                }
                let assign = SST::Base(Base::assign(
                    Spanned::new(
                        Pattern::Record {
                            name: None,
                            fields: record_pats,
                            open: true,
                        },
                        span.clone(),
                    ),
                    target.clone(),
                ));
                if type_imports.is_empty() {
                    Ok(assign)
                } else {
                    Ok(SST::Base(Base::Block(vec![
                        Spanned::new(
                            SST::Base(Base::TypeUse(Box::new((target, type_imports)))),
                            span.clone(),
                        ),
                        Spanned::new(assign, span),
                    ])))
                }
            }
            UseItems::Wildcard => {
                let shape = target_shape.ok_or_else(|| {
                    Syntax::error(
                        "Wildcard import `use ...{..}` requires a statically known module; list fields explicitly like `use m.{a, b}`",
                        &span,
                    )
                })?;

                let mut type_imports: Vec<(String, String)> = Vec::new();
                for tname in &shape.type_exports {
                    type_imports.push((tname.clone(), tname.clone()));
                    if let Some(ctx) = self.module_pub_stack.last_mut() {
                        if depth == ctx.scope_depth {
                            ctx.imported_types.insert(tname.clone(), tname.clone());
                        }
                        if spec.is_pub {
                            ctx.pub_entries.push((
                                Spanned::new(tname.clone(), span.clone()),
                                Spanned::new(tname.clone(), span.clone()),
                            ));
                        }
                    }
                }

                if shape.exports.is_empty() {
                    if !type_imports.is_empty() {
                        return Ok(SST::Base(Base::TypeUse(Box::new((target, type_imports)))));
                    }
                    return Ok(SST::Base(Base::assign(
                        Spanned::new(Pattern::Wildcard, span),
                        target,
                    )));
                }

                let mut record_pats = Vec::with_capacity(shape.exports.len());
                for (field_name, _orig_shared, sub) in shape.exports {
                    if crate::compiler::interface::is_reserved_compiler_ident(&field_name)
                        || field_name.ends_with("#mh")
                    {
                        continue;
                    }
                    let is_internal_dict = field_name.starts_with("__impl_")
                        || field_name.starts_with("__contract_");
                    let shared = self.intern_shared_name(&field_name);
                    let unique = self.resolve_bind(shared, false, is_internal_dict);
                    self.use_import_syms.insert(unique);
                    if spec.is_pub {
                        self.pub_use_import_syms.insert(unique);
                    }
                    if let Some(sub_shape) = sub {
                        self.module_shapes.insert(unique, sub_shape);
                    }
                    if spec.is_pub {
                        if is_internal_dict {
                            if let Some(ctx) = self.module_pub_stack.last_mut() {
                                if depth == ctx.scope_depth {
                                    ctx.impl_dicts.push((field_name.clone(), unique));
                                }
                            }
                        } else if !shape.type_exports.contains(&field_name) {
                            if let Some(ctx) = self.module_pub_stack.last_mut() {
                                ctx.pub_entries.push((
                                    Spanned::new(field_name.clone(), span.clone()),
                                    Spanned::new(field_name.clone(), span.clone()),
                                ));
                            }
                        }
                    } else if field_name.starts_with("__contract_") {
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            if depth == ctx.scope_depth {
                                ctx.imported_contracts.push((field_name.clone(), unique));
                            }
                        }
                    }
                    record_pats.push((
                        field_name,
                        Spanned::new(Pattern::Symbol(unique), span.clone()),
                    ));
                }
                let assign = SST::Base(Base::assign(
                    Spanned::new(
                        Pattern::Record {
                            name: None,
                            fields: record_pats,
                            open: true,
                        },
                        span.clone(),
                    ),
                    target.clone(),
                ));
                if type_imports.is_empty() {
                    Ok(assign)
                } else {
                    Ok(SST::Base(Base::Block(vec![
                        Spanned::new(
                            SST::Base(Base::TypeUse(Box::new((target, type_imports)))),
                            span.clone(),
                        ),
                        Spanned::new(assign, span),
                    ])))
                }
            }
        }
    }

    fn validate_module_pub_entries(
        &self,
        scope: &Scope,
        ctx: &ModulePubContext,
    ) -> Result<ModulePubExports, Syntax> {
        let mut local_by_name: HashMap<String, UniqueSymbol> = HashMap::new();
        for &local in scope.locals.as_slice() {
            if scope.is_expired_arm_local(local) {
                continue;
            }
            let shared = self.symbol_table.name(&local);
            if let Some(name) = self.shared_names.get(&shared) {
                if !name.ends_with("#mod") {
                    local_by_name.insert(name.clone(), local);
                }
            }
        }

        let push_disambiguated_internal =
            |exports: &mut Vec<(String, UniqueSymbol)>, base_name: &str, unique: UniqueSymbol| {
                if exports.iter().any(|(_, u)| *u == unique) {
                    return;
                }
                let mut export_name = base_name.to_string();
                if exports.iter().any(|(n, _)| n == &export_name) {
                    let mut suffix = 1usize;
                    while exports
                        .iter()
                        .any(|(n, _)| *n == format!("{}_{}", base_name, suffix))
                    {
                        suffix += 1;
                    }
                    export_name = format!("{}_{}", base_name, suffix);
                }
                exports.push((export_name, unique));
            };

        let mut exports: Vec<(String, UniqueSymbol)> = Vec::new();
        let mut type_exports: Vec<(String, String)> = Vec::new();
        let mut seen_exported: HashSet<String> = HashSet::new();
        let mut exported_any_imported_type = false;

        for (local_spanned, exported_spanned) in &ctx.pub_entries {
            let local_name = &local_spanned.item;
            let exported_name = &exported_spanned.item;
            if exported_name.ends_with("#mh") {
                if let Some(&unique) = local_by_name.get(local_name) {
                    if seen_exported.insert(exported_name.clone()) {
                        exports.push((exported_name.clone(), unique));
                    }
                }
                continue;
            }
            if !seen_exported.insert(exported_name.clone()) {
                return Err(Syntax::error(
                    &format!("Duplicate `@pub` export `{}`", exported_name),
                    &exported_spanned.span,
                ));
            }
            let mut found = false;
            if let Some(&unique) = local_by_name.get(local_name) {
                exports.push((exported_name.clone(), unique));
                found = true;
            }
            let is_outer_builtin_export = local_spanned.span.source().is_builtin_std()
                && (self.module_pub_stack.iter().any(|outer| {
                    outer.declared_types.contains(local_name)
                        || outer.imported_types.contains_key(local_name)
                }) || self.external_shapes.values().any(|s| {
                    s.type_exports.contains(local_name)
                        || s.exports.iter().any(|(n, _)| n == local_name)
                }) || self.scopes.iter().any(|s| {
                    s.locals.as_slice().iter().any(|local| {
                        let shared = self.symbol_table.name(local);
                        self.shared_names.get(&shared).is_some_and(|n| n == local_name)
                    })
                }));
            if ctx.declared_types.contains(local_name)
                || ctx.imported_types.contains_key(local_name)
                || is_outer_builtin_export
            {
                type_exports.push((exported_name.clone(), local_name.clone()));
                if ctx.imported_types.contains_key(local_name) {
                    exported_any_imported_type = true;
                }
                if let Some((cfield, cunique)) = ctx.contract_fields.get(local_name) {
                    push_disambiguated_internal(&mut exports, cfield, *cunique);
                }
                found = true;
            }
            if !found {
                return Err(Syntax::error(
                    &format!("Cannot export `{}`: not defined in this module", local_name),
                    &local_spanned.span,
                ));
            }
        }

        for (dict_field, dict_unique) in &ctx.impl_dicts {
            push_disambiguated_internal(&mut exports, dict_field, *dict_unique);
        }
        if exported_any_imported_type {
            for (cfield, cunique) in &ctx.imported_contracts {
                push_disambiguated_internal(&mut exports, cfield, *cunique);
            }
        }

        Ok((exports, type_exports))
    }

    /// Hoists a `mod do ... end` block or file module into an isolated [`ScopedModule`].
    ///
    /// Both file modules and inline `mod do ... end` blocks are private by
    /// default and export ONLY the bindings, types, effects, traits, and
    /// submodules explicitly listed via `@pub { ... }` or `@pub use ...`.
    /// Inline `mod do ... end` blocks retain eager outer-lexical capture for
    /// value-level functors (`spec -> mod do @pub { ... } ... end`), while file
    /// modules forbid outer lexical capture.
    #[inline(never)]
    fn module(
        &mut self,
        body: Spanned<CST>,
        visibility: crate::construct::tree::ModuleVisibility,
    ) -> Result<SST, Syntax> {
        let is_file_module = matches!(
            visibility,
            crate::construct::tree::ModuleVisibility::PrivateByDefault
                | crate::construct::tree::ModuleVisibility::PrivateIsolated
        );
        let is_isolated =
            visibility == crate::construct::tree::ModuleVisibility::PrivateIsolated;
        self.enter_scope();
        let depth = self.scopes.len();
        if is_isolated {
            self.isolated_mod_floor.push(depth - 1);
        }
        self.module_pub_stack.push(ModulePubContext {
            scope_depth: depth,
            ..ModulePubContext::default()
        });
        let saved_unresolved = if is_file_module {
            Some(core::mem::take(&mut self.unresolved_hoists))
        } else {
            None
        };
        let walk_res = self.walk(body);
        let pub_ctx = self.module_pub_stack.pop().unwrap();
        if is_isolated {
            self.isolated_mod_floor.pop();
        }
        let scope = if is_file_module {
            self.exit_scope().unwrap()
        } else {
            self.exit_eager_scope().unwrap()
        };
        let leaked_unresolved =
            saved_unresolved.map(|prev| core::mem::replace(&mut self.unresolved_hoists, prev));
        let sst_body = walk_res?;
        if let Some(leaked) = leaked_unresolved {
            if !leaked.is_empty() {
                return Err(self.format_unresolved_hoists_error(&scope, &leaked));
            }
        }

        let explicit_pub = visibility != crate::construct::tree::ModuleVisibility::InternalOpen
            || pub_ctx.has_pub;
        let (exports, type_exports) = if explicit_pub {
            let (exp, texp) = self.validate_module_pub_entries(&scope, &pub_ctx)?;
            (exp, Some(Box::new(texp)))
        } else {
            let mut exports: Vec<(String, UniqueSymbol)> = Vec::new();
            for &local in scope.locals.as_slice() {
                if scope.is_expired_arm_local(local) {
                    continue;
                }
                let shared = self.symbol_table.name(&local);
                if let Some(name) = self.shared_names.get(&shared) {
                    if name.ends_with("#mod") || name.ends_with("#mh") {
                        continue;
                    }
                    if let Some(existing) = exports.iter_mut().find(|(n, _)| n == name) {
                        existing.1 = local;
                    } else {
                        exports.push((name.clone(), local));
                    }
                }
            }
            (exports, None)
        };

        Ok(SST::ScopedModule(Box::new(ScopedModule {
            body: Box::new(sst_body),
            scope,
            exports,
            type_exports,
        })))
    }

    fn match_expr(
        &mut self,
        scrutinee: Spanned<CST>,
        arms: Vec<MatchArm<Spanned<CST>, SharedSymbol>>,
    ) -> Result<SST, Syntax> {
        let sst_scrutinee = self.walk(scrutinee)?;
        let mut sst_arms = Vec::with_capacity(arms.len());

        for arm in arms {
            self.enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let guard = arm.guard.map(|g| self.walk(g));
            let body = self.walk(arm.body);
            self.exit_arm();
            sst_arms.push(MatchArm {
                pattern,
                guard: guard.transpose()?,
                body: body?,
            });
        }

        Ok(SST::Base(Base::match_expr(sst_scrutinee, sst_arms)))
    }

    /// Hoists `handle <body> with [k] { | <arm> [if <guard>] -> <arm_body> }` into a
    /// [`ScopedHandle`] consisting of:
    /// 1. A 0-arg body thunk scope capturing outer bindings accessed in `body`.
    /// 2. A dispatch closure scope binding `(raised_eff, payload, [cap_record],
    ///    internal_decline)` and hoisting each handler arm with arm-isolated
    ///    pattern shadowing.
    fn handle_expr(
        &mut self,
        body: Spanned<CST>,
        arms: Vec<HandleArm<Spanned<CST>, SharedSymbol>>,
        cap_binding: Option<Spanned<SharedSymbol>>,
    ) -> Result<SST, Syntax> {
        // 1. Body thunk scope
        self.enter_scope();
        let sst_body = self.walk(body)?;
        let body_scope = self.exit_eager_scope().unwrap();

        // 2. Dispatch closure scope
        self.enter_scope();
        let raised_eff_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 1));
        self.local_scope().locals.push(raised_eff_sym);
        let payload_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 2));
        self.local_scope().locals.push(payload_sym);
        let cap_sym = cap_binding.map(|cap| self.resolve_bind(cap.item, false, true));
        let decline_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 5));
        self.local_scope().locals.push(decline_sym);

        let mut sst_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let matcher = match arm.kind {
                HandleArmKind::Effect(eff) => HandleArmMatch::Effect(self.walk(eff)?),
                HandleArmKind::Raise => HandleArmMatch::Raise,
                HandleArmKind::Warn => HandleArmMatch::Warn,
            };
            self.enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let guard = arm.guard.map(|g| self.walk(g));
            let arm_body = self.walk(arm.body);
            self.exit_arm();
            sst_arms.push(ScopedHandleArm {
                matcher,
                pattern,
                guard: guard.transpose()?,
                body: arm_body?,
            });
        }
        let dispatch_scope = self.exit_eager_scope().unwrap();

        Ok(SST::ScopedHandle(Box::new(ScopedHandle {
            body: Box::new(sst_body),
            body_scope,
            arms: sst_arms,
            dispatch_scope,
            raised_eff_sym,
            payload_sym,
            cap_sym,
            decline_sym,
        })))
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
        let body_scope = self.exit_eager_scope().unwrap();

        self.enter_scope();
        let name_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 3));
        self.local_scope().locals.push(name_sym);
        let arg_sym = self.symbol_table.push(SharedSymbol(usize::MAX - 4));
        self.local_scope().locals.push(arg_sym);

        let mut sst_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            self.enter_arm();
            let pattern = self.walk_match_pattern(arm.pattern);
            let arm_body = self.walk(arm.body);
            self.exit_arm();
            sst_arms.push(RestartArm {
                name: arm.name,
                pattern,
                body: arm_body?,
            });
        }
        let dispatch_scope = self.exit_eager_scope().unwrap();

        Ok(SST::ScopedRestart(Box::new(ScopedRestart {
            body: Box::new(sst_body),
            body_scope,
            arms: sst_arms,
            dispatch_scope,
            name_sym,
            arg_sym,
        })))
    }

    /// Binds a non-arm local symbol in the innermost scope and indexes it for
    /// O(1) lookup by name.
    fn bind_local_current(&mut self, name: SharedSymbol, unique: UniqueSymbol) {
        let top = self.scopes.len() - 1;
        if !self.scopes[top].locals.contains(&unique) {
            self.scopes[top].locals.push(unique);
            self.scope_indices[top].insert_local(name, unique);
        }
    }

    /// Looks to see whether a name is defined as a local in
    /// the current scope in O(1) time (checking active `match`-arm shadows
    /// first and skipping expired bindings from finished sibling arms).
    fn local_symbol(&self, name: SharedSymbol) -> Option<UniqueSymbol> {
        let top = self.scopes.len() - 1;
        self.scope_indices[top].lookup_local(&self.scopes[top], name)
    }

    /// Adds a symbol as a captured variable in all scopes.
    /// Used in conjunction with `uncapture_all` to build
    /// hoisting chains.
    fn capture_all(&mut self, name: SharedSymbol, unique_symbol: UniqueSymbol) {
        for (scope, index) in self.scopes.iter_mut().zip(self.scope_indices.iter_mut()) {
            if !scope.nonlocals.contains(&unique_symbol) {
                scope.nonlocals.push(unique_symbol);
                index.insert_nonlocal(name, unique_symbol);
            }
        }
    }

    /// Removes a symbol as a captured variable in all
    /// scopes. This ensures that the hoisting chain
    /// only goes back to the most recent declaration.
    fn uncapture_all(&mut self, name: SharedSymbol, unique_symbol: UniqueSymbol) {
        for (scope, index) in self.scopes.iter_mut().zip(self.scope_indices.iter_mut()) {
            if scope.nonlocals.remove(&unique_symbol) {
                index.remove_nonlocal(name, unique_symbol);
            }
        }
    }

    /// Tries to resolve a variable lookup in O(depth) time:
    /// 1. If this variable is local or nonlocal to this scope, use it.
    /// 2. If this variable is defined in an enclosing scope, capture it in
    ///    every intermediate scope down to the current scope and use it.
    /// 3. If this variable is not defined, return `None`.
    fn try_resolve(&mut self, name: SharedSymbol) -> Option<UniqueSymbol> {
        self.try_resolve_excluding(name, None)
    }

    fn try_resolve_excluding(
        &mut self,
        name: SharedSymbol,
        exclude: Option<UniqueSymbol>,
    ) -> Option<UniqueSymbol> {
        let top = self.scopes.len() - 1;
        if let Some(unique_symbol) =
            self.scope_indices[top].lookup_local_excluding(&self.scopes[top], name, exclude)
        {
            return Some(unique_symbol);
        }
        if let Some(unique_symbol) = self.scope_indices[top].lookup_nonlocal_excluding(name, exclude)
        {
            return Some(unique_symbol);
        }

        let min_depth = if self.is_hidden_mod_symbol(name) {
            self.hidden_mod_visible_floor()
        } else {
            0
        };
        for depth in (min_depth..top).rev() {
            if let Some(unique_symbol) = self.scope_indices[depth]
                .lookup_local_excluding(&self.scopes[depth], name, exclude)
                .or_else(|| self.scope_indices[depth].lookup_nonlocal_excluding(name, exclude))
            {
                for inner in (depth + 1)..=top {
                    if !self.scopes[inner].nonlocals.contains(&unique_symbol) {
                        self.scopes[inner].nonlocals.push(unique_symbol);
                        self.scope_indices[inner].insert_nonlocal(name, unique_symbol);
                    }
                }
                return Some(unique_symbol);
            }
        }

        None
    }

    /// Binds a fresh local variable in the current scope (immutable unless
    /// `is_mut` is `true`).
    ///
    /// If `name` was forward-referenced inside a closure in this scope (e.g.
    /// direct or mutual recursion) and `always_fresh` is `false`, resolves that
    /// pending hoist into the current scope. Otherwise allocates a brand-new
    /// `UniqueSymbol`, shadowing any earlier or outer binding without mutating
    /// it.
    fn resolve_bind(
        &mut self,
        name: SharedSymbol,
        is_mut: bool,
        always_fresh: bool,
    ) -> UniqueSymbol {
        let cur_depth = self.scopes.len() - 1;
        let cur_arm = self.current_arm_at_depth(cur_depth);
        if !always_fresh {
            if let Some(entry) = self.unresolved_hoists.get(&name) {
                if cur_depth <= entry.max_def_depth
                    && entry.origin_arm == cur_arm
                    && self.local_symbol(name).is_none()
                {
                    let unique_symbol = entry.spanned.item;
                    self.uncapture_all(name, unique_symbol);
                    self.unresolved_hoists.remove(&name);
                    if self.local_scope().is_in_arm() {
                        self.local_scope().bind_arm_local(name, unique_symbol);
                    } else {
                        self.bind_local_current(name, unique_symbol);
                    }
                    if is_mut {
                        self.mutable_symbols.insert(unique_symbol);
                    }
                    return unique_symbol;
                }
            }
        }

        let unique_symbol = self.symbol_table.push(name);
        if self.local_scope().is_in_arm() {
            self.local_scope().bind_arm_local(name, unique_symbol);
        } else {
            self.bind_local_current(name, unique_symbol);
        }
        if is_mut {
            self.mutable_symbols.insert(unique_symbol);
        }
        unique_symbol
    }

    /// Resolves a variable reference, checking bound lexical locals/parameters
    /// before falling back to any pending forward hoist.
    fn resolve_symbol(&mut self, name: SharedSymbol, span: Span) -> UniqueSymbol {
        let cur_depth = self.scopes.len() - 1;
        let cur_arm = self.current_arm_at_depth(cur_depth);
        // If `name` is currently pending as an unresolved outer forward hoist,
        // still allow any lexical local/parameter/nonlocal shadowing it to win.
        if let Some(unresolved_u) = self.unresolved_hoists.get(&name).map(|e| e.spanned.item) {
            if let Some(bound) = self.try_resolve_excluding(name, Some(unresolved_u)) {
                return bound;
            }
            let entry = self.unresolved_hoists.get_mut(&name).unwrap();
            let unique_symbol = entry.spanned.item;
            if entry.max_def_depth > cur_depth {
                entry.max_def_depth = cur_depth;
                entry.origin_arm = cur_arm;
            }
            self.capture_all(name, unique_symbol);
            // Record in current scope's locals so eager use-before-assignment
            // in the defining scope fails statically (lazy lambda scopes strip
            // this entry in `exit_scope`).
            self.bind_local_current(name, unique_symbol);
            return unique_symbol;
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
        self.capture_all(name, unique_symbol);
        self.unresolved_hoists.insert(
            name,
            UnresolvedHoist {
                spanned: Spanned::new(unique_symbol, span),
                max_def_depth: cur_depth,
                origin_arm: cur_arm,
            },
        );

        // put it in the local scope so we can check for use before
        self.bind_local_current(name, unique_symbol);
        unique_symbol
    }

    /// Replaces a symbol name with a unique identifier for
    /// that symbol
    fn symbol(&mut self, name: SharedSymbol, span: Span) -> SST {
        if !self.unresolved_hoists.contains_key(&name) && self.try_resolve(name).is_none() {
            if let Some(builtin) = self
                .shared_names
                .get(&name)
                .and_then(|s| Builtin::from_name(s))
            {
                if builtin.visibility() == crate::common::BuiltinVisibility::Public
                    || span.source().is_builtin_std()
                {
                    return SST::Base(Base::Builtin(builtin));
                }
            }
        }
        // if we are hoisting the variable,
        // mark the variable as being used before its lexical
        // definition
        SST::Base(Base::Symbol(self.resolve_symbol(name, span)))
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

    /// Walks an immutable (`pattern = expr`) or mutable (`mut pattern = expr`)
    /// lexical binding. Evaluates `expression` before binding `pattern` so
    /// shadowing (`x = x + 1`, `b, a = a, b`) sees prior values while
    /// forward-referenced recursive lambdas resolve through `unresolved_hoists`.
    fn assign(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        expression: Spanned<CST>,
        is_mut: bool,
    ) -> Result<SST, Syntax> {
        let sst_expression = self.walk(expression)?;
        let sst_pattern = self.walk_pattern(pattern, is_mut, false, !is_mut)?;
        self.record_shape(&sst_pattern.item, &sst_expression.item);

        Ok(SST::Base(Base::assign(sst_pattern, sst_expression)))
    }

    /// Walks an explicit mutation (`pattern := expr`), lowering to an SST
    /// `Base::Assign` targeting the existing mutable `UniqueSymbol`s after
    /// verifying every target was declared with `mut`.
    fn mut_assign(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        expression: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        let sst_expression = self.walk(expression)?;
        let sst_pattern = self.walk_mut_pattern(pattern)?;
        self.record_shape(&sst_pattern.item, &sst_expression.item);

        Ok(SST::Base(Base::assign(sst_pattern, sst_expression)))
    }

    /// Walks a function definition. Lambda parameters always introduce fresh
    /// immutable bindings shadowing any outer names.
    fn is_synthetic_wrapper_pattern(&self, pat: &Pattern<SharedSymbol>) -> bool {
        let is_synth_sym = |sym: &SharedSymbol| {
            self.shared_names.get(sym).is_some_and(|name| {
                name == "__repl_env"
                    || name.starts_with(crate::prelude::HOST_GLOBAL_PARAM_PREFIX)
                    || name.starts_with(DEP_PARAM_PREFIX)
                    || name.ends_with("#mod")
            })
        };
        match pat {
            Pattern::Symbol(sym) => is_synth_sym(sym),
            Pattern::Tuple(elems) if !elems.is_empty() => elems
                .iter()
                .all(|e| self.is_synthetic_wrapper_pattern(&e.item)),
            _ => false,
        }
    }

    fn lambda(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        expression: Spanned<CST>,
    ) -> Result<SST, Syntax> {
        let is_top_wrapper = self.scopes.len() == 1
            && self.has_synthetic_outer_lambda
            && self.is_synthetic_wrapper_pattern(&pattern.item);
        self.enter_scope();
        if is_top_wrapper {
            let depth = self.scopes.len();
            self.module_pub_stack.push(ModulePubContext {
                scope_depth: depth,
                ..ModulePubContext::default()
            });
        }
        let arg = self.walk_pattern(pattern, false, true, false)?;
        if is_top_wrapper && !self.external_shapes.is_empty() {
            self.bind_external_wrapper_shapes(&arg.item);
        }
        let walk_res = self.walk(expression);
        let pub_ctx = if is_top_wrapper {
            self.module_pub_stack.pop()
        } else {
            None
        };
        let scope = self.exit_scope().unwrap();
        let body = Box::new(walk_res?);
        if let Some(ctx) = pub_ctx {
            if ctx.has_pub {
                self.validate_module_pub_entries(&scope, &ctx)?;
                self.wrapper_root_has_pub = true;
                for (local, exported) in ctx.pub_entries {
                    if !exported.item.ends_with("#mh") {
                        self.wrapper_root_pub_locals.insert(local.item.clone());
                        self.wrapper_root_pub_entries.push((local, exported));
                    }
                }
            }
        }

        Ok(SST::ScopedLambda(Box::new(ScopedLambda {
            arg,
            extra_args: Vec::new(),
            body,
            scope,
        })))
    }

    /// Walks a function call.
    fn call(&mut self, fun: Spanned<CST>, arg: Spanned<CST>) -> Result<SST, Syntax> {
        Ok(SST::Base(Base::call(self.walk(fun)?, self.walk(arg)?)))
    }
}

#[cfg(test)]
mod test_super {
    use core::ops::Not;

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
        let result = Hoister::hoist_with_meta(cst, symbols);
        result.is_ok()
    }

    #[test]
    fn use_before() {
        assert!(test_source("x\nx = 0").not());
    }

    #[test]
    fn use_capture_after() {
        assert!(test_source("() -> x\nx = 7"));
    }

    #[test]
    fn use_before_capture_after() {
        assert!(test_source("x\n() -> x\nx = 0").not());
    }

    #[test]
    fn nested_capture() {
        assert!(test_source("_ -> do\n x = _ -> pi\n pi = 3\nend\npi = 3.14"));
    }
}
