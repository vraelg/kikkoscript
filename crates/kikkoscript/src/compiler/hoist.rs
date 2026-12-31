#[cfg(feature = "std")]
use std::collections::hash_map::Entry as MapEntry;
#[cfg(not(feature = "std"))]
use alloc::collections::btree_map::Entry as MapEntry;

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

/// Compile-time export layout of a statically known `module do ... end` or file
/// module binding, enabling wildcard imports (`use math.{..}`), type-only
/// imports (`use db.{ User }`), and re-exported submodules with 100% static
/// lexical scoping.
#[derive(Debug, Clone)]
struct ModuleShape {
    exports: Vec<(String, SharedSymbol, Option<Arc<ModuleShape>>)>,
    type_exports: BTreeSet<String>,
    /// Canonical monotonic origin ID per hidden `__contract_*` / `__impl_*`
    /// export field so repeated or diamond imports deduplicate in O(1).
    internal_origins: HashMap<String, u64>,
}

impl ModuleShape {
    fn find_field(&self, name: &str) -> Option<Arc<ModuleShape>> {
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

    fn str_export_cost(s: &str) -> usize {
        1usize.saturating_add(s.len() / 64)
    }

    fn to_portable_bounded(
        &self,
        origin_id_to_portable: &HashMap<u64, String>,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<PortableModuleShape, Syntax> {
        const LIMIT_MSG: &str =
            "Module export shape exceeded complexity limit (possible exponential nested module re-export DAG)";
        if depth > 128 || *budget == 0 {
            return Err(Syntax::error(LIMIT_MSG, span));
        }
        let mut base_cost = 1usize;
        for (name, _, _) in &self.exports {
            base_cost = base_cost.saturating_add(Self::str_export_cost(name));
            if base_cost > *budget {
                *budget = 0;
                return Err(Syntax::error(LIMIT_MSG, span));
            }
        }
        for tname in &self.type_exports {
            base_cost = base_cost.saturating_add(Self::str_export_cost(tname));
            if base_cost > *budget {
                *budget = 0;
                return Err(Syntax::error(LIMIT_MSG, span));
            }
        }
        for (fname, oid) in &self.internal_origins {
            let tag_cost = origin_id_to_portable
                .get(oid)
                .map_or(1, |s| Self::str_export_cost(s));
            base_cost = base_cost
                .saturating_add(Self::str_export_cost(fname))
                .saturating_add(tag_cost);
            if base_cost > *budget {
                *budget = 0;
                return Err(Syntax::error(LIMIT_MSG, span));
            }
        }
        if base_cost > *budget {
            *budget = 0;
            return Err(Syntax::error(LIMIT_MSG, span));
        }
        *budget -= base_cost;
        let mut exports = Vec::with_capacity(self.exports.len());
        for (name, _, sub) in &self.exports {
            let portable_sub = match sub {
                Some(s) => Some(s.to_portable_bounded(
                    origin_id_to_portable,
                    depth + 1,
                    budget,
                    span,
                )?),
                None => None,
            };
            exports.push((name.clone(), portable_sub));
        }
        let mut internal_origins = BTreeMap::new();
        for (fname, oid) in &self.internal_origins {
            let tag = origin_id_to_portable
                .get(oid)
                .cloned()
                .unwrap_or_else(|| format!("local:{}", oid));
            internal_origins.insert(fname.clone(), tag);
        }
        Ok(PortableModuleShape {
            exports,
            type_exports: self.type_exports.clone(),
            internal_origins,
        })
    }
}

/// Per-module export tracking for `@pub { ... }` and `@pub use ...`.
#[derive(Debug, Clone, Default)]
struct ModulePubContext {
    scope_depth: usize,
    is_file_module: bool,
    has_pub: bool,
    pub_entries: Vec<(Spanned<String>, Spanned<String>)>,
    declared_types: BTreeSet<String>,
    imported_types: HashMap<String, String>,
    contract_fields: Vec<(String, UniqueSymbol)>,
    /// Top-level contracts declared later in this module's block whose runtime
    /// checker symbols were pre-allocated so earlier nested submodules can
    /// forward them cleanly, indexed by deterministic insertion sequence for
    /// O(log C) removal without tombstones.
    upcoming_contracts: BTreeMap<usize, (String, UniqueSymbol)>,
    upcoming_contracts_index: HashMap<UniqueSymbol, usize>,
    next_upcoming_seq: usize,
    imported_contracts: Vec<(String, UniqueSymbol)>,
    impl_dicts: Vec<(String, UniqueSymbol)>,
    /// Deduplication maps by canonical origin ID:
    seen_contract_origins: HashMap<u64, UniqueSymbol>,
    seen_pub_impl_origins: HashMap<u64, UniqueSymbol>,
    seen_local_impl_origins: HashMap<u64, UniqueSymbol>,
    /// O(1) amortized internal impl name disambiguation state.
    used_impl_names: HashSet<String>,
    next_impl_suffix: HashMap<String, usize>,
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

/// Inline 1-element stack for [`ScopeNameIndex`], avoiding a per-binding heap
/// `Vec` allocation in the common non-shadowed case.
#[derive(Debug, Clone)]
enum SymStack {
    One(UniqueSymbol),
    Many(Vec<UniqueSymbol>),
}

/// Transient O(1) lexical name index maintained per active scope on [`Hoister`]
/// (never stored on [`Scope`] or [`SST`], keeping `SST` compact).
#[derive(Debug, Clone, Default)]
struct ScopeNameIndex {
    locals_by_name: HashMap<SharedSymbol, SymStack>,
    nonlocals_by_name: HashMap<SharedSymbol, SymStack>,
}

impl ScopeNameIndex {
    fn push_entry(map: &mut HashMap<SharedSymbol, SymStack>, shared: SharedSymbol, unique: UniqueSymbol) {
        match map.entry(shared) {
            MapEntry::Vacant(v) => {
                v.insert(SymStack::One(unique));
            }
            MapEntry::Occupied(mut o) => match o.get_mut() {
                SymStack::One(first) => {
                    let prev = *first;
                    *o.get_mut() = SymStack::Many(vec![prev, unique]);
                }
                SymStack::Many(stack) => stack.push(unique),
            },
        }
    }

    fn insert_local(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        Self::push_entry(&mut self.locals_by_name, shared, unique);
    }

    fn insert_nonlocal(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        Self::push_entry(&mut self.nonlocals_by_name, shared, unique);
    }

    fn remove_nonlocal(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        if let MapEntry::Occupied(mut o) = self.nonlocals_by_name.entry(shared) {
            match o.get_mut() {
                SymStack::One(u) => {
                    if *u == unique {
                        o.remove();
                    }
                }
                SymStack::Many(stack) => {
                    stack.retain(|u| *u != unique);
                    if stack.is_empty() {
                        o.remove();
                    } else if stack.len() == 1 {
                        let only = stack[0];
                        *o.get_mut() = SymStack::One(only);
                    }
                }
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
        match self.locals_by_name.get(&shared)? {
            SymStack::One(u) => {
                if exclude != Some(*u) && !scope.is_expired_arm_local(*u) {
                    Some(*u)
                } else {
                    None
                }
            }
            SymStack::Many(stack) => stack
                .iter()
                .rev()
                .find(|&&u| exclude != Some(u) && !scope.is_expired_arm_local(u))
                .copied(),
        }
    }

    fn lookup_nonlocal_excluding(
        &self,
        shared: SharedSymbol,
        exclude: Option<UniqueSymbol>,
    ) -> Option<UniqueSymbol> {
        match self.nonlocals_by_name.get(&shared)? {
            SymStack::One(u) => (exclude != Some(*u)).then_some(*u),
            SymStack::Many(stack) => stack
                .iter()
                .rev()
                .find(|&&u| exclude != Some(u))
                .copied(),
        }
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
    /// Reverse lookup from `SharedSymbol` index to its original source name (used
    /// for exporting named bindings from `module do ... end` scopes and diagnostics).
    shared_names: Vec<Option<String>>,
    /// Spillover reverse lookup for sparse or sentinel `SharedSymbol` IDs outside
    /// the dense `shared_names` table; empty on all dense-interned compiles.
    shared_names_overflow: HashMap<SharedSymbol, String>,
    /// Forward lookup from source name to interned `SharedSymbol` (used to
    /// resolve hidden `<name>#mod` sibling module bindings in `use` statements).
    name_to_shared: HashMap<String, SharedSymbol>,
    /// Static export layouts of known module bindings (used for `use m.{..}`).
    module_shapes: HashMap<UniqueSymbol, Arc<ModuleShape>>,
    /// Pre-compiled external dependency module shapes keyed by synthetic wrapper
    /// parameter name (`__kikko_dep_*` / `<name>#mod`), paired with whether
    /// `bind_external_wrapper_shapes` should eagerly lower the shape into
    /// `module_shapes` (`false` for `OpenTopLevel` synthetic parameters whose
    /// raw name can never be targeted by `use`).
    external_shapes: HashMap<String, (Arc<PortableModuleShape>, bool)>,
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
    /// Monotonic canonical origin ID counter for `__contract_*` / `__impl_*`
    /// hidden exports so repeated or diamond re-exports deduplicate in O(1).
    next_internal_origin_id: u64,
    /// Maps each internal `__contract_*` / `__impl_*` symbol to its origin ID.
    sym_internal_origins: HashMap<UniqueSymbol, u64>,
    /// Preserves portable origin tags imported from external `PortableModuleShape`s.
    origin_id_to_portable: HashMap<u64, String>,
    /// Deterministic reverse index from portable/fallback origin tag to origin ID.
    portable_to_origin_id: HashMap<String, u64>,
    /// Pre-allocated `(check_unique, origin_id)` handed from `Hoister::block` to
    /// `hoist_type_decl` for top-level contract declarations.
    preallocated_contract_sym: Option<(UniqueSymbol, u64)>,
    /// Current expression-tree recursion depth in `Hoister::walk`.
    hoist_depth: usize,
    /// `true` while hoisting a Variant A `record` field default expression in
    /// complete lexical isolation from enclosing scopes.
    in_record_default: bool,
    /// Enclosing scopes saved read-only while `in_record_default` is active so
    /// shadowed builtins or in-scope `effect` labels never bypass constant validation.
    saved_default_outer_scopes: Vec<Scope>,
    /// Enclosing scope name indices saved in lockstep with `saved_default_outer_scopes`.
    saved_default_outer_indices: Vec<ScopeNameIndex>,
}

const MAX_HOIST_DEPTH: usize = 128;

impl Hoister {
    /// Creates a new hoister in a root scope.
    /// Note that the hoister will always have a root scope.
    fn new(symbols: HashMap<String, SharedSymbol>) -> Hoister {
        let dense_cap = symbols.len().saturating_mul(2).max(64);
        let mut max_dense: Option<usize> = None;
        for &id in symbols.values() {
            if id.0 < dense_cap {
                max_dense = Some(max_dense.map_or(id.0, |m| m.max(id.0)));
            }
        }
        let dense_len = max_dense.map_or(0, |m| m.saturating_add(1));
        let mut shared_names = vec![None; dense_len];
        let mut shared_names_overflow = HashMap::new();
        for (name, &id) in &symbols {
            if id.0 < dense_len {
                shared_names[id.0] = Some(name.clone());
            } else {
                shared_names_overflow.insert(id, name.clone());
            }
        }
        let name_to_shared = symbols;
        let root_pub = ModulePubContext {
            scope_depth: 1,
            ..ModulePubContext::default()
        };
        Hoister {
            scopes: vec![Scope::new()],
            scope_indices: vec![ScopeNameIndex::default()],
            symbol_table: SymbolTable::new(),
            shared_names,
            shared_names_overflow,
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
            next_internal_origin_id: 1,
            sym_internal_origins: HashMap::new(),
            origin_id_to_portable: HashMap::new(),
            portable_to_origin_id: HashMap::new(),
            preallocated_contract_sym: None,
            hoist_depth: 0,
            in_record_default: false,
            saved_default_outer_scopes: Vec::new(),
            saved_default_outer_indices: Vec::new(),
        }
    }

    #[inline]
    fn shared_name(&self, sym: SharedSymbol) -> Option<&str> {
        if let Some(Some(name)) = self.shared_names.get(sym.0) {
            Some(name.as_str())
        } else if !self.shared_names_overflow.is_empty() {
            self.shared_names_overflow.get(&sym).map(String::as_str)
        } else {
            None
        }
    }

    fn alloc_internal_origin_id(&mut self) -> u64 {
        let id = self.next_internal_origin_id;
        self.next_internal_origin_id = self.next_internal_origin_id.saturating_add(1);
        id
    }

    fn intern_portable_origin(&mut self, tag: String) -> u64 {
        if let Some(&existing) = self.portable_to_origin_id.get(&tag) {
            return existing;
        }
        let id = self.alloc_internal_origin_id();
        self.portable_to_origin_id.insert(tag.clone(), id);
        self.origin_id_to_portable.insert(id, tag);
        id
    }

    fn shape_field_origin(&mut self, shape: &Arc<ModuleShape>, field_name: &str) -> u64 {
        if let Some(&oid) = shape.internal_origins.get(field_name) {
            return oid;
        }
        let fallback_key = format!("shape:{:x}::{}", Arc::as_ptr(shape) as usize, field_name);
        self.intern_portable_origin(fallback_key)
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
        external_shapes: HashMap<String, (Arc<PortableModuleShape>, bool)>,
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
            let exported_shape = hoister.extract_root_module_shape(&sst)?;
            #[cfg(feature = "std")]
            let mut symbol_names = HashMap::with_capacity(hoister.symbol_table.len());
            #[cfg(not(feature = "std"))]
            let mut symbol_names = HashMap::new();
            for (unique, &shared) in hoister.symbol_table.iter() {
                if let Some(name) = hoister.shared_name(shared) {
                    symbol_names.insert(unique, name.to_string());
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
            .map(|(&symbol, entry)| {
                let name = self
                    .shared_name(symbol)
                    .map(str::to_string)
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
                    if let Some(name) = self.shared_name(shared) {
                        if !name.starts_with("__") && !name.contains('#') {
                            known_names.insert(name);
                        }
                    }
                }
            }
        }
        // When invoked at the end of hoisting, the synthetic outer prelude/root
        // lambda scope has already been popped, so also collect all bound
        // symbols from `self.symbol_table` (excluding any unresolved names).
        for (_, &shared) in self.symbol_table.iter() {
            if !unresolved.contains_key(&shared) {
                if let Some(name) = self.shared_name(shared) {
                    if !name.starts_with("__") && !name.contains('#') {
                        known_names.insert(name);
                    }
                }
            }
        }
        // Include prelude exports from `external_shapes` so typos like `fliter`
        // suggest `filter` even under separate compilation where unreferenced
        // prelude bindings are not materialized into local scope.
        for (dep_name, (shape, _)) in &self.external_shapes {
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

    fn portable_to_shape(
        &mut self,
        p: &PortableModuleShape,
        path_prefix: &str,
    ) -> Arc<ModuleShape> {
        let mut internal_origins = HashMap::new();
        let exports = p
            .exports
            .iter()
            .map(|(name, sub)| {
                let shared = self.intern_shared_name(name);
                if name.starts_with("__contract_") || name.starts_with("__impl_") {
                    let tag = p
                        .internal_origins
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| format!("ext:{}::{}", path_prefix, name));
                    let oid = self.intern_portable_origin(tag);
                    internal_origins.insert(name.clone(), oid);
                }
                let sub_shape = sub.as_ref().map(|s| {
                    let sub_prefix = format!("{}.{}", path_prefix, name);
                    self.portable_to_shape(s, &sub_prefix)
                });
                (name.clone(), shared, sub_shape)
            })
            .collect();
        Arc::new(ModuleShape {
            exports,
            type_exports: p.type_exports.clone(),
            internal_origins,
        })
    }

    fn bind_external_wrapper_shapes(&mut self, pat: &Pattern<UniqueSymbol>) {
        match pat {
            Pattern::Symbol(unique) => {
                let shared = self.symbol_table.name(unique);
                let name = self.shared_name(shared).map(str::to_string);
                if let Some(name) = name {
                    if let Some((p_shape, true)) = self.external_shapes.get(&name).cloned() {
                        let shape = self.portable_to_shape(&p_shape, &name);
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

    fn extract_root_module_shape(
        &self,
        sst: &Spanned<SST>,
    ) -> Result<Option<PortableModuleShape>, Syntax> {
        match &sst.item {
            SST::ScopedModule(_) => match self.shape_of_sst(&sst.item) {
                Some(s) => {
                    let mut budget = 50_000usize;
                    Ok(Some(s.to_portable_bounded(
                        &self.origin_id_to_portable,
                        0,
                        &mut budget,
                        &sst.span,
                    )?))
                }
                None => Ok(None),
            },
            SST::ScopedLambda(sl) => self.extract_root_module_shape(&sl.body),
            SST::Base(Base::Block(stmts)) => match stmts.last() {
                Some(last) => self.extract_root_module_shape(last),
                None => Ok(None),
            },
            _ => Ok(None),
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

    /// Returns `true` when the current walk position is directly at the
    /// unconditional top level of the innermost enclosing module (not nested
    /// inside an `if`, `match`, `handle`, or `restart` arm).
    #[inline]
    fn at_module_top_level(&self) -> bool {
        !self.scopes.last().is_some_and(Scope::is_in_arm)
            && self
                .module_pub_stack
                .last()
                .is_some_and(|ctx| self.scopes.len() == ctx.scope_depth)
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
        if !self.unresolved_hoists.is_empty() {
            if let Some((pop_depth, _)) = popped {
                let parent_arm = self.current_arm_at_depth(pop_depth);
                for entry in self.unresolved_hoists.values_mut() {
                    if entry.origin_arm == popped {
                        entry.origin_arm = parent_arm;
                    }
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
            if !self.unresolved_hoists.is_empty() {
                let new_top = self.scopes.len() - 1;
                let new_top_arm = self.current_arm_at_depth(new_top);
                let to_remove: Vec<(SharedSymbol, UniqueSymbol)> = scope
                    .locals
                    .as_slice()
                    .iter()
                    .copied()
                    .filter_map(|local| {
                        let name = self.symbol_table.name(&local);
                        if self.unresolved_hoists.get(&name).map(|u| u.spanned.item) == Some(local)
                        {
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
    #[inline(never)]
    fn walk(&mut self, tree: Spanned<CST>) -> Result<Spanned<SST>, Syntax> {
        if self.hoist_depth >= MAX_HOIST_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded during scope analysis",
                    MAX_HOIST_DEPTH
                ),
                &tree.span,
            ));
        }
        self.hoist_depth += 1;
        let res = match tree.item.into_parts() {
            crate::construct::tree::CstParts::Lambda(Lambda { arg, body }) => {
                self.lambda_chain(arg, *body, tree.span)
            }
            crate::construct::tree::CstParts::Base(base) => {
                self.walk_base(base, &tree.span).map(|sst| Spanned::new(sst, tree.span))
            }
        };
        self.hoist_depth -= 1;
        res
    }

    fn is_bound_in_saved_outer_scopes(&self, shared: SharedSymbol) -> bool {
        for (scope, idx) in self
            .saved_default_outer_scopes
            .iter()
            .zip(self.saved_default_outer_indices.iter())
            .rev()
        {
            if idx.lookup_local(scope, shared).is_some()
                || idx.lookup_nonlocal_excluding(shared, None).is_some()
            {
                return true;
            }
        }
        false
    }

    #[inline(never)]
    fn hoist_record_default_expr(&mut self, expr: Spanned<CST>) -> Result<Spanned<SST>, Syntax> {
        let prev_in = self.in_record_default;
        let saved_scopes = core::mem::replace(&mut self.scopes, vec![Scope::new()]);
        let saved_indices =
            core::mem::replace(&mut self.scope_indices, vec![ScopeNameIndex::default()]);
        let saved_unresolved = core::mem::take(&mut self.unresolved_hoists);
        let saved_pub_stack = core::mem::take(&mut self.module_pub_stack);
        let saved_arms = core::mem::take(&mut self.arm_id_stack);
        let prev_outer_scopes =
            core::mem::replace(&mut self.saved_default_outer_scopes, saved_scopes);
        let prev_outer_indices =
            core::mem::replace(&mut self.saved_default_outer_indices, saved_indices);
        self.in_record_default = true;

        let res = self.walk(expr);

        self.in_record_default = prev_in;
        self.scopes = core::mem::replace(&mut self.saved_default_outer_scopes, prev_outer_scopes);
        self.scope_indices =
            core::mem::replace(&mut self.saved_default_outer_indices, prev_outer_indices);
        self.unresolved_hoists = saved_unresolved;
        self.module_pub_stack = saved_pub_stack;
        self.arm_id_stack = saved_arms;
        res
    }

    #[inline(never)]
    fn hoist_label(&mut self, sym: SharedSymbol, name: String) -> SST {
        if self.in_record_default {
            if let Some(unique) = self.try_resolve(sym) {
                return SST::Base(Base::Symbol(unique));
            }
            if self.is_bound_in_saved_outer_scopes(sym) {
                let unique = self.symbol_table.push(sym);
                return SST::Base(Base::Symbol(unique));
            }
            return SST::Base(Base::Label(UniqueSymbol(0), name));
        }
        if !self.unresolved_hoists.is_empty() {
            if let Some(unresolved_u) = self.unresolved_hoists.get(&sym).map(|e| e.spanned.item) {
                if let Some(bound) = self.try_resolve_excluding(sym, Some(unresolved_u)) {
                    return SST::Base(Base::Symbol(bound));
                }
                let cur_depth = self.scopes.len() - 1;
                let cur_arm = self.current_arm_at_depth(cur_depth);
                let entry = self.unresolved_hoists.get_mut(&sym).unwrap();
                let unique = entry.spanned.item;
                if entry.max_def_depth > cur_depth {
                    entry.max_def_depth = cur_depth;
                    entry.origin_arm = cur_arm;
                }
                self.capture_all(sym, unique);
                self.bind_local_current(sym, unique);
                return SST::Base(Base::Symbol(unique));
            }
        }
        if let Some(unique) = self.try_resolve(sym) {
            SST::Base(Base::Symbol(unique))
        } else {
            SST::Base(Base::Label(UniqueSymbol(0), name))
        }
    }

    #[inline(never)]
    fn walk_base(&mut self, base: Base<Spanned<CST>, SharedSymbol>, span: &Span) -> Result<SST, Syntax> {
        match base {
            Base::Lit(data) => Ok(SST::Base(Base::Lit(data))),
            Base::Symbol(name) => Ok(self.symbol(name, span.clone())),
            Base::Block(block) => self.block(block),
            Base::Label(sym, name) => Ok(self.hoist_label(sym, name)),
            Base::Tuple(tuple) => self.tuple(tuple),
            Base::List(items) => self.hoist_list(items),
            Base::Call(fun, arg) => self.call(*fun, *arg),
            Base::BinOp(op, left, right) => self.hoist_binop(op, *left, *right),
            Base::Assign(pattern, expression) => self.assign(*pattern, *expression, false),
            Base::If(cond, then_branch, else_branch) => {
                self.hoist_if(*cond, *then_branch, *else_branch)
            }
            Base::Match(scrutinee, arms) => self.match_expr(*scrutinee, arms),
            Base::Module(body, visibility) => self.module(*body, visibility),
            Base::Handle {
                body,
                arms,
                cap_binding,
            } => self.handle_expr(*body, arms, cap_binding.map(|b| *b)),
            Base::Builtin(b) => Ok(SST::Base(Base::Builtin(b))),
            other => self.walk_base_control_or_decl(other, span),
        }
    }

    #[inline(never)]
    fn walk_base_control_or_decl(
        &mut self,
        base: Base<Spanned<CST>, SharedSymbol>,
        span: &Span,
    ) -> Result<SST, Syntax> {
        match base {
            Base::Wildcard => Err(Syntax::error(
                "`_` is only valid as a wildcard pattern (e.g. `_ -> ...` or `| _ -> ...`) and cannot be read as a value",
                span,
            )),
            Base::Record(fields) => self.hoist_record(fields),
            Base::NominalRecord(name, fields) => self.hoist_nominal_record(name, fields),
            Base::NominalRecordDefaults(name, fields) => {
                self.hoist_nominal_record_defaults(name, fields)
            }
            Base::RecordUpdate(base, fields) => self.hoist_record_update(*base, fields),
            Base::NominalRecordUpdate(name, base, fields) => {
                self.hoist_nominal_record_update(name, *base, fields)
            }
            Base::Field(rec, name) => self.hoist_field(*rec, name),
            Base::UnaryOp(op, expr) => self.hoist_unary_op(op, *expr),
            Base::DeclareMut(pattern, expression) => self.assign(*pattern, *expression, true),
            Base::MutAssign(pattern, expression) => self.mut_assign(*pattern, *expression),
            Base::Use(spec) => self.use_import(*spec, span.clone()),
            Base::Pub(entries) => self.pub_decl(*entries, span.clone()),
            Base::TypeUse(tu) => self.hoist_type_use(*tu),
            Base::Effect(symbol, name) => {
                let unique = self.resolve_bind(symbol, false, false);
                Ok(SST::Base(Base::Effect(unique, name)))
            }
            Base::EffectAlias(name, row) => {
                if self.at_module_top_level() {
                    if let Some(ctx) = self.module_pub_stack.last_mut() {
                        ctx.declared_types.insert(name.clone());
                    }
                }
                Ok(SST::Base(Base::EffectAlias(name, row)))
            }
            Base::TypeDecl(td) => self.hoist_type_decl(*td),
            Base::Trait(decl) => Ok(self.hoist_trait(*decl)),
            Base::Impl(decl) => self.hoist_impl(*decl),
            Base::TypeAscribe(expr, ty) => self.hoist_type_ascribe(*expr, *ty),
            Base::Raise(expr) => self.hoist_raise(*expr),
            Base::Warn(expr) => self.hoist_warn(*expr),
            Base::Defer(expr) => self.hoist_defer(*expr),
            Base::Restart { body, arms } => self.restart_expr(*body, arms),
            _ => unreachable!("handled in walk_base"),
        }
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
    fn hoist_nominal_record_defaults(
        &mut self,
        name: String,
        fields: Vec<(String, Spanned<CST>)>,
    ) -> Result<SST, Syntax> {
        let mut sst_fields = Vec::with_capacity(fields.len());
        for (k, val) in fields {
            sst_fields.push((k, self.walk(val)?));
        }
        Ok(SST::Base(Base::NominalRecordDefaults(name, sst_fields)))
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
        let pre_contract = self.preallocated_contract_sym.take();
        // Remove any pre-allocated `check_sym` from `upcoming_contracts` BEFORE
        // walking the contract's own `where` predicate so an inline `module do ... end`
        // inside that predicate cannot capture and eagerly read this contract's own
        // uninitialized `check_sym`.
        if let Some((pre_unique, _)) = pre_contract {
            if self.at_module_top_level() {
                if let Some(ctx) = self.module_pub_stack.last_mut() {
                    if let Some(seq) = ctx.upcoming_contracts_index.remove(&pre_unique) {
                        ctx.upcoming_contracts.remove(&seq);
                    }
                }
            }
        }
        let mut contract_entry: Option<(String, UniqueSymbol, u64)> = None;
        let body = match td.body {
            TypeDeclBody::Adt(vs) => TypeDeclBody::Adt(vs),
            TypeDeclBody::Alias(te) => TypeDeclBody::Alias(te),
            TypeDeclBody::Contract {
                base,
                predicate,
                check_sym,
                check_field_name,
            } => {
                self.enter_arm();
                let pred_res = self.walk(*predicate);
                self.exit_arm();
                let pred_sst = pred_res?;
                let (check_unique, origin_id) = match pre_contract {
                    Some((u, oid)) => (u, oid),
                    None => {
                        let u = self.resolve_bind(check_sym, false, false);
                        let oid = self.alloc_internal_origin_id();
                        self.sym_internal_origins.insert(u, oid);
                        (u, oid)
                    }
                };
                contract_entry = Some((check_field_name.clone(), check_unique, origin_id));
                TypeDeclBody::Contract {
                    base,
                    predicate: Box::new(pred_sst),
                    check_sym: check_unique,
                    check_field_name,
                }
            }
            TypeDeclBody::Record {
                fields,
                defaults,
                contract,
            } => {
                let mut sst_defaults = Vec::with_capacity(defaults.len());
                for (fname, def_cst) in defaults {
                    let def_sst = self.hoist_record_default_expr(def_cst)?;
                    sst_defaults.push((fname, def_sst));
                }
                let contract = match contract {
                    Some(c) => {
                        self.enter_arm();
                        let pred_res = self.walk(*c.predicate);
                        self.exit_arm();
                        let pred_sst = pred_res?;
                        let (check_unique, origin_id) = match pre_contract {
                            Some((u, oid)) => (u, oid),
                            None => {
                                let u = self.resolve_bind(c.check_sym, false, false);
                                let oid = self.alloc_internal_origin_id();
                                self.sym_internal_origins.insert(u, oid);
                                (u, oid)
                            }
                        };
                        contract_entry =
                            Some((c.check_field_name.clone(), check_unique, origin_id));
                        Some(Box::new(crate::construct::tree::RecordContract {
                            predicate: Box::new(pred_sst),
                            check_sym: check_unique,
                            check_field_name: c.check_field_name,
                        }))
                    }
                    None => None,
                };
                TypeDeclBody::Record {
                    fields,
                    defaults: sst_defaults,
                    contract,
                }
            }
        };
        if self.at_module_top_level() {
            if let Some(ctx) = self.module_pub_stack.last_mut() {
                ctx.declared_types.insert(td.name.clone());
                if let Some((cfield, cunique, oid)) = contract_entry {
                    if let Some(seq) = ctx.upcoming_contracts_index.remove(&cunique) {
                        ctx.upcoming_contracts.remove(&seq);
                    }
                    ctx.contract_fields.push((cfield, cunique));
                    ctx.seen_contract_origins.insert(oid, cunique);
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
        if self.at_module_top_level() {
            if let Some(ctx) = self.module_pub_stack.last_mut() {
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
        let origin_id = self.alloc_internal_origin_id();
        self.sym_internal_origins.insert(dict_unique, origin_id);
        if self.at_module_top_level() {
            if let Some(ctx) = self.module_pub_stack.last_mut() {
                if !ctx.used_impl_names.insert(decl.dict_field_name.clone()) {
                    let base = decl.dict_field_name.clone();
                    let next = ctx.next_impl_suffix.entry(base.clone()).or_insert(1);
                    let mut candidate = format!("{}_{}", base, *next);
                    while !ctx.used_impl_names.insert(candidate.clone()) {
                        *next += 1;
                        candidate = format!("{}_{}", base, *next);
                    }
                    *next += 1;
                    decl.dict_field_name = candidate;
                }
                ctx.impl_dicts
                    .push((decl.dict_field_name.clone(), dict_unique));
                ctx.seen_pub_impl_origins.insert(origin_id, dict_unique);
                ctx.seen_local_impl_origins.insert(origin_id, dict_unique);
            }
        }
        let mut sst_methods = Vec::with_capacity(decl.methods.len());
        for (m_name, m_span, m_expr) in decl.methods {
            self.enter_arm();
            let walked = self.walk(m_expr);
            self.exit_arm();
            sst_methods.push((m_name, m_span, walked?));
        }
        Ok(SST::Base(Base::Impl(Box::new(ImplDecl {
            constraints: decl.constraints,
            trait_name: decl.trait_name,
            trait_span: decl.trait_span,
            target: decl.target,
            target_is_multi: decl.target_is_multi,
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
                let name = self.shared_name(shared).unwrap_or("variable");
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
        use crate::construct::tree::PatternParts;
        let span = pattern.span;
        let item = match pattern.item.into_parts() {
            PatternParts::Wildcard => Pattern::Wildcard,
            PatternParts::Symbol(name) => {
                if forbid_shadowing_mut {
                    self.check_not_shadowing_mut(name, &span)?;
                }
                Pattern::Symbol(self.resolve_bind(name, is_mut, always_fresh))
            }
            PatternParts::Lit(l) => Pattern::Lit(l),
            PatternParts::Label(name, p) => Pattern::Label(
                name,
                Box::new(self.walk_pattern(*p, is_mut, always_fresh, forbid_shadowing_mut)?),
            ),
            PatternParts::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_pattern(c, is_mut, always_fresh, forbid_shadowing_mut))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            PatternParts::List { head, rest } => Pattern::List {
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
            PatternParts::Record { name, fields, open } => Pattern::Record {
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
            PatternParts::Typed(inner, ty) => Pattern::Typed(
                Box::new(self.walk_pattern(
                    *inner,
                    is_mut,
                    always_fresh,
                    forbid_shadowing_mut,
                )?),
                ty,
            ),
            PatternParts::As(alias, inner) => {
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
            PatternParts::Or(_) => {
                return Err(Syntax::error(
                    "Or-patterns `|` are not allowed in irrefutable bindings or lambda parameters",
                    &span,
                ));
            }
        };

        Ok(Spanned::new(item, span))
    }

    /// Walks the LHS pattern of an explicit mutation (`pattern := expr`),
    /// verifying that every bound target resolves to an existing `mut` binding
    /// and that no target variable appears more than once in the same pattern.
    fn walk_mut_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        let mut seen = BTreeSet::new();
        self.walk_mut_pattern_inner(pattern, &mut seen)
    }

    fn walk_mut_pattern_inner(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        seen: &mut BTreeSet<UniqueSymbol>,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        use crate::construct::tree::PatternParts;
        let span = pattern.span;
        let item = match pattern.item.into_parts() {
            PatternParts::Wildcard => Pattern::Wildcard,
            PatternParts::Symbol(shared) => {
                let name = self.shared_name(shared).unwrap_or("variable").to_string();
                match self.try_resolve(shared) {
                    Some(unique) if self.mutable_symbols.contains(&unique) => {
                        if !seen.insert(unique) {
                            return Err(Syntax::error(
                                &format!(
                                    "Duplicate target variable `{}` in compound reassignment pattern",
                                    name
                                ),
                                &span,
                            ));
                        }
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
            PatternParts::Lit(l) => Pattern::Lit(l),
            PatternParts::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_mut_pattern_inner(*p, seen)?))
            }
            PatternParts::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_mut_pattern_inner(c, seen))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            PatternParts::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_mut_pattern_inner(c, seen))
                    .collect::<Result<Vec<_>, _>>()?,
                rest: match rest {
                    Some(r) => Some(Box::new(self.walk_mut_pattern_inner(*r, seen)?)),
                    None => None,
                },
            },
            PatternParts::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| Ok((k, self.walk_mut_pattern_inner(p, seen)?)))
                    .collect::<Result<Vec<_>, Syntax>>()?,
                open,
            },
            PatternParts::Typed(inner, ty) => {
                Pattern::Typed(Box::new(self.walk_mut_pattern_inner(*inner, seen)?), ty)
            }
            PatternParts::As(alias, inner) => {
                let shared = alias.item;
                let name = self.shared_name(shared).unwrap_or("variable").to_string();
                let bound = match self.try_resolve(shared) {
                    Some(unique) if self.mutable_symbols.contains(&unique) => {
                        if !seen.insert(unique) {
                            return Err(Syntax::error(
                                &format!(
                                    "Duplicate target variable `{}` in compound reassignment pattern",
                                    name
                                ),
                                &alias.span,
                            ));
                        }
                        unique
                    }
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
                    Box::new(self.walk_mut_pattern_inner(*inner, seen)?),
                )
            }
            PatternParts::Or(_) => {
                return Err(Syntax::error(
                    "Or-patterns `|` are not allowed in `:=` mutations",
                    &span,
                ));
            }
        };

        Ok(Spanned::new(item, span))
    }

    /// Walks a `match` / `handle` / `restart` arm pattern, allocating fresh
    /// arm-scoped `UniqueSymbol`s that shadow outer bindings only for the
    /// duration of this arm. Enforces exact binding-set equality and forbids
    /// duplicate bindings within any alternative of a [`Pattern::Or`].
    fn walk_match_pattern(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        if !pattern.item.contains_or() {
            return Ok(self.walk_match_pattern_no_or(pattern));
        }
        let outer_bound = HashSet::new();
        let mut seen = BTreeMap::new();
        self.walk_match_pattern_inner(pattern, false, &outer_bound, None, &mut seen)
    }

    fn walk_match_pattern_no_or(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
    ) -> Spanned<Pattern<UniqueSymbol>> {
        use crate::construct::tree::PatternParts;
        let span = pattern.span;
        let item = match pattern.item.into_parts() {
            PatternParts::Wildcard => Pattern::Wildcard,
            PatternParts::Symbol(shared) => {
                let u = self.symbol_table.push(shared);
                self.local_scope().bind_arm_local(shared, u);
                Pattern::Symbol(u)
            }
            PatternParts::Lit(l) => Pattern::Lit(l),
            PatternParts::Label(name, p) => {
                Pattern::Label(name, Box::new(self.walk_match_pattern_no_or(*p)))
            }
            PatternParts::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| self.walk_match_pattern_no_or(c))
                    .collect(),
            ),
            PatternParts::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| self.walk_match_pattern_no_or(c))
                    .collect(),
                rest: rest.map(|r| Box::new(self.walk_match_pattern_no_or(*r))),
            },
            PatternParts::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| (k, self.walk_match_pattern_no_or(p)))
                    .collect(),
                open,
            },
            PatternParts::Typed(inner, ty) => {
                Pattern::Typed(Box::new(self.walk_match_pattern_no_or(*inner)), ty)
            }
            PatternParts::As(alias, inner) => {
                let u = self.symbol_table.push(alias.item);
                self.local_scope().bind_arm_local(alias.item, u);
                Pattern::As(
                    Spanned::new(u, alias.span),
                    Box::new(self.walk_match_pattern_no_or(*inner)),
                )
            }
            PatternParts::Or(_) => unreachable!("contains_or was false"),
        };
        Spanned::new(item, span)
    }

    fn bind_match_pattern_sym(
        &mut self,
        shared: SharedSymbol,
        span: &Span,
        in_or: bool,
        outer_bound: &HashSet<SharedSymbol>,
        reuse_map: Option<&HashMap<SharedSymbol, UniqueSymbol>>,
        cur_seen: &mut BTreeMap<SharedSymbol, (UniqueSymbol, Span)>,
    ) -> Result<UniqueSymbol, Syntax> {
        if in_or && (cur_seen.contains_key(&shared) || outer_bound.contains(&shared)) {
            let name = self.shared_name(shared).unwrap_or("variable");
            return Err(Syntax::error(
                &format!(
                    "Duplicate variable binding `{}` within an or-pattern alternative",
                    name
                ),
                span,
            ));
        }
        let unique = if let Some(&reused) = reuse_map.and_then(|m| m.get(&shared)) {
            reused
        } else {
            let u = self.symbol_table.push(shared);
            self.local_scope().bind_arm_local(shared, u);
            u
        };
        cur_seen.insert(shared, (unique, span.clone()));
        Ok(unique)
    }

    fn walk_match_pattern_inner(
        &mut self,
        pattern: Spanned<Pattern<SharedSymbol>>,
        in_or: bool,
        outer_bound: &HashSet<SharedSymbol>,
        reuse_map: Option<&HashMap<SharedSymbol, UniqueSymbol>>,
        cur_seen: &mut BTreeMap<SharedSymbol, (UniqueSymbol, Span)>,
    ) -> Result<Spanned<Pattern<UniqueSymbol>>, Syntax> {
        use crate::construct::tree::PatternParts;
        let span = pattern.span;
        let item = match pattern.item.into_parts() {
            PatternParts::Wildcard => Pattern::Wildcard,
            PatternParts::Symbol(shared) => {
                let unique = self.bind_match_pattern_sym(
                    shared,
                    &span,
                    in_or,
                    outer_bound,
                    reuse_map,
                    cur_seen,
                )?;
                Pattern::Symbol(unique)
            }
            PatternParts::Lit(l) => Pattern::Lit(l),
            PatternParts::Label(name, p) => Pattern::Label(
                name,
                Box::new(self.walk_match_pattern_inner(
                    *p,
                    in_or,
                    outer_bound,
                    reuse_map,
                    cur_seen,
                )?),
            ),
            PatternParts::Tuple(t) => Pattern::Tuple(
                t.into_iter()
                    .map(|c| {
                        self.walk_match_pattern_inner(c, in_or, outer_bound, reuse_map, cur_seen)
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
            ),
            PatternParts::List { head, rest } => Pattern::List {
                head: head
                    .into_iter()
                    .map(|c| {
                        self.walk_match_pattern_inner(c, in_or, outer_bound, reuse_map, cur_seen)
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                rest: match rest {
                    Some(r) => Some(Box::new(self.walk_match_pattern_inner(
                        *r,
                        in_or,
                        outer_bound,
                        reuse_map,
                        cur_seen,
                    )?)),
                    None => None,
                },
            },
            PatternParts::Record { name, fields, open } => Pattern::Record {
                name,
                fields: fields
                    .into_iter()
                    .map(|(k, p)| {
                        Ok((
                            k,
                            self.walk_match_pattern_inner(
                                p,
                                in_or,
                                outer_bound,
                                reuse_map,
                                cur_seen,
                            )?,
                        ))
                    })
                    .collect::<Result<Vec<_>, Syntax>>()?,
                open,
            },
            PatternParts::Typed(inner, ty) => Pattern::Typed(
                Box::new(self.walk_match_pattern_inner(
                    *inner,
                    in_or,
                    outer_bound,
                    reuse_map,
                    cur_seen,
                )?),
                ty,
            ),
            PatternParts::As(alias, inner) => {
                let bound = self.bind_match_pattern_sym(
                    alias.item,
                    &alias.span,
                    in_or,
                    outer_bound,
                    reuse_map,
                    cur_seen,
                )?;
                Pattern::As(
                    Spanned::new(bound, alias.span),
                    Box::new(self.walk_match_pattern_inner(
                        *inner,
                        in_or,
                        outer_bound,
                        reuse_map,
                        cur_seen,
                    )?),
                )
            }
            PatternParts::Or(alts) => {
                self.walk_match_or_pattern(alts, outer_bound, reuse_map, cur_seen)?
            }
        };

        Ok(Spanned::new(item, span))
    }

    #[inline(never)]
    fn walk_match_or_pattern(
        &mut self,
        alts: Vec<Spanned<Pattern<SharedSymbol>>>,
        outer_bound: &HashSet<SharedSymbol>,
        reuse_map: Option<&HashMap<SharedSymbol, UniqueSymbol>>,
        cur_seen: &mut BTreeMap<SharedSymbol, (UniqueSymbol, Span)>,
    ) -> Result<Pattern<UniqueSymbol>, Syntax> {
        let mut iter = alts.into_iter();
        let Some(first_alt) = iter.next() else {
            return Ok(Pattern::Wildcard);
        };
        let mut child_outer: HashSet<SharedSymbol> = outer_bound.clone();
        child_outer.extend(cur_seen.keys().copied());

        let mut alt0_seen: BTreeMap<SharedSymbol, (UniqueSymbol, Span)> = BTreeMap::new();
        let first_walked = self.walk_match_pattern_inner(
            first_alt,
            true,
            &child_outer,
            reuse_map,
            &mut alt0_seen,
        )?;

        let mut branch_reuse: HashMap<SharedSymbol, UniqueSymbol> =
            reuse_map.cloned().unwrap_or_default();
        for (&s, &(u, _)) in &alt0_seen {
            branch_reuse.insert(s, u);
        }

        let mut walked_alts = Vec::new();
        walked_alts.push(first_walked);

        for alt in iter {
            let alt_span = alt.span.clone();
            let mut alti_seen: BTreeMap<SharedSymbol, (UniqueSymbol, Span)> = BTreeMap::new();
            let walked = self.walk_match_pattern_inner(
                alt,
                true,
                &child_outer,
                Some(&branch_reuse),
                &mut alti_seen,
            )?;
            for (&s, (_, sp)) in &alti_seen {
                if !alt0_seen.contains_key(&s) {
                    let name = self.shared_name(s).unwrap_or("variable");
                    return Err(Syntax::error(
                        &format!(
                            "Variable `{}` is bound in this alternative of an or-pattern but missing from an earlier alternative",
                            name
                        ),
                        sp,
                    ));
                }
            }
            for &s in alt0_seen.keys() {
                if !alti_seen.contains_key(&s) {
                    let name = self.shared_name(s).unwrap_or("variable");
                    return Err(Syntax::error(
                        &format!(
                            "Variable `{}` is missing from this alternative of an or-pattern (every alternative must bind the same variables)",
                            name
                        ),
                        &alt_span,
                    ));
                }
            }
            walked_alts.push(walked);
        }

        for (s, entry) in alt0_seen {
            cur_seen.insert(s, entry);
        }
        Ok(Pattern::Or(walked_alts))
    }

    /// Interns or looks up a `SharedSymbol` for `name` (used when expanding
    /// renamed exports via wildcard `use m.{..}`).
    fn intern_shared_name(&mut self, name: &str) -> SharedSymbol {
        if let Some(&shared) = self.name_to_shared.get(name) {
            shared
        } else {
            let mut idx = self.shared_names.len();
            if !self.shared_names_overflow.is_empty() {
                while let Some(existing) = self.shared_names_overflow.remove(&SharedSymbol(idx)) {
                    self.shared_names.push(Some(existing));
                    idx += 1;
                }
            }
            let shared = SharedSymbol(idx);
            self.shared_names.push(Some(name.to_string()));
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
        self.shared_name(sym)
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
    /// it refers to a statically known `module do ... end` or file module
    /// (directly, via an alias, or via nested field projections such as
    /// `outer.inner`).
    fn shape_of_sst(&self, sst: &SST) -> Option<Arc<ModuleShape>> {
        match sst {
            SST::ScopedModule(module) => {
                let mut internal_origins = HashMap::new();
                let exports = module
                    .exports
                    .iter()
                    .map(|(name, unique)| {
                        let shared = self.symbol_table.name(unique);
                        let sub = self.module_shapes.get(unique).cloned();
                        if let Some(&oid) = self.sym_internal_origins.get(unique) {
                            internal_origins.insert(name.clone(), oid);
                        }
                        (name.clone(), shared, sub)
                    })
                    .collect();
                let type_exports = module
                    .type_exports
                    .as_ref()
                    .map(|ts| ts.iter().map(|(exp, _)| exp.clone()).collect())
                    .unwrap_or_default();
                Some(Arc::new(ModuleShape {
                    exports,
                    type_exports,
                    internal_origins,
                }))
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
        if !self.at_module_top_level() {
            return Err(Syntax::error(
                "`@pub` export directives are only allowed at module top level",
                &span,
            ));
        }
        let ctx = self.module_pub_stack.last_mut().ok_or_else(|| {
            Syntax::error("`@pub` export directives are only allowed at module top level", &span)
        })?;
        ctx.has_pub = true;
        ctx.pub_entries.extend(entries);
        Ok(SST::Base(Base::Lit(crate::common::Lit::Unit)))
    }

    fn record_use_binding(
        &mut self,
        unique: UniqueSymbol,
        is_pub: bool,
        shape: Option<Arc<ModuleShape>>,
    ) {
        self.use_import_syms.insert(unique);
        if is_pub {
            self.pub_use_import_syms.insert(unique);
        }
        if let Some(shape) = shape {
            self.module_shapes.insert(unique, shape);
        }
    }

    fn push_pub_use_entry(&mut self, name: String, span: &Span) {
        if let Some(ctx) = self.module_pub_stack.last_mut() {
            ctx.pub_entries.push((
                Spanned::new(name.clone(), span.clone()),
                Spanned::new(name, span.clone()),
            ));
        }
    }

    fn finish_use_destructure(
        target: Spanned<SST>,
        record_pats: Vec<(String, Spanned<Pattern<UniqueSymbol>>)>,
        type_imports: Vec<(String, String)>,
        span: Span,
    ) -> SST {
        if record_pats.is_empty() && !type_imports.is_empty() {
            return SST::Base(Base::TypeUse(Box::new((target, type_imports))));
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
            assign
        } else {
            SST::Base(Base::Block(vec![
                Spanned::new(
                    SST::Base(Base::TypeUse(Box::new((target, type_imports)))),
                    span.clone(),
                ),
                Spanned::new(assign, span),
            ]))
        }
    }

    /// Lowers a `use` (or `@pub use`) import into a local lexical binding,
    /// structural record destructuring, and/or compile-time [`Base::TypeUse`].
    #[inline(never)]
    fn use_import(&mut self, spec: UseImport<SharedSymbol>, span: Span) -> Result<SST, Syntax> {
        let at_mod_top = self.at_module_top_level();
        if spec.is_pub {
            if !at_mod_top {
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

        match spec.items {
            UseItems::Whole(local_sym) => {
                let unique = self.resolve_bind(local_sym.item, false, false);
                self.record_use_binding(unique, spec.is_pub, target_shape);
                if spec.is_pub {
                    if let Some(local_name) = self.shared_name(local_sym.item).map(str::to_string) {
                        self.push_pub_use_entry(local_name, &local_sym.span);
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
                        .shared_name(local_sym.item)
                        .map(str::to_string)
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
                            self.record_use_binding(unique, spec.is_pub, shape.find_field(&field_name));
                            record_pats.push((
                                field_name.clone(),
                                Spanned::new(Pattern::Symbol(unique), local_sym.span.clone()),
                            ));
                        }
                        if is_type {
                            type_imports.push((field_name.clone(), local_name.clone()));
                            if at_mod_top {
                                if let Some(ctx) = self.module_pub_stack.last_mut() {
                                    ctx.imported_types
                                        .insert(local_name.clone(), field_name.clone());
                                }
                            }
                        }
                    } else {
                        let unique = self.resolve_bind(local_sym.item, false, false);
                        self.record_use_binding(unique, spec.is_pub, None);
                        record_pats.push((
                            field_name,
                            Spanned::new(Pattern::Symbol(unique), local_sym.span.clone()),
                        ));
                    }
                    if spec.is_pub {
                        self.push_pub_use_entry(local_name, &local_sym.span);
                    }
                }
                if let Some(ref shape) = target_shape {
                    let bind_contracts = spec.is_pub || (at_mod_top && !type_imports.is_empty());
                    if spec.is_pub || bind_contracts {
                        let mut existing_pat_fields: HashSet<String> =
                            record_pats.iter().map(|(f, _)| f.clone()).collect();
                        for (field_name, _, _) in &shape.exports {
                            let is_impl = field_name.starts_with("__impl_");
                            let is_contract = field_name.starts_with("__contract_");
                            if !((spec.is_pub && is_impl) || (bind_contracts && is_contract)) {
                                continue;
                            }
                            if existing_pat_fields.contains(field_name) {
                                continue;
                            }
                            let origin_id = self.shape_field_origin(shape, field_name);
                            if at_mod_top {
                                if let Some(ctx) = self.module_pub_stack.last() {
                                    if is_contract
                                        && ctx.seen_contract_origins.contains_key(&origin_id)
                                    {
                                        continue;
                                    }
                                    if is_impl
                                        && spec.is_pub
                                        && ctx.seen_pub_impl_origins.contains_key(&origin_id)
                                    {
                                        continue;
                                    }
                                }
                            }
                            let shared = self.intern_shared_name(field_name);
                            let unique = self.resolve_bind(shared, false, true);
                            self.sym_internal_origins.insert(unique, origin_id);
                            existing_pat_fields.insert(field_name.clone());
                            record_pats.push((
                                field_name.clone(),
                                Spanned::new(Pattern::Symbol(unique), span.clone()),
                            ));
                            if at_mod_top {
                                if let Some(ctx) = self.module_pub_stack.last_mut() {
                                    if is_contract {
                                        ctx.seen_contract_origins.insert(origin_id, unique);
                                        if spec.is_pub {
                                            ctx.impl_dicts.push((field_name.clone(), unique));
                                        } else {
                                            ctx.imported_contracts
                                                .push((field_name.clone(), unique));
                                        }
                                    } else if spec.is_pub {
                                        ctx.seen_pub_impl_origins.insert(origin_id, unique);
                                        ctx.seen_local_impl_origins.insert(origin_id, unique);
                                        ctx.impl_dicts.push((field_name.clone(), unique));
                                    }
                                }
                            }
                        }
                    }
                }
                Ok(Self::finish_use_destructure(
                    target,
                    record_pats,
                    type_imports,
                    span,
                ))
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
                    if at_mod_top {
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            ctx.imported_types.insert(tname.clone(), tname.clone());
                        }
                        if spec.is_pub {
                            self.push_pub_use_entry(tname.clone(), &span);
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
                for (field_name, _orig_shared, sub) in &shape.exports {
                    if crate::compiler::interface::is_reserved_compiler_ident(field_name)
                        || field_name.ends_with("#mh")
                    {
                        continue;
                    }
                    let is_impl = field_name.starts_with("__impl_");
                    let is_contract = field_name.starts_with("__contract_");
                    let is_internal_dict = is_impl || is_contract;
                    let origin_id = if is_internal_dict {
                        let oid = self.shape_field_origin(&shape, field_name);
                        if at_mod_top {
                            if let Some(ctx) = self.module_pub_stack.last() {
                                if is_contract && ctx.seen_contract_origins.contains_key(&oid) {
                                    continue;
                                }
                                if is_impl {
                                    if spec.is_pub && ctx.seen_pub_impl_origins.contains_key(&oid) {
                                        continue;
                                    }
                                    if !spec.is_pub
                                        && ctx.seen_local_impl_origins.contains_key(&oid)
                                    {
                                        continue;
                                    }
                                }
                            }
                        }
                        Some(oid)
                    } else {
                        None
                    };
                    let shared = self.intern_shared_name(field_name);
                    let unique = self.resolve_bind(shared, false, is_internal_dict);
                    if let Some(oid) = origin_id {
                        self.sym_internal_origins.insert(unique, oid);
                    }
                    self.record_use_binding(unique, spec.is_pub, sub.as_ref().map(Arc::clone));
                    if spec.is_pub {
                        if is_internal_dict {
                            if at_mod_top {
                                if let Some(ctx) = self.module_pub_stack.last_mut() {
                                    if let Some(oid) = origin_id {
                                        if is_contract {
                                            ctx.seen_contract_origins.insert(oid, unique);
                                        } else {
                                            ctx.seen_pub_impl_origins.insert(oid, unique);
                                            ctx.seen_local_impl_origins.insert(oid, unique);
                                        }
                                    }
                                    ctx.impl_dicts.push((field_name.clone(), unique));
                                }
                            }
                        } else if !shape.type_exports.contains(field_name) {
                            self.push_pub_use_entry(field_name.clone(), &span);
                        }
                    } else if is_contract && at_mod_top {
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            if let Some(oid) = origin_id {
                                ctx.seen_contract_origins.insert(oid, unique);
                            }
                            ctx.imported_contracts.push((field_name.clone(), unique));
                        }
                    } else if is_impl && at_mod_top {
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            if let Some(oid) = origin_id {
                                ctx.seen_local_impl_origins.insert(oid, unique);
                            }
                        }
                    }
                    record_pats.push((
                        field_name.clone(),
                        Spanned::new(Pattern::Symbol(unique), span.clone()),
                    ));
                }
                Ok(Self::finish_use_destructure(
                    target,
                    record_pats,
                    type_imports,
                    span,
                ))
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
            if let Some(name) = self.shared_name(shared) {
                if !name.ends_with("#mod") {
                    local_by_name.insert(name.to_string(), local);
                }
            }
        }

        let mut exports: Vec<(String, UniqueSymbol)> = Vec::new();
        let mut type_exports: Vec<(String, String)> = Vec::new();
        let mut seen_exported: HashSet<String> = HashSet::new();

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
                }) || self.external_shapes.values().any(|(s, _)| {
                    s.type_exports.contains(local_name)
                        || s.exports.iter().any(|(n, _)| n == local_name)
                }) || self.scopes.iter().any(|s| {
                    s.locals.as_slice().iter().any(|local| {
                        let shared = self.symbol_table.name(local);
                        self.shared_name(shared).is_some_and(|n| n == local_name)
                    })
                }));
            if ctx.declared_types.contains(local_name)
                || ctx.imported_types.contains_key(local_name)
                || is_outer_builtin_export
            {
                type_exports.push((exported_name.clone(), local_name.clone()));
                found = true;
            }
            if !found {
                return Err(Syntax::error(
                    &format!("Cannot export `{}`: not defined in this module", local_name),
                    &local_spanned.span,
                ));
            }
        }

        let mut used_names: HashSet<String> = exports.iter().map(|(n, _)| n.clone()).collect();
        let mut seen_uniques: HashSet<UniqueSymbol> = exports.iter().map(|(_, u)| *u).collect();
        let mut next_suffix: HashMap<String, usize> = HashMap::new();
        let mut push_disambiguated_internal =
            |exports: &mut Vec<(String, UniqueSymbol)>, base_name: &str, unique: UniqueSymbol| {
                if !seen_uniques.insert(unique) {
                    return;
                }
                let export_name = if used_names.insert(base_name.to_string()) {
                    base_name.to_string()
                } else {
                    let next = next_suffix.entry(base_name.to_string()).or_insert(1);
                    let mut candidate = format!("{}_{}", base_name, *next);
                    while !used_names.insert(candidate.clone()) {
                        *next += 1;
                        candidate = format!("{}_{}", base_name, *next);
                    }
                    *next += 1;
                    candidate
                };
                exports.push((export_name, unique));
            };

        for (dict_field, dict_unique) in &ctx.impl_dicts {
            if !scope.is_expired_arm_local(*dict_unique) {
                push_disambiguated_internal(&mut exports, dict_field, *dict_unique);
            }
        }
        // Always include every module-local and transitively imported hidden
        // `__contract_*` runtime checker field so exported aliases, ADTs, and
        // derived contracts referencing private or private-submodule contracts
        // can project live checkers without exposing private type names.
        for (cfield, cunique) in &ctx.contract_fields {
            if !scope.is_expired_arm_local(*cunique) {
                push_disambiguated_internal(&mut exports, cfield, *cunique);
            }
        }
        for (cfield, cunique) in &ctx.imported_contracts {
            if !scope.is_expired_arm_local(*cunique) {
                push_disambiguated_internal(&mut exports, cfield, *cunique);
            }
        }

        Ok((exports, type_exports))
    }

    /// Hoists a `module do ... end` block or file module into an isolated [`ScopedModule`].
    ///
    /// Both file modules and inline `module do ... end` blocks are private by
    /// default and export ONLY the bindings, types, effects, traits, and
    /// submodules explicitly listed via `@pub { ... }` or `@pub use ...`.
    /// Inline `module do ... end` blocks retain eager outer-lexical capture for
    /// value-level functors (`spec -> module do @pub { ... } ... end`), while file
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
            is_file_module,
            ..ModulePubContext::default()
        });
        let saved_unresolved = if is_file_module {
            Some(core::mem::take(&mut self.unresolved_hoists))
        } else {
            None
        };
        let walk_res = self.walk(body);
        // For nested inline `module do ... end` blocks, forward deduplicated
        // hidden `__contract_*` runtime checkers from enclosing modules in the
        // same compilation unit so aliases, ADTs, or derived contracts inside
        // this submodule remain live even if the enclosing module is private
        // and re-exports only this submodule (`use outer.{ sub }` or
        // `sub = outer.sub`).
        if !is_file_module && walk_res.is_ok() {
            let floor = self.hidden_mod_visible_floor();
            let top_scope_idx = self.scopes.len() - 1;
            let stack_len = self.module_pub_stack.len();
            let mut to_forward: Vec<(usize, String, UniqueSymbol, u64)> = Vec::new();
            if stack_len > 1 {
                let mut batch_seen = self.module_pub_stack[stack_len - 1]
                    .seen_contract_origins
                    .clone();
                for enc in self.module_pub_stack[..stack_len - 1].iter().rev() {
                    if enc.scope_depth <= floor {
                        break;
                    }
                    let enc_contracts = enc
                        .contract_fields
                        .iter()
                        .chain(enc.imported_contracts.iter())
                        .chain(enc.upcoming_contracts.values())
                        .chain(
                            enc.impl_dicts
                                .iter()
                                .filter(|(n, _)| n.starts_with("__contract_")),
                        );
                    let enc_scope = &self.scopes[enc.scope_depth - 1];
                    for (cfield, cunique) in enc_contracts {
                        if enc_scope.is_expired_arm_local(*cunique) {
                            continue;
                        }
                        let Some(&oid) = self.sym_internal_origins.get(cunique) else {
                            continue;
                        };
                        if batch_seen.contains_key(&oid) {
                            continue;
                        }
                        batch_seen.insert(oid, *cunique);
                        to_forward.push((enc.scope_depth, cfield.clone(), *cunique, oid));
                    }
                    if enc.is_file_module {
                        break;
                    }
                }
            }
            for (enc_depth, cfield, cunique, oid) in to_forward {
                let shared = self.symbol_table.name(&cunique);
                for inner in enc_depth..=top_scope_idx {
                    if !self.scopes[inner].locals.contains(&cunique)
                        && !self.scopes[inner].nonlocals.contains(&cunique)
                    {
                        self.scopes[inner].nonlocals.push(cunique);
                        self.scope_indices[inner].insert_nonlocal(shared, cunique);
                    }
                }
                if let Some(sub_ctx) = self.module_pub_stack.last_mut() {
                    sub_ctx.seen_contract_origins.insert(oid, cunique);
                    sub_ctx.imported_contracts.push((cfield, cunique));
                }
            }
        }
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
            let mut used_names: HashSet<String> = HashSet::new();
            let mut seen_uniques: HashSet<UniqueSymbol> = HashSet::new();
            let mut next_suffix: HashMap<String, usize> = HashMap::new();
            let mut non_internal_idx: HashMap<String, usize> = HashMap::new();
            let push_internal = |exports: &mut Vec<(String, UniqueSymbol)>,
                                 used_names: &mut HashSet<String>,
                                 seen_uniques: &mut HashSet<UniqueSymbol>,
                                 next_suffix: &mut HashMap<String, usize>,
                                 base_name: &str,
                                 unique: UniqueSymbol| {
                if !seen_uniques.insert(unique) {
                    return;
                }
                let export_name = if used_names.insert(base_name.to_string()) {
                    base_name.to_string()
                } else {
                    let next = next_suffix.entry(base_name.to_string()).or_insert(1);
                    let mut candidate = format!("{}_{}", base_name, *next);
                    while !used_names.insert(candidate.clone()) {
                        *next += 1;
                        candidate = format!("{}_{}", base_name, *next);
                    }
                    *next += 1;
                    candidate
                };
                exports.push((export_name, unique));
            };
            for &local in scope.locals.as_slice() {
                if scope.is_expired_arm_local(local) {
                    continue;
                }
                let shared = self.symbol_table.name(&local);
                if let Some(name) = self.shared_name(shared) {
                    if name.ends_with("#mod") || name.ends_with("#mh") {
                        continue;
                    }
                    if name.starts_with("__contract_") || name.starts_with("__impl_") {
                        push_internal(
                            &mut exports,
                            &mut used_names,
                            &mut seen_uniques,
                            &mut next_suffix,
                            name,
                            local,
                        );
                    } else if let Some(&idx) = non_internal_idx.get(name) {
                        exports[idx].1 = local;
                        seen_uniques.insert(local);
                    } else {
                        let idx = exports.len();
                        non_internal_idx.insert(name.to_string(), idx);
                        used_names.insert(name.to_string());
                        seen_uniques.insert(local);
                        exports.push((name.to_string(), local));
                    }
                }
            }
            for (cfield, cunique) in &pub_ctx.imported_contracts {
                if !scope.is_expired_arm_local(*cunique) {
                    push_internal(
                        &mut exports,
                        &mut used_names,
                        &mut seen_uniques,
                        &mut next_suffix,
                        cfield,
                        *cunique,
                    );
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
            let pat_res = self.walk_match_pattern(arm.pattern);
            let pattern = match pat_res {
                Ok(p) => p,
                Err(err) => {
                    self.exit_arm();
                    return Err(err);
                }
            };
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
    #[inline(never)]
    fn hoist_handle_arm(
        &mut self,
        arm: HandleArm<Spanned<CST>, SharedSymbol>,
    ) -> Result<ScopedHandleArm<Spanned<SST>>, Syntax> {
        let matcher = match arm.kind {
            HandleArmKind::Effect(eff) => HandleArmMatch::Effect(self.walk(eff)?),
            HandleArmKind::Raise => HandleArmMatch::Raise,
            HandleArmKind::Warn => HandleArmMatch::Warn,
        };
        self.enter_arm();
        let pat_res = self.walk_match_pattern(arm.pattern);
        let pattern = match pat_res {
            Ok(p) => p,
            Err(err) => {
                self.exit_arm();
                return Err(err);
            }
        };
        let guard = arm.guard.map(|g| self.walk(g));
        let arm_body = self.walk(arm.body);
        self.exit_arm();
        Ok(ScopedHandleArm {
            matcher,
            pattern,
            guard: guard.transpose()?,
            body: arm_body?,
        })
    }

    #[inline(never)]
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
            sst_arms.push(self.hoist_handle_arm(arm)?);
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
            let pat_res = self.walk_match_pattern(arm.pattern);
            let pattern = match pat_res {
                Ok(p) => p,
                Err(err) => {
                    self.exit_arm();
                    return Err(err);
                }
            };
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

        let min_depth =
            if !self.isolated_mod_floor.is_empty() && self.is_hidden_mod_symbol(name) {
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
        if !always_fresh && !self.unresolved_hoists.is_empty() {
            let cur_depth = self.scopes.len() - 1;
            let cur_arm = self.current_arm_at_depth(cur_depth);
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
        // If `name` is currently pending as an unresolved outer forward hoist,
        // still allow any lexical local/parameter/nonlocal shadowing it to win.
        if !self.unresolved_hoists.is_empty() {
            if let Some(unresolved_u) = self.unresolved_hoists.get(&name).map(|e| e.spanned.item) {
                if let Some(bound) = self.try_resolve_excluding(name, Some(unresolved_u)) {
                    return bound;
                }
                let cur_depth = self.scopes.len() - 1;
                let cur_arm = self.current_arm_at_depth(cur_depth);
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
        }

        // If we haven't seen the symbol before, search backwards through scopes
        // and build a hoisting chain.
        if let Some(unique_symbol) = self.try_resolve(name) {
            return unique_symbol;
        }

        // If we didn't find it by searching backwards, mark it as unresolved.
        let cur_depth = self.scopes.len() - 1;
        let cur_arm = self.current_arm_at_depth(cur_depth);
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

        // Put it in the local scope so we can check for use before assignment.
        self.bind_local_current(name, unique_symbol);
        unique_symbol
    }

    /// Replaces a symbol name with a unique identifier or built-in primitive in
    /// a single resolution pass.
    fn symbol(&mut self, name: SharedSymbol, span: Span) -> SST {
        if self.in_record_default {
            if let Some(unique_symbol) = self.try_resolve(name) {
                return SST::Base(Base::Symbol(unique_symbol));
            }
            if !self.is_bound_in_saved_outer_scopes(name) {
                if let Some(builtin) = self.shared_name(name).and_then(Builtin::from_name) {
                    if builtin.visibility() == crate::common::BuiltinVisibility::Public
                        || span.source().is_builtin_std()
                    {
                        return SST::Base(Base::Builtin(builtin));
                    }
                }
            }
            let unique_symbol = self.symbol_table.push(name);
            return SST::Base(Base::Symbol(unique_symbol));
        }
        if !self.unresolved_hoists.is_empty() {
            if let Some(unresolved_u) = self.unresolved_hoists.get(&name).map(|e| e.spanned.item) {
                if let Some(bound) = self.try_resolve_excluding(name, Some(unresolved_u)) {
                    return SST::Base(Base::Symbol(bound));
                }
                let cur_depth = self.scopes.len() - 1;
                let cur_arm = self.current_arm_at_depth(cur_depth);
                let entry = self.unresolved_hoists.get_mut(&name).unwrap();
                let unique_symbol = entry.spanned.item;
                if entry.max_def_depth > cur_depth {
                    entry.max_def_depth = cur_depth;
                    entry.origin_arm = cur_arm;
                }
                self.capture_all(name, unique_symbol);
                self.bind_local_current(name, unique_symbol);
                return SST::Base(Base::Symbol(unique_symbol));
            }
        }

        if let Some(unique_symbol) = self.try_resolve(name) {
            return SST::Base(Base::Symbol(unique_symbol));
        }

        if let Some(builtin) = self.shared_name(name).and_then(Builtin::from_name) {
            if builtin.visibility() == crate::common::BuiltinVisibility::Public
                || span.source().is_builtin_std()
            {
                return SST::Base(Base::Builtin(builtin));
            }
        }

        let cur_depth = self.scopes.len() - 1;
        let cur_arm = self.current_arm_at_depth(cur_depth);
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
        self.bind_local_current(name, unique_symbol);
        SST::Base(Base::Symbol(unique_symbol))
    }

    /// Walks a block, pre-allocating module-top-level boundary contract checker
    /// symbols so nested submodules declared earlier in the same module can
    /// forward them cleanly.
    fn block(&mut self, block: Vec<Spanned<CST>>) -> Result<SST, Syntax> {
        let is_mod_top_block = self.at_module_top_level();
        let mut pre_contract_syms: HashMap<usize, (UniqueSymbol, u64)> = HashMap::new();
        if is_mod_top_block {
            for (idx, stmt) in block.iter().enumerate() {
                if let CST::Base(Base::TypeDecl(td)) = &stmt.item {
                    let info = match &td.body {
                        TypeDeclBody::Contract {
                            check_sym,
                            check_field_name,
                            ..
                        } => Some((*check_sym, check_field_name.clone())),
                        TypeDeclBody::Record {
                            contract: Some(c), ..
                        } => Some((c.check_sym, c.check_field_name.clone())),
                        _ => None,
                    };
                    if let Some((check_sym, check_field_name)) = info {
                        let pre_unique = self.resolve_bind(check_sym, false, true);
                        let oid = self.alloc_internal_origin_id();
                        self.sym_internal_origins.insert(pre_unique, oid);
                        if let Some(ctx) = self.module_pub_stack.last_mut() {
                            let seq = ctx.next_upcoming_seq;
                            ctx.next_upcoming_seq += 1;
                            ctx.upcoming_contracts
                                .insert(seq, (check_field_name, pre_unique));
                            ctx.upcoming_contracts_index.insert(pre_unique, seq);
                            ctx.seen_contract_origins.insert(oid, pre_unique);
                        }
                        pre_contract_syms.insert(idx, (pre_unique, oid));
                    }
                }
            }
        }
        let mut expressions = Vec::with_capacity(block.len());
        for (idx, expression) in block.into_iter().enumerate() {
            self.preallocated_contract_sym = pre_contract_syms.remove(&idx);
            let res = self.walk(expression);
            self.preallocated_contract_sym = None;
            expressions.push(res?);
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
            self.shared_name(*sym).is_some_and(|name| {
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

    /// Iteratively hoists a chain of nested lambdas (`x -> y -> ... -> body` or
    /// `-> -> ... -> body`) in O(1) native stack frames.
    #[inline(never)]
    fn lambda_chain(
        &mut self,
        first_pat: Spanned<Pattern<SharedSymbol>>,
        first_body: Spanned<CST>,
        first_span: Span,
    ) -> Result<Spanned<SST>, Syntax> {
        let mut frames: Vec<(Spanned<Pattern<UniqueSymbol>>, bool, Span)> = Vec::new();
        let mut cur_pat = first_pat;
        let mut cur_body = first_body;
        let mut cur_span = first_span;

        loop {
            let is_top_wrapper = self.scopes.len() == 1
                && self.has_synthetic_outer_lambda
                && self.is_synthetic_wrapper_pattern(&cur_pat.item);
            self.enter_scope();
            if is_top_wrapper {
                let depth = self.scopes.len();
                self.module_pub_stack.push(ModulePubContext {
                    scope_depth: depth,
                    ..ModulePubContext::default()
                });
            }
            let arg = match self.walk_pattern(cur_pat, false, true, false) {
                Ok(a) => a,
                Err(err) => {
                    if is_top_wrapper {
                        self.module_pub_stack.pop();
                    }
                    self.exit_scope();
                    for (_, was_top, _) in frames.into_iter().rev() {
                        if was_top {
                            self.module_pub_stack.pop();
                        }
                        self.exit_scope();
                    }
                    return Err(err);
                }
            };
            if is_top_wrapper && self.external_shapes.values().any(|(_, bind)| *bind) {
                self.bind_external_wrapper_shapes(&arg.item);
            }
            frames.push((arg, is_top_wrapper, cur_span));

            if matches!(cur_body.item, CST::Lambda(_)) {
                if self.hoist_depth + frames.len() >= MAX_HOIST_DEPTH {
                    for (_, was_top, _) in frames.into_iter().rev() {
                        if was_top {
                            self.module_pub_stack.pop();
                        }
                        self.exit_scope();
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Maximum expression nesting depth ({}) exceeded during scope analysis",
                            MAX_HOIST_DEPTH
                        ),
                        &cur_body.span,
                    ));
                }
                cur_span = cur_body.span;
                match cur_body.item.into_parts() {
                    crate::construct::tree::CstParts::Lambda(Lambda { arg, body }) => {
                        cur_pat = arg;
                        cur_body = *body;
                    }
                    _ => unreachable!(),
                }
            } else {
                break;
            }
        }

        let walk_res = self.walk(cur_body);
        let mut acc_res: Result<Spanned<SST>, Syntax> = walk_res;
        for (arg, is_top_wrapper, lam_span) in frames.into_iter().rev() {
            let pub_ctx = if is_top_wrapper {
                self.module_pub_stack.pop()
            } else {
                None
            };
            let scope = self.exit_scope().unwrap();
            if let Ok(body_node) = acc_res {
                if let Some(ctx) = pub_ctx {
                    if ctx.has_pub {
                        if let Err(err) = self.validate_module_pub_entries(&scope, &ctx) {
                            acc_res = Err(err);
                            continue;
                        }
                        self.wrapper_root_has_pub = true;
                        for (local, exported) in ctx.pub_entries {
                            if !exported.item.ends_with("#mh") {
                                self.wrapper_root_pub_locals.insert(local.item.clone());
                                self.wrapper_root_pub_entries.push((local, exported));
                            }
                        }
                    }
                }
                acc_res = Ok(Spanned::new(
                    SST::ScopedLambda(Box::new(ScopedLambda {
                        arg,
                        extra_args: Vec::new(),
                        body: Box::new(body_node),
                        scope,
                    })),
                    lam_span,
                ));
            }
        }
        acc_res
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

    #[test]
    fn sparse_sentinel_shared_symbol_avoids_overflow_and_oom() {
        use crate::common::Lit;

        let tokens = Lexer::lex(Source::source("x = 42\nx")).unwrap();
        let token_tree = Reader::read(tokens).unwrap();
        let (ast, mut symbols) = Parser::parse(token_tree).unwrap();
        let cst = Desugarer::desugar(ast).unwrap();
        symbols.insert("sparse_sentinel".to_string(), SharedSymbol(usize::MAX - 2));
        symbols.insert("max_sentinel".to_string(), SharedSymbol(usize::MAX));
        let (_, _, meta) = Hoister::hoist_with_meta(cst, symbols)
            .expect("sparse and max sentinel symbols must hoist without overflow or OOM");
        assert!(meta.symbol_names.values().any(|n| n == "x"));

        // Direct binding and lookup of a sparse sentinel SharedSymbol routes through
        // `shared_names_overflow` and preserves its name in `HoistMeta`.
        let src = Source::source("sentinel");
        let sp = Span::new(&src, 0, src.contents.len());
        let sentinel = SharedSymbol(usize::MAX - 2);
        let assign = Spanned::new(
            CST::Base(Base::assign(
                Spanned::new(Pattern::Symbol(sentinel), sp.clone()),
                Spanned::new(CST::Base(Base::Lit(Lit::Integer(7))), sp.clone()),
            )),
            sp.clone(),
        );
        let use_sym = Spanned::new(CST::Base(Base::Symbol(sentinel)), sp.clone());
        let block = Spanned::new(CST::Base(Base::Block(vec![assign, use_sym])), sp);
        let mut sparse_syms = HashMap::new();
        sparse_syms.insert("sparse_sentinel".to_string(), sentinel);
        let (_, _, sparse_meta) = Hoister::hoist_with_meta(block, sparse_syms)
            .expect("CST referencing sparse sentinel SharedSymbol must hoist cleanly");
        assert!(
            sparse_meta
                .symbol_names
                .values()
                .any(|n| n == "sparse_sentinel"),
            "sparse sentinel name must resolve through overflow table"
        );

        // Interning fresh shared names must never collide with an overflow ID.
        let mut collide_syms = HashMap::new();
        collide_syms.insert("at_boundary".to_string(), SharedSymbol(64));
        let mut hoister = Hoister::new(collide_syms);
        for i in 0..70 {
            let fresh = hoister.intern_shared_name(&format!("gen_{}", i));
            assert_ne!(fresh, SharedSymbol(64));
        }
        assert_eq!(hoister.shared_name(SharedSymbol(64)), Some("at_boundary"));
    }
}
