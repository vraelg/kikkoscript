//! Portable module interfaces, content-addressed [`ModuleId`] hashing, and
//! separate compilation artifacts ([`ModuleInterface`], [`CompiledModule`],
//! [`ModuleCache`]).
//!
//! Every representation in this module is completely free of parser-local
//! [`SharedSymbol`](crate::construct::symbol::SharedSymbol) IDs,
//! [`UniqueSymbol`](crate::construct::symbol::UniqueSymbol) IDs, and source
//! [`Span`](crate::common::Span)s, making [`ModuleInterface`] and
//! [`CompiledModule`] safe to cache across compilations, threads, and `#![no_std]`
//! builds.

use crate::{
    common::{
        lambda::Lambda,
        sha256::Sha256,
        Spanned,
        EffectTag, RecordConstraint, RowVarId, Scheme, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        expand::MacroModule,
        unify::{ConstraintEffect, ContractKind},
    },
    construct::{
        symbol::SharedSymbol,
        tree::{HasFieldsConstraint, TraitConstraint, TypeEffectRow, TypeEffectTail, TypeExpr},
    },
};

/// Synthetic outer-parameter prefix used for separately compiled module
/// dependency records (`__kikko_dep_prelude`, `__kikko_dep_std`, etc.).
pub(crate) const DEP_PARAM_PREFIX: &str = "__kikko_dep_";

/// Returns `true` if `name` falls inside the compiler's reserved synthetic
/// identifier namespace (`__kikko_*`, `__repl_env`, `__repl_result`, internal
/// opaque sentinel type names, or names containing `NOMINAL_PROVENANCE_SEP`).
/// Rejected in guest source parsing and host global registration so user code
/// can never spoof synthetic wrapper parameters, alias dependency records, or
/// forge internal nominal sentinel types (while preserving compiler-synthesized
/// `<name>#mod` sibling references and hygienic macro gensyms like `foo#m2`,
/// since `#` cannot be lexed in user identifiers and host global registration
/// separately rejects `#`).
#[inline]
pub(crate) fn is_reserved_compiler_ident(name: &str) -> bool {
    name.starts_with("__kikko_")
        || name == "__repl_env"
        || name == "__repl_result"
        || name == "__StdMapPathModule"
        || name == "__OpaqueSessionValue"
        || name == crate::compiler::unify::STD_MAP_PATH_MODULE_TY_NAME
        || name == crate::compiler::unify::OPAQUE_SESSION_VALUE_TY_NAME
        || name.contains(crate::common::NOMINAL_PROVENANCE_SEP)
}

/// Format / compiler schema tag mixed into every [`ModuleId`] digest so format
/// or calling-convention changes invalidate cached interfaces automatically.
const MODULE_ID_SCHEMA_TAG: &[u8] = b"kikkoscript-module-interface-v2";

#[inline]
fn sha_update_len_prefixed(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

/// Content-addressed 256-bit identity of a compiled KikkoScript module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub [u8; 32]);

impl ModuleId {
    /// Sentinel identity for inline `mod do ... end` expressions compiled
    /// within a single compilation unit.
    pub const LOCAL: ModuleId = ModuleId([0u8; 32]);

    /// Computes a deterministic SHA-256 [`ModuleId`] covering schema version,
    /// canonical module name, file-module privacy mode, user-macro policy,
    /// built-in std provenance, source text, ordered dependency [`ModuleId`]s,
    /// and host global types.
    pub fn compute(
        canonical_name: &str,
        source_bytes: &[u8],
        dep_ids: &[(&str, ModuleId)],
        as_file_module: bool,
        allow_user_macros: bool,
        is_builtin_std: bool,
        extra_fingerprint: &[u8],
    ) -> Self {
        let mut h = Sha256::new();
        sha_update_len_prefixed(&mut h, MODULE_ID_SCHEMA_TAG);
        sha_update_len_prefixed(&mut h, canonical_name.as_bytes());
        h.update(&[
            u8::from(as_file_module),
            u8::from(allow_user_macros),
            u8::from(is_builtin_std),
        ]);
        sha_update_len_prefixed(&mut h, source_bytes);
        h.update(&(dep_ids.len() as u64).to_le_bytes());
        for (dep_name, dep_id) in dep_ids {
            sha_update_len_prefixed(&mut h, dep_name.as_bytes());
            h.update(&dep_id.0);
        }
        sha_update_len_prefixed(&mut h, extra_fingerprint);
        let mut digest = h.finalize_bytes();
        // Never collide with the all-zero `ModuleId::LOCAL` sentinel.
        if digest == [0u8; 32] {
            digest[0] = 1;
        }
        ModuleId(digest)
    }

    /// Derives a deterministic cross-module static [`EffectTag::id`] with bit
    /// 63 forced to `1` (`>= 0x8000_0000_0000_0000`), guaranteeing strict
    /// disjointness from reserved `< 100` IDs and local sequential IDs.
    pub fn deterministic_effect_tag_id(&self, local_idx: u64, name: &str) -> u64 {
        let mut h = Sha256::new();
        sha_update_len_prefixed(&mut h, b"kikkoscript-effect-tag-v1");
        h.update(&self.0);
        h.update(&local_idx.to_le_bytes());
        sha_update_len_prefixed(&mut h, name.as_bytes());
        let digest = h.finalize_bytes();
        let raw = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        raw | (1u64 << 63)
    }

    /// Formats this module identity as a lowercase 64-character hex string.
    pub fn to_hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in &self.0 {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }
}

/// Portable, [`SharedSymbol`]-free effect-row tail stored in [`PortableTypeExpr`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortableEffectTail {
    Closed,
    OpenVar(u32),
}

/// Portable, [`SharedSymbol`]-free effect-row annotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableEffectRow {
    pub tags: Vec<String>,
    /// Defining-site resolved generative [`EffectTag`]s (preserving exact
    /// generative `EffectTag::id` across module boundaries, local shadowing,
    /// effect aliases, and separate compilation). When `None`, falls back to
    /// resolving `tags` by name in lexical scope.
    pub resolved_tags: Option<Vec<EffectTag>>,
    pub tail: PortableEffectTail,
}

/// Portable, [`SharedSymbol`]-free trait constraint in a type signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableTraitConstraint {
    pub trait_name: String,
    pub type_vars: Vec<u32>,
    pub effect: Option<PortableEffectRow>,
}

/// Portable, [`SharedSymbol`]-free record-field constraint in a type signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableHasFieldsConstraint {
    pub var: u32,
    pub fields: Vec<(String, PortableTypeExpr)>,
}

/// Canonical, [`SharedSymbol`]-free and [`Span`](crate::common::Span)-free
/// representation of a surface [`TypeExpr`] stored inside type and trait
/// definitions and [`ModuleInterface`]s.
///
/// Declared type parameters occupy positional indices `0..param_count`; any
/// additional local type variables occupy indices `param_count..`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortableTypeExpr {
    Unit,
    Int,
    Float,
    Bool,
    String,
    Wildcard,
    Var(u32),
    Tuple(Vec<PortableTypeExpr>),
    List(Box<PortableTypeExpr>),
    Record {
        fields: Vec<(String, PortableTypeExpr)>,
        open: bool,
    },
    Function {
        arg: Box<PortableTypeExpr>,
        ret: Box<PortableTypeExpr>,
        effects: Option<PortableEffectRow>,
    },
    Named(String, Vec<PortableTypeExpr>),
    Never,
    LitBool(bool),
    LitInt(i64),
    LitString(String),
    LitKeyword(String),
    Neg(Box<PortableTypeExpr>),
    Union(Vec<PortableTypeExpr>),
    Intersection(Vec<PortableTypeExpr>),
    Constrained {
        constraints: Vec<PortableTraitConstraint>,
        has_fields: Vec<PortableHasFieldsConstraint>,
        ty: Box<PortableTypeExpr>,
    },
}

impl PortableTypeExpr {
    /// Canonicalizes a parsed [`TypeExpr`] into a [`SharedSymbol`]-free
    /// [`PortableTypeExpr`], mapping `params[i]` to `Var(i)` and `effect_param`
    /// to `OpenVar(0)`.
    pub fn from_type_expr(
        te: &TypeExpr,
        params: &[SharedSymbol],
        effect_param: Option<SharedSymbol>,
    ) -> Self {
        let mut ty_map: HashMap<SharedSymbol, u32> = HashMap::new();
        for (i, &p) in params.iter().enumerate() {
            ty_map.insert(p, i as u32);
        }
        let mut eff_map: HashMap<SharedSymbol, u32> = HashMap::new();
        if let Some(ep) = effect_param {
            eff_map.insert(ep, 0);
        }
        Self::convert_inner(te, &mut ty_map, &mut eff_map)
    }

    fn intern_ty(map: &mut HashMap<SharedSymbol, u32>, sym: SharedSymbol) -> u32 {
        if let Some(&idx) = map.get(&sym) {
            idx
        } else {
            let idx = map.len() as u32;
            map.insert(sym, idx);
            idx
        }
    }

    fn intern_eff(map: &mut HashMap<SharedSymbol, u32>, sym: SharedSymbol) -> u32 {
        if let Some(&idx) = map.get(&sym) {
            idx
        } else {
            let idx = map.len() as u32;
            map.insert(sym, idx);
            idx
        }
    }

    fn convert_eff_row(
        row: &TypeEffectRow,
        eff_map: &mut HashMap<SharedSymbol, u32>,
    ) -> PortableEffectRow {
        let tail = match row.tail {
            TypeEffectTail::Closed => PortableEffectTail::Closed,
            TypeEffectTail::OpenVar(sym) => {
                PortableEffectTail::OpenVar(Self::intern_eff(eff_map, sym))
            }
        };
        PortableEffectRow {
            tags: row.tags.clone(),
            resolved_tags: None,
            tail,
        }
    }

    fn convert_constraint(
        c: &TraitConstraint,
        ty_map: &mut HashMap<SharedSymbol, u32>,
        eff_map: &mut HashMap<SharedSymbol, u32>,
    ) -> PortableTraitConstraint {
        PortableTraitConstraint {
            trait_name: c.trait_name.clone(),
            type_vars: c
                .type_vars
                .iter()
                .map(|&s| Self::intern_ty(ty_map, s))
                .collect(),
            effect: c
                .effect
                .as_ref()
                .map(|er| Self::convert_eff_row(er, eff_map)),
        }
    }

    fn convert_has_fields(
        c: &HasFieldsConstraint,
        ty_map: &mut HashMap<SharedSymbol, u32>,
        eff_map: &mut HashMap<SharedSymbol, u32>,
    ) -> PortableHasFieldsConstraint {
        PortableHasFieldsConstraint {
            var: Self::intern_ty(ty_map, c.var),
            fields: c
                .fields
                .iter()
                .map(|(k, v)| (k.clone(), Self::convert_inner(&v.item, ty_map, eff_map)))
                .collect(),
        }
    }

    fn convert_inner(
        te: &TypeExpr,
        ty_map: &mut HashMap<SharedSymbol, u32>,
        eff_map: &mut HashMap<SharedSymbol, u32>,
    ) -> Self {
        match te {
            TypeExpr::Unit => Self::Unit,
            TypeExpr::Int => Self::Int,
            TypeExpr::Float => Self::Float,
            TypeExpr::Bool => Self::Bool,
            TypeExpr::String => Self::String,
            TypeExpr::Wildcard => Self::Wildcard,
            TypeExpr::Var(sym) => Self::Var(Self::intern_ty(ty_map, *sym)),
            TypeExpr::Tuple(xs) => Self::Tuple(
                xs.iter()
                    .map(|x| Self::convert_inner(&x.item, ty_map, eff_map))
                    .collect(),
            ),
            TypeExpr::List(inner) => {
                Self::List(Box::new(Self::convert_inner(&inner.item, ty_map, eff_map)))
            }
            TypeExpr::Record { fields, open } => Self::Record {
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), Self::convert_inner(&v.item, ty_map, eff_map)))
                    .collect(),
                open: *open,
            },
            TypeExpr::Function { arg, ret, effects } => Self::Function {
                arg: Box::new(Self::convert_inner(&arg.item, ty_map, eff_map)),
                ret: Box::new(Self::convert_inner(&ret.item, ty_map, eff_map)),
                effects: effects
                    .as_ref()
                    .map(|er| Self::convert_eff_row(er, eff_map)),
            },
            TypeExpr::Named(name, args) => Self::Named(
                name.clone(),
                args.iter()
                    .map(|a| Self::convert_inner(&a.item, ty_map, eff_map))
                    .collect(),
            ),
            TypeExpr::Never => Self::Never,
            TypeExpr::LitBool(b) => Self::LitBool(*b),
            TypeExpr::LitInt(n) => Self::LitInt(*n),
            TypeExpr::LitString(s) => Self::LitString(s.clone()),
            TypeExpr::LitKeyword(k) => Self::LitKeyword(k.clone()),
            TypeExpr::Neg(inner) => {
                Self::Neg(Box::new(Self::convert_inner(&inner.item, ty_map, eff_map)))
            }
            TypeExpr::Union(xs) => Self::Union(
                xs.iter()
                    .map(|x| Self::convert_inner(&x.item, ty_map, eff_map))
                    .collect(),
            ),
            TypeExpr::Intersection(xs) => Self::Intersection(
                xs.iter()
                    .map(|x| Self::convert_inner(&x.item, ty_map, eff_map))
                    .collect(),
            ),
            TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => Self::Constrained {
                constraints: constraints
                    .iter()
                    .map(|c| Self::convert_constraint(c, ty_map, eff_map))
                    .collect(),
                has_fields: has_fields
                    .iter()
                    .map(|c| Self::convert_has_fields(c, ty_map, eff_map))
                    .collect(),
                ty: Box::new(Self::convert_inner(&ty.item, ty_map, eff_map)),
            },
        }
    }

    /// Converts a spanned [`TypeExpr`] with no declared outer type parameters.
    pub fn from_spanned(te: &Spanned<TypeExpr>, params: &[SharedSymbol]) -> Self {
        Self::from_type_expr(&te.item, params, None)
    }
}

/// Portable algebraic data type definition (`type Name a = | Ctor ...`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableAdtDef {
    pub name: String,
    pub qualified_name: String,
    pub param_count: usize,
    pub constructors: BTreeMap<String, Option<PortableTypeExpr>>,
    pub ctor_order: Vec<String>,
    pub is_opaque: bool,
    pub sealed: bool,
}

/// Portable nominal record definition (`record Name a = { ... } [where ...]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableRecordDef {
    pub name: String,
    pub qualified_name: String,
    pub param_count: usize,
    pub fields: Vec<(String, PortableTypeExpr)>,
    pub is_opaque: bool,
    pub sealed: bool,
    pub contract_field_name: Option<String>,
}

/// Portable type definition stored inside [`ModuleInterface`] (free of
/// [`SharedSymbol`] and [`UniqueSymbol`](crate::construct::symbol::UniqueSymbol)).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortableTypeDef {
    Adt(PortableAdtDef),
    Record(PortableRecordDef),
    Alias {
        name: String,
        qualified_name: String,
        param_count: usize,
        target: PortableTypeExpr,
    },
    Contract {
        name: String,
        qualified_name: String,
        param_count: usize,
        base: PortableTypeExpr,
        check_field_name: String,
        kind: ContractKind,
    },
}

/// Portable static trait definition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableTraitDef {
    pub name: String,
    pub param_count: usize,
    pub has_effect_param: bool,
    pub methods: Vec<(String, PortableTypeExpr)>,
}

/// Portable static `impl` definition tagged with its defining `(ModuleId, dict_field_name)`
/// for diamond import deduplication and cross-module coherence checking.
#[derive(Debug, Clone)]
pub struct PortableImplDef {
    pub trait_name: String,
    pub param_count: usize,
    pub target_template: Ty,
    pub effect_tags: Vec<EffectTag>,
    pub effect_param_count: usize,
    pub effect_tail_var: Option<usize>,
    pub constraints: Vec<(String, Vec<usize>, ConstraintEffect)>,
    pub dict_field_name: String,
    pub origin: (ModuleId, String),
    /// `true` when any method body in this `impl` executes a dynamic escape
    /// operation (`raise`, `warn`, `k.restart`, `k.try-restart`, or a sink
    /// call) so call sites propagate local-effect escape tracking.
    pub has_escape_sink: bool,
}

/// Portable trait, impl, contract, and type export table for a compiled module.
#[derive(Debug, Clone, Default)]
pub struct PortableTraitExports {
    pub traits: BTreeMap<String, PortableTraitDef>,
    pub method_to_trait: BTreeMap<String, (String, String)>,
    pub impls: Vec<PortableImplDef>,
    pub contracts: BTreeMap<String, (String, ContractKind)>,
    pub types: BTreeMap<String, (PortableTypeDef, Vec<(String, String)>)>,
}

/// Portable exported algebraic `effect` declaration with deterministic
/// cross-module [`EffectTag`] identity.
#[derive(Debug, Clone)]
pub struct PortableEffectExport {
    pub tag: EffectTag,
    pub scheme: Scheme,
    pub is_poly: bool,
    pub is_builtin_std: bool,
}

/// Portable compile-time export layout used by [`Hoister`](crate::compiler::Hoister)
/// to resolve wildcard imports (`use m.{..}`), type-only imports (`use m.{ T }`),
/// and nested submodules across separately compiled modules.
#[derive(Debug, Clone, Default)]
pub struct PortableModuleShape {
    pub exports: Vec<(String, Option<PortableModuleShape>)>,
    pub type_exports: BTreeSet<String>,
    /// Canonical provenance key per hidden `__contract_*` / `__impl_*` export
    /// field so repeated or diamond re-exports deduplicate in O(1).
    pub internal_origins: BTreeMap<String, String>,
}

impl PortableModuleShape {
    /// Qualifies unit-local origin tags (`"local:<id>"`) with `module_prefix`
    /// recursively so separately compiled diamond dependents recognize shared
    /// hidden `__contract_*` and `__impl_*` origins without amplification.
    pub fn qualify_local_origins(&mut self, module_prefix: &str) {
        for origin in self.internal_origins.values_mut() {
            if let Some(suffix) = origin.strip_prefix("local:") {
                *origin = format!("{}:{}", module_prefix, suffix);
            }
        }
        for (_, sub) in &mut self.exports {
            if let Some(s) = sub {
                s.qualify_local_origins(module_prefix);
            }
        }
    }
}

/// Complete, [`SharedSymbol`]-free static and macro interface produced by
/// compiling a KikkoScript module independently.
#[derive(Debug, Clone)]
pub struct ModuleInterface {
    pub id: ModuleId,
    pub canonical_name: String,
    /// Ordered runtime argument dependencies expected by [`CompiledModule::init_lambda`].
    pub(crate) dep_order: Vec<(String, ModuleId)>,
    /// Exported compile-time hygienic macros.
    pub(crate) macros: MacroModule,
    /// Export layout for `Hoister` wildcard and type-only `use` resolution.
    pub(crate) shape: PortableModuleShape,
    /// Standalone value/function schemes (quantified vars preserved with
    /// `trait_bounds`; unquantified free vars shared across this module's exports).
    pub value_schemes: BTreeMap<String, Scheme>,
    /// Constraint kinds (`Seq`, `Numeric`, `Fractional`) for any unquantified
    /// module-shared free type variables referenced in `value_schemes`.
    pub(crate) free_var_kinds: BTreeMap<TyVarId, VarKind>,
    /// Structural `HasFields` constraints for any unquantified module-shared
    /// free type variables referenced in `value_schemes`.
    pub(crate) free_record_constraints: BTreeMap<TyVarId, RecordConstraint>,
    /// Homogeneity constraints for any unquantified module-shared free field row vars.
    pub(crate) free_homogeneous_rows: BTreeMap<RowVarId, Ty>,
    /// Lacks constraints for any unquantified module-shared free field row vars.
    pub(crate) free_lacks_rows: BTreeMap<RowVarId, BTreeSet<String>>,
    /// Unquantified module-shared free type variables flowing into escape sinks.
    pub(crate) free_escape_sink_ty_vars: BTreeSet<TyVarId>,
    /// Unquantified module-shared free row variables flowing into escape sinks.
    pub(crate) free_escape_sink_row_vars: BTreeSet<RowVarId>,
    /// Exported top-level / `@pub` types (opaque types already `sealed: true`
    /// when compiled as a file/`@pub` module).
    pub(crate) type_exports: BTreeMap<String, (PortableTypeDef, Vec<(String, String)>)>,
    /// Exported traits, method maps, contracts, and origin-tagged impls.
    pub(crate) trait_exports: PortableTraitExports,
    /// Hidden runtime contract definitions (keyed by canonical `qualified_name`)
    /// needed to check exported aliases, ADTs, or derived contracts whose
    /// underlying contract type is private to this module or a private submodule.
    pub(crate) internal_contract_defs: BTreeMap<String, PortableTypeDef>,
    /// Exported `effect` declarations with deterministic [`EffectTag`]s.
    pub(crate) effect_exports: BTreeMap<String, PortableEffectExport>,
    /// Exported structural `effect Alias = (...)` definitions.
    pub(crate) effect_aliases: BTreeMap<String, Vec<EffectTag>>,
    /// Inline or directory submodules exported by this module.
    pub nested: BTreeMap<String, ModuleInterface>,
    /// Re-exported `std.map` nested-path combinators (`1 = map-get-in`,
    /// `2 = map-assoc-in`, `3 = map-update-in`, `4 = deep-merge`) preserved
    /// across separate compilation so literal-path typing and soundness hold
    /// for cross-module imports and re-exports.
    pub(crate) std_map_path_exports: BTreeMap<String, u8>,
    /// `true` iff initializing this module has zero top-level `mut` bindings,
    /// zero top-level `effect` declarations, and zero effectful top-level calls.
    pub is_pure_init: bool,
    /// `true` iff this module originated from authenticated built-in prelude / `std.*`.
    pub is_builtin_std: bool,
}

impl ModuleInterface {
    /// Creates an empty interface with the given ID and canonical name.
    pub fn empty(id: ModuleId, canonical_name: impl Into<String>, is_builtin_std: bool) -> Self {
        ModuleInterface {
            id,
            canonical_name: canonical_name.into(),
            dep_order: Vec::new(),
            macros: MacroModule::default(),
            shape: PortableModuleShape::default(),
            value_schemes: BTreeMap::new(),
            free_var_kinds: BTreeMap::new(),
            free_record_constraints: BTreeMap::new(),
            free_homogeneous_rows: BTreeMap::new(),
            free_lacks_rows: BTreeMap::new(),
            free_escape_sink_ty_vars: BTreeSet::new(),
            free_escape_sink_row_vars: BTreeSet::new(),
            type_exports: BTreeMap::new(),
            trait_exports: PortableTraitExports::default(),
            internal_contract_defs: BTreeMap::new(),
            effect_exports: BTreeMap::new(),
            effect_aliases: BTreeMap::new(),
            nested: BTreeMap::new(),
            std_map_path_exports: BTreeMap::new(),
            is_pure_init: true,
            is_builtin_std,
        }
    }

    /// Returns `true` if this interface (or any nested submodule) exports any
    /// traits, `impl`s, or boundary contracts (including nominal record `where`
    /// contracts) requiring runtime dictionary/checker projection during elaboration.
    pub fn has_traits_or_contracts(&self) -> bool {
        if !self.trait_exports.traits.is_empty()
            || !self.trait_exports.impls.is_empty()
            || !self.trait_exports.contracts.is_empty()
            || !self.internal_contract_defs.is_empty()
            || self
                .value_schemes
                .values()
                .any(|sch| !sch.trait_bounds.is_empty())
            || self.type_exports.values().any(|(td, _)| match td {
                PortableTypeDef::Contract { .. } => true,
                PortableTypeDef::Record(r) => r.contract_field_name.is_some(),
                _ => false,
            })
        {
            return true;
        }
        self.nested.values().any(|sub| sub.has_traits_or_contracts())
    }
}

/// Separately compiled module artifact pairing its static [`ModuleInterface`]
/// with its parameterized, verifier-checked initializer bytecode.
#[derive(Debug, Clone)]
pub struct CompiledModule {
    pub interface: ModuleInterface,
    /// Parameterized bytecode returning this module's export `Data::Record`:
    /// - 0 deps: takes `()`
    /// - 1 dep: takes `dep_0`
    /// - N deps: takes `(dep_0, ..., dep_{N-1})` in `interface.dep_order` order
    pub init_lambda: Arc<Lambda>,
}

/// Content-addressed in-memory cache of separately compiled [`CompiledModule`]s
/// keyed by [`ModuleId`].
#[derive(Debug, Clone, Default)]
pub struct ModuleCache {
    /// Cached `(module, compiler_verified)` entries. Only artifacts produced
    /// internally by the compiler (`insert_verified`) carry `verified = true`;
    /// externally inserted artifacts via [`ModuleCache::insert`] are treated
    /// as unverified so `link_module_graph` always re-verifies them.
    entries: HashMap<ModuleId, (Arc<CompiledModule>, bool)>,
    hits: usize,
    misses: usize,
}

impl ModuleCache {
    /// Creates an empty [`ModuleCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Looks up a previously compiled module by content-addressed [`ModuleId`],
    /// returning `(module, compiler_verified)`.
    pub(crate) fn get_with_verified(&mut self, id: &ModuleId) -> Option<(Arc<CompiledModule>, bool)> {
        if let Some((hit, verified)) = self.entries.get(id) {
            self.hits += 1;
            Some((Arc::clone(hit), *verified))
        } else {
            self.misses += 1;
            None
        }
    }

    /// Looks up a previously compiled module by content-addressed [`ModuleId`].
    pub fn get(&mut self, id: &ModuleId) -> Option<Arc<CompiledModule>> {
        self.get_with_verified(id).map(|(hit, _)| hit)
    }

    /// Inserts a [`CompiledModule`] into the cache. External insertions are
    /// marked unverified so the linker always validates their bytecode before
    /// execution.
    pub fn insert(&mut self, module: Arc<CompiledModule>) {
        self.entries.insert(module.interface.id, (module, false));
    }

    /// Inserts a compiler-produced [`CompiledModule`] whose `init_lambda` has
    /// already passed `Lambda::verify_callable_detailed(0)`.
    pub(crate) fn insert_verified(&mut self, module: Arc<CompiledModule>) {
        self.entries.insert(module.interface.id, (module, true));
    }

    /// Number of cached [`CompiledModule`] entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache contains no entries.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Clears all cached entries and resets hit/miss counters.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.hits = 0;
        self.misses = 0;
    }

    /// Number of cache hits recorded via [`ModuleCache::get`].
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Number of cache misses recorded via [`ModuleCache::get`].
    pub fn misses(&self) -> usize {
        self.misses
    }

    /// Iterates over all cached [`CompiledModule`] artifacts.
    pub fn values(&self) -> impl Iterator<Item = &Arc<CompiledModule>> {
        self.entries.values().map(|(m, _)| m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8; 32]) -> String {
        let mut s = String::with_capacity(64);
        for b in bytes {
            use core::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    #[test]
    fn sha256_matches_fips_180_4_vectors() {
        let h_empty = Sha256::new().finalize_bytes();
        assert_eq!(
            hex(&h_empty),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        let mut h_abc = Sha256::new();
        h_abc.update(b"abc");
        assert_eq!(
            hex(&h_abc.finalize_bytes()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );

        let mut h_long = Sha256::new();
        h_long.update(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
        assert_eq!(
            hex(&h_long.finalize_bytes()),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn deterministic_effect_id_never_collides_with_reserved_ids() {
        let m1 = ModuleId::compute("a", b"effect Ping", &[], true, true, false, &[]);
        let m2 = ModuleId::compute("b", b"effect Ping", &[], true, true, false, &[]);
        let m1_std = ModuleId::compute("a", b"effect Ping", &[], true, true, true, &[]);
        assert_ne!(m1, m1_std);
        let id1 = m1.deterministic_effect_tag_id(0, "Ping");
        let id2 = m1.deterministic_effect_tag_id(1, "Ping");
        let id3 = m2.deterministic_effect_tag_id(0, "Ping");
        assert!(id1 >= (1u64 << 63));
        assert!(id2 >= (1u64 << 63));
        assert!(id3 >= (1u64 << 63));
        assert_ne!(id1, id2);
        assert_ne!(id1, id3);
        assert_eq!(id1, m1.deterministic_effect_tag_id(0, "Ping"));
    }
}
