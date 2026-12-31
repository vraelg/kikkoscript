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
        regex::{RuleCard, RuleSchema},
        sha256::Sha256,
        EffectRow, EffectTag, EqSigFilter, FieldRow, RecordConstraint, RowVarId, Scheme,
        SingletonTy, Span, Spanned, TraitBound, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        expand::MacroModule,
        syntax::Syntax,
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
    const fn starts_with_dunder(s: &str) -> bool {
        let b = s.as_bytes();
        b.len() >= 2 && b[0] == b'_' && b[1] == b'_'
    }
    const _: () = {
        assert!(crate::common::NOMINAL_PROVENANCE_SEP.is_ascii());
        assert!(starts_with_dunder(
            crate::compiler::unify::STD_MAP_PATH_MODULE_TY_NAME
        ));
        assert!(starts_with_dunder(
            crate::compiler::unify::OPAQUE_SESSION_VALUE_TY_NAME
        ));
    };
    let bytes = name.as_bytes();
    if bytes.starts_with(b"__")
        && (name.starts_with("__kikko_")
            || name == "__repl_env"
            || name == "__repl_result"
            || name == "__StdMapPathModule"
            || name == "__OpaqueSessionValue"
            || name == crate::compiler::unify::STD_MAP_PATH_MODULE_TY_NAME
            || name == crate::compiler::unify::OPAQUE_SESSION_VALUE_TY_NAME)
    {
        return true;
    }
    bytes.contains(&(crate::common::NOMINAL_PROVENANCE_SEP as u8))
}

/// Format / compiler schema tag mixed into every [`ModuleId`] digest so format
/// or calling-convention changes invalidate cached interfaces automatically.
const MODULE_ID_SCHEMA_TAG: &[u8] = b"kikkoscript-module-interface-v5";

/// Static per-rule schemas for a single declared grammar (`rule_name -> RuleSchema`),
/// shared via [`Arc`] for O(1) structural sharing across modules, parser aliases,
/// and REPL session snapshots.
pub(crate) type GrammarRuleSchemas = Arc<BTreeMap<String, RuleSchema>>;

/// Shared budget ceiling for propagating and importing static grammar rule
/// schemas across module boundaries and parser aliases.
pub(crate) const MAX_GRAMMAR_SCHEMA_BUDGET: usize = 262_144;

/// Maximum submodule nesting depth permitted while propagating grammar schemas.
pub(crate) const MAX_GRAMMAR_SCHEMA_DEPTH: usize = 128;

#[inline]
pub(crate) fn grammar_str_cost(s: &str) -> usize {
    1usize.saturating_add(s.len() / 64)
}

/// Computes a bounded structural cost for cloning or exporting a single [`RuleSchema`].
pub(crate) fn rule_schema_cost_capped(rs: &RuleSchema, cap: usize) -> usize {
    let mut cost = 1usize;
    for (fname, (target, _)) in &rs.subrules {
        cost = cost
            .saturating_add(grammar_str_cost(fname))
            .saturating_add(grammar_str_cost(target));
        if cost > cap {
            return cost;
        }
    }
    for cname in rs.captures.keys() {
        cost = cost.saturating_add(grammar_str_cost(cname));
        if cost > cap {
            return cost;
        }
    }
    cost
}

/// Computes a bounded structural cost for cloning or exporting a [`GrammarRuleSchemas`] map.
pub(crate) fn grammar_rules_cost_capped(rules: &GrammarRuleSchemas, cap: usize) -> usize {
    let mut cost = 1usize;
    for (rname, rs) in rules.iter() {
        cost = cost
            .saturating_add(grammar_str_cost(rname))
            .saturating_add(rule_schema_cost_capped(rs, cap));
        if cost > cap {
            return cost;
        }
    }
    cost
}

/// Portable, [`SharedSymbol`]-free tree of exported static grammar rule schemas
/// for a compiled module and its nested submodules.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct ModuleGrammarSchemas {
    pub grammars: BTreeMap<String, GrammarRuleSchemas>,
    pub nested: BTreeMap<String, Arc<ModuleGrammarSchemas>>,
}

impl ModuleGrammarSchemas {
    pub(crate) fn is_empty(&self) -> bool {
        self.grammars.is_empty() && self.nested.is_empty()
    }

    /// Computes a bounded structural cost for cloning this schema tree,
    /// returning `None` when submodule nesting exceeds [`MAX_GRAMMAR_SCHEMA_DEPTH`].
    pub(crate) fn cost_capped(&self, cap: usize, depth: usize) -> Option<usize> {
        if depth > MAX_GRAMMAR_SCHEMA_DEPTH {
            return None;
        }
        let mut cost = 1usize;
        for (gname, rules) in &self.grammars {
            cost = cost
                .saturating_add(grammar_str_cost(gname))
                .saturating_add(grammar_rules_cost_capped(rules, cap));
            if cost > cap {
                return Some(cost);
            }
        }
        for (sub_name, sub_mod) in &self.nested {
            cost = cost.saturating_add(grammar_str_cost(sub_name));
            if cost > cap {
                return Some(cost);
            }
            let sub_cost = sub_mod.cost_capped(cap.saturating_sub(cost), depth + 1)?;
            cost = cost.saturating_add(sub_cost);
            if cost > cap {
                return Some(cost);
            }
        }
        Some(cost)
    }

    /// Recursively extracts exported grammar schemas from a [`ModuleInterface`],
    /// pre-charging every entry against `budget` before allocating.
    pub(crate) fn from_module_interface_budgeted(
        iface: &ModuleInterface,
        budget: &mut usize,
        depth: usize,
        span: &Span,
    ) -> Result<Self, Syntax> {
        if depth > MAX_GRAMMAR_SCHEMA_DEPTH {
            return Err(Syntax::error(
                "Grammar schema import exceeded maximum submodule nesting depth",
                span,
            ));
        }
        if iface.grammar_schemas.is_empty()
            && iface.nested.values().all(|sub| !sub.has_grammar_schemas())
        {
            return Ok(Self::default());
        }
        let mut grammars = BTreeMap::new();
        for (gname, rules) in &iface.grammar_schemas {
            let cost = grammar_str_cost(gname)
                .saturating_add(grammar_rules_cost_capped(rules, (*budget).saturating_add(1)));
            if cost > *budget {
                return Err(Syntax::error(
                    "Grammar schema import exceeded complexity limit",
                    span,
                ));
            }
            *budget -= cost;
            grammars.insert(gname.clone(), Arc::clone(rules));
        }
        let mut nested = BTreeMap::new();
        for (sub_name, sub_iface) in &iface.nested {
            if !sub_iface.has_grammar_schemas() {
                continue;
            }
            let name_cost = grammar_str_cost(sub_name);
            if name_cost > *budget {
                return Err(Syntax::error(
                    "Grammar schema import exceeded complexity limit",
                    span,
                ));
            }
            *budget -= name_cost;
            let sub_schemas =
                Self::from_module_interface_budgeted(sub_iface, budget, depth + 1, span)?;
            if !sub_schemas.is_empty() {
                nested.insert(sub_name.clone(), Arc::new(sub_schemas));
            }
        }
        Ok(Self { grammars, nested })
    }
}

/// Pre-seeded external grammar schemas passed into [`Parser`](crate::compiler::Parser)
/// from compiled dependencies, sibling modules, or a persistent REPL session.
#[derive(Debug, Clone, Default)]
pub(crate) struct ExternalModuleGrammars {
    /// Grammars opened directly into top-level lexical scope (e.g. prelude or REPL session).
    pub open_grammars: BTreeMap<String, GrammarRuleSchemas>,
    /// Modules directly visible in lexical scope (e.g. `std`, inline REPL modules).
    pub open_modules: BTreeMap<String, Arc<ModuleGrammarSchemas>>,
    /// Sibling file modules reachable only through an explicit `use <name>...` import.
    pub hidden_modules: BTreeMap<String, Arc<ModuleGrammarSchemas>>,
}

impl ExternalModuleGrammars {
    pub(crate) fn is_empty(&self) -> bool {
        self.open_grammars.is_empty()
            && self.open_modules.is_empty()
            && self.hidden_modules.is_empty()
    }
}

#[inline]
fn sha_update_len_prefixed(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

/// Content-addressed 256-bit identity of a compiled KikkoScript module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub [u8; 32]);

impl ModuleId {
    /// Sentinel identity for inline `module do ... end` expressions compiled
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

    /// Derives a stable logical provenance identity from a module's canonical
    /// tree path, file-module visibility mode, and built-in std flag without
    /// mixing source-body bytes or dependency implementation hashes.
    ///
    /// Used for nominal type/record qualification, deterministic cross-module
    /// [`EffectTag::id`] derivation, `impl` coherence origins, and hidden
    /// export origin tags so editing a private function body preserves the
    /// module's compiler-observable [`InterfaceHash`].
    pub fn provenance_for(
        canonical_name: &str,
        as_file_module: bool,
        is_builtin_std: bool,
    ) -> Self {
        let segments: Vec<&str> = if canonical_name.is_empty() {
            Vec::new()
        } else {
            canonical_name.split('.').collect()
        };
        Self::provenance_for_segments(&segments, as_file_module, is_builtin_std)
    }

    /// Derives a stable logical provenance identity from an explicit list of
    /// module path segments (length-prefixed so a segment containing `.` can
    /// never collide with nested segments), file-module visibility mode, and
    /// built-in std flag.
    pub fn provenance_for_segments(
        segments: &[&str],
        as_file_module: bool,
        is_builtin_std: bool,
    ) -> Self {
        let mut h = Sha256::new();
        sha_update_len_prefixed(&mut h, b"kikkoscript-module-provenance-v2");
        h.update(&(segments.len() as u64).to_le_bytes());
        for seg in segments {
            sha_update_len_prefixed(&mut h, seg.as_bytes());
        }
        h.update(&[u8::from(as_file_module), u8::from(is_builtin_std)]);
        let mut digest = h.finalize_bytes();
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
        format_hex_32(&self.0)
    }
}

fn format_hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Canonical 256-bit SHA-256 digest covering every compiler-observable field
/// of a [`ModuleInterface`] (used for early-cutoff incremental compilation).
///
/// Editing a private function body in a dependency module changes its
/// implementation [`ModuleId`] while keeping its [`InterfaceHash`] identical,
/// allowing downstream dependents to hit [`ModuleCache`] without recompiling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InterfaceHash(pub [u8; 32]);

impl InterfaceHash {
    /// Zero sentinel used only prior to finalizing a [`ModuleInterface`].
    pub const EMPTY: InterfaceHash = InterfaceHash([0u8; 32]);

    /// Formats this interface digest as a lowercase 64-character hex string.
    pub fn to_hex(&self) -> String {
        format_hex_32(&self.0)
    }
}

/// Early-cutoff compilation cache key derived from a module's own source bytes,
/// compilation flags, and its dependencies' [`InterfaceHash`]es (rather than
/// dependency implementation [`ModuleId`]s).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct CompileKey(pub [u8; 32]);

impl CompileKey {
    /// Computes a deterministic SHA-256 [`CompileKey`] covering schema version,
    /// canonical name, compile flags, source text, ordered dependency
    /// [`InterfaceHash`]es, and optional extra fingerprint bytes.
    pub(crate) fn compute(
        canonical_name: &str,
        source_bytes: &[u8],
        dep_interface_hashes: &[(&str, InterfaceHash)],
        as_file_module: bool,
        allow_user_macros: bool,
        is_builtin_std: bool,
        extra_fingerprint: &[u8],
    ) -> Self {
        let mut h = Sha256::new();
        sha_update_len_prefixed(&mut h, b"kikkoscript-compile-key-v1");
        sha_update_len_prefixed(&mut h, MODULE_ID_SCHEMA_TAG);
        sha_update_len_prefixed(&mut h, canonical_name.as_bytes());
        h.update(&[
            u8::from(as_file_module),
            u8::from(allow_user_macros),
            u8::from(is_builtin_std),
        ]);
        sha_update_len_prefixed(&mut h, source_bytes);
        h.update(&(dep_interface_hashes.len() as u64).to_le_bytes());
        for (dep_name, dep_hash) in dep_interface_hashes {
            sha_update_len_prefixed(&mut h, dep_name.as_bytes());
            h.update(&dep_hash.0);
        }
        sha_update_len_prefixed(&mut h, extra_fingerprint);
        CompileKey(h.finalize_bytes())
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
            TypeExpr::InferIntersection => {
                unreachable!("TypeExpr::InferIntersection cannot appear in portable type expressions")
            }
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

/// Maximum nesting depth permitted for a Variant A constant record field default.
pub(crate) const MAX_RECORD_DEFAULT_DEPTH: usize = 32;

/// Maximum total value/constructor node count permitted for a single Variant A
/// constant record field default (including expanded nested record defaults).
pub(crate) const MAX_RECORD_DEFAULT_NODES: usize = 512;

/// Pure, portable, symbol-free and span-free compile-time constant expression
/// allowed as a Variant A nominal `record` field default value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortableConst {
    Unit,
    Bool(bool),
    Int(i64),
    /// Canonical IEEE-754 bit pattern (any NaN normalized to quiet NaN `0x7ff8_0000_0000_0000`).
    FloatBits(u64),
    Rat(crate::common::Rat),
    String(String),
    Keyword(String),
    BytesEmpty,
    Tuple(Vec<PortableConst>),
    List(Vec<PortableConst>),
    Map(Vec<(PortableConst, PortableConst)>),
    Set(Vec<PortableConst>),
    /// Nullary non-opaque, contract-free ADT constructor (`None`, `Fs-File`).
    Label(String),
    /// Applied non-opaque, contract-free ADT constructor (`Some 0`, `Cwd-Path "."`,
    /// `Stdin-Bytes (bytes-empty ())`).
    CtorApp(String, Box<PortableConst>),
    /// Non-opaque, contract-free ADT struct-variant constructor (`Circle { radius = 1.0 }`).
    StructVariant(String, Vec<(String, PortableConst)>),
    /// Nested non-opaque, contract-free nominal record (`Inner { a = 1, b = "x" }`,
    /// with any nested `, ..` defaults already expanded into explicit fields).
    NominalRecord(String, Vec<(String, PortableConst)>),
}

impl PortableConst {
    /// Canonicalizes an `f64` into deterministic [`PortableConst::FloatBits`].
    #[inline]
    pub fn float(f: f64) -> Self {
        Self::FloatBits(if f.is_nan() {
            0x7ff8_0000_0000_0000
        } else {
            f.to_bits()
        })
    }

    /// Computes maximum nesting depth of this constant tree, stopping once `limit` is exceeded.
    pub(crate) fn max_depth_capped(&self, limit: usize) -> usize {
        let mut max_d = 0usize;
        let mut stack: Vec<(&PortableConst, usize)> = vec![(self, 0)];
        while let Some((cur, d)) = stack.pop() {
            if d > max_d {
                max_d = d;
                if max_d > limit {
                    return max_d;
                }
            }
            let next_d = d.saturating_add(1);
            match cur {
                Self::Unit
                | Self::Bool(_)
                | Self::Int(_)
                | Self::FloatBits(_)
                | Self::Rat(_)
                | Self::String(_)
                | Self::Keyword(_)
                | Self::BytesEmpty
                | Self::Label(_) => {}
                Self::Tuple(xs) | Self::List(xs) | Self::Set(xs) => {
                    for x in xs {
                        stack.push((x, next_d));
                    }
                }
                Self::Map(kvs) => {
                    for (k, v) in kvs {
                        stack.push((k, next_d));
                        stack.push((v, next_d));
                    }
                }
                Self::CtorApp(_, inner) => {
                    stack.push((inner, next_d));
                }
                Self::StructVariant(_, fs) | Self::NominalRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push((v, next_d));
                    }
                }
            }
        }
        max_d
    }

    /// Computes bounded structural + string cost for module/session export budgets.
    pub(crate) fn cost_capped(&self, cap: usize) -> usize {
        let mut cost = 0usize;
        let mut stack: Vec<&PortableConst> = vec![self];
        while let Some(cur) = stack.pop() {
            let own = match cur {
                Self::String(s) | Self::Keyword(s) | Self::Label(s) => {
                    1usize.saturating_add(s.len() / 64)
                }
                Self::CtorApp(name, _) => 1usize.saturating_add(name.len() / 64),
                Self::StructVariant(name, fs) | Self::NominalRecord(name, fs) => {
                    let mut c = 1usize.saturating_add(name.len() / 64);
                    for (k, _) in fs {
                        c = c.saturating_add(1).saturating_add(k.len() / 64);
                        if cost.saturating_add(c) > cap {
                            return cap.saturating_add(1);
                        }
                    }
                    c
                }
                _ => 1,
            };
            cost = cost.saturating_add(own);
            if cost > cap {
                return cost;
            }
            match cur {
                Self::Unit
                | Self::Bool(_)
                | Self::Int(_)
                | Self::FloatBits(_)
                | Self::Rat(_)
                | Self::String(_)
                | Self::Keyword(_)
                | Self::BytesEmpty
                | Self::Label(_) => {}
                Self::Tuple(xs) | Self::List(xs) | Self::Set(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                Self::Map(kvs) => {
                    for (k, v) in kvs {
                        stack.push(k);
                        stack.push(v);
                    }
                }
                Self::CtorApp(_, inner) => {
                    stack.push(inner);
                }
                Self::StructVariant(_, fs) | Self::NominalRecord(_, fs) => {
                    for (_, v) in fs {
                        stack.push(v);
                    }
                }
            }
        }
        cost
    }
}

/// Portable nominal record definition (`record Name a = { ... } [where ...]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableRecordDef {
    pub name: String,
    pub qualified_name: String,
    pub param_count: usize,
    pub fields: Vec<(String, PortableTypeExpr)>,
    pub defaults: BTreeMap<String, PortableConst>,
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

impl PortableTypeDef {
    /// Returns the canonical provenance-qualified name of this portable type definition.
    pub(crate) fn qualified_name(&self) -> &str {
        match self {
            PortableTypeDef::Adt(adt) => &adt.qualified_name,
            PortableTypeDef::Record(rec) => &rec.qualified_name,
            PortableTypeDef::Alias { qualified_name, .. }
            | PortableTypeDef::Contract { qualified_name, .. } => qualified_name,
        }
    }
}

/// Precomputed immutable summary of trait methods, constrained functions, and
/// boundary contracts exported by a [`ModuleInterface`] and its nested
/// submodules, avoiding per-compilation `HashSet` allocations on warm compiles.
#[derive(Debug, Clone, Default)]
pub(crate) struct ElabNamesSummary {
    /// Top-level trait method names and constrained value names exposed when
    /// this module is opened directly into root lexical scope.
    pub open_names: HashSet<String>,
    /// Trait method and constrained value names exposed on nested submodules
    /// (matched against `Base::Field(_, field)` and record patterns).
    pub nested_field_names: HashSet<String>,
    /// Contract type names across this module and all nested submodules.
    pub contract_names: HashSet<String>,
    /// `true` if this module or any nested submodule exports or hosts any
    /// boundary contract (including nominal record `where` contracts).
    pub has_contracts: bool,
    /// `true` if this module or any nested submodule exports any non-prelude
    /// `impl Eq` requiring static `==`/`!=` elaboration even under unchecked compilation.
    pub has_custom_eq_impls: bool,
    /// `true` if this module or any nested submodule exports any traits,
    /// `impl`s, constrained schemes, or boundary contracts.
    pub has_traits_or_contracts: bool,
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
    pub constraints: Vec<(String, Vec<usize>, ConstraintEffect, EqSigFilter)>,
    pub dict_field_name: String,
    pub origin: (ModuleId, String),
    /// `true` when any method body in this `impl` executes a dynamic escape
    /// operation (`raise`, `warn`, `k.restart`, `k.try-restart`, or a sink
    /// call) so call sites propagate local-effect escape tracking.
    pub has_escape_sink: bool,
    /// `true` when this `impl` is a canonical built-in `Eq` implementation from
    /// authenticated prelude/stdlib whose runtime semantics match `Opcode::Equal`
    /// whenever all of its sub-dictionaries are also canonical.
    pub is_canonical_eq: bool,
    /// `true` when this `impl` was defined against a canonical `trait Eq`
    /// (`trait Eq[a] = do eq :: a -> a -> Bool end` with pure arrows), allowing
    /// `==` / `!=` / `~~` to dispatch to it even if `trait Eq` is later shadowed.
    pub has_canonical_eq_sig: bool,
}

/// Portable trait, impl, contract, and type export table for a compiled module.
#[derive(Debug, Clone, Default)]
pub struct PortableTraitExports {
    pub traits: BTreeMap<String, PortableTraitDef>,
    pub backing_traits: BTreeMap<String, PortableTraitDef>,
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
    /// Early-cutoff compilation key derived from source bytes, compile flags,
    /// and dependency [`InterfaceHash`]es (used as the primary [`ModuleCache`] key).
    pub(crate) compile_key: CompileKey,
    /// Canonical SHA-256 digest of every compiler-observable field of this
    /// interface (independent of private implementation bodies and raw
    /// dependency implementation [`ModuleId`]s).
    pub interface_hash: InterfaceHash,
    pub canonical_name: String,
    /// Ordered runtime argument dependencies expected by [`CompiledModule::init_lambda`].
    pub(crate) dep_order: Vec<(String, ModuleId)>,
    /// Exported compile-time hygienic macros.
    pub(crate) macros: MacroModule,
    /// Export layout for `Hoister` wildcard and type-only `use` resolution.
    pub(crate) shape: Arc<PortableModuleShape>,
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
    /// Rigid `..record` dynamic record row variables narrowed by `is-record` on
    /// `Top` that appear free in exported schemes and must be re-imported as
    /// `SkolemField`s rather than `UnboundField`s.
    pub(crate) free_dynamic_record_rows: BTreeSet<RowVarId>,
    /// Exported top-level / `@pub` types (opaque types already `sealed: true`
    /// when compiled as a file/`@pub` module).
    pub(crate) type_exports: BTreeMap<String, (PortableTypeDef, Vec<(String, String)>)>,
    /// Exported traits, method maps, contracts, and origin-tagged impls.
    pub(crate) trait_exports: PortableTraitExports,
    /// Hidden runtime contract definitions (keyed by canonical `qualified_name`)
    /// needed to check exported aliases, ADTs, or derived contracts whose
    /// underlying contract type is private to this module or a private submodule.
    pub(crate) internal_contract_defs: BTreeMap<String, PortableTypeDef>,
    /// Private nominal type definitions (keyed by canonical `qualified_name`)
    /// referenced in exported value, effect, type, or trait signatures so
    /// consumers register canonical definitions and exact parameter variance
    /// without exposing private type names or unsealing opaque types.
    pub(crate) internal_nominal_defs: BTreeMap<String, PortableTypeDef>,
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
    /// Exported static grammar rule schemas (keyed by exported grammar binding
    /// name and strictly filtered to `value_schemes`) enabling cross-module
    /// `actions Name for Grammar` and `..Grammar` spreads.
    pub(crate) grammar_schemas: BTreeMap<String, GrammarRuleSchemas>,
    /// Precomputed elaboration name summary for O(1) warm-compile checks.
    pub(crate) elab_summary: ElabNamesSummary,
    /// Concrete effects inferred for this module's top-level initialization.
    pub(crate) init_effects: BTreeSet<EffectTag>,
    /// `true` iff initializing this module has zero top-level `mut` bindings,
    /// zero top-level `effect` declarations, and zero effectful top-level calls.
    pub is_pure_init: bool,
    /// `true` iff initializing this module (or any transitive submodule)
    /// allocates a module-level `mut` binding directly or executes a call or
    /// effectful expression at module initialization while this module or any
    /// transitive dependency exposes an escaping `mut` factory.
    pub has_module_init_mut: bool,
    /// `true` iff this module (or any transitive dependency or nested
    /// submodule) defines a lambda whose allocated `mut` binding can escape
    /// via a nested lambda, inline module, or continuation handle.
    pub has_escaping_mut_factory: bool,
    /// `true` iff this module originated from authenticated built-in prelude / `std.*`.
    pub is_builtin_std: bool,
}

#[derive(Default)]
struct ModuleAlphaEnv {
    free_ty_map: HashMap<TyVarId, u32>,
    free_ty_order: Vec<TyVarId>,
    free_row_map: HashMap<RowVarId, u32>,
    free_row_order: Vec<RowVarId>,
}

impl ModuleAlphaEnv {
    #[inline]
    fn intern_ty(&mut self, v: TyVarId) -> u32 {
        if let Some(&idx) = self.free_ty_map.get(&v) {
            idx
        } else {
            let idx = self.free_ty_order.len() as u32;
            self.free_ty_map.insert(v, idx);
            self.free_ty_order.push(v);
            idx
        }
    }

    #[inline]
    fn intern_row(&mut self, rv: RowVarId) -> u32 {
        if let Some(&idx) = self.free_row_map.get(&rv) {
            idx
        } else {
            let idx = self.free_row_order.len() as u32;
            self.free_row_map.insert(rv, idx);
            self.free_row_order.push(rv);
            idx
        }
    }
}

struct SchemeAlphaEnv<'a> {
    bound_ty_kinds: HashMap<TyVarId, VarKind>,
    bound_row_set: HashSet<RowVarId>,
    local_ty_map: HashMap<TyVarId, u32>,
    local_ty_order: Vec<TyVarId>,
    local_row_map: HashMap<RowVarId, u32>,
    local_row_order: Vec<RowVarId>,
    free: &'a mut ModuleAlphaEnv,
}

impl<'a> SchemeAlphaEnv<'a> {
    fn hash_ty_var(&mut self, v: TyVarId, h: &mut Sha256) {
        if self.bound_ty_kinds.contains_key(&v) {
            let idx = if let Some(&i) = self.local_ty_map.get(&v) {
                i
            } else {
                let i = self.local_ty_order.len() as u32;
                self.local_ty_map.insert(v, i);
                self.local_ty_order.push(v);
                i
            };
            h.update(&[0u8]);
            h.update(&idx.to_le_bytes());
        } else {
            let idx = self.free.intern_ty(v);
            h.update(&[1u8]);
            h.update(&idx.to_le_bytes());
        }
    }

    fn hash_row_var(&mut self, rv: RowVarId, h: &mut Sha256) {
        if self.bound_row_set.contains(&rv) {
            let idx = if let Some(&i) = self.local_row_map.get(&rv) {
                i
            } else {
                let i = self.local_row_order.len() as u32;
                self.local_row_map.insert(rv, i);
                self.local_row_order.push(rv);
                i
            };
            h.update(&[0u8]);
            h.update(&idx.to_le_bytes());
        } else {
            let idx = self.free.intern_row(rv);
            h.update(&[1u8]);
            h.update(&idx.to_le_bytes());
        }
    }
}

#[inline]
fn hash_var_kind(k: VarKind, h: &mut Sha256) {
    let tag: u8 = match k {
        VarKind::Any => 0,
        VarKind::Seq => 1,
        VarKind::Numeric => 2,
        VarKind::Fractional => 3,
        VarKind::DeepMergeClosed => 4,
    };
    h.update(&[tag]);
}

#[inline]
fn hash_effect_tag(tag: &EffectTag, h: &mut Sha256) {
    let EffectTag { id, name } = tag;
    h.update(&id.to_le_bytes());
    sha_update_len_prefixed(h, name.as_bytes());
}

#[inline]
fn hash_singleton_ty(s: &SingletonTy, h: &mut Sha256) {
    match s {
        SingletonTy::Bool(b) => h.update(&[0u8, u8::from(*b)]),
        SingletonTy::Int(n) => {
            h.update(&[1u8]);
            h.update(&n.to_le_bytes());
        }
        SingletonTy::String(st) => {
            h.update(&[2u8]);
            sha_update_len_prefixed(h, st.as_bytes());
        }
        SingletonTy::Keyword(kw) => {
            h.update(&[3u8]);
            sha_update_len_prefixed(h, kw.as_bytes());
        }
    }
}

fn hash_ty_with_vars<FTy, FRow>(
    ty: &Ty,
    h: &mut Sha256,
    on_ty_var: &mut FTy,
    on_row_var: &mut FRow,
) where
    FTy: FnMut(TyVarId, &mut Sha256),
    FRow: FnMut(RowVarId, &mut Sha256),
{
    match ty {
        Ty::Unit => h.update(&[0u8]),
        Ty::Int => h.update(&[1u8]),
        Ty::Float => h.update(&[2u8]),
        Ty::Rat => h.update(&[3u8]),
        Ty::Bool => h.update(&[4u8]),
        Ty::String => h.update(&[5u8]),
        Ty::Keyword => h.update(&[6u8]),
        Ty::Bytes => h.update(&[7u8]),
        Ty::FloatArray => h.update(&[8u8]),
        Ty::Regex => h.update(&[9u8]),
        Ty::Never => h.update(&[10u8]),
        Ty::Singleton(s) => {
            h.update(&[11u8]);
            hash_singleton_ty(s, h);
        }
        Ty::Neg(inner) => {
            h.update(&[12u8]);
            hash_ty_with_vars(inner, h, on_ty_var, on_row_var);
        }
        Ty::Intersection(xs) => {
            h.update(&[13u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_with_vars(x, h, on_ty_var, on_row_var);
            }
        }
        Ty::Var(v) => {
            h.update(&[14u8]);
            on_ty_var(*v, h);
        }
        Ty::Tuple(xs) => {
            h.update(&[15u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_with_vars(x, h, on_ty_var, on_row_var);
            }
        }
        Ty::List(inner) => {
            h.update(&[16u8]);
            hash_ty_with_vars(inner, h, on_ty_var, on_row_var);
        }
        Ty::Map(k, v) => {
            h.update(&[17u8]);
            hash_ty_with_vars(k, h, on_ty_var, on_row_var);
            hash_ty_with_vars(v, h, on_ty_var, on_row_var);
        }
        Ty::Set(inner) => {
            h.update(&[18u8]);
            hash_ty_with_vars(inner, h, on_ty_var, on_row_var);
        }
        Ty::Function { arg, ret, effect } => {
            h.update(&[19u8]);
            hash_ty_with_vars(arg, h, on_ty_var, on_row_var);
            hash_ty_with_vars(ret, h, on_ty_var, on_row_var);
            hash_effect_row_with_vars(effect, h, on_row_var);
        }
        Ty::Record(row) => {
            h.update(&[20u8]);
            hash_field_row_with_vars(row, h, on_ty_var, on_row_var);
        }
        Ty::Variant(row) => {
            h.update(&[21u8]);
            hash_field_row_with_vars(row, h, on_ty_var, on_row_var);
        }
        Ty::Named(qname, args) => {
            h.update(&[22u8]);
            sha_update_len_prefixed(h, qname.as_bytes());
            h.update(&(args.len() as u64).to_le_bytes());
            for a in args {
                hash_ty_with_vars(a, h, on_ty_var, on_row_var);
            }
        }
        Ty::EffectHandle { tag, arg, ret } => {
            h.update(&[23u8]);
            hash_effect_tag(tag, h);
            hash_ty_with_vars(arg, h, on_ty_var, on_row_var);
            hash_ty_with_vars(ret, h, on_ty_var, on_row_var);
        }
        Ty::Skolem(id, name) => {
            h.update(&[24u8]);
            h.update(&id.to_le_bytes());
            sha_update_len_prefixed(h, name.as_bytes());
        }
        Ty::Union(xs) => {
            h.update(&[25u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_with_vars(x, h, on_ty_var, on_row_var);
            }
        }
        // `Ty` is `#[non_exhaustive]` in `kikkoscript-common`.
        _ => {
            h.update(&[255u8]);
            let rendered = format!("{}", ty);
            sha_update_len_prefixed(h, rendered.as_bytes());
        }
    }
}

fn hash_field_row_with_vars<FTy, FRow>(
    row: &FieldRow,
    h: &mut Sha256,
    on_ty_var: &mut FTy,
    on_row_var: &mut FRow,
) where
    FTy: FnMut(TyVarId, &mut Sha256),
    FRow: FnMut(RowVarId, &mut Sha256),
{
    let (fields, tail) = row.flatten();
    h.update(&(fields.len() as u64).to_le_bytes());
    for (label, fty) in &fields {
        sha_update_len_prefixed(h, label.as_bytes());
        hash_ty_with_vars(fty, h, on_ty_var, on_row_var);
    }
    match tail {
        None => h.update(&[0u8]),
        Some(rv) => {
            h.update(&[1u8]);
            on_row_var(rv, h);
        }
    }
}

fn hash_effect_row_with_vars<FRow>(row: &EffectRow, h: &mut Sha256, on_row_var: &mut FRow)
where
    FRow: FnMut(RowVarId, &mut Sha256),
{
    let (tags, tail) = row.flatten();
    h.update(&(tags.len() as u64).to_le_bytes());
    for tag in &tags {
        hash_effect_tag(tag, h);
    }
    match tail {
        None => h.update(&[0u8]),
        Some(rv) => {
            h.update(&[1u8]);
            on_row_var(rv, h);
        }
    }
}

fn hash_ty_alpha(ty: &Ty, senv: &mut SchemeAlphaEnv<'_>, h: &mut Sha256) {
    // Pass `senv` via two disjoint closures by routing through an explicit
    // iterative/recursive helper on `SchemeAlphaEnv`.
    hash_ty_alpha_inner(ty, senv, h);
}

fn hash_ty_alpha_inner(ty: &Ty, senv: &mut SchemeAlphaEnv<'_>, h: &mut Sha256) {
    match ty {
        Ty::Unit => h.update(&[0u8]),
        Ty::Int => h.update(&[1u8]),
        Ty::Float => h.update(&[2u8]),
        Ty::Rat => h.update(&[3u8]),
        Ty::Bool => h.update(&[4u8]),
        Ty::String => h.update(&[5u8]),
        Ty::Keyword => h.update(&[6u8]),
        Ty::Bytes => h.update(&[7u8]),
        Ty::FloatArray => h.update(&[8u8]),
        Ty::Regex => h.update(&[9u8]),
        Ty::Never => h.update(&[10u8]),
        Ty::Singleton(s) => {
            h.update(&[11u8]);
            hash_singleton_ty(s, h);
        }
        Ty::Neg(inner) => {
            h.update(&[12u8]);
            hash_ty_alpha_inner(inner, senv, h);
        }
        Ty::Intersection(xs) => {
            h.update(&[13u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_alpha_inner(x, senv, h);
            }
        }
        Ty::Var(v) => {
            h.update(&[14u8]);
            senv.hash_ty_var(*v, h);
        }
        Ty::Tuple(xs) => {
            h.update(&[15u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_alpha_inner(x, senv, h);
            }
        }
        Ty::List(inner) => {
            h.update(&[16u8]);
            hash_ty_alpha_inner(inner, senv, h);
        }
        Ty::Map(k, v) => {
            h.update(&[17u8]);
            hash_ty_alpha_inner(k, senv, h);
            hash_ty_alpha_inner(v, senv, h);
        }
        Ty::Set(inner) => {
            h.update(&[18u8]);
            hash_ty_alpha_inner(inner, senv, h);
        }
        Ty::Function { arg, ret, effect } => {
            h.update(&[19u8]);
            hash_ty_alpha_inner(arg, senv, h);
            hash_ty_alpha_inner(ret, senv, h);
            let (tags, tail) = effect.flatten();
            h.update(&(tags.len() as u64).to_le_bytes());
            for tag in &tags {
                hash_effect_tag(tag, h);
            }
            match tail {
                None => h.update(&[0u8]),
                Some(rv) => {
                    h.update(&[1u8]);
                    senv.hash_row_var(rv, h);
                }
            }
        }
        Ty::Record(row) => {
            h.update(&[20u8]);
            let (fields, tail) = row.flatten();
            h.update(&(fields.len() as u64).to_le_bytes());
            for (label, fty) in &fields {
                sha_update_len_prefixed(h, label.as_bytes());
                hash_ty_alpha_inner(fty, senv, h);
            }
            match tail {
                None => h.update(&[0u8]),
                Some(rv) => {
                    h.update(&[1u8]);
                    senv.hash_row_var(rv, h);
                }
            }
        }
        Ty::Variant(row) => {
            h.update(&[21u8]);
            let (fields, tail) = row.flatten();
            h.update(&(fields.len() as u64).to_le_bytes());
            for (label, fty) in &fields {
                sha_update_len_prefixed(h, label.as_bytes());
                hash_ty_alpha_inner(fty, senv, h);
            }
            match tail {
                None => h.update(&[0u8]),
                Some(rv) => {
                    h.update(&[1u8]);
                    senv.hash_row_var(rv, h);
                }
            }
        }
        Ty::Named(qname, args) => {
            h.update(&[22u8]);
            sha_update_len_prefixed(h, qname.as_bytes());
            h.update(&(args.len() as u64).to_le_bytes());
            for a in args {
                hash_ty_alpha_inner(a, senv, h);
            }
        }
        Ty::EffectHandle { tag, arg, ret } => {
            h.update(&[23u8]);
            hash_effect_tag(tag, h);
            hash_ty_alpha_inner(arg, senv, h);
            hash_ty_alpha_inner(ret, senv, h);
        }
        Ty::Skolem(id, name) => {
            h.update(&[24u8]);
            h.update(&id.to_le_bytes());
            sha_update_len_prefixed(h, name.as_bytes());
        }
        Ty::Union(xs) => {
            h.update(&[25u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_ty_alpha_inner(x, senv, h);
            }
        }
        // `Ty` is `#[non_exhaustive]` in `kikkoscript-common`.
        _ => {
            h.update(&[255u8]);
            let rendered = format!("{}", ty);
            sha_update_len_prefixed(h, rendered.as_bytes());
        }
    }
}

fn hash_record_constraint_alpha(
    rc: &RecordConstraint,
    senv: &mut SchemeAlphaEnv<'_>,
    h: &mut Sha256,
) {
    let RecordConstraint {
        fields,
        homogeneous,
    } = rc;
    h.update(&(fields.len() as u64).to_le_bytes());
    for (label, fty) in fields {
        sha_update_len_prefixed(h, label.as_bytes());
        hash_ty_alpha(fty, senv, h);
    }
    match homogeneous {
        None => h.update(&[0u8]),
        Some(hty) => {
            h.update(&[1u8]);
            hash_ty_alpha(hty, senv, h);
        }
    }
}

fn hash_ty_free_env(ty: &Ty, free: &mut ModuleAlphaEnv, h: &mut Sha256) {
    let mut senv = SchemeAlphaEnv {
        bound_ty_kinds: HashMap::new(),
        bound_row_set: HashSet::new(),
        local_ty_map: HashMap::new(),
        local_ty_order: Vec::new(),
        local_row_map: HashMap::new(),
        local_row_order: Vec::new(),
        free,
    };
    hash_ty_alpha(ty, &mut senv, h);
}

fn hash_record_constraint_free_env(
    rc: &RecordConstraint,
    free: &mut ModuleAlphaEnv,
    h: &mut Sha256,
) {
    let mut senv = SchemeAlphaEnv {
        bound_ty_kinds: HashMap::new(),
        bound_row_set: HashSet::new(),
        local_ty_map: HashMap::new(),
        local_ty_order: Vec::new(),
        local_row_map: HashMap::new(),
        local_row_order: Vec::new(),
        free,
    };
    hash_record_constraint_alpha(rc, &mut senv, h);
}

fn hash_scheme_alpha(scheme: &Scheme, free: &mut ModuleAlphaEnv, h: &mut Sha256) {
    let Scheme {
        ty_vars,
        row_vars,
        homogeneous_rows,
        lacks_rows,
        record_constraints,
        trait_bounds,
        escape_sink_ty_vars,
        escape_sink_row_vars,
        dynamic_record_rows,
        ty,
    } = scheme;

    let mut bound_ty_kinds: HashMap<TyVarId, VarKind> = HashMap::new();
    for &(v, k) in ty_vars {
        bound_ty_kinds.insert(v, k);
    }
    let mut bound_row_set: HashSet<RowVarId> = HashSet::new();
    for &rv in row_vars {
        bound_row_set.insert(rv);
    }

    let mut bound_rc_map: HashMap<TyVarId, &RecordConstraint> = HashMap::new();
    let mut extra_free_rc: Vec<(TyVarId, &RecordConstraint)> = Vec::new();
    for (v, rc) in record_constraints {
        if bound_ty_kinds.contains_key(v) {
            bound_rc_map.insert(*v, rc);
        } else {
            extra_free_rc.push((*v, rc));
        }
    }

    let mut bound_hom_map: HashMap<RowVarId, &Ty> = HashMap::new();
    let mut extra_free_hom: Vec<(RowVarId, &Ty)> = Vec::new();
    for (rv, hty) in homogeneous_rows {
        if bound_row_set.contains(rv) {
            bound_hom_map.insert(*rv, hty);
        } else {
            extra_free_hom.push((*rv, hty));
        }
    }

    let mut bound_lacks_map: HashMap<RowVarId, &BTreeSet<String>> = HashMap::new();
    let mut extra_free_lacks: Vec<(RowVarId, &BTreeSet<String>)> = Vec::new();
    for (rv, lacks) in lacks_rows {
        if bound_row_set.contains(rv) {
            bound_lacks_map.insert(*rv, lacks);
        } else {
            extra_free_lacks.push((*rv, lacks));
        }
    }

    let mut bound_esc_ty: HashSet<TyVarId> = HashSet::new();
    let mut extra_free_esc_ty: Vec<TyVarId> = Vec::new();
    for &v in escape_sink_ty_vars {
        if bound_ty_kinds.contains_key(&v) {
            bound_esc_ty.insert(v);
        } else {
            extra_free_esc_ty.push(v);
        }
    }

    let mut bound_esc_row: HashSet<RowVarId> = HashSet::new();
    let mut extra_free_esc_row: Vec<RowVarId> = Vec::new();
    for &rv in escape_sink_row_vars {
        if bound_row_set.contains(&rv) {
            bound_esc_row.insert(rv);
        } else {
            extra_free_esc_row.push(rv);
        }
    }

    let mut bound_dyn_row: HashSet<RowVarId> = HashSet::new();
    let mut extra_free_dyn_row: Vec<RowVarId> = Vec::new();
    for &rv in dynamic_record_rows {
        if bound_row_set.contains(&rv) {
            bound_dyn_row.insert(rv);
        } else {
            extra_free_dyn_row.push(rv);
        }
    }

    let mut senv = SchemeAlphaEnv {
        bound_ty_kinds,
        bound_row_set,
        local_ty_map: HashMap::new(),
        local_ty_order: Vec::new(),
        local_row_map: HashMap::new(),
        local_row_order: Vec::new(),
        free,
    };

    hash_ty_alpha(ty, &mut senv, h);

    // Trait bound order determines runtime dictionary parameter order.
    h.update(&(trait_bounds.len() as u64).to_le_bytes());
    for tb in trait_bounds {
        let TraitBound {
            trait_name,
            ty_vars: tb_vars,
            eff_var,
            eq_sig_filter,
        } = tb;
        sha_update_len_prefixed(h, trait_name.as_bytes());
        h.update(&(tb_vars.len() as u64).to_le_bytes());
        for &v in tb_vars {
            senv.hash_ty_var(v, h);
        }
        match eff_var {
            None => h.update(&[0u8]),
            Some(rv) => {
                h.update(&[1u8]);
                senv.hash_row_var(*rv, h);
            }
        }
        hash_eq_sig_filter(*eq_sig_filter, h);
    }

    let mut ti = 0usize;
    let mut ri = 0usize;
    while ti < senv.local_ty_order.len() || ri < senv.local_row_order.len() {
        while ti < senv.local_ty_order.len() {
            let v = senv.local_ty_order[ti];
            ti += 1;
            h.update(&[1u8]);
            hash_var_kind(senv.bound_ty_kinds[&v], h);
            h.update(&[u8::from(bound_esc_ty.contains(&v))]);
            match bound_rc_map.get(&v) {
                Some(rc) => {
                    h.update(&[1u8]);
                    hash_record_constraint_alpha(rc, &mut senv, h);
                }
                None => h.update(&[0u8]),
            }
        }
        while ri < senv.local_row_order.len() {
            let rv = senv.local_row_order[ri];
            ri += 1;
            h.update(&[2u8]);
            h.update(&[u8::from(bound_esc_row.contains(&rv))]);
            h.update(&[u8::from(bound_dyn_row.contains(&rv))]);
            match bound_hom_map.get(&rv) {
                Some(hty) => {
                    h.update(&[1u8]);
                    hash_ty_alpha(hty, &mut senv, h);
                }
                None => h.update(&[0u8]),
            }
            match bound_lacks_map.get(&rv) {
                Some(lacks) => {
                    h.update(&[1u8]);
                    h.update(&(lacks.len() as u64).to_le_bytes());
                    for k in lacks.iter() {
                        sha_update_len_prefixed(h, k.as_bytes());
                    }
                }
                None => h.update(&[0u8]),
            }
        }
    }
    h.update(&[0u8]);

    // Hash any unreferenced phantom quantified vars deterministically.
    let mut unref_ty: Vec<VarKind> = ty_vars
        .iter()
        .filter(|(v, _)| !senv.local_ty_map.contains_key(v))
        .map(|(_, k)| *k)
        .collect();
    unref_ty.sort();
    h.update(&(unref_ty.len() as u64).to_le_bytes());
    for k in unref_ty {
        hash_var_kind(k, h);
    }
    let unref_row_count = row_vars
        .iter()
        .filter(|rv| !senv.local_row_map.contains_key(rv))
        .count() as u64;
    h.update(&unref_row_count.to_le_bytes());

    // Hash any non-quantified constraint entries attached directly to the scheme.
    let mut free_rc_norm: Vec<(u32, &RecordConstraint)> = extra_free_rc
        .into_iter()
        .map(|(v, rc)| (senv.free.intern_ty(v), rc))
        .collect();
    free_rc_norm.sort_by_key(|(idx, _)| *idx);
    h.update(&(free_rc_norm.len() as u64).to_le_bytes());
    for (idx, rc) in free_rc_norm {
        h.update(&idx.to_le_bytes());
        hash_record_constraint_alpha(rc, &mut senv, h);
    }

    let mut free_hom_norm: Vec<(u32, &Ty)> = extra_free_hom
        .into_iter()
        .map(|(rv, hty)| (senv.free.intern_row(rv), hty))
        .collect();
    free_hom_norm.sort_by_key(|(idx, _)| *idx);
    h.update(&(free_hom_norm.len() as u64).to_le_bytes());
    for (idx, hty) in free_hom_norm {
        h.update(&idx.to_le_bytes());
        hash_ty_alpha(hty, &mut senv, h);
    }

    let mut free_lacks_norm: Vec<(u32, &BTreeSet<String>)> = extra_free_lacks
        .into_iter()
        .map(|(rv, lacks)| (senv.free.intern_row(rv), lacks))
        .collect();
    free_lacks_norm.sort_by_key(|(idx, _)| *idx);
    h.update(&(free_lacks_norm.len() as u64).to_le_bytes());
    for (idx, lacks) in free_lacks_norm {
        h.update(&idx.to_le_bytes());
        h.update(&(lacks.len() as u64).to_le_bytes());
        for k in lacks {
            sha_update_len_prefixed(h, k.as_bytes());
        }
    }

    let mut free_esc_ty_norm: Vec<u32> = extra_free_esc_ty
        .into_iter()
        .map(|v| senv.free.intern_ty(v))
        .collect();
    free_esc_ty_norm.sort_unstable();
    free_esc_ty_norm.dedup();
    h.update(&(free_esc_ty_norm.len() as u64).to_le_bytes());
    for idx in free_esc_ty_norm {
        h.update(&idx.to_le_bytes());
    }

    let mut free_esc_row_norm: Vec<u32> = extra_free_esc_row
        .into_iter()
        .map(|rv| senv.free.intern_row(rv))
        .collect();
    free_esc_row_norm.sort_unstable();
    free_esc_row_norm.dedup();
    h.update(&(free_esc_row_norm.len() as u64).to_le_bytes());
    for idx in free_esc_row_norm {
        h.update(&idx.to_le_bytes());
    }

    let mut free_dyn_row_norm: Vec<u32> = extra_free_dyn_row
        .into_iter()
        .map(|rv| senv.free.intern_row(rv))
        .collect();
    free_dyn_row_norm.sort_unstable();
    free_dyn_row_norm.dedup();
    h.update(&(free_dyn_row_norm.len() as u64).to_le_bytes());
    for idx in free_dyn_row_norm {
        h.update(&idx.to_le_bytes());
    }
}

fn hash_portable_effect_row(row: &PortableEffectRow, h: &mut Sha256) {
    let PortableEffectRow {
        tags,
        resolved_tags,
        tail,
    } = row;
    h.update(&(tags.len() as u64).to_le_bytes());
    for t in tags {
        sha_update_len_prefixed(h, t.as_bytes());
    }
    match resolved_tags {
        None => h.update(&[0u8]),
        Some(rtags) => {
            h.update(&[1u8]);
            h.update(&(rtags.len() as u64).to_le_bytes());
            for tag in rtags {
                hash_effect_tag(tag, h);
            }
        }
    }
    match tail {
        PortableEffectTail::Closed => h.update(&[0u8]),
        PortableEffectTail::OpenVar(v) => {
            h.update(&[1u8]);
            h.update(&v.to_le_bytes());
        }
    }
}

fn hash_portable_type_expr(pte: &PortableTypeExpr, h: &mut Sha256) {
    match pte {
        PortableTypeExpr::Unit => h.update(&[0u8]),
        PortableTypeExpr::Int => h.update(&[1u8]),
        PortableTypeExpr::Float => h.update(&[2u8]),
        PortableTypeExpr::Bool => h.update(&[3u8]),
        PortableTypeExpr::String => h.update(&[4u8]),
        PortableTypeExpr::Wildcard => h.update(&[5u8]),
        PortableTypeExpr::Var(v) => {
            h.update(&[6u8]);
            h.update(&v.to_le_bytes());
        }
        PortableTypeExpr::Tuple(xs) => {
            h.update(&[7u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_type_expr(x, h);
            }
        }
        PortableTypeExpr::List(inner) => {
            h.update(&[8u8]);
            hash_portable_type_expr(inner, h);
        }
        PortableTypeExpr::Record { fields, open } => {
            h.update(&[9u8, u8::from(*open)]);
            h.update(&(fields.len() as u64).to_le_bytes());
            for (k, v) in fields {
                sha_update_len_prefixed(h, k.as_bytes());
                hash_portable_type_expr(v, h);
            }
        }
        PortableTypeExpr::Function { arg, ret, effects } => {
            h.update(&[10u8]);
            hash_portable_type_expr(arg, h);
            hash_portable_type_expr(ret, h);
            match effects {
                None => h.update(&[0u8]),
                Some(er) => {
                    h.update(&[1u8]);
                    hash_portable_effect_row(er, h);
                }
            }
        }
        PortableTypeExpr::Named(name, args) => {
            h.update(&[11u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            h.update(&(args.len() as u64).to_le_bytes());
            for a in args {
                hash_portable_type_expr(a, h);
            }
        }
        PortableTypeExpr::Never => h.update(&[12u8]),
        PortableTypeExpr::LitBool(b) => h.update(&[13u8, u8::from(*b)]),
        PortableTypeExpr::LitInt(n) => {
            h.update(&[14u8]);
            h.update(&n.to_le_bytes());
        }
        PortableTypeExpr::LitString(s) => {
            h.update(&[15u8]);
            sha_update_len_prefixed(h, s.as_bytes());
        }
        PortableTypeExpr::LitKeyword(k) => {
            h.update(&[16u8]);
            sha_update_len_prefixed(h, k.as_bytes());
        }
        PortableTypeExpr::Neg(inner) => {
            h.update(&[17u8]);
            hash_portable_type_expr(inner, h);
        }
        PortableTypeExpr::Union(xs) => {
            h.update(&[18u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_type_expr(x, h);
            }
        }
        PortableTypeExpr::Intersection(xs) => {
            h.update(&[19u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_type_expr(x, h);
            }
        }
        PortableTypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } => {
            h.update(&[20u8]);
            h.update(&(constraints.len() as u64).to_le_bytes());
            for c in constraints {
                let PortableTraitConstraint {
                    trait_name,
                    type_vars,
                    effect,
                } = c;
                sha_update_len_prefixed(h, trait_name.as_bytes());
                h.update(&(type_vars.len() as u64).to_le_bytes());
                for v in type_vars {
                    h.update(&v.to_le_bytes());
                }
                match effect {
                    None => h.update(&[0u8]),
                    Some(er) => {
                        h.update(&[1u8]);
                        hash_portable_effect_row(er, h);
                    }
                }
            }
            h.update(&(has_fields.len() as u64).to_le_bytes());
            for hf in has_fields {
                let PortableHasFieldsConstraint { var, fields } = hf;
                h.update(&var.to_le_bytes());
                h.update(&(fields.len() as u64).to_le_bytes());
                for (k, v) in fields {
                    sha_update_len_prefixed(h, k.as_bytes());
                    hash_portable_type_expr(v, h);
                }
            }
            hash_portable_type_expr(ty, h);
        }
    }
}

fn hash_portable_const(c: &PortableConst, h: &mut Sha256) {
    match c {
        PortableConst::Unit => h.update(&[0u8]),
        PortableConst::Bool(b) => h.update(&[1u8, u8::from(*b)]),
        PortableConst::Int(n) => {
            h.update(&[2u8]);
            h.update(&n.to_le_bytes());
        }
        PortableConst::FloatBits(bits) => {
            h.update(&[3u8]);
            h.update(&bits.to_le_bytes());
        }
        PortableConst::Rat(r) => {
            h.update(&[4u8]);
            h.update(&r.num().to_le_bytes());
            h.update(&r.den().to_le_bytes());
        }
        PortableConst::String(s) => {
            h.update(&[5u8]);
            sha_update_len_prefixed(h, s.as_bytes());
        }
        PortableConst::Keyword(k) => {
            h.update(&[6u8]);
            sha_update_len_prefixed(h, k.as_bytes());
        }
        PortableConst::BytesEmpty => h.update(&[7u8]),
        PortableConst::Tuple(xs) => {
            h.update(&[8u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_const(x, h);
            }
        }
        PortableConst::List(xs) => {
            h.update(&[9u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_const(x, h);
            }
        }
        PortableConst::Map(kvs) => {
            h.update(&[10u8]);
            h.update(&(kvs.len() as u64).to_le_bytes());
            for (k, v) in kvs {
                hash_portable_const(k, h);
                hash_portable_const(v, h);
            }
        }
        PortableConst::Set(xs) => {
            h.update(&[11u8]);
            h.update(&(xs.len() as u64).to_le_bytes());
            for x in xs {
                hash_portable_const(x, h);
            }
        }
        PortableConst::Label(name) => {
            h.update(&[12u8]);
            sha_update_len_prefixed(h, name.as_bytes());
        }
        PortableConst::CtorApp(name, inner) => {
            h.update(&[13u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            hash_portable_const(inner, h);
        }
        PortableConst::StructVariant(name, fields) => {
            h.update(&[14u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            h.update(&(fields.len() as u64).to_le_bytes());
            for (k, v) in fields {
                sha_update_len_prefixed(h, k.as_bytes());
                hash_portable_const(v, h);
            }
        }
        PortableConst::NominalRecord(name, fields) => {
            h.update(&[15u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            h.update(&(fields.len() as u64).to_le_bytes());
            for (k, v) in fields {
                sha_update_len_prefixed(h, k.as_bytes());
                hash_portable_const(v, h);
            }
        }
    }
}

#[inline]
fn hash_contract_kind(kind: ContractKind, h: &mut Sha256) {
    let tag: u8 = match kind {
        ContractKind::Fn => 0,
        ContractKind::Regex => 1,
    };
    h.update(&[tag]);
}

fn hash_portable_type_def(td: &PortableTypeDef, h: &mut Sha256) {
    match td {
        PortableTypeDef::Adt(adt) => {
            h.update(&[0u8]);
            let PortableAdtDef {
                name,
                qualified_name,
                param_count,
                constructors,
                ctor_order,
                is_opaque,
                sealed,
            } = adt;
            sha_update_len_prefixed(h, name.as_bytes());
            sha_update_len_prefixed(h, qualified_name.as_bytes());
            h.update(&(*param_count as u64).to_le_bytes());
            h.update(&[u8::from(*is_opaque), u8::from(*sealed)]);
            h.update(&(ctor_order.len() as u64).to_le_bytes());
            for cname in ctor_order {
                sha_update_len_prefixed(h, cname.as_bytes());
            }
            h.update(&(constructors.len() as u64).to_le_bytes());
            for (cname, payload) in constructors {
                sha_update_len_prefixed(h, cname.as_bytes());
                match payload {
                    None => h.update(&[0u8]),
                    Some(pte) => {
                        h.update(&[1u8]);
                        hash_portable_type_expr(pte, h);
                    }
                }
            }
        }
        PortableTypeDef::Record(rec) => {
            h.update(&[1u8]);
            let PortableRecordDef {
                name,
                qualified_name,
                param_count,
                fields,
                defaults,
                is_opaque,
                sealed,
                contract_field_name,
            } = rec;
            sha_update_len_prefixed(h, name.as_bytes());
            sha_update_len_prefixed(h, qualified_name.as_bytes());
            h.update(&(*param_count as u64).to_le_bytes());
            h.update(&[u8::from(*is_opaque), u8::from(*sealed)]);
            h.update(&(fields.len() as u64).to_le_bytes());
            for (fname, fte) in fields {
                sha_update_len_prefixed(h, fname.as_bytes());
                hash_portable_type_expr(fte, h);
            }
            h.update(&(defaults.len() as u64).to_le_bytes());
            for (fname, def_const) in defaults {
                sha_update_len_prefixed(h, fname.as_bytes());
                hash_portable_const(def_const, h);
            }
            match contract_field_name {
                None => h.update(&[0u8]),
                Some(cf) => {
                    h.update(&[1u8]);
                    sha_update_len_prefixed(h, cf.as_bytes());
                }
            }
        }
        PortableTypeDef::Alias {
            name,
            qualified_name,
            param_count,
            target,
        } => {
            h.update(&[2u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            sha_update_len_prefixed(h, qualified_name.as_bytes());
            h.update(&(*param_count as u64).to_le_bytes());
            hash_portable_type_expr(target, h);
        }
        PortableTypeDef::Contract {
            name,
            qualified_name,
            param_count,
            base,
            check_field_name,
            kind,
        } => {
            h.update(&[3u8]);
            sha_update_len_prefixed(h, name.as_bytes());
            sha_update_len_prefixed(h, qualified_name.as_bytes());
            h.update(&(*param_count as u64).to_le_bytes());
            hash_portable_type_expr(base, h);
            sha_update_len_prefixed(h, check_field_name.as_bytes());
            hash_contract_kind(*kind, h);
        }
    }
}

fn hash_portable_trait_def(td: &PortableTraitDef, h: &mut Sha256) {
    let PortableTraitDef {
        name,
        param_count,
        has_effect_param,
        methods,
    } = td;
    sha_update_len_prefixed(h, name.as_bytes());
    h.update(&(*param_count as u64).to_le_bytes());
    h.update(&[u8::from(*has_effect_param)]);
    h.update(&(methods.len() as u64).to_le_bytes());
    for (mname, mte) in methods {
        sha_update_len_prefixed(h, mname.as_bytes());
        hash_portable_type_expr(mte, h);
    }
}

fn hash_constraint_effect(ce: &ConstraintEffect, h: &mut Sha256) {
    match ce {
        ConstraintEffect::None => h.update(&[0u8]),
        ConstraintEffect::Pure => h.update(&[1u8]),
        ConstraintEffect::Param(idx) => {
            h.update(&[2u8]);
            h.update(&(*idx as u64).to_le_bytes());
        }
        ConstraintEffect::Concrete(tags) => {
            h.update(&[3u8]);
            h.update(&(tags.len() as u64).to_le_bytes());
            for tag in tags {
                hash_effect_tag(tag, h);
            }
        }
    }
}

fn hash_eq_sig_filter(filter: EqSigFilter, h: &mut Sha256) {
    let tag: u8 = match filter {
        EqSigFilter::Any => 0,
        EqSigFilter::CanonicalOnly => 1,
        EqSigFilter::NonCanonicalOnly => 2,
    };
    h.update(&[tag]);
}

fn hash_portable_impl_def(imp: &PortableImplDef, h: &mut Sha256) {
    let PortableImplDef {
        trait_name,
        param_count,
        target_template,
        effect_tags,
        effect_param_count,
        effect_tail_var,
        constraints,
        dict_field_name,
        origin,
        has_escape_sink,
        is_canonical_eq,
        has_canonical_eq_sig,
    } = imp;
    sha_update_len_prefixed(h, trait_name.as_bytes());
    h.update(&(*param_count as u64).to_le_bytes());
    hash_ty_with_vars(
        target_template,
        h,
        &mut |v, h| h.update(&(v.0 as u64).to_le_bytes()),
        &mut |rv, h| h.update(&(rv.0 as u64).to_le_bytes()),
    );
    h.update(&(effect_tags.len() as u64).to_le_bytes());
    for tag in effect_tags {
        hash_effect_tag(tag, h);
    }
    h.update(&(*effect_param_count as u64).to_le_bytes());
    match effect_tail_var {
        None => h.update(&[0u8]),
        Some(v) => {
            h.update(&[1u8]);
            h.update(&(*v as u64).to_le_bytes());
        }
    }
    h.update(&(constraints.len() as u64).to_le_bytes());
    for (cname, idxs, ce, eq_sig_filter) in constraints {
        sha_update_len_prefixed(h, cname.as_bytes());
        h.update(&(idxs.len() as u64).to_le_bytes());
        for &i in idxs {
            h.update(&(i as u64).to_le_bytes());
        }
        hash_constraint_effect(ce, h);
        hash_eq_sig_filter(*eq_sig_filter, h);
    }
    sha_update_len_prefixed(h, dict_field_name.as_bytes());
    h.update(&origin.0 .0);
    sha_update_len_prefixed(h, origin.1.as_bytes());
    h.update(&[
        u8::from(*has_escape_sink),
        u8::from(*is_canonical_eq),
        u8::from(*has_canonical_eq_sig),
    ]);
}

fn hash_portable_trait_exports(te: &PortableTraitExports, h: &mut Sha256) {
    let PortableTraitExports {
        traits,
        backing_traits,
        method_to_trait,
        impls,
        contracts,
        types,
    } = te;
    h.update(&(traits.len() as u64).to_le_bytes());
    for (k, td) in traits {
        sha_update_len_prefixed(h, k.as_bytes());
        hash_portable_trait_def(td, h);
    }
    h.update(&(backing_traits.len() as u64).to_le_bytes());
    for (k, td) in backing_traits {
        sha_update_len_prefixed(h, k.as_bytes());
        hash_portable_trait_def(td, h);
    }
    h.update(&(method_to_trait.len() as u64).to_le_bytes());
    for (k, (t, m)) in method_to_trait {
        sha_update_len_prefixed(h, k.as_bytes());
        sha_update_len_prefixed(h, t.as_bytes());
        sha_update_len_prefixed(h, m.as_bytes());
    }
    h.update(&(impls.len() as u64).to_le_bytes());
    for imp in impls {
        hash_portable_impl_def(imp, h);
    }
    h.update(&(contracts.len() as u64).to_le_bytes());
    for (k, (field, kind)) in contracts {
        sha_update_len_prefixed(h, k.as_bytes());
        sha_update_len_prefixed(h, field.as_bytes());
        hash_contract_kind(*kind, h);
    }
    h.update(&(types.len() as u64).to_le_bytes());
    for (k, (ptdef, ctors)) in types {
        sha_update_len_prefixed(h, k.as_bytes());
        hash_portable_type_def(ptdef, h);
        h.update(&(ctors.len() as u64).to_le_bytes());
        for (c, a) in ctors {
            sha_update_len_prefixed(h, c.as_bytes());
            sha_update_len_prefixed(h, a.as_bytes());
        }
    }
}

fn hash_portable_shape(shape: &PortableModuleShape, h: &mut Sha256) {
    let PortableModuleShape {
        exports,
        type_exports,
        internal_origins,
    } = shape;
    h.update(&(exports.len() as u64).to_le_bytes());
    for (name, sub) in exports {
        sha_update_len_prefixed(h, name.as_bytes());
        match sub {
            None => h.update(&[0u8]),
            Some(s) => {
                h.update(&[1u8]);
                hash_portable_shape(s, h);
            }
        }
    }
    h.update(&(type_exports.len() as u64).to_le_bytes());
    for tname in type_exports {
        sha_update_len_prefixed(h, tname.as_bytes());
    }
    h.update(&(internal_origins.len() as u64).to_le_bytes());
    for (fname, origin) in internal_origins {
        sha_update_len_prefixed(h, fname.as_bytes());
        sha_update_len_prefixed(h, origin.as_bytes());
    }
}

#[inline]
fn hash_rule_card(card: RuleCard, h: &mut Sha256) {
    let tag: u8 = match card {
        RuleCard::One => 0,
        RuleCard::ZeroOrOne => 1,
        RuleCard::Many => 2,
    };
    h.update(&[tag]);
}

fn hash_rule_schema(rs: &RuleSchema, h: &mut Sha256) {
    let RuleSchema {
        subrules,
        captures,
        has_proto_dispatch,
    } = rs;
    h.update(&[u8::from(*has_proto_dispatch)]);
    h.update(&(subrules.len() as u64).to_le_bytes());
    for (fname, (target, card)) in subrules {
        sha_update_len_prefixed(h, fname.as_bytes());
        sha_update_len_prefixed(h, target.as_bytes());
        hash_rule_card(*card, h);
    }
    h.update(&(captures.len() as u64).to_le_bytes());
    for (cname, card) in captures {
        sha_update_len_prefixed(h, cname.as_bytes());
        hash_rule_card(*card, h);
    }
}

impl ModuleInterface {
    /// Creates an empty interface with the given ID and canonical name.
    pub fn empty(id: ModuleId, canonical_name: impl Into<String>, is_builtin_std: bool) -> Self {
        let mut iface = ModuleInterface {
            id,
            compile_key: CompileKey(id.0),
            interface_hash: InterfaceHash::EMPTY,
            canonical_name: canonical_name.into(),
            dep_order: Vec::new(),
            macros: MacroModule::default(),
            shape: Arc::new(PortableModuleShape::default()),
            value_schemes: BTreeMap::new(),
            free_var_kinds: BTreeMap::new(),
            free_record_constraints: BTreeMap::new(),
            free_homogeneous_rows: BTreeMap::new(),
            free_lacks_rows: BTreeMap::new(),
            free_escape_sink_ty_vars: BTreeSet::new(),
            free_escape_sink_row_vars: BTreeSet::new(),
            free_dynamic_record_rows: BTreeSet::new(),
            type_exports: BTreeMap::new(),
            trait_exports: PortableTraitExports::default(),
            internal_contract_defs: BTreeMap::new(),
            internal_nominal_defs: BTreeMap::new(),
            effect_exports: BTreeMap::new(),
            effect_aliases: BTreeMap::new(),
            nested: BTreeMap::new(),
            std_map_path_exports: BTreeMap::new(),
            grammar_schemas: BTreeMap::new(),
            elab_summary: ElabNamesSummary::default(),
            init_effects: BTreeSet::new(),
            is_pure_init: true,
            has_module_init_mut: false,
            has_escaping_mut_factory: false,
            is_builtin_std,
        };
        iface.refresh_interface_hash();
        iface
    }

    /// Returns the precomputed canonical [`InterfaceHash`] of this module interface.
    #[inline]
    pub fn interface_hash(&self) -> InterfaceHash {
        self.interface_hash
    }

    /// Returns the ordered `(param_name, ModuleId)` dependencies required to
    /// initialize this compiled module.
    #[inline]
    pub fn dep_order(&self) -> &[(String, ModuleId)] {
        &self.dep_order
    }

    /// Computes a canonical SHA-256 [`InterfaceHash`] over every
    /// compiler-observable field of this [`ModuleInterface`] and all nested
    /// submodules, alpha-normalizing scheme and module-shared type/row
    /// variable IDs so edits to private implementation bodies preserve the
    /// digest identically.
    pub fn compute_interface_hash(&self) -> InterfaceHash {
        self.compute_interface_hash_inner(false)
    }

    fn compute_interface_hash_inner(&self, use_cached_detached: bool) -> InterfaceHash {
        let mut h = Sha256::new();
        sha_update_len_prefixed(&mut h, b"kikkoscript-interface-hash-v1");
        sha_update_len_prefixed(&mut h, MODULE_ID_SCHEMA_TAG);
        let mut free_env = ModuleAlphaEnv::default();
        self.hash_into_with_env(&mut free_env, true, use_cached_detached, &mut h);
        InterfaceHash(h.finalize_bytes())
    }

    /// Recomputes [`ModuleInterface::interface_hash`] bottom-up across nested
    /// submodules and this root interface in a single pass per detached subtree.
    pub(crate) fn refresh_interface_hash(&mut self) {
        for sub in self.nested.values_mut() {
            if sub.id == self.id || sub.interface_hash == InterfaceHash::EMPTY {
                sub.refresh_interface_hash();
            }
        }
        self.interface_hash = self.compute_interface_hash_inner(true);
    }

    /// Rebinds this interface's implementation [`ModuleId`] (including all
    /// same-unit nested submodules) and runtime `dep_order` on an early-cutoff
    /// [`ModuleCache`] hit while preserving `interface_hash` and `compile_key`.
    pub(crate) fn rebind_ids_for_cache_hit(
        &mut self,
        new_id: ModuleId,
        new_dep_order: Vec<(String, ModuleId)>,
    ) {
        let old_id = self.id;
        self.rebind_matching_id_recursive(old_id, new_id);
        self.dep_order = new_dep_order;
    }

    fn rebind_matching_id_recursive(&mut self, old_id: ModuleId, new_id: ModuleId) {
        if self.id == old_id {
            self.id = new_id;
            for sub in self.nested.values_mut() {
                sub.rebind_matching_id_recursive(old_id, new_id);
            }
        }
    }

    fn hash_into_with_env(
        &self,
        free_env: &mut ModuleAlphaEnv,
        is_unit_root: bool,
        use_cached_detached: bool,
        h: &mut Sha256,
    ) {
        // Exhaustive destructuring guarantees any newly added `ModuleInterface`
        // field produces a compile-time error until explicitly hashed or
        // justified as non-observable.
        let ModuleInterface {
            id: _,
            compile_key: _,
            interface_hash: _,
            dep_order: _,
            elab_summary: _,
            canonical_name,
            macros,
            shape,
            value_schemes,
            free_var_kinds,
            free_record_constraints,
            free_homogeneous_rows,
            free_lacks_rows,
            free_escape_sink_ty_vars,
            free_escape_sink_row_vars,
            free_dynamic_record_rows,
            type_exports,
            trait_exports,
            internal_contract_defs,
            internal_nominal_defs,
            effect_exports,
            effect_aliases,
            nested,
            std_map_path_exports,
            grammar_schemas,
            init_effects,
            is_pure_init,
            has_module_init_mut,
            has_escaping_mut_factory,
            is_builtin_std,
        } = self;

        sha_update_len_prefixed(h, canonical_name.as_bytes());
        h.update(&[
            u8::from(*is_builtin_std),
            u8::from(*is_pure_init),
            u8::from(*has_module_init_mut),
            u8::from(*has_escaping_mut_factory),
        ]);

        h.update(&(init_effects.len() as u64).to_le_bytes());
        for tag in init_effects {
            hash_effect_tag(tag, h);
        }

        macros.hash_into(h);
        hash_portable_shape(shape.as_ref(), h);

        h.update(&(value_schemes.len() as u64).to_le_bytes());
        for (name, scheme) in value_schemes {
            sha_update_len_prefixed(h, name.as_bytes());
            hash_scheme_alpha(scheme, free_env, h);
        }

        h.update(&(type_exports.len() as u64).to_le_bytes());
        for (name, (ptdef, ctors)) in type_exports {
            sha_update_len_prefixed(h, name.as_bytes());
            hash_portable_type_def(ptdef, h);
            h.update(&(ctors.len() as u64).to_le_bytes());
            for (c, a) in ctors {
                sha_update_len_prefixed(h, c.as_bytes());
                sha_update_len_prefixed(h, a.as_bytes());
            }
        }

        hash_portable_trait_exports(trait_exports, h);

        h.update(&(internal_contract_defs.len() as u64).to_le_bytes());
        for (qname, ptdef) in internal_contract_defs {
            sha_update_len_prefixed(h, qname.as_bytes());
            hash_portable_type_def(ptdef, h);
        }

        h.update(&(internal_nominal_defs.len() as u64).to_le_bytes());
        for (qname, ptdef) in internal_nominal_defs {
            sha_update_len_prefixed(h, qname.as_bytes());
            hash_portable_type_def(ptdef, h);
        }

        h.update(&(effect_exports.len() as u64).to_le_bytes());
        for (name, eff_exp) in effect_exports {
            let PortableEffectExport {
                tag,
                scheme,
                is_poly,
                is_builtin_std: eff_builtin,
            } = eff_exp;
            sha_update_len_prefixed(h, name.as_bytes());
            hash_effect_tag(tag, h);
            hash_scheme_alpha(scheme, free_env, h);
            h.update(&[u8::from(*is_poly), u8::from(*eff_builtin)]);
        }

        h.update(&(effect_aliases.len() as u64).to_le_bytes());
        for (aname, tags) in effect_aliases {
            sha_update_len_prefixed(h, aname.as_bytes());
            h.update(&(tags.len() as u64).to_le_bytes());
            for tag in tags {
                hash_effect_tag(tag, h);
            }
        }

        h.update(&(std_map_path_exports.len() as u64).to_le_bytes());
        for (name, &tag) in std_map_path_exports {
            sha_update_len_prefixed(h, name.as_bytes());
            h.update(&[tag]);
        }

        h.update(&(grammar_schemas.len() as u64).to_le_bytes());
        for (gname, rules) in grammar_schemas {
            sha_update_len_prefixed(h, gname.as_bytes());
            h.update(&(rules.len() as u64).to_le_bytes());
            for (rname, rs) in rules.iter() {
                sha_update_len_prefixed(h, rname.as_bytes());
                hash_rule_schema(rs, h);
            }
        }

        h.update(&(nested.len() as u64).to_le_bytes());
        for (sub_name, sub_iface) in nested {
            sha_update_len_prefixed(h, sub_name.as_bytes());
            if sub_iface.id == self.id {
                h.update(&[0u8]);
                sub_iface.hash_into_with_env(free_env, false, use_cached_detached, h);
            } else {
                h.update(&[1u8]);
                let sub_hash = if use_cached_detached
                    && sub_iface.interface_hash != InterfaceHash::EMPTY
                {
                    sub_iface.interface_hash
                } else {
                    sub_iface.compute_interface_hash()
                };
                h.update(&sub_hash.0);
            }
        }

        let has_local_free_tables = !free_var_kinds.is_empty()
            || !free_record_constraints.is_empty()
            || !free_homogeneous_rows.is_empty()
            || !free_lacks_rows.is_empty()
            || !free_escape_sink_ty_vars.is_empty()
            || !free_escape_sink_row_vars.is_empty()
            || !free_dynamic_record_rows.is_empty();

        if is_unit_root || has_local_free_tables {
            h.update(&[1u8]);
            // Drain reachable module-shared free variables in canonical first-seen order.
            let mut ti = 0usize;
            let mut ri = 0usize;
            while ti < free_env.free_ty_order.len() || ri < free_env.free_row_order.len() {
                while ti < free_env.free_ty_order.len() {
                    let v = free_env.free_ty_order[ti];
                    ti += 1;
                    h.update(&[1u8]);
                    match free_var_kinds.get(&v) {
                        Some(&k) => {
                            h.update(&[1u8]);
                            hash_var_kind(k, h);
                        }
                        None => h.update(&[0u8]),
                    }
                    h.update(&[u8::from(free_escape_sink_ty_vars.contains(&v))]);
                    match free_record_constraints.get(&v) {
                        Some(rc) => {
                            h.update(&[1u8]);
                            hash_record_constraint_free_env(rc, free_env, h);
                        }
                        None => h.update(&[0u8]),
                    }
                }
                while ri < free_env.free_row_order.len() {
                    let rv = free_env.free_row_order[ri];
                    ri += 1;
                    h.update(&[2u8]);
                    h.update(&[u8::from(free_escape_sink_row_vars.contains(&rv))]);
                    h.update(&[u8::from(free_dynamic_record_rows.contains(&rv))]);
                    match free_homogeneous_rows.get(&rv) {
                        Some(hty) => {
                            h.update(&[1u8]);
                            hash_ty_free_env(hty, free_env, h);
                        }
                        None => h.update(&[0u8]),
                    }
                    match free_lacks_rows.get(&rv) {
                        Some(lacks) => {
                            h.update(&[1u8]);
                            h.update(&(lacks.len() as u64).to_le_bytes());
                            for k in lacks {
                                sha_update_len_prefixed(h, k.as_bytes());
                            }
                        }
                        None => h.update(&[0u8]),
                    }
                }
            }
            h.update(&[0u8]);

            // Hash any unreached free-table entries (e.g. detached std bundle submodules).
            let mut unreached_ty: BTreeSet<TyVarId> = BTreeSet::new();
            for &v in free_var_kinds
                .keys()
                .chain(free_record_constraints.keys())
                .chain(free_escape_sink_ty_vars.iter())
            {
                if !free_env.free_ty_map.contains_key(&v) {
                    unreached_ty.insert(v);
                }
            }
            let mut unreached_row: BTreeSet<RowVarId> = BTreeSet::new();
            for &rv in free_homogeneous_rows
                .keys()
                .chain(free_lacks_rows.keys())
                .chain(free_escape_sink_row_vars.iter())
                .chain(free_dynamic_record_rows.iter())
            {
                if !free_env.free_row_map.contains_key(&rv) {
                    unreached_row.insert(rv);
                }
            }
            h.update(&(unreached_ty.len() as u64).to_le_bytes());
            for v in unreached_ty {
                match free_var_kinds.get(&v) {
                    Some(&k) => {
                        h.update(&[1u8]);
                        hash_var_kind(k, h);
                    }
                    None => h.update(&[0u8]),
                }
                h.update(&[u8::from(free_escape_sink_ty_vars.contains(&v))]);
                match free_record_constraints.get(&v) {
                    Some(rc) => {
                        h.update(&[1u8]);
                        hash_record_constraint_free_env(rc, free_env, h);
                    }
                    None => h.update(&[0u8]),
                }
            }
            h.update(&(unreached_row.len() as u64).to_le_bytes());
            for rv in unreached_row {
                h.update(&[u8::from(free_escape_sink_row_vars.contains(&rv))]);
                h.update(&[u8::from(free_dynamic_record_rows.contains(&rv))]);
                match free_homogeneous_rows.get(&rv) {
                    Some(hty) => {
                        h.update(&[1u8]);
                        hash_ty_free_env(hty, free_env, h);
                    }
                    None => h.update(&[0u8]),
                }
                match free_lacks_rows.get(&rv) {
                    Some(lacks) => {
                        h.update(&[1u8]);
                        h.update(&(lacks.len() as u64).to_le_bytes());
                        for k in lacks {
                            sha_update_len_prefixed(h, k.as_bytes());
                        }
                    }
                    None => h.update(&[0u8]),
                }
            }
        } else {
            h.update(&[0u8]);
        }
    }

    /// Recomputes [`ModuleInterface::elab_summary`] from this interface and its
    /// nested submodules. Called once when finalizing a [`ModuleInterface`].
    pub(crate) fn refresh_elab_summary(&mut self) {
        let mut summary = ElabNamesSummary::default();
        for method in self.trait_exports.method_to_trait.keys() {
            summary.open_names.insert(method.clone());
        }
        for def in self.trait_exports.traits.values() {
            for (method, _) in &def.methods {
                summary.open_names.insert(method.clone());
            }
        }
        for (name, sch) in &self.value_schemes {
            if !sch.trait_bounds.is_empty() {
                summary.open_names.insert(name.clone());
            }
        }
        for name in self.trait_exports.contracts.keys() {
            summary.contract_names.insert(name.clone());
            summary.has_contracts = true;
        }
        if !self.internal_contract_defs.is_empty() {
            summary.has_contracts = true;
        }
        for (name, (td, _)) in &self.type_exports {
            match td {
                PortableTypeDef::Contract { .. } => {
                    summary.contract_names.insert(name.clone());
                    summary.has_contracts = true;
                }
                PortableTypeDef::Record(r) if r.contract_field_name.is_some() => {
                    summary.contract_names.insert(name.clone());
                    summary.has_contracts = true;
                }
                _ => {}
            }
        }
        if !(self.is_builtin_std && self.canonical_name == "<prelude>")
            && self
                .trait_exports
                .impls
                .iter()
                .any(|imp| imp.trait_name == "Eq")
        {
            summary.has_custom_eq_impls = true;
        }
        summary.has_traits_or_contracts = !self.trait_exports.traits.is_empty()
            || !self.trait_exports.backing_traits.is_empty()
            || !self.trait_exports.impls.is_empty()
            || !summary.open_names.is_empty()
            || summary.has_contracts;
        for sub in self.nested.values() {
            summary
                .nested_field_names
                .extend(sub.elab_summary.open_names.iter().cloned());
            summary
                .nested_field_names
                .extend(sub.elab_summary.nested_field_names.iter().cloned());
            summary
                .contract_names
                .extend(sub.elab_summary.contract_names.iter().cloned());
            summary.has_contracts |= sub.elab_summary.has_contracts;
            summary.has_custom_eq_impls |= sub.elab_summary.has_custom_eq_impls;
            summary.has_traits_or_contracts |= sub.elab_summary.has_traits_or_contracts;
        }
        self.elab_summary = summary;
    }

    /// Returns `true` if this interface (or any nested submodule) exports any
    /// static grammar schemas.
    pub(crate) fn has_grammar_schemas(&self) -> bool {
        if !self.grammar_schemas.is_empty() {
            return true;
        }
        self.nested.values().any(|sub| sub.has_grammar_schemas())
    }

    /// Returns the sorted names of exported grammars declared on this module interface.
    pub fn exported_grammar_names(&self) -> Vec<&str> {
        self.grammar_schemas.keys().map(String::as_str).collect()
    }

    /// Returns `true` if this interface (or any nested submodule) exports any
    /// traits, `impl`s, or boundary contracts (including nominal record `where`
    /// contracts) requiring runtime dictionary/checker projection during elaboration.
    #[inline]
    pub fn has_traits_or_contracts(&self) -> bool {
        self.elab_summary.has_traits_or_contracts
    }
}

/// Separately compiled module artifact pairing its static [`ModuleInterface`]
/// with its parameterized, verifier-checked initializer bytecode and static
/// top-level initialization effects.
#[derive(Debug, Clone)]
pub struct CompiledModule {
    pub interface: ModuleInterface,
    /// Parameterized bytecode returning this module's export `Data::Record`:
    /// - 0 deps: takes `()`
    /// - 1 dep: takes `dep_0`
    /// - N deps: takes `(dep_0, ..., dep_{N-1})` in `interface.dep_order` order
    pub init_lambda: Arc<Lambda>,
    /// Concrete effects inferred for this module's top-level initialization.
    pub init_effects: BTreeSet<EffectTag>,
}

/// Content-addressed bounded in-memory cache of separately compiled
/// [`CompiledModule`]s keyed by early-cutoff [`CompileKey`] (source + compile
/// flags + dependency [`InterfaceHash`]es) with an auxiliary [`ModuleId`] index
/// for direct lookup.
#[derive(Debug, Clone)]
pub struct ModuleCache {
    /// Cached `(module, compiler_verified, generation)` entries keyed by
    /// [`CompileKey`]. Only artifacts produced internally by the compiler
    /// (`insert_verified`) carry `verified = true`; externally inserted
    /// artifacts via [`ModuleCache::insert`] are treated as unverified so
    /// `link_module_graph` always re-verifies them.
    entries: HashMap<CompileKey, (Arc<CompiledModule>, bool, u64)>,
    /// Secondary lookup index mapping implementation [`ModuleId`] to its
    /// primary [`CompileKey`].
    by_id: HashMap<ModuleId, CompileKey>,
    /// Bounded generational LRU queue of `(CompileKey, generation)` touches.
    order: alloc::collections::VecDeque<(CompileKey, u64)>,
    clock: u64,
    max_entries: usize,
    hits: usize,
    misses: usize,
    early_cutoff_hits: usize,
}

impl Default for ModuleCache {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleCache {
    /// Default maximum number of cached [`CompiledModule`] entries retained in
    /// memory before LRU eviction begins.
    pub const DEFAULT_MAX_ENTRIES: usize = 1024;

    /// Creates an empty [`ModuleCache`] with [`Self::DEFAULT_MAX_ENTRIES`].
    pub fn new() -> Self {
        Self::with_max_entries(Self::DEFAULT_MAX_ENTRIES)
    }

    /// Creates an empty [`ModuleCache`] bounded to at most `max_entries` cached
    /// compilation units.
    pub fn with_max_entries(max_entries: usize) -> Self {
        Self {
            entries: HashMap::new(),
            by_id: HashMap::new(),
            order: alloc::collections::VecDeque::new(),
            clock: 0,
            max_entries,
            hits: 0,
            misses: 0,
            early_cutoff_hits: 0,
        }
    }

    /// Returns the configured maximum number of cached entries.
    pub fn max_entries(&self) -> usize {
        self.max_entries
    }

    fn next_gen(&mut self) -> u64 {
        self.clock = self.clock.wrapping_add(1);
        self.clock
    }

    fn compact_order_if_needed(&mut self) {
        let cap = self.max_entries.saturating_mul(4).max(64);
        if self.order.len() > cap {
            self.order.retain(|(k, g)| {
                self.entries
                    .get(k)
                    .is_some_and(|(_, _, cur_gen)| *cur_gen == *g)
            });
        }
    }

    fn prune_by_id_if_needed(&mut self) {
        let cap = self.entries.len().saturating_mul(2).saturating_add(16);
        if self.by_id.len() > cap {
            self.by_id.retain(|_, k| self.entries.contains_key(k));
        }
    }

    fn evict_to_capacity(&mut self, incoming_key: &CompileKey) {
        if self.max_entries == 0 {
            self.entries.clear();
            self.by_id.clear();
            self.order.clear();
            return;
        }
        while !self.entries.contains_key(incoming_key) && self.entries.len() >= self.max_entries {
            let Some((evict_key, evict_gen)) = self.order.pop_front() else {
                // Fallback if `order` was somehow drained: evict one arbitrary key.
                if let Some(&k) = self.entries.keys().next() {
                    if let Some((evicted, _, _)) = self.entries.remove(&k) {
                        if self.by_id.get(&evicted.interface.id) == Some(&k) {
                            self.by_id.remove(&evicted.interface.id);
                        }
                    }
                } else {
                    break;
                }
                continue;
            };
            let is_live = self
                .entries
                .get(&evict_key)
                .is_some_and(|(_, _, cur_gen)| *cur_gen == evict_gen);
            if !is_live {
                continue;
            }
            if let Some((evicted, _, _)) = self.entries.remove(&evict_key) {
                if self.by_id.get(&evicted.interface.id) == Some(&evict_key) {
                    self.by_id.remove(&evicted.interface.id);
                }
            }
        }
        self.prune_by_id_if_needed();
    }

    fn insert_inner(&mut self, module: Arc<CompiledModule>, verified: bool) {
        if self.max_entries == 0 {
            return;
        }
        let key = module.interface.compile_key;
        self.evict_to_capacity(&key);
        let gen = self.next_gen();
        let new_id = module.interface.id;
        if let Some((prev, _, _)) = self.entries.insert(key, (module, verified, gen)) {
            if prev.interface.id != new_id && self.by_id.get(&prev.interface.id) == Some(&key) {
                self.by_id.remove(&prev.interface.id);
            }
        }
        self.by_id.insert(new_id, key);
        self.order.push_back((key, gen));
        self.compact_order_if_needed();
        self.prune_by_id_if_needed();
    }

    /// Looks up a previously compiled module by early-cutoff [`CompileKey`]
    /// without mutating hit/miss/early-cutoff counters (callers record
    /// `record_hit` / `record_miss` only once dependency rebinding succeeds).
    pub(crate) fn lookup_by_compile_key_with_verified(
        &mut self,
        key: &CompileKey,
    ) -> Option<(Arc<CompiledModule>, bool)> {
        if !self.entries.contains_key(key) {
            return None;
        }
        let gen = self.next_gen();
        let (hit, verified) = {
            let entry = self.entries.get_mut(key)?;
            entry.2 = gen;
            (Arc::clone(&entry.0), entry.1)
        };
        self.order.push_back((*key, gen));
        self.compact_order_if_needed();
        Some((hit, verified))
    }

    pub(crate) fn record_hit(&mut self, early_cutoff: bool) {
        self.hits += 1;
        if early_cutoff {
            self.early_cutoff_hits += 1;
        }
    }

    pub(crate) fn record_miss(&mut self) {
        self.misses += 1;
    }

    /// Replaces the cached module under `key` with the rebound
    /// [`CompiledModule`] after an early-cutoff hit succeeds, pruning any
    /// superseded [`ModuleId`] alias and mapping `rebound.interface.id` to
    /// `key`.
    pub(crate) fn update_rebound_module(&mut self, key: CompileKey, rebound: Arc<CompiledModule>) {
        if let Some(entry) = self.entries.get_mut(&key) {
            let old_id = entry.0.interface.id;
            let new_id = rebound.interface.id;
            entry.0 = rebound;
            if old_id != new_id && self.by_id.get(&old_id) == Some(&key) {
                self.by_id.remove(&old_id);
            }
            self.by_id.insert(new_id, key);
            self.prune_by_id_if_needed();
        }
    }

    /// Looks up a previously compiled module by content-addressed [`ModuleId`],
    /// returning `(module, compiler_verified)`.
    pub(crate) fn get_with_verified(&mut self, id: &ModuleId) -> Option<(Arc<CompiledModule>, bool)> {
        if let Some(key) = self.by_id.get(id).copied() {
            if let Some((hit, verified)) = self.lookup_by_compile_key_with_verified(&key) {
                if hit.interface.id == *id {
                    self.hits += 1;
                    return Some((hit, verified));
                }
            }
            self.by_id.remove(id);
        }
        self.misses += 1;
        None
    }

    /// Looks up a previously compiled module by content-addressed [`ModuleId`].
    pub fn get(&mut self, id: &ModuleId) -> Option<Arc<CompiledModule>> {
        self.get_with_verified(id).map(|(hit, _)| hit)
    }

    /// Inserts a [`CompiledModule`] into the cache. External insertions are
    /// marked unverified so the linker always validates their bytecode before
    /// execution.
    pub fn insert(&mut self, module: Arc<CompiledModule>) {
        self.insert_inner(module, false);
    }

    /// Inserts a compiler-produced [`CompiledModule`] whose `init_lambda` has
    /// already passed `Lambda::verify_callable_detailed(0)`.
    pub(crate) fn insert_verified(&mut self, module: Arc<CompiledModule>) {
        self.insert_inner(module, true);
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
        self.by_id.clear();
        self.order.clear();
        self.clock = 0;
        self.hits = 0;
        self.misses = 0;
        self.early_cutoff_hits = 0;
    }

    /// Number of cache hits recorded via [`ModuleCache::get`] or separate compilation.
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Number of cache misses recorded via [`ModuleCache::get`] or separate compilation.
    pub fn misses(&self) -> usize {
        self.misses
    }

    /// Number of early-cutoff cache hits where a module reused its cached
    /// bytecode despite one or more dependencies changing implementation
    /// [`ModuleId`] while preserving [`InterfaceHash`].
    pub fn early_cutoff_hits(&self) -> usize {
        self.early_cutoff_hits
    }

    /// Iterates over all cached [`CompiledModule`] artifacts.
    pub fn values(&self) -> impl Iterator<Item = &Arc<CompiledModule>> {
        self.entries.values().map(|(m, _, _)| m)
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
