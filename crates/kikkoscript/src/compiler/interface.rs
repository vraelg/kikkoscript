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
        span::Spanned,
        ty::{EffectTag, RowVarId, Scheme, Ty, TyVarId, VarKind},
    },
    compat::*,
    compiler::{
        expand::MacroModule,
        unify::{ConstraintEffect, ContractKind},
    },
    construct::{
        symbol::SharedSymbol,
        tree::{TraitConstraint, TypeEffectRow, TypeEffectTail, TypeExpr},
    },
};

/// Synthetic outer-parameter prefix used for separately compiled module
/// dependency records (`__kikko_dep_prelude`, `__kikko_dep_std`, etc.).
pub(crate) const DEP_PARAM_PREFIX: &str = "__kikko_dep_";

/// Format / compiler schema tag mixed into every [`ModuleId`] digest so format
/// or calling-convention changes invalidate cached interfaces automatically.
const MODULE_ID_SCHEMA_TAG: &[u8] = b"kikkoscript-module-interface-v1";

/// Pure safe `#![no_std]` FIPS 180-4 SHA-256 hasher (zero external deps).
#[derive(Clone)]
pub(crate) struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256 {
    const H0: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    const K: [u32; 64] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
        0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
        0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
        0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
        0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
        0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
        0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
        0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
        0xc671_78f2,
    ];

    pub(crate) fn new() -> Self {
        Sha256 {
            state: Self::H0,
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub(crate) fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if data.len() < need {
                self.buf[self.buf_len..self.buf_len + data.len()].copy_from_slice(data);
                self.buf_len += data.len();
                return;
            }
            self.buf[self.buf_len..64].copy_from_slice(&data[..need]);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
            data = &data[need..];
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub(crate) fn update_len_prefixed(&mut self, bytes: &[u8]) {
        self.update(&(bytes.len() as u64).to_le_bytes());
        self.update(bytes);
    }

    pub(crate) fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(Self::K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }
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
    /// source text, ordered dependency [`ModuleId`]s, and host global types.
    pub fn compute(
        canonical_name: &str,
        source_bytes: &[u8],
        dep_ids: &[(&str, ModuleId)],
        as_file_module: bool,
        allow_user_macros: bool,
        extra_fingerprint: &[u8],
    ) -> Self {
        let mut h = Sha256::new();
        h.update_len_prefixed(MODULE_ID_SCHEMA_TAG);
        h.update_len_prefixed(canonical_name.as_bytes());
        h.update(&[u8::from(as_file_module), u8::from(allow_user_macros)]);
        h.update_len_prefixed(source_bytes);
        h.update(&(dep_ids.len() as u64).to_le_bytes());
        for (dep_name, dep_id) in dep_ids {
            h.update_len_prefixed(dep_name.as_bytes());
            h.update(&dep_id.0);
        }
        h.update_len_prefixed(extra_fingerprint);
        let mut digest = h.finalize();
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
        h.update_len_prefixed(b"kikkoscript-effect-tag-v1");
        h.update(&self.0);
        h.update(&local_idx.to_le_bytes());
        h.update_len_prefixed(name.as_bytes());
        let digest = h.finalize();
        let raw = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        raw | (1u64 << 63)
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
    pub tail: PortableEffectTail,
}

/// Portable, [`SharedSymbol`]-free trait constraint in a type signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortableTraitConstraint {
    pub trait_name: String,
    pub type_vars: Vec<u32>,
    pub effect: Option<PortableEffectRow>,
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
            TypeExpr::Constrained { constraints, ty } => Self::Constrained {
                constraints: constraints
                    .iter()
                    .map(|c| Self::convert_constraint(c, ty_map, eff_map))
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
        param_count: usize,
        target: PortableTypeExpr,
        is_opaque: bool,
        sealed: bool,
    },
    Contract {
        param_count: usize,
        base: PortableTypeExpr,
        is_opaque: bool,
        sealed: bool,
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
}

/// Complete, [`SharedSymbol`]-free static and macro interface produced by
/// compiling a KikkoScript module independently.
#[derive(Debug, Clone)]
pub struct ModuleInterface {
    pub id: ModuleId,
    pub canonical_name: String,
    /// Ordered runtime argument dependencies expected by [`CompiledModule::init_lambda`].
    pub dep_order: Vec<(String, ModuleId)>,
    /// Exported compile-time hygienic macros.
    pub macros: MacroModule,
    /// Export layout for `Hoister` wildcard and type-only `use` resolution.
    pub shape: PortableModuleShape,
    /// Standalone value/function schemes (quantified vars preserved with
    /// `trait_bounds`; unquantified free vars shared across this module's exports).
    pub value_schemes: BTreeMap<String, Scheme>,
    /// Constraint kinds (`Addable`, `Numeric`, `Fractional`) for any unquantified
    /// module-shared free type variables referenced in `value_schemes`.
    pub free_var_kinds: BTreeMap<TyVarId, VarKind>,
    /// Homogeneity constraints for any unquantified module-shared free field row vars.
    pub free_homogeneous_rows: BTreeMap<RowVarId, Ty>,
    /// Lacks constraints for any unquantified module-shared free field row vars.
    pub free_lacks_rows: BTreeMap<RowVarId, BTreeSet<String>>,
    /// Exported top-level / `@pub` types (opaque types already `sealed: true`
    /// when compiled as a file/`@pub` module).
    pub type_exports: BTreeMap<String, (PortableTypeDef, Vec<(String, String)>)>,
    /// Exported traits, method maps, contracts, and origin-tagged impls.
    pub trait_exports: PortableTraitExports,
    /// Exported `effect` declarations with deterministic [`EffectTag`]s.
    pub effect_exports: BTreeMap<String, PortableEffectExport>,
    /// Exported structural `effect Alias = (...)` definitions.
    pub effect_aliases: BTreeMap<String, Vec<EffectTag>>,
    /// Inline or directory submodules exported by this module.
    pub nested: BTreeMap<String, ModuleInterface>,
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
            free_homogeneous_rows: BTreeMap::new(),
            free_lacks_rows: BTreeMap::new(),
            type_exports: BTreeMap::new(),
            trait_exports: PortableTraitExports::default(),
            effect_exports: BTreeMap::new(),
            effect_aliases: BTreeMap::new(),
            nested: BTreeMap::new(),
            is_pure_init: true,
            is_builtin_std,
        }
    }

    /// Returns `true` if this interface (or any nested submodule) exports any
    /// traits, `impl`s, or boundary contracts requiring elaboration.
    pub fn has_traits_or_contracts(&self) -> bool {
        if !self.trait_exports.traits.is_empty()
            || !self.trait_exports.impls.is_empty()
            || !self.trait_exports.contracts.is_empty()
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
    entries: HashMap<ModuleId, Arc<CompiledModule>>,
    hits: usize,
    misses: usize,
}

impl ModuleCache {
    /// Creates an empty [`ModuleCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Looks up a previously compiled module by content-addressed [`ModuleId`].
    pub fn get(&mut self, id: &ModuleId) -> Option<Arc<CompiledModule>> {
        if let Some(hit) = self.entries.get(id) {
            self.hits += 1;
            Some(Arc::clone(hit))
        } else {
            self.misses += 1;
            None
        }
    }

    /// Inserts a freshly compiled [`CompiledModule`] into the cache.
    pub fn insert(&mut self, module: Arc<CompiledModule>) {
        self.entries.insert(module.interface.id, module);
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
        self.entries.values()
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
        let h_empty = Sha256::new().finalize();
        assert_eq!(
            hex(&h_empty),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        let mut h_abc = Sha256::new();
        h_abc.update(b"abc");
        assert_eq!(
            hex(&h_abc.finalize()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );

        let mut h_long = Sha256::new();
        h_long.update(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
        assert_eq!(
            hex(&h_long.finalize()),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn deterministic_effect_id_never_collides_with_reserved_ids() {
        let m1 = ModuleId::compute("a", b"effect Ping", &[], true, true, &[]);
        let m2 = ModuleId::compute("b", b"effect Ping", &[], true, true, &[]);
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
