//! Static type and effect-row representations for KikkoScript’s Hindley-Milner
//! + Rémy row-polymorphic type checker (`kikkoscript::compiler::unify`).
//!
//! Types are completely free of `Rc`/`RefCell` (100% `Send + Sync`) and support:
//! - Constrained type variables (`Any < Addable < Numeric`) for overloaded `+`
//!   and numeric operators.
//! - Open structural records `{ x: Int | r }` and open nominal variants
//!   `[Some a, None () | r]` (Rémy rows).
//! - Koka-style extensible effect rows `a -> b / <Ask, Condition | e>`.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeMap as HashMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::{self, Display, Formatter};

/// Unique identifier for a Hindley-Milner type variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyVarId(pub usize);

/// Unique identifier for an extensible row variable (records, variants, or
/// effect rows).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowVarId(pub usize);

/// Constraint kind lattice on a type variable (`Any < Addable < Numeric < Fractional`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarKind {
    /// Unrestricted type variable.
    Any,
    /// Supports `+`: `Int`, `Float`, `Rat`, `String`, `Bytes`, or `[a]`.
    Addable,
    /// Supports arithmetic & ordering (`-`, `*`, `/`, `%`, `**`, `<`, ...):
    /// `Int`, `Float`, or `Rat`.
    Numeric,
    /// Polymorphic decimal literal (`0.1`, `81.0`): `Float` or `Rat`
    /// (defaults to exact `Rat` when unconstrained).
    Fractional,
}

impl VarKind {
    /// Returns the tighter (join) of two constraint kinds.
    pub fn join(self, other: VarKind) -> VarKind {
        match (self, other) {
            (VarKind::Fractional, _) | (_, VarKind::Fractional) => VarKind::Fractional,
            (VarKind::Numeric, _) | (_, VarKind::Numeric) => VarKind::Numeric,
            (VarKind::Addable, _) | (_, VarKind::Addable) => VarKind::Addable,
            (VarKind::Any, VarKind::Any) => VarKind::Any,
        }
    }
}

/// Static nominal identity of an algebraic effect or built-in condition in an
/// [`EffectRow`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectTag {
    /// Static generative identity matching runtime `EffectId`:
    /// - `1` = built-in `Condition` (`raise`)
    /// - `2` = built-in `Warning` (`warn`)
    /// - `>= 100` = user `effect Name` declaration
    pub id: u64,
    pub name: String,
}

impl EffectTag {
    pub const CONDITION_ID: u64 = 1;
    pub const WARNING_ID: u64 = 2;

    pub fn condition() -> Self {
        EffectTag {
            id: Self::CONDITION_ID,
            name: "Condition".to_string(),
        }
    }

    pub fn warning() -> Self {
        EffectTag {
            id: Self::WARNING_ID,
            name: "Warning".to_string(),
        }
    }

    pub fn user(id: u64, name: impl Into<String>) -> Self {
        EffectTag {
            id,
            name: name.into(),
        }
    }
}

/// Rémy extensible row mapping field or variant-label names to types.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldRow {
    Empty,
    Var(RowVarId),
    Extend {
        label: String,
        ty: Box<Ty>,
        tail: Box<FieldRow>,
    },
}

impl FieldRow {
    /// Builds a `FieldRow` from an ordered map of `(label, ty)` pairs and an
    /// optional open row tail variable.
    pub fn from_fields(fields: BTreeMap<String, Ty>, tail: Option<RowVarId>) -> Self {
        let mut row = match tail {
            Some(v) => FieldRow::Var(v),
            None => FieldRow::Empty,
        };
        for (label, ty) in fields.into_iter().rev() {
            row = FieldRow::Extend {
                label,
                ty: Box::new(ty),
                tail: Box::new(row),
            };
        }
        row
    }

    /// Flattens a resolved row into `(fields, tail)`.
    pub fn flatten(&self) -> (BTreeMap<String, Ty>, Option<RowVarId>) {
        let mut fields = BTreeMap::new();
        let mut cur = self;
        loop {
            match cur {
                FieldRow::Empty => return (fields, None),
                FieldRow::Var(v) => return (fields, Some(*v)),
                FieldRow::Extend { label, ty, tail } => {
                    fields.entry(label.clone()).or_insert_with(|| (**ty).clone());
                    cur = tail;
                }
            }
        }
    }
}

/// Koka-style extensible set-based effect row `<Eff1, Eff2 | e>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EffectRow {
    Empty,
    Var(RowVarId),
    Extend {
        tag: EffectTag,
        tail: Box<EffectRow>,
    },
}

impl EffectRow {
    pub fn from_tags(tags: BTreeSet<EffectTag>, tail: Option<RowVarId>) -> Self {
        let mut row = match tail {
            Some(v) => EffectRow::Var(v),
            None => EffectRow::Empty,
        };
        for tag in tags.into_iter().rev() {
            row = EffectRow::Extend {
                tag,
                tail: Box::new(row),
            };
        }
        row
    }

    pub fn flatten(&self) -> (BTreeSet<EffectTag>, Option<RowVarId>) {
        let mut tags = BTreeSet::new();
        let mut cur = self;
        loop {
            match cur {
                EffectRow::Empty => return (tags, None),
                EffectRow::Var(v) => return (tags, Some(*v)),
                EffectRow::Extend { tag, tail } => {
                    tags.insert(tag.clone());
                    cur = tail;
                }
            }
        }
    }
}

/// Static KikkoScript value type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Bytes,
    FloatArray,
    Regex,
    Var(TyVarId),
    Tuple(Vec<Ty>),
    List(Box<Ty>),
    /// First-class immutable associative map `Map k v`.
    Map(Box<Ty>, Box<Ty>),
    /// First-class immutable ordered set `Set a`.
    Set(Box<Ty>),
    Function {
        arg: Box<Ty>,
        ret: Box<Ty>,
        effect: EffectRow,
    },
    /// Structural record `{ field: Ty, ... | r }`.
    Record(FieldRow),
    /// Open nominal variant `[Tag Ty, ... | r]`.
    Variant(FieldRow),
    /// Named (possibly parametric and iso-recursive) algebraic data type
    /// declared via `type Name a ... = | Ctor ...`.
    Named(String, Vec<Ty>),
    /// First-class algebraic effect handle (`effect Ask`).
    EffectHandle {
        tag: EffectTag,
        arg: Box<Ty>,
        ret: Box<Ty>,
    },
    /// Rigid skolem type constant (used when checking universally quantified
    /// generic trait implementations such as `impl Size [a]` or
    /// `impl Describe a => Describe (Tree a)` so method bodies cannot unsoundly
    /// assume concrete type arguments).
    Skolem(u64, String),
    /// Explicit Dotty-style set-theoretic union type (`A | B`), introduced via
    /// explicit type annotations in KikkoScript's Hybrid B type system.
    Union(Vec<Ty>),
}

impl Ty {
    /// Constructs a canonical flattened, deduplicated, deterministically sorted
    /// union type so `Int | String` and `String | Int` are structurally equal.
    /// Collapses single-member unions back to the member itself.
    pub fn union(members: Vec<Ty>) -> Ty {
        let mut flat = Vec::new();
        fn push_flat(t: Ty, out: &mut Vec<Ty>) {
            match t {
                Ty::Union(items) => {
                    for item in items {
                        push_flat(item, out);
                    }
                }
                other => {
                    if !out.contains(&other) {
                        out.push(other);
                    }
                }
            }
        }
        for m in members {
            push_flat(m, &mut flat);
        }
        flat.sort_by(ty_canonical_cmp);
        flat.dedup();
        if flat.len() == 1 {
            flat.pop().unwrap()
        } else {
            Ty::Union(flat)
        }
    }
}

fn ty_discriminant(ty: &Ty) -> u8 {
    match ty {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::Int => 2,
        Ty::Float => 3,
        Ty::Rat => 4,
        Ty::String => 5,
        Ty::Bytes => 6,
        Ty::FloatArray => 7,
        Ty::Regex => 8,
        Ty::Tuple(_) => 9,
        Ty::List(_) => 10,
        Ty::Set(_) => 11,
        Ty::Map(_, _) => 12,
        Ty::Record(_) => 13,
        Ty::Variant(_) => 14,
        Ty::Named(_, _) => 15,
        Ty::Function { .. } => 16,
        Ty::EffectHandle { .. } => 17,
        Ty::Skolem(_, _) => 18,
        Ty::Var(_) => 19,
        Ty::Union(_) => 20,
    }
}

fn field_row_cmp(a: &FieldRow, b: &FieldRow) -> core::cmp::Ordering {
    let (fa, ta) = a.flatten();
    let (fb, tb) = b.flatten();
    for ((ka, va), (kb, vb)) in fa.iter().zip(fb.iter()) {
        let ord = ka.cmp(kb).then_with(|| ty_canonical_cmp(va, vb));
        if ord != core::cmp::Ordering::Equal {
            return ord;
        }
    }
    fa.len().cmp(&fb.len()).then_with(|| ta.cmp(&tb))
}

fn effect_row_cmp(a: &EffectRow, b: &EffectRow) -> core::cmp::Ordering {
    let (ea, ta) = a.flatten();
    let (eb, tb) = b.flatten();
    ea.cmp(&eb).then_with(|| ta.cmp(&tb))
}

/// Deterministic structural total ordering over [`Ty`] values used to keep
/// [`Ty::Union`] member sets canonical (`A | B == B | A`).
pub fn ty_canonical_cmp(a: &Ty, b: &Ty) -> core::cmp::Ordering {
    use core::cmp::Ordering;
    let da = ty_discriminant(a);
    let db = ty_discriminant(b);
    if da != db {
        return da.cmp(&db);
    }
    match (a, b) {
        (Ty::Unit, Ty::Unit)
        | (Ty::Bool, Ty::Bool)
        | (Ty::Int, Ty::Int)
        | (Ty::Float, Ty::Float)
        | (Ty::Rat, Ty::Rat)
        | (Ty::String, Ty::String)
        | (Ty::Bytes, Ty::Bytes)
        | (Ty::FloatArray, Ty::FloatArray)
        | (Ty::Regex, Ty::Regex) => Ordering::Equal,
        (Ty::Var(x), Ty::Var(y)) => x.cmp(y),
        (Ty::Tuple(xs), Ty::Tuple(ys)) | (Ty::Union(xs), Ty::Union(ys)) => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                let ord = ty_canonical_cmp(x, y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            xs.len().cmp(&ys.len())
        }
        (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => ty_canonical_cmp(x, y),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
            ty_canonical_cmp(k1, k2).then_with(|| ty_canonical_cmp(v1, v2))
        }
        (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
            field_row_cmp(r1, r2)
        }
        (Ty::Named(n1, a1), Ty::Named(n2, a2)) => n1.cmp(n2).then_with(|| {
            for (x, y) in a1.iter().zip(a2.iter()) {
                let ord = ty_canonical_cmp(x, y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            a1.len().cmp(&a2.len())
        }),
        (
            Ty::Function {
                arg: a1,
                ret: r1,
                effect: e1,
            },
            Ty::Function {
                arg: a2,
                ret: r2,
                effect: e2,
            },
        ) => ty_canonical_cmp(a1, a2)
            .then_with(|| ty_canonical_cmp(r1, r2))
            .then_with(|| effect_row_cmp(e1, e2)),
        (
            Ty::EffectHandle {
                tag: t1,
                arg: a1,
                ret: r1,
            },
            Ty::EffectHandle {
                tag: t2,
                arg: a2,
                ret: r2,
            },
        ) => t1
            .cmp(t2)
            .then_with(|| ty_canonical_cmp(a1, a2))
            .then_with(|| ty_canonical_cmp(r1, r2)),
        (Ty::Skolem(i1, n1), Ty::Skolem(i2, n2)) => i1.cmp(i2).then_with(|| n1.cmp(n2)),
        _ => Ordering::Equal,
    }
}

/// Polymorphic type scheme (`forall a b r e. (Trait a) => ty`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scheme {
    pub ty_vars: Vec<(TyVarId, VarKind)>,
    pub row_vars: Vec<RowVarId>,
    /// Qualified homogeneity predicates `(row_var, elem_ty)` asserting that
    /// every field in `row_var` must unify with `elem_ty` (e.g. `record-to-map`).
    pub homogeneous_rows: Vec<(RowVarId, Ty)>,
    /// Qualified single-parameter trait bounds `(trait_name, ty_var)` elaborated
    /// to compile-time dictionary parameters (e.g. `Describe a => a -> String`).
    pub trait_bounds: Vec<(String, TyVarId)>,
    pub ty: Ty,
}

impl Scheme {
    pub fn mono(ty: Ty) -> Self {
        Scheme {
            ty_vars: Vec::new(),
            row_vars: Vec::new(),
            homogeneous_rows: Vec::new(),
            trait_bounds: Vec::new(),
            ty,
        }
    }
}

/// Inferred static type and residual effect row of a KikkoScript expression or
/// program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferredType {
    pub scheme: Scheme,
    pub effects: BTreeSet<EffectTag>,
}

impl Display for InferredType {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.scheme)?;
        if !self.effects.is_empty() {
            let names = format_effect_tag_names(&self.effects);
            write!(f, " / <{}>", names.join(", "))?;
        }
        Ok(())
    }
}

impl Display for Scheme {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut printer = PrettyPrinter::new(&self.ty_vars, &self.trait_bounds, &self.ty);
        let body = printer.fmt_ty(&self.ty, false);
        if printer.has_constraints() {
            let constraints = printer.format_constraints();
            write!(f, "{} => {}", constraints, body)
        } else {
            write!(f, "{}", body)
        }
    }
}

impl Display for Ty {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut printer = PrettyPrinter::new(&[], &[], self);
        write!(f, "{}", printer.fmt_ty(self, false))
    }
}

fn format_effect_tag_names(tags: &BTreeSet<EffectTag>) -> Vec<String> {
    let mut name_counts: HashMap<&str, usize> = HashMap::new();
    for tag in tags {
        *name_counts.entry(tag.name.as_str()).or_insert(0) += 1;
    }
    tags.iter()
        .map(|tag| {
            if name_counts[tag.name.as_str()] > 1 {
                format!("{}#{}", tag.name, tag.id)
            } else {
                tag.name.clone()
            }
        })
        .collect()
}

struct PrettyPrinter {
    ty_kinds: HashMap<TyVarId, VarKind>,
    trait_bounds: Vec<(String, TyVarId)>,
    ty_names: HashMap<TyVarId, String>,
    ty_order: Vec<TyVarId>,
    row_names: HashMap<RowVarId, String>,
    eff_names: HashMap<RowVarId, String>,
    eff_var_counts: HashMap<RowVarId, usize>,
    next_ty: usize,
    next_row: usize,
    next_eff: usize,
}

impl PrettyPrinter {
    fn new(ty_vars: &[(TyVarId, VarKind)], trait_bounds: &[(String, TyVarId)], root: &Ty) -> Self {
        let mut eff_var_counts = HashMap::new();
        count_eff_vars_in_ty(root, &mut eff_var_counts);
        PrettyPrinter {
            ty_kinds: ty_vars.iter().copied().collect(),
            trait_bounds: trait_bounds.to_vec(),
            ty_names: HashMap::new(),
            ty_order: Vec::new(),
            row_names: HashMap::new(),
            eff_names: HashMap::new(),
            eff_var_counts,
            next_ty: 0,
            next_row: 0,
            next_eff: 0,
        }
    }

    fn has_constraints(&self) -> bool {
        self.ty_order.iter().any(|id| {
            matches!(
                self.ty_kinds.get(id),
                Some(VarKind::Addable | VarKind::Numeric | VarKind::Fractional)
            )
        }) || self
            .trait_bounds
            .iter()
            .any(|(_, id)| self.ty_names.contains_key(id))
    }

    fn format_constraints(&self) -> String {
        let mut parts = Vec::new();
        for id in &self.ty_order {
            if let Some(kind) = self.ty_kinds.get(id) {
                let name = &self.ty_names[id];
                match kind {
                    VarKind::Fractional => parts.push(format!("Frac {}", name)),
                    VarKind::Numeric => parts.push(format!("Num {}", name)),
                    VarKind::Addable => parts.push(format!("Add {}", name)),
                    VarKind::Any => {}
                }
            }
        }
        for (trait_name, id) in &self.trait_bounds {
            if let Some(name) = self.ty_names.get(id) {
                parts.push(format!("{} {}", trait_name, name));
            }
        }
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            format!("({})", parts.join(", "))
        }
    }

    fn name_ty_var(&mut self, id: TyVarId) -> String {
        if let Some(name) = self.ty_names.get(&id) {
            return name.clone();
        }
        let idx = self.next_ty;
        self.next_ty += 1;
        let name = alpha_name(idx);
        self.ty_names.insert(id, name.clone());
        self.ty_order.push(id);
        name
    }

    fn name_row_var(&mut self, id: RowVarId) -> String {
        if let Some(name) = self.row_names.get(&id) {
            return name.clone();
        }
        let idx = self.next_row;
        self.next_row += 1;
        let name = if idx == 0 {
            "r".to_string()
        } else {
            format!("r{}", idx)
        };
        self.row_names.insert(id, name.clone());
        name
    }

    fn name_eff_var(&mut self, id: RowVarId) -> String {
        if let Some(name) = self.eff_names.get(&id) {
            return name.clone();
        }
        let idx = self.next_eff;
        self.next_eff += 1;
        let name = if idx == 0 {
            "e".to_string()
        } else {
            format!("e{}", idx)
        };
        self.eff_names.insert(id, name.clone());
        name
    }

    fn fmt_ty(&mut self, ty: &Ty, parens_for_fn: bool) -> String {
        match ty {
            Ty::Unit => "()".to_string(),
            Ty::Int => "Int".to_string(),
            Ty::Float => "Float".to_string(),
            Ty::Rat => "Rat".to_string(),
            Ty::Bool => "Bool".to_string(),
            Ty::String => "String".to_string(),
            Ty::Bytes => "Bytes".to_string(),
            Ty::FloatArray => "F64Array".to_string(),
            Ty::Regex => "Regex".to_string(),
            Ty::Var(id) => self.name_ty_var(*id),
            Ty::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|t| self.fmt_ty(t, false)).collect();
                format!("({})", parts.join(", "))
            }
            Ty::List(elem) => format!("[{}]", self.fmt_ty(elem, false)),
            Ty::Map(k, v) => {
                let fmt_arg = |printer: &mut Self, t: &Ty| {
                    let needs_parens = matches!(
                        t,
                        Ty::Function { .. } | Ty::Map(_, _) | Ty::Set(_) | Ty::Union(_)
                    ) || matches!(t, Ty::Named(_, sub) if !sub.is_empty());
                    let s = printer.fmt_ty(t, false);
                    if needs_parens {
                        format!("({})", s)
                    } else {
                        s
                    }
                };
                let ks = fmt_arg(self, k);
                let vs = fmt_arg(self, v);
                format!("Map {} {}", ks, vs)
            }
            Ty::Set(elem) => {
                let needs_parens = matches!(
                    elem.as_ref(),
                    Ty::Function { .. } | Ty::Map(_, _) | Ty::Set(_) | Ty::Union(_)
                ) || matches!(elem.as_ref(), Ty::Named(_, sub) if !sub.is_empty());
                let es = self.fmt_ty(elem, false);
                if needs_parens {
                    format!("Set ({})", es)
                } else {
                    format!("Set {}", es)
                }
            }
            Ty::Function { arg, ret, effect } => {
                let arg_s = self.fmt_ty(arg, true);
                let ret_s = self.fmt_ty(ret, false);
                let eff_s = self.fmt_eff_row(effect);
                let inner = if let Some(eff) = eff_s {
                    format!("{} -> {} / {}", arg_s, ret_s, eff)
                } else {
                    format!("{} -> {}", arg_s, ret_s)
                };
                if parens_for_fn {
                    format!("({})", inner)
                } else {
                    inner
                }
            }
            Ty::Record(row) => {
                let (fields, tail) = row.flatten();
                let mut parts: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, self.fmt_ty(v, false)))
                    .collect();
                match tail {
                    Some(v) => {
                        let tail_name = self.name_row_var(v);
                        if parts.is_empty() {
                            format!("{{ | {} }}", tail_name)
                        } else {
                            format!("{{ {} | {} }}", parts.join(", "), tail_name)
                        }
                    }
                    None => {
                        if parts.is_empty() {
                            "{}".to_string()
                        } else {
                            let joined = parts.drain(..).collect::<Vec<_>>().join(", ");
                            format!("{{ {} }}", joined)
                        }
                    }
                }
            }
            Ty::Variant(row) => {
                let (fields, tail) = row.flatten();
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| {
                        if matches!(v, Ty::Unit) {
                            k.clone()
                        } else {
                            format!("{} {}", k, self.fmt_ty(v, true))
                        }
                    })
                    .collect();
                match tail {
                    Some(v) => {
                        let tail_name = self.name_row_var(v);
                        if parts.is_empty() {
                            format!("[ | {} ]", tail_name)
                        } else {
                            format!("[ {} | {} ]", parts.join(" | "), tail_name)
                        }
                    }
                    None => format!("[ {} ]", parts.join(" | ")),
                }
            }
            Ty::Named(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    let parts: Vec<String> = args
                        .iter()
                        .map(|a| {
                            let needs_parens = matches!(
                                a,
                                Ty::Function { .. } | Ty::Map(_, _) | Ty::Set(_) | Ty::Union(_)
                            ) || matches!(a, Ty::Named(_, sub) if !sub.is_empty());
                            let rendered = self.fmt_ty(a, false);
                            if needs_parens {
                                format!("({})", rendered)
                            } else {
                                rendered
                            }
                        })
                        .collect();
                    format!("{} {}", name, parts.join(" "))
                }
            }
            Ty::EffectHandle { tag, arg, ret } => {
                format!(
                    "Effect {} ({} -> {})",
                    tag.name,
                    self.fmt_ty(arg, true),
                    self.fmt_ty(ret, false)
                )
            }
            Ty::Skolem(_, name) => name.clone(),
            Ty::Union(members) => {
                let parts: Vec<String> = members
                    .iter()
                    .map(|m| self.fmt_ty(m, true))
                    .collect();
                let rendered = parts.join(" | ");
                if parens_for_fn {
                    format!("({})", rendered)
                } else {
                    rendered
                }
            }
        }
    }

    fn fmt_eff_row(&mut self, row: &EffectRow) -> Option<String> {
        let (tags, tail) = row.flatten();
        match (tags.is_empty(), tail) {
            (true, None) => Some("{}".to_string()),
            (true, Some(v)) => {
                // Elide unconstrained single-occurrence effect variables on pure
                // functions (Koka convention: `Int -> Int` instead of `Int -> Int / e`).
                if self.eff_var_counts.get(&v).copied().unwrap_or(0) <= 1 {
                    None
                } else {
                    Some(self.name_eff_var(v))
                }
            }
            (false, None) => {
                let names = format_effect_tag_names(&tags);
                Some(format!("<{}>", names.join(", ")))
            }
            (false, Some(v)) => {
                let names = format_effect_tag_names(&tags);
                if self.eff_var_counts.get(&v).copied().unwrap_or(0) <= 1 {
                    Some(format!("<{}>", names.join(", ")))
                } else {
                    let tail_name = self.name_eff_var(v);
                    Some(format!("<{} | {}>", names.join(", "), tail_name))
                }
            }
        }
    }
}

fn alpha_name(idx: usize) -> String {
    let letter = (b'a' + (idx % 26) as u8) as char;
    let round = idx / 26;
    if round == 0 {
        letter.to_string()
    } else {
        format!("{}{}", letter, round)
    }
}

fn count_eff_vars_in_ty(ty: &Ty, counts: &mut HashMap<RowVarId, usize>) {
    match ty {
        Ty::Unit
        | Ty::Int
        | Ty::Float
        | Ty::Rat
        | Ty::Bool
        | Ty::String
        | Ty::Bytes
        | Ty::FloatArray
        | Ty::Regex
        | Ty::Var(_) => {}
        Ty::Tuple(elems) => {
            for e in elems {
                count_eff_vars_in_ty(e, counts);
            }
        }
        Ty::List(elem) | Ty::Set(elem) => count_eff_vars_in_ty(elem, counts),
        Ty::Map(k, v) => {
            count_eff_vars_in_ty(k, counts);
            count_eff_vars_in_ty(v, counts);
        }
        Ty::Function { arg, ret, effect } => {
            count_eff_vars_in_ty(arg, counts);
            count_eff_vars_in_ty(ret, counts);
            let (_, tail) = effect.flatten();
            if let Some(v) = tail {
                *counts.entry(v).or_insert(0) += 1;
            }
        }
        Ty::Record(row) | Ty::Variant(row) => {
            let (fields, _) = row.flatten();
            for v in fields.values() {
                count_eff_vars_in_ty(v, counts);
            }
        }
        Ty::Named(_, args) => {
            for a in args {
                count_eff_vars_in_ty(a, counts);
            }
        }
        Ty::EffectHandle { arg, ret, .. } => {
            count_eff_vars_in_ty(arg, counts);
            count_eff_vars_in_ty(ret, counts);
        }
        Ty::Skolem(_, _) => {}
        Ty::Union(members) => {
            for m in members {
                count_eff_vars_in_ty(m, counts);
            }
        }
    }
}
