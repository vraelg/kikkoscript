//! Static type and effect-row representations for KikkoScript’s Hindley-Milner
//! + Rémy row-polymorphic type checker (`kikkoscript::compiler::unify`).
//!
//! Types are completely free of `Rc`/`RefCell` (100% `Send + Sync`) and support:
//! - Constrained type variables (`Any < Seq` for `++`; `Any < Numeric < Fractional`
//!   for numeric arithmetic and polymorphic decimals).
//! - Open structural records `{ x: Int | r }` and open nominal variants
//!   `[Some a, None () | r]` (Rémy rows).
//! - Koka-style extensible effect rows `a -> b / <Ask, Condition | e>`.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeMap as HashMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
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

/// Constraint kind lattice on a type variable (`Any < Seq` and
/// `Any < Numeric < Fractional`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarKind {
    /// Unrestricted type variable.
    Any,
    /// Supports `++` sequence concatenation: `List[a]` or `Bytes`.
    Seq,
    /// Supports numeric arithmetic & ordering (`+`, `-`, `*`, `/`, `%`, `**`,
    /// unary `+`/`-`, `<`, ...): `Int`, `Float`, or `Rat`.
    Numeric,
    /// Polymorphic decimal literal (`0.1`, `81.0`): `Float` or `Rat`
    /// (defaults to exact `Rat` when unconstrained).
    Fractional,
    /// Value type closed under recursive `deep-merge` (never a union of
    /// distinct `Map` types whose runtime merge would escape the static type).
    DeepMergeClosed,
}

impl VarKind {
    /// Returns the tighter (join) of two constraint kinds, or `None` if the
    /// kinds are disjoint (`Seq` vs `Numeric`/`Fractional`).
    pub fn try_join(self, other: VarKind) -> Option<VarKind> {
        match (self, other) {
            (VarKind::Any, k) | (k, VarKind::Any) => Some(k),
            (VarKind::DeepMergeClosed, k) | (k, VarKind::DeepMergeClosed) => Some(k),
            (VarKind::Seq, VarKind::Seq) => Some(VarKind::Seq),
            (VarKind::Seq, VarKind::Numeric | VarKind::Fractional)
            | (VarKind::Numeric | VarKind::Fractional, VarKind::Seq) => None,
            (VarKind::Fractional, _) | (_, VarKind::Fractional) => Some(VarKind::Fractional),
            (VarKind::Numeric, VarKind::Numeric) => Some(VarKind::Numeric),
        }
    }
}

/// Static nominal identity of an algebraic effect or built-in condition in an
/// [`EffectRow`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectTag {
    /// Static nominal identity matching runtime `EffectId`:
    /// - `1` = built-in `Condition` (`raise` catch-all supertag)
    /// - `2` = built-in `Warning` (`warn` catch-all supertag)
    /// - `3` = specific named structural condition (`raise Label`)
    /// - `4` = specific named advisory warning (`warn Label`)
    /// - `>= 100` = user `effect Name` declaration
    pub id: u64,
    pub name: String,
}

impl EffectTag {
    pub const CONDITION_ID: u64 = 1;
    pub const WARNING_ID: u64 = 2;
    pub const CONDITION_NAMED_ID: u64 = 3;
    pub const WARNING_NAMED_ID: u64 = 4;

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

    pub fn condition_named(label: impl Into<String>) -> Self {
        EffectTag {
            id: Self::CONDITION_NAMED_ID,
            name: format!("raise {}", label.into()),
        }
    }

    pub fn warning_named(label: impl Into<String>) -> Self {
        EffectTag {
            id: Self::WARNING_NAMED_ID,
            name: format!("warn {}", label.into()),
        }
    }

    pub fn user(id: u64, name: impl Into<String>) -> Self {
        EffectTag {
            id,
            name: name.into(),
        }
    }

    pub fn is_condition(&self) -> bool {
        self.id == Self::CONDITION_ID || self.id == Self::CONDITION_NAMED_ID
    }

    pub fn is_warning(&self) -> bool {
        self.id == Self::WARNING_ID || self.id == Self::WARNING_NAMED_ID
    }

    /// Returns `true` if `self` is already present in `tags` or subsumed by a
    /// broader supertag (`Condition` subsumes every `raise Label`; `Warning`
    /// subsumes every `warn Label`).
    pub fn is_subsumed_by(&self, tags: &BTreeSet<EffectTag>) -> bool {
        tags.contains(self)
            || (self.id == Self::CONDITION_NAMED_ID && tags.contains(&Self::condition()))
            || (self.id == Self::WARNING_NAMED_ID && tags.contains(&Self::warning()))
    }

    /// Removes redundant named condition/warning tags whenever their broad
    /// supertag (`Condition` / `Warning`) is already present in `tags`.
    pub fn normalize_set(tags: &mut BTreeSet<EffectTag>) {
        if tags.contains(&Self::condition()) {
            tags.retain(|t| t.id != Self::CONDITION_NAMED_ID);
        }
        if tags.contains(&Self::warning()) {
            tags.retain(|t| t.id != Self::WARNING_NAMED_ID);
        }
    }
}

/// Rémy extensible row mapping field or variant-label names to types.
pub enum FieldRow {
    Empty,
    Var(RowVarId),
    Extend {
        label: String,
        ty: Box<Ty>,
        tail: Box<FieldRow>,
    },
}

impl Drop for FieldRow {
    fn drop(&mut self) {
        let mut cur = match self {
            FieldRow::Extend { tail, .. } => core::mem::replace(tail.as_mut(), FieldRow::Empty),
            FieldRow::Empty | FieldRow::Var(_) => return,
        };
        while let FieldRow::Extend { tail, .. } = &mut cur {
            let next = core::mem::replace(tail.as_mut(), FieldRow::Empty);
            cur = next;
        }
    }
}

impl Clone for FieldRow {
    fn clone(&self) -> Self {
        let mut items: Vec<(&str, &Ty)> = Vec::new();
        let mut cur = self;
        let mut acc = loop {
            match cur {
                FieldRow::Empty => break FieldRow::Empty,
                FieldRow::Var(id) => break FieldRow::Var(*id),
                FieldRow::Extend { label, ty, tail } => {
                    items.push((label.as_str(), ty.as_ref()));
                    cur = tail;
                }
            }
        };
        for (label, ty) in items.into_iter().rev() {
            acc = FieldRow::Extend {
                label: label.to_string(),
                ty: Box::new(ty.clone()),
                tail: Box::new(acc),
            };
        }
        acc
    }
}

impl PartialEq for FieldRow {
    fn eq(&self, other: &Self) -> bool {
        let mut a = self;
        let mut b = other;
        loop {
            match (a, b) {
                (FieldRow::Empty, FieldRow::Empty) => return true,
                (FieldRow::Var(x), FieldRow::Var(y)) => return x == y,
                (
                    FieldRow::Extend {
                        label: la,
                        ty: ta,
                        tail: tail_a,
                    },
                    FieldRow::Extend {
                        label: lb,
                        ty: tb,
                        tail: tail_b,
                    },
                ) => {
                    if la != lb || ta != tb {
                        return false;
                    }
                    a = tail_a;
                    b = tail_b;
                }
                _ => return false,
            }
        }
    }
}

impl Eq for FieldRow {}

impl fmt::Debug for FieldRow {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        let mut cur = self;
        loop {
            match cur {
                FieldRow::Empty => break,
                FieldRow::Var(id) => {
                    list.entry(id);
                    break;
                }
                FieldRow::Extend { label, ty, tail } => {
                    list.entry(&(label, ty));
                    cur = tail;
                }
            }
        }
        list.finish()
    }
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

    fn flatten_refs_capped(
        &self,
        max_steps: Option<usize>,
    ) -> (BTreeMap<&str, &Ty>, Option<RowVarId>, bool) {
        let mut fields = BTreeMap::new();
        let mut cur = self;
        let mut steps = 0usize;
        loop {
            match cur {
                FieldRow::Empty => return (fields, None, false),
                FieldRow::Var(v) => return (fields, Some(*v), false),
                FieldRow::Extend { label, ty, tail } => {
                    if max_steps.is_some_and(|cap| steps >= cap) {
                        return (fields, None, true);
                    }
                    steps += 1;
                    fields.entry(label.as_str()).or_insert(ty.as_ref());
                    cur = tail;
                }
            }
        }
    }
}

/// Koka-style extensible set-based effect row `<Eff1, Eff2 | e>`.
pub enum EffectRow {
    Empty,
    Var(RowVarId),
    Extend {
        tag: EffectTag,
        tail: Box<EffectRow>,
    },
}

impl Drop for EffectRow {
    fn drop(&mut self) {
        let mut cur = match self {
            EffectRow::Extend { tail, .. } => core::mem::replace(tail.as_mut(), EffectRow::Empty),
            EffectRow::Empty | EffectRow::Var(_) => return,
        };
        while let EffectRow::Extend { tail, .. } = &mut cur {
            let next = core::mem::replace(tail.as_mut(), EffectRow::Empty);
            cur = next;
        }
    }
}

impl Clone for EffectRow {
    fn clone(&self) -> Self {
        let mut items: Vec<&EffectTag> = Vec::new();
        let mut cur = self;
        let mut acc = loop {
            match cur {
                EffectRow::Empty => break EffectRow::Empty,
                EffectRow::Var(id) => break EffectRow::Var(*id),
                EffectRow::Extend { tag, tail } => {
                    items.push(tag);
                    cur = tail;
                }
            }
        };
        for tag in items.into_iter().rev() {
            acc = EffectRow::Extend {
                tag: tag.clone(),
                tail: Box::new(acc),
            };
        }
        acc
    }
}

impl PartialEq for EffectRow {
    fn eq(&self, other: &Self) -> bool {
        let mut a = self;
        let mut b = other;
        loop {
            match (a, b) {
                (EffectRow::Empty, EffectRow::Empty) => return true,
                (EffectRow::Var(x), EffectRow::Var(y)) => return x == y,
                (
                    EffectRow::Extend {
                        tag: ta,
                        tail: tail_a,
                    },
                    EffectRow::Extend {
                        tag: tb,
                        tail: tail_b,
                    },
                ) => {
                    if ta != tb {
                        return false;
                    }
                    a = tail_a;
                    b = tail_b;
                }
                _ => return false,
            }
        }
    }
}

impl Eq for EffectRow {}

impl fmt::Debug for EffectRow {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        let mut cur = self;
        loop {
            match cur {
                EffectRow::Empty => break,
                EffectRow::Var(id) => {
                    list.entry(id);
                    break;
                }
                EffectRow::Extend { tag, tail } => {
                    list.entry(tag);
                    cur = tail;
                }
            }
        }
        list.finish()
    }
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
                EffectRow::Empty => {
                    EffectTag::normalize_set(&mut tags);
                    return (tags, None);
                }
                EffectRow::Var(v) => {
                    EffectTag::normalize_set(&mut tags);
                    return (tags, Some(*v));
                }
                EffectRow::Extend { tag, tail } => {
                    tags.insert(tag.clone());
                    cur = tail;
                }
            }
        }
    }

    fn flatten_refs_capped(
        &self,
        max_steps: Option<usize>,
    ) -> (BTreeSet<&EffectTag>, Option<RowVarId>, bool) {
        let mut tags: BTreeSet<&EffectTag> = BTreeSet::new();
        let mut cur = self;
        let mut steps = 0usize;
        let mut truncated = false;
        let mut has_cond = false;
        let mut has_warn = false;
        let tail = loop {
            match cur {
                EffectRow::Empty => break None,
                EffectRow::Var(v) => break Some(*v),
                EffectRow::Extend { tag, tail } => {
                    if max_steps.is_some_and(|cap| steps >= cap) {
                        truncated = true;
                        break None;
                    }
                    steps += 1;
                    if tag.id == EffectTag::CONDITION_ID {
                        has_cond = true;
                    } else if tag.id == EffectTag::WARNING_ID {
                        has_warn = true;
                    }
                    tags.insert(tag);
                    cur = tail;
                }
            }
        };
        if has_cond {
            tags.retain(|t| t.id != EffectTag::CONDITION_NAMED_ID);
        }
        if has_warn {
            tags.retain(|t| t.id != EffectTag::WARNING_NAMED_ID);
        }
        (tags, tail, truncated)
    }
}

/// Literal singleton type (`"a"`, `0`, `True`, `False`) for exact
/// Castagna-style set-theoretic dispatch.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SingletonTy {
    Bool(bool),
    Int(i64),
    String(Arc<str>),
    Keyword(Arc<str>),
}

impl SingletonTy {
    /// Returns the primitive base type that widens this literal singleton.
    pub fn base_ty(&self) -> Ty {
        match self {
            SingletonTy::Bool(_) => Ty::Bool,
            SingletonTy::Int(_) => Ty::Int,
            SingletonTy::String(_) => Ty::String,
            SingletonTy::Keyword(_) => Ty::Keyword,
        }
    }
}

/// Static KikkoScript value type.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Keyword,
    Bytes,
    FloatArray,
    Regex,
    /// Uninhabited bottom type (`Never`, e.g. `Int & String`, `"a" & not "a"`).
    Never,
    /// Literal singleton type (`"a"`, `0`, `True`, `False`).
    Singleton(SingletonTy),
    /// Set-theoretic negation type (`not "a"`, `not 0`, `not Int`).
    Neg(Box<Ty>),
    /// Set-theoretic intersection type (`String & not "a"`, `("a" -> True) & ...`).
    Intersection(Vec<Ty>),
    Var(TyVarId),
    Tuple(Vec<Ty>),
    List(Box<Ty>),
    /// First-class immutable associative map `Map[k, v]`.
    Map(Box<Ty>, Box<Ty>),
    /// First-class immutable ordered set `Set[a]`.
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
    /// declared via `type Name[a, ...] = | Ctor ...`.
    Named(String, Vec<Ty>),
    /// First-class algebraic effect handle (`effect Ask`).
    EffectHandle {
        tag: EffectTag,
        arg: Box<Ty>,
        ret: Box<Ty>,
    },
    /// Rigid skolem type constant (used when checking universally quantified
    /// generic trait implementations such as `impl Size for List[a]` or
    /// `impl Describe for Tree[a] where Describe[a]` so method bodies cannot unsoundly
    /// assume concrete type arguments).
    Skolem(u64, String),
    /// Explicit Dotty-style set-theoretic union type (`A | B`), introduced via
    /// explicit type annotations in KikkoScript's Hybrid B type system.
    Union(Vec<Ty>),
}

/// Maximum number of union arms created while distributing `&` over `|`,
/// preventing exponential DNF blowup on pathological annotations.
const MAX_SET_DISTRIBUTE_TERMS: usize = 64;
/// Cumulative cloned-node budget shared across recursive `Ty::intersection`,
/// `Ty::subtract`, `Ty::union`, and `Ty::neg` distribution steps.
const MAX_SET_DISTRIBUTE_NODES: usize = 1024;
const MAX_SET_OP_DEPTH: usize = 16;

/// Counts string-weighted AST nodes inside `ty` iteratively up to `cap`,
/// covering every `Ty` variant including `FieldRow::Extend` and
/// `EffectRow::Extend` chains and charging `1 + s.len() / 64` on every
/// string-bearing variant so huge literal singletons, nominal names, labels,
/// and effect tags cannot bypass set-operation distribution budgets.
pub fn ty_node_count_capped(ty: &Ty, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut stack: Vec<&Ty> = alloc::vec![ty];
    let mut count: usize = 0;
    while let Some(cur) = stack.pop() {
        count = count.saturating_add(1);
        if count >= cap {
            return cap;
        }
        match cur {
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                stack.push(inner);
            }
            Ty::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            Ty::EffectHandle { tag, arg, ret } => {
                count = count.saturating_add(tag.name.len() / 64);
                if count >= cap {
                    return cap;
                }
                stack.push(arg);
                stack.push(ret);
            }
            Ty::Function { arg, ret, effect } => {
                stack.push(arg);
                stack.push(ret);
                let mut er = effect;
                while let EffectRow::Extend { tag, tail } = er {
                    count = count.saturating_add(1usize.saturating_add(tag.name.len() / 64));
                    if count.saturating_add(stack.len()) >= cap {
                        return cap;
                    }
                    er = tail;
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                if count.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                    return cap;
                }
                for x in xs {
                    stack.push(x);
                }
            }
            Ty::Named(name, xs) => {
                count = count.saturating_add(name.len() / 64);
                if count.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                    return cap;
                }
                for x in xs {
                    stack.push(x);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut r = row;
                while let FieldRow::Extend {
                    label,
                    ty: fty,
                    tail,
                } = r
                {
                    count = count.saturating_add(1usize.saturating_add(label.len() / 64));
                    if count.saturating_add(stack.len()) >= cap {
                        return cap;
                    }
                    stack.push(fty);
                    r = tail;
                }
            }
            Ty::Singleton(SingletonTy::String(s) | SingletonTy::Keyword(s)) => {
                count = count.saturating_add(s.len() / 64);
                if count >= cap {
                    return cap;
                }
            }
            Ty::Skolem(_, name) => {
                count = count.saturating_add(name.len() / 64);
                if count >= cap {
                    return cap;
                }
            }
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(SingletonTy::Bool(_) | SingletonTy::Int(_))
            | Ty::Var(_) => {}
        }
    }
    count
}

fn slice_node_count_capped(items: &[Ty], cap: usize) -> usize {
    let mut total: usize = 0;
    for item in items {
        let rem = cap.saturating_sub(total);
        if rem == 0 {
            return cap;
        }
        total = total.saturating_add(ty_node_count_capped(item, rem));
        if total >= cap {
            return cap;
        }
    }
    total
}

impl Ty {
    pub fn singleton_bool(b: bool) -> Ty {
        Ty::Singleton(SingletonTy::Bool(b))
    }

    pub fn singleton_int(n: i64) -> Ty {
        Ty::Singleton(SingletonTy::Int(n))
    }

    pub fn singleton_str(s: impl Into<Arc<str>>) -> Ty {
        Ty::Singleton(SingletonTy::String(s.into()))
    }

    pub fn singleton_keyword(k: impl Into<Arc<str>>) -> Ty {
        Ty::Singleton(SingletonTy::Keyword(k.into()))
    }

    /// Constructs a canonical set-theoretic negation `not inner`.
    #[allow(clippy::should_implement_trait)]
    pub fn neg(inner: Ty) -> Ty {
        let mut budget = MAX_SET_DISTRIBUTE_NODES;
        Self::neg_depth(inner, 0, &mut budget)
    }

    fn neg_depth(inner: Ty, depth: usize, budget: &mut usize) -> Ty {
        if depth >= MAX_SET_OP_DEPTH {
            return Ty::Neg(Box::new(inner));
        }
        match inner {
            Ty::Neg(x) => *x,
            Ty::Union(items) => {
                let negated: Vec<Ty> = items
                    .into_iter()
                    .map(|item| Self::neg_depth(item, depth + 1, budget))
                    .collect();
                Self::intersection_depth(negated, depth + 1, budget)
            }
            other => Ty::Neg(Box::new(other)),
        }
    }

    /// Constructs a canonical flattened, deduplicated, deterministically sorted
    /// union type so `Int | String` and `String | Int` are structurally equal.
    /// Drops `Never`, collapses `True | False` to `Bool`, absorbs singletons
    /// into their base type, and simplifies `X | (Base & not X)` back to `Base`.
    pub fn union(members: Vec<Ty>) -> Ty {
        let mut budget = MAX_SET_DISTRIBUTE_NODES;
        Self::union_depth(members, 0, &mut budget)
    }

    fn union_depth(members: Vec<Ty>, depth: usize, budget: &mut usize) -> Ty {
        let mut flat = Vec::new();
        fn push_flat(t: Ty, out: &mut Vec<Ty>) {
            match t {
                Ty::Never => {}
                Ty::Union(items) => {
                    for item in items {
                        push_flat(item, out);
                    }
                }
                other => out.push(other),
            }
        }
        for m in members {
            push_flat(m, &mut flat);
        }
        flat.sort_by(ty_canonical_cmp);
        flat.dedup_by(|a, b| ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal);

        // Simplify `X | (Base & not X & rest)` -> `Base & rest` when `X` is a singleton
        // (e.g. `"a" | (String & not "a")` -> `String`, `0 | (Int & not 0)` -> `Int`).
        let mut changed = true;
        let mut rounds = 0;
        while changed && rounds < 16 {
            changed = false;
            rounds += 1;
            let has_intersections = flat.iter().any(|t| matches!(t, Ty::Intersection(_)));
            if has_intersections {
                // Collect sorted singleton set once per round so each intersection
                // arm tests membership in O(log N) instead of O(|singletons| * |flat|).
                let mut singletons: Vec<SingletonTy> = flat
                    .iter()
                    .filter_map(|t| match t {
                        Ty::Singleton(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect();
                if !singletons.is_empty() {
                    singletons.sort();
                    singletons.dedup();
                    for slot in &mut flat {
                        if let Ty::Intersection(parts) = slot {
                            // Single O(P) scan for base-type presence eliminates both
                            // O(P^2) `parts.contains` and `matched_neg.contains` (`R19-A-M1`).
                            let mut p_has_bool = false;
                            let mut p_has_int = false;
                            let mut p_has_str = false;
                            let mut p_has_kw = false;
                            for part in parts.iter() {
                                match part {
                                    Ty::Bool => p_has_bool = true,
                                    Ty::Int => p_has_int = true,
                                    Ty::String => p_has_str = true,
                                    Ty::Keyword => p_has_kw = true,
                                    _ => {}
                                }
                            }
                            if p_has_bool || p_has_int || p_has_str || p_has_kw {
                                let before = parts.len();
                                parts.retain(|p| match p {
                                    Ty::Neg(inner) => match &**inner {
                                        Ty::Singleton(s) => {
                                            let base_present = match s {
                                                SingletonTy::Bool(_) => p_has_bool,
                                                SingletonTy::Int(_) => p_has_int,
                                                SingletonTy::String(_) => p_has_str,
                                                SingletonTy::Keyword(_) => p_has_kw,
                                            };
                                            !(base_present && singletons.binary_search(s).is_ok())
                                        }
                                        _ => true,
                                    },
                                    _ => true,
                                });
                                if parts.len() != before {
                                    let reduced = core::mem::take(parts);
                                    *slot = Self::intersection_depth(
                                        reduced,
                                        depth.saturating_add(1),
                                        budget,
                                    );
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            // Single O(N) pass for base-type and Boolean-singleton presence.
            let mut has_true = false;
            let mut has_false = false;
            let mut has_bool = false;
            let mut has_int = false;
            let mut has_str = false;
            let mut has_kw = false;
            for t in &flat {
                match t {
                    Ty::Singleton(SingletonTy::Bool(true)) => has_true = true,
                    Ty::Singleton(SingletonTy::Bool(false)) => has_false = true,
                    Ty::Bool => has_bool = true,
                    Ty::Int => has_int = true,
                    Ty::String => has_str = true,
                    Ty::Keyword => has_kw = true,
                    _ => {}
                }
            }
            // Collapse `True | False` -> `Bool`.
            if has_true && has_false {
                flat.retain(|t| !matches!(t, Ty::Singleton(SingletonTy::Bool(_))));
                if !has_bool {
                    flat.push(Ty::Bool);
                    has_bool = true;
                }
                changed = true;
            }
            // Absorb singletons and cofinite subsets covered by their base type.
            if has_bool || has_int || has_str || has_kw || flat.iter().any(|t| matches!(t, Ty::Never)) {
                let before = flat.len();
                flat.retain(|t| match t {
                    Ty::Never => false,
                    Ty::Singleton(SingletonTy::Bool(_)) => !has_bool,
                    Ty::Singleton(SingletonTy::Int(_)) => !has_int,
                    Ty::Singleton(SingletonTy::String(_)) => !has_str,
                    Ty::Singleton(SingletonTy::Keyword(_)) => !has_kw,
                    Ty::Intersection(parts) => {
                        !(has_bool && parts.contains(&Ty::Bool)
                            || has_int && parts.contains(&Ty::Int)
                            || has_str && parts.contains(&Ty::String)
                            || has_kw && parts.contains(&Ty::Keyword))
                    }
                    _ => true,
                });
                if flat.len() != before {
                    changed = true;
                }
            }
        }

        flat.sort_by(ty_canonical_cmp);
        flat.dedup_by(|a, b| ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal);
        if flat.is_empty() {
            Ty::Never
        } else if flat.len() == 1 {
            flat.pop().unwrap()
        } else {
            Ty::Union(flat)
        }
    }

    /// Deduplicates `items` in `O(N log N)` while preserving first-seen
    /// declaration order (required for Castagna function intersection arm order).
    fn dedup_preserve_order(items: &mut Vec<Ty>) {
        if items.len() <= 1 {
            return;
        }
        let mut order: Vec<usize> = (0..items.len()).collect();
        order.sort_by(|&a, &b| ty_canonical_cmp(&items[a], &items[b]).then_with(|| a.cmp(&b)));
        let mut keep = alloc::vec![true; items.len()];
        for w in order.windows(2) {
            if ty_canonical_cmp(&items[w[0]], &items[w[1]]) == core::cmp::Ordering::Equal {
                keep[w[1]] = false;
            }
        }
        let mut idx = 0usize;
        items.retain(|_| {
            let k = keep[idx];
            idx += 1;
            k
        });
    }

    /// Constructs a canonical set-theoretic intersection `A & B & ...`.
    /// Simplifies disjoint base/singleton types to `Never`, absorbs redundant
    /// supertypes (`"a" & String -> "a"`), reduces `Bool & not True -> False`,
    /// and preserves declaration order for function intersection arms so
    /// diagnostics match source order.
    pub fn intersection(members: Vec<Ty>) -> Ty {
        let mut budget = MAX_SET_DISTRIBUTE_NODES;
        Self::intersection_depth(members, 0, &mut budget)
    }

    fn intersection_depth(members: Vec<Ty>, depth: usize, budget: &mut usize) -> Ty {
        const MAX_PAIRWISE_INTER_TERMS: usize = 128;
        const MAX_NEG_POS_PRODUCT: usize = 4_096;

        let mut flat = Vec::new();
        fn push_flat(t: Ty, out: &mut Vec<Ty>) {
            match t {
                Ty::Intersection(items) => {
                    for item in items {
                        push_flat(item, out);
                    }
                }
                other => out.push(other),
            }
        }
        for m in members {
            push_flat(m, &mut flat);
        }
        if flat.is_empty() {
            return Ty::Never;
        }
        if flat.iter().any(|t| matches!(t, Ty::Never)) {
            return Ty::Never;
        }
        Self::dedup_preserve_order(&mut flat);

        // Node-weighted bounded distributivity over unions:
        // `(A | B) & C` -> `(A & C) | (B & C)`, debiting the cloned AST node
        // count of `flat` across every union arm before cloning `flat`.
        if depth < MAX_SET_OP_DEPTH && *budget > 0 {
            if let Some(u_idx) = flat.iter().position(|t| matches!(t, Ty::Union(_))) {
                let union_ty = flat.remove(u_idx);
                if let Ty::Union(u_members) = union_ty {
                    let cap = budget.saturating_add(1);
                    let flat_nodes = slice_node_count_capped(&flat, cap).max(1);
                    let clone_cost = flat_nodes.saturating_mul(u_members.len());
                    if u_members.len() <= MAX_SET_DISTRIBUTE_TERMS && clone_cost <= *budget {
                        *budget -= clone_cost;
                        let distributed: Vec<Ty> = u_members
                            .into_iter()
                            .map(|branch| {
                                let mut next = Vec::with_capacity(flat.len() + 1);
                                next.push(branch);
                                next.extend(flat.iter().cloned());
                                Self::intersection_depth(next, depth + 1, budget)
                            })
                            .collect();
                        return Self::union_depth(distributed, depth + 1, budget);
                    } else {
                        flat.insert(u_idx, Ty::Union(u_members));
                    }
                }
            }
        }

        let mut positives: Vec<Ty> = Vec::new();
        let mut negatives: Vec<Ty> = Vec::new();
        for item in flat {
            match item {
                Ty::Neg(inner) => negatives.push(*inner),
                other => positives.push(other),
            }
        }
        Self::dedup_preserve_order(&mut positives);
        negatives.sort_by(ty_canonical_cmp);
        negatives.dedup_by(|a, b| ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal);

        // Any tuple containing an uninhabited slot (`Never`) is uninhabited.
        if positives
            .iter()
            .any(|p| matches!(p, Ty::Tuple(xs) if xs.iter().any(|x| matches!(x, Ty::Never))))
        {
            return Ty::Never;
        }

        // Collapse multiple positive equal-length tuples componentwise:
        // `(A0, A1, ...) & (B0, B1, ...) == (A0 & B0, A1 & B1, ...)`.
        if depth < MAX_SET_OP_DEPTH {
            let mut merged_tuple: Option<Vec<Ty>> = None;
            let mut other_positives: Vec<Ty> = Vec::with_capacity(positives.len());
            for p in positives {
                match p {
                    Ty::Tuple(xs) => match merged_tuple {
                        None => merged_tuple = Some(xs),
                        Some(acc) => {
                            if acc.len() != xs.len() {
                                return Ty::Never;
                            }
                            let combined: Vec<Ty> = acc
                                .into_iter()
                                .zip(xs)
                                .map(|(x, y)| {
                                    Self::intersection_depth(alloc::vec![x, y], depth + 1, budget)
                                })
                                .collect();
                            if combined.iter().any(|t| matches!(t, Ty::Never)) {
                                return Ty::Never;
                            }
                            merged_tuple = Some(combined);
                        }
                    },
                    other => other_positives.push(other),
                }
            }
            if let Some(t) = merged_tuple {
                other_positives.push(Ty::Tuple(t));
            }
            positives = other_positives;
        }

        // Pairwise check among positives for disjointness (bounded to avoid O(P^2)
        // on huge intersections; for oversized intersections run a fast O(P)
        // check against the first positive, which is conservatively sound).
        if positives.len() <= MAX_PAIRWISE_INTER_TERMS {
            for i in 0..positives.len() {
                for j in (i + 1)..positives.len() {
                    if concrete_types_disjoint(&positives[i], &positives[j]) {
                        return Ty::Never;
                    }
                }
            }
        } else if let Some(first) = positives.first() {
            for other in &positives[1..] {
                if concrete_types_disjoint(first, other) {
                    return Ty::Never;
                }
            }
        }
        // Drop redundant wider base types when a tighter singleton is present
        // (e.g. `String & "a"` -> `"a"`).
        let mut has_bool_s = false;
        let mut has_int_s = false;
        let mut has_str_s = false;
        let mut has_kw_s = false;
        let mut has_bool_base = false;
        for p in &positives {
            match p {
                Ty::Singleton(SingletonTy::Bool(_)) => has_bool_s = true,
                Ty::Singleton(SingletonTy::Int(_)) => has_int_s = true,
                Ty::Singleton(SingletonTy::String(_)) => has_str_s = true,
                Ty::Singleton(SingletonTy::Keyword(_)) => has_kw_s = true,
                Ty::Bool => has_bool_base = true,
                _ => {}
            }
        }
        if has_bool_s || has_int_s || has_str_s || has_kw_s {
            positives.retain(|p| match p {
                Ty::Bool => !has_bool_s,
                Ty::Int => !has_int_s,
                Ty::String => !has_str_s,
                Ty::Keyword => !has_kw_s,
                _ => true,
            });
            if has_bool_s {
                has_bool_base = false;
            }
        }

        // Finite-domain Boolean complement reduction:
        // `Bool & not True` -> `False`, `Bool & not False` -> `True`.
        let mut bool_reduced = false;
        if has_bool_base && !negatives.is_empty() {
            let neg_true = negatives
                .binary_search_by(|n| ty_canonical_cmp(n, &Ty::singleton_bool(true)))
                .is_ok();
            let neg_false = negatives
                .binary_search_by(|n| ty_canonical_cmp(n, &Ty::singleton_bool(false)))
                .is_ok();
            if neg_true && neg_false {
                return Ty::Never;
            } else if neg_true {
                positives.retain(|p| *p != Ty::Bool);
                positives.push(Ty::singleton_bool(false));
                negatives.retain(|n| *n != Ty::singleton_bool(true));
                bool_reduced = true;
            } else if neg_false {
                positives.retain(|p| *p != Ty::Bool);
                positives.push(Ty::singleton_bool(true));
                negatives.retain(|n| *n != Ty::singleton_bool(false));
                bool_reduced = true;
            }
        }

        // Re-check positives after Bool reduction (bounded to avoid O(P^2)).
        if bool_reduced {
            if positives.len() <= MAX_PAIRWISE_INTER_TERMS {
                for i in 0..positives.len() {
                    for j in (i + 1)..positives.len() {
                        if concrete_types_disjoint(&positives[i], &positives[j]) {
                            return Ty::Never;
                        }
                    }
                }
            } else if let Some(last) = positives.last() {
                for other in &positives[..positives.len() - 1] {
                    if concrete_types_disjoint(other, last) {
                        return Ty::Never;
                    }
                }
            }
        }

        // Simplify negatives against positives (negatives is already deduplicated).
        let mut kept_negatives = Vec::new();
        if !negatives.is_empty() {
            if positives.len().saturating_mul(negatives.len()) <= MAX_NEG_POS_PRODUCT {
                for n in negatives {
                    // If any positive is guaranteed inside `n`, `p & not n` is empty.
                    if positives.iter().any(|p| {
                        ty_canonical_cmp(p, &n) == core::cmp::Ordering::Equal
                            || concrete_strict_subtype(p, &n)
                    }) {
                        return Ty::Never;
                    }
                    // If some positive is already disjoint from `n`, `not n` is redundant.
                    if positives.iter().any(|p| concrete_types_disjoint(p, &n)) {
                        continue;
                    }
                    kept_negatives.push(n);
                }
            } else {
                // Linearithmic exact-match contradiction check; skip quadratic
                // pairwise disjointness simplification (conservatively sound).
                let mut sorted_pos: Vec<&Ty> = positives.iter().collect();
                sorted_pos.sort_by(|a, b| ty_canonical_cmp(a, b));
                for n in negatives {
                    if sorted_pos
                        .binary_search_by(|p| ty_canonical_cmp(p, &n))
                        .is_ok()
                    {
                        return Ty::Never;
                    }
                    kept_negatives.push(n);
                }
            }
        }

        // Preserve declaration order when intersecting function signatures
        // (so "arm 4 of 4" in diagnostics matches source order).
        let all_fns =
            kept_negatives.is_empty() && positives.iter().all(|p| matches!(p, Ty::Function { .. }));
        if !all_fns {
            positives.sort_by(ty_canonical_cmp);
            positives.dedup_by(|a, b| ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal);
            kept_negatives.sort_by(ty_canonical_cmp);
            kept_negatives.dedup_by(|a, b| ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal);
        }

        let mut result = positives;
        for n in kept_negatives {
            result.push(Ty::Neg(Box::new(n)));
        }
        if result.is_empty() {
            Ty::Never
        } else if result.len() == 1 {
            result.pop().unwrap()
        } else {
            Ty::Intersection(result)
        }
    }

    /// Computes set-theoretic type difference `a \ b` (`a & not b`) with
    /// De Morgan expansion, bounded recursion depth, and a cumulative
    /// cloned-node budget.
    pub fn subtract(a: &Ty, b: &Ty) -> Ty {
        let mut budget = MAX_SET_DISTRIBUTE_NODES;
        Self::subtract_depth(a, b, 0, &mut budget)
    }

    fn subtract_fallback(a: &Ty, b: &Ty, depth: usize) -> Ty {
        let mut zero_budget = 0usize;
        Self::intersection_depth(
            alloc::vec![a.clone(), Ty::Neg(Box::new(b.clone()))],
            depth,
            &mut zero_budget,
        )
    }

    fn subtract_depth(a: &Ty, b: &Ty, depth: usize, budget: &mut usize) -> Ty {
        if matches!(a, Ty::Never) || ty_canonical_cmp(a, b) == core::cmp::Ordering::Equal {
            return Ty::Never;
        }
        if matches!(b, Ty::Never) {
            return a.clone();
        }
        if concrete_strict_subtype(a, b) {
            return Ty::Never;
        }
        if concrete_types_disjoint(a, b) {
            return a.clone();
        }
        if depth >= MAX_SET_OP_DEPTH || *budget == 0 {
            return Self::subtract_fallback(a, b, depth);
        }
        *budget = budget.saturating_sub(1);
        match (a, b) {
            (Ty::Union(ms), _) => {
                let cap = budget.saturating_add(1);
                let b_nodes = ty_node_count_capped(b, cap).max(1);
                let clone_cost = b_nodes.saturating_mul(ms.len());
                if ms.len() > MAX_SET_DISTRIBUTE_TERMS || clone_cost > *budget {
                    return Self::subtract_fallback(a, b, depth);
                }
                *budget -= clone_cost;
                let parts: Vec<Ty> = ms
                    .iter()
                    .map(|m| Self::subtract_depth(m, b, depth + 1, budget))
                    .collect();
                Self::union_depth(parts, depth + 1, budget)
            }
            (_, Ty::Union(ms)) => {
                let cap = budget.saturating_add(1);
                let a_nodes = ty_node_count_capped(a, cap).max(1);
                if ms.len() > MAX_SET_DISTRIBUTE_TERMS
                    || a_nodes.saturating_mul(ms.len()) > *budget
                {
                    return Self::subtract_fallback(a, b, depth);
                }
                let mut cur = a.clone();
                for (idx, m) in ms.iter().enumerate() {
                    let cur_nodes = ty_node_count_capped(&cur, budget.saturating_add(1)).max(1);
                    if cur_nodes > *budget {
                        let rest = if idx + 1 == ms.len() {
                            m.clone()
                        } else {
                            Ty::Union(ms[idx..].to_vec())
                        };
                        return Self::subtract_fallback(&cur, &rest, depth);
                    }
                    *budget -= cur_nodes;
                    cur = Self::subtract_depth(&cur, m, depth + 1, budget);
                    if matches!(cur, Ty::Never) {
                        return Ty::Never;
                    }
                }
                cur
            }
            (_, Ty::Intersection(ms)) => {
                // `A \ (B1 & B2) == (A \ B1) | (A \ B2)`.
                let cap = budget.saturating_add(1);
                let a_nodes = ty_node_count_capped(a, cap).max(1);
                let clone_cost = a_nodes.saturating_mul(ms.len());
                if ms.len() > MAX_SET_DISTRIBUTE_TERMS || clone_cost > *budget {
                    return Self::subtract_fallback(a, b, depth);
                }
                *budget -= clone_cost;
                let parts: Vec<Ty> = ms
                    .iter()
                    .map(|m| Self::subtract_depth(a, m, depth + 1, budget))
                    .collect();
                Self::union_depth(parts, depth + 1, budget)
            }
            (_, Ty::Neg(inner)) => {
                // `A \ (not X) == A & X`.
                Self::intersection_depth(alloc::vec![a.clone(), (**inner).clone()], depth + 1, budget)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                // Exact Cartesian product difference for arbitrary-arity tuples:
                // `(A0, ..., Ak-1) \ (B0, ..., Bk-1) = U_i (A0&B0, ..., Ai\Bi, ..., Ak-1)`.
                let cap = budget.saturating_add(1);
                let xs_nodes = slice_node_count_capped(xs, cap);
                let ys_nodes = slice_node_count_capped(ys, cap.saturating_sub(xs_nodes));
                let clone_cost = xs_nodes.saturating_add(ys_nodes).max(1).saturating_mul(xs.len());
                if xs.len() > MAX_SET_DISTRIBUTE_TERMS || clone_cost > *budget {
                    return Self::subtract_fallback(a, b, depth);
                }
                *budget -= clone_cost;
                let mut slices: Vec<Ty> = Vec::new();
                let mut prefix: Vec<Ty> = Vec::with_capacity(xs.len());
                for i in 0..xs.len() {
                    let diff_i = Self::subtract_depth(&xs[i], &ys[i], depth + 1, budget);
                    if !matches!(diff_i, Ty::Never) {
                        if !prefix.is_empty() {
                            let p_nodes =
                                slice_node_count_capped(&prefix, budget.saturating_add(1));
                            if p_nodes > *budget {
                                return Self::subtract_fallback(a, b, depth);
                            }
                            *budget -= p_nodes;
                        }
                        let mut tuple_slots = Vec::with_capacity(xs.len());
                        tuple_slots.extend(prefix.iter().cloned());
                        tuple_slots.push(diff_i);
                        tuple_slots.extend(xs[(i + 1)..].iter().cloned());
                        if !tuple_slots.iter().any(|t| matches!(t, Ty::Never)) {
                            slices.push(Ty::Tuple(tuple_slots));
                        }
                    }
                    let inter_i = Self::intersection_depth(
                        alloc::vec![xs[i].clone(), ys[i].clone()],
                        depth + 1,
                        budget,
                    );
                    if matches!(inter_i, Ty::Never) {
                        break;
                    }
                    prefix.push(inter_i);
                }
                Self::union_depth(slices, depth + 1, budget)
            }
            _ => Self::intersection_depth(
                alloc::vec![a.clone(), Ty::Neg(Box::new(b.clone()))],
                depth + 1,
                budget,
            ),
        }
    }
}

/// Returns `true` when `sub` is strictly contained in `sup` for concrete
/// primitive/singleton types (e.g. `"a" < String`, `0 < Int`, `True < Bool`).
pub fn concrete_strict_subtype(sub: &Ty, sup: &Ty) -> bool {
    matches!(
        (sub, sup),
        (Ty::Singleton(SingletonTy::Bool(_)), Ty::Bool)
            | (Ty::Singleton(SingletonTy::Int(_)), Ty::Int)
            | (Ty::Singleton(SingletonTy::String(_)), Ty::String)
            | (Ty::Singleton(SingletonTy::Keyword(_)), Ty::Keyword)
    )
}

/// Internal separator delimiting a nominal type's user-facing display name
/// from its defining module provenance suffix (`"Secret\x1f<origin>"`).
pub const NOMINAL_PROVENANCE_SEP: char = '\x1f';

/// Strips any internal defining-module provenance suffix from a [`Ty::Named`]
/// identifier, returning the user-facing display name.
#[inline]
pub fn nominal_display_name(raw: &str) -> &str {
    raw.split(NOMINAL_PROVENANCE_SEP).next().unwrap_or(raw)
}

/// Returns `true` when two concrete non-variable types have provably empty
/// intersection at runtime.
pub fn concrete_types_disjoint(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Never, _) | (_, Ty::Never) => true,
        (Ty::Var(_), _)
        | (_, Ty::Var(_))
        | (Ty::Skolem(_, _), _)
        | (_, Ty::Skolem(_, _))
        | (Ty::Neg(_), _)
        | (_, Ty::Neg(_))
        | (Ty::Union(_), _)
        | (_, Ty::Union(_))
        | (Ty::Intersection(_), _)
        | (_, Ty::Intersection(_))
        | (Ty::Named(_, _), _)
        | (_, Ty::Named(_, _)) => false,
        // Callable subtypes (`Set`, `Keyword`, `:kw`, `Regex`, `EffectHandle`,
        // bare-label `Variant`) inhabit `Ty::Function` at runtime.
        (Ty::Function { .. }, other) | (other, Ty::Function { .. }) => !matches!(
            other,
            Ty::Function { .. }
                | Ty::Set(_)
                | Ty::Keyword
                | Ty::Singleton(SingletonTy::Keyword(_))
                | Ty::Regex
                | Ty::EffectHandle { .. }
                | Ty::Variant(_)
        ),
        (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 != s2,
        (Ty::Singleton(s), other) | (other, Ty::Singleton(s)) => &s.base_ty() != other,
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            xs.len() != ys.len()
                || xs
                    .iter()
                    .zip(ys.iter())
                    .any(|(x, y)| concrete_types_disjoint(x, y))
        }
        _ => ty_head_tag(a) != ty_head_tag(b),
    }
}

fn ty_head_tag(ty: &Ty) -> u8 {
    match ty {
        Ty::Unit => 1,
        Ty::Bool => 2,
        Ty::Int => 3,
        Ty::Float => 4,
        Ty::Rat => 5,
        Ty::String => 6,
        Ty::Keyword => 19,
        Ty::Bytes => 7,
        Ty::FloatArray => 8,
        Ty::Regex => 9,
        Ty::Tuple(_) => 10,
        Ty::List(_) => 11,
        Ty::Map(_, _) => 12,
        Ty::Set(_) => 13,
        Ty::Function { .. } => 14,
        Ty::Record(_) => 15,
        Ty::Variant(_) => 16,
        Ty::Named(_, _) => 17,
        Ty::EffectHandle { .. } => 18,
        _ => 0,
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
        Ty::Keyword => 25,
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
        Ty::Never => 21,
        Ty::Singleton(_) => 22,
        Ty::Neg(_) => 23,
        Ty::Intersection(_) => 24,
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
        | (Ty::Keyword, Ty::Keyword)
        | (Ty::Bytes, Ty::Bytes)
        | (Ty::FloatArray, Ty::FloatArray)
        | (Ty::Regex, Ty::Regex)
        | (Ty::Never, Ty::Never) => Ordering::Equal,
        (Ty::Singleton(s1), Ty::Singleton(s2)) => s1.cmp(s2),
        (Ty::Neg(a), Ty::Neg(b)) => ty_canonical_cmp(a, b),
        (Ty::Var(x), Ty::Var(y)) => x.cmp(y),
        (Ty::Tuple(xs), Ty::Tuple(ys))
        | (Ty::Union(xs), Ty::Union(ys))
        | (Ty::Intersection(xs), Ty::Intersection(ys)) => {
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

/// Declarative registry of reserved built-in type names and their type arities.
pub const BUILTIN_TYPE_NAMES: &[(&str, usize)] = &[
    ("Int", 0),
    ("Float", 0),
    ("Rat", 0),
    ("Bool", 0),
    ("String", 0),
    ("Keyword", 0),
    ("Bytes", 0),
    ("F64Array", 0),
    ("Regex", 0),
    ("UserData", 0),
    ("Never", 0),
    ("List", 1),
    ("Set", 1),
    ("Map", 2),
];

/// Returns `true` if `name` is a reserved built-in type name that cannot be
/// shadowed by user `type`, `record`, or `trait` declarations.
#[inline]
pub fn is_reserved_builtin_type_name(name: &str) -> bool {
    builtin_type_arity(name).is_some()
}

/// Returns the expected type-argument arity if `name` is a reserved built-in
/// type name.
#[inline]
pub fn builtin_type_arity(name: &str) -> Option<usize> {
    BUILTIN_TYPE_NAMES
        .iter()
        .find_map(|&(n, arity)| (n == name).then_some(arity))
}

/// Constructs a built-in [`Ty`] from its canonical type name and already-resolved
/// type arguments. Returns `None` if `name` is not a built-in type or the
/// argument count does not match [`builtin_type_arity`].
pub fn builtin_type_from_name(name: &str, args: Vec<Ty>) -> Option<Ty> {
    match (name, args.len()) {
        ("Int", 0) => Some(Ty::Int),
        ("Float", 0) => Some(Ty::Float),
        ("Rat", 0) => Some(Ty::Rat),
        ("Bool", 0) => Some(Ty::Bool),
        ("String", 0) => Some(Ty::String),
        ("Keyword", 0) => Some(Ty::Keyword),
        ("Bytes", 0) => Some(Ty::Bytes),
        ("F64Array", 0) => Some(Ty::FloatArray),
        ("Regex", 0) => Some(Ty::Regex),
        ("UserData", 0) => Some(Ty::Named(String::from("UserData"), Vec::new())),
        ("Never", 0) => Some(Ty::Never),
        ("List", 1) => {
            let mut it = args.into_iter();
            Some(Ty::List(Box::new(it.next()?)))
        }
        ("Set", 1) => {
            let mut it = args.into_iter();
            Some(Ty::Set(Box::new(it.next()?)))
        }
        ("Map", 2) => {
            let mut it = args.into_iter();
            Some(Ty::Map(Box::new(it.next()?), Box::new(it.next()?)))
        }
        _ => None,
    }
}

/// A static single- or multi-parameter trait bound in a polymorphic [`Scheme`],
/// optionally parameterized by an effect row variable (`Render a can e => ...`
/// or `Accepts pat val can e => ...`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitBound {
    pub trait_name: String,
    pub ty_vars: Vec<TyVarId>,
    pub eff_var: Option<RowVarId>,
}

impl TraitBound {
    /// Returns the internal target type (`Ty::Var(v)` for 1-parameter traits,
    /// `Ty::Tuple([Ty::Var(v0), ...])` for multi-parameter traits).
    pub fn target_ty(&self) -> Ty {
        if self.ty_vars.len() == 1 {
            Ty::Var(self.ty_vars[0])
        } else {
            Ty::Tuple(self.ty_vars.iter().map(|&v| Ty::Var(v)).collect())
        }
    }
}

/// Read-only field/record constraint attached to a polymorphic type variable
/// (`r has { field :: T, ... }`, `AnyRecord` when `fields` is empty, and
/// optional homogeneity for `record-to-map` / `grammar-*`).
///
/// Satisfied by any unsealed nominal `record` (`Ty::Named` resolving to a
/// declared `record`) OR any structural `Ty::Record(FieldRow)`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RecordConstraint {
    pub fields: BTreeMap<String, Ty>,
    pub homogeneous: Option<Ty>,
}

impl RecordConstraint {
    pub fn any() -> Self {
        RecordConstraint {
            fields: BTreeMap::new(),
            homogeneous: None,
        }
    }

    pub fn single(field: String, ty: Ty) -> Self {
        let mut fields = BTreeMap::new();
        fields.insert(field, ty);
        RecordConstraint {
            fields,
            homogeneous: None,
        }
    }

    pub fn from_fields(fields: BTreeMap<String, Ty>) -> Self {
        RecordConstraint {
            fields,
            homogeneous: None,
        }
    }

    pub fn homogeneous(elem_ty: Ty) -> Self {
        RecordConstraint {
            fields: BTreeMap::new(),
            homogeneous: Some(elem_ty),
        }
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
    /// Qualified Rémy lacks predicates `(row_var, absent_keys)` asserting that
    /// none of `absent_keys` may appear in `row_var` (set by `{ k, ..rest }`).
    pub lacks_rows: Vec<(RowVarId, BTreeSet<String>)>,
    /// Qualified read-only field/record constraints `(ty_var, RecordConstraint)`
    /// powering `r.field`, `.field`, anonymous `{ x, y }`, `{ field :: T, .. }`,
    /// `r has { field :: T } => ...`, `record-keys`, `record-has`, and `record-to-map`.
    pub record_constraints: Vec<(TyVarId, RecordConstraint)>,
    /// Qualified single-parameter trait bounds elaborated to compile-time
    /// dictionary parameters (e.g. `Describe a => a -> String` or
    /// `Render a can e => a -> String can e`).
    pub trait_bounds: Vec<TraitBound>,
    /// Quantified `TyVarId`s whose values flow into a dynamically-typed escape
    /// sink (`raise`, `warn`, `k.restart`, `k.try-restart`, or an effectful
    /// trait method) so instantiation preserves escape tracking across
    /// compilation units, pre-compiled prelude/stdlib snapshots, and REPL
    /// turns (`R20-B-C1`).
    pub escape_sink_ty_vars: Vec<TyVarId>,
    /// Quantified `RowVarId`s (effect or field rows) whose contents flow into
    /// a dynamically-typed escape sink (`R20-B-C1`).
    pub escape_sink_row_vars: Vec<RowVarId>,
    pub ty: Ty,
}

impl Scheme {
    pub fn mono(ty: Ty) -> Self {
        Scheme {
            ty_vars: Vec::new(),
            row_vars: Vec::new(),
            homogeneous_rows: Vec::new(),
            lacks_rows: Vec::new(),
            record_constraints: Vec::new(),
            trait_bounds: Vec::new(),
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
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
            if names.len() == 1 {
                write!(f, " can {}", names[0])?;
            } else {
                write!(f, " can ({})", names.join(", "))?;
            }
        }
        Ok(())
    }
}

impl Scheme {
    /// Formats this type scheme with a strict byte/node budget so pathological
    /// deeply nested or oversized inferred types cannot allocate unbounded
    /// strings during IDE hover inspection. Truncated output ends with `...`.
    pub fn format_capped(&self, max_bytes: usize) -> String {
        let mut printer = PrettyPrinter::new_capped(
            &self.ty_vars,
            &self.record_constraints,
            &self.trait_bounds,
            &self.ty,
            max_bytes.saturating_mul(2).max(256),
        );
        let body = printer.fmt_ty(&self.ty, false);
        printer.visit_constraint_vars();
        let rendered = if printer.has_constraints() {
            let constraints = printer.format_constraints();
            format!("{} => {}", constraints, body)
        } else {
            body
        };
        if rendered.len() <= max_bytes {
            rendered
        } else {
            let keep = max_bytes.saturating_sub(3);
            let mut cut = keep.min(rendered.len());
            while cut > 0 && !rendered.is_char_boundary(cut) {
                cut -= 1;
            }
            let mut out = String::with_capacity(cut + 3);
            out.push_str(&rendered[..cut]);
            out.push_str("...");
            out
        }
    }
}

impl Display for Scheme {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut printer = PrettyPrinter::new(
            &self.ty_vars,
            &self.record_constraints,
            &self.trait_bounds,
            &self.ty,
        );
        let body = printer.fmt_ty(&self.ty, false);
        printer.visit_constraint_vars();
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
        let mut printer = PrettyPrinter::new(&[], &[], &[], self);
        write!(f, "{}", printer.fmt_ty(self, false))
    }
}

fn format_effect_tag_names(tags: &BTreeSet<EffectTag>) -> Vec<String> {
    let refs: BTreeSet<&EffectTag> = tags.iter().collect();
    format_effect_tag_names_refs_capped(&refs, None)
}

fn format_effect_tag_names_refs_capped(
    tags: &BTreeSet<&EffectTag>,
    mut byte_budget: Option<&mut usize>,
) -> Vec<String> {
    let mut name_counts: HashMap<&str, usize> = HashMap::new();
    if let Some(ref rem) = byte_budget {
        let cap = (**rem).max(64);
        for tag in tags.iter().take(cap) {
            *name_counts.entry(tag.name.as_str()).or_insert(0) += 1;
        }
    } else {
        for tag in tags {
            *name_counts.entry(tag.name.as_str()).or_insert(0) += 1;
        }
    }
    let mut out = Vec::with_capacity(tags.len().min(64));
    for tag in tags {
        if let Some(ref mut rem) = byte_budget {
            if **rem == 0 {
                out.push("...".to_string());
                break;
            }
            **rem = rem.saturating_sub(tag.name.len().max(1));
        }
        if name_counts.get(tag.name.as_str()).copied().unwrap_or(0) > 1 {
            out.push(format!("{}#{}", tag.name, tag.id));
        } else {
            out.push(tag.name.clone());
        }
    }
    out
}

struct PrettyPrinter {
    ty_kinds: HashMap<TyVarId, VarKind>,
    record_constraints: HashMap<TyVarId, RecordConstraint>,
    inline_record_vars: BTreeSet<TyVarId>,
    visiting_inline: BTreeSet<TyVarId>,
    trait_bounds: Vec<TraitBound>,
    ty_names: HashMap<TyVarId, String>,
    ty_order: Vec<TyVarId>,
    row_names: HashMap<RowVarId, String>,
    eff_names: HashMap<RowVarId, String>,
    eff_var_counts: HashMap<RowVarId, usize>,
    next_ty: usize,
    next_row: usize,
    next_eff: usize,
    byte_budget: Option<usize>,
    depth: usize,
    max_depth: Option<usize>,
}

impl PrettyPrinter {
    fn new(
        ty_vars: &[(TyVarId, VarKind)],
        record_constraints: &[(TyVarId, RecordConstraint)],
        trait_bounds: &[TraitBound],
        root: &Ty,
    ) -> Self {
        Self::new_inner(ty_vars, record_constraints, trait_bounds, root, None, None)
    }

    fn new_capped(
        ty_vars: &[(TyVarId, VarKind)],
        record_constraints: &[(TyVarId, RecordConstraint)],
        trait_bounds: &[TraitBound],
        root: &Ty,
        byte_budget: usize,
    ) -> Self {
        Self::new_inner(
            ty_vars,
            record_constraints,
            trait_bounds,
            root,
            Some(byte_budget),
            Some(48),
        )
    }

    fn new_inner(
        ty_vars: &[(TyVarId, VarKind)],
        record_constraints: &[(TyVarId, RecordConstraint)],
        trait_bounds: &[TraitBound],
        root: &Ty,
        byte_budget: Option<usize>,
        max_depth: Option<usize>,
    ) -> Self {
        let mut eff_steps = byte_budget.map(|b| b.saturating_mul(8).max(4_096));
        let mut eff_var_counts = HashMap::new();
        count_eff_vars_in_ty(root, &mut eff_var_counts, max_depth, eff_steps.as_mut());
        for (_, rc) in record_constraints {
            if eff_steps == Some(0) {
                break;
            }
            for fty in rc.fields.values() {
                if eff_steps == Some(0) {
                    break;
                }
                count_eff_vars_in_ty(fty, &mut eff_var_counts, max_depth, eff_steps.as_mut());
            }
            if let Some(ref hom) = rc.homogeneous {
                if eff_steps != Some(0) {
                    count_eff_vars_in_ty(hom, &mut eff_var_counts, max_depth, eff_steps.as_mut());
                }
            }
        }
        for bound in trait_bounds {
            if eff_steps == Some(0) {
                break;
            }
            if let Some(ref mut rem) = eff_steps {
                *rem = rem.saturating_sub(1);
            }
            if let Some(ev) = bound.eff_var {
                *eff_var_counts.entry(ev).or_insert(0) += 1;
            }
        }
        let ty_kinds: HashMap<TyVarId, VarKind> = ty_vars.iter().copied().collect();
        let rc_map: HashMap<TyVarId, RecordConstraint> = record_constraints.iter().cloned().collect();

        // Count occurrences of every `TyVarId` across `root`, `record_constraints`
        // field types, and `trait_bounds`. A variable with a `RecordConstraint`
        // that occurs exactly once (and has no `VarKind` or `TraitBound` constraint)
        // inlines cleanly as `{ field :: T, .. }` (or `{ .. }` when empty), while
        // multi-position constrained variables emit `a has { field :: T } => ...`.
        let mut ty_steps = byte_budget.map(|b| b.saturating_mul(8).max(4_096));
        let mut ty_var_counts: HashMap<TyVarId, usize> = HashMap::new();
        count_ty_vars_in_ty(root, &mut ty_var_counts, max_depth, ty_steps.as_mut());
        for (_, rc) in record_constraints {
            if ty_steps == Some(0) {
                break;
            }
            for fty in rc.fields.values() {
                if ty_steps == Some(0) {
                    break;
                }
                count_ty_vars_in_ty(fty, &mut ty_var_counts, max_depth, ty_steps.as_mut());
            }
        }
        let mut bound_in_trait: BTreeSet<TyVarId> = BTreeSet::new();
        for b in trait_bounds {
            for &v in &b.ty_vars {
                bound_in_trait.insert(v);
            }
        }
        let mut inline_record_vars = BTreeSet::new();
        for (id, _) in record_constraints {
            let count = ty_var_counts.get(id).copied().unwrap_or(0);
            let kind = ty_kinds.get(id).copied().unwrap_or(VarKind::Any);
            if count == 1 && kind == VarKind::Any && !bound_in_trait.contains(id) {
                inline_record_vars.insert(*id);
            }
        }

        PrettyPrinter {
            ty_kinds,
            record_constraints: rc_map,
            inline_record_vars,
            visiting_inline: BTreeSet::new(),
            trait_bounds: trait_bounds.to_vec(),
            ty_names: HashMap::new(),
            ty_order: Vec::new(),
            row_names: HashMap::new(),
            eff_names: HashMap::new(),
            eff_var_counts,
            next_ty: 0,
            next_row: 0,
            next_eff: 0,
            byte_budget,
            depth: 0,
            max_depth,
        }
    }

    #[inline]
    fn budget_exhausted(&self) -> bool {
        self.byte_budget == Some(0)
    }

    #[inline]
    fn charge_fmt(&mut self, cost: usize) -> bool {
        if let Some(ref mut rem) = self.byte_budget {
            if *rem == 0 {
                return false;
            }
            *rem = rem.saturating_sub(cost.max(1));
        }
        true
    }

    /// Ensures every type variable appearing inside non-inlined `RecordConstraint`
    /// field types is named and added to `ty_order` before formatting constraints.
    fn visit_constraint_vars(&mut self) {
        let mut idx = 0usize;
        while idx < self.ty_order.len() {
            if self.budget_exhausted() {
                break;
            }
            let id = self.ty_order[idx];
            idx += 1;
            if let Some(rc) = self.record_constraints.get(&id).cloned() {
                for (k, fty) in &rc.fields {
                    if self.budget_exhausted() || !self.charge_fmt(k.len().max(1)) {
                        return;
                    }
                    let _ = self.fmt_ty(fty, false);
                }
            }
        }
    }

    fn has_constraints(&self) -> bool {
        self.ty_order.iter().any(|id| {
            matches!(
                self.ty_kinds.get(id),
                Some(
                    VarKind::Seq
                        | VarKind::Numeric
                        | VarKind::Fractional
                        | VarKind::DeepMergeClosed
                )
            ) || (!self.inline_record_vars.contains(id)
                && self.record_constraints.contains_key(id))
        }) || self.trait_bounds.iter().any(|b| {
            !b.ty_vars.is_empty() && b.ty_vars.iter().all(|v| self.ty_names.contains_key(v))
        })
    }

    fn format_constraints(&mut self) -> String {
        let mut parts = Vec::new();
        let order_snapshot = self.ty_order.clone();
        for id in &order_snapshot {
            if self.budget_exhausted() {
                parts.push("...".to_string());
                break;
            }
            if let Some(kind) = self.ty_kinds.get(id) {
                let name = &self.ty_names[id];
                let rendered = match kind {
                    VarKind::Fractional => Some(format!("Frac[{}]", name)),
                    VarKind::Numeric => Some(format!("Num[{}]", name)),
                    VarKind::Seq => Some(format!("Seq[{}]", name)),
                    VarKind::DeepMergeClosed => Some(format!("Mergeable[{}]", name)),
                    VarKind::Any => None,
                };
                if let Some(item) = rendered {
                    if !self.charge_fmt(item.len().max(1)) {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(item);
                }
            }
            if !self.inline_record_vars.contains(id) {
                if let Some(rc) = self.record_constraints.get(id).cloned() {
                    let name = self.ty_names[id].clone();
                    if rc.fields.is_empty() {
                        let item = format!("{} has {{}}", name);
                        if !self.charge_fmt(item.len().max(1)) {
                            parts.push("...".to_string());
                            break;
                        }
                        parts.push(item);
                    } else {
                        let mut fparts = Vec::with_capacity(rc.fields.len().min(64));
                        for (k, v) in &rc.fields {
                            if self.budget_exhausted() || !self.charge_fmt(k.len().max(1)) {
                                fparts.push("...".to_string());
                                break;
                            }
                            fparts.push(format!("{} :: {}", k, self.fmt_ty(v, false)));
                        }
                        parts.push(format!("{} has {{ {} }}", name, fparts.join(", ")));
                    }
                }
            }
        }
        let bounds = self.trait_bounds.clone();
        for bound in &bounds {
            if self.budget_exhausted() {
                if parts.last().map(String::as_str) != Some("...") {
                    parts.push("...".to_string());
                }
                break;
            }
            if !bound.ty_vars.is_empty()
                && bound.ty_vars.iter().all(|v| self.ty_names.contains_key(v))
            {
                let names: Vec<String> = bound
                    .ty_vars
                    .iter()
                    .map(|v| self.ty_names[v].clone())
                    .collect();
                let args = names.join(", ");
                let item = if let Some(ev) = bound.eff_var {
                    let ename = self.name_eff_var(ev);
                    format!("{}[{}] can {}", bound.trait_name, args, ename)
                } else {
                    format!("{}[{}]", bound.trait_name, args)
                };
                if !self.charge_fmt(item.len().max(1)) {
                    if parts.last().map(String::as_str) != Some("...") {
                        parts.push("...".to_string());
                    }
                    break;
                }
                parts.push(item);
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
        if self.max_depth.is_some_and(|max_d| self.depth >= max_d) || !self.charge_fmt(4) {
            return "...".to_string();
        }
        self.depth += 1;
        let out = self.fmt_ty_inner(ty, parens_for_fn);
        self.depth -= 1;
        let _ = self.charge_fmt(out.len());
        out
    }

    fn fmt_ty_inner(&mut self, ty: &Ty, parens_for_fn: bool) -> String {
        match ty {
            Ty::Unit => "()".to_string(),
            Ty::Int => "Int".to_string(),
            Ty::Float => "Float".to_string(),
            Ty::Rat => "Rat".to_string(),
            Ty::Bool => "Bool".to_string(),
            Ty::String => "String".to_string(),
            Ty::Keyword => "Keyword".to_string(),
            Ty::Bytes => "Bytes".to_string(),
            Ty::FloatArray => "F64Array".to_string(),
            Ty::Regex => "Regex".to_string(),
            Ty::Never => "Never".to_string(),
            Ty::Singleton(s) => match s {
                SingletonTy::Bool(true) => "true".to_string(),
                SingletonTy::Bool(false) => "false".to_string(),
                SingletonTy::Int(n) => n.to_string(),
                SingletonTy::String(text) => format_singleton_string(text),
                SingletonTy::Keyword(kw) => format!(":{}", kw),
            },
            Ty::Neg(inner) => {
                let needs_parens = matches!(
                    inner.as_ref(),
                    Ty::Function { .. } | Ty::Union(_) | Ty::Intersection(_) | Ty::Neg(_)
                );
                let rendered = self.fmt_ty(inner, false);
                let out = if needs_parens {
                    format!("not ({})", rendered)
                } else {
                    format!("not {}", rendered)
                };
                if parens_for_fn {
                    format!("({})", out)
                } else {
                    out
                }
            }
            Ty::Intersection(members) => {
                let mut parts = Vec::with_capacity(members.len().min(64));
                for m in members {
                    if self.budget_exhausted() {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(match m {
                        Ty::Neg(_) => self.fmt_ty(m, false),
                        _ => self.fmt_ty(m, true),
                    });
                }
                let rendered = parts.join(" & ");
                if parens_for_fn {
                    format!("({})", rendered)
                } else {
                    rendered
                }
            }
            Ty::Var(id) => {
                if self.inline_record_vars.contains(id) && self.visiting_inline.insert(*id) {
                    let rendered = if let Some(rc) = self.record_constraints.get(id).cloned() {
                        if rc.fields.is_empty() {
                            "{ .. }".to_string()
                        } else {
                            let mut parts = Vec::with_capacity(rc.fields.len().min(64));
                            for (k, v) in &rc.fields {
                                if self.budget_exhausted() || !self.charge_fmt(k.len().max(1)) {
                                    parts.push("...".to_string());
                                    break;
                                }
                                parts.push(format!("{} :: {}", k, self.fmt_ty(v, false)));
                            }
                            format!("{{ {}, .. }}", parts.join(", "))
                        }
                    } else {
                        self.name_ty_var(*id)
                    };
                    self.visiting_inline.remove(id);
                    rendered
                } else {
                    self.name_ty_var(*id)
                }
            }
            Ty::Tuple(elems) => {
                let mut parts = Vec::with_capacity(elems.len().min(64));
                for t in elems {
                    if self.budget_exhausted() {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(self.fmt_ty(t, false));
                }
                format!("({})", parts.join(", "))
            }
            Ty::List(elem) => format!("List[{}]", self.fmt_ty(elem, false)),
            Ty::Map(k, v) => {
                let ks = self.fmt_ty(k, false);
                let vs = self.fmt_ty(v, false);
                format!("Map[{}, {}]", ks, vs)
            }
            Ty::Set(elem) => {
                let es = self.fmt_ty(elem, false);
                format!("Set[{}]", es)
            }
            Ty::Function { arg, ret, effect } => {
                let arg_s = self.fmt_ty(arg, true);
                let eff_s = self.fmt_eff_row(effect);
                let ret_s = self.fmt_ty(ret, eff_s.is_some());
                let inner = if let Some(eff) = eff_s {
                    format!("{} -> {} can {}", arg_s, ret_s, eff)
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
                let cap = self.byte_budget.map(|b| b.saturating_mul(2).max(64));
                let (fields, tail, truncated) = row.flatten_refs_capped(cap);
                let mut parts = Vec::with_capacity(fields.len().min(64));
                for (k, v) in fields {
                    if self.budget_exhausted() || !self.charge_fmt(k.len().max(1)) {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(format!("{} :: {}", k, self.fmt_ty(v, false)));
                }
                if truncated && parts.last().map(String::as_str) != Some("...") {
                    parts.push("...".to_string());
                }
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
                            let joined = core::mem::take(&mut parts).join(", ");
                            format!("{{ {} }}", joined)
                        }
                    }
                }
            }
            Ty::Variant(row) => {
                let cap = self.byte_budget.map(|b| b.saturating_mul(2).max(64));
                let (fields, tail, truncated) = row.flatten_refs_capped(cap);
                let mut parts = Vec::with_capacity(fields.len().min(64));
                for (k, v) in fields {
                    if self.budget_exhausted() || !self.charge_fmt(k.len().max(1)) {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(if matches!(v, Ty::Unit) {
                        k.to_string()
                    } else {
                        format!("{} {}", k, self.fmt_ty(v, true))
                    });
                }
                if truncated && parts.last().map(String::as_str) != Some("...") {
                    parts.push("...".to_string());
                }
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
                let display = nominal_display_name(name);
                if args.is_empty() {
                    String::from(display)
                } else {
                    let mut parts = Vec::with_capacity(args.len().min(64));
                    for a in args {
                        if self.budget_exhausted() {
                            parts.push("...".to_string());
                            break;
                        }
                        parts.push(self.fmt_ty(a, false));
                    }
                    format!("{}[{}]", display, parts.join(", "))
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
                let mut parts = Vec::with_capacity(members.len().min(64));
                for m in members {
                    if self.budget_exhausted() {
                        parts.push("...".to_string());
                        break;
                    }
                    parts.push(self.fmt_ty(m, true));
                }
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
        let cap = self.byte_budget.map(|b| b.saturating_mul(2).max(64));
        let (tags, tail, truncated) = row.flatten_refs_capped(cap);
        match (tags.is_empty(), tail) {
            // Pure closed functions omit `can` completely (`Port -> Int`).
            (true, None) => None,
            (true, Some(v)) => {
                // Elide unconstrained single-occurrence effect variables on pure
                // functions (`Int -> Int` instead of `Int -> Int can e`).
                if self.eff_var_counts.get(&v).copied().unwrap_or(0) <= 1 {
                    None
                } else {
                    Some(self.name_eff_var(v))
                }
            }
            (false, None) => {
                let mut names =
                    format_effect_tag_names_refs_capped(&tags, self.byte_budget.as_mut());
                if truncated && names.last().map(String::as_str) != Some("...") {
                    names.push("...".to_string());
                }
                if names.len() == 1 {
                    Some(names[0].clone())
                } else {
                    Some(format!("({})", names.join(", ")))
                }
            }
            (false, Some(v)) => {
                let mut names =
                    format_effect_tag_names_refs_capped(&tags, self.byte_budget.as_mut());
                if truncated && names.last().map(String::as_str) != Some("...") {
                    names.push("...".to_string());
                }
                if self.eff_var_counts.get(&v).copied().unwrap_or(0) <= 1 {
                    if names.len() == 1 {
                        Some(names[0].clone())
                    } else {
                        Some(format!("({})", names.join(", ")))
                    }
                } else {
                    let tail_name = self.name_eff_var(v);
                    Some(format!("({}, ..{})", names.join(", "), tail_name))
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

fn format_singleton_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn count_ty_vars_in_ty(
    root: &Ty,
    counts: &mut HashMap<TyVarId, usize>,
    max_depth: Option<usize>,
    mut step_budget: Option<&mut usize>,
) {
    let mut stack: Vec<(&Ty, usize)> = alloc::vec![(root, 0)];
    while let Some((ty, depth)) = stack.pop() {
        if let Some(ref mut rem) = step_budget {
            if **rem == 0 {
                break;
            }
            **rem -= 1;
        }
        if max_depth.is_some_and(|max_d| depth > max_d) {
            continue;
        }
        match ty {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(_)
            | Ty::Skolem(_, _) => {}
            Ty::Var(id) => {
                *counts.entry(*id).or_insert(0) += 1;
            }
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                stack.push((inner, depth + 1));
            }
            Ty::Intersection(members) | Ty::Union(members) | Ty::Tuple(members) => {
                for m in members {
                    if step_budget.as_deref().is_some_and(|&r| stack.len() >= r) {
                        break;
                    }
                    stack.push((m, depth + 1));
                }
            }
            Ty::Named(_, args) => {
                for a in args {
                    if step_budget.as_deref().is_some_and(|&r| stack.len() >= r) {
                        break;
                    }
                    stack.push((a, depth + 1));
                }
            }
            Ty::Map(k, v) => {
                stack.push((k, depth + 1));
                stack.push((v, depth + 1));
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                stack.push((arg, depth + 1));
                stack.push((ret, depth + 1));
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur = row;
                while let FieldRow::Extend { ty: fty, tail, .. } = cur {
                    if let Some(ref mut rem) = step_budget {
                        if **rem == 0 {
                            break;
                        }
                        **rem -= 1;
                    }
                    stack.push((fty, depth + 1));
                    cur = tail;
                }
            }
        }
    }
}

fn count_eff_vars_in_ty(
    root: &Ty,
    counts: &mut HashMap<RowVarId, usize>,
    max_depth: Option<usize>,
    mut step_budget: Option<&mut usize>,
) {
    let mut stack: Vec<(&Ty, usize)> = alloc::vec![(root, 0)];
    while let Some((ty, depth)) = stack.pop() {
        if let Some(ref mut rem) = step_budget {
            if **rem == 0 {
                break;
            }
            **rem -= 1;
        }
        if max_depth.is_some_and(|max_d| depth > max_d) {
            continue;
        }
        match ty {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(_)
            | Ty::Var(_)
            | Ty::Skolem(_, _) => {}
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                stack.push((inner, depth + 1));
            }
            Ty::Intersection(members) | Ty::Tuple(members) | Ty::Union(members) => {
                for m in members {
                    if step_budget.as_deref().is_some_and(|&r| stack.len() >= r) {
                        break;
                    }
                    stack.push((m, depth + 1));
                }
            }
            Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => {
                stack.push((k, depth + 1));
                stack.push((v, depth + 1));
            }
            Ty::Function { arg, ret, effect } => {
                stack.push((arg, depth + 1));
                stack.push((ret, depth + 1));
                let mut er = effect;
                loop {
                    if let Some(ref mut rem) = step_budget {
                        if **rem == 0 {
                            break;
                        }
                        **rem -= 1;
                    }
                    match er {
                        EffectRow::Empty => break,
                        EffectRow::Var(v) => {
                            *counts.entry(*v).or_insert(0) += 1;
                            break;
                        }
                        EffectRow::Extend { tail, .. } => er = tail,
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur = row;
                while let FieldRow::Extend { ty: fty, tail, .. } = cur {
                    if let Some(ref mut rem) = step_budget {
                        if **rem == 0 {
                            break;
                        }
                        **rem -= 1;
                    }
                    stack.push((fty, depth + 1));
                    cur = tail;
                }
            }
            Ty::Named(_, args) => {
                for a in args {
                    if step_budget.as_deref().is_some_and(|&r| stack.len() >= r) {
                        break;
                    }
                    stack.push((a, depth + 1));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r4_c2_c4_concrete_types_disjoint_soundness() {
        // R4-C2: `Ty::Named` must never be treated as disjoint from other types.
        let secret = Ty::Named("Secret".to_string(), Vec::new());
        let s1 = Ty::Named("S1".to_string(), Vec::new());
        let s2 = Ty::Named("S2".to_string(), Vec::new());
        assert!(!concrete_types_disjoint(&secret, &Ty::Int));
        assert!(!concrete_types_disjoint(&Ty::Int, &secret));
        assert!(!concrete_types_disjoint(&s1, &s2));
        assert!(!matches!(
            Ty::intersection(alloc::vec![secret.clone(), Ty::Int]),
            Ty::Never
        ));
        assert!(!matches!(
            Ty::intersection(alloc::vec![s1, s2]),
            Ty::Never
        ));
        assert_eq!(
            Ty::intersection(alloc::vec![secret.clone(), Ty::neg(Ty::Int)]),
            Ty::Intersection(alloc::vec![secret.clone(), Ty::Neg(Box::new(Ty::Int))])
        );
        assert_eq!(
            Ty::intersection(alloc::vec![Ty::Int, Ty::neg(secret.clone())]),
            Ty::Intersection(alloc::vec![Ty::Int, Ty::Neg(Box::new(secret))])
        );

        // R4-C4: Callable subtypes inhabit `Ty::Function` at runtime.
        let fn_ty = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Bool),
            effect: EffectRow::Empty,
        };
        let callables = [
            Ty::Set(Box::new(Ty::Int)),
            Ty::Keyword,
            Ty::singleton_keyword("foo"),
            Ty::Regex,
            Ty::EffectHandle {
                tag: EffectTag::user(100, "Ask"),
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Int),
            },
            Ty::Variant(FieldRow::Empty),
        ];
        for c in &callables {
            assert!(!concrete_types_disjoint(&fn_ty, c));
            assert!(!concrete_types_disjoint(c, &fn_ty));
        }
        // Non-callable types remain provably disjoint from `Ty::Function`.
        assert!(concrete_types_disjoint(&fn_ty, &Ty::Int));
        assert!(concrete_types_disjoint(&fn_ty, &Ty::String));
    }

    #[test]
    fn r5_c1_node_weighted_distribution_budget() {
        // Verify `ty_node_count_capped` across composite variants and row chains.
        let rec = Ty::Record(FieldRow::from_fields(
            {
                let mut m = BTreeMap::new();
                m.insert("a".to_string(), Ty::Int);
                m.insert("b".to_string(), Ty::List(Box::new(Ty::String)));
                m
            },
            None,
        ));
        let eff = EffectRow::from_tags(
            {
                let mut s = BTreeSet::new();
                s.insert(EffectTag::user(100, "Ask"));
                s.insert(EffectTag::user(101, "Log"));
                s
            },
            None,
        );
        let fun = Ty::Function {
            arg: Box::new(rec),
            ret: Box::new(Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Set(Box::new(Ty::Bool))))),
            effect: eff,
        };
        assert_eq!(ty_node_count_capped(&fun, 0), 0);
        assert_eq!(ty_node_count_capped(&fun, 5), 5);
        let full = ty_node_count_capped(&fun, 1024);
        assert!(full > 8 && full < 32, "unexpected full node count: {}", full);

        // 3 nested 7-pair union-intersection layers must stay bounded under
        // `MAX_SET_DISTRIBUTE_NODES` without exponential cloning.
        let make_pairs = |base_idx: usize| -> Vec<Ty> {
            (0..7)
                .map(|k| {
                    Ty::Union(alloc::vec![
                        Ty::Var(TyVarId(base_idx + k * 2)),
                        Ty::Var(TyVarId(base_idx + k * 2 + 1)),
                    ])
                })
                .collect()
        };
        let mut lvl1_args = alloc::vec![Ty::List(Box::new(Ty::Int))];
        lvl1_args.extend(make_pairs(0));
        let lvl1 = Ty::intersection(lvl1_args);
        let lvl1_nodes = ty_node_count_capped(&lvl1, 10_000);
        assert!(
            lvl1_nodes <= MAX_SET_DISTRIBUTE_NODES * 4,
            "lvl1 exceeded bounded node budget: {}",
            lvl1_nodes
        );

        let mut lvl2_args = alloc::vec![Ty::List(Box::new(lvl1))];
        lvl2_args.extend(make_pairs(20));
        let lvl2 = Ty::intersection(lvl2_args);
        let lvl2_nodes = ty_node_count_capped(&lvl2, 10_000);
        assert!(
            lvl2_nodes <= MAX_SET_DISTRIBUTE_NODES * 6,
            "lvl2 exceeded bounded node budget: {}",
            lvl2_nodes
        );

        let mut lvl3_args = alloc::vec![Ty::List(Box::new(lvl2))];
        lvl3_args.extend(make_pairs(40));
        let lvl3 = Ty::intersection(lvl3_args);
        let lvl3_nodes = ty_node_count_capped(&lvl3, 20_000);
        assert!(
            lvl3_nodes <= MAX_SET_DISTRIBUTE_NODES * 8,
            "lvl3 exceeded bounded node budget: {}",
            lvl3_nodes
        );

        // `Ty::subtract` across large `(_, Ty::Intersection)` and `(Ty::Tuple, Ty::Tuple)`
        // must also respect the cumulative node budget.
        let big_inter = Ty::Intersection(
            (0..16)
                .map(|i| Ty::Named(format!("N{}", i), Vec::new()))
                .collect(),
        );
        let sub_res = Ty::subtract(&lvl3, &big_inter);
        assert!(
            ty_node_count_capped(&sub_res, 20_000) <= MAX_SET_DISTRIBUTE_NODES * 10,
            "subtract over intersection exceeded node budget"
        );
        let big_tuple_a = Ty::Tuple((0..8).map(|_| lvl3.clone()).collect());
        let big_tuple_b = Ty::Tuple(
            (0..8)
                .map(|i| Ty::Named(format!("T{}", i), Vec::new()))
                .collect(),
        );
        let sub_tup = Ty::subtract(&big_tuple_a, &big_tuple_b);
        assert!(
            ty_node_count_capped(&sub_tup, 80_000) < 80_000,
            "subtract over large tuple exceeded node budget"
        );
    }

    #[test]
    fn r17_h2_string_weighted_ty_node_count_caps_set_distribution() {
        let huge = "a".repeat(1_048_576);
        let huge_str = Ty::singleton_str(huge.clone());
        let expected_weight = 1usize + huge.len() / 64;
        assert_eq!(ty_node_count_capped(&huge_str, 100_000), expected_weight);
        assert_eq!(
            ty_node_count_capped(&huge_str, MAX_SET_DISTRIBUTE_NODES + 1),
            MAX_SET_DISTRIBUTE_NODES + 1
        );

        let huge_kw = Ty::singleton_keyword(huge.clone());
        assert_eq!(ty_node_count_capped(&huge_kw, 100_000), expected_weight);

        let huge_named = Ty::Named(huge.clone(), Vec::new());
        assert_eq!(ty_node_count_capped(&huge_named, 100_000), expected_weight);

        let huge_skolem = Ty::Skolem(1, huge.clone());
        assert_eq!(ty_node_count_capped(&huge_skolem, 100_000), expected_weight);

        let huge_handle = Ty::EffectHandle {
            tag: EffectTag::user(999, huge.clone()),
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::Unit),
        };
        assert_eq!(
            ty_node_count_capped(&huge_handle, 100_000),
            expected_weight + 2
        );

        let mut field_map = BTreeMap::new();
        field_map.insert(huge.clone(), Ty::Int);
        let huge_rec = Ty::Record(FieldRow::from_fields(field_map, None));
        assert_eq!(ty_node_count_capped(&huge_rec, 100_000), 1 + expected_weight + 1);

        let mut eff_tags = BTreeSet::new();
        eff_tags.insert(EffectTag::user(1000, huge.clone()));
        let huge_fn = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::from_tags(eff_tags, None),
        };
        assert_eq!(ty_node_count_capped(&huge_fn, 100_000), 1 + expected_weight + 2);

        // `Ty::intersection` must NOT distribute a 1 MiB negated singleton across
        // unions (which previously cloned it 320x into hundreds of MiB).
        let neg_huge = Ty::Neg(Box::new(huge_str.clone()));
        let mut inter_args = alloc::vec![neg_huge.clone()];
        for k in 0..8 {
            inter_args.push(Ty::Union(alloc::vec![
                Ty::Var(TyVarId(100 + k * 2)),
                Ty::Var(TyVarId(100 + k * 2 + 1)),
            ]));
        }
        let inter_res = Ty::intersection(inter_args);
        assert!(
            matches!(inter_res, Ty::Intersection(_)),
            "intersection with 1 MiB string must stay undistributed, got {:?}",
            core::mem::discriminant(&inter_res)
        );

        // `Ty::subtract` must also refuse to distribute a 1 MiB string across a
        // 32-arm union or 32-arm intersection.
        let wide_union = Ty::Union((0..32).map(|i| Ty::Var(TyVarId(200 + i))).collect());
        let sub_u = Ty::subtract(&wide_union, &huge_str);
        assert!(
            !matches!(sub_u, Ty::Union(ref ms) if ms.len() >= 16),
            "subtract must not clone 1 MiB string across 32 union arms"
        );
        let wide_inter = Ty::Intersection((0..32).map(|i| Ty::Var(TyVarId(300 + i))).collect());
        let sub_i = Ty::subtract(&huge_str, &wide_inter);
        assert!(
            !matches!(sub_i, Ty::Union(ref ms) if ms.len() >= 16),
            "subtract must not clone 1 MiB string across 32 De Morgan arms"
        );
    }

    #[test]
    fn r18_m1_linearithmic_union_and_intersection_dedup() {
        const N: i64 = 20_000;
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();

        // 20,000 distinct integer singletons plus duplicates in `Ty::union`.
        let mut union_members: Vec<Ty> = (0..N).map(Ty::singleton_int).collect();
        union_members.push(Ty::singleton_int(0));
        union_members.push(Ty::singleton_int(N - 1));
        let u = Ty::union(union_members);
        match u {
            Ty::Union(ms) => assert_eq!(ms.len(), N as usize),
            other => panic!("expected Ty::Union of {N} singletons, got {:?}", other),
        }

        // 20,000 distinct negated singletons intersected with `Int`.
        let mut neg_members: Vec<Ty> = Vec::with_capacity((N + 2) as usize);
        neg_members.push(Ty::Int);
        for i in 0..N {
            neg_members.push(Ty::Neg(Box::new(Ty::singleton_int(i))));
        }
        neg_members.push(Ty::Neg(Box::new(Ty::singleton_int(42))));
        let neg_inter = Ty::intersection(neg_members);
        match neg_inter {
            Ty::Intersection(ms) => assert_eq!(ms.len(), (N + 1) as usize),
            other => panic!(
                "expected Ty::Intersection with Int and {N} distinct negations, got {:?}",
                other
            ),
        }

        // 20,000 distinct positive function arms preserve declaration order and deduplicate.
        let mut fn_arms: Vec<Ty> = (0..N)
            .rev()
            .map(|i| Ty::Function {
                arg: Box::new(Ty::singleton_int(i)),
                ret: Box::new(Ty::Int),
                effect: EffectRow::Empty,
            })
            .collect();
        fn_arms.push(Ty::Function {
            arg: Box::new(Ty::singleton_int(N - 1)),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Empty,
        });
        let fn_inter = Ty::intersection(fn_arms);
        match fn_inter {
            Ty::Intersection(ms) => {
                assert_eq!(ms.len(), N as usize);
                // First arm remains `N - 1 -> Int` (declaration order preserved).
                assert_eq!(
                    ms[0],
                    Ty::Function {
                        arg: Box::new(Ty::singleton_int(N - 1)),
                        ret: Box::new(Ty::Int),
                        effect: EffectRow::Empty,
                    }
                );
            }
            other => panic!("expected Ty::Intersection of {N} fn arms, got {:?}", other),
        }

        // Disjoint positive singletons still collapse to `Ty::Never` immediately.
        let disjoint: Vec<Ty> = (0..N).map(Ty::singleton_int).collect();
        assert_eq!(Ty::intersection(disjoint), Ty::Never);

        #[cfg(feature = "std")]
        {
            let elapsed = t0.elapsed();
            assert!(
                elapsed.as_millis() < 2_000,
                "R18-A-M1 20k union/intersection dedup must finish linearly, took {:?}",
                elapsed
            );
        }
    }

    #[test]
    fn r19_m1_canonical_row_dedup_and_linear_union_inter_simplification() {
        // 1. R19-B-M1: Differently-ordered equivalent `FieldRow` values must
        //    deduplicate canonically in both `Ty::union` and `Ty::intersection`.
        let r1 = Ty::Record(FieldRow::Extend {
            label: "a".into(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Extend {
                label: "b".into(),
                ty: Box::new(Ty::String),
                tail: Box::new(FieldRow::Empty),
            }),
        });
        let r2 = Ty::Record(FieldRow::Extend {
            label: "b".into(),
            ty: Box::new(Ty::String),
            tail: Box::new(FieldRow::Extend {
                label: "a".into(),
                ty: Box::new(Ty::Int),
                tail: Box::new(FieldRow::Empty),
            }),
        });
        assert_ne!(r1, r2, "precondition: structural PartialEq differs by extension order");
        assert_eq!(
            ty_canonical_cmp(&r1, &r2),
            core::cmp::Ordering::Equal,
            "precondition: canonical order treats equivalent field rows as equal"
        );
        let u_rec = Ty::union(alloc::vec![r1.clone(), r2.clone(), r1.clone()]);
        assert_eq!(
            ty_canonical_cmp(&u_rec, &r1),
            core::cmp::Ordering::Equal,
            "Ty::union must collapse [r1, r2, r1] to a single record type, got {:?}",
            u_rec
        );
        assert!(
            !matches!(u_rec, Ty::Union(_)),
            "Ty::union must not leave duplicate equivalent FieldRow members: {:?}",
            u_rec
        );
        let i_rec = Ty::intersection(alloc::vec![r1.clone(), r2.clone(), r1.clone()]);
        assert_eq!(
            ty_canonical_cmp(&i_rec, &r1),
            core::cmp::Ordering::Equal,
            "Ty::intersection must collapse [r1, r2, r1] to a single record type, got {:?}",
            i_rec
        );
        assert!(
            !matches!(i_rec, Ty::Intersection(_)),
            "Ty::intersection must not leave duplicate equivalent FieldRow members: {:?}",
            i_rec
        );

        // Differently-ordered equivalent `EffectRow` function types must also
        // deduplicate canonically in both `Ty::union` and `Ty::intersection`
        // (exercising `dedup_preserve_order` for all-function intersections).
        let eff_a = EffectTag::user(1001, "Alpha");
        let eff_b = EffectTag::user(1002, "Beta");
        let f1 = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Extend {
                tag: eff_a.clone(),
                tail: Box::new(EffectRow::Extend {
                    tag: eff_b.clone(),
                    tail: Box::new(EffectRow::Empty),
                }),
            },
        };
        let f2 = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Extend {
                tag: eff_b,
                tail: Box::new(EffectRow::Extend {
                    tag: eff_a,
                    tail: Box::new(EffectRow::Empty),
                }),
            },
        };
        assert_ne!(f1, f2, "precondition: EffectRow PartialEq differs by extension order");
        let u_fn = Ty::union(alloc::vec![f1.clone(), f2.clone(), f1.clone()]);
        assert!(
            !matches!(u_fn, Ty::Union(_)),
            "Ty::union must collapse equivalent EffectRow functions: {:?}",
            u_fn
        );
        let i_fn = Ty::intersection(alloc::vec![f1.clone(), f2.clone(), f1.clone()]);
        assert!(
            !matches!(i_fn, Ty::Intersection(_)),
            "Ty::intersection must collapse equivalent EffectRow functions: {:?}",
            i_fn
        );

        // 2. R19-A-M1: `((Int & not 0 & ... & not 4999) | 0 | ... | 4999)` must
        //    simplify to `Int` in linearithmic time without O(P^2) scans.
        const P: i64 = 5_000;
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();
        let mut inter_parts: Vec<Ty> = Vec::with_capacity((P + 1) as usize);
        inter_parts.push(Ty::Int);
        for i in 0..P {
            inter_parts.push(Ty::Neg(Box::new(Ty::singleton_int(i))));
        }
        let cofinite = Ty::Intersection(inter_parts);
        let mut union_members: Vec<Ty> = Vec::with_capacity((P + 1) as usize);
        union_members.push(cofinite);
        for i in 0..P {
            union_members.push(Ty::singleton_int(i));
        }
        let simplified = Ty::union(union_members);
        assert_eq!(
            simplified,
            Ty::Int,
            "R19-A-M1 cofinite intersection unioned with all excluded singletons must collapse to Int"
        );
        #[cfg(feature = "std")]
        {
            let elapsed = t0.elapsed();
            assert!(
                elapsed.as_millis() < 500,
                "R19-A-M1 5,000-negation union simplification must be linearithmic, took {:?}",
                elapsed
            );
        }
    }

    #[test]
    fn r20_m2_canonical_cmp_inter_neg_and_subtract() {
        // Equivalent `FieldRow` records in different extension orders.
        let r1 = Ty::Record(FieldRow::Extend {
            label: "a".into(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Extend {
                label: "b".into(),
                ty: Box::new(Ty::String),
                tail: Box::new(FieldRow::Empty),
            }),
        });
        let r2 = Ty::Record(FieldRow::Extend {
            label: "b".into(),
            ty: Box::new(Ty::String),
            tail: Box::new(FieldRow::Extend {
                label: "a".into(),
                ty: Box::new(Ty::Int),
                tail: Box::new(FieldRow::Empty),
            }),
        });
        assert_ne!(r1, r2);
        assert_eq!(ty_canonical_cmp(&r1, &r2), core::cmp::Ordering::Equal);

        // `r1 & not r2` and `r2 & not r1` must collapse to `Ty::Never`.
        assert_eq!(
            Ty::intersection(alloc::vec![r1.clone(), Ty::Neg(Box::new(r2.clone()))]),
            Ty::Never
        );
        assert_eq!(
            Ty::intersection(alloc::vec![r2.clone(), Ty::Neg(Box::new(r1.clone()))]),
            Ty::Never
        );
        // `r1 \ r2` and `r2 \ r1` must collapse to `Ty::Never`.
        assert_eq!(Ty::subtract(&r1, &r2), Ty::Never);
        assert_eq!(Ty::subtract(&r2, &r1), Ty::Never);
        // Duplicate equivalent negations must deduplicate canonically.
        let neg_dedup = Ty::intersection(alloc::vec![
            Ty::Neg(Box::new(r1.clone())),
            Ty::Neg(Box::new(r2.clone())),
        ]);
        assert!(
            matches!(neg_dedup, Ty::Neg(_)),
            "equivalent negated FieldRow types must deduplicate to a single Ty::Neg, got {:?}",
            neg_dedup
        );

        // Equivalent `EffectRow` function types in different extension orders.
        let eff_a = EffectTag::user(1001, "Alpha");
        let eff_b = EffectTag::user(1002, "Beta");
        let f1 = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Extend {
                tag: eff_a.clone(),
                tail: Box::new(EffectRow::Extend {
                    tag: eff_b.clone(),
                    tail: Box::new(EffectRow::Empty),
                }),
            },
        };
        let f2 = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Extend {
                tag: eff_b,
                tail: Box::new(EffectRow::Extend {
                    tag: eff_a,
                    tail: Box::new(EffectRow::Empty),
                }),
            },
        };
        assert_ne!(f1, f2);
        assert_eq!(ty_canonical_cmp(&f1, &f2), core::cmp::Ordering::Equal);
        assert_eq!(
            Ty::intersection(alloc::vec![f1.clone(), Ty::Neg(Box::new(f2.clone()))]),
            Ty::Never
        );
        assert_eq!(Ty::subtract(&f1, &f2), Ty::Never);
        let neg_fn_dedup = Ty::intersection(alloc::vec![
            Ty::Neg(Box::new(f1)),
            Ty::Neg(Box::new(f2)),
        ]);
        assert!(
            matches!(neg_fn_dedup, Ty::Neg(_)),
            "equivalent negated EffectRow functions must deduplicate to a single Ty::Neg, got {:?}",
            neg_fn_dedup
        );

        // R20-A-C2: `SingletonTy::String` / `Keyword` clones share `Arc<str>` in O(1).
        let s_ty = Ty::singleton_str("shared-payload");
        let s_clone = s_ty.clone();
        match (&s_ty, &s_clone) {
            (
                Ty::Singleton(SingletonTy::String(a)),
                Ty::Singleton(SingletonTy::String(b)),
            ) => assert!(Arc::ptr_eq(a, b)),
            other => panic!("expected Arc-backed String singletons, got {:?}", other),
        }
    }

    #[test]
    fn r1_m2_format_capped_bounds_variants_deep_tys_and_constraints() {
        #[cfg(feature = "std")]
        let t0 = std::time::Instant::now();

        // 1. 5,000-tag nullary `Ty::Variant` must respect byte budget and finish quickly.
        let mut tags = BTreeMap::new();
        for i in 0..5_000usize {
            tags.insert(format!("Tag{:04}", i), Ty::Unit);
        }
        let variant_scheme = Scheme::mono(Ty::Variant(FieldRow::from_fields(tags, None)));
        let rendered_var = variant_scheme.format_capped(128);
        assert!(
            rendered_var.len() <= 128,
            "variant format_capped exceeded budget: len={}",
            rendered_var.len()
        );
        assert!(
            rendered_var.ends_with("..."),
            "truncated variant must end with ellipsis, got: {}",
            rendered_var
        );

        // 2. Deeply nested `Ty` must not overflow stack or exceed budget during var counting/formatting.
        let mut deep = Ty::Int;
        for _ in 0..800 {
            deep = Ty::List(Box::new(deep));
        }
        let deep_scheme = Scheme::mono(deep);
        let rendered_deep = deep_scheme.format_capped(128);
        assert!(
            rendered_deep.len() <= 128,
            "deep format_capped exceeded budget: len={}",
            rendered_deep.len()
        );
        assert!(
            rendered_deep.contains("..."),
            "deep type must truncate with ellipsis, got: {}",
            rendered_deep
        );

        // 3. Large `RecordConstraint` and huge `EffectRow` must stay bounded.
        let mut rc_fields = BTreeMap::new();
        for i in 0..2_000usize {
            rc_fields.insert(format!("field_{:04}", i), Ty::Int);
        }
        let mut eff_tags = BTreeSet::new();
        for i in 0..2_000usize {
            eff_tags.insert(EffectTag::user(100 + i as u64, format!("Eff{:04}", i)));
        }
        let big_scheme = Scheme {
            ty_vars: alloc::vec![(TyVarId(0), VarKind::Any)],
            row_vars: Vec::new(),
            homogeneous_rows: Vec::new(),
            lacks_rows: Vec::new(),
            record_constraints: alloc::vec![(
                TyVarId(0),
                RecordConstraint::from_fields(rc_fields),
            )],
            trait_bounds: Vec::new(),
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
            ty: Ty::Function {
                arg: Box::new(Ty::Var(TyVarId(0))),
                ret: Box::new(Ty::Var(TyVarId(0))),
                effect: EffectRow::from_tags(eff_tags, None),
            },
        };
        let rendered_big = big_scheme.format_capped(128);
        assert!(
            rendered_big.len() <= 128,
            "constrained effectful format_capped exceeded budget: len={}",
            rendered_big.len()
        );
        assert!(
            rendered_big.ends_with("..."),
            "truncated big scheme must end with ellipsis, got: {}",
            rendered_big
        );

        #[cfg(feature = "std")]
        {
            let elapsed = t0.elapsed();
            assert!(
                elapsed.as_millis() < 2_000,
                "R1-A-M2 format_capped should stay fast, took {:?}",
                elapsed
            );
        }
    }
}
