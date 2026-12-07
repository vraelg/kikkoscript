//! Prototype Polar Algebraic Subtyping (`Simple-Sub`) type checker with true
//! set-theoretic union (`A | B`) and intersection (`A & B`) types.
//!
//! Built directly on hoisted [`SST`] trees (sharing the exact same frontend as
//! Hindley-Milner [`Unifier`](crate::compiler::Unifier)) to enable objective
//! head-to-head split-testing (`kk check --types=union`) between:
//! - **HM + Rémy Open Rows + Koka Effect Rows** (`Unifier`), and
//! - **Rich Hickey–aligned Algebraic Subtyping** (true wrapper-free commutative
//!   unions `Int | String`, heterogeneous collections `[Int | String]`,
//!   `Map String (Int | String)`, and width/depth structural record subtyping).
//!
//! Algorithm follows Lionel Parreaux's *"The Simple Essence of Algebraic
//! Subtyping"* (ICFP 2020) and Stephen Dolan's *Algebraic Subtyping* (MLsub):
//! - Type variables carry explicit `lower_bounds` (positive flow) and
//!   `upper_bounds` (negative flow) plus generalization `level`s.
//! - `constrain(lhs <: rhs)` enforces contravariance on function arguments,
//!   covariance on immutable collections/outputs, width/depth subtyping on
//!   records, and set inclusion on unions/intersections.
//! - Polar coalescing collapses positive variables into simplified unions
//!   (`A | B`) and negative variables into intersections (`A & B`).

use core::fmt::{self, Display, Formatter};

use crate::{
    common::{
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
    },
    compat::*,
    compiler::{hoist::HoistMeta, syntax::Syntax},
    construct::{
        symbol::UniqueSymbol,
        tree::{
            Base, BinOp, HandleArmMatch, MatchArm, Pattern, ScopedLambda, ScopedModule, TypeExpr,
            UnaryOp, SST,
        },
    },
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct VarId(usize);

/// Internal polar subtyping graph node.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SimpleTy {
    Top,
    Bot,
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Bytes,
    FloatArray,
    Var(VarId),
    Tuple(Vec<SimpleTy>),
    List(Box<SimpleTy>),
    Set(Box<SimpleTy>),
    Map(Box<SimpleTy>, Box<SimpleTy>),
    /// Structural record with width & depth subtyping:
    /// `{ a: Int, b: String } <: { a: Int }`.
    Record(BTreeMap<String, SimpleTy>),
    /// Nominal label / variant member (`Some Int`, `Ok Int`, `None ()`).
    Label(String, Box<SimpleTy>),
    /// Function type (contravariant in `arg`, covariant in `ret`).
    Function {
        arg: Box<SimpleTy>,
        ret: Box<SimpleTy>,
    },
    /// Set-theoretic union `A | B` (positive/output position).
    Union(Vec<SimpleTy>),
    /// Set-theoretic intersection `A & B` (negative/input position).
    #[allow(dead_code)]
    Inter(Vec<SimpleTy>),
    EffectHandle {
        name: String,
        arg: Box<SimpleTy>,
        ret: Box<SimpleTy>,
    },
    ProtocolHandle(String),
}

#[derive(Debug, Clone)]
struct VarState {
    level: usize,
    lower_bounds: Vec<SimpleTy>,
    upper_bounds: Vec<SimpleTy>,
    /// When set, every concrete lower bound flowing into this variable must
    /// share the same runtime operator family (`Int`, `Float`, `String`, or
    /// `List`), catching mixed-family `+`/`-`/`<` across polymorphic instantiations.
    homogeneous_span: Option<Span>,
}

/// Polymorphic Simple-Sub type scheme (`forall vars at level > scheme_level`).
#[derive(Debug, Clone)]
struct PolyTy {
    level: usize,
    body: SimpleTy,
}

/// Resolved, user-facing set-theoretic type inferred by [`UnionChecker`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum UnionTy {
    Top,
    Bot,
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Bytes,
    FloatArray,
    Var(String),
    Tuple(Vec<UnionTy>),
    List(Box<UnionTy>),
    Set(Box<UnionTy>),
    Map(Box<UnionTy>, Box<UnionTy>),
    Record(BTreeMap<String, UnionTy>),
    Label(String, Box<UnionTy>),
    Function(Box<UnionTy>, Box<UnionTy>),
    Union(Vec<UnionTy>),
    Inter(Vec<UnionTy>),
    Rec(String, Box<UnionTy>),
    EffectHandle(String),
    ProtocolHandle(String),
}

/// Output of [`UnionChecker::check`], carrying the simplified set-theoretic
/// type and observed effect names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferredUnionType {
    pub ty: UnionTy,
    pub effects: BTreeSet<String>,
}

impl Display for InferredUnionType {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.ty)?;
        if !self.effects.is_empty() {
            let names: Vec<&str> = self.effects.iter().map(String::as_str).collect();
            write!(f, " / <{}>", names.join(", "))?;
        }
        Ok(())
    }
}

impl Display for UnionTy {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", fmt_union_ty(self, false))
    }
}

fn fmt_union_ty(ty: &UnionTy, parens: bool) -> String {
    match ty {
        UnionTy::Top => "Any".into(),
        UnionTy::Bot => "Never".into(),
        UnionTy::Unit => "()".into(),
        UnionTy::Int => "Int".into(),
        UnionTy::Float => "Float".into(),
        UnionTy::Rat => "Rat".into(),
        UnionTy::Bool => "Bool".into(),
        UnionTy::String => "String".into(),
        UnionTy::Bytes => "Bytes".into(),
        UnionTy::FloatArray => "F64Array".into(),
        UnionTy::Var(v) => v.clone(),
        UnionTy::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(|e| fmt_union_ty(e, false)).collect();
            format!("({})", parts.join(", "))
        }
        UnionTy::List(e) => format!("[{}]", fmt_union_ty(e, false)),
        UnionTy::Set(e) => {
            let s = fmt_union_ty(e, true);
            format!("Set {}", s)
        }
        UnionTy::Map(k, v) => format!("Map {} {}", fmt_union_ty(k, true), fmt_union_ty(v, true)),
        UnionTy::Record(fields) => {
            if fields.is_empty() {
                "{}".into()
            } else {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, fmt_union_ty(v, false)))
                    .collect();
                format!("{{ {} }}", parts.join(", "))
            }
        }
        UnionTy::Label(name, inner) => {
            if matches!(inner.as_ref(), UnionTy::Unit) {
                name.clone()
            } else {
                format!("{} {}", name, fmt_union_ty(inner, true))
            }
        }
        UnionTy::Function(a, r) => {
            let inner = format!("{} -> {}", fmt_union_ty(a, true), fmt_union_ty(r, false));
            if parens {
                format!("({})", inner)
            } else {
                inner
            }
        }
        UnionTy::Union(items) => {
            let parts: Vec<String> = items.iter().map(|i| fmt_union_ty(i, true)).collect();
            let joined = parts.join(" | ");
            if parens {
                format!("({})", joined)
            } else {
                joined
            }
        }
        UnionTy::Inter(items) => {
            let parts: Vec<String> = items.iter().map(|i| fmt_union_ty(i, true)).collect();
            let joined = parts.join(" & ");
            if parens {
                format!("({})", joined)
            } else {
                joined
            }
        }
        UnionTy::Rec(var, body) => {
            let s = format!("rec {}. {}", var, fmt_union_ty(body, false));
            if parens {
                format!("({})", s)
            } else {
                s
            }
        }
        UnionTy::EffectHandle(n) => format!("Effect {}", n),
        UnionTy::ProtocolHandle(n) => format!("Protocol {}", n),
    }
}

/// Hard step budget for `UnionChecker::constrain` to prevent adversarial or
/// cyclic type graphs from hanging or exhausting memory.
const MAX_CONSTRAIN_STEPS: usize = 250_000;
/// Maximum nested backtracking depth for union/intersection snapshot search.
const MAX_BACKTRACK_DEPTH: usize = 12;
/// Hard step budget for `Coalescer::coalesce` to guarantee bounded output size.
const MAX_COALESCE_STEPS: usize = 100_000;

/// Polar Algebraic Subtyping (`Simple-Sub`) prototype type checker.
pub struct UnionChecker {
    vars: Vec<VarState>,
    level: usize,
    env: HashMap<UniqueSymbol, PolyTy>,
    mutable_symbols: HashSet<UniqueSymbol>,
    symbol_names: HashMap<UniqueSymbol, String>,
    /// Memoized `(lhs, rhs)` subtyping constraints preventing cycles.
    cache: HashSet<(SimpleTy, SimpleTy)>,
    /// Persistent cache of extruded proxy variables `(orig_var, polar, max_lvl) -> proxy_var`,
    /// preventing exponential `VarId` duplication when outer bindings interact
    /// repeatedly with inner-level expressions.
    extrude_cache: HashMap<(VarId, bool, usize), VarId>,
    /// Observed unhandled effect/condition names at top-level.
    effects: BTreeSet<String>,
    /// Constraint-solving step counter (bounded by [`MAX_CONSTRAIN_STEPS`]).
    constrain_steps: usize,
    /// Current snapshot backtracking nesting depth (bounded by [`MAX_BACKTRACK_DEPTH`]).
    backtrack_depth: usize,
}

impl UnionChecker {
    fn new(meta: &HoistMeta) -> Self {
        UnionChecker {
            vars: Vec::new(),
            level: 0,
            env: HashMap::new(),
            mutable_symbols: meta.mutable_symbols.clone(),
            symbol_names: meta.symbol_names.clone(),
            cache: HashSet::new(),
            extrude_cache: HashMap::new(),
            effects: BTreeSet::new(),
            constrain_steps: 0,
            backtrack_depth: 0,
        }
    }

    /// Type-checks hoisted [`SST`] using Polar Algebraic Subtyping (`Simple-Sub`),
    /// inferring commutative set-theoretic union (`A | B`) and intersection
    /// (`A & B`) types.
    pub fn check(sst: &Spanned<SST>, meta: &HoistMeta) -> Result<InferredUnionType, Syntax> {
        let mut checker = UnionChecker::new(meta);
        checker.level += 1;
        let ty = checker.infer(sst)?;
        checker.level -= 1;
        checker.verify_homogeneous_ops()?;

        let mut coalescer = Coalescer::new(&checker.vars, &ty);
        let resolved = coalescer.coalesce(&ty, true);
        Ok(InferredUnionType {
            ty: resolved,
            effects: checker.effects,
        })
    }

    fn verify_homogeneous_ops(&self) -> Result<(), Syntax> {
        for idx in 0..self.vars.len() {
            let Some(span) = &self.vars[idx].homogeneous_span else {
                continue;
            };
            let mut heads = BTreeSet::new();
            let mut visited = HashSet::new();
            self.collect_concrete_heads(&SimpleTy::Var(VarId(idx)), &mut heads, &mut visited);
            if heads.len() > 1 {
                let list: Vec<&str> = heads.into_iter().collect();
                return Err(Syntax::error(
                    &format!(
                        "Subtyping error: incompatible operand types ({}) in binary operation",
                        list.join(" vs ")
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    fn collect_concrete_heads(
        &self,
        ty: &SimpleTy,
        heads: &mut BTreeSet<&'static str>,
        visited: &mut HashSet<VarId>,
    ) {
        match ty {
            SimpleTy::Var(id) => {
                if !visited.insert(*id) {
                    return;
                }
                for lb in &self.vars[id.0].lower_bounds {
                    self.collect_concrete_heads(lb, heads, visited);
                }
            }
            SimpleTy::Union(xs) => {
                for x in xs {
                    self.collect_concrete_heads(x, heads, visited);
                }
            }
            SimpleTy::Int => {
                heads.insert("Int");
            }
            SimpleTy::Float => {
                heads.insert("Float");
            }
            SimpleTy::Rat => {
                heads.insert("Rat");
            }
            SimpleTy::String => {
                heads.insert("String");
            }
            SimpleTy::Bytes => {
                heads.insert("Bytes");
            }
            SimpleTy::FloatArray => {
                heads.insert("F64Array");
            }
            SimpleTy::Bool => {
                heads.insert("Bool");
            }
            SimpleTy::Unit => {
                heads.insert("()");
            }
            SimpleTy::List(_) => {
                heads.insert("List");
            }
            SimpleTy::Record(_) => {
                heads.insert("Record");
            }
            SimpleTy::Tuple(_) => {
                heads.insert("Tuple");
            }
            SimpleTy::Map(_, _) => {
                heads.insert("Map");
            }
            SimpleTy::Set(_) => {
                heads.insert("Set");
            }
            SimpleTy::Label(_, _) => {
                heads.insert("Label");
            }
            SimpleTy::Function { .. } => {
                heads.insert("Function");
            }
            _ => {}
        }
    }

    fn fresh_numeric_var(&mut self) -> SimpleTy {
        let id = VarId(self.vars.len());
        self.vars.push(VarState {
            level: self.level,
            lower_bounds: Vec::new(),
            upper_bounds: vec![SimpleTy::Union(vec![
                SimpleTy::Int,
                SimpleTy::Float,
                SimpleTy::Rat,
            ])],
            homogeneous_span: None,
        });
        SimpleTy::Var(id)
    }

    fn fresh_homogeneous_var(&mut self, span: &Span) -> SimpleTy {
        let id = VarId(self.vars.len());
        self.vars.push(VarState {
            level: self.level,
            lower_bounds: Vec::new(),
            upper_bounds: Vec::new(),
            homogeneous_span: Some(span.clone()),
        });
        SimpleTy::Var(id)
    }

    fn fresh_var(&mut self) -> SimpleTy {
        let id = VarId(self.vars.len());
        self.vars.push(VarState {
            level: self.level,
            lower_bounds: Vec::new(),
            upper_bounds: Vec::new(),
            homogeneous_span: None,
        });
        SimpleTy::Var(id)
    }

    fn fresh_var_at(&mut self, level: usize) -> VarId {
        let id = VarId(self.vars.len());
        self.vars.push(VarState {
            level,
            lower_bounds: Vec::new(),
            upper_bounds: Vec::new(),
            homogeneous_span: None,
        });
        id
    }

    fn max_level(&self, ty: &SimpleTy) -> usize {
        match ty {
            SimpleTy::Top
            | SimpleTy::Bot
            | SimpleTy::Unit
            | SimpleTy::Int
            | SimpleTy::Float
            | SimpleTy::Rat
            | SimpleTy::Bool
            | SimpleTy::String
            | SimpleTy::Bytes
            | SimpleTy::FloatArray
            | SimpleTy::ProtocolHandle(_) => 0,
            SimpleTy::Var(id) => self.vars[id.0].level,
            SimpleTy::Tuple(xs) | SimpleTy::Union(xs) | SimpleTy::Inter(xs) => {
                xs.iter().map(|x| self.max_level(x)).max().unwrap_or(0)
            }
            SimpleTy::List(e) | SimpleTy::Set(e) | SimpleTy::Label(_, e) => self.max_level(e),
            SimpleTy::Map(k, v) => self.max_level(k).max(self.max_level(v)),
            SimpleTy::Record(fs) => fs.values().map(|v| self.max_level(v)).max().unwrap_or(0),
            SimpleTy::Function { arg, ret } | SimpleTy::EffectHandle { arg, ret, .. } => {
                self.max_level(arg).max(self.max_level(ret))
            }
        }
    }

    /// Copies a `SimpleTy` so no variable inside it has level > `max_lvl`,
    /// preserving polar sound generalization across let-bindings (Parreaux's
    /// `extrude`), reusing persistent extruded proxy variables so repeated
    /// interactions stay linear instead of minting exponential duplicate vars.
    fn extrude(&mut self, ty: &SimpleTy, polar: bool, max_lvl: usize) -> SimpleTy {
        if self.max_level(ty) <= max_lvl {
            return ty.clone();
        }
        match ty {
            SimpleTy::Var(id) => {
                if self.vars[id.0].level <= max_lvl {
                    return SimpleTy::Var(*id);
                }
                if let Some(&mapped) = self.extrude_cache.get(&(*id, polar, max_lvl)) {
                    return SimpleTy::Var(mapped);
                }
                let nv = self.fresh_var_at(max_lvl);
                self.vars[nv.0].homogeneous_span = self.vars[id.0].homogeneous_span.clone();
                self.extrude_cache.insert((*id, polar, max_lvl), nv);
                if polar {
                    if !self.vars[id.0].upper_bounds.contains(&SimpleTy::Var(nv)) {
                        self.vars[id.0].upper_bounds.push(SimpleTy::Var(nv));
                    }
                    let lbs = self.vars[id.0].lower_bounds.clone();
                    let ext_lbs: Vec<SimpleTy> = lbs
                        .iter()
                        .map(|lb| self.extrude(lb, true, max_lvl))
                        .collect();
                    for b in ext_lbs {
                        if !self.vars[nv.0].lower_bounds.contains(&b) {
                            self.vars[nv.0].lower_bounds.push(b);
                        }
                    }
                } else {
                    if !self.vars[id.0].lower_bounds.contains(&SimpleTy::Var(nv)) {
                        self.vars[id.0].lower_bounds.push(SimpleTy::Var(nv));
                    }
                    let ubs = self.vars[id.0].upper_bounds.clone();
                    let ext_ubs: Vec<SimpleTy> = ubs
                        .iter()
                        .map(|ub| self.extrude(ub, false, max_lvl))
                        .collect();
                    for b in ext_ubs {
                        if !self.vars[nv.0].upper_bounds.contains(&b) {
                            self.vars[nv.0].upper_bounds.push(b);
                        }
                    }
                }
                SimpleTy::Var(nv)
            }
            SimpleTy::Tuple(xs) => SimpleTy::Tuple(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            SimpleTy::List(e) => SimpleTy::List(Box::new(self.extrude(e, polar, max_lvl))),
            SimpleTy::Set(e) => SimpleTy::Set(Box::new(self.extrude(e, polar, max_lvl))),
            SimpleTy::Map(k, v) => SimpleTy::Map(
                Box::new(self.extrude(k, polar, max_lvl)),
                Box::new(self.extrude(v, polar, max_lvl)),
            ),
            SimpleTy::Record(fs) => SimpleTy::Record(
                fs.iter()
                    .map(|(k, v)| (k.clone(), self.extrude(v, polar, max_lvl)))
                    .collect(),
            ),
            SimpleTy::Label(n, p) => {
                SimpleTy::Label(n.clone(), Box::new(self.extrude(p, polar, max_lvl)))
            }
            SimpleTy::Function { arg, ret } => SimpleTy::Function {
                arg: Box::new(self.extrude(arg, !polar, max_lvl)),
                ret: Box::new(self.extrude(ret, polar, max_lvl)),
            },
            SimpleTy::EffectHandle { name, arg, ret } => SimpleTy::EffectHandle {
                name: name.clone(),
                arg: Box::new(self.extrude(arg, !polar, max_lvl)),
                ret: Box::new(self.extrude(ret, polar, max_lvl)),
            },
            SimpleTy::Union(xs) => SimpleTy::Union(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            SimpleTy::Inter(xs) => SimpleTy::Inter(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    /// Instantiates a polymorphic scheme by freshening every variable with
    /// `level > poly.level`.
    fn instantiate(&mut self, poly: &PolyTy) -> SimpleTy {
        let mut freshened = HashMap::new();
        self.freshen_above(&poly.body, poly.level, &mut freshened)
    }

    fn freshen_above(
        &mut self,
        ty: &SimpleTy,
        cutoff: usize,
        map: &mut HashMap<VarId, VarId>,
    ) -> SimpleTy {
        if self.max_level(ty) <= cutoff {
            return ty.clone();
        }
        match ty {
            SimpleTy::Var(id) => {
                if self.vars[id.0].level <= cutoff {
                    return SimpleTy::Var(*id);
                }
                if let Some(&nv) = map.get(id) {
                    return SimpleTy::Var(nv);
                }
                let nv = self.fresh_var_at(self.level);
                self.vars[nv.0].homogeneous_span = self.vars[id.0].homogeneous_span.clone();
                map.insert(*id, nv);
                let lbs = self.vars[id.0].lower_bounds.clone();
                let ubs = self.vars[id.0].upper_bounds.clone();
                let new_lbs: Vec<SimpleTy> = lbs
                    .iter()
                    .map(|t| self.freshen_above(t, cutoff, map))
                    .collect();
                let new_ubs: Vec<SimpleTy> = ubs
                    .iter()
                    .map(|t| self.freshen_above(t, cutoff, map))
                    .collect();
                self.vars[nv.0].lower_bounds = new_lbs;
                self.vars[nv.0].upper_bounds = new_ubs;
                SimpleTy::Var(nv)
            }
            SimpleTy::Tuple(xs) => SimpleTy::Tuple(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            SimpleTy::List(e) => SimpleTy::List(Box::new(self.freshen_above(e, cutoff, map))),
            SimpleTy::Set(e) => SimpleTy::Set(Box::new(self.freshen_above(e, cutoff, map))),
            SimpleTy::Map(k, v) => SimpleTy::Map(
                Box::new(self.freshen_above(k, cutoff, map)),
                Box::new(self.freshen_above(v, cutoff, map)),
            ),
            SimpleTy::Record(fs) => SimpleTy::Record(
                fs.iter()
                    .map(|(k, v)| (k.clone(), self.freshen_above(v, cutoff, map)))
                    .collect(),
            ),
            SimpleTy::Label(n, p) => {
                SimpleTy::Label(n.clone(), Box::new(self.freshen_above(p, cutoff, map)))
            }
            SimpleTy::Function { arg, ret } => SimpleTy::Function {
                arg: Box::new(self.freshen_above(arg, cutoff, map)),
                ret: Box::new(self.freshen_above(ret, cutoff, map)),
            },
            SimpleTy::EffectHandle { name, arg, ret } => SimpleTy::EffectHandle {
                name: name.clone(),
                arg: Box::new(self.freshen_above(arg, cutoff, map)),
                ret: Box::new(self.freshen_above(ret, cutoff, map)),
            },
            SimpleTy::Union(xs) => SimpleTy::Union(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            SimpleTy::Inter(xs) => SimpleTy::Inter(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    /// Core algebraic subtyping solver: enforces `lhs <: rhs`.
    fn constrain(&mut self, lhs: &SimpleTy, rhs: &SimpleTy, span: &Span) -> Result<(), Syntax> {
        self.constrain_steps += 1;
        if self.constrain_steps > MAX_CONSTRAIN_STEPS {
            return Err(Syntax::error(
                "Type-checking exceeded subtyping constraint step limit (type graph too complex)",
                span,
            ));
        }
        if lhs == rhs || matches!(lhs, SimpleTy::Bot) || matches!(rhs, SimpleTy::Top) {
            return Ok(());
        }
        let pair = (lhs.clone(), rhs.clone());
        if !self.cache.insert(pair) {
            return Ok(());
        }

        match (lhs, rhs) {
            // Set-theoretic union on LHS: EVERY branch must satisfy `rhs`.
            (SimpleTy::Union(branches), r) => {
                for b in branches {
                    self.constrain(b, r, span)?;
                }
                Ok(())
            }
            // Set-theoretic intersection on RHS: `lhs` must satisfy EVERY bound.
            (l, SimpleTy::Inter(bounds)) => {
                for b in bounds {
                    self.constrain(l, b, span)?;
                }
                Ok(())
            }

            // Variable on LHS: record upper bound & propagate to existing lower bounds.
            (SimpleTy::Var(v), r) => {
                let v_lvl = self.vars[v.0].level;
                if self.max_level(r) <= v_lvl {
                    if !self.vars[v.0].upper_bounds.contains(r) {
                        self.vars[v.0].upper_bounds.push(r.clone());
                    }
                    let lbs = self.vars[v.0].lower_bounds.clone();
                    for lb in &lbs {
                        self.constrain(lb, r, span)?;
                    }
                    Ok(())
                } else {
                    let extruded = self.extrude(r, false, v_lvl);
                    self.constrain(lhs, &extruded, span)
                }
            }

            // Variable on RHS: record lower bound & propagate to existing upper bounds.
            (l, SimpleTy::Var(v)) => {
                let v_lvl = self.vars[v.0].level;
                if self.max_level(l) <= v_lvl {
                    if !self.vars[v.0].lower_bounds.contains(l) {
                        self.vars[v.0].lower_bounds.push(l.clone());
                    }
                    let ubs = self.vars[v.0].upper_bounds.clone();
                    for ub in &ubs {
                        self.constrain(l, ub, span)?;
                    }
                    Ok(())
                } else {
                    let extruded = self.extrude(l, true, v_lvl);
                    self.constrain(&extruded, rhs, span)
                }
            }

            // Concrete LHS <: Union RHS: succeed if LHS matches at least one union member.
            (l, SimpleTy::Union(options)) => {
                // Fast paths avoid cloning the entire constraint graph on direct hits.
                if options.iter().any(|opt| opt == l) {
                    return Ok(());
                }
                if let SimpleTy::Label(tag, _) = l {
                    let mut matched = None;
                    let mut count = 0;
                    for opt in options {
                        if matches!(opt, SimpleTy::Label(t, _) if t == tag) {
                            matched = Some(opt);
                            count += 1;
                        }
                    }
                    if count == 1 {
                        return self.constrain(l, matched.unwrap(), span);
                    }
                }
                if matches!(l, SimpleTy::List(_)) {
                    let mut matched = None;
                    let mut count = 0;
                    for opt in options {
                        if matches!(opt, SimpleTy::List(_)) {
                            matched = Some(opt);
                            count += 1;
                        }
                    }
                    if count == 1 {
                        return self.constrain(l, matched.unwrap(), span);
                    }
                }
                if self.backtrack_depth >= MAX_BACKTRACK_DEPTH {
                    return Err(Syntax::error(
                        "Type-checking exceeded union backtracking depth limit",
                        span,
                    ));
                }
                self.backtrack_depth += 1;
                let snapshot_vars = self.vars.clone();
                let snapshot_cache = self.cache.clone();
                let snapshot_extrude = self.extrude_cache.clone();
                for opt in options {
                    if self.constrain(l, opt, span).is_ok() {
                        self.backtrack_depth -= 1;
                        return Ok(());
                    }
                    self.vars = snapshot_vars.clone();
                    self.cache = snapshot_cache.clone();
                    self.extrude_cache = snapshot_extrude.clone();
                    if self.constrain_steps > MAX_CONSTRAIN_STEPS {
                        self.backtrack_depth -= 1;
                        return Err(Syntax::error(
                            "Type-checking exceeded subtyping constraint step limit (type graph too complex)",
                            span,
                        ));
                    }
                }
                self.backtrack_depth -= 1;
                Err(self.sub_err(l, rhs, span))
            }

            // Intersection LHS <: Concrete RHS: succeed if any component satisfies RHS.
            (SimpleTy::Inter(parts), r) => {
                if self.backtrack_depth >= MAX_BACKTRACK_DEPTH {
                    return Err(Syntax::error(
                        "Type-checking exceeded intersection backtracking depth limit",
                        span,
                    ));
                }
                self.backtrack_depth += 1;
                let snapshot_vars = self.vars.clone();
                let snapshot_cache = self.cache.clone();
                let snapshot_extrude = self.extrude_cache.clone();
                for part in parts {
                    if self.constrain(part, r, span).is_ok() {
                        self.backtrack_depth -= 1;
                        return Ok(());
                    }
                    self.vars = snapshot_vars.clone();
                    self.cache = snapshot_cache.clone();
                    self.extrude_cache = snapshot_extrude.clone();
                    if self.constrain_steps > MAX_CONSTRAIN_STEPS {
                        self.backtrack_depth -= 1;
                        return Err(Syntax::error(
                            "Type-checking exceeded subtyping constraint step limit (type graph too complex)",
                            span,
                        ));
                    }
                }
                self.backtrack_depth -= 1;
                Err(self.sub_err(lhs, r, span))
            }

            // Structural Function subtyping (contravariant arg, covariant ret).
            (
                SimpleTy::Function { arg: a1, ret: r1 },
                SimpleTy::Function { arg: a2, ret: r2 },
            ) => {
                self.constrain(a2, a1, span)?;
                self.constrain(r1, r2, span)
            }

            // Effect handle passed as first-class function.
            (
                SimpleTy::EffectHandle { arg: a1, ret: r1, .. },
                SimpleTy::Function { arg: a2, ret: r2 },
            ) => {
                self.constrain(a2, a1, span)?;
                self.constrain(r1, r2, span)
            }

            // Bare nominal label passed as a constructor function (`map (Some, xs)`).
            (SimpleTy::Label(tag, inner), SimpleTy::Function { arg: fa, ret: fr })
                if matches!(inner.as_ref(), SimpleTy::Unit) =>
            {
                let constructed = SimpleTy::Label(tag.clone(), fa.clone());
                self.constrain(&constructed, fr, span)
            }

            // Structural Record subtyping (width & depth): every field required
            // by `r2` must exist in `r1` with `t1 <: t2`.
            (SimpleTy::Record(r1), SimpleTy::Record(r2)) => {
                for (k, t2) in r2 {
                    match r1.get(k) {
                        Some(t1) => self.constrain(t1, t2, span)?,
                        None => {
                            return Err(Syntax::error(
                                &format!(
                                    "Subtyping error: record `{}` is missing required field `{}`",
                                    self.render_ty(lhs, true),
                                    k
                                ),
                                span,
                            ))
                        }
                    }
                }
                Ok(())
            }

            // Covariant immutable collections & tuples & nominal labels.
            (SimpleTy::List(a), SimpleTy::List(b)) | (SimpleTy::Set(a), SimpleTy::Set(b)) => {
                self.constrain(a, b, span)
            }
            (SimpleTy::Map(k1, v1), SimpleTy::Map(k2, v2)) => {
                self.constrain(k1, k2, span)?;
                self.constrain(v1, v2, span)
            }
            (SimpleTy::Tuple(xs), SimpleTy::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.constrain(x, y, span)?;
                }
                Ok(())
            }
            (SimpleTy::Label(n1, p1), SimpleTy::Label(n2, p2)) if n1 == n2 => {
                self.constrain(p1, p2, span)
            }
            (
                SimpleTy::EffectHandle {
                    name: n1,
                    arg: a1,
                    ret: r1,
                },
                SimpleTy::EffectHandle {
                    name: n2,
                    arg: a2,
                    ret: r2,
                },
            ) if n1 == n2 => {
                self.constrain(a2, a1, span)?;
                self.constrain(r1, r2, span)
            }
            (SimpleTy::ProtocolHandle(n1), SimpleTy::ProtocolHandle(n2)) if n1 == n2 => Ok(()),

            _ => Err(self.sub_err(lhs, rhs, span)),
        }
    }

    fn render_ty(&self, ty: &SimpleTy, polar: bool) -> UnionTy {
        let mut coalescer = Coalescer::new(&self.vars, ty);
        coalescer.coalesce(ty, polar)
    }

    fn sub_err(&self, lhs: &SimpleTy, rhs: &SimpleTy, span: &Span) -> Syntax {
        Syntax::error(
            &format!(
                "Subtyping error: `{}` is not a subtype of `{}`",
                self.render_ty(lhs, true),
                self.render_ty(rhs, false)
            ),
            span,
        )
    }

    fn infer(&mut self, sst: &Spanned<SST>) -> Result<SimpleTy, Syntax> {
        let span = &sst.span;
        match &sst.item {
            SST::Base(base) => match base {
                Base::Wildcard => Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    span,
                )),
                Base::Lit(lit) => Ok(match lit {
                    Lit::Unit => SimpleTy::Unit,
                    Lit::Integer(_) => SimpleTy::Int,
                    Lit::Float(_) => SimpleTy::Float,
                    Lit::Boolean(_) => SimpleTy::Bool,
                    Lit::String(_) => SimpleTy::String,
                }),
                Base::Symbol(sym) => {
                    let poly = self.env.get(sym).cloned().ok_or_else(|| {
                        let name = self
                            .symbol_names
                            .get(sym)
                            .map(String::as_str)
                            .unwrap_or("symbol");
                        Syntax::error(
                            &format!("Unbound variable `{}` during union type checking", name),
                            span,
                        )
                    })?;
                    Ok(self.instantiate(&poly))
                }
                Base::Label(_, name) => Ok(SimpleTy::Label(name.clone(), Box::new(SimpleTy::Unit))),
                Base::Tuple(elems) => {
                    let mut out = Vec::with_capacity(elems.len());
                    for e in elems {
                        out.push(self.infer(e)?);
                    }
                    Ok(SimpleTy::Tuple(out))
                }
                // Heterogeneous lists infer `[A | B | ...]` automatically via
                // lower bounds on a fresh polar element variable!
                Base::List(items) => {
                    let elem = self.fresh_var();
                    for item in items {
                        let t = self.infer(item)?;
                        self.constrain(&t, &elem, &item.span)?;
                    }
                    Ok(SimpleTy::List(Box::new(elem)))
                }
                Base::Record(fields) => {
                    let mut map = BTreeMap::new();
                    for (k, v) in fields {
                        map.insert(k.clone(), self.infer(v)?);
                    }
                    Ok(SimpleTy::Record(map))
                }
                Base::RecordUpdate(base, fields) => {
                    let base_ty = self.infer(base)?;
                    let mut updated = BTreeMap::new();
                    for (k, v) in fields {
                        updated.insert(k.clone(), self.infer(v)?);
                    }
                    // Verify `base` is at least a record `{}`.
                    self.constrain(&base_ty, &SimpleTy::Record(BTreeMap::new()), &base.span)?;
                    // Preserve statically known fields from `base` when concrete;
                    // note that for an abstract parameter `cfg`, Simple-Sub width
                    // subtyping loses unseen extra fields unless row-tracked!
                    let mut merged = match &base_ty {
                        SimpleTy::Record(existing) => existing.clone(),
                        SimpleTy::Var(id) => {
                            let mut from_lbs = BTreeMap::new();
                            for lb in &self.vars[id.0].lower_bounds {
                                if let SimpleTy::Record(fs) = lb {
                                    for (k, v) in fs {
                                        from_lbs.insert(k.clone(), v.clone());
                                    }
                                }
                            }
                            from_lbs
                        }
                        _ => BTreeMap::new(),
                    };
                    for (k, v) in updated {
                        merged.insert(k, v);
                    }
                    Ok(SimpleTy::Record(merged))
                }
                Base::Field(rec, field_name) => {
                    let rec_ty = self.infer(rec)?;
                    let field_ty = self.fresh_var();
                    let mut req = BTreeMap::new();
                    req.insert(field_name.clone(), field_ty.clone());
                    self.constrain(&rec_ty, &SimpleTy::Record(req), span)?;
                    Ok(field_ty)
                }
                Base::Block(stmts) => self.infer_block(stmts),
                Base::Assign(pat, expr) => {
                    self.infer_assign(pat, expr)?;
                    Ok(SimpleTy::Unit)
                }
                Base::DeclareMut(_, _) | Base::MutAssign(_, _) | Base::Use(_) | Base::Module(_) => {
                    Ok(SimpleTy::Unit)
                }
                Base::Effect(sym, name) => {
                    let arg = self.fresh_var();
                    let ret = self.fresh_var();
                    let ty = SimpleTy::EffectHandle {
                        name: name.clone(),
                        arg: Box::new(arg),
                        ret: Box::new(ret),
                    };
                    self.env.insert(
                        *sym,
                        PolyTy {
                            level: self.level,
                            body: ty,
                        },
                    );
                    Ok(SimpleTy::Unit)
                }
                Base::Builtin(b) => Ok(self.infer_builtin(*b)),
                Base::TypeDecl(_) => Ok(SimpleTy::Unit),
                Base::Protocol(decl) => {
                    for m in &decl.methods {
                        self.level += 1;
                        let ty = self.lower_type_expr(&m.ty);
                        self.level -= 1;
                        self.env.insert(
                            m.sym.item,
                            PolyTy {
                                level: self.level,
                                body: ty,
                            },
                        );
                    }
                    self.env.insert(
                        decl.sym.item,
                        PolyTy {
                            level: self.level,
                            body: SimpleTy::ProtocolHandle(decl.name.clone()),
                        },
                    );
                    Ok(SimpleTy::Unit)
                }
                Base::Extend {
                    protocol, methods, ..
                } => {
                    let _ = self.infer(protocol)?;
                    for (_, expr) in methods {
                        let _ = self.infer(expr)?;
                    }
                    Ok(SimpleTy::Unit)
                }
                Base::TypeAscribe(expr, ty_expr) => {
                    let expr_ty = self.infer(expr)?;
                    let ann_ty = self.lower_type_expr(ty_expr);
                    self.constrain(&expr_ty, &ann_ty, &ty_expr.span)?;
                    Ok(ann_ty)
                }
                Base::Raise(expr) => {
                    let _ = self.infer(expr)?;
                    self.effects.insert("Condition".into());
                    Ok(SimpleTy::Bot)
                }
                Base::Warn(expr) => {
                    let _ = self.infer(expr)?;
                    self.effects.insert("Warning".into());
                    Ok(SimpleTy::Unit)
                }
                Base::Defer(expr) => {
                    let _ = self.infer(expr)?;
                    Ok(SimpleTy::Unit)
                }
                Base::Call(fun, arg) => self.infer_call(fun, arg, span),
                Base::BinOp(op, left, right) => self.infer_binop(*op, left, right, span),
                Base::UnaryOp(UnaryOp::Neg, operand) => {
                    let t = self.infer(operand)?;
                    let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                    self.constrain(&t, &num, span)?;
                    Ok(t)
                }
                // TRUE SET-THEORETIC UNION ON BRANCHES:
                // `if cond { 42 } else { "fallback" }` infers `Int | String`!
                Base::If(cond, then_b, else_b) => {
                    let c_ty = self.infer(cond)?;
                    self.constrain(&c_ty, &SimpleTy::Bool, &cond.span)?;
                    let t_ty = self.infer(then_b)?;
                    let e_ty = self.infer(else_b)?;
                    let res = self.fresh_var();
                    self.constrain(&t_ty, &res, &then_b.span)?;
                    self.constrain(&e_ty, &res, &else_b.span)?;
                    Ok(res)
                }
                Base::Match(scrutinee, arms) => self.infer_match(scrutinee, arms, span),
                Base::Restart { body, arms } => {
                    let res = self.fresh_var();
                    let bt = self.infer(body)?;
                    self.constrain(&bt, &res, &body.span)?;
                    for arm in arms {
                        let p_ty = self.fresh_var();
                        self.bind_pattern(&arm.pattern, &p_ty)?;
                        let at = self.infer(&arm.body)?;
                        self.constrain(&at, &res, &arm.body.span)?;
                    }
                    Ok(res)
                }
                Base::Handle { body, arms, .. } => {
                    let res = self.fresh_var();
                    let bt = self.infer(body)?;
                    self.constrain(&bt, &res, &body.span)?;
                    for arm in arms {
                        let p_ty = self.fresh_var();
                        self.bind_pattern(&arm.pattern, &p_ty)?;
                        let at = self.infer(&arm.body)?;
                        self.constrain(&at, &res, &arm.body.span)?;
                    }
                    Ok(res)
                }
            },
            SST::ScopedLambda(sl) => self.infer_lambda(sl),
            SST::ScopedDefer(sd) => {
                let _ = self.infer(&sd.body)?;
                Ok(SimpleTy::Unit)
            }
            SST::ScopedModule(sm) => self.infer_module(sm),
            SST::ScopedRestart(sr) => {
                let res = self.fresh_var();
                let bt = self.infer(&sr.body)?;
                self.constrain(&bt, &res, &sr.body.span)?;
                for arm in &sr.arms {
                    let p_ty = self.fresh_var();
                    self.bind_pattern(&arm.pattern, &p_ty)?;
                    let at = self.infer(&arm.body)?;
                    self.constrain(&at, &res, &arm.body.span)?;
                }
                Ok(res)
            }
            SST::ScopedHandle(sh) => {
                let res = self.fresh_var();
                let bt = self.infer(&sh.body)?;
                self.constrain(&bt, &res, &sh.body.span)?;

                let mk_fn = |u: &mut Self| SimpleTy::Function {
                    arg: Box::new(u.fresh_var()),
                    ret: Box::new(res.clone()),
                };
                let resume_ty = mk_fn(self);
                let inv_ty = mk_fn(self);
                let decl_ty = SimpleTy::Function {
                    arg: Box::new(SimpleTy::Unit),
                    ret: Box::new(res.clone()),
                };
                let has_ty = SimpleTy::Function {
                    arg: Box::new(SimpleTy::String),
                    ret: Box::new(SimpleTy::Bool),
                };
                let avail_ty = SimpleTy::List(Box::new(SimpleTy::String));

                self.env.insert(
                    sh.caps.resume,
                    PolyTy {
                        level: self.level,
                        body: resume_ty,
                    },
                );
                self.env.insert(
                    sh.caps.invoke_restart,
                    PolyTy {
                        level: self.level,
                        body: inv_ty,
                    },
                );
                self.env.insert(
                    sh.caps.decline,
                    PolyTy {
                        level: self.level,
                        body: decl_ty,
                    },
                );
                self.env.insert(
                    sh.caps.has_restart,
                    PolyTy {
                        level: self.level,
                        body: has_ty,
                    },
                );
                self.env.insert(
                    sh.caps.available_restarts,
                    PolyTy {
                        level: self.level,
                        body: avail_ty,
                    },
                );

                for arm in &sh.arms {
                    let p_ty = match &arm.matcher {
                        HandleArmMatch::Effect(eff_expr) => {
                            let eff_ty = self.infer(eff_expr)?;
                            match eff_ty {
                                SimpleTy::EffectHandle { arg, .. } => *arg,
                                _ => self.fresh_var(),
                            }
                        }
                        _ => self.fresh_var(),
                    };
                    self.bind_pattern(&arm.pattern, &p_ty)?;
                    let at = self.infer(&arm.body)?;
                    self.constrain(&at, &res, &arm.body.span)?;
                }
                Ok(res)
            }
        }
    }

    fn infer_block(&mut self, stmts: &[Spanned<SST>]) -> Result<SimpleTy, Syntax> {
        if stmts.is_empty() {
            return Ok(SimpleTy::Unit);
        }
        // Pre-bind forward-referenced lambda definitions for mutual recursion.
        for stmt in stmts {
            if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                if let Pattern::Symbol(sym) = pat.item {
                    if matches!(expr.item, SST::ScopedLambda(_)) && !self.env.contains_key(&sym) {
                        let placeholder = self.fresh_var();
                        self.env.insert(
                            sym,
                            PolyTy {
                                level: self.level,
                                body: placeholder,
                            },
                        );
                    }
                }
            }
        }
        let mut last = SimpleTy::Unit;
        for stmt in stmts {
            last = self.infer(stmt)?;
        }
        Ok(last)
    }

    fn infer_assign(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
    ) -> Result<(), Syntax> {
        if let Pattern::Symbol(sym) = pat.item {
            let is_mut = self.mutable_symbols.contains(&sym);
            let existing = self.env.get(&sym).cloned();
            if is_mut {
                let rhs = self.infer(expr)?;
                if let Some(prev) = existing {
                    self.constrain(&rhs, &prev.body, &pat.span)?;
                } else {
                    let cell = self.fresh_var();
                    self.constrain(&rhs, &cell, &pat.span)?;
                    self.env.insert(
                        sym,
                        PolyTy {
                            level: self.level,
                            body: cell,
                        },
                    );
                }
                return Ok(());
            }

            let outer_lvl = self.level;
            self.level += 1;
            let rhs = self.infer(expr)?;
            self.level -= 1;

            if let Some(prev) = existing {
                if prev.level <= outer_lvl {
                    let _ = self.constrain(&rhs, &prev.body, &pat.span);
                }
            }
            self.env.insert(
                sym,
                PolyTy {
                    level: outer_lvl,
                    body: rhs,
                },
            );
            return Ok(());
        }

        let rhs = self.infer(expr)?;
        self.bind_pattern(pat, &rhs)
    }

    fn infer_lambda(&mut self, sl: &ScopedLambda<Spanned<SST>>) -> Result<SimpleTy, Syntax> {
        let arg_ty = self.fresh_var();
        self.bind_pattern(&sl.arg, &arg_ty)?;
        let saved_effects = core::mem::take(&mut self.effects);
        let ret_ty = self.infer(&sl.body)?;
        self.effects = saved_effects;
        Ok(SimpleTy::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
        })
    }

    fn infer_module(&mut self, sm: &ScopedModule<Spanned<SST>>) -> Result<SimpleTy, Syntax> {
        let _ = self.infer(&sm.body)?;
        let mut fields = BTreeMap::new();
        for (name, unique) in &sm.exports {
            let ty = self
                .env
                .get(unique)
                .cloned()
                .map(|p| self.instantiate(&p))
                .unwrap_or_else(|| self.fresh_var());
            fields.insert(name.clone(), ty);
        }
        Ok(SimpleTy::Record(fields))
    }

    fn infer_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        if let SST::Base(Base::Label(_, tag)) = &fun.item {
            let arg_ty = self.infer(arg)?;
            return Ok(SimpleTy::Label(tag.clone(), Box::new(arg_ty)));
        }
        let fun_ty = self.infer(fun)?;
        let arg_ty = self.infer(arg)?;

        if let SimpleTy::EffectHandle {
            name,
            arg: ea,
            ret: er,
        } = &fun_ty
        {
            self.effects.insert(name.clone());
            self.constrain(&arg_ty, ea, &arg.span)?;
            return Ok((**er).clone());
        }

        let ret_ty = self.fresh_var();
        let expected = SimpleTy::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty.clone()),
        };
        self.constrain(&fun_ty, &expected, span)?;
        Ok(ret_ty)
    }

    fn infer_binop(
        &mut self,
        op: BinOp,
        left: &Spanned<SST>,
        right: &Spanned<SST>,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        let lt = self.infer(left)?;
        let rt = self.infer(right)?;
        match op {
            BinOp::Add => {
                let addable = SimpleTy::Union(vec![
                    SimpleTy::Int,
                    SimpleTy::Float,
                    SimpleTy::Rat,
                    SimpleTy::String,
                    SimpleTy::Bytes,
                    SimpleTy::List(Box::new(self.fresh_var())),
                ]);
                let res = self.fresh_homogeneous_var(span);
                self.constrain(&res, &addable, span)?;
                self.constrain(&lt, &res, &left.span)?;
                self.constrain(&rt, &res, &right.span)?;
                // When one operand is already concrete (`n + 1`, `s + "!"`),
                // immediately tighten the other operand's upper bound too.
                match (&lt, &rt) {
                    (SimpleTy::Int, _) | (_, SimpleTy::Int) => {
                        self.constrain(&res, &SimpleTy::Int, span)?;
                    }
                    (SimpleTy::Float, _) | (_, SimpleTy::Float) => {
                        self.constrain(&res, &SimpleTy::Float, span)?;
                    }
                    (SimpleTy::Rat, _) | (_, SimpleTy::Rat) => {
                        self.constrain(&res, &SimpleTy::Rat, span)?;
                    }
                    (SimpleTy::String, _) | (_, SimpleTy::String) => {
                        self.constrain(&res, &SimpleTy::String, span)?;
                    }
                    (SimpleTy::Bytes, _) | (_, SimpleTy::Bytes) => {
                        self.constrain(&res, &SimpleTy::Bytes, span)?;
                    }
                    _ => {}
                }
                Ok(res)
            }
            BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow => {
                let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                let res = self.fresh_homogeneous_var(span);
                self.constrain(&res, &num, span)?;
                self.constrain(&lt, &res, &left.span)?;
                self.constrain(&rt, &res, &right.span)?;
                match (&lt, &rt) {
                    (SimpleTy::Int, _) | (_, SimpleTy::Int) => {
                        self.constrain(&res, &SimpleTy::Int, span)?;
                    }
                    (SimpleTy::Float, _) | (_, SimpleTy::Float) => {
                        self.constrain(&res, &SimpleTy::Float, span)?;
                    }
                    (SimpleTy::Rat, _) | (_, SimpleTy::Rat) => {
                        self.constrain(&res, &SimpleTy::Rat, span)?;
                    }
                    _ => {}
                }
                Ok(res)
            }
            BinOp::Less | BinOp::LessEqual | BinOp::Greater | BinOp::GreaterEqual => {
                let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                let joined = self.fresh_homogeneous_var(span);
                self.constrain(&joined, &num, span)?;
                self.constrain(&lt, &joined, &left.span)?;
                self.constrain(&rt, &joined, &right.span)?;
                Ok(SimpleTy::Bool)
            }
            BinOp::Equal | BinOp::NotEqual => Ok(SimpleTy::Bool),
        }
    }

    fn infer_match(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        let scrut_ty = self.infer(scrutinee)?;
        let res = self.fresh_var();

        // Share one list element variable across all `Pattern::List` arms so
        // `| [] -> ... | [h, ..t] -> ...` flows the element type directly into
        // `h` and `t` without `[]` shadowing `[h, ..t]`.
        let shared_list_elem: Option<SimpleTy> = if arms
            .iter()
            .any(|a| matches!(a.pattern.item, Pattern::List { .. }))
        {
            Some(self.fresh_var())
        } else {
            None
        };
        let mut pushed_list_arm = false;

        let mut expected_arms = Vec::new();
        for arm in arms {
            let pat_ty = match (&arm.pattern.item, &shared_list_elem) {
                (Pattern::List { head, rest }, Some(elem)) => {
                    let list_ty = SimpleTy::List(Box::new(elem.clone()));
                    for h in head {
                        self.bind_pattern(h, elem)?;
                    }
                    if let Some(r) = rest {
                        self.bind_pattern(r, &list_ty)?;
                    }
                    if !pushed_list_arm {
                        pushed_list_arm = true;
                        expected_arms.push(list_ty);
                    }
                    if let Some(guard) = &arm.guard {
                        let g_ty = self.infer(guard)?;
                        self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
                    }
                    let body_ty = self.infer(&arm.body)?;
                    self.constrain(&body_ty, &res, &arm.body.span)?;
                    continue;
                }
                _ => self.pattern_type(&arm.pattern)?,
            };
            // If an arm is a catch-all symbol binding (`| x -> ...`), flow the
            // scrutinee directly into that symbol even when earlier arms could
            // also match (e.g., `| 0 -> 1 | n -> n + 1`).
            if matches!(arm.pattern.item, Pattern::Symbol(_)) {
                self.constrain(&scrut_ty, &pat_ty, &arm.pattern.span)?;
            }
            expected_arms.push(pat_ty);
            if let Some(guard) = &arm.guard {
                let g_ty = self.infer(guard)?;
                self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
            }
            let body_ty = self.infer(&arm.body)?;
            self.constrain(&body_ty, &res, &arm.body.span)?;
        }

        if !expected_arms.is_empty() {
            let union_pats = if expected_arms.len() == 1 {
                expected_arms.pop().unwrap()
            } else {
                SimpleTy::Union(expected_arms)
            };
            self.constrain(&scrut_ty, &union_pats, span)?;
        }
        Ok(res)
    }

    fn pattern_type(&mut self, pat: &Spanned<Pattern<UniqueSymbol>>) -> Result<SimpleTy, Syntax> {
        match &pat.item {
            Pattern::Wildcard => Ok(SimpleTy::Top),
            Pattern::Symbol(sym) => {
                let v = self.fresh_var();
                self.env.insert(
                    *sym,
                    PolyTy {
                        level: self.level,
                        body: v.clone(),
                    },
                );
                Ok(v)
            }
            Pattern::Lit(lit) => Ok(match lit {
                Lit::Unit => SimpleTy::Unit,
                Lit::Integer(_) => SimpleTy::Int,
                Lit::Float(_) => SimpleTy::Float,
                Lit::Boolean(_) => SimpleTy::Bool,
                Lit::String(_) => SimpleTy::String,
            }),
            Pattern::Label(tag, inner) => {
                let p = self.pattern_type(inner)?;
                Ok(SimpleTy::Label(tag.clone(), Box::new(p)))
            }
            Pattern::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.pattern_type(e)?);
                }
                Ok(SimpleTy::Tuple(out))
            }
            Pattern::List { head, rest } => {
                let elem = self.fresh_var();
                for h in head {
                    let ht = self.pattern_type(h)?;
                    self.constrain(&elem, &ht, &h.span)?;
                }
                let list_ty = SimpleTy::List(Box::new(elem));
                if let Some(r) = rest {
                    self.bind_pattern(r, &list_ty)?;
                }
                Ok(list_ty)
            }
            Pattern::Record(fields) => {
                let mut map = BTreeMap::new();
                for (k, sub) in fields {
                    map.insert(k.clone(), self.pattern_type(sub)?);
                }
                Ok(SimpleTy::Record(map))
            }
            Pattern::Typed(inner, ty_expr) => {
                let t = self.lower_type_expr(ty_expr);
                self.bind_pattern(inner, &t)?;
                Ok(t)
            }
            Pattern::Chain(_) => Ok(SimpleTy::Top),
        }
    }

    fn bind_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &SimpleTy,
    ) -> Result<(), Syntax> {
        let span = &pat.span;
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                self.env.insert(
                    *sym,
                    PolyTy {
                        level: self.level,
                        body: expected.clone(),
                    },
                );
                Ok(())
            }
            Pattern::Lit(lit) => {
                let lt = match lit {
                    Lit::Unit => SimpleTy::Unit,
                    Lit::Integer(_) => SimpleTy::Int,
                    Lit::Float(_) => SimpleTy::Float,
                    Lit::Boolean(_) => SimpleTy::Bool,
                    Lit::String(_) => SimpleTy::String,
                };
                self.constrain(expected, &lt, span)
            }
            Pattern::Label(tag, inner) => {
                let payload = self.fresh_var();
                self.constrain(
                    expected,
                    &SimpleTy::Label(tag.clone(), Box::new(payload.clone())),
                    span,
                )?;
                self.bind_pattern(inner, &payload)
            }
            Pattern::Tuple(elems) => {
                let elem_vars: Vec<SimpleTy> = elems.iter().map(|_| self.fresh_var()).collect();
                self.constrain(expected, &SimpleTy::Tuple(elem_vars.clone()), span)?;
                for (e, v) in elems.iter().zip(elem_vars.iter()) {
                    self.bind_pattern(e, v)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let elem = self.fresh_var();
                let list_ty = SimpleTy::List(Box::new(elem.clone()));
                self.constrain(expected, &list_ty, span)?;
                for h in head {
                    self.bind_pattern(h, &elem)?;
                }
                if let Some(r) = rest {
                    self.bind_pattern(r, &list_ty)?;
                }
                Ok(())
            }
            Pattern::Record(fields) => {
                let mut req = BTreeMap::new();
                let mut pairs = Vec::with_capacity(fields.len());
                for (k, sub) in fields {
                    let v = self.fresh_var();
                    req.insert(k.clone(), v.clone());
                    pairs.push((sub, v));
                }
                self.constrain(expected, &SimpleTy::Record(req), span)?;
                for (sub, v) in pairs {
                    self.bind_pattern(sub, &v)?;
                }
                Ok(())
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann = self.lower_type_expr(ty_expr);
                self.constrain(expected, &ann, &ty_expr.span)?;
                self.bind_pattern(inner, &ann)
            }
            Pattern::Chain(_) => Ok(()),
        }
    }

    fn lower_type_expr(&mut self, te: &Spanned<TypeExpr>) -> SimpleTy {
        match &te.item {
            TypeExpr::Unit => SimpleTy::Unit,
            TypeExpr::Int => SimpleTy::Int,
            TypeExpr::Float => SimpleTy::Float,
            TypeExpr::Bool => SimpleTy::Bool,
            TypeExpr::String => SimpleTy::String,
            TypeExpr::Wildcard | TypeExpr::Var(_) => self.fresh_var(),
            TypeExpr::Tuple(xs) => {
                SimpleTy::Tuple(xs.iter().map(|x| self.lower_type_expr(x)).collect())
            }
            TypeExpr::List(e) => SimpleTy::List(Box::new(self.lower_type_expr(e))),
            TypeExpr::Record { fields, .. } => SimpleTy::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.lower_type_expr(v)))
                    .collect(),
            ),
            TypeExpr::Function { arg, ret, .. } => SimpleTy::Function {
                arg: Box::new(self.lower_type_expr(arg)),
                ret: Box::new(self.lower_type_expr(ret)),
            },
            TypeExpr::Named(name, args) if name == "Rat" && args.is_empty() => SimpleTy::Rat,
            TypeExpr::Named(name, args) if name == "Bytes" && args.is_empty() => SimpleTy::Bytes,
            TypeExpr::Named(name, args) if name == "F64Array" && args.is_empty() => {
                SimpleTy::FloatArray
            }
            TypeExpr::Named(name, args) if name == "Map" && args.len() == 2 => SimpleTy::Map(
                Box::new(self.lower_type_expr(&args[0])),
                Box::new(self.lower_type_expr(&args[1])),
            ),
            TypeExpr::Named(name, args) if name == "Set" && args.len() == 1 => {
                SimpleTy::Set(Box::new(self.lower_type_expr(&args[0])))
            }
            TypeExpr::Named(_, _) => self.fresh_var(),
        }
    }

    fn infer_builtin(&mut self, builtin: Builtin) -> SimpleTy {
        let f = |a: SimpleTy, r: SimpleTy| SimpleTy::Function {
            arg: Box::new(a),
            ret: Box::new(r),
        };
        match builtin {
            Builtin::MapEmpty => f(
                SimpleTy::Unit,
                SimpleTy::Map(Box::new(SimpleTy::Bot), Box::new(SimpleTy::Bot)),
            ),
            Builtin::MapFrom => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                f(
                    SimpleTy::List(Box::new(SimpleTy::Tuple(vec![k.clone(), v.clone()]))),
                    SimpleTy::Map(Box::new(k), Box::new(v)),
                )
            }
            Builtin::MapGet => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                f(
                    SimpleTy::Tuple(vec![
                        SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone())),
                        k,
                    ]),
                    SimpleTy::Union(vec![
                        SimpleTy::Label("Some".into(), Box::new(v)),
                        SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                    ]),
                )
            }
            Builtin::MapAssoc => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone()));
                f(SimpleTy::Tuple(vec![m.clone(), k, v]), m)
            }
            Builtin::MapDissoc => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k.clone()), Box::new(v));
                f(SimpleTy::Tuple(vec![m.clone(), k]), m)
            }
            Builtin::MapMerge => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k), Box::new(v));
                f(SimpleTy::Tuple(vec![m.clone(), m.clone()]), m)
            }
            Builtin::MapHas => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                f(
                    SimpleTy::Tuple(vec![SimpleTy::Map(Box::new(k.clone()), Box::new(v)), k]),
                    SimpleTy::Bool,
                )
            }
            Builtin::MapCount => f(
                SimpleTy::Map(Box::new(SimpleTy::Top), Box::new(SimpleTy::Top)),
                SimpleTy::Int,
            ),
            Builtin::MapKeys => {
                let k = self.fresh_var();
                f(
                    SimpleTy::Map(Box::new(k.clone()), Box::new(SimpleTy::Top)),
                    SimpleTy::List(Box::new(k)),
                )
            }
            Builtin::MapVals => {
                let v = self.fresh_var();
                f(
                    SimpleTy::Map(Box::new(SimpleTy::Top), Box::new(v.clone())),
                    SimpleTy::List(Box::new(v)),
                )
            }
            Builtin::MapEntries => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                f(
                    SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone())),
                    SimpleTy::List(Box::new(SimpleTy::Tuple(vec![k, v]))),
                )
            }
            Builtin::SetEmpty => f(SimpleTy::Unit, SimpleTy::Set(Box::new(SimpleTy::Bot))),
            Builtin::SetFrom => {
                let a = self.fresh_var();
                f(
                    SimpleTy::List(Box::new(a.clone())),
                    SimpleTy::Set(Box::new(a)),
                )
            }
            Builtin::SetConj | Builtin::SetDisj => {
                let a = self.fresh_var();
                let s = SimpleTy::Set(Box::new(a.clone()));
                f(SimpleTy::Tuple(vec![s.clone(), a]), s)
            }
            Builtin::SetHas => {
                let a = self.fresh_var();
                f(
                    SimpleTy::Tuple(vec![SimpleTy::Set(Box::new(a.clone())), a]),
                    SimpleTy::Bool,
                )
            }
            Builtin::SetCount => f(SimpleTy::Set(Box::new(SimpleTy::Top)), SimpleTy::Int),
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDiff => {
                let a = self.fresh_var();
                let s = SimpleTy::Set(Box::new(a));
                f(SimpleTy::Tuple(vec![s.clone(), s.clone()]), s)
            }
            Builtin::SetToList => {
                let a = self.fresh_var();
                f(
                    SimpleTy::Set(Box::new(a.clone())),
                    SimpleTy::List(Box::new(a)),
                )
            }
            Builtin::StrLen => f(SimpleTy::String, SimpleTy::Int),
            Builtin::StrSplit => f(
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String]),
                SimpleTy::List(Box::new(SimpleTy::String)),
            ),
            Builtin::StrJoin => f(
                SimpleTy::Tuple(vec![
                    SimpleTy::String,
                    SimpleTy::List(Box::new(SimpleTy::String)),
                ]),
                SimpleTy::String,
            ),
            Builtin::StrTrim | Builtin::StrUpper | Builtin::StrLower => {
                f(SimpleTy::String, SimpleTy::String)
            }
            Builtin::StrContains | Builtin::StrStartsWith | Builtin::StrEndsWith => f(
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String]),
                SimpleTy::Bool,
            ),
            Builtin::StrReplace => f(
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String, SimpleTy::String]),
                SimpleTy::String,
            ),
            Builtin::StrChars | Builtin::StrScalars | Builtin::StrGraphemes => {
                f(SimpleTy::String, SimpleTy::List(Box::new(SimpleTy::String)))
            }
            Builtin::StrBytes => f(SimpleTy::String, SimpleTy::List(Box::new(SimpleTy::Int))),
            Builtin::StrSlice => f(
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::String,
            ),
            Builtin::ToString => f(SimpleTy::Top, SimpleTy::String),
            Builtin::Abs => {
                let a = self.fresh_numeric_var();
                f(a.clone(), a)
            }
            Builtin::Min | Builtin::Max => {
                let a = self.fresh_numeric_var();
                f(SimpleTy::Tuple(vec![a.clone(), a.clone()]), a)
            }
            Builtin::Clamp => {
                let a = self.fresh_numeric_var();
                f(SimpleTy::Tuple(vec![a.clone(), a.clone(), a.clone()]), a)
            }
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                f(SimpleTy::Float, SimpleTy::Int)
            }
            Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan => f(SimpleTy::Float, SimpleTy::Float),
            Builtin::IntToFloat => f(SimpleTy::Int, SimpleTy::Float),
            Builtin::ParseInt => f(
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Int)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::ParseFloat => f(
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Float)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitShl
            | Builtin::BitShr => f(
                SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Int,
            ),
            Builtin::BitNot => f(SimpleTy::Int, SimpleTy::Int),
            Builtin::RecordKeys => f(
                SimpleTy::Record(BTreeMap::new()),
                SimpleTy::List(Box::new(SimpleTy::String)),
            ),
            Builtin::RecordHas => f(
                SimpleTy::Tuple(vec![SimpleTy::Record(BTreeMap::new()), SimpleTy::String]),
                SimpleTy::Bool,
            ),
            // Under Simple-Sub, heterogeneous records convert seamlessly to
            // `Map String Any` (or `Map String (Int | String)` when concrete)!
            Builtin::RecordToMap => f(
                SimpleTy::Record(BTreeMap::new()),
                SimpleTy::Map(Box::new(SimpleTy::String), Box::new(SimpleTy::Top)),
            ),
            Builtin::SealProtocol => f(SimpleTy::Top, SimpleTy::Unit),
            Builtin::RatNew => f(SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]), SimpleTy::Rat),
            Builtin::RatFromInt => f(SimpleTy::Int, SimpleTy::Rat),
            Builtin::RatNum | Builtin::RatDen => f(SimpleTy::Rat, SimpleTy::Int),
            Builtin::RatToFloat => f(SimpleTy::Rat, SimpleTy::Float),
            Builtin::BytesEmpty => f(SimpleTy::Unit, SimpleTy::Bytes),
            Builtin::BytesFromList => f(SimpleTy::List(Box::new(SimpleTy::Int)), SimpleTy::Bytes),
            Builtin::BytesToList => f(SimpleTy::Bytes, SimpleTy::List(Box::new(SimpleTy::Int))),
            Builtin::BytesFromStr => f(SimpleTy::String, SimpleTy::Bytes),
            Builtin::BytesToStr => f(
                SimpleTy::Bytes,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::String)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BytesLen => f(SimpleTy::Bytes, SimpleTy::Int),
            Builtin::BytesGet | Builtin::BytesReadU32Be | Builtin::BytesReadU64Be => f(
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int]),
                SimpleTy::Union(vec![
                    SimpleTy::Label("Some".into(), Box::new(SimpleTy::Int)),
                    SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                ]),
            ),
            Builtin::BytesSet => f(
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesPush => f(
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesSlice => f(
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesXor => f(
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Bytes]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesToHex => f(SimpleTy::Bytes, SimpleTy::String),
            Builtin::BytesFromHex => f(
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Bytes)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BytesWriteU32Be | Builtin::BytesWriteU64Be => f(SimpleTy::Int, SimpleTy::Bytes),
            Builtin::F64Zeros => f(SimpleTy::Int, SimpleTy::FloatArray),
            Builtin::F64FromList => {
                f(SimpleTy::List(Box::new(SimpleTy::Float)), SimpleTy::FloatArray)
            }
            Builtin::F64ToList => {
                f(SimpleTy::FloatArray, SimpleTy::List(Box::new(SimpleTy::Float)))
            }
            Builtin::F64Len => f(SimpleTy::FloatArray, SimpleTy::Int),
            Builtin::F64Get => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int]),
                SimpleTy::Union(vec![
                    SimpleTy::Label("Some".into(), Box::new(SimpleTy::Float)),
                    SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                ]),
            ),
            Builtin::F64Set => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int, SimpleTy::Float]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Push => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Float]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Slice => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Sum => f(SimpleTy::FloatArray, SimpleTy::Float),
            Builtin::F64Dot => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::FloatArray]),
                SimpleTy::Float,
            ),
            Builtin::F64Add => f(
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::FloatArray]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Scale => f(
                SimpleTy::Tuple(vec![SimpleTy::Float, SimpleTy::FloatArray]),
                SimpleTy::FloatArray,
            ),
            Builtin::ListReverse => {
                let a = self.fresh_var();
                let list = SimpleTy::List(Box::new(a));
                f(list.clone(), list)
            }
        }
    }
}

/// Polar coalescer turning a solved Simple-Sub variable graph into simplified
/// human-readable set-theoretic union (`|`) and intersection (`&`) types.
struct Coalescer<'a> {
    vars: &'a [VarState],
    names: HashMap<VarId, String>,
    next_name: usize,
    in_progress: HashSet<(VarId, bool)>,
    recursive: HashMap<(VarId, bool), String>,
    memo: HashMap<(VarId, bool), UnionTy>,
    pos_vars: HashSet<VarId>,
    neg_vars: HashSet<VarId>,
    steps: usize,
}

impl<'a> Coalescer<'a> {
    fn new(vars: &'a [VarState], root: &SimpleTy) -> Self {
        let mut c = Coalescer {
            vars,
            names: HashMap::new(),
            next_name: 0,
            in_progress: HashSet::new(),
            recursive: HashMap::new(),
            memo: HashMap::new(),
            pos_vars: HashSet::new(),
            neg_vars: HashSet::new(),
            steps: 0,
        };
        let mut seen = HashSet::new();
        c.collect_polarities(root, true, &mut seen);
        c
    }

    fn collect_polarities(
        &mut self,
        ty: &SimpleTy,
        polar: bool,
        seen: &mut HashSet<(VarId, bool)>,
    ) {
        match ty {
            SimpleTy::Var(id) => {
                if polar {
                    self.pos_vars.insert(*id);
                } else {
                    self.neg_vars.insert(*id);
                }
                if !seen.insert((*id, polar)) {
                    return;
                }
                let bounds = if polar {
                    &self.vars[id.0].lower_bounds
                } else {
                    &self.vars[id.0].upper_bounds
                };
                for b in bounds {
                    self.collect_polarities(b, polar, seen);
                }
            }
            SimpleTy::Tuple(xs) | SimpleTy::Union(xs) | SimpleTy::Inter(xs) => {
                for x in xs {
                    self.collect_polarities(x, polar, seen);
                }
            }
            SimpleTy::List(e) | SimpleTy::Set(e) | SimpleTy::Label(_, e) => {
                self.collect_polarities(e, polar, seen);
            }
            SimpleTy::Map(k, v) => {
                self.collect_polarities(k, polar, seen);
                self.collect_polarities(v, polar, seen);
            }
            SimpleTy::Record(fs) => {
                for v in fs.values() {
                    self.collect_polarities(v, polar, seen);
                }
            }
            SimpleTy::Function { arg, ret } | SimpleTy::EffectHandle { arg, ret, .. } => {
                self.collect_polarities(arg, !polar, seen);
                self.collect_polarities(ret, polar, seen);
            }
            _ => {}
        }
    }

    fn var_name(&mut self, id: VarId) -> String {
        if let Some(n) = self.names.get(&id) {
            return n.clone();
        }
        let idx = self.next_name;
        self.next_name += 1;
        let letter = (b'a' + (idx % 26) as u8) as char;
        let round = idx / 26;
        let name = if round == 0 {
            letter.to_string()
        } else {
            format!("{}{}", letter, round)
        };
        self.names.insert(id, name.clone());
        name
    }

    fn coalesce(&mut self, ty: &SimpleTy, polar: bool) -> UnionTy {
        self.steps += 1;
        if self.steps > MAX_COALESCE_STEPS {
            return if polar { UnionTy::Top } else { UnionTy::Bot };
        }
        match ty {
            SimpleTy::Top => UnionTy::Top,
            SimpleTy::Bot => UnionTy::Bot,
            SimpleTy::Unit => UnionTy::Unit,
            SimpleTy::Int => UnionTy::Int,
            SimpleTy::Float => UnionTy::Float,
            SimpleTy::Rat => UnionTy::Rat,
            SimpleTy::Bool => UnionTy::Bool,
            SimpleTy::String => UnionTy::String,
            SimpleTy::Bytes => UnionTy::Bytes,
            SimpleTy::FloatArray => UnionTy::FloatArray,
            SimpleTy::ProtocolHandle(n) => UnionTy::ProtocolHandle(n.clone()),
            SimpleTy::EffectHandle { name, .. } => UnionTy::EffectHandle(name.clone()),
            SimpleTy::Tuple(xs) => {
                UnionTy::Tuple(xs.iter().map(|x| self.coalesce(x, polar)).collect())
            }
            SimpleTy::List(e) => UnionTy::List(Box::new(self.coalesce(e, polar))),
            SimpleTy::Set(e) => UnionTy::Set(Box::new(self.coalesce(e, polar))),
            SimpleTy::Map(k, v) => UnionTy::Map(
                Box::new(self.coalesce(k, polar)),
                Box::new(self.coalesce(v, polar)),
            ),
            SimpleTy::Record(fs) => UnionTy::Record(
                fs.iter()
                    .map(|(k, v)| (k.clone(), self.coalesce(v, polar)))
                    .collect(),
            ),
            SimpleTy::Label(n, p) => {
                UnionTy::Label(n.clone(), Box::new(self.coalesce(p, polar)))
            }
            SimpleTy::Function { arg, ret } => UnionTy::Function(
                Box::new(self.coalesce(arg, !polar)),
                Box::new(self.coalesce(ret, polar)),
            ),
            SimpleTy::Union(xs) => simplify_union(xs.iter().map(|x| self.coalesce(x, polar))),
            SimpleTy::Inter(xs) => simplify_inter(xs.iter().map(|x| self.coalesce(x, polar))),
            SimpleTy::Var(id) => {
                let key = (*id, polar);
                if self.in_progress.contains(&key) {
                    let name = if let Some(existing) = self.recursive.get(&key) {
                        existing.clone()
                    } else {
                        let fresh = self.var_name(*id);
                        self.recursive.insert(key, fresh.clone());
                        fresh
                    };
                    return UnionTy::Var(name);
                }
                if let Some(cached) = self.memo.get(&key) {
                    return cached.clone();
                }

                self.in_progress.insert(key);
                let bounds = if polar {
                    &self.vars[id.0].lower_bounds
                } else {
                    &self.vars[id.0].upper_bounds
                };

                let mut coalesced_bounds: Vec<UnionTy> =
                    bounds.iter().map(|b| self.coalesce(b, polar)).collect();
                self.in_progress.remove(&key);

                let bipolar = self.pos_vars.contains(id) && self.neg_vars.contains(id);

                let res = if coalesced_bounds.is_empty() {
                    if bipolar {
                        UnionTy::Var(self.var_name(*id))
                    } else if polar {
                        // A positive-only unconstrained variable (like `[]`'s
                        // element type) is equivalent to `Bot` (`Never`).
                        UnionTy::Bot
                    } else {
                        // A negative-only unconstrained variable (like `_`)
                        // accepts `Top` (`Any`).
                        UnionTy::Top
                    }
                } else if polar {
                    if bipolar {
                        coalesced_bounds.push(UnionTy::Var(self.var_name(*id)));
                    }
                    simplify_union(coalesced_bounds.into_iter())
                } else {
                    if bipolar {
                        coalesced_bounds.push(UnionTy::Var(self.var_name(*id)));
                    }
                    simplify_inter(coalesced_bounds.into_iter())
                };

                let out = if let Some(rec_name) = self.recursive.remove(&key) {
                    UnionTy::Rec(rec_name, Box::new(res))
                } else {
                    res
                };
                // Only cache closed sub-results (when no outer in-progress cycle
                // var was referenced inside `out`) — safe whenever `in_progress` is empty
                // or no recursive outer binders exist.
                if self.in_progress.is_empty() {
                    self.memo.insert(key, out.clone());
                }
                out
            }
        }
    }
}

fn simplify_union(iter: impl Iterator<Item = UnionTy>) -> UnionTy {
    let mut flat = BTreeSet::new();
    let mut list_elems = Vec::new();
    let mut set_elems = Vec::new();
    for item in iter {
        match item {
            UnionTy::Bot => {}
            UnionTy::Top => return UnionTy::Top,
            UnionTy::Union(sub) => {
                for s in sub {
                    match s {
                        UnionTy::Top => return UnionTy::Top,
                        UnionTy::Bot => {}
                        UnionTy::List(e) => list_elems.push(*e),
                        UnionTy::Set(e) => set_elems.push(*e),
                        other => {
                            flat.insert(other);
                        }
                    }
                }
            }
            UnionTy::List(e) => list_elems.push(*e),
            UnionTy::Set(e) => set_elems.push(*e),
            other => {
                flat.insert(other);
            }
        }
    }
    if !list_elems.is_empty() {
        flat.insert(UnionTy::List(Box::new(simplify_union(
            list_elems.into_iter(),
        ))));
    }
    if !set_elems.is_empty() {
        flat.insert(UnionTy::Set(Box::new(simplify_union(
            set_elems.into_iter(),
        ))));
    }
    match flat.len() {
        0 => UnionTy::Bot,
        1 => flat.into_iter().next().unwrap(),
        _ => UnionTy::Union(flat.into_iter().collect()),
    }
}

fn simplify_inter(iter: impl Iterator<Item = UnionTy>) -> UnionTy {
    let mut flat = BTreeSet::new();
    for item in iter {
        match item {
            UnionTy::Top => {}
            UnionTy::Bot => return UnionTy::Bot,
            UnionTy::Inter(sub) => {
                for s in sub {
                    if s == UnionTy::Bot {
                        return UnionTy::Bot;
                    }
                    if s != UnionTy::Top {
                        flat.insert(s);
                    }
                }
            }
            other => {
                flat.insert(other);
            }
        }
    }
    match flat.len() {
        0 => UnionTy::Top,
        1 => flat.into_iter().next().unwrap(),
        _ => UnionTy::Inter(flat.into_iter().collect()),
    }
}
