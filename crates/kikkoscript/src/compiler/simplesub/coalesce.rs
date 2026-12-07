use core::fmt::{self, Display, Formatter};

use crate::compat::*;

use super::{SimpleTy, VarId, VarState, MAX_COALESCE_STEPS};

/// Resolved, user-facing set-theoretic type inferred by [`UnionChecker`](super::UnionChecker).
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
    Regex,
    Var(String),
    Tuple(Vec<UnionTy>),
    List(Box<UnionTy>),
    Set(Box<UnionTy>),
    Map(Box<UnionTy>, Box<UnionTy>),
    Record(BTreeMap<String, UnionTy>),
    Label(String, Box<UnionTy>),
    Named(String, Vec<UnionTy>),
    Function(Box<UnionTy>, Box<UnionTy>, BTreeSet<String>),
    Union(Vec<UnionTy>),
    Inter(Vec<UnionTy>),
    Rec(String, Box<UnionTy>),
    EffectHandle(String),
    ProtocolHandle(String),
}

/// Output of [`UnionChecker::check`](super::UnionChecker::check), carrying the
/// simplified set-theoretic type and residual effect set.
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
        UnionTy::Regex => "Regex".into(),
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
        UnionTy::Named(name, args) => {
            if args.is_empty() {
                name.clone()
            } else {
                let parts: Vec<String> = args.iter().map(|a| fmt_union_ty(a, true)).collect();
                let rendered = format!("{} {}", name, parts.join(" "));
                if parens {
                    format!("({})", rendered)
                } else {
                    rendered
                }
            }
        }
        UnionTy::Function(a, r, effs) => {
            let base = format!("{} -> {}", fmt_union_ty(a, true), fmt_union_ty(r, false));
            let inner = if effs.is_empty() {
                base
            } else {
                let names: Vec<&str> = effs.iter().map(String::as_str).collect();
                format!("{} / <{}>", base, names.join(", "))
            };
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

pub(super) fn coalesce_root(vars: &[VarState], root: &SimpleTy) -> UnionTy {
    coalesce_with_polarity(vars, root, true)
}

pub(super) fn coalesce_with_polarity(vars: &[VarState], root: &SimpleTy, polar: bool) -> UnionTy {
    let mut c = Coalescer::new(vars, root, polar);
    c.coalesce(root, polar)
}

/// Polar coalescer converting an internal constraint graph (`SimpleTy`) into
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
    fn new(vars: &'a [VarState], root: &SimpleTy, root_polar: bool) -> Self {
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
        c.collect_polarities(root, root_polar, &mut seen);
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
                if polar {
                    if let Some(ov) = &self.vars[id.0].record_overlay {
                        self.collect_polarities(&SimpleTy::Var(ov.src), true, seen);
                        for v in ov.written.values() {
                            self.collect_polarities(v, true, seen);
                        }
                    }
                    for b in &self.vars[id.0].lower_bounds {
                        self.collect_polarities(b, true, seen);
                    }
                } else {
                    for b in &self.vars[id.0].upper_bounds {
                        self.collect_polarities(b, false, seen);
                    }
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
            SimpleTy::Named(_, args) => {
                for a in args {
                    self.collect_polarities(a, polar, seen);
                }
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
            SimpleTy::Function { arg, ret, .. } | SimpleTy::EffectHandle { arg, ret, .. } => {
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

    fn collect_effects(&self, eff_var: VarId) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut visited = HashSet::new();
        self.collect_effects_rec(eff_var, &mut out, &mut visited);
        out
    }

    fn collect_effects_rec(
        &self,
        var: VarId,
        out: &mut BTreeSet<String>,
        visited: &mut HashSet<VarId>,
    ) {
        if !visited.insert(var) {
            return;
        }
        for lb in &self.vars[var.0].lower_bounds {
            match lb {
                SimpleTy::EffectTag(name) => {
                    out.insert(name.clone());
                }
                SimpleTy::Var(other) => self.collect_effects_rec(*other, out, visited),
                _ => {}
            }
        }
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
            SimpleTy::Regex => UnionTy::Regex,
            SimpleTy::ProtocolHandle(_, n) => UnionTy::ProtocolHandle(n.clone()),
            SimpleTy::EffectHandle { name, .. } => UnionTy::EffectHandle(name.clone()),
            SimpleTy::EffectTag(n) => UnionTy::Var(n.clone()),
            SimpleTy::Skolem(_, n) | SimpleTy::SkolemRecord(_, n) => UnionTy::Var(n.clone()),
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
            SimpleTy::Named(n, args) => UnionTy::Named(
                n.clone(),
                args.iter().map(|a| self.coalesce(a, polar)).collect(),
            ),
            SimpleTy::Label(n, p) => {
                UnionTy::Label(n.clone(), Box::new(self.coalesce(p, polar)))
            }
            SimpleTy::Function { arg, ret, eff } => {
                let effs = if polar {
                    self.collect_effects(*eff)
                } else {
                    BTreeSet::new()
                };
                UnionTy::Function(
                    Box::new(self.coalesce(arg, !polar)),
                    Box::new(self.coalesce(ret, polar)),
                    effs,
                )
            }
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
                let res = if polar {
                    if let Some(ov) = &self.vars[id.0].record_overlay {
                        let src_uty = self.coalesce(&SimpleTy::Var(ov.src), true);
                        let mut merged = match src_uty {
                            UnionTy::Record(fs) => fs,
                            _ => BTreeMap::new(),
                        };
                        for (k, v) in &ov.written {
                            merged.insert(k.clone(), self.coalesce(v, true));
                        }
                        UnionTy::Record(merged)
                    } else {
                        let mut coalesced_bounds: Vec<UnionTy> = self.vars[id.0]
                            .lower_bounds
                            .iter()
                            .map(|b| self.coalesce(b, true))
                            .collect();
                        let bipolar = self.pos_vars.contains(id) && self.neg_vars.contains(id);
                        if coalesced_bounds.is_empty() {
                            if bipolar {
                                UnionTy::Var(self.var_name(*id))
                            } else {
                                UnionTy::Bot
                            }
                        } else {
                            if bipolar {
                                coalesced_bounds.push(UnionTy::Var(self.var_name(*id)));
                            }
                            simplify_union(coalesced_bounds.into_iter())
                        }
                    }
                } else {
                    let mut coalesced_bounds: Vec<UnionTy> = self.vars[id.0]
                        .upper_bounds
                        .iter()
                        .map(|b| self.coalesce(b, false))
                        .collect();
                    let bipolar = self.pos_vars.contains(id) && self.neg_vars.contains(id);
                    if coalesced_bounds.is_empty() {
                        if bipolar {
                            UnionTy::Var(self.var_name(*id))
                        } else {
                            UnionTy::Top
                        }
                    } else {
                        if bipolar {
                            coalesced_bounds.push(UnionTy::Var(self.var_name(*id)));
                        }
                        simplify_inter(coalesced_bounds.into_iter())
                    }
                };
                self.in_progress.remove(&key);

                let out = if let Some(rec_name) = self.recursive.remove(&key) {
                    UnionTy::Rec(rec_name, Box::new(res))
                } else {
                    res
                };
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
