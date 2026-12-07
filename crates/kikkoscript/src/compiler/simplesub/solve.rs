use crate::{
    common::span::Span,
    compat::*,
    compiler::syntax::{Note, Syntax},
};

use super::{
    SimpleTy, TypePred, UnionChecker, UnionTy, VarId, MAX_BACKTRACK_DEPTH, MAX_CONSTRAIN_STEPS,
};

impl UnionChecker {
    /// Core algebraic subtyping solver: enforces `lhs <: rhs`.
    pub(super) fn constrain(
        &mut self,
        lhs: &SimpleTy,
        rhs: &SimpleTy,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.constrain_with_origin(lhs, rhs, span, None)
    }

    /// Enforces `lhs <: rhs`, propagating an optional provenance `origin` span
    /// showing where a concrete member entered a union so error diagnostics can
    /// highlight both the use site and the union origin.
    pub(super) fn constrain_with_origin(
        &mut self,
        lhs: &SimpleTy,
        rhs: &SimpleTy,
        span: &Span,
        origin: Option<&Span>,
    ) -> Result<(), Syntax> {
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
                    self.constrain_with_origin(b, r, span, origin)?;
                }
                Ok(())
            }
            // Set-theoretic intersection on RHS: `lhs` must satisfy EVERY bound.
            (l, SimpleTy::Inter(bounds)) => {
                for b in bounds {
                    self.constrain_with_origin(l, b, span, origin)?;
                }
                Ok(())
            }

            // Variable on LHS (check row-preserving `RecordOverlay` first).
            (SimpleTy::Var(v), r) => {
                if let Some(overlay) = self.vars[v.0].record_overlay.clone() {
                    match r {
                        SimpleTy::Record(req) => {
                            let mut forwarded = BTreeMap::new();
                            for (k, req_ty) in req {
                                if let Some(w_ty) = overlay.written.get(k) {
                                    self.constrain_with_origin(w_ty, req_ty, span, origin)?;
                                } else {
                                    forwarded.insert(k.clone(), req_ty.clone());
                                }
                            }
                            if !forwarded.is_empty() {
                                self.constrain_with_origin(
                                    &SimpleTy::Var(overlay.src),
                                    &SimpleTy::Record(forwarded),
                                    span,
                                    origin,
                                )?;
                            }
                            return Ok(());
                        }
                        SimpleTy::Var(v2) => {
                            let v2_lvl = self.vars[v2.0].level;
                            if self.vars[v.0].level <= v2_lvl {
                                if !self.vars[v2.0].lower_bounds.contains(lhs) {
                                    self.vars[v2.0].lower_bounds.push(lhs.clone());
                                }
                                let ubs = self.vars[v2.0].upper_bounds.clone();
                                for ub in &ubs {
                                    self.constrain_with_origin(lhs, ub, span, origin)?;
                                }
                                self.propagate_filters(*v2, lhs, span, origin)?;
                                return Ok(());
                            } else {
                                let extruded = self.extrude(lhs, true, v2_lvl);
                                return self.constrain_with_origin(&extruded, r, span, origin);
                            }
                        }
                        SimpleTy::Union(options) => {
                            if let Some(rec_opt) =
                                options.iter().find(|o| matches!(o, SimpleTy::Record(_)))
                            {
                                return self.constrain_with_origin(lhs, rec_opt, span, origin);
                            }
                            return Err(self.sub_err(lhs, r, span, origin));
                        }
                        _ => {
                            return Err(self.sub_err(lhs, r, span, origin));
                        }
                    }
                }

                let v_lvl = self.vars[v.0].level;
                if self.max_level(r) <= v_lvl {
                    if !self.vars[v.0].upper_bounds.contains(r) {
                        self.vars[v.0].upper_bounds.push(r.clone());
                    }
                    let lbs = self.vars[v.0].lower_bounds.clone();
                    let origins = self.vars[v.0].lower_origins.clone();
                    for lb in &lbs {
                        let eff_origin = origins.get(lb).or(origin);
                        self.constrain_with_origin(lb, r, span, eff_origin)?;
                    }
                    Ok(())
                } else {
                    let extruded = self.extrude(r, false, v_lvl);
                    self.constrain_with_origin(lhs, &extruded, span, origin)
                }
            }

            // Variable on RHS: record lower bound, provenance span, propagate to
            // upper bounds and any occurrence-typing / effect-discharge filters.
            (l, SimpleTy::Var(v)) => {
                let v_lvl = self.vars[v.0].level;
                if self.max_level(l) <= v_lvl {
                    let concrete_origin: Option<Span> = if !matches!(l, SimpleTy::Var(_)) {
                        Some(origin.cloned().unwrap_or_else(|| span.clone()))
                    } else {
                        origin.cloned()
                    };
                    if let Some(ref orig) = concrete_origin {
                        self.vars[v.0]
                            .lower_origins
                            .entry(l.clone())
                            .or_insert_with(|| orig.clone());
                    }
                    if !self.vars[v.0].lower_bounds.contains(l) {
                        self.vars[v.0].lower_bounds.push(l.clone());
                    }

                    let ubs = self.vars[v.0].upper_bounds.clone();
                    for ub in &ubs {
                        self.constrain_with_origin(l, ub, span, concrete_origin.as_ref())?;
                    }

                    // Fire any registered occurrence-typing / effect filters on `v`
                    self.propagate_filters(*v, l, span, concrete_origin.as_ref())?;
                    Ok(())
                } else {
                    let extruded = self.extrude(l, true, v_lvl);
                    self.constrain_with_origin(&extruded, rhs, span, origin)
                }
            }

            // Concrete LHS <: Union RHS: succeed if LHS matches at least one union member.
            (l, SimpleTy::Union(options)) => {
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
                        return self.constrain_with_origin(l, matched.unwrap(), span, origin);
                    }
                }
                if let SimpleTy::Named(name, _) = l {
                    let mut matched = None;
                    let mut count = 0;
                    for opt in options {
                        if matches!(opt, SimpleTy::Named(n, _) if n == name) {
                            matched = Some(opt);
                            count += 1;
                        }
                    }
                    if count == 1 {
                        return self.constrain_with_origin(l, matched.unwrap(), span, origin);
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
                        return self.constrain_with_origin(l, matched.unwrap(), span, origin);
                    }
                }
                if matches!(l, SimpleTy::Record(_) | SimpleTy::SkolemRecord(_, _)) {
                    let mut matched = None;
                    let mut count = 0;
                    for opt in options {
                        if matches!(opt, SimpleTy::Record(_)) {
                            matched = Some(opt);
                            count += 1;
                        }
                    }
                    if count == 1 {
                        return self.constrain_with_origin(l, matched.unwrap(), span, origin);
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
                    if self.constrain_with_origin(l, opt, span, origin).is_ok() {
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
                Err(self.sub_err(l, rhs, span, origin))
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
                    if self.constrain_with_origin(part, r, span, origin).is_ok() {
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
                Err(self.sub_err(lhs, r, span, origin))
            }

            // Structural Function subtyping (contravariant arg, covariant ret & effects).
            (
                SimpleTy::Function {
                    arg: a1,
                    ret: r1,
                    eff: e1,
                },
                SimpleTy::Function {
                    arg: a2,
                    ret: r2,
                    eff: e2,
                },
            ) => {
                self.constrain(a2, a1, span)?;
                self.constrain_with_origin(r1, r2, span, origin)?;
                self.constrain(&SimpleTy::Var(*e1), &SimpleTy::Var(*e2), span)
            }

            // Effect handle passed as first-class function (`map (Ask, xs)`).
            (
                SimpleTy::EffectHandle {
                    name,
                    arg: a1,
                    ret: r1,
                },
                SimpleTy::Function {
                    arg: a2,
                    ret: r2,
                    eff: e2,
                },
            ) => {
                self.constrain(a2, a1, span)?;
                self.constrain_with_origin(r1, r2, span, origin)?;
                self.constrain(&SimpleTy::EffectTag(name.clone()), &SimpleTy::Var(*e2), span)
            }

            // Bare nominal label passed as a constructor function (`map (Some, xs)`).
            (
                SimpleTy::Label(tag, inner),
                SimpleTy::Function {
                    arg: fa, ret: fr, ..
                },
            ) if matches!(inner.as_ref(), SimpleTy::Unit) => {
                let constructed = SimpleTy::Label(tag.clone(), fa.clone());
                self.constrain_with_origin(&constructed, fr, span, origin)
            }

            // Structural Record subtyping (width & depth): every field required
            // by `r2` must exist in `r1` with `t1 <: t2`.
            (SimpleTy::Record(r1), SimpleTy::Record(r2)) => {
                for (k, t2) in r2 {
                    match r1.get(k) {
                        Some(t1) => self.constrain_with_origin(t1, t2, span, origin)?,
                        None => {
                            let mut err = Syntax::error(
                                &format!(
                                    "Record `{}` is missing required field `{}`",
                                    self.render_ty(lhs, true),
                                    k
                                ),
                                span,
                            );
                            if let Some(orig) = origin {
                                if orig != span {
                                    err = err.add_note(Note::new_with_hint(
                                        &format!(
                                            "record `{}` originated here",
                                            self.render_ty(lhs, true)
                                        ),
                                        orig,
                                    ));
                                }
                            }
                            return Err(err);
                        }
                    }
                }
                Ok(())
            }

            // Rigid abstract `Record` skolem (from `extend Record with Proto`):
            // satisfies `{}` (`record-keys`, `record-has`, `record-to-map`) ONLY,
            // rejecting assumptions about specific field names.
            (SimpleTy::SkolemRecord(_, name), SimpleTy::Record(req)) => {
                if req.is_empty() {
                    Ok(())
                } else {
                    let names: Vec<&str> = req.keys().map(String::as_str).collect();
                    Err(Syntax::error(
                        &format!(
                            "Cannot assume field(s) `{}` exist on abstract `{}`",
                            names.join(", "),
                            name
                        ),
                        span,
                    ))
                }
            }
            (SimpleTy::SkolemRecord(id1, _), SimpleTy::SkolemRecord(id2, _)) if id1 == id2 => {
                Ok(())
            }
            (SimpleTy::Skolem(id1, _), SimpleTy::Skolem(id2, _)) if id1 == id2 => Ok(()),

            // Covariant immutable collections, tuples, nominal labels, and ADTs.
            (SimpleTy::List(a), SimpleTy::List(b)) | (SimpleTy::Set(a), SimpleTy::Set(b)) => {
                self.constrain_with_origin(a, b, span, origin)
            }
            (SimpleTy::Map(k1, v1), SimpleTy::Map(k2, v2)) => {
                self.constrain_with_origin(k1, k2, span, origin)?;
                self.constrain_with_origin(v1, v2, span, origin)
            }
            (SimpleTy::Tuple(xs), SimpleTy::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.constrain_with_origin(x, y, span, origin)?;
                }
                Ok(())
            }
            (SimpleTy::Label(n1, p1), SimpleTy::Label(n2, p2)) if n1 == n2 => {
                self.constrain_with_origin(p1, p2, span, origin)
            }
            (SimpleTy::Named(n1, a1), SimpleTy::Named(n2, a2))
                if n1 == n2 && a1.len() == a2.len() =>
            {
                let variances = match self.type_defs.get(n1) {
                    Some(super::TypeDef::Adt(adt)) => Some(adt.variances.clone()),
                    _ => None,
                };
                for (idx, (x, y)) in a1.iter().zip(a2.iter()).enumerate() {
                    let v = variances
                        .as_ref()
                        .and_then(|vs| vs.get(idx).copied())
                        .unwrap_or(super::Variance::Covariant);
                    match v {
                        super::Variance::Bivariant => {}
                        super::Variance::Covariant => {
                            self.constrain_with_origin(x, y, span, origin)?;
                        }
                        super::Variance::Contravariant => {
                            self.constrain_with_origin(y, x, span, origin)?;
                        }
                        super::Variance::Invariant => {
                            self.constrain_with_origin(x, y, span, origin)?;
                            self.constrain_with_origin(y, x, span, origin)?;
                        }
                    }
                }
                Ok(())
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
                self.constrain_with_origin(r1, r2, span, origin)
            }
            (SimpleTy::ProtocolHandle(id1, _), SimpleTy::ProtocolHandle(id2, _)) if id1 == id2 => {
                Ok(())
            }
            (SimpleTy::EffectTag(a), SimpleTy::EffectTag(b)) if a == b => Ok(()),

            _ => Err(self.sub_err(lhs, rhs, span, origin)),
        }
    }

    /// Registers an occurrence-typing inclusion filter (`pred`) forwarding
    /// matching lower bounds from `src` into `dst`.
    pub(super) fn add_include_filter(
        &mut self,
        src: VarId,
        pred: TypePred,
        dst: VarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        let entry = (pred, dst, span.clone());
        if !self.vars[src.0].include_filters.contains(&entry) {
            self.vars[src.0].include_filters.push(entry);
        }
        let lbs = self.vars[src.0].lower_bounds.clone();
        let origins = self.vars[src.0].lower_origins.clone();
        for lb in &lbs {
            let orig = origins.get(lb);
            self.apply_include_filter(pred, dst, lb, span, orig)?;
        }
        Ok(())
    }

    /// Registers an occurrence-typing exclusion filter (`!pred`) forwarding
    /// non-matching lower bounds from `src` into `dst`.
    pub(super) fn add_exclude_filter(
        &mut self,
        src: VarId,
        pred: TypePred,
        dst: VarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        let entry = (pred, dst, span.clone());
        if !self.vars[src.0].exclude_filters.contains(&entry) {
            self.vars[src.0].exclude_filters.push(entry);
        }
        let lbs = self.vars[src.0].lower_bounds.clone();
        let origins = self.vars[src.0].lower_origins.clone();
        for lb in &lbs {
            let orig = origins.get(lb);
            self.apply_exclude_filter(pred, dst, lb, span, orig)?;
        }
        Ok(())
    }

    /// Registers an effect-discharge filter forwarding every `EffectTag(name)`
    /// in `src` NOT present in `excluded` into `dst`.
    pub(super) fn add_effect_filter(
        &mut self,
        src: VarId,
        excluded: BTreeSet<String>,
        dst: VarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        let entry = (excluded.clone(), dst, span.clone());
        if !self.vars[src.0].effect_filters.contains(&entry) {
            self.vars[src.0].effect_filters.push(entry);
        }
        let lbs = self.vars[src.0].lower_bounds.clone();
        for lb in &lbs {
            self.apply_effect_filter(&excluded, dst, lb, span)?;
        }
        Ok(())
    }

    fn propagate_filters(
        &mut self,
        v: VarId,
        l: &SimpleTy,
        span: &Span,
        origin: Option<&Span>,
    ) -> Result<(), Syntax> {
        let inc = self.vars[v.0].include_filters.clone();
        for (pred, dst, fspan) in inc {
            self.apply_include_filter(pred, dst, l, &fspan, origin)?;
        }
        let exc = self.vars[v.0].exclude_filters.clone();
        for (pred, dst, fspan) in exc {
            self.apply_exclude_filter(pred, dst, l, &fspan, origin)?;
        }
        let eff = self.vars[v.0].effect_filters.clone();
        for (excluded, dst, fspan) in eff {
            self.apply_effect_filter(&excluded, dst, l, &fspan)?;
        }
        let _ = span;
        Ok(())
    }

    fn apply_include_filter(
        &mut self,
        pred: TypePred,
        dst: VarId,
        l: &SimpleTy,
        span: &Span,
        origin: Option<&Span>,
    ) -> Result<(), Syntax> {
        match l {
            SimpleTy::Var(other) if self.vars[other.0].record_overlay.is_none() => {
                self.add_include_filter(*other, pred, dst, span)
            }
            SimpleTy::Union(items) => {
                for item in items {
                    self.apply_include_filter(pred, dst, item, span, origin)?;
                }
                Ok(())
            }
            concrete => {
                if self.matches_pred(concrete, pred) {
                    self.constrain_with_origin(concrete, &SimpleTy::Var(dst), span, origin)
                } else {
                    Ok(())
                }
            }
        }
    }

    fn apply_exclude_filter(
        &mut self,
        pred: TypePred,
        dst: VarId,
        l: &SimpleTy,
        span: &Span,
        origin: Option<&Span>,
    ) -> Result<(), Syntax> {
        match l {
            SimpleTy::Var(other) if self.vars[other.0].record_overlay.is_none() => {
                self.add_exclude_filter(*other, pred, dst, span)
            }
            SimpleTy::Union(items) => {
                for item in items {
                    self.apply_exclude_filter(pred, dst, item, span, origin)?;
                }
                Ok(())
            }
            concrete => {
                if !self.matches_pred(concrete, pred) {
                    self.constrain_with_origin(concrete, &SimpleTy::Var(dst), span, origin)
                } else {
                    Ok(())
                }
            }
        }
    }

    fn apply_effect_filter(
        &mut self,
        excluded: &BTreeSet<String>,
        dst: VarId,
        l: &SimpleTy,
        span: &Span,
    ) -> Result<(), Syntax> {
        match l {
            SimpleTy::Var(other) => self.add_effect_filter(*other, excluded.clone(), dst, span),
            SimpleTy::EffectTag(name) => {
                if !excluded.contains(name) {
                    self.constrain(l, &SimpleTy::Var(dst), span)
                } else {
                    Ok(())
                }
            }
            _ => Ok(()),
        }
    }

    pub(super) fn matches_pred(&self, ty: &SimpleTy, pred: TypePred) -> bool {
        match (ty, pred) {
            (SimpleTy::Unit, TypePred::Unit)
            | (SimpleTy::Int, TypePred::Int)
            | (SimpleTy::Float, TypePred::Float)
            | (SimpleTy::Rat, TypePred::Rat)
            | (SimpleTy::Bool, TypePred::Bool)
            | (SimpleTy::String, TypePred::String)
            | (SimpleTy::List(_), TypePred::List)
            | (SimpleTy::Record(_), TypePred::Record)
            | (SimpleTy::SkolemRecord(_, _), TypePred::Record)
            | (SimpleTy::Map(_, _), TypePred::Map)
            | (SimpleTy::Set(_), TypePred::Set) => true,
            (SimpleTy::Var(id), TypePred::Record) => self.vars[id.0].record_overlay.is_some(),
            _ => false,
        }
    }

    /// Formats a human-friendly type error diagnostic (eliminating internal
    /// `Never -> Any` polar leaks) and attaches a secondary provenance note
    /// pointing to where a conflicting union member originated.
    pub(super) fn sub_err(
        &self,
        lhs: &SimpleTy,
        rhs: &SimpleTy,
        span: &Span,
        origin: Option<&Span>,
    ) -> Syntax {
        let lhs_raw = self.render_ty(lhs, true);
        let lhs_rendered = format_friendly_actual(&lhs_raw);
        let reason = match rhs {
            SimpleTy::Function { .. } => {
                format!("Type mismatch: expected a function, found `{}`", lhs_rendered)
            }
            SimpleTy::Union(opts) if is_numeric_union(opts) => {
                format!(
                    "Type `{}` does not support numeric operations (expected `Int`, `Float`, or `Rat`)",
                    lhs_rendered
                )
            }
            SimpleTy::Union(opts) if is_addable_union(opts) => {
                format!(
                    "Type `{}` does not support `+` (expected `Int`, `Float`, `Rat`, `String`, `Bytes`, or `[a]`)",
                    lhs_rendered
                )
            }
            SimpleTy::Record(req) if !req.is_empty() => {
                let keys: Vec<&str> = req.keys().map(String::as_str).collect();
                format!(
                    "Type mismatch: expected a record with field(s) `{}`, found `{}`",
                    keys.join(", "),
                    lhs_rendered
                )
            }
            _ => {
                let rhs_rendered = self.render_ty(rhs, false);
                let rhs_text = format_friendly_expected(&rhs_rendered);
                format!(
                    "Type mismatch: expected `{}`, found `{}`",
                    rhs_text, lhs_rendered
                )
            }
        };

        let mut err = Syntax::error(&reason, span);
        if let Some(orig) = origin {
            if orig != span {
                err = err.add_note(Note::new_with_hint(
                    &format!("`{}` originated here", lhs_rendered),
                    orig,
                ));
            }
        }
        err
    }
}

fn is_numeric_union(opts: &[SimpleTy]) -> bool {
    opts.len() == 3
        && opts.contains(&SimpleTy::Int)
        && opts.contains(&SimpleTy::Float)
        && opts.contains(&SimpleTy::Rat)
}

fn is_addable_union(opts: &[SimpleTy]) -> bool {
    opts.len() == 6
        && opts.contains(&SimpleTy::Int)
        && opts.contains(&SimpleTy::Float)
        && opts.contains(&SimpleTy::Rat)
        && opts.contains(&SimpleTy::String)
        && opts.contains(&SimpleTy::Bytes)
        && opts.iter().any(|o| matches!(o, SimpleTy::List(_)))
}

/// Replaces unconstrained polar `Never` inside actual types in error messages
/// with `_` so diagnostics read cleanly (e.g. `Task-State Int _` instead of
/// `Task-Failed Never`).
fn format_friendly_actual(ty: &UnionTy) -> String {
    match ty {
        UnionTy::Bot => "_".to_string(),
        UnionTy::List(e) => format!("[{}]", format_friendly_actual(e)),
        UnionTy::Set(e) => format!("Set {}", format_friendly_actual(e)),
        UnionTy::Map(k, v) => format!(
            "Map {} {}",
            format_friendly_actual(k),
            format_friendly_actual(v)
        ),
        UnionTy::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(format_friendly_actual).collect();
            format!("({})", parts.join(", "))
        }
        UnionTy::Record(fs) => {
            if fs.is_empty() {
                "{}".to_string()
            } else {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, format_friendly_actual(v)))
                    .collect();
                format!("{{ {} }}", parts.join(", "))
            }
        }
        UnionTy::Named(n, args) => {
            if args.is_empty() {
                n.clone()
            } else {
                let parts: Vec<String> = args.iter().map(format_friendly_actual).collect();
                format!("{} {}", n, parts.join(" "))
            }
        }
        UnionTy::Label(n, p) => {
            if matches!(p.as_ref(), UnionTy::Unit) {
                n.clone()
            } else {
                format!("{} {}", n, format_friendly_actual(p))
            }
        }
        UnionTy::Function(a, r, effs) => {
            let base = format!(
                "{} -> {}",
                format_friendly_expected(a),
                format_friendly_actual(r)
            );
            if effs.is_empty() {
                base
            } else {
                let names: Vec<&str> = effs.iter().map(String::as_str).collect();
                format!("{} / <{}>", base, names.join(", "))
            }
        }
        UnionTy::Union(items) => {
            let parts: Vec<String> = items.iter().map(format_friendly_actual).collect();
            parts.join(" | ")
        }
        other => other.to_string(),
    }
}

/// Replaces unconstrained polar `Never` / `Any` placeholders inside expected
/// types so user diagnostics read like `(a -> b)` instead of `Never -> Any`.
fn format_friendly_expected(ty: &UnionTy) -> String {
    match ty {
        UnionTy::Function(arg, ret, effs) => {
            let a = match arg.as_ref() {
                UnionTy::Bot => "a".to_string(),
                other => format_friendly_expected(other),
            };
            let r = match ret.as_ref() {
                UnionTy::Top => "b".to_string(),
                other => format_friendly_expected(other),
            };
            if effs.is_empty() {
                format!("{} -> {}", a, r)
            } else {
                let names: Vec<&str> = effs.iter().map(String::as_str).collect();
                format!("{} -> {} / <{}>", a, r, names.join(", "))
            }
        }
        UnionTy::List(e) => match e.as_ref() {
            UnionTy::Top => "[a]".to_string(),
            other => format!("[{}]", format_friendly_expected(other)),
        },
        UnionTy::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(format_friendly_expected).collect();
            format!("({})", parts.join(", "))
        }
        other => other.to_string(),
    }
}
