use crate::{
    common::{
        Lit,
        Span, Spanned,
        EffectRow, FieldRow, RowVarId, Scheme, SingletonTy, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        exhaust::{self, ArmGuardKind},
        interface::PortableTypeExpr,
        syntax::{Note, Syntax},
        unify::{DeclScopeMark, TyVarState, TypeDef, Unifier, MAX_UNIFY_STEPS},
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, MatchArm, Pattern, UnaryOp, SST},
    },
};

use super::{
    subtype::{ExactLitRef, PortableRepArg, RepWalkCtx, REP_WALK_BUDGET, REP_WALK_MAX_DEPTH},
    AtomicGuard, TypePred,
};

/// Compact per-arm guard coverage tag storing DAG-shared union members
/// so multi-hundred-arm union matches never flatten boxed `Ty::Var`
/// DAG subtrees per arm while still tracking members split when an
/// initially-unbound `Ty::Var` links to a `Ty::Union` mid-match.
enum LocalGuardKind {
    Normal,
    PureTypeGuard(Vec<Ty>),
    PartialTypeGuard(Vec<Ty>),
}

/// Heap-boxed lexical/effect/env state held across a recursive `if` or `match`
/// branch evaluation so recursive frames in `hybrid/narrow.rs` keep minimal
/// debug-stack footprints.
struct BranchScopeFrame {
    saved_env: Vec<(UniqueSymbol, Option<Scheme>)>,
    prev_inter_input: Option<Option<Ty>>,
    prev_catchall_span: Option<Option<Span>>,
    decl_mark: DeclScopeMark,
}

struct IfBranchPlan {
    kind: IfPlanKind,
    then_out: Option<Option<Ty>>,
    else_out: Option<Option<Ty>>,
}

enum IfPlanKind {
    Plain,
    NarrowedInter {
        sym: UniqueSymbol,
        orig_scheme: Box<Scheme>,
        then_ty: Option<Ty>,
        else_ty: Option<Ty>,
    },
    PredRegular {
        then_guards: Vec<(AtomicGuard, Span)>,
        else_guard: Option<(AtomicGuard, Span)>,
    },
}

struct UnionMatchState {
    initial_members: Vec<Ty>,
    remaining: Vec<Ty>,
    result_ty: Option<Ty>,
    guard_kinds: Vec<LocalGuardKind>,
    covered_arm_indices: Vec<usize>,
}

struct UnionArmExec {
    scope: BranchScopeFrame,
    post: UnionArmPost,
}

enum UnionArmPost {
    TypeGuard {
        is_pure_type_guard: bool,
        def_covered: Vec<Ty>,
        cur_matched: Vec<Ty>,
    },
    Catchall,
    Structural {
        matched_opaque_named: Option<Vec<Ty>>,
    },
}

struct SetMatchState {
    remaining: Ty,
    /// Lazily boxed `Ty::Var` handle to `remaining` so repeated arms sharing
    /// the same `remaining` avoid redundant deep clones.
    remaining_boxed: Option<Ty>,
    result_ty: Option<Ty>,
    inter_inferred_outputs: Vec<Ty>,
    covered_structural: Vec<usize>,
    in_inter: bool,
}

impl SetMatchState {
    #[inline]
    fn set_remaining(&mut self, next: Ty) {
        self.remaining = next;
        self.remaining_boxed = None;
    }
}

struct SetArmExec {
    scope: BranchScopeFrame,
    post: SetArmPost,
}

enum SetArmTarget {
    /// Target is `&st.remaining` itself without cloning.
    Whole,
    /// Target is member `idx` of `Ty::Union(ms)` in `st.remaining` without cloning.
    UnionMember(usize),
    /// Synthesized target type produced from multiple matching union members.
    Synthesized(Ty),
}

enum SetArmPost {
    None,
    PredElse(AtomicGuard),
    EqLit(Ty, bool),
    Catchall,
    ExactLit(Ty),
    Tuple(Ty, Ty),
    Structural {
        target: SetArmTarget,
        matched_indices: Option<Vec<usize>>,
    },
}

fn unwrap_exhaust_pat_wrappers(mut pat: &Pattern<UniqueSymbol>) -> &Pattern<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => pat = &inner.item,
            other => return other,
        }
    }
}

/// Pushes all non-wildcard, non-symbol leaf patterns reachable from `pat`
/// through `Typed`, `As`, and `Or` wrappers into `out` without duplicating
/// surrounding rows or blowing the call stack.
fn push_exhaust_active_pats<'p>(
    pat: &'p Pattern<UniqueSymbol>,
    out: &mut Vec<&'p Pattern<UniqueSymbol>>,
) {
    let mut stack = vec![pat];
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 4096 {
            break;
        }
        match unwrap_exhaust_pat_wrappers(cur) {
            Pattern::Wildcard | Pattern::Symbol(_) => {}
            Pattern::Or(alts) => {
                for alt in alts.iter().rev() {
                    stack.push(&alt.item);
                }
            }
            leaf => out.push(leaf),
        }
    }
}

pub(super) const NEG_CONTAINER_MAX_DEPTH: usize = 16;
pub(super) const NEG_CONTAINER_STEP_LIMIT: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum NegContainerRelation {
    /// The negated type excludes no values of the container kind (e.g. `not Int`
    /// vs `List`), so narrowing to the container's top type is sound.
    Disjoint,
    /// The negated type excludes a proper or unknown subset of the container
    /// kind (e.g. `not List[Int]` vs `List`, `not { a :: Int }` vs `Record`,
    /// `not { .. }` with a flexible row variable vs `Record`), so narrowing
    /// must preserve the existing type without widening it away.
    Partial,
    /// The negated type excludes every value of the container kind (e.g.
    /// `not List[not Never]` vs `List`, or a dynamic-record-row negation vs
    /// `Record`), so the positive container branch is uninhabited (`Ty::Never`).
    Full,
}

impl Unifier {
    pub(in crate::compiler::unify) fn peel_double_neg<'a>(&'a self, mut ty: &'a Ty) -> &'a Ty {
        loop {
            let cur = self.prune_ty_ref(ty);
            if let Ty::Neg(inner) = cur {
                if let Ty::Neg(pos) = self.prune_ty_ref(inner) {
                    ty = pos;
                    continue;
                }
            }
            return cur;
        }
    }

    pub(super) fn classify_negated_member_for_container(
        &self,
        inner: &Ty,
        pred: TypePred,
        depth: usize,
        steps: &mut usize,
    ) -> NegContainerRelation {
        if depth > NEG_CONTAINER_MAX_DEPTH || *steps == 0 {
            return NegContainerRelation::Partial;
        }
        *steps -= 1;
        match self.prune_ty_ref(inner) {
            Ty::Never => NegContainerRelation::Disjoint,
            Ty::Union(ms) => {
                let mut res = NegContainerRelation::Disjoint;
                for m in ms {
                    if *steps == 0 {
                        return NegContainerRelation::Partial;
                    }
                    match self.classify_negated_member_for_container(m, pred, depth + 1, steps) {
                        NegContainerRelation::Full => return NegContainerRelation::Full,
                        NegContainerRelation::Partial => res = NegContainerRelation::Partial,
                        NegContainerRelation::Disjoint => {}
                    }
                }
                res
            }
            Ty::Intersection(ms) => {
                if ms.is_empty() {
                    return NegContainerRelation::Partial;
                }
                let mut all_full = true;
                for m in ms {
                    if *steps == 0 {
                        return NegContainerRelation::Partial;
                    }
                    match self.classify_negated_member_for_container(m, pred, depth + 1, steps) {
                        NegContainerRelation::Disjoint => return NegContainerRelation::Disjoint,
                        NegContainerRelation::Partial => all_full = false,
                        NegContainerRelation::Full => {}
                    }
                }
                if all_full {
                    NegContainerRelation::Full
                } else {
                    NegContainerRelation::Partial
                }
            }
            Ty::Neg(inner2) => {
                if matches!(self.prune_ty_ref(inner2), Ty::Never) {
                    NegContainerRelation::Full
                } else {
                    NegContainerRelation::Partial
                }
            }
            Ty::List(elem) => {
                if pred != TypePred::List {
                    NegContainerRelation::Disjoint
                } else if self.is_top_ty(elem) {
                    NegContainerRelation::Full
                } else {
                    NegContainerRelation::Partial
                }
            }
            Ty::Set(elem) => {
                if pred != TypePred::Set {
                    NegContainerRelation::Disjoint
                } else if self.is_top_ty(elem) {
                    NegContainerRelation::Full
                } else {
                    NegContainerRelation::Partial
                }
            }
            Ty::Map(k, v) => {
                if pred != TypePred::Map {
                    NegContainerRelation::Disjoint
                } else if self.is_top_ty(k) && self.is_top_ty(v) {
                    NegContainerRelation::Full
                } else {
                    NegContainerRelation::Partial
                }
            }
            Ty::Record(row) => {
                if pred != TypePred::Record {
                    NegContainerRelation::Disjoint
                } else {
                    let (fields, tail) = self.flatten_field_row(row);
                    // Only a dynamic top record row covers every runtime record.
                    // A flexible `RowVarState::UnboundField` can still specialize
                    // to a narrower record shape, so negating it is `Partial`.
                    let covers_all = fields.is_empty()
                        && tail.is_some_and(|rv| self.effects.dynamic_record_rows.contains(&rv));
                    if covers_all {
                        NegContainerRelation::Full
                    } else {
                        NegContainerRelation::Partial
                    }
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
            | Ty::Singleton(_)
            | Ty::Tuple(_)
            | Ty::Variant(_)
            | Ty::EffectHandle { .. } => NegContainerRelation::Disjoint,
            Ty::Function { .. } => {
                if pred == TypePred::Set {
                    NegContainerRelation::Partial
                } else {
                    NegContainerRelation::Disjoint
                }
            }
            Ty::Named(n, _) => match self.lookup_canonical_type_def(n) {
                Some(TypeDef::Record(_)) => {
                    if pred == TypePred::Record {
                        NegContainerRelation::Partial
                    } else {
                        NegContainerRelation::Disjoint
                    }
                }
                Some(TypeDef::Adt(_)) => NegContainerRelation::Disjoint,
                Some(TypeDef::Alias { .. } | TypeDef::Contract { .. }) => {
                    NegContainerRelation::Partial
                }
                None => {
                    let base_name = crate::common::nominal_display_name(n);
                    if matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                    ) {
                        NegContainerRelation::Disjoint
                    } else {
                        NegContainerRelation::Partial
                    }
                }
            },
            Ty::Var(id) => {
                if self.record_constraint_of(*id).is_some() {
                    if pred != TypePred::Record {
                        return NegContainerRelation::Disjoint;
                    }
                    // An unbound type variable with a `RecordConstraint` can
                    // instantiate to a specific record type rather than all
                    // records, so its negation never excludes every record.
                    return NegContainerRelation::Partial;
                }
                match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Unbound {
                        kind: VarKind::Numeric | VarKind::Fractional,
                        ..
                    }) => NegContainerRelation::Disjoint,
                    Some(TyVarState::Unbound {
                        kind: VarKind::Seq, ..
                    }) => {
                        if pred == TypePred::List {
                            NegContainerRelation::Partial
                        } else {
                            NegContainerRelation::Disjoint
                        }
                    }
                    _ => NegContainerRelation::Partial,
                }
            }
            Ty::Skolem(_, _) | _ => NegContainerRelation::Partial,
        }
    }

    fn classify_pure_neg_for_container(
        &self,
        ty: &Ty,
        pred: TypePred,
        depth: usize,
        steps: &mut usize,
    ) -> NegContainerRelation {
        if depth > NEG_CONTAINER_MAX_DEPTH || *steps == 0 {
            return NegContainerRelation::Partial;
        }
        *steps -= 1;
        match self.peel_double_neg(ty) {
            Ty::Neg(inner) => {
                self.classify_negated_member_for_container(inner, pred, depth + 1, steps)
            }
            Ty::Intersection(parts) => {
                if parts.is_empty() {
                    return NegContainerRelation::Partial;
                }
                let mut res = NegContainerRelation::Disjoint;
                for p in parts {
                    if *steps == 0 {
                        return NegContainerRelation::Partial;
                    }
                    match self.classify_pure_neg_for_container(p, pred, depth + 1, steps) {
                        NegContainerRelation::Full => return NegContainerRelation::Full,
                        NegContainerRelation::Partial => res = NegContainerRelation::Partial,
                        NegContainerRelation::Disjoint => {}
                    }
                }
                res
            }
            _ => NegContainerRelation::Partial,
        }
    }

    fn is_pure_negation_ty(&self, ty: &Ty, depth: usize, steps: &mut usize) -> bool {
        if depth > NEG_CONTAINER_MAX_DEPTH || *steps == 0 {
            return false;
        }
        *steps -= 1;
        match self.peel_double_neg(ty) {
            Ty::Neg(_) => true,
            Ty::Intersection(parts) => {
                if parts.is_empty() {
                    return false;
                }
                for p in parts {
                    if *steps == 0 || !self.is_pure_negation_ty(p, depth + 1, steps) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Narrows `ty` by runtime predicate `pred` (or its negation when `negated`
    /// is `true`), allowing positive container predicates (`List`, `Set`, `Map`,
    /// `Record`) to narrow pure negations (or intersections of pure negations)
    /// when all negated members are disjoint from `pred`'s container kind,
    /// returning `Ty::Never` when any negated member covers the full container
    /// kind, and preserving `ty` unchanged on partial container negations or
    /// double-negated positive types.
    fn narrow_ty_by_pred(&mut self, ty: &Ty, pred: TypePred, negated: bool) -> Ty {
        let pruned = self.peel_double_neg(ty).clone();
        let mut pure_steps = NEG_CONTAINER_STEP_LIMIT;
        if !negated
            && matches!(
                pred,
                TypePred::List | TypePred::Set | TypePred::Map | TypePred::Record
            )
            && self.is_pure_negation_ty(&pruned, 0, &mut pure_steps)
        {
            let mut classify_steps = NEG_CONTAINER_STEP_LIMIT;
            match self.classify_pure_neg_for_container(&pruned, pred, 0, &mut classify_steps) {
                NegContainerRelation::Full => return Ty::Never,
                NegContainerRelation::Partial => return pruned,
                NegContainerRelation::Disjoint => match pred {
                    TypePred::List => return Ty::List(Box::new(Ty::Neg(Box::new(Ty::Never)))),
                    TypePred::Set => return Ty::Set(Box::new(Ty::Neg(Box::new(Ty::Never)))),
                    TypePred::Map => {
                        return Ty::Map(
                            Box::new(Ty::Neg(Box::new(Ty::Never))),
                            Box::new(Ty::Neg(Box::new(Ty::Never))),
                        )
                    }
                    TypePred::Record => return Ty::Record(self.fresh_dynamic_record_row()),
                    _ => unreachable!(),
                },
            }
        }
        self.narrow_set_by_pred(&pruned, pred, negated)
    }

    /// Applies an atomic guard `(sym, pred, negated)` to `self.scopes.env`, validating
    /// against dead/impossible union predicates and skipping mutable symbols
    /// soundly. Returns `Some((sym, saved_scheme))` if `self.scopes.env` was narrowed.
    fn apply_atomic_guard(
        &mut self,
        guard: AtomicGuard,
        guard_span: &Span,
    ) -> Result<Option<(UniqueSymbol, Scheme)>, Syntax> {
        let Some(orig_scheme) = self.scopes.env.get(&guard.sym).cloned() else {
            return Ok(None);
        };
        let pruned = self.peel_double_neg(&orig_scheme.ty).clone();
        if matches!(&pruned, Ty::Neg(_) | Ty::Intersection(_)) {
            if self.scopes.mutable_symbols.contains(&guard.sym) {
                return Ok(None);
            }
            let narrowed = self.narrow_ty_by_pred(&pruned, guard.pred, guard.negated);
            if matches!(narrowed, Ty::Never) || narrowed == pruned {
                return Ok(None);
            }
            let boxed_target = self.box_mono_ty(narrowed);
            self.scopes
                .env
                .insert(guard.sym, Scheme::mono(boxed_target));
            return Ok(Some((guard.sym, orig_scheme)));
        }
        let Ty::Union(members) = pruned else {
            return Ok(None);
        };
        let (matched, rest) = self.partition_union_by_pred(&members, guard.pred);
        if matched.is_empty() {
            let var_name = self
                .scopes
                .symbol_names
                .get(&guard.sym)
                .cloned()
                .unwrap_or_else(|| "value".to_string());
            return Err(Syntax::error(
                &format!(
                    "Impossible type guard: `{}` has union type `{}`, which contains no `{}` member",
                    var_name,
                    self.resolve_ty(&Ty::Union(members)),
                    guard.pred.label()
                ),
                guard_span,
            ));
        }

        // Soundness: never narrow `mut` bindings because an intervening closure
        // or assignment inside the branch can swap the value to another union arm.
        if self.scopes.mutable_symbols.contains(&guard.sym) {
            return Ok(None);
        }

        let target_members = if guard.negated { rest } else { matched };
        if target_members.is_empty() {
            return Ok(None);
        }
        let boxed_target = self.box_mono_ty(Ty::union(target_members));
        self.scopes.env
            .insert(guard.sym, Scheme::mono(boxed_target));
        Ok(Some((guard.sym, orig_scheme)))
    }

    /// Extracts an equality/inequality singleton guard (`x == <lit>`, `x != <lit>`,
    /// `<lit> == x`, or `not (x == <lit>)`) for flow-sensitive narrowing in `if` and `match`.
    fn extract_eq_literal_guard(&self, cond: &Spanned<SST>) -> Option<(UniqueSymbol, Ty, bool)> {
        match &cond.item {
            SST::Base(Base::BinOp(op @ (BinOp::Equal | BinOp::NotEqual), left, right)) => {
                let negated = matches!(op, BinOp::NotEqual);
                let candidate = if let (SST::Base(Base::Symbol(sym)), Some(lit_ty)) =
                    (&left.item, sst_singleton_ty(&right.item))
                {
                    Some((*sym, lit_ty, negated))
                } else if let (Some(lit_ty), SST::Base(Base::Symbol(sym))) =
                    (sst_singleton_ty(&left.item), &right.item)
                {
                    Some((*sym, lit_ty, negated))
                } else {
                    None
                };
                let (sym, lit_ty, negated) = candidate?;
                if !self.is_canonical_eq_literal_ty(&lit_ty) {
                    return None;
                }
                if let Some(dict) = self.traits.trait_plan.eq_sites.get(&cond.span.key()) {
                    if !matches!(
                        self.traits.trait_plan.resolve_dict(dict),
                        super::super::DictExpr::CanonicalEq
                    ) {
                        return None;
                    }
                }
                Some((sym, lit_ty, negated))
            }
            SST::Base(Base::Call(fun, arg))
                if matches!(&fun.item, SST::Base(Base::Symbol(fn_sym)) if self.scopes.prelude_not_sym == Some(*fn_sym)) =>
            {
                let (sym, lit_ty, negated) = self.extract_eq_literal_guard(arg)?;
                Some((sym, lit_ty, !negated))
            }
            SST::Base(Base::If(inner, then_b, else_b))
                if is_bool_lit(&then_b.item, false) && is_bool_lit(&else_b.item, true) =>
            {
                let (sym, lit_ty, negated) = self.extract_eq_literal_guard(inner)?;
                Some((sym, lit_ty, !negated))
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.extract_eq_literal_guard(&stmts[0])
            }
            _ => None,
        }
    }

    fn collect_conjunctive_eq_guards(
        &self,
        cond: &Spanned<SST>,
        out: &mut Vec<(UniqueSymbol, Ty, bool)>,
    ) {
        if let Some(eq_g) = self.extract_eq_literal_guard(cond) {
            out.push(eq_g);
            return;
        }
        match &cond.item {
            SST::Base(Base::If(c1, c2, else_b)) if is_bool_lit(&else_b.item, false) => {
                self.collect_conjunctive_eq_guards(c1, out);
                self.collect_conjunctive_eq_guards(c2, out);
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.collect_conjunctive_eq_guards(&stmts[0], out);
            }
            _ => {}
        }
    }

    /// Applies flow-sensitive occurrence narrowing from a `match` / `handle`
    /// guard (`| Some v if is-keyword v -> ...`, `| Ok s if is-string s and s == "ok" -> ...`)
    /// to any immutable union-typed variables in `self.scopes.env`, returning saved
    /// entries to restore after checking the arm body.
    pub(in crate::compiler::unify) fn apply_guard_narrowing_for_arm(
        &mut self,
        guard: &Spanned<SST>,
    ) -> Result<Vec<(UniqueSymbol, Scheme)>, Syntax> {
        let mut saved = Vec::new();
        if let Some(narrowing) = self.extract_guard_narrowing(guard) {
            for (g, g_span) in &narrowing.then_guards {
                match self.apply_atomic_guard(*g, g_span) {
                    Ok(Some(prev)) => saved.push(prev),
                    Ok(None) => {}
                    Err(err) => {
                        for (sym, old) in saved.into_iter().rev() {
                            self.scopes.env.insert(sym, old);
                        }
                        return Err(err);
                    }
                }
            }
        }
        let mut eq_guards = Vec::new();
        self.collect_conjunctive_eq_guards(guard, &mut eq_guards);
        for (sym, lit_ty, negated) in eq_guards {
            if self.scopes.mutable_symbols.contains(&sym) {
                continue;
            }
            if let Some(orig_scheme) = self.scopes.env.get(&sym).cloned() {
                let orig_ty = self.prune_ty(&orig_scheme.ty);
                let set_mode = self.trackers.intersection_arm_ctx.is_some()
                    || self.ty_contains_union(&orig_ty)
                    || matches!(&orig_ty, Ty::Neg(_) | Ty::Intersection(_));
                if set_mode {
                    let narrowed =
                        self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, negated, &guard.span)?;
                    if !matches!(narrowed, Ty::Never) {
                        let boxed = self.box_mono_ty(narrowed);
                        if let Some(old) = self.scopes.env.insert(sym, Scheme::mono(boxed)) {
                            saved.push((sym, old));
                        }
                    }
                }
            }
        }
        Ok(saved)
    }

    /// Enters a guarded `match` arm inside a single lexical declaration and
    /// effect scope: binds `sym -> guard_ty`, checks `guard :: Bool`, and
    /// rebinds `sym -> body_ty` (updating `intersection_arm_ctx.active_input`
    /// when `update_inter_input` is set), returning the heap-boxed scope frame
    /// so the recursive caller holds only an 8-byte pointer.
    #[inline(never)]
    fn enter_guarded_scope(
        &mut self,
        sym: UniqueSymbol,
        guard_ty: Ty,
        body_ty: Ty,
        guard: &Spanned<SST>,
        eff: &EffectRow,
        update_inter_input: bool,
    ) -> Result<BranchScopeFrame, Syntax> {
        let prev = self.scopes.env.insert(sym, Scheme::mono(guard_ty));
        let decl_mark = self.push_decl_scope();
        self.push_effect_scope();
        let guard_res = self
            .infer(guard, eff)
            .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &guard.span));
        if let Err(err) = guard_res {
            let _ = self.pop_effect_scope();
            let _ = self.pop_decl_scope(decl_mark, false, None);
            match prev {
                Some(old) => {
                    self.scopes.env.insert(sym, old);
                }
                None => {
                    self.scopes.env.remove(&sym);
                }
            }
            return Err(err);
        }
        let prev_inter_input = if update_inter_input {
            self.trackers
                .intersection_arm_ctx
                .as_mut()
                .map(|c| c.active_input.replace(body_ty.clone()))
        } else {
            None
        };
        self.scopes.env.insert(sym, Scheme::mono(body_ty));
        Ok(BranchScopeFrame {
            saved_env: vec![(sym, prev)],
            prev_inter_input,
            prev_catchall_span: None,
            decl_mark,
        })
    }

    #[inline(never)]
    fn enter_bound_scope(
        &mut self,
        bound: Vec<(UniqueSymbol, Ty)>,
        inter_input: Option<Ty>,
        guard: Option<&Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<BranchScopeFrame, Syntax> {
        let mut saved_env = Vec::with_capacity(bound.len());
        for (sym, ty) in bound {
            let boxed = self.box_mono_ty(ty);
            saved_env.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
        }
        let prev_inter_input = inter_input.and_then(|inp| {
            self.trackers
                .intersection_arm_ctx
                .as_mut()
                .map(|c| c.active_input.replace(inp))
        });
        let decl_mark = self.push_decl_scope();
        self.push_effect_scope();
        if let Some(g) = guard {
            let guard_res = self
                .infer(g, eff)
                .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &g.span));
            if let Err(err) = guard_res {
                let _ = self.pop_effect_scope();
                let _ = self.pop_decl_scope(decl_mark, false, None);
                if let (Some(ctx), Some(old)) = (
                    self.trackers.intersection_arm_ctx.as_mut(),
                    prev_inter_input,
                ) {
                    ctx.active_input = old;
                }
                for (sym, prev) in saved_env.into_iter().rev() {
                    match prev {
                        Some(old) => {
                            self.scopes.env.insert(sym, old);
                        }
                        None => {
                            self.scopes.env.remove(&sym);
                        }
                    }
                }
                return Err(err);
            }
        }
        Ok(BranchScopeFrame {
            saved_env,
            prev_inter_input,
            prev_catchall_span: None,
            decl_mark,
        })
    }

    #[inline(never)]
    fn exit_branch_scope(
        &mut self,
        scope: BranchScopeFrame,
        res: Result<Option<Ty>, Syntax>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        if let (Some(ctx), Some(old_inp)) = (
            self.trackers.intersection_arm_ctx.as_mut(),
            scope.prev_inter_input,
        ) {
            ctx.active_input = old_inp;
        }
        if let (Some(ctx), Some(old_pat)) = (
            self.trackers.intersection_arm_ctx.as_mut(),
            scope.prev_catchall_span,
        ) {
            ctx.catchall_pat_span = old_pat;
        }
        let body_res = match expected {
            Some(exp) => self
                .finish_decl_scope_and_effects_unit(
                    scope.decl_mark,
                    res.map(|_| ()),
                    exp,
                    &[],
                    &[],
                    eff,
                    span,
                )
                .map(|()| None),
            None => self
                .finish_decl_scope_and_effects_ty(
                    scope.decl_mark,
                    res.map(|opt| opt.unwrap_or(Ty::Unit)),
                    &[],
                    &[],
                    eff,
                    span,
                )
                .map(Some),
        };
        for (sym, prev) in scope.saved_env.into_iter().rev() {
            match prev {
                Some(old) => {
                    self.scopes.env.insert(sym, old);
                }
                None => {
                    self.scopes.env.remove(&sym);
                }
            }
        }
        body_res
    }

    /// Hybrid B `if` inference with flow-sensitive occurrence typing on
    /// `is-* x`, `not (is-* x)`, `and (is-* x) cond2`, and singleton `x == lit` /
    /// `x != lit` guards, plus dead-branch skipping inside Castagna intersection arms.
    #[inline(never)]
    pub(in crate::compiler::unify) fn infer_if_hybrid(
        &mut self,
        cond: &Spanned<SST>,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut plan = self.prepare_if_hybrid(cond, expected, eff)?;
        if let Some(frame) = self.enter_if_branch(&mut plan, true)? {
            let res = match expected {
                Some(exp) => match self.check_expr(then_b, exp, eff) {
                    Ok(()) => Ok(None),
                    Err(e) => Err(e),
                },
                None => self.infer(then_b, eff).map(Some),
            };
            self.exit_if_branch(&mut plan, true, frame, res, expected, eff, &then_b.span)?;
        }
        if let Some(frame) = self.enter_if_branch(&mut plan, false)? {
            let res = match expected {
                Some(exp) => match self.check_expr(else_b, exp, eff) {
                    Ok(()) => Ok(None),
                    Err(e) => Err(e),
                },
                None => self.infer(else_b, eff).map(Some),
            };
            self.exit_if_branch(&mut plan, false, frame, res, expected, eff, &else_b.span)?;
        }
        self.finish_if_hybrid(plan, expected, span)
    }

    #[inline(never)]
    fn prepare_if_hybrid(
        &mut self,
        cond: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
    ) -> Result<Box<IfBranchPlan>, Syntax> {
        let cond_ty = self.infer(cond, eff)?;
        self.unify(&cond_ty, &Ty::Bool, &cond.span)?;

        if let Some((sym, lit_ty, negated)) = self.extract_eq_literal_guard(cond) {
            if !self.scopes.mutable_symbols.contains(&sym) {
                if let Some(orig_scheme) = self.scopes.env.get(&sym).cloned() {
                    let orig_ty = self.prune_ty(&orig_scheme.ty);
                    let in_inter = self.trackers.intersection_arm_ctx.is_some();
                    let set_mode = in_inter
                        || self.ty_contains_union(&orig_ty)
                        || matches!(&orig_ty, Ty::Neg(_) | Ty::Intersection(_))
                        || expected.is_some_and(|e| self.ty_contains_union(e));
                    if set_mode {
                        let (then_sym, else_sym) = if negated {
                            (
                                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, true, &cond.span)?,
                                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, false, &cond.span)?,
                            )
                        } else {
                            (
                                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, false, &cond.span)?,
                                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, true, &cond.span)?,
                            )
                        };
                        let then_ty = (!in_inter || !matches!(then_sym, Ty::Never)).then_some(then_sym);
                        let else_ty = (!in_inter || !matches!(else_sym, Ty::Never)).then_some(else_sym);
                        return Ok(Box::new(IfBranchPlan {
                            kind: IfPlanKind::NarrowedInter {
                                sym,
                                orig_scheme: Box::new(orig_scheme),
                                then_ty,
                                else_ty,
                            },
                            then_out: None,
                            else_out: None,
                        }));
                    }
                }
            }
        }

        if let Some(narrowing) = self.extract_guard_narrowing(cond) {
            if self.trackers.intersection_arm_ctx.is_some()
                && narrowing.then_guards.len() == 1
                && narrowing.else_guard.is_some()
            {
                let (g, _) = narrowing.then_guards[0];
                if !self.scopes.mutable_symbols.contains(&g.sym) {
                    if let Some(orig_scheme) = self.scopes.env.get(&g.sym).cloned() {
                        let orig_ty = self.peel_double_neg(&orig_scheme.ty).clone();
                        let then_sym = self.narrow_ty_by_pred(&orig_ty, g.pred, g.negated);
                        let else_sym = self.narrow_ty_by_pred(&orig_ty, g.pred, !g.negated);
                        return Ok(Box::new(IfBranchPlan {
                            kind: IfPlanKind::NarrowedInter {
                                sym: g.sym,
                                orig_scheme: Box::new(orig_scheme),
                                then_ty: (!matches!(then_sym, Ty::Never)).then_some(then_sym),
                                else_ty: (!matches!(else_sym, Ty::Never)).then_some(else_sym),
                            },
                            then_out: None,
                            else_out: None,
                        }));
                    }
                }
            }
            return Ok(Box::new(IfBranchPlan {
                kind: IfPlanKind::PredRegular {
                    then_guards: narrowing.then_guards,
                    else_guard: narrowing.else_guard,
                },
                then_out: None,
                else_out: None,
            }));
        }

        Ok(Box::new(IfBranchPlan {
            kind: IfPlanKind::Plain,
            then_out: None,
            else_out: None,
        }))
    }

    #[inline(never)]
    fn enter_if_branch(
        &mut self,
        plan: &mut IfBranchPlan,
        is_then: bool,
    ) -> Result<Option<Box<BranchScopeFrame>>, Syntax> {
        match &mut plan.kind {
            IfPlanKind::Plain => {
                let decl_mark = self.push_decl_scope();
                self.push_effect_scope();
                Ok(Some(Box::new(BranchScopeFrame {
                    saved_env: Vec::new(),
                    prev_inter_input: None,
                    prev_catchall_span: None,
                    decl_mark,
                })))
            }
            IfPlanKind::NarrowedInter {
                sym,
                orig_scheme,
                then_ty,
                else_ty,
            } => {
                let slot = if is_then { then_ty.take() } else { else_ty.take() };
                let Some(narrowed_ty) = slot else {
                    return Ok(None);
                };
                let sym = *sym;
                let orig = (**orig_scheme).clone();
                let boxed = self.box_mono_ty(narrowed_ty);
                let prev_inter_input = self
                    .trackers
                    .intersection_arm_ctx
                    .as_mut()
                    .map(|c| c.active_input.replace(boxed.clone()));
                self.scopes.env.insert(sym, Scheme::mono(boxed));
                let decl_mark = self.push_decl_scope();
                self.push_effect_scope();
                Ok(Some(Box::new(BranchScopeFrame {
                    saved_env: vec![(sym, Some(orig))],
                    prev_inter_input,
                    prev_catchall_span: None,
                    decl_mark,
                })))
            }
            IfPlanKind::PredRegular {
                then_guards,
                else_guard,
            } => {
                let mut saved_env: Vec<(UniqueSymbol, Option<Scheme>)> = Vec::new();
                if is_then {
                    for (g, g_span) in then_guards.iter() {
                        match self.apply_atomic_guard(*g, g_span) {
                            Ok(Some((s, prev))) => saved_env.push((s, Some(prev))),
                            Ok(None) => {}
                            Err(err) => {
                                for (s, old) in saved_env.into_iter().rev() {
                                    if let Some(old) = old {
                                        self.scopes.env.insert(s, old);
                                    }
                                }
                                return Err(err);
                            }
                        }
                    }
                } else if let Some((eg, eg_span)) = else_guard.take() {
                    if let Ok(Some((s, prev))) = self.apply_atomic_guard(eg, &eg_span) {
                        saved_env.push((s, Some(prev)));
                    }
                }
                let decl_mark = self.push_decl_scope();
                self.push_effect_scope();
                Ok(Some(Box::new(BranchScopeFrame {
                    saved_env,
                    prev_inter_input: None,
                    prev_catchall_span: None,
                    decl_mark,
                })))
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments, clippy::boxed_local)]
    fn exit_if_branch(
        &mut self,
        plan: &mut IfBranchPlan,
        is_then: bool,
        frame: Box<BranchScopeFrame>,
        res: Result<Option<Ty>, Syntax>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let out = self.exit_branch_scope(*frame, res, expected, eff, span)?;
        if is_then {
            plan.then_out = Some(out);
        } else {
            plan.else_out = Some(out);
        }
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::boxed_local)]
    fn finish_if_hybrid(
        &mut self,
        plan: Box<IfBranchPlan>,
        expected: Option<&Ty>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let is_plain = matches!(plan.kind, IfPlanKind::Plain);
        match (plan.then_out, plan.else_out) {
            (Some(t_opt), Some(e_opt)) => {
                if let Some(exp) = expected {
                    Ok(exp.clone())
                } else {
                    let t = t_opt.unwrap_or(Ty::Unit);
                    let e = e_opt.unwrap_or(Ty::Unit);
                    let joined = self.join_effect_types(&t, &e, span);
                    if is_plain {
                        joined.map_err(|err| {
                            let t_res = self.resolve_ty(&t);
                            let e_res = self.resolve_ty(&e);
                            if t_res != e_res
                                && !matches!(t_res, Ty::Var(_))
                                && !matches!(e_res, Ty::Var(_))
                            {
                                err.with_hint(format!(
                                    "`if` branches must agree on one type (`{}` vs `{}`); annotate with `{} | {}` to opt into a union",
                                    t_res, e_res, t_res, e_res
                                ))
                            } else {
                                err
                            }
                        })
                    } else {
                        joined
                    }
                }
            }
            (Some(t_opt), None) => Ok(expected
                .cloned()
                .unwrap_or_else(|| t_opt.unwrap_or(Ty::Unit))),
            (None, Some(e_opt)) => Ok(expected
                .cloned()
                .unwrap_or_else(|| e_opt.unwrap_or(Ty::Unit))),
            (None, None) => Ok(expected.cloned().unwrap_or(Ty::Never)),
        }
    }

    /// Flow-sensitive occurrence-typed `match` over a `Ty::Union` scrutinee in
    /// Hybrid B mode, verifying arm narrowing and delegating Castagna structural
    /// subtraction, dead-arm redundancy, and exhaustiveness directly to the
    /// unified Maranget pattern-matrix engine in [`exhaust`].
    #[inline(never)]
    pub(in crate::compiler::unify) fn infer_union_match_hybrid(
        &mut self,
        scrut_members: Vec<Ty>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut st = self.init_union_match_state(&scrut_members, arms.len(), expected, span)?;
        for (arm_idx, arm) in arms.iter().enumerate() {
            let exec = self.enter_union_match_arm(&mut st, arm, eff)?;
            let res = match expected {
                Some(exp) => match self.check_expr(&arm.body, exp, eff) {
                    Ok(()) => Ok(None),
                    Err(e) => Err(e),
                },
                None => self.infer(&arm.body, eff).map(Some),
            };
            self.exit_union_match_arm(
                &mut st, arm_idx, arm, exec, res, arms, expected, eff, span,
            )?;
        }
        self.finish_union_match(st, arms, span)
    }

    #[inline(never)]
    fn init_union_match_state(
        &mut self,
        scrut_members: &[Ty],
        arm_count: usize,
        expected: Option<&Ty>,
        span: &Span,
    ) -> Result<Box<UnionMatchState>, Syntax> {
        let initial_members = self.expand_union_members_shallow(scrut_members, span)?;
        let remaining = initial_members.clone();
        Ok(Box::new(UnionMatchState {
            initial_members,
            remaining,
            result_ty: expected.cloned(),
            guard_kinds: Vec::with_capacity(arm_count),
            covered_arm_indices: Vec::new(),
        }))
    }

    #[inline(never)]
    fn enter_union_match_arm(
        &mut self,
        st: &mut UnionMatchState,
        arm: &MatchArm<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
    ) -> Result<Box<UnionArmExec>, Syntax> {
        st.remaining = self.expand_and_meter_union_remaining(&st.remaining, &arm.pattern.span)?;

        // Case 1: Type-predicate guarded binder.
        if let (Pattern::Symbol(sym), Some(guard)) = (&arm.pattern.item, &arm.guard) {
            if let Some(narrowing) = self.extract_guard_narrowing(guard) {
                let matching_guards: Vec<(AtomicGuard, Span)> = narrowing
                    .then_guards
                    .iter()
                    .filter(|(g, _)| g.sym == *sym)
                    .cloned()
                    .collect();
                if !matching_guards.is_empty() {
                    let is_pure_type_guard = narrowing.else_guard.is_some();
                    let mut cur_matched = st.remaining.clone();
                    let mut def_covered = st.remaining.clone();
                    for (g, g_span) in &matching_guards {
                        let (m, r) = self.partition_union_by_pred(&cur_matched, g.pred);
                        let chosen = if g.negated { r } else { m };
                        if chosen.is_empty() {
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining union member matches this type guard",
                                g_span,
                            ));
                        }
                        cur_matched = chosen;
                        def_covered.retain(|mem| {
                            let (may_match, may_fail) = self.ty_pred_outcome(mem, g.pred);
                            if g.negated {
                                !may_match && may_fail
                            } else {
                                may_match && !may_fail
                            }
                        });
                    }
                    if cur_matched.is_empty() {
                        return Err(Syntax::error(
                            "Unreachable match arm: no remaining union member satisfies this type guard",
                            &guard.span,
                        ));
                    }
                    let orig_for_guard = self.box_mono_ty(Ty::union(st.remaining.clone()));
                    let boxed_matched = self.box_mono_ty(Ty::union(cur_matched.clone()));
                    let scope = self.enter_guarded_scope(
                        *sym,
                        orig_for_guard,
                        boxed_matched,
                        guard,
                        eff,
                        false,
                    )?;
                    return Ok(Box::new(UnionArmExec {
                        scope,
                        post: UnionArmPost::TypeGuard {
                            is_pure_type_guard,
                            def_covered,
                            cur_matched,
                        },
                    }));
                }
            }
        }

        // Case 2: Unconditional catch-all (`_` or bare symbol `x`).
        if arm.guard.is_none()
            && matches!(&arm.pattern.item, Pattern::Wildcard | Pattern::Symbol(_))
        {
            let saved_env = match &arm.pattern.item {
                Pattern::Wildcard => Vec::new(),
                Pattern::Symbol(sym) => {
                    let cur_ty = self.box_mono_ty(Ty::union(st.remaining.clone()));
                    vec![(*sym, self.scopes.env.insert(*sym, Scheme::mono(cur_ty)))]
                }
                _ => unreachable!(),
            };
            let decl_mark = self.push_decl_scope();
            self.push_effect_scope();
            return Ok(Box::new(UnionArmExec {
                scope: BranchScopeFrame {
                    saved_env,
                    prev_inter_input: None,
                    prev_catchall_span: None,
                    decl_mark,
                },
                post: UnionArmPost::Catchall,
            }));
        }

        // Case 3: Concrete literal or structural pattern.
        self.check_untagged_record_union_overlap_for_pat(
            &arm.pattern.item,
            &st.remaining,
            &arm.pattern.span,
        )?;
        let matched_members =
            self.filter_union_for_pattern(&st.remaining, &arm.pattern.item, &arm.pattern.span)?;
        let matched_opaque_named: Option<Vec<Ty>> = matched_members.as_ref().and_then(|ms| {
            if !ms.is_empty()
                && matches!(arm.pattern.item, Pattern::Record { name: Some(_), .. })
                && ms.iter().all(|m| matches!(self.prune_ty_ref(m), Ty::Named(_, _)))
            {
                Some(ms.clone())
            } else {
                None
            }
        });
        let target_ty = if let Some(matched) = matched_members {
            if matched.is_empty() {
                return Err(Syntax::error(
                    "Pattern does not match any remaining member of union type",
                    &arm.pattern.span,
                ));
            }
            self.synthesize_pattern_target_ty(&matched, &arm.pattern.item, &arm.pattern.span)?
        } else {
            Ty::union(st.remaining.clone())
        };

        let mut bound = Vec::new();
        self.bind_pattern(&arm.pattern, &target_ty, &mut bound, true)?;
        let scope = self.enter_bound_scope(bound, None, arm.guard.as_ref(), eff)?;
        Ok(Box::new(UnionArmExec {
            scope,
            post: UnionArmPost::Structural {
                matched_opaque_named,
            },
        }))
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn exit_union_match_arm(
        &mut self,
        st: &mut UnionMatchState,
        arm_idx: usize,
        arm: &MatchArm<Spanned<SST>, UniqueSymbol>,
        exec: Box<UnionArmExec>,
        res: Result<Option<Ty>, Syntax>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let UnionArmExec { scope, post } = *exec;
        let body_ty = self.exit_branch_scope(scope, res, expected, eff, &arm.body.span)?;
        match post {
            UnionArmPost::TypeGuard {
                is_pure_type_guard,
                def_covered,
                cur_matched,
            } => {
                if is_pure_type_guard && !def_covered.is_empty() {
                    st.guard_kinds.push(LocalGuardKind::PureTypeGuard(def_covered));
                    st.covered_arm_indices.push(arm_idx);
                    st.remaining = self.recompute_remaining_union(
                        &st.initial_members,
                        arms,
                        &st.guard_kinds,
                        &st.covered_arm_indices,
                        span,
                    )?;
                } else {
                    st.guard_kinds.push(LocalGuardKind::PartialTypeGuard(cur_matched));
                }
            }
            UnionArmPost::Catchall => {
                st.guard_kinds.push(LocalGuardKind::Normal);
                st.covered_arm_indices.push(arm_idx);
                st.remaining.clear();
            }
            UnionArmPost::Structural {
                matched_opaque_named,
            } => {
                let arm_kind = if let Some(opaque_ms) = matched_opaque_named {
                    let irrefutable = arm.guard.is_none()
                        && opaque_ms
                            .iter()
                            .all(|m| self.is_irrefutable_for_ty(&arm.pattern.item, m));
                    if irrefutable {
                        LocalGuardKind::PureTypeGuard(opaque_ms)
                    } else {
                        LocalGuardKind::Normal
                    }
                } else {
                    LocalGuardKind::Normal
                };
                let contributes = matches!(arm_kind, LocalGuardKind::PureTypeGuard(_))
                    || (matches!(arm_kind, LocalGuardKind::Normal) && arm.guard.is_none());
                st.guard_kinds.push(arm_kind);
                if contributes {
                    st.covered_arm_indices.push(arm_idx);
                    st.remaining = self.recompute_remaining_union(
                        &st.initial_members,
                        arms,
                        &st.guard_kinds,
                        &st.covered_arm_indices,
                        span,
                    )?;
                }
            }
        }
        if let Some(bt) = body_ty {
            self.merge_match_arm_result(&mut st.result_ty, bt, expected, &arm.body.span)?;
        }
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::boxed_local)]
    fn finish_union_match(
        &mut self,
        st: Box<UnionMatchState>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.finish_union_match_exhaust(&st.initial_members, arms, &st.guard_kinds, span)?;
        Ok(st.result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
    }

    #[inline(never)]
    fn merge_match_arm_result(
        &mut self,
        result_ty: &mut Option<Ty>,
        body_ty: Ty,
        expected: Option<&Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if expected.is_none() {
            *result_ty = Some(match result_ty.take() {
                Some(prev) => self.join_effect_types(&prev, &body_ty, span)?,
                None => body_ty,
            });
        }
        Ok(())
    }

    #[inline(never)]
    fn expand_union_members_shallow(
        &mut self,
        members: &[Ty],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let mut out: Vec<Ty> = Vec::with_capacity(members.len());
        let mut visited: HashSet<TyVarId> = HashSet::new();
        for m in members {
            self.push_shallow_union_members(&mut out, m, 0, &mut visited, span)?;
        }
        Ok(out)
    }

    #[inline(never)]
    fn expand_and_meter_union_remaining(
        &mut self,
        remaining: &[Ty],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let expanded = self.expand_union_members_shallow(remaining, span)?;
        if expanded.is_empty() {
            return Err(Syntax::error(
                "Unreachable match arm: all union members have already been covered",
                span,
            ));
        }
        let step_rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let mut rem_cost = 1usize;
        for m in &expanded {
            rem_cost = rem_cost.saturating_add(crate::common::ty_node_count_capped(
                m,
                step_rem.saturating_add(1).saturating_sub(rem_cost),
            ));
            if rem_cost > step_rem {
                break;
            }
        }
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(rem_cost);
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        Ok(expanded)
    }

    #[inline(never)]
    fn finish_union_match_exhaust(
        &mut self,
        initial_members: &[Ty],
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        guard_kinds: &[LocalGuardKind],
        span: &Span,
    ) -> Result<(), Syntax> {
        let normal_pats: Vec<&Pattern<UniqueSymbol>> = arms
            .iter()
            .zip(guard_kinds.iter())
            .filter_map(|(arm, kind)| {
                matches!(kind, LocalGuardKind::Normal).then_some(&arm.pattern.item)
            })
            .collect();
        let effective_members = self.expand_union_members_shallow(initial_members, span)?;
        let mut pruned_members: Vec<Ty> = Vec::with_capacity(effective_members.len());
        for m in &effective_members {
            pruned_members.push(self.prune_ty_for_exhaust_patterns(m, &normal_pats, span)?);
        }
        let mut exhaust_guard_kinds: Vec<ArmGuardKind> = Vec::with_capacity(guard_kinds.len());
        for k in guard_kinds {
            exhaust_guard_kinds.push(self.materialize_guard_kind(
                k,
                &effective_members,
                &pruned_members,
                &normal_pats,
                span,
            )?);
        }
        let mut flat_scrut_members: Vec<Ty> = Vec::with_capacity(pruned_members.len());
        for pm in pruned_members {
            Self::push_flattened_union_members(&mut flat_scrut_members, pm);
        }
        let resolved_scrut = Ty::union(flat_scrut_members);
        let mut lookup = self.exhaust_lookup();
        exhaust::check_match_with_guards(
            arms,
            &exhaust_guard_kinds,
            &resolved_scrut,
            span,
            &mut lookup,
        )?;
        if lookup.budget_hit {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                span,
            ));
        }
        Ok(())
    }

    /// Expands only top-level `Ty::Var` links that resolved to `Ty::Union` or
    /// `Ty::Never`, keeping non-union compound `Ty::Var` boxes untouched in O(1),
    /// memoized across shared DAG variables and metered against `MAX_UNIFY_STEPS`.
    fn push_shallow_union_members(
        &mut self,
        out: &mut Vec<Ty>,
        ty: &Ty,
        depth: usize,
        visited: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        Self::push_shallow_union_members_inner(
            &self.arena.ty_vars,
            &mut self.limits.unify_steps,
            out,
            ty,
            depth,
            visited,
            span,
        )
    }

    fn push_shallow_union_members_inner(
        ty_vars: &[TyVarState],
        unify_steps: &mut usize,
        out: &mut Vec<Ty>,
        ty: &Ty,
        depth: usize,
        visited: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        if depth > 64 {
            if !out.contains(ty) {
                out.push(ty.clone());
            }
            return Ok(());
        }
        let mut cur = ty;
        let mut hops = 0usize;
        while let Ty::Var(id) = cur {
            if !visited.insert(*id) {
                return Ok(());
            }
            hops += 1;
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                    span,
                ));
            }
            if hops > 256 {
                break;
            }
            match ty_vars.get(id.0) {
                Some(TyVarState::Link(next)) => cur = next,
                _ => break,
            }
        }
        match cur {
            Ty::Never => {}
            Ty::Union(ms) => {
                for m in ms {
                    Self::push_shallow_union_members_inner(
                        ty_vars,
                        unify_steps,
                        out,
                        m,
                        depth + 1,
                        visited,
                        span,
                    )?;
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
            | Ty::Singleton(_) => {
                if !out.contains(cur) {
                    out.push(cur.clone());
                }
            }
            _ => {
                if !out.contains(ty) {
                    out.push(ty.clone());
                }
            }
        }
        Ok(())
    }

    fn push_flattened_union_members(out: &mut Vec<Ty>, ty: Ty) {
        match ty {
            Ty::Never => {}
            Ty::Union(ms) => {
                for m in ms {
                    Self::push_flattened_union_members(out, m);
                }
            }
            other => {
                if !out.contains(&other) {
                    out.push(other);
                }
            }
        }
    }

    fn materialize_guard_members(
        &mut self,
        tys: &[Ty],
        effective_members: &[Ty],
        pruned_members: &[Ty],
        normal_pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let mut matched = Vec::with_capacity(tys.len());
        let mut visited: HashSet<TyVarId> = HashSet::new();
        for t in tys {
            if let Some(idx) = effective_members.iter().position(|orig| orig == t) {
                Self::push_flattened_union_members(&mut matched, pruned_members[idx].clone());
                continue;
            }
            let mut sub_parts = Vec::new();
            self.push_shallow_union_members(&mut sub_parts, t, 0, &mut visited, span)?;
            for sub in sub_parts {
                if let Some(idx) = effective_members.iter().position(|orig| orig == &sub) {
                    Self::push_flattened_union_members(&mut matched, pruned_members[idx].clone());
                } else {
                    let pruned = self.prune_ty_for_exhaust_patterns(&sub, normal_pats, span)?;
                    Self::push_flattened_union_members(&mut matched, pruned);
                }
            }
        }
        Ok(matched)
    }

    fn materialize_guard_kind(
        &mut self,
        kind: &LocalGuardKind,
        effective_members: &[Ty],
        pruned_members: &[Ty],
        normal_pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<ArmGuardKind, Syntax> {
        match kind {
            LocalGuardKind::Normal => Ok(ArmGuardKind::Normal),
            LocalGuardKind::PureTypeGuard(tys) => Ok(ArmGuardKind::PureTypeGuard(
                self.materialize_guard_members(
                    tys,
                    effective_members,
                    pruned_members,
                    normal_pats,
                    span,
                )?,
            )),
            LocalGuardKind::PartialTypeGuard(tys) => Ok(ArmGuardKind::PartialTypeGuard(
                self.materialize_guard_members(
                    tys,
                    effective_members,
                    pruned_members,
                    normal_pats,
                    span,
                )?,
            )),
        }
    }

    fn recompute_remaining_union(
        &mut self,
        initial_members: &[Ty],
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        guard_kinds: &[LocalGuardKind],
        covered_arm_indices: &[usize],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let normal_pats: Vec<&Pattern<UniqueSymbol>> = covered_arm_indices
            .iter()
            .filter_map(|&idx| {
                matches!(guard_kinds[idx], LocalGuardKind::Normal).then_some(&arms[idx].pattern.item)
            })
            .collect();
        let mut effective_members: Vec<Ty> = Vec::with_capacity(initial_members.len());
        let mut rem_visited: HashSet<TyVarId> = HashSet::new();
        for m in initial_members {
            self.push_shallow_union_members(&mut effective_members, m, 0, &mut rem_visited, span)?;
        }
        let mut pruned_members: Vec<Ty> = Vec::with_capacity(effective_members.len());
        for m in &effective_members {
            pruned_members.push(self.prune_ty_for_exhaust_patterns(m, &normal_pats, span)?);
        }
        let mut flat_members: Vec<Ty> = Vec::with_capacity(pruned_members.len());
        for pm in &pruned_members {
            Self::push_flattened_union_members(&mut flat_members, pm.clone());
        }
        let mut materialized: Vec<ArmGuardKind> = Vec::with_capacity(covered_arm_indices.len());
        for &idx in covered_arm_indices {
            materialized.push(self.materialize_guard_kind(
                &guard_kinds[idx],
                &effective_members,
                &pruned_members,
                &normal_pats,
                span,
            )?);
        }
        let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> = covered_arm_indices
            .iter()
            .zip(materialized.iter())
            .map(|(&idx, gk)| (&arms[idx].pattern.item, gk))
            .collect();
        let mut lookup = self.exhaust_lookup();
        let uncovered = exhaust::uncovered_union_members(&covered_pairs, &flat_members, &mut lookup)
            .map_err(|()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    span,
                )
            })?;
        if lookup.budget_hit {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                span,
            ));
        }
        // Keep the DAG-shared `effective_members` entries for every member that
        // still has at least one uncovered component; top-level union-linked
        // `Ty::Var`s were already split into `effective_members` so covered
        // sub-members are dropped accurately.
        let mut still_remaining = Vec::new();
        for (orig, pm) in effective_members.iter().zip(pruned_members.iter()) {
            let mut parts = Vec::new();
            Self::push_flattened_union_members(&mut parts, pm.clone());
            if parts.iter().any(|p| uncovered.contains(p)) {
                still_remaining.push(orig.clone());
            }
        }
        Ok(still_remaining)
    }

    pub(in crate::compiler::unify) fn check_untagged_record_union_overlap_for_pat(
        &self,
        pat: &Pattern<UniqueSymbol>,
        remaining: &[Ty],
        span: &Span,
    ) -> Result<(), Syntax> {
        if !pattern_contains_record(pat) {
            return Ok(());
        }
        let rep_remaining: Vec<PortableRepArg> =
            remaining.iter().cloned().map(PortableRepArg::Ty).collect();
        let mut ctx = RepWalkCtx::new();
        self.check_untagged_record_union_overlap_inner(pat, &rep_remaining, span, 0, &mut ctx)
    }

    fn flatten_union_members_for_overlap(
        &self,
        remaining: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
        span: &Span,
    ) -> Result<Vec<PortableRepArg>, Syntax> {
        use crate::compiler::interface::PortableTypeExpr;
        let mut out = Vec::new();
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return Err(Syntax::error(
                "Match overlap check exceeded complexity limit",
                span,
            ));
        }
        for m in remaining {
            match m {
                PortableRepArg::Ty(t) => match self.prune_ty(t) {
                    Ty::Union(ms) => {
                        let sub: Vec<PortableRepArg> =
                            ms.into_iter().map(PortableRepArg::Ty).collect();
                        out.extend(self.flatten_union_members_for_overlap(
                            &sub,
                            depth + 1,
                            ctx,
                            span,
                        )?);
                    }
                    other => out.push(PortableRepArg::Ty(other)),
                },
                PortableRepArg::Portable(pe) => match pe {
                    PortableTypeExpr::Union(ms) => {
                        let sub: Vec<PortableRepArg> = ms
                            .iter()
                            .cloned()
                            .map(PortableRepArg::Portable)
                            .collect();
                        out.extend(self.flatten_union_members_for_overlap(
                            &sub,
                            depth + 1,
                            ctx,
                            span,
                        )?);
                    }
                    PortableTypeExpr::Constrained { ty, .. } => {
                        let sub = [PortableRepArg::Portable((**ty).clone())];
                        out.extend(self.flatten_union_members_for_overlap(
                            &sub,
                            depth + 1,
                            ctx,
                            span,
                        )?);
                    }
                    other => out.push(PortableRepArg::Portable(other.clone())),
                },
            }
        }
        Ok(out)
    }

    fn display_rep_arg(&self, arg: &PortableRepArg) -> String {
        use crate::compiler::interface::PortableTypeExpr;
        fn fmt_portable(pe: &PortableTypeExpr, depth: usize) -> String {
            if depth > 6 {
                return "...".to_string();
            }
            match pe {
                PortableTypeExpr::Unit => "()".to_string(),
                PortableTypeExpr::Int => "Int".to_string(),
                PortableTypeExpr::Float => "Float".to_string(),
                PortableTypeExpr::Bool => "Bool".to_string(),
                PortableTypeExpr::String => "String".to_string(),
                PortableTypeExpr::Never => "Never".to_string(),
                PortableTypeExpr::Wildcard => "_".to_string(),
                PortableTypeExpr::Var(i) => format!("t{}", i),
                PortableTypeExpr::LitBool(b) => b.to_string(),
                PortableTypeExpr::LitInt(n) => n.to_string(),
                PortableTypeExpr::LitString(s) => format!("{:?}", s),
                PortableTypeExpr::LitKeyword(k) => format!(":{}", k),
                PortableTypeExpr::List(inner) => {
                    format!("List[{}]", fmt_portable(inner, depth + 1))
                }
                PortableTypeExpr::Tuple(xs) => {
                    let parts: Vec<String> =
                        xs.iter().map(|x| fmt_portable(x, depth + 1)).collect();
                    if parts.len() == 1 {
                        format!("({},)", parts[0])
                    } else {
                        format!("({})", parts.join(", "))
                    }
                }
                PortableTypeExpr::Record { fields, open } => {
                    if fields.is_empty() && !*open {
                        return "{}".to_string();
                    }
                    let mut parts: Vec<String> = fields
                        .iter()
                        .map(|(k, v)| format!("{} :: {}", k, fmt_portable(v, depth + 1)))
                        .collect();
                    if *open {
                        parts.push("..".to_string());
                    }
                    format!("{{ {} }}", parts.join(", "))
                }
                PortableTypeExpr::Function { arg, ret, .. } => format!(
                    "{} -> {}",
                    fmt_portable(arg, depth + 1),
                    fmt_portable(ret, depth + 1)
                ),
                PortableTypeExpr::Named(name, args) => {
                    let disp = crate::common::nominal_display_name(name);
                    if args.is_empty() {
                        disp.to_string()
                    } else {
                        let parts: Vec<String> =
                            args.iter().map(|a| fmt_portable(a, depth + 1)).collect();
                        format!("{}[{}]", disp, parts.join(", "))
                    }
                }
                PortableTypeExpr::Union(ms) => {
                    let parts: Vec<String> =
                        ms.iter().map(|m| fmt_portable(m, depth + 1)).collect();
                    parts.join(" | ")
                }
                PortableTypeExpr::Intersection(ms) => {
                    let parts: Vec<String> =
                        ms.iter().map(|m| fmt_portable(m, depth + 1)).collect();
                    parts.join(" & ")
                }
                PortableTypeExpr::Neg(inner) => format!("not {}", fmt_portable(inner, depth + 1)),
                PortableTypeExpr::Constrained { ty, .. } => fmt_portable(ty, depth + 1),
            }
        }
        match arg {
            PortableRepArg::Ty(t) => format!("{}", self.resolve_ty(t)),
            PortableRepArg::Portable(pe) => fmt_portable(pe, 0),
        }
    }

    fn ty_has_sealed_opaque_record_rep(
        &self,
        ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match self.prune_ty_ref(ty) {
            Ty::Named(on, _) => matches!(
                self.lookup_canonical_type_def(on),
                Some(TypeDef::Record(orec)) if orec.is_opaque && orec.sealed
            ),
            Ty::Union(ms) => ms
                .iter()
                .any(|m| self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx)),
            Ty::Intersection(ms) => {
                ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx))
                    || (ms
                        .iter()
                        .all(|m| self.ty_pred_outcome_inner(m, TypePred::Record, depth + 1, ctx).0)
                        && ms.iter().any(|m| {
                            !matches!(self.prune_ty_ref(m), Ty::Neg(_))
                                && self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx)
                        }))
            }
            // No finite type covers the entire record universe, so `not T` can
            // always still inhabit a sealed opaque record.
            Ty::Neg(_) => true,
            _ => false,
        }
    }

    fn portable_has_sealed_opaque_record_rep(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match te {
            PortableTypeExpr::Named(name, nargs) => match self.lookup_canonical_type_def(name) {
                Some(TypeDef::Record(orec)) => orec.is_opaque && orec.sealed,
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    let resolved_args =
                        self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_has_sealed_opaque_record_rep(
                        target,
                        &resolved_args,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    res
                }
                _ => false,
            },
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.ty_has_sealed_opaque_record_rep(t, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_has_sealed_opaque_record_rep(pe, &[], depth + 1, ctx)
                }
                None => false,
            },
            PortableTypeExpr::Union(ms) => ms
                .iter()
                .any(|m| self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx)),
            PortableTypeExpr::Intersection(ms) => {
                ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx))
                    || (ms.iter().all(|m| {
                        self.portable_ty_pred_outcome_rep(m, args, TypePred::Record, depth + 1, ctx)
                            .0
                    }) && ms.iter().any(|m| {
                        !matches!(m, PortableTypeExpr::Neg(_))
                            && self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx)
                    }))
            }
            PortableTypeExpr::Neg(_) | PortableTypeExpr::Wildcard => true,
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_has_sealed_opaque_record_rep(ty, args, depth + 1, ctx)
            }
            _ => false,
        }
    }

    pub(in crate::compiler::unify) fn pat_can_match_ty_conservative(
        &self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
    ) -> bool {
        let mut ctx = RepWalkCtx::new();
        self.pat_can_match_ty_conservative_inner(pat, ty, 0, &mut ctx)
    }

    pub(in crate::compiler::unify) fn pat_can_match_ty_conservative_metered(
        &self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
    ) -> (bool, usize) {
        let mut ctx = RepWalkCtx::new();
        let hit = self.pat_can_match_ty_conservative_inner(pat, ty, 0, &mut ctx);
        (hit, ctx.consumed_steps(REP_WALK_BUDGET))
    }

    fn pat_can_match_ty_conservative_inner(
        &self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        if let Some(ex) = pattern_exact_lit(pat) {
            return self.ty_exact_lit_outcome_inner(ty, ex, depth + 1, ctx).0;
        }
        let is_struct_variant_rec = matches!(
            pat,
            Pattern::Record {
                name: Some(cname),
                ..
            } if self.is_struct_variant_ctor(cname)
        );
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                return self.pat_can_match_ty_conservative_inner(&inner.item, ty, depth + 1, ctx);
            }
            Pattern::Or(alts) => {
                return alts
                    .iter()
                    .any(|a| self.pat_can_match_ty_conservative_inner(&a.item, ty, depth + 1, ctx));
            }
            Pattern::Wildcard | Pattern::Symbol(_) => {
                return !matches!(self.prune_ty_ref(ty), Ty::Never);
            }
            Pattern::Record { fields, .. } if !is_struct_variant_rec => {
                return self.ty_overlaps_untagged_record_pattern_inner(ty, fields, depth + 1, ctx);
            }
            Pattern::Tuple(_)
            | Pattern::List { .. }
            | Pattern::Label(_, _)
            | Pattern::Record { .. } => {}
            _ => {
                return pattern_type_pred(pat)
                    .is_none_or(|pred| self.ty_pred_outcome_inner(ty, pred, depth + 1, ctx).0);
            }
        }

        match self.prune_ty_ref(ty) {
            Ty::Union(ms) => ms
                .iter()
                .any(|m| self.pat_can_match_ty_conservative_inner(pat, m, depth + 1, ctx)),
            Ty::Intersection(ms) => ms.iter().all(|m| match self.prune_ty_ref(m) {
                Ty::Neg(_) => true,
                pos => self.pat_can_match_ty_conservative_inner(pat, pos, depth + 1, ctx),
            }),
            Ty::Var(id) => {
                self.record_constraint_of(*id).is_none()
                    && match self.arena.ty_vars.get(id.0) {
                        None
                        | Some(crate::compiler::unify::TyVarState::Unbound {
                            kind: VarKind::Any | VarKind::DeepMergeClosed,
                            ..
                        }) => true,
                        Some(crate::compiler::unify::TyVarState::Unbound {
                            kind: VarKind::Seq,
                            ..
                        }) => matches!(pat, Pattern::List { .. }),
                        _ => false,
                    }
            }
            Ty::Skolem(_, _) | Ty::Neg(_) => true,
            Ty::Function { .. } => matches!(pat, Pattern::Label(_, _) | Pattern::Record { .. }),
            Ty::Tuple(ts) => match pat {
                Pattern::Tuple(elems) => {
                    ts.len() == elems.len()
                        && elems.iter().zip(ts.iter()).all(|(e, t)| {
                            self.pat_can_match_ty_conservative_inner(&e.item, t, depth + 1, ctx)
                        })
                }
                _ => false,
            },
            Ty::List(elem_ty) => match pat {
                Pattern::List { head, rest } => {
                    head.iter().all(|e| {
                        self.pat_can_match_ty_conservative_inner(&e.item, elem_ty, depth + 1, ctx)
                    }) && rest.as_deref().is_none_or(|r| {
                        self.pat_can_match_ty_conservative_inner(&r.item, ty, depth + 1, ctx)
                    })
                }
                _ => false,
            },
            Ty::Variant(row) => match pat {
                Pattern::Label(tag, inner_pat) => {
                    let (fields, tail) = self.flatten_field_row(row);
                    if let Some(pty) = fields.get(tag) {
                        self.pat_can_match_ty_conservative_inner(
                            &inner_pat.item,
                            pty,
                            depth + 1,
                            ctx,
                        )
                    } else {
                        tail.is_some()
                    }
                }
                _ => false,
            },
            Ty::Named(name, args) => {
                if matches!(pat, Pattern::Tuple(_)) {
                    return match self.lookup_canonical_type_def(name) {
                        Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => false,
                        Some(TypeDef::Alias { .. } | TypeDef::Contract { .. }) | None => {
                            let base_name = crate::common::nominal_display_name(name);
                            !matches!(
                                base_name,
                                "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                            )
                        }
                    };
                }
                match self.lookup_canonical_type_def(name) {
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return true;
                        }
                        let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                            return true;
                        };
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_pat_can_match(pat, target, &rep_args, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    Some(TypeDef::Record(_)) => false,
                    Some(TypeDef::Adt(adt)) => match pat {
                        Pattern::Label(tag, inner_pat) => {
                            if (adt.is_opaque && adt.sealed) || adt.constructors.is_empty() {
                                return true;
                            }
                            match adt.constructors.get(tag) {
                                Some(Some(payload_te)) => {
                                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                                        return true;
                                    };
                                    self.portable_pat_can_match(
                                        &inner_pat.item,
                                        payload_te,
                                        &rep_args,
                                        depth + 1,
                                        ctx,
                                    )
                                }
                                Some(None) => true,
                                None => false,
                            }
                        }
                        Pattern::Record {
                            name: Some(cname),
                            fields: pat_fields,
                            ..
                        } => {
                            if (adt.is_opaque && adt.sealed) || adt.constructors.is_empty() {
                                return true;
                            }
                            match adt.constructors.get(cname) {
                                Some(Some(crate::compiler::interface::PortableTypeExpr::Record {
                                    fields: ctor_fields,
                                    ..
                                })) => {
                                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                                        return true;
                                    };
                                    pat_fields.iter().all(|(k, sub_p)| {
                                        ctor_fields
                                            .iter()
                                            .find(|(ck, _)| ck == k)
                                            .is_some_and(|(_, fte)| {
                                                self.portable_pat_can_match(
                                                    &sub_p.item,
                                                    fte,
                                                    &rep_args,
                                                    depth + 1,
                                                    ctx,
                                                )
                                            })
                                    })
                                }
                                Some(_) => true,
                                None => false,
                            }
                        }
                        _ => false,
                    },
                    None => match pat {
                        Pattern::List { .. } => {
                            self.ty_pred_outcome_inner(ty, TypePred::List, depth + 1, ctx)
                                .0
                        }
                        Pattern::Label(tag, _) => {
                            let base_name = crate::common::nominal_display_name(name);
                            matches!(
                                (base_name, tag.as_str()),
                                ("Option", "Some" | "None")
                                | ("Result", "Ok" | "Err")
                                | ("Ordering", "LT" | "EQ" | "GT")
                            )
                        }
                        _ => false,
                    },
                }
            }
            _ => false,
        }
    }

    fn portable_pat_can_match(
        &self,
        pat: &Pattern<UniqueSymbol>,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        if let Some(ex) = pattern_exact_lit(pat) {
            return self
                .portable_ty_exact_lit_outcome(te, args, ex, depth + 1, ctx)
                .0;
        }
        let is_struct_variant_rec = matches!(
            pat,
            Pattern::Record {
                name: Some(cname),
                ..
            } if self.is_struct_variant_ctor(cname)
        );
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                return self.portable_pat_can_match(&inner.item, te, args, depth + 1, ctx);
            }
            Pattern::Or(alts) => {
                return alts
                    .iter()
                    .any(|a| self.portable_pat_can_match(&a.item, te, args, depth + 1, ctx));
            }
            Pattern::Wildcard | Pattern::Symbol(_) => {
                return !matches!(te, PortableTypeExpr::Never);
            }
            Pattern::Record { fields, .. } if !is_struct_variant_rec => {
                return self.portable_ty_overlaps_record_pattern_inner(
                    te,
                    args,
                    fields,
                    depth + 1,
                    ctx,
                );
            }
            Pattern::Tuple(_)
            | Pattern::List { .. }
            | Pattern::Label(_, _)
            | Pattern::Record { .. } => {}
            _ => {
                return pattern_type_pred(pat).is_none_or(|pred| {
                    self.portable_ty_pred_outcome_rep(te, args, pred, depth + 1, ctx)
                        .0
                });
            }
        }

        match te {
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.pat_can_match_ty_conservative_inner(pat, t, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_pat_can_match(pat, pe, &[], depth + 1, ctx)
                }
                None => true,
            },
            PortableTypeExpr::Union(ms) => ms
                .iter()
                .any(|m| self.portable_pat_can_match(pat, m, args, depth + 1, ctx)),
            PortableTypeExpr::Intersection(ms) => ms.iter().all(|m| {
                matches!(m, PortableTypeExpr::Neg(_))
                    || self.portable_pat_can_match(pat, m, args, depth + 1, ctx)
            }),
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_pat_can_match(pat, ty, args, depth + 1, ctx)
            }
            PortableTypeExpr::Wildcard | PortableTypeExpr::Neg(_) => true,
            PortableTypeExpr::Function { .. } => {
                matches!(pat, Pattern::Label(_, _) | Pattern::Record { .. })
            }
            PortableTypeExpr::Named(name, nargs) => {
                if let Pattern::List { head, rest } = pat {
                    if name == "List" && nargs.len() == 1 {
                        return head.iter().all(|e| {
                            self.portable_pat_can_match(&e.item, &nargs[0], args, depth + 1, ctx)
                        }) && rest.as_deref().is_none_or(|r| {
                            self.portable_pat_can_match(&r.item, te, args, depth + 1, ctx)
                        });
                    }
                }
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Int"
                        | "Float"
                        | "Rat"
                        | "Bool"
                        | "String"
                        | "Keyword"
                        | "Bytes"
                        | "F64Array"
                        | "Regex"
                        | "Set"
                        | "Map"
                        | "Never"
                        | "UserData"
                ) {
                    return false;
                }
                if matches!(pat, Pattern::Tuple(_) | Pattern::List { .. })
                    && matches!(
                        name.as_str(),
                        "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                    )
                {
                    return false;
                }
                match self.lookup_canonical_type_def(name) {
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return true;
                        }
                        let resolved =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res =
                            self.portable_pat_can_match(pat, target, &resolved, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    Some(TypeDef::Record(_)) => false,
                    Some(TypeDef::Adt(adt)) => match pat {
                        Pattern::Label(tag, inner_pat) => {
                            if (adt.is_opaque && adt.sealed) || adt.constructors.is_empty() {
                                return true;
                            }
                            match adt.constructors.get(tag) {
                                Some(Some(payload_te)) => {
                                    let resolved =
                                        self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                                    self.portable_pat_can_match(
                                        &inner_pat.item,
                                        payload_te,
                                        &resolved,
                                        depth + 1,
                                        ctx,
                                    )
                                }
                                Some(None) => true,
                                None => false,
                            }
                        }
                        Pattern::Record {
                            name: Some(cname),
                            fields: pat_fields,
                            ..
                        } => {
                            if (adt.is_opaque && adt.sealed) || adt.constructors.is_empty() {
                                return true;
                            }
                            match adt.constructors.get(cname) {
                                Some(Some(PortableTypeExpr::Record {
                                    fields: ctor_fields,
                                    ..
                                })) => {
                                    let resolved =
                                        self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                                    pat_fields.iter().all(|(k, sub_p)| {
                                        ctor_fields
                                            .iter()
                                            .find(|(ck, _)| ck == k)
                                            .is_some_and(|(_, fte)| {
                                                self.portable_pat_can_match(
                                                    &sub_p.item,
                                                    fte,
                                                    &resolved,
                                                    depth + 1,
                                                    ctx,
                                                )
                                            })
                                    })
                                }
                                Some(_) => true,
                                None => false,
                            }
                        }
                        _ => false,
                    },
                    None => match pat {
                        Pattern::Tuple(_) | Pattern::List { .. } => true,
                        Pattern::Label(tag, _) => {
                            let base_name = crate::common::nominal_display_name(name);
                            matches!(
                                (base_name, tag.as_str()),
                                ("Option", "Some" | "None")
                                | ("Result", "Ok" | "Err")
                                | ("Ordering", "LT" | "EQ" | "GT")
                            )
                        }
                        _ => false,
                    },
                }
            }
            PortableTypeExpr::Tuple(ts) => match pat {
                Pattern::Tuple(elems) => {
                    ts.len() == elems.len()
                        && elems.iter().zip(ts.iter()).all(|(e, t)| {
                            self.portable_pat_can_match(&e.item, t, args, depth + 1, ctx)
                        })
                }
                _ => false,
            },
            PortableTypeExpr::List(elem_te) => match pat {
                Pattern::List { head, rest } => {
                    head.iter().all(|e| {
                        self.portable_pat_can_match(&e.item, elem_te, args, depth + 1, ctx)
                    }) && rest.as_deref().is_none_or(|r| {
                        self.portable_pat_can_match(&r.item, te, args, depth + 1, ctx)
                    })
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn rep_overlaps_untagged_record_pattern(
        &self,
        rep: &PortableRepArg,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        ctx: &mut RepWalkCtx,
    ) -> bool {
        match rep {
            PortableRepArg::Ty(t) => {
                self.ty_overlaps_untagged_record_pattern_inner(t, pat_fields, 0, ctx)
            }
            PortableRepArg::Portable(pe) => {
                self.portable_ty_overlaps_record_pattern_inner(pe, &[], pat_fields, 0, ctx)
            }
        }
    }

    fn rep_has_sealed_opaque_record_rep(
        &self,
        rep: &PortableRepArg,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        match rep {
            PortableRepArg::Ty(t) => self.ty_has_sealed_opaque_record_rep(t, 0, ctx),
            PortableRepArg::Portable(pe) => {
                self.portable_has_sealed_opaque_record_rep(pe, &[], 0, ctx)
            }
        }
    }

    fn check_untagged_record_union_overlap_inner(
        &self,
        pat: &Pattern<UniqueSymbol>,
        remaining: &[PortableRepArg],
        span: &Span,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Result<(), Syntax> {
        if remaining.is_empty() {
            return Ok(());
        }
        if depth > REP_WALK_MAX_DEPTH {
            return Err(Syntax::error(
                "Match overlap check exceeded complexity limit",
                span,
            ));
        }
        let members = self.flatten_union_members_for_overlap(remaining, 0, ctx, span)?;
        self.check_untagged_record_union_overlap_flat(pat, &members, span, depth, ctx)
    }

    fn check_untagged_record_union_overlap_flat(
        &self,
        pat: &Pattern<UniqueSymbol>,
        members: &[PortableRepArg],
        span: &Span,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Result<(), Syntax> {
        use crate::compiler::interface::PortableTypeExpr;
        if members.is_empty() {
            return Ok(());
        }
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return Err(Syntax::error(
                "Match overlap check exceeded complexity limit",
                span,
            ));
        }
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => self
                .check_untagged_record_union_overlap_flat(
                    &inner.item,
                    members,
                    span,
                    depth + 1,
                    ctx,
                ),
            Pattern::Or(alts) => {
                for alt in alts {
                    if !pattern_contains_record(&alt.item) {
                        continue;
                    }
                    self.check_untagged_record_union_overlap_flat(
                        &alt.item,
                        members,
                        &alt.span,
                        depth + 1,
                        ctx,
                    )?;
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                let rec_slots: Vec<usize> = elems
                    .iter()
                    .enumerate()
                    .filter_map(|(i, e)| pattern_contains_record(&e.item).then_some(i))
                    .collect();
                if rec_slots.is_empty() {
                    return Ok(());
                }
                let mut slot_cands: Vec<Vec<PortableRepArg>> =
                    (0..rec_slots.len()).map(|_| Vec::new()).collect();
                for m in members {
                    match m {
                        PortableRepArg::Ty(t) => {
                            if let Ty::Tuple(ts) = self.prune_ty_ref(t) {
                                if ts.len() == elems.len()
                                    && elems.iter().zip(ts.iter()).all(|(e, et)| {
                                        self.pat_can_match_ty_conservative_inner(&e.item, et, 0, ctx)
                                    })
                                {
                                    for (pos, &slot_idx) in rec_slots.iter().enumerate() {
                                        let slot_ty = &ts[slot_idx];
                                        if !Self::charge_ty_rep_nodes(slot_ty, ctx) {
                                            return Err(Syntax::error(
                                                "Match overlap check exceeded complexity limit",
                                                span,
                                            ));
                                        }
                                        slot_cands[pos].push(PortableRepArg::Ty(slot_ty.clone()));
                                    }
                                }
                            }
                        }
                        PortableRepArg::Portable(PortableTypeExpr::Tuple(ts))
                            if ts.len() == elems.len()
                                && elems.iter().zip(ts.iter()).all(|(e, et)| {
                                    self.portable_pat_can_match(&e.item, et, &[], 0, ctx)
                                }) =>
                        {
                            for (pos, &slot_idx) in rec_slots.iter().enumerate() {
                                let slot_te = &ts[slot_idx];
                                if !Self::charge_portable_rep_nodes(slot_te, ctx) {
                                    return Err(Syntax::error(
                                        "Match overlap check exceeded complexity limit",
                                        span,
                                    ));
                                }
                                slot_cands[pos]
                                    .push(PortableRepArg::Portable(slot_te.clone()));
                            }
                        }
                        _ => {}
                    }
                }
                for (pos, &slot_idx) in rec_slots.iter().enumerate() {
                    if !slot_cands[pos].is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &elems[slot_idx].item,
                            &slot_cands[pos],
                            &elems[slot_idx].span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let head_has_rec = head.iter().any(|h| pattern_contains_record(&h.item));
                let rest_has_rec = rest
                    .as_deref()
                    .is_some_and(|r| pattern_contains_record(&r.item));
                if !head_has_rec && !rest_has_rec {
                    return Ok(());
                }
                let mut elem_cands = Vec::new();
                let mut list_cands = Vec::new();
                for m in members {
                    match m {
                        PortableRepArg::Ty(t) => {
                            if let Ty::List(elem_ty) = self.prune_ty_ref(t) {
                                if head_has_rec {
                                    if !Self::charge_ty_rep_nodes(elem_ty, ctx) {
                                        return Err(Syntax::error(
                                            "Match overlap check exceeded complexity limit",
                                            span,
                                        ));
                                    }
                                    elem_cands.push(PortableRepArg::Ty((**elem_ty).clone()));
                                }
                                if rest_has_rec {
                                    if !Self::charge_ty_rep_nodes(t, ctx) {
                                        return Err(Syntax::error(
                                            "Match overlap check exceeded complexity limit",
                                            span,
                                        ));
                                    }
                                    list_cands.push(m.clone());
                                }
                            }
                        }
                        PortableRepArg::Portable(list_pe @ PortableTypeExpr::List(elem_te)) => {
                            if head_has_rec {
                                if !Self::charge_portable_rep_nodes(elem_te, ctx) {
                                    return Err(Syntax::error(
                                        "Match overlap check exceeded complexity limit",
                                        span,
                                    ));
                                }
                                elem_cands.push(PortableRepArg::Portable((**elem_te).clone()));
                            }
                            if rest_has_rec {
                                if !Self::charge_portable_rep_nodes(list_pe, ctx) {
                                    return Err(Syntax::error(
                                        "Match overlap check exceeded complexity limit",
                                        span,
                                    ));
                                }
                                list_cands.push(m.clone());
                            }
                        }
                        _ => {}
                    }
                }
                if !elem_cands.is_empty() {
                    for h in head {
                        if !pattern_contains_record(&h.item) {
                            continue;
                        }
                        self.check_untagged_record_union_overlap_inner(
                            &h.item,
                            &elem_cands,
                            &h.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                if rest_has_rec {
                    if let Some(r) = rest {
                        if !list_cands.is_empty() {
                            self.check_untagged_record_union_overlap_inner(
                                &r.item,
                                &list_cands,
                                &r.span,
                                depth + 1,
                                ctx,
                            )?;
                        }
                    }
                }
                Ok(())
            }
            Pattern::Label(tag, inner) => {
                if !pattern_contains_record(&inner.item) {
                    return Ok(());
                }
                let mut payload_cands = Vec::new();
                for m in members {
                    match m {
                        PortableRepArg::Ty(t) => match self.prune_ty_ref(t) {
                            Ty::Named(adt_name, args) => {
                                if let Some(TypeDef::Adt(adt)) =
                                    self.lookup_canonical_type_def(adt_name)
                                {
                                    if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                        let Some(rep_args) = Self::rep_args_from_tys(args, ctx)
                                        else {
                                            return Err(Syntax::error(
                                                "Match overlap check exceeded complexity limit",
                                                span,
                                            ));
                                        };
                                        payload_cands.push(self.resolve_portable_rep_arg(
                                            payload_te,
                                            &rep_args,
                                            0,
                                            ctx,
                                        ));
                                    }
                                }
                            }
                            Ty::Variant(row) => {
                                let (fields, _) = self.flatten_field_row(row);
                                if let Some(pty) = fields.get(tag) {
                                    if !Self::charge_ty_rep_nodes(pty, ctx) {
                                        return Err(Syntax::error(
                                            "Match overlap check exceeded complexity limit",
                                            span,
                                        ));
                                    }
                                    payload_cands.push(PortableRepArg::Ty(pty.clone()));
                                }
                            }
                            _ => {}
                        },
                        PortableRepArg::Portable(PortableTypeExpr::Named(adt_name, nargs)) => {
                            if let Some(TypeDef::Adt(adt)) =
                                self.lookup_canonical_type_def(adt_name)
                            {
                                if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                    let rep_args =
                                        self.resolve_portable_rep_args(nargs, &[], 0, ctx);
                                    payload_cands.push(self.resolve_portable_rep_arg(
                                        payload_te,
                                        &rep_args,
                                        0,
                                        ctx,
                                    ));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if !payload_cands.is_empty() {
                    self.check_untagged_record_union_overlap_inner(
                        &inner.item,
                        &payload_cands,
                        &inner.span,
                        depth + 1,
                        ctx,
                    )?;
                }
                Ok(())
            }
            Pattern::Record {
                name: Some(pat_rec_name),
                fields: pat_fields,
                ..
            } => {
                // Struct-variant ADT constructors carry a runtime tag (`Data::Label`)
                // and are distinguishable at their own level, but their field
                // subpatterns can still match nested untagged record unions.
                if self.is_struct_variant_ctor(pat_rec_name) {
                    for (fname, sub_pat) in pat_fields {
                        if !pattern_contains_record(&sub_pat.item) {
                            continue;
                        }
                        let mut field_cands = Vec::new();
                        for m in members {
                            match m {
                                PortableRepArg::Ty(t) => {
                                    if let Ty::Named(adt_name, args) = self.prune_ty_ref(t) {
                                        if let Some(TypeDef::Adt(adt)) =
                                            self.lookup_canonical_type_def(adt_name)
                                        {
                                            if let Some(Some(PortableTypeExpr::Record {
                                                fields: ctor_fields,
                                                ..
                                            })) = adt.constructors.get(pat_rec_name)
                                            {
                                                if let Some((_, fte)) =
                                                    ctor_fields.iter().find(|(k, _)| k == fname)
                                                {
                                                    let Some(rep_args) =
                                                        Self::rep_args_from_tys(args, ctx)
                                                    else {
                                                        return Err(Syntax::error(
                                                            "Match overlap check exceeded complexity limit",
                                                            span,
                                                        ));
                                                    };
                                                    field_cands.push(
                                                        self.resolve_portable_rep_arg(
                                                            fte,
                                                            &rep_args,
                                                            0,
                                                            ctx,
                                                        ),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                PortableRepArg::Portable(PortableTypeExpr::Named(
                                    adt_name,
                                    nargs,
                                )) => {
                                    if let Some(TypeDef::Adt(adt)) =
                                        self.lookup_canonical_type_def(adt_name)
                                    {
                                        if let Some(Some(PortableTypeExpr::Record {
                                            fields: ctor_fields,
                                            ..
                                        })) = adt.constructors.get(pat_rec_name)
                                        {
                                            if let Some((_, fte)) =
                                                ctor_fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let rep_args = self.resolve_portable_rep_args(
                                                    nargs,
                                                    &[],
                                                    0,
                                                    ctx,
                                                );
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if !field_cands.is_empty() {
                            self.check_untagged_record_union_overlap_inner(
                                &sub_pat.item,
                                &field_cands,
                                &sub_pat.span,
                                depth + 1,
                                ctx,
                            )?;
                        }
                    }
                    return Ok(());
                }
                if !matches!(
                    self.scopes.type_defs.get(pat_rec_name),
                    Some(TypeDef::Record(_))
                ) {
                    return Ok(());
                }
                if members.len() > 1 {
                    for other in members {
                        let is_self_nominal = match other {
                            PortableRepArg::Ty(t) => matches!(
                                self.prune_ty_ref(t),
                                Ty::Named(on, _)
                                    if self.pat_record_matches_named(Some(pat_rec_name), on)
                            ),
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, _)) => {
                                self.pat_record_matches_named(Some(pat_rec_name), on)
                            }
                            _ => false,
                        };
                        if is_self_nominal {
                            continue;
                        }
                        if self.rep_overlaps_untagged_record_pattern(other, pat_fields, ctx) {
                            let other_disp = self.display_rep_arg(other);
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot distinguish nominal record `{}` from `{}` in union `match`: records have no runtime type tag and all matched fields overlap",
                                    pat_rec_name, other_disp
                                ),
                                span,
                            )
                            .with_hint(format!(
                                "wrap overlapping records in a tagged `type` variant (e.g. `type Value = | A {} | B {}`) or include a distinguishing field",
                                pat_rec_name, other_disp
                            )));
                        }
                    }
                }
                // Recurse into field subpatterns of matching nominal record members.
                for (fname, sub_pat) in pat_fields {
                    if !pattern_contains_record(&sub_pat.item) {
                        continue;
                    }
                    let mut field_cands = Vec::new();
                    for m in members {
                        match m {
                            PortableRepArg::Ty(t) => {
                                if let Ty::Named(on, args) = self.prune_ty_ref(t) {
                                    if self.pat_record_matches_named(Some(pat_rec_name), on) {
                                        if let Some(TypeDef::Record(rdef)) =
                                            self.lookup_canonical_type_def(on)
                                        {
                                            if let Some((_, fte)) =
                                                rdef.fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let Some(rep_args) =
                                                    Self::rep_args_from_tys(args, ctx)
                                                else {
                                                    return Err(Syntax::error(
                                                        "Match overlap check exceeded complexity limit",
                                                        span,
                                                    ));
                                                };
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, nargs))
                                if self.pat_record_matches_named(Some(pat_rec_name), on) =>
                            {
                                if let Some(TypeDef::Record(rdef)) =
                                    self.lookup_canonical_type_def(on)
                                {
                                    if let Some((_, fte)) =
                                        rdef.fields.iter().find(|(k, _)| k == fname)
                                    {
                                        let rep_args = self.resolve_portable_rep_args(
                                            nargs,
                                            &[],
                                            0,
                                            ctx,
                                        );
                                        field_cands.push(self.resolve_portable_rep_arg(
                                            fte,
                                            &rep_args,
                                            0,
                                            ctx,
                                        ));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !field_cands.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &sub_pat.item,
                            &field_cands,
                            &sub_pat.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            Pattern::Record {
                name: None,
                fields: pat_fields,
                ..
            } => {
                if members.len() > 1 {
                    for m in members {
                        if self.rep_has_sealed_opaque_record_rep(m, ctx) {
                            let m_disp = self.display_rep_arg(m);
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot match unqualified record pattern against union containing sealed opaque type `{}`: records have no runtime type tag and matching `{{ ... }}` would pierce encapsulation",
                                    m_disp
                                ),
                                span,
                            )
                            .with_hint(
                                "wrap union members in a tagged `type` variant instead of matching raw record patterns against a sealed opaque type",
                            ));
                        }
                    }
                    let overlapping: Vec<&PortableRepArg> = members
                        .iter()
                        .filter(|m| self.rep_overlaps_untagged_record_pattern(m, pat_fields, ctx))
                        .collect();
                    if overlapping.len() > 1 {
                        let first_disp = self.display_rep_arg(overlapping[0]);
                        let second_disp = self.display_rep_arg(overlapping[1]);
                        return Err(Syntax::error(
                            &format!(
                                "Cannot distinguish `{}` from `{}` with an unqualified record pattern in union `match`: records have no runtime type tag and matched fields overlap",
                                first_disp, second_disp
                            ),
                            span,
                        )
                        .with_hint(
                            "wrap overlapping record union members in a tagged `type` variant or include a distinguishing field",
                        ));
                    }
                }
                // Recurse into field subpatterns for structural/nominal record members.
                for (fname, sub_pat) in pat_fields {
                    if !pattern_contains_record(&sub_pat.item) {
                        continue;
                    }
                    let mut field_cands = Vec::new();
                    for m in members {
                        match m {
                            PortableRepArg::Ty(t) => match self.prune_ty_ref(t) {
                                Ty::Record(row) => {
                                    let (rec_fields, _) = self.flatten_field_row(row);
                                    if let Some(fty) = rec_fields.get(fname) {
                                        if !Self::charge_ty_rep_nodes(fty, ctx) {
                                            return Err(Syntax::error(
                                                "Match overlap check exceeded complexity limit",
                                                span,
                                            ));
                                        }
                                        field_cands.push(PortableRepArg::Ty(fty.clone()));
                                    }
                                }
                                Ty::Named(on, args) => {
                                    if let Some(TypeDef::Record(rdef)) =
                                        self.lookup_canonical_type_def(on)
                                    {
                                        if !(rdef.is_opaque && rdef.sealed) {
                                            if let Some((_, fte)) =
                                                rdef.fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let Some(rep_args) =
                                                    Self::rep_args_from_tys(args, ctx)
                                                else {
                                                    return Err(Syntax::error(
                                                        "Match overlap check exceeded complexity limit",
                                                        span,
                                                    ));
                                                };
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            },
                            PortableRepArg::Portable(PortableTypeExpr::Record {
                                fields: rec_fields,
                                ..
                            }) => {
                                if let Some((_, fte)) =
                                    rec_fields.iter().find(|(k, _)| k == fname)
                                {
                                    if !Self::charge_portable_rep_nodes(fte, ctx) {
                                        return Err(Syntax::error(
                                            "Match overlap check exceeded complexity limit",
                                            span,
                                        ));
                                    }
                                    field_cands.push(PortableRepArg::Portable(fte.clone()));
                                }
                            }
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, nargs)) => {
                                if let Some(TypeDef::Record(rdef)) =
                                    self.lookup_canonical_type_def(on)
                                {
                                    if !(rdef.is_opaque && rdef.sealed) {
                                        if let Some((_, fte)) =
                                            rdef.fields.iter().find(|(k, _)| k == fname)
                                        {
                                            let rep_args = self.resolve_portable_rep_args(
                                                nargs,
                                                &[],
                                                0,
                                                ctx,
                                            );
                                            field_cands.push(self.resolve_portable_rep_arg(
                                                fte,
                                                &rep_args,
                                                0,
                                                ctx,
                                            ));
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !field_cands.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &sub_pat.item,
                            &field_cands,
                            &sub_pat.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn ty_overlaps_untagged_record_pattern_metered(
        &self,
        ty: &Ty,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
    ) -> (bool, usize) {
        let mut ctx = RepWalkCtx::new();
        let hit = self.ty_overlaps_untagged_record_pattern_inner(ty, pat_fields, 0, &mut ctx);
        (hit, ctx.consumed_steps(REP_WALK_BUDGET))
    }

    fn ty_exact_lit_outcome_metered(&self, ty: &Ty, lit: ExactLitRef<'_>) -> (bool, usize) {
        let mut ctx = RepWalkCtx::new();
        let hit = self.ty_exact_lit_outcome_inner(ty, lit, 0, &mut ctx).0;
        (hit, ctx.consumed_steps(REP_WALK_BUDGET))
    }

    pub(in crate::compiler::unify) fn ty_pred_outcome_metered(
        &self,
        ty: &Ty,
        pred: TypePred,
    ) -> (bool, usize) {
        let mut ctx = RepWalkCtx::new();
        let hit = self.ty_pred_outcome_inner(ty, pred, 0, &mut ctx).0;
        (hit, ctx.consumed_steps(REP_WALK_BUDGET))
    }

    fn ty_overlaps_untagged_record_pattern_inner(
        &self,
        ty: &Ty,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match self.prune_ty_ref(ty) {
            Ty::Named(on, args) => match self.lookup_canonical_type_def(on) {
                Some(TypeDef::Record(orec)) => {
                    if orec.is_opaque && orec.sealed {
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    pat_fields.iter().all(|(k, sub_p)| {
                        if !ctx.tick() {
                            return true;
                        }
                        orec.fields.iter().find(|(ok, _)| ok == k).is_some_and(|(_, fte)| {
                            self.portable_pat_can_match(&sub_p.item, fte, &rep_args, depth + 1, ctx)
                        })
                    })
                }
                Some(TypeDef::Adt(_)) => false,
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_ty_overlaps_record_pattern_inner(
                        target,
                        &rep_args,
                        pat_fields,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    res
                }
                None => {
                    let base_name = crate::common::nominal_display_name(on);
                    !matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                    )
                }
            },
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(row);
                pat_fields.iter().all(|(k, sub_p)| {
                    if !ctx.tick() {
                        return true;
                    }
                    match fields.get(k) {
                        Some(fty) => self.pat_can_match_ty_conservative_inner(
                            &sub_p.item,
                            fty,
                            depth + 1,
                            ctx,
                        ),
                        None => tail.is_some(),
                    }
                })
            }
            Ty::Union(ms) => ms.iter().any(|m| {
                self.ty_overlaps_untagged_record_pattern_inner(m, pat_fields, depth + 1, ctx)
            }),
            Ty::Intersection(ms) => {
                ms.is_empty()
                    || ms.iter().all(|m| {
                        self.ty_overlaps_untagged_record_pattern_inner(
                            m,
                            pat_fields,
                            depth + 1,
                            ctx,
                        )
                    })
            }
            Ty::Neg(_) | Ty::Var(_) | Ty::Skolem(_, _) => true,
            _ => false,
        }
    }

    fn portable_ty_overlaps_record_pattern_inner(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match te {
            PortableTypeExpr::Record { fields, open } => {
                pat_fields.iter().all(|(k, sub_p)| {
                    if !ctx.tick() {
                        return true;
                    }
                    match fields.iter().find(|(ok, _)| ok == k) {
                        Some((_, fte)) => {
                            self.portable_pat_can_match(&sub_p.item, fte, args, depth + 1, ctx)
                        }
                        None => *open,
                    }
                })
            }
            PortableTypeExpr::Named(name, nargs) => {
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Int"
                        | "Float"
                        | "Rat"
                        | "Bool"
                        | "String"
                        | "Keyword"
                        | "Bytes"
                        | "F64Array"
                        | "Regex"
                        | "Set"
                        | "Map"
                        | "Never"
                        | "UserData"
                        | "Option"
                        | "Result"
                        | "Ordering"
                        | "Json"
                        | "II"
                        | "Tcp-Read"
                ) {
                    return false;
                }
                match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Record(orec)) => {
                        if orec.is_opaque && orec.sealed {
                            return true;
                        }
                        let resolved =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        pat_fields.iter().all(|(k, sub_p)| {
                            if !ctx.tick() {
                                return true;
                            }
                            orec.fields.iter().find(|(ok, _)| ok == k).is_some_and(|(_, fte)| {
                                self.portable_pat_can_match(
                                    &sub_p.item,
                                    fte,
                                    &resolved,
                                    depth + 1,
                                    ctx,
                                )
                            })
                        })
                    }
                    Some(TypeDef::Adt(_)) => false,
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return true;
                        }
                        let resolved =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_ty_overlaps_record_pattern_inner(
                            target,
                            &resolved,
                            pat_fields,
                            depth + 1,
                            ctx,
                        );
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    None => true,
                }
            }
            PortableTypeExpr::Union(ms) => ms.iter().any(|m| {
                self.portable_ty_overlaps_record_pattern_inner(m, args, pat_fields, depth + 1, ctx)
            }),
            PortableTypeExpr::Intersection(ms) => {
                ms.is_empty()
                    || ms.iter().all(|m| {
                        self.portable_ty_overlaps_record_pattern_inner(
                            m,
                            args,
                            pat_fields,
                            depth + 1,
                            ctx,
                        )
                    })
            }
            PortableTypeExpr::Neg(_) | PortableTypeExpr::Wildcard => true,
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_overlaps_record_pattern_inner(ty, args, pat_fields, depth + 1, ctx)
            }
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.ty_overlaps_untagged_record_pattern_inner(t, pat_fields, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_overlaps_record_pattern_inner(
                        pe,
                        &[],
                        pat_fields,
                        depth + 1,
                        ctx,
                    )
                }
                None => true,
            },
            _ => false,
        }
    }

    pub(super) fn pat_record_matches_named(
        &self,
        pat_rec_name: Option<&str>,
        ty_name: &str,
    ) -> bool {
        let Some(pn) = pat_rec_name else {
            return false;
        };
        if let Some(def) = self.scopes.type_defs.get(pn) {
            self.named_types_match(def.qualified_name(), ty_name)
        } else if let Some(adt_name) = self.scopes.ctor_to_adt.get(pn) {
            if let Some(def @ TypeDef::Adt(adt)) = self.scopes.type_defs.get(adt_name) {
                if adt.constructors.contains_key(pn) {
                    return self.named_types_match(def.qualified_name(), ty_name);
                }
            }
            self.named_types_match(pn, ty_name)
        } else {
            self.named_types_match(pn, ty_name)
        }
    }

    /// Returns the sorted indices into `remaining` of members structurally
    /// compatible with `pat`, returning `Ok(None)` only for wildcard, symbol,
    /// or unclassified patterns. Performs zero `Ty` clones and meters every
    /// visited `(pat, member)` pair plus its `RepWalkCtx` ticks against
    /// `MAX_UNIFY_STEPS`.
    pub(in crate::compiler::unify) fn filter_union_indices_for_pattern(
        &mut self,
        remaining: &[Ty],
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<Option<Vec<usize>>, Syntax> {
        if crate::compiler::unify::infer_effects::is_unconditional_wildcard(pat) {
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                1,
                "Type inference exceeded unification complexity limit while filtering union pattern",
                span,
            )?;
            return Ok(None);
        }
        let mut matched = vec![false; remaining.len()];
        let mut unmatched: Vec<usize> = (0..remaining.len()).collect();
        let classified = self.filter_union_for_pattern_mask(
            remaining,
            pat,
            &mut matched,
            &mut unmatched,
            span,
        )?;
        if !classified {
            return Ok(None);
        }
        let matched_count = remaining.len().saturating_sub(unmatched.len());
        let mut indices = Vec::with_capacity(matched_count);
        for (idx, is_hit) in matched.into_iter().enumerate() {
            if is_hit {
                indices.push(idx);
            }
        }
        Ok(Some(indices))
    }

    /// Filters `remaining` union members to those structurally compatible with
    /// `pat`, returning `Ok(None)` only for wildcard/symbol/unclassified
    /// patterns. Pre-charges cloned `Ty` nodes before allocating the result.
    pub(in crate::compiler::unify) fn filter_union_for_pattern(
        &mut self,
        remaining: &[Ty],
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<Option<Vec<Ty>>, Syntax> {
        let Some(indices) = self.filter_union_indices_for_pattern(remaining, pat, span)? else {
            return Ok(None);
        };
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let cap = rem.saturating_add(1);
        let mut clone_cost = 0usize;
        for &idx in &indices {
            clone_cost = clone_cost.saturating_add(
                crate::compiler::unify::cost::ty_cost_capped(
                    &remaining[idx],
                    cap.saturating_sub(clone_cost),
                ),
            );
            if clone_cost >= cap {
                break;
            }
        }
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            clone_cost,
            "Type inference exceeded unification complexity limit while filtering union pattern",
            span,
        )?;
        let mut out = Vec::with_capacity(indices.len());
        for idx in indices {
            out.push(remaining[idx].clone());
        }
        Ok(Some(out))
    }

    fn filter_union_for_pattern_mask(
        &mut self,
        remaining: &[Ty],
        pat: &Pattern<UniqueSymbol>,
        matched: &mut [bool],
        unmatched: &mut Vec<usize>,
        span: &Span,
    ) -> Result<bool, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while filtering union pattern";
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            LIMIT_MSG,
            span,
        )?;
        match pat {
            Pattern::Record {
                name: Some(cname), ..
            } if self.is_struct_variant_ctor(cname) => {
                let mut write = 0usize;
                for read in 0..unmatched.len() {
                    let idx = unmatched[read];
                    let (hits, ticks) =
                        self.pat_can_match_ty_conservative_metered(pat, &remaining[idx]);
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(ticks),
                        LIMIT_MSG,
                        span,
                    )?;
                    if hits {
                        matched[idx] = true;
                    } else {
                        unmatched[write] = idx;
                        write += 1;
                    }
                }
                unmatched.truncate(write);
                Ok(true)
            }
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => {
                let mut write = 0usize;
                for read in 0..unmatched.len() {
                    let idx = unmatched[read];
                    let m = &remaining[idx];
                    let (hits, ticks) = match self.prune_ty_ref(m) {
                        Ty::Named(n, _) => {
                            if self.pat_record_matches_named(pat_rec_name.as_deref(), n) {
                                (true, 0)
                            } else {
                                self.ty_overlaps_untagged_record_pattern_metered(m, pat_fields)
                            }
                        }
                        Ty::Record(_)
                        | Ty::Union(_)
                        | Ty::Intersection(_)
                        | Ty::Neg(_)
                        | Ty::Var(_)
                        | Ty::Skolem(_, _) => {
                            self.ty_overlaps_untagged_record_pattern_metered(m, pat_fields)
                        }
                        _ => (false, 0),
                    };
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(ticks),
                        LIMIT_MSG,
                        span,
                    )?;
                    if hits {
                        matched[idx] = true;
                    } else {
                        unmatched[write] = idx;
                        write += 1;
                    }
                }
                unmatched.truncate(write);
                Ok(true)
            }
            Pattern::Tuple(_) | Pattern::Label(_, _) | Pattern::List { .. } => {
                let mut write = 0usize;
                for read in 0..unmatched.len() {
                    let idx = unmatched[read];
                    let (hits, ticks) =
                        self.pat_can_match_ty_conservative_metered(pat, &remaining[idx]);
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(ticks),
                        LIMIT_MSG,
                        span,
                    )?;
                    if hits {
                        matched[idx] = true;
                    } else {
                        unmatched[write] = idx;
                        write += 1;
                    }
                }
                unmatched.truncate(write);
                Ok(true)
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.filter_union_for_pattern_mask(remaining, &inner.item, matched, unmatched, span)
            }
            Pattern::Or(alts) => {
                for alt in alts {
                    if !remaining.is_empty() && unmatched.is_empty() {
                        break;
                    }
                    if !self.filter_union_for_pattern_mask(
                        remaining,
                        &alt.item,
                        matched,
                        unmatched,
                        span,
                    )? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            other => {
                if let Some(ex) = pattern_exact_lit(other) {
                    let mut write = 0usize;
                    for read in 0..unmatched.len() {
                        let idx = unmatched[read];
                        let (hits, ticks) = self.ty_exact_lit_outcome_metered(&remaining[idx], ex);
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1usize.saturating_add(ticks),
                            LIMIT_MSG,
                            span,
                        )?;
                        if hits {
                            matched[idx] = true;
                        } else {
                            unmatched[write] = idx;
                            write += 1;
                        }
                    }
                    unmatched.truncate(write);
                    Ok(true)
                } else if let Some(pred) = pattern_type_pred(other) {
                    let mut write = 0usize;
                    for read in 0..unmatched.len() {
                        let idx = unmatched[read];
                        let (hits, ticks) = self.ty_pred_outcome_metered(&remaining[idx], pred);
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1usize.saturating_add(ticks),
                            LIMIT_MSG,
                            span,
                        )?;
                        if hits {
                            matched[idx] = true;
                        } else {
                            unmatched[write] = idx;
                            write += 1;
                        }
                    }
                    unmatched.truncate(write);
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
        }
    }

    fn charge_ty_refs_clone_cost(
        &mut self,
        tys: &[&Ty],
        limit_msg: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let cap = rem.saturating_add(1);
        let mut cost = 0usize;
        for t in tys {
            cost = cost.saturating_add(crate::compiler::unify::cost::ty_cost_capped(
                t,
                cap.saturating_sub(cost),
            ));
            if cost >= cap {
                break;
            }
        }
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            cost,
            limit_msg,
            span,
        )
    }

    fn clone_ty_refs_union(
        &mut self,
        tys: &[&Ty],
        limit_msg: &str,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.charge_ty_refs_clone_cost(tys, limit_msg, span)?;
        Ok(Ty::union(tys.iter().map(|t| (*t).clone()).collect()))
    }

    fn collect_record_row_wanted_fields<'a>(
        &'a self,
        mut row: &'a FieldRow,
        wanted: &HashSet<&str>,
        steps: &mut usize,
        cap: usize,
    ) -> Result<BTreeMap<&'a str, &'a Ty>, ()> {
        let mut out: BTreeMap<&'a str, &'a Ty> = BTreeMap::new();
        loop {
            *steps = steps.saturating_add(1);
            if *steps >= cap {
                return Err(());
            }
            match row {
                FieldRow::Empty => return Ok(out),
                FieldRow::Extend { label, ty, tail } => {
                    *steps = steps.saturating_add(
                        crate::compiler::unify::cost::str_cost(label).saturating_sub(1),
                    );
                    if *steps >= cap {
                        return Err(());
                    }
                    if wanted.contains(label.as_str()) {
                        out.entry(label.as_str()).or_insert(ty.as_ref());
                    }
                    row = tail;
                }
                FieldRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                    Some(crate::compiler::unify::RowVarState::LinkField(next)) => row = next,
                    _ => return Ok(out),
                },
            }
        }
    }

    /// Synthesizes a structural target type when multiple union members match a
    /// structural pattern (e.g., `(Int, Int) | (Int, String)` matched by `(a, b)`
    /// yields `(Int, Int | String)`; `{ a: Int } | { a: String }` matched by `{ a }`
    /// yields `{ a: Int | String | r }`; `[Int] | [String]` matched by `[h, ..t]`
    /// yields `[Int | String]`).
    ///
    /// Only synthesizes a structural target when EVERY member in `matched` is
    /// transparently projected; if any member is an unprojected or sealed
    /// `Ty::Named`, returns `Ty::union(...)` so `bind_pattern`
    /// cleanly rejects unsound destructuring instead of erasing the opaque member.
    /// Pre-charges every cloned `Ty` node against `self.limits.unify_steps`.
    pub(in crate::compiler::unify) fn synthesize_pattern_target_ty(
        &mut self,
        matched: &[Ty],
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let refs: Vec<&Ty> = matched.iter().collect();
        self.synthesize_pattern_target_ty_refs(&refs, pat, span)
    }

    pub(in crate::compiler::unify) fn synthesize_pattern_target_ty_refs(
        &mut self,
        matched: &[&Ty],
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while synthesizing match target type";
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            LIMIT_MSG,
            span,
        )?;
        if matched.len() == 1 {
            self.charge_ty_refs_clone_cost(matched, LIMIT_MSG, span)?;
            return Ok(matched[0].clone());
        }
        match pat {
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => {
                if pat_rec_name.is_some() {
                    return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                }
                let wanted: HashSet<&str> = pat_fields.iter().map(|(k, _)| k.as_str()).collect();
                let mut projected: Vec<BTreeMap<String, Ty>> = Vec::with_capacity(matched.len());
                for &m in matched {
                    enum RecMember {
                        Structural,
                        Named(usize, Option<(String, Vec<Ty>)>),
                        Other,
                    }
                    let member_kind = match self.prune_ty_ref(m) {
                        Ty::Record(_) => RecMember::Structural,
                        Ty::Named(n, args) => {
                            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            let cap = rem.saturating_add(1);
                            let mut cost = crate::compiler::unify::cost::str_cost(n);
                            for a in args {
                                if cost >= cap {
                                    break;
                                }
                                cost = cost.saturating_add(
                                    crate::compiler::unify::cost::ty_cost_capped(
                                        a,
                                        cap.saturating_sub(cost),
                                    ),
                                );
                            }
                            let owned = if cost > rem {
                                None
                            } else {
                                Some((n.clone(), args.clone()))
                            };
                            RecMember::Named(cost, owned)
                        }
                        _ => RecMember::Other,
                    };
                    match member_kind {
                        RecMember::Structural => {
                            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            let cap = rem.saturating_add(1);
                            let mut steps = 0usize;
                            let extracted: Result<BTreeMap<String, Ty>, ()> = (|| {
                                let Ty::Record(row) = self.prune_ty_ref(m) else {
                                    return Ok(BTreeMap::new());
                                };
                                let refs = self.collect_record_row_wanted_fields(
                                    row, &wanted, &mut steps, cap,
                                )?;
                                let mut owned = BTreeMap::new();
                                for (k, fty) in refs {
                                    let fcost = crate::compiler::unify::cost::str_cost(k)
                                        .saturating_add(
                                            crate::compiler::unify::cost::ty_cost_capped(
                                                fty,
                                                cap.saturating_sub(steps),
                                            ),
                                        );
                                    steps = steps.saturating_add(fcost);
                                    if steps >= cap {
                                        return Err(());
                                    }
                                    owned.insert(k.to_string(), fty.clone());
                                }
                                Ok(owned)
                            })();
                            match extracted {
                                Ok(rec_fields) => {
                                    crate::compiler::unify::cost::charge_unify_steps(
                                        &mut self.limits.unify_steps,
                                        steps,
                                        LIMIT_MSG,
                                        span,
                                    )?;
                                    projected.push(rec_fields);
                                }
                                Err(()) => {
                                    return crate::compiler::unify::cost::charge_unify_steps(
                                        &mut self.limits.unify_steps,
                                        cap,
                                        LIMIT_MSG,
                                        span,
                                    )
                                    .map(|()| Ty::Never);
                                }
                            }
                        }
                        RecMember::Named(cost, owned_opt) => {
                            crate::compiler::unify::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                cost,
                                LIMIT_MSG,
                                span,
                            )?;
                            let Some((n, args)) = owned_opt else {
                                return Ok(Ty::Never);
                            };
                            if self.limits.resolve_type_budget == 0 {
                                return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                            }
                            if let Ok(Some((rec_fields, false))) =
                                self.resolve_named_record_fields(&n, &args, span)
                            {
                                projected.push(rec_fields);
                            } else {
                                return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                            }
                        }
                        RecMember::Other => {
                            return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                        }
                    }
                }
                let mut combined_fields = BTreeMap::new();
                for (k, _) in pat_fields {
                    let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cap = rem.saturating_add(1);
                    let mut col_cost = crate::compiler::unify::cost::str_cost(k);
                    for rec_fields in &projected {
                        if col_cost >= cap {
                            break;
                        }
                        if let Some(ft) = rec_fields.get(k) {
                            col_cost = col_cost.saturating_add(
                                crate::compiler::unify::cost::ty_cost_capped(
                                    ft,
                                    cap.saturating_sub(col_cost),
                                ),
                            );
                        } else {
                            col_cost = col_cost.saturating_add(1);
                        }
                    }
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        col_cost,
                        LIMIT_MSG,
                        span,
                    )?;
                    let mut vals = Vec::with_capacity(projected.len());
                    for rec_fields in &projected {
                        if let Some(ft) = rec_fields.get(k) {
                            vals.push(ft.clone());
                        } else {
                            vals.push(self.fresh_ty_var(VarKind::Any));
                        }
                    }
                    if !vals.is_empty() {
                        combined_fields.insert(k.clone(), Ty::union(vals));
                    }
                }
                let tail = Some(self.fresh_field_row_var());
                Ok(Ty::Record(FieldRow::from_fields(combined_fields, tail)))
            }
            Pattern::Tuple(elems) => {
                let arity = elems.len();
                let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap = rem.saturating_add(1);
                let mut all_tuples = true;
                let mut clone_cost = 0usize;
                for &m in matched {
                    match self.prune_ty_ref(m) {
                        Ty::Tuple(ts) if ts.len() == arity => {
                            for elem in ts {
                                clone_cost = clone_cost.saturating_add(
                                    crate::compiler::unify::cost::ty_cost_capped(
                                        elem,
                                        cap.saturating_sub(clone_cost),
                                    ),
                                );
                                if clone_cost >= cap {
                                    break;
                                }
                            }
                        }
                        _ => {
                            all_tuples = false;
                            break;
                        }
                    }
                    if clone_cost >= cap {
                        break;
                    }
                }
                if !all_tuples {
                    return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                }
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    clone_cost.max(1),
                    LIMIT_MSG,
                    span,
                )?;
                let mut slots = Vec::with_capacity(arity);
                for i in 0..arity {
                    let mut col = Vec::with_capacity(matched.len());
                    for &m in matched {
                        if let Ty::Tuple(ts) = self.prune_ty_ref(m) {
                            col.push(ts[i].clone());
                        }
                    }
                    slots.push(Ty::union(col));
                }
                Ok(Ty::Tuple(slots))
            }
            Pattern::List { .. } => {
                let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap = rem.saturating_add(1);
                let mut all_lists = true;
                let mut clone_cost = 0usize;
                for &m in matched {
                    match self.prune_ty_ref(m) {
                        Ty::List(e) => {
                            clone_cost = clone_cost.saturating_add(
                                crate::compiler::unify::cost::ty_cost_capped(
                                    e,
                                    cap.saturating_sub(clone_cost),
                                ),
                            );
                        }
                        _ => {
                            all_lists = false;
                            break;
                        }
                    }
                    if clone_cost >= cap {
                        break;
                    }
                }
                if !all_lists {
                    return self.clone_ty_refs_union(matched, LIMIT_MSG, span);
                }
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    clone_cost.max(1),
                    LIMIT_MSG,
                    span,
                )?;
                let mut elem_tys = Vec::with_capacity(matched.len());
                for &m in matched {
                    if let Ty::List(e) = self.prune_ty_ref(m) {
                        elem_tys.push((**e).clone());
                    }
                }
                Ok(Ty::List(Box::new(Ty::union(elem_tys))))
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.synthesize_pattern_target_ty_refs(matched, &inner.item, span)
            }
            Pattern::Or(_) => self.clone_ty_refs_union(matched, LIMIT_MSG, span),
            _ => self.clone_ty_refs_union(matched, LIMIT_MSG, span),
        }
    }

    fn cow_vec_replace(
        &mut self,
        owned: &mut Option<Vec<Ty>>,
        src: &[Ty],
        idx: usize,
        next: Ty,
        limit_msg: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        if owned.is_none() {
            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let mut copy_cost = 1usize;
            for (i, sib) in src.iter().enumerate() {
                if i == idx {
                    continue;
                }
                copy_cost = copy_cost.saturating_add(crate::compiler::unify::cost::ty_cost_capped(
                    sib,
                    rem.saturating_add(1).saturating_sub(copy_cost),
                ));
                if copy_cost > rem {
                    break;
                }
            }
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                copy_cost,
                limit_msg,
                span,
            )?;
            let mut cloned = Vec::with_capacity(src.len());
            for (i, sib) in src.iter().enumerate() {
                if i == idx {
                    cloned.push(Ty::Never);
                } else {
                    cloned.push(sib.clone());
                }
            }
            *owned = Some(cloned);
        }
        if let Some(vec_mut) = owned.as_mut() {
            vec_mut[idx] = next;
        }
        Ok(())
    }

    fn prune_ty_for_pattern<'a>(
        &mut self,
        ty: &'a Ty,
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<alloc::borrow::Cow<'a, Ty>, Syntax> {
        Ok(match self.prune_ty_for_pattern_cow(ty, pat, span)? {
            Some(owned) => alloc::borrow::Cow::Owned(owned),
            None => alloc::borrow::Cow::Borrowed(ty),
        })
    }

    /// Borrow-only copy-on-write structural pruner for exact pattern-domain
    /// narrowing: inspects `self.prune_ty_ref(ty)` without cloning and returns
    /// `Ok(None)` whenever no `TyVarState::Link` was dereferenced at any
    /// pattern-inspected position.
    fn prune_ty_for_pattern_cow(
        &mut self,
        ty: &Ty,
        pat: &Pattern<UniqueSymbol>,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while pruning type for pattern";
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            LIMIT_MSG,
            span,
        )?;
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => Ok(None),
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.prune_ty_for_pattern_cow(ty, &inner.item, span)
            }
            _ => {
                if matches!(ty, Ty::Var(_)) {
                    if matches!(self.prune_ty_ref(ty), Ty::Var(_)) {
                        return Ok(None);
                    }
                    let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cost = crate::compiler::unify::cost::ty_cost_capped(
                        self.prune_ty_ref(ty),
                        rem.saturating_add(1),
                    );
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        cost,
                        LIMIT_MSG,
                        span,
                    )?;
                    let expanded = self.prune_ty(ty);
                    return match self.prune_ty_for_pattern_cow(&expanded, pat, span)? {
                        Some(deeper) => Ok(Some(deeper)),
                        None => Ok(Some(expanded)),
                    };
                }
                match pat {
                    Pattern::Or(alts) => match ty {
                        Ty::Union(members) => {
                            let mut unpruned: Vec<usize> = Vec::new();
                            for (idx, m) in members.iter().enumerate() {
                                crate::compiler::unify::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    1,
                                    LIMIT_MSG,
                                    span,
                                )?;
                                if ty_has_direct_var(m) {
                                    unpruned.push(idx);
                                }
                            }
                            let mut owned_members: Option<Vec<Ty>> = None;
                            for alt in alts {
                                crate::compiler::unify::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    1,
                                    LIMIT_MSG,
                                    span,
                                )?;
                                if unpruned.is_empty() {
                                    break;
                                }
                                let unwrapped_alt = unwrap_exhaust_pat_wrappers(&alt.item);
                                if matches!(unwrapped_alt, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    continue;
                                }
                                let needs_structural_prune =
                                    matches!(unwrapped_alt, Pattern::Tuple(_) | Pattern::Or(_));
                                let mut write = 0usize;
                                for read in 0..unpruned.len() {
                                    let idx = unpruned[read];
                                    crate::compiler::unify::cost::charge_unify_steps(
                                        &mut self.limits.unify_steps,
                                        1,
                                        LIMIT_MSG,
                                        span,
                                    )?;
                                    let updated_opt = {
                                        let cur_member: &Ty = match owned_members.as_ref() {
                                            Some(v) => &v[idx],
                                            None => &members[idx],
                                        };
                                        if !needs_structural_prune {
                                            if matches!(cur_member, Ty::Var(_))
                                                && !matches!(
                                                    self.prune_ty_ref(cur_member),
                                                    Ty::Var(_)
                                                )
                                            {
                                                let rem = MAX_UNIFY_STEPS
                                                    .saturating_sub(self.limits.unify_steps);
                                                let cost =
                                                    crate::compiler::unify::cost::ty_cost_capped(
                                                        self.prune_ty_ref(cur_member),
                                                        rem.saturating_add(1),
                                                    );
                                                crate::compiler::unify::cost::charge_unify_steps(
                                                    &mut self.limits.unify_steps,
                                                    cost,
                                                    LIMIT_MSG,
                                                    span,
                                                )?;
                                                Some(self.prune_ty(cur_member))
                                            } else {
                                                None
                                            }
                                        } else {
                                            self.prune_ty_for_pattern_cow(
                                                cur_member,
                                                unwrapped_alt,
                                                span,
                                            )?
                                        }
                                    };
                                    if let Some(next) = updated_opt {
                                        self.cow_vec_replace(
                                            &mut owned_members,
                                            members,
                                            idx,
                                            next,
                                            LIMIT_MSG,
                                            span,
                                        )?;
                                    }
                                    let still_has_var = {
                                        let cur_member: &Ty = match owned_members.as_ref() {
                                            Some(v) => &v[idx],
                                            None => &members[idx],
                                        };
                                        ty_has_direct_var(cur_member)
                                    };
                                    if still_has_var {
                                        unpruned[write] = idx;
                                        write += 1;
                                    }
                                }
                                unpruned.truncate(write);
                            }
                            Ok(owned_members.map(Ty::union))
                        }
                        other => {
                            let mut owned_cur: Option<Ty> = None;
                            let mut has_var = ty_has_direct_var(other);
                            for alt in alts {
                                crate::compiler::unify::cost::charge_unify_steps(
                                    &mut self.limits.unify_steps,
                                    1,
                                    LIMIT_MSG,
                                    span,
                                )?;
                                if !has_var {
                                    break;
                                }
                                let unwrapped_alt = unwrap_exhaust_pat_wrappers(&alt.item);
                                if matches!(unwrapped_alt, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    continue;
                                }
                                let updated_opt = {
                                    let cur_ref: &Ty = owned_cur.as_ref().unwrap_or(other);
                                    if !matches!(unwrapped_alt, Pattern::Tuple(_) | Pattern::Or(_))
                                    {
                                        if matches!(cur_ref, Ty::Var(_))
                                            && !matches!(self.prune_ty_ref(cur_ref), Ty::Var(_))
                                        {
                                            let rem = MAX_UNIFY_STEPS
                                                .saturating_sub(self.limits.unify_steps);
                                            let cost =
                                                crate::compiler::unify::cost::ty_cost_capped(
                                                    self.prune_ty_ref(cur_ref),
                                                    rem.saturating_add(1),
                                                );
                                            crate::compiler::unify::cost::charge_unify_steps(
                                                &mut self.limits.unify_steps,
                                                cost,
                                                LIMIT_MSG,
                                                span,
                                            )?;
                                            Some(self.prune_ty(cur_ref))
                                        } else {
                                            None
                                        }
                                    } else {
                                        self.prune_ty_for_pattern_cow(cur_ref, unwrapped_alt, span)?
                                    }
                                };
                                if let Some(next) = updated_opt {
                                    has_var = ty_has_direct_var(&next);
                                    owned_cur = Some(next);
                                }
                            }
                            Ok(owned_cur)
                        }
                    },
                    Pattern::Tuple(elems) => match ty {
                        Ty::Union(ms) => {
                            let mut owned: Option<Vec<Ty>> = None;
                            for (idx, m) in ms.iter().enumerate() {
                                if let Some(next) = self.prune_ty_for_pattern_cow(m, pat, span)? {
                                    self.cow_vec_replace(
                                        &mut owned, ms, idx, next, LIMIT_MSG, span,
                                    )?;
                                }
                            }
                            Ok(owned.map(Ty::union))
                        }
                        Ty::Tuple(ts) if ts.len() == elems.len() => {
                            let mut owned: Option<Vec<Ty>> = None;
                            for (idx, (t, e)) in ts.iter().zip(elems.iter()).enumerate() {
                                if let Some(next) =
                                    self.prune_ty_for_pattern_cow(t, &e.item, span)?
                                {
                                    self.cow_vec_replace(
                                        &mut owned, ts, idx, next, LIMIT_MSG, span,
                                    )?;
                                }
                            }
                            Ok(owned.map(Ty::Tuple))
                        }
                        _ => Ok(None),
                    },
                    _ => Ok(None),
                }
            }
        }
    }

    /// Pattern-guided, step-budgeted structural pruning for Maranget
    /// exhaustiveness checking: follows `TyVarState::Link` chains and
    /// `FieldRow` links strictly along positions actually destructured by
    /// `pats` (tuples, records, variants, lists, literals, nominal ADTs and
    /// records, plus `HasFields` constraints), leaving wildcard/binder leaf
    /// positions boxed in `O(1)` so deep `Ty::Var` DAGs never flatten.
    pub(in crate::compiler::unify) fn prune_ty_for_exhaust_patterns(
        &mut self,
        ty: &Ty,
        pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut active: Vec<&Pattern<UniqueSymbol>> = Vec::with_capacity(pats.len());
        for &p in pats {
            push_exhaust_active_pats(p, &mut active);
        }
        let mut memo: HashMap<(usize, usize), Vec<Vec<&Pattern<UniqueSymbol>>>> = HashMap::new();
        self.prune_ty_for_exhaust_inner(ty, &active, 0, &mut memo, span)
    }

    fn is_pruned_never(&self, ty: &Ty) -> bool {
        let mut cur = ty;
        for _ in 0..1024 {
            match cur {
                Ty::Never => return true,
                Ty::Var(id) => match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Link(next)) => cur = next,
                    _ => return false,
                },
                _ => return false,
            }
        }
        false
    }

    fn prune_ty_checked(&mut self, ty: &Ty, span: &Span) -> Result<Ty, Syntax> {
        let mut cur = ty;
        for _ in 0..1024 {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    span,
                ));
            }
            match cur {
                Ty::Var(id) => match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Link(next)) => cur = next,
                    _ => return Ok(Ty::Var(*id)),
                },
                other => return Ok(other.clone()),
            }
        }
        Err(Syntax::error(
            "Match exhaustiveness/redundancy check exceeded complexity limit",
            span,
        ))
    }

    fn prune_ty_for_exhaust_inner<'p>(
        &mut self,
        ty: &Ty,
        active: &[&'p Pattern<UniqueSymbol>],
        depth: usize,
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
        if self.limits.unify_steps > MAX_UNIFY_STEPS || depth > 128 {
            return Err(Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            ));
        }
        if active.is_empty() {
            if self.is_pruned_never(ty) {
                return Ok(Ty::Never);
            }
            return Ok(ty.clone());
        }
        let pruned = self.prune_ty_checked(ty, span)?;
        if let Ty::Var(id) = pruned {
            if let Some(rc) = self.record_constraint_of(id).cloned() {
                let mut out_fields = BTreeMap::new();
                for (fname, fty) in rc.fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                if pf_name == &fname {
                                    push_exhaust_active_pats(&pf_pat.item, &mut sub_active);
                                }
                            }
                        }
                    }
                    let pruned_fty =
                        self.prune_ty_for_exhaust_inner(&fty, &sub_active, depth + 1, memo, span)?;
                    out_fields.insert(fname, pruned_fty);
                }
                return Ok(Ty::Record(FieldRow::from_fields(
                    out_fields,
                    Some(RowVarId(0)),
                )));
            }
            return Ok(Ty::Var(id));
        }
        match pruned {
            Ty::Union(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.prune_ty_for_exhaust_inner(m, active, depth + 1, memo, span)?);
                }
                Ok(Ty::union(out))
            }
            Ty::Intersection(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.prune_ty_for_exhaust_inner(m, active, depth + 1, memo, span)?);
                }
                Ok(Ty::intersection(out))
            }
            Ty::Neg(inner) => {
                let pruned_inner =
                    self.prune_ty_for_exhaust_inner(&inner, active, depth + 1, memo, span)?;
                Ok(Ty::Neg(Box::new(pruned_inner)))
            }
            Ty::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for (idx, elem) in elems.iter().enumerate() {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Tuple(ps) = p {
                            if ps.len() == elems.len() {
                                push_exhaust_active_pats(&ps[idx].item, &mut sub_active);
                            }
                        }
                    }
                    out.push(self.prune_ty_for_exhaust_inner(
                        elem,
                        &sub_active,
                        depth + 1,
                        memo,
                        span,
                    )?);
                }
                Ok(Ty::Tuple(out))
            }
            Ty::List(elem) => {
                let mut elem_active = Vec::new();
                for &p in active {
                    let mut work = vec![p];
                    let mut hops = 0usize;
                    while let Some(cur) = work.pop() {
                        hops += 1;
                        if hops > 256 {
                            break;
                        }
                        match unwrap_exhaust_pat_wrappers(cur) {
                            Pattern::List { head, rest } => {
                                for h in head {
                                    push_exhaust_active_pats(&h.item, &mut elem_active);
                                }
                                if let Some(r) = rest {
                                    work.push(&r.item);
                                }
                            }
                            Pattern::Or(alts) => {
                                for alt in alts.iter().rev() {
                                    work.push(&alt.item);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                let pruned_elem =
                    self.prune_ty_for_exhaust_inner(&elem, &elem_active, depth + 1, memo, span)?;
                Ok(Ty::List(Box::new(pruned_elem)))
            }
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                let mut out_fields = BTreeMap::new();
                for (fname, fty) in fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                if pf_name == &fname {
                                    push_exhaust_active_pats(&pf_pat.item, &mut sub_active);
                                }
                            }
                        }
                    }
                    let pruned_fty =
                        self.prune_ty_for_exhaust_inner(&fty, &sub_active, depth + 1, memo, span)?;
                    out_fields.insert(fname, pruned_fty);
                }
                Ok(Ty::Record(FieldRow::from_fields(out_fields, tail)))
            }
            Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                let mut out_fields = BTreeMap::new();
                for (tag, payload_ty) in fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Label(ptag, inner_pat) = p {
                            if ptag == &tag {
                                push_exhaust_active_pats(&inner_pat.item, &mut sub_active);
                            }
                        }
                    }
                    let pruned_payload = self.prune_ty_for_exhaust_inner(
                        &payload_ty,
                        &sub_active,
                        depth + 1,
                        memo,
                        span,
                    )?;
                    out_fields.insert(tag, pruned_payload);
                }
                Ok(Ty::Variant(FieldRow::from_fields(out_fields, tail)))
            }
            Ty::Named(name, args) => {
                if args.is_empty() {
                    return Ok(Ty::Named(name, args));
                }
                let Some(param_pats) =
                    self.collect_named_param_pats(&name, args.len(), active, memo, span)?
                else {
                    return Ok(Ty::Named(name, args));
                };
                let mut new_args = Vec::with_capacity(args.len());
                for (arg, sub_pats) in args.iter().zip(param_pats.iter()) {
                    new_args.push(self.prune_ty_for_exhaust_inner(
                        arg,
                        sub_pats,
                        depth + 1,
                        memo,
                        span,
                    )?);
                }
                Ok(Ty::Named(name, new_args))
            }
            other => Ok(other),
        }
    }

    fn collect_named_param_pats<'p>(
        &mut self,
        name: &str,
        arity: usize,
        active: &[&'p Pattern<UniqueSymbol>],
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        span: &Span,
    ) -> Result<Option<Vec<Vec<&'p Pattern<UniqueSymbol>>>>, Syntax> {
        let mut steps = self.limits.unify_steps;
        let res = (|| -> Result<Option<Vec<Vec<&'p Pattern<UniqueSymbol>>>>, Syntax> {
            let def = match self.lookup_canonical_type_def(name) {
                Some(d) => d,
                None => return Ok(None),
            };
            let mut param_pats: Vec<Vec<&'p Pattern<UniqueSymbol>>> = vec![Vec::new(); arity];
            let mut seen_scope: HashSet<(usize, usize)> = HashSet::new();
            let mut active_named: HashSet<(usize, usize)> = HashSet::new();
            let mut truncated = false;
            match def {
                TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) && adt.param_count == arity => {
                    for &p in active {
                        match p {
                            Pattern::Label(tag, inner_pat) => {
                                if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                    self.collect_pats_for_portable_params(
                                        payload_te,
                                        &inner_pat.item,
                                        &mut param_pats,
                                        0,
                                        &mut steps,
                                        &mut seen_scope,
                                        memo,
                                        &mut active_named,
                                        &mut truncated,
                                        span,
                                    )?;
                                }
                            }
                            Pattern::Record {
                                name: Some(tag), ..
                            } => {
                                if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                    self.collect_pats_for_portable_params(
                                        payload_te,
                                        p,
                                        &mut param_pats,
                                        0,
                                        &mut steps,
                                        &mut seen_scope,
                                        memo,
                                        &mut active_named,
                                        &mut truncated,
                                        span,
                                    )?;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                TypeDef::Record(rec)
                    if !(rec.is_opaque && rec.sealed) && rec.param_count == arity =>
                {
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                if let Some((_, fte)) =
                                    rec.fields.iter().find(|(n, _)| n == pf_name)
                                {
                                    self.collect_pats_for_portable_params(
                                        fte,
                                        &pf_pat.item,
                                        &mut param_pats,
                                        0,
                                        &mut steps,
                                        &mut seen_scope,
                                        memo,
                                        &mut active_named,
                                        &mut truncated,
                                        span,
                                    )?;
                                }
                            }
                        }
                    }
                }
                _ => return Ok(None),
            }
            Ok(Some(param_pats))
        })();
        self.limits.unify_steps = steps;
        res
    }

    #[inline]
    fn push_unique_pat<'p>(
        slot: &mut Vec<&'p Pattern<UniqueSymbol>>,
        pat: &'p Pattern<UniqueSymbol>,
    ) {
        if !slot.iter().any(|&existing| core::ptr::eq(existing, pat)) {
            slot.push(pat);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_pats_for_portable_params<'p>(
        &self,
        te: &PortableTypeExpr,
        pat: &'p Pattern<UniqueSymbol>,
        out: &mut [Vec<&'p Pattern<UniqueSymbol>>],
        depth: usize,
        steps: &mut usize,
        seen_scope: &mut HashSet<(usize, usize)>,
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        active_named: &mut HashSet<(usize, usize)>,
        truncated: &mut bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        *steps = steps.saturating_add(1);
        if *steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            ));
        }
        if depth > 32 {
            *truncated = true;
            return Ok(());
        }
        let pat = unwrap_exhaust_pat_wrappers(pat);
        if matches!(pat, Pattern::Wildcard | Pattern::Symbol(_)) {
            return Ok(());
        }
        if let Pattern::Or(alts) = pat {
            for alt in alts {
                self.collect_pats_for_portable_params(
                    te,
                    &alt.item,
                    out,
                    depth + 1,
                    steps,
                    seen_scope,
                    memo,
                    active_named,
                    truncated,
                    span,
                )?;
            }
            return Ok(());
        }
        let scope_key = (
            te as *const PortableTypeExpr as usize,
            pat as *const Pattern<UniqueSymbol> as usize,
        );
        if !seen_scope.insert(scope_key) {
            return Ok(());
        }
        match te {
            PortableTypeExpr::Var(idx) => {
                if let Some(slot) = out.get_mut(*idx as usize) {
                    Self::push_unique_pat(slot, pat);
                }
            }
            PortableTypeExpr::Constrained { ty, .. } | PortableTypeExpr::Neg(ty) => {
                self.collect_pats_for_portable_params(
                    ty,
                    pat,
                    out,
                    depth + 1,
                    steps,
                    seen_scope,
                    memo,
                    active_named,
                    truncated,
                    span,
                )?;
            }
            PortableTypeExpr::Union(ms) | PortableTypeExpr::Intersection(ms) => {
                for m in ms {
                    self.collect_pats_for_portable_params(
                        m,
                        pat,
                        out,
                        depth + 1,
                        steps,
                        seen_scope,
                        memo,
                        active_named,
                        truncated,
                        span,
                    )?;
                }
            }
            PortableTypeExpr::Tuple(tes) => {
                if let Pattern::Tuple(ps) = pat {
                    if ps.len() == tes.len() {
                        for (t, p) in tes.iter().zip(ps.iter()) {
                            self.collect_pats_for_portable_params(
                                t,
                                &p.item,
                                out,
                                depth + 1,
                                steps,
                                seen_scope,
                                memo,
                                active_named,
                                truncated,
                                span,
                            )?;
                        }
                    }
                }
            }
            PortableTypeExpr::List(elem_te) => {
                let mut work = vec![pat];
                let mut hops = 0usize;
                while let Some(cur) = work.pop() {
                    *steps = steps.saturating_add(1);
                    if *steps > MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Match exhaustiveness/redundancy check exceeded complexity limit",
                            span,
                        ));
                    }
                    hops += 1;
                    if hops > 64 {
                        *truncated = true;
                        break;
                    }
                    match unwrap_exhaust_pat_wrappers(cur) {
                        Pattern::List { head, rest } => {
                            for h in head {
                                self.collect_pats_for_portable_params(
                                    elem_te,
                                    &h.item,
                                    out,
                                    depth + 1,
                                    steps,
                                    seen_scope,
                                    memo,
                                    active_named,
                                    truncated,
                                    span,
                                )?;
                            }
                            if let Some(r) = rest {
                                work.push(&r.item);
                            }
                        }
                        Pattern::Or(alts) => {
                            for alt in alts.iter().rev() {
                                work.push(&alt.item);
                            }
                        }
                        _ => {}
                    }
                }
            }
            PortableTypeExpr::Record { fields: tfs, .. } => {
                if let Pattern::Record { fields: pfs, .. } = pat {
                    for (pf_name, pf_pat) in pfs {
                        *steps = steps.saturating_add(1);
                        if *steps > MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Match exhaustiveness/redundancy check exceeded complexity limit",
                                span,
                            ));
                        }
                        if let Some((_, fte)) = tfs.iter().find(|(n, _)| n == pf_name) {
                            self.collect_pats_for_portable_params(
                                fte,
                                &pf_pat.item,
                                out,
                                depth + 1,
                                steps,
                                seen_scope,
                                memo,
                                active_named,
                                truncated,
                                span,
                            )?;
                        }
                    }
                }
            }
            PortableTypeExpr::Named(sub_name, sub_args) => {
                if sub_args.is_empty() {
                    return Ok(());
                }
                let Some(def) = self
                    .scopes
                    .canonical_type_defs
                    .get(sub_name)
                    .or_else(|| self.scopes.type_defs.get(sub_name))
                else {
                    return Ok(());
                };
                let memo_key = (
                    def as *const TypeDef as usize,
                    pat as *const Pattern<UniqueSymbol> as usize,
                );
                let sub_pats: Vec<Vec<&'p Pattern<UniqueSymbol>>> =
                    if let Some(cached) = memo.get(&memo_key) {
                        cached.clone()
                    } else {
                        if !active_named.insert(memo_key) {
                            *truncated = true;
                            return Ok(());
                        }
                        let mut computed: Vec<Vec<&'p Pattern<UniqueSymbol>>> =
                            vec![Vec::new(); sub_args.len()];
                        let mut sub_seen: HashSet<(usize, usize)> = HashSet::new();
                        let mut sub_truncated = false;
                        let body_res: Result<bool, Syntax> = match def {
                            TypeDef::Adt(adt)
                                if !(adt.is_opaque && adt.sealed)
                                    && adt.param_count == sub_args.len() =>
                            {
                                match pat {
                                    Pattern::Label(tag, inner_pat) => {
                                        if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                            self.collect_pats_for_portable_params(
                                                payload_te,
                                                &inner_pat.item,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                    Pattern::Record {
                                        name: Some(tag), ..
                                    } => {
                                        if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                            self.collect_pats_for_portable_params(
                                                payload_te,
                                                pat,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                    _ => {}
                                }
                                Ok(true)
                            }
                            TypeDef::Record(rec)
                                if !(rec.is_opaque && rec.sealed)
                                    && rec.param_count == sub_args.len() =>
                            {
                                if let Pattern::Record { fields: pfs, .. } = pat {
                                    for (pf_name, pf_pat) in pfs {
                                        if let Some((_, fte)) =
                                            rec.fields.iter().find(|(n, _)| n == pf_name)
                                        {
                                            self.collect_pats_for_portable_params(
                                                fte,
                                                &pf_pat.item,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                }
                                Ok(true)
                            }
                            TypeDef::Alias {
                                param_count,
                                target,
                                ..
                            }
                            | TypeDef::Contract {
                                param_count,
                                base: target,
                                ..
                            } if *param_count == sub_args.len() => {
                                self.collect_pats_for_portable_params(
                                    target,
                                    pat,
                                    &mut computed,
                                    depth + 1,
                                    steps,
                                    &mut sub_seen,
                                    memo,
                                    active_named,
                                    &mut sub_truncated,
                                    span,
                                )?;
                                Ok(true)
                            }
                            _ => Ok(false),
                        };
                        active_named.remove(&memo_key);
                        if !body_res? {
                            return Ok(());
                        }
                        if sub_truncated {
                            *truncated = true;
                        } else {
                            memo.insert(memo_key, computed.clone());
                        }
                        computed
                    };
                for (sub_arg_te, pats_for_arg) in sub_args.iter().zip(sub_pats.iter()) {
                    for &sp in pats_for_arg {
                        self.collect_pats_for_portable_params(
                            sub_arg_te,
                            sp,
                            out,
                            depth + 1,
                            steps,
                            seen_scope,
                            memo,
                            active_named,
                            truncated,
                            span,
                        )?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn narrow_set_by_pred(&self, ty: &Ty, pred: TypePred, negated: bool) -> Ty {
        let members = match self.prune_ty(ty) {
            Ty::Union(ms) => ms,
            other => vec![other],
        };
        let prim = pred.primitive_ty();
        let mut kept = Vec::new();
        for m in &members {
            let pruned = self.prune_ty(m);
            if !ty_has_direct_var(&pruned) && !self.ty_contains_named_or_var(&pruned) {
                if let Some(ref prim_ty) = prim {
                    let narrowed = if negated {
                        Ty::subtract(&pruned, prim_ty)
                    } else {
                        Ty::intersection(vec![pruned, prim_ty.clone()])
                    };
                    if !matches!(narrowed, Ty::Never) {
                        kept.push(narrowed);
                    }
                    continue;
                }
            }
            let (may_match, may_fail) = self.ty_pred_outcome(&pruned, pred);
            if if negated { may_fail } else { may_match } {
                kept.push(pruned);
            }
        }
        if kept.is_empty() {
            Ty::Never
        } else {
            Ty::union(kept)
        }
    }

    fn narrow_ty_by_exact_lit_budgeted(
        &self,
        ty: &Ty,
        lit_ty: &Ty,
        negated: bool,
        initial_budget: usize,
    ) -> Result<(Ty, usize), ()> {
        let mut budget = initial_budget;
        let lit_cost =
            crate::compiler::unify::cost::ty_cost_capped(lit_ty, budget.saturating_add(1));
        crate::compiler::unify::cost::debit_budget(&mut budget, lit_cost)?;
        let exact_lit = ExactLitRef::from_ty(lit_ty);
        let root = self.prune_ty_ref(ty);
        let members: &[Ty] = match root {
            Ty::Union(ms) => ms.as_slice(),
            other => core::slice::from_ref(other),
        };
        let mut kept = Vec::new();
        for m in members {
            crate::compiler::unify::cost::debit_budget(&mut budget, 1)?;
            let pm = self.prune_ty_ref(m);
            let pm_cost = self.ty_dag_cost_capped(pm, budget.saturating_add(1));
            crate::compiler::unify::cost::debit_budget(&mut budget, pm_cost)?;
            if !ty_has_direct_var(pm) && !self.ty_contains_named_or_var(pm) {
                let narrowed = if negated {
                    Ty::subtract(pm, lit_ty)
                } else {
                    Ty::intersection(vec![pm.clone(), lit_ty.clone()])
                };
                if !matches!(narrowed, Ty::Never) {
                    kept.push(narrowed);
                }
                continue;
            }
            let (may_match, may_fail) = if let Some(lit) = exact_lit {
                let walk_start = REP_WALK_BUDGET.min(budget);
                let mut ctx = RepWalkCtx::with_budget(walk_start);
                let outcome = self.ty_exact_lit_outcome_inner(pm, lit, 0, &mut ctx);
                let walk_steps = ctx.consumed_steps(walk_start);
                crate::compiler::unify::cost::debit_budget(&mut budget, walk_steps)?;
                outcome
            } else {
                (true, true)
            };
            if if negated { may_fail } else { may_match } {
                kept.push(pm.clone());
            }
        }
        let consumed = initial_budget.saturating_sub(budget);
        let result = if kept.is_empty() {
            Ty::Never
        } else {
            Ty::union(kept)
        };
        Ok((result, consumed))
    }

    /// Unifier-aware narrowing of `ty` by an exact singleton/unit literal
    /// equality (`negated == false`) or inequality (`negated == true`),
    /// inspecting underlying alias and contract representations (including
    /// sealed `opaque` ones) before concluding a slice is disjoint (`Ty::Never`),
    /// and charging all traversal, string-comparison, and clone steps against
    /// `self.limits.unify_steps`.
    fn narrow_ty_by_exact_lit(
        &mut self,
        ty: &Ty,
        lit_ty: &Ty,
        negated: bool,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while narrowing exact literal";
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        match self.narrow_ty_by_exact_lit_budgeted(ty, lit_ty, negated, rem) {
            Ok((narrowed, consumed)) => {
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    consumed,
                    LIMIT_MSG,
                    span,
                )?;
                Ok(narrowed)
            }
            Err(()) => {
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    rem.saturating_add(1),
                    LIMIT_MSG,
                    span,
                )?;
                Ok(Ty::Never)
            }
        }
    }

    /// Set-theoretic `match` checking for singleton, negated, intersection, and
    /// Castagna function-intersection domains. Skips provably disjoint match arms
    /// within an active intersection arm, narrows scrutinee slices via exact
    /// set subtraction (`A \ B`), and emits pinpointed non-exhaustiveness /
    /// arm-failure diagnostics naming the exact uncovered slice.
    #[inline(never)]
    pub(in crate::compiler::unify) fn infer_set_match_hybrid(
        &mut self,
        scrut_ty: Ty,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut st = self.init_set_match_state(scrut_ty, expected);
        for (arm_idx, arm) in arms.iter().enumerate() {
            let Some(exec) = self.enter_set_match_arm(&mut st, arm, eff)? else {
                continue;
            };
            let res = match expected {
                Some(exp) => match self.check_expr(&arm.body, exp, eff) {
                    Ok(()) => Ok(None),
                    Err(e) => Err(e),
                },
                None if st.in_inter => self.refine_expr_ty_shallow(&arm.body, eff).map(Some),
                None => self.infer(&arm.body, eff).map(Some),
            };
            self.exit_set_match_arm(
                &mut st, arm_idx, arm, exec, res, arms, expected, eff, span,
            )?;
        }
        self.finish_set_match(st, span)
    }

    #[inline(never)]
    fn init_set_match_state(&self, scrut_ty: Ty, expected: Option<&Ty>) -> Box<SetMatchState> {
        Box::new(SetMatchState {
            remaining: self.prune_ty(&scrut_ty),
            remaining_boxed: None,
            result_ty: expected.cloned(),
            inter_inferred_outputs: Vec::new(),
            covered_structural: Vec::new(),
            in_inter: self.trackers.intersection_arm_ctx.is_some(),
        })
    }

    /// Returns a lazily boxed handle to `st.remaining`, charging and cloning
    /// at most once until `st.remaining` changes so repeated arms share the
    /// same `Ty::Var` in O(1).
    fn boxed_set_remaining(&mut self, st: &mut SetMatchState, span: &Span) -> Result<Ty, Syntax> {
        if let Some(ref boxed) = st.remaining_boxed {
            return Ok(boxed.clone());
        }
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let cost = crate::compiler::unify::cost::ty_cost_capped(
            &st.remaining,
            rem.saturating_add(1),
        );
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            cost,
            "Type inference exceeded unification complexity limit while narrowing match pattern",
            span,
        )?;
        let boxed = self.box_mono_ty(st.remaining.clone());
        st.remaining_boxed = Some(boxed.clone());
        Ok(boxed)
    }

    #[inline(never)]
    fn meter_set_match_remaining(&mut self, remaining: &Ty, span: &Span) -> Result<(), Syntax> {
        let step_rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let rem_cost = crate::common::ty_node_count_capped(
            remaining,
            step_rem.saturating_add(1),
        )
        .max(1);
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(rem_cost);
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        Ok(())
    }

    #[inline(never)]
    fn record_set_match_output(
        &mut self,
        result_ty: &mut Option<Ty>,
        inter_inferred_outputs: &mut Vec<Ty>,
        body_ty: Ty,
        expected: Option<&Ty>,
        in_inter: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        if expected.is_none() {
            if in_inter {
                inter_inferred_outputs.push(body_ty);
            } else {
                *result_ty = Some(match result_ty.take() {
                    Some(prev) => self.join_effect_types(&prev, &body_ty, span)?,
                    None => body_ty,
                });
            }
        }
        Ok(())
    }

    /// Records outer type, constructor, and effect references appearing inside
    /// a match arm's pattern during REPL session dependency capture before any
    /// intersection-arm early skip can bypass `bind_pattern`.
    pub(super) fn record_session_pattern_deps(&mut self, root_pat: &Pattern<UniqueSymbol>) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        const MAX_PAT_STEPS: usize = 4096;
        let mut steps = 0usize;
        let mut pat_stack: Vec<&Pattern<UniqueSymbol>> = vec![root_pat];
        let mut ty_stack: Vec<&crate::construct::tree::TypeExpr> = Vec::new();
        while !pat_stack.is_empty() || !ty_stack.is_empty() {
            steps = steps.saturating_add(1);
            if steps > MAX_PAT_STEPS {
                for frame in &mut self.scopes.session_dep_capture_stack {
                    frame.overflowed = true;
                }
                return;
            }
            if let Some(pat) = pat_stack.pop() {
                match pat {
                    Pattern::Record { name, fields, .. } => {
                        if let Some(rec_name) = name {
                            if let Some(def @ TypeDef::Record(_)) =
                                self.scopes.type_defs.get(rec_name)
                            {
                                Self::record_session_dep_lookup_on(
                                    &mut self.scopes.session_dep_capture_stack,
                                    rec_name,
                                    def,
                                );
                            } else if let Some(adt_name) = self.scopes.ctor_to_adt.get(rec_name) {
                                if let Some(def @ TypeDef::Adt(adt)) =
                                    self.scopes.type_defs.get(adt_name)
                                {
                                    if !(adt.is_opaque && adt.sealed)
                                        && adt.constructors.contains_key(rec_name)
                                    {
                                        Self::record_session_dep_lookup_on(
                                            &mut self.scopes.session_dep_capture_stack,
                                            adt_name,
                                            def,
                                        );
                                        Self::record_session_ctor_dep_lookup_on(
                                            &mut self.scopes.session_dep_capture_stack,
                                            rec_name,
                                            def,
                                        );
                                    }
                                }
                            }
                        }
                        for (_, fpat) in fields {
                            pat_stack.push(&fpat.item);
                        }
                    }
                    Pattern::Label(tag, inner) => {
                        if let Some(adt_name) = self.scopes.ctor_to_adt.get(tag) {
                            if let Some(def @ TypeDef::Adt(adt)) =
                                self.scopes.type_defs.get(adt_name)
                            {
                                if !(adt.is_opaque && adt.sealed)
                                    && adt.constructors.contains_key(tag)
                                {
                                    Self::record_session_dep_lookup_on(
                                        &mut self.scopes.session_dep_capture_stack,
                                        adt_name,
                                        def,
                                    );
                                    Self::record_session_ctor_dep_lookup_on(
                                        &mut self.scopes.session_dep_capture_stack,
                                        tag,
                                        def,
                                    );
                                }
                            }
                        }
                        pat_stack.push(&inner.item);
                    }
                    Pattern::Typed(inner, ty_expr) => {
                        pat_stack.push(&inner.item);
                        ty_stack.push(&ty_expr.item);
                    }
                    Pattern::As(_, inner) => {
                        pat_stack.push(&inner.item);
                    }
                    Pattern::Tuple(elems) | Pattern::Or(elems) => {
                        for e in elems {
                            pat_stack.push(&e.item);
                        }
                    }
                    Pattern::List { head, rest } => {
                        for e in head {
                            pat_stack.push(&e.item);
                        }
                        if let Some(r) = rest {
                            pat_stack.push(&r.item);
                        }
                    }
                    Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => {}
                }
            } else if let Some(te) = ty_stack.pop() {
                use crate::construct::tree::TypeExpr;
                match te {
                    TypeExpr::Named(name, args) => {
                        if crate::common::builtin_type_arity(name).is_none() {
                            if let Some(def) = self.scopes.type_defs.get(name) {
                                Self::record_session_dep_lookup_on(
                                    &mut self.scopes.session_dep_capture_stack,
                                    name,
                                    def,
                                );
                            }
                        }
                        for a in args {
                            ty_stack.push(&a.item);
                        }
                    }
                    TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
                        ty_stack.push(&inner.item);
                    }
                    TypeExpr::Tuple(xs)
                    | TypeExpr::Union(xs)
                    | TypeExpr::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(&x.item);
                        }
                    }
                    TypeExpr::Record { fields, .. } => {
                        for (_, fte) in fields {
                            ty_stack.push(&fte.item);
                        }
                    }
                    TypeExpr::Function { arg, ret, effects } => {
                        ty_stack.push(&arg.item);
                        ty_stack.push(&ret.item);
                        if let Some(eff_spec) = effects {
                            self.record_session_effect_names(&eff_spec.tags);
                        }
                    }
                    TypeExpr::Constrained {
                        constraints,
                        has_fields,
                        ty,
                    } => {
                        for c in constraints {
                            steps = steps.saturating_add(1);
                            if steps > MAX_PAT_STEPS {
                                for frame in &mut self.scopes.session_dep_capture_stack {
                                    frame.overflowed = true;
                                }
                                return;
                            }
                            if let Some(eff_spec) = &c.effect {
                                self.record_session_effect_names(&eff_spec.tags);
                            }
                        }
                        for hf in has_fields {
                            steps = steps.saturating_add(1);
                            if steps > MAX_PAT_STEPS {
                                for frame in &mut self.scopes.session_dep_capture_stack {
                                    frame.overflowed = true;
                                }
                                return;
                            }
                            for (_, fte) in &hf.fields {
                                steps = steps.saturating_add(1);
                                if steps > MAX_PAT_STEPS {
                                    for frame in &mut self.scopes.session_dep_capture_stack {
                                        frame.overflowed = true;
                                    }
                                    return;
                                }
                                ty_stack.push(&fte.item);
                            }
                        }
                        ty_stack.push(&ty.item);
                    }
                    TypeExpr::Unit
                    | TypeExpr::Int
                    | TypeExpr::Float
                    | TypeExpr::Bool
                    | TypeExpr::String
                    | TypeExpr::Wildcard
                    | TypeExpr::Var(_)
                    | TypeExpr::Never
                    | TypeExpr::LitBool(_)
                    | TypeExpr::LitInt(_)
                    | TypeExpr::LitString(_)
                    | TypeExpr::LitKeyword(_)
                    | TypeExpr::InferIntersection => {}
                }
            }
        }
    }

    /// Prepares and enters one arm of `infer_set_match_hybrid`, returning
    /// `Ok(None)` when the arm is skipped as unreachable inside an active
    /// intersection arm.
    #[inline(never)]
    fn enter_set_match_arm(
        &mut self,
        st: &mut SetMatchState,
        arm: &MatchArm<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
    ) -> Result<Option<Box<SetArmExec>>, Syntax> {
        if !self.scopes.session_dep_capture_stack.is_empty() {
            self.record_session_pattern_deps(&arm.pattern.item);
        }
        if matches!(st.remaining, Ty::Never) {
            if st.in_inter {
                return Ok(None);
            }
            return Err(Syntax::error(
                "Unreachable match arm: all input values have already been covered",
                &arm.pattern.span,
            ));
        }
        self.meter_set_match_remaining(&st.remaining, &arm.pattern.span)?;

        // Case 1 & 2: Type-predicate or singleton equality guarded binder.
        if let (Pattern::Symbol(sym), Some(guard)) = (&arm.pattern.item, &arm.guard) {
            if let Some(narrowing) = self.extract_guard_narrowing(guard) {
                let matching_guards: Vec<(AtomicGuard, Span)> = narrowing
                    .then_guards
                    .iter()
                    .filter(|(g, _)| g.sym == *sym)
                    .cloned()
                    .collect();
                if !matching_guards.is_empty() {
                    let mut matched = st.remaining.clone();
                    for (g, _) in &matching_guards {
                        matched = self.narrow_set_by_pred(&matched, g.pred, g.negated);
                    }
                    if matches!(matched, Ty::Never) {
                        if st.in_inter {
                            return Ok(None);
                        }
                        return Err(Syntax::error(
                            "Unreachable match arm: no remaining value matches this type guard",
                            &guard.span,
                        ));
                    }
                    let boxed_rem = self.boxed_set_remaining(st, &arm.pattern.span)?;
                    let boxed_matched = self.box_mono_ty(matched);
                    let scope = self.enter_guarded_scope(
                        *sym,
                        boxed_rem,
                        boxed_matched,
                        guard,
                        eff,
                        true,
                    )?;
                    let post = match narrowing.else_guard {
                        Some((eg, _)) if eg.sym == *sym => SetArmPost::PredElse(eg),
                        _ => SetArmPost::None,
                    };
                    return Ok(Some(Box::new(SetArmExec { scope, post })));
                }
            }
            if let Some((g_sym, lit_ty, negated)) = self.extract_eq_literal_guard(guard) {
                if g_sym == *sym {
                    let matched =
                        self.narrow_ty_by_exact_lit(&st.remaining, &lit_ty, negated, &guard.span)?;
                    if matches!(matched, Ty::Never) {
                        if st.in_inter {
                            return Ok(None);
                        }
                        return Err(Syntax::error(
                            "Unreachable match arm: no remaining value satisfies this guard",
                            &guard.span,
                        ));
                    }
                    let boxed_rem = self.boxed_set_remaining(st, &arm.pattern.span)?;
                    let boxed_matched = self.box_mono_ty(matched);
                    let scope = self.enter_guarded_scope(
                        *sym,
                        boxed_rem,
                        boxed_matched,
                        guard,
                        eff,
                        true,
                    )?;
                    return Ok(Some(Box::new(SetArmExec {
                        scope,
                        post: SetArmPost::EqLit(lit_ty, !negated),
                    })));
                }
            }
        }

        // Case 3: Unconditional catch-all (`_` or bare symbol `x`).
        if arm.guard.is_none()
            && matches!(&arm.pattern.item, Pattern::Wildcard | Pattern::Symbol(_))
        {
            let needs_boxed =
                matches!(&arm.pattern.item, Pattern::Symbol(_)) || st.in_inter;
            let boxed_rem = if needs_boxed {
                Some(self.boxed_set_remaining(st, &arm.pattern.span)?)
            } else {
                None
            };
            let saved_env = match &arm.pattern.item {
                Pattern::Wildcard => Vec::new(),
                Pattern::Symbol(sym) => {
                    let sym_ty = boxed_rem.clone().unwrap_or(Ty::Unit);
                    vec![(*sym, self.scopes.env.insert(*sym, Scheme::mono(sym_ty)))]
                }
                _ => unreachable!(),
            };
            let prev_state = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                (
                    c.active_input
                        .replace(boxed_rem.unwrap_or(Ty::Unit)),
                    c.catchall_pat_span.replace(arm.pattern.span.clone()),
                )
            });
            let (prev_inter_input, prev_catchall_span) = match prev_state {
                Some((inp, pat_sp)) => (Some(inp), Some(pat_sp)),
                None => (None, None),
            };
            let decl_mark = self.push_decl_scope();
            self.push_effect_scope();
            return Ok(Some(Box::new(SetArmExec {
                scope: BranchScopeFrame {
                    saved_env,
                    prev_inter_input,
                    prev_catchall_span,
                    decl_mark,
                },
                post: SetArmPost::Catchall,
            })));
        }

        // Case 4: Exact singleton / unit literal pattern.
        if let Some(ex) = pattern_exact_lit(&arm.pattern.item) {
            let lit_alloc_cost = match ex {
                ExactLitRef::String(s) | ExactLitRef::Keyword(s) => {
                    crate::compiler::unify::cost::str_cost(s)
                }
                _ => 1,
            };
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                lit_alloc_cost,
                "Type inference exceeded unification complexity limit while narrowing match pattern",
                &arm.pattern.span,
            )?;
            let pat_ty = exact_lit_to_ty(ex);
            let matched =
                self.narrow_ty_by_exact_lit(&st.remaining, &pat_ty, false, &arm.pattern.span)?;
            if matches!(matched, Ty::Never) {
                if st.in_inter {
                    return Ok(None);
                }
                return Err(Syntax::error(
                    &format!(
                        "Pattern `{}` cannot match any remaining value of type `{}`",
                        pat_ty,
                        self.resolve_ty(&st.remaining)
                    ),
                    &arm.pattern.span,
                ));
            }
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &matched, &mut bound, true)?;
            let boxed_matched = self.box_mono_ty(matched);
            let scope = self.enter_bound_scope(
                bound,
                Some(boxed_matched),
                arm.guard.as_ref(),
                eff,
            )?;
            let post = if arm.guard.is_none() {
                SetArmPost::ExactLit(pat_ty)
            } else {
                SetArmPost::None
            };
            return Ok(Some(Box::new(SetArmExec { scope, post })));
        }

        // Case 5: Exact arbitrary-arity tuple or exact-domain or-pattern.
        if matches!(&arm.pattern.item, Pattern::Tuple(_) | Pattern::Or(_))
            && self.should_attempt_exact_pattern_domain(&arm.pattern.item, &st.remaining)
        {
            let rem_for_pat =
                self.prune_ty_for_pattern(&st.remaining, &arm.pattern.item, &arm.pattern.span)?;
            let (pat_dom_opt, domain_steps) =
                self.pattern_domain_against(&arm.pattern.item, rem_for_pat.as_ref());
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                domain_steps,
                "Type inference exceeded unification complexity limit while narrowing match pattern",
                &arm.pattern.span,
            )?;
            if let Some(pat_dom) = pat_dom_opt {
                if matches!(pat_dom, Ty::Never) {
                    if st.in_inter {
                        return Ok(None);
                    }
                    let kind = if matches!(&arm.pattern.item, Pattern::Tuple(_)) {
                        "Tuple pattern"
                    } else {
                        "Pattern"
                    };
                    return Err(Syntax::error(
                        &format!(
                            "{} `{}` cannot match any remaining value of type `{}`",
                            kind,
                            pat_dom,
                            self.resolve_ty(&st.remaining)
                        ),
                        &arm.pattern.span,
                    ));
                }
                let step_rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let extra_cost = if arm.guard.is_none() {
                    // Unguarded arms materialize `rem_for_pat` for both
                    // `Ty::intersection` and `SetArmPost::Tuple` (`Ty::subtract`);
                    // charge the extra clone on top of the entry/prune charge.
                    crate::compiler::unify::cost::ty_cost_capped(
                        rem_for_pat.as_ref(),
                        step_rem.saturating_add(1),
                    )
                } else {
                    crate::compiler::unify::cost::ty_cost_capped(
                        &pat_dom,
                        step_rem.saturating_add(1),
                    )
                };
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    extra_cost,
                    "Type inference exceeded unification complexity limit while narrowing match pattern",
                    &arm.pattern.span,
                )?;
                let (matched, post_rem) = if arm.guard.is_none() {
                    let rem_owned = rem_for_pat.into_owned();
                    let matched = Ty::intersection(vec![rem_owned.clone(), pat_dom.clone()]);
                    (matched, Some(rem_owned))
                } else {
                    let matched = Ty::intersection(vec![rem_for_pat.into_owned(), pat_dom.clone()]);
                    (matched, None)
                };
                if matches!(matched, Ty::Never) {
                    if st.in_inter {
                        return Ok(None);
                    }
                    let kind = if matches!(&arm.pattern.item, Pattern::Tuple(_)) {
                        "Tuple pattern"
                    } else {
                        "Pattern"
                    };
                    return Err(Syntax::error(
                        &format!(
                            "{} `{}` cannot match any remaining value of type `{}`",
                            kind,
                            pat_dom,
                            self.resolve_ty(&st.remaining)
                        ),
                        &arm.pattern.span,
                    ));
                }
                let bind_target: alloc::borrow::Cow<'_, Ty> = match &matched {
                    Ty::Union(ms) => alloc::borrow::Cow::Owned(self.synthesize_pattern_target_ty(
                        ms,
                        &arm.pattern.item,
                        &arm.pattern.span,
                    )?),
                    other => alloc::borrow::Cow::Borrowed(other),
                };
                let mut bound = Vec::new();
                self.bind_pattern(&arm.pattern, bind_target.as_ref(), &mut bound, true)?;
                let boxed_matched = self.box_mono_ty(matched);
                let scope = self.enter_bound_scope(
                    bound,
                    Some(boxed_matched),
                    arm.guard.as_ref(),
                    eff,
                )?;
                let post = match post_rem {
                    Some(rem_owned) => SetArmPost::Tuple(rem_owned, pat_dom),
                    None => SetArmPost::None,
                };
                return Ok(Some(Box::new(SetArmExec { scope, post })));
            }
        }

        // Case 6: General structural pattern or general guarded binder.
        let cands: &[Ty] = match &st.remaining {
            Ty::Union(ms) => ms.as_slice(),
            other => core::slice::from_ref(other),
        };
        self.check_untagged_record_union_overlap_for_pat(
            &arm.pattern.item,
            cands,
            &arm.pattern.span,
        )?;
        let matched_indices =
            self.filter_union_indices_for_pattern(cands, &arm.pattern.item, &arm.pattern.span)?;
        let target: SetArmTarget = match matched_indices.as_deref() {
            None => SetArmTarget::Whole,
            Some([]) => {
                if st.in_inter {
                    return Ok(None);
                }
                return Err(Syntax::error(
                    "Pattern does not match any remaining member of type",
                    &arm.pattern.span,
                ));
            }
            Some([idx]) => {
                if matches!(st.remaining, Ty::Union(_)) {
                    if cands.len() == 1 {
                        SetArmTarget::Whole
                    } else {
                        SetArmTarget::UnionMember(*idx)
                    }
                } else {
                    SetArmTarget::Whole
                }
            }
            Some(indices) => {
                let matched_refs: Vec<&Ty> = indices.iter().map(|&i| &cands[i]).collect();
                let synth = self.synthesize_pattern_target_ty_refs(
                    &matched_refs,
                    &arm.pattern.item,
                    &arm.pattern.span,
                )?;
                SetArmTarget::Synthesized(synth)
            }
        };

        let mut bound = Vec::new();
        {
            let bind_ty: &Ty = match &target {
                SetArmTarget::Whole => &st.remaining,
                SetArmTarget::UnionMember(idx) => match &st.remaining {
                    Ty::Union(ms) => &ms[*idx],
                    other => other,
                },
                SetArmTarget::Synthesized(t) => t,
            };
            self.bind_pattern(&arm.pattern, bind_ty, &mut bound, true)?;
        }
        const CASE6_LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while narrowing match pattern";
        let (inter_input, post) = if arm.guard.is_none() {
            let inter_input = if st.in_inter {
                match &target {
                    SetArmTarget::Whole => {
                        Some(self.boxed_set_remaining(st, &arm.pattern.span)?)
                    }
                    SetArmTarget::UnionMember(idx) => {
                        let member_ref = match &st.remaining {
                            Ty::Union(ms) => &ms[*idx],
                            other => other,
                        };
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cost = crate::compiler::unify::cost::ty_cost_capped(
                            member_ref,
                            rem.saturating_add(1),
                        );
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            cost,
                            CASE6_LIMIT_MSG,
                            &arm.pattern.span,
                        )?;
                        Some(self.box_mono_ty(member_ref.clone()))
                    }
                    SetArmTarget::Synthesized(owned_target) => {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cost = crate::compiler::unify::cost::ty_cost_capped(
                            owned_target,
                            rem.saturating_add(1),
                        );
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            cost,
                            CASE6_LIMIT_MSG,
                            &arm.pattern.span,
                        )?;
                        Some(self.box_mono_ty(owned_target.clone()))
                    }
                }
            } else {
                None
            };
            (
                inter_input,
                SetArmPost::Structural {
                    target,
                    matched_indices,
                },
            )
        } else {
            let inter_input = if st.in_inter {
                match target {
                    SetArmTarget::Whole => {
                        Some(self.boxed_set_remaining(st, &arm.pattern.span)?)
                    }
                    SetArmTarget::UnionMember(idx) => {
                        let member_ref = match &st.remaining {
                            Ty::Union(ms) => &ms[idx],
                            other => other,
                        };
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cost = crate::compiler::unify::cost::ty_cost_capped(
                            member_ref,
                            rem.saturating_add(1),
                        );
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            cost,
                            CASE6_LIMIT_MSG,
                            &arm.pattern.span,
                        )?;
                        Some(self.box_mono_ty(member_ref.clone()))
                    }
                    SetArmTarget::Synthesized(owned_target) => {
                        Some(self.box_mono_ty(owned_target))
                    }
                }
            } else {
                None
            };
            (inter_input, SetArmPost::None)
        };
        let scope = self.enter_bound_scope(bound, inter_input, arm.guard.as_ref(), eff)?;
        Ok(Some(Box::new(SetArmExec { scope, post })))
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn exit_set_match_arm(
        &mut self,
        st: &mut SetMatchState,
        arm_idx: usize,
        arm: &MatchArm<Spanned<SST>, UniqueSymbol>,
        exec: Box<SetArmExec>,
        res: Result<Option<Ty>, Syntax>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let SetArmExec { scope, post } = *exec;
        let body_ty = self.exit_branch_scope(scope, res, expected, eff, &arm.body.span)?;
        match post {
            SetArmPost::None => {}
            SetArmPost::PredElse(eg) => {
                let next = self.narrow_set_by_pred(&st.remaining, eg.pred, eg.negated);
                st.set_remaining(next);
            }
            SetArmPost::EqLit(lit_ty, negated) => {
                let next = self.narrow_ty_by_exact_lit(
                    &st.remaining,
                    &lit_ty,
                    negated,
                    &arm.pattern.span,
                )?;
                st.set_remaining(next);
            }
            SetArmPost::Catchall => {
                st.set_remaining(Ty::Never);
            }
            SetArmPost::ExactLit(pat_ty) => {
                let next = self.narrow_ty_by_exact_lit(
                    &st.remaining,
                    &pat_ty,
                    true,
                    &arm.pattern.span,
                )?;
                st.set_remaining(next);
            }
            SetArmPost::Tuple(rem_for_pat, pat_dom) => {
                st.set_remaining(Ty::subtract(&rem_for_pat, &pat_dom));
            }
            SetArmPost::Structural {
                target,
                matched_indices,
            } => {
                let is_irref = match &target {
                    SetArmTarget::Whole => {
                        self.is_irrefutable_for_ty(&arm.pattern.item, &st.remaining)
                    }
                    SetArmTarget::UnionMember(m_idx) => match &st.remaining {
                        Ty::Union(ms) => ms
                            .get(*m_idx)
                            .is_some_and(|m| self.is_irrefutable_for_ty(&arm.pattern.item, m)),
                        other => self.is_irrefutable_for_ty(&arm.pattern.item, other),
                    },
                    SetArmTarget::Synthesized(t) => {
                        self.is_irrefutable_for_ty(&arm.pattern.item, t)
                    }
                };
                if is_irref {
                    match target {
                        SetArmTarget::Whole => {
                            st.set_remaining(Ty::Never);
                        }
                        SetArmTarget::UnionMember(m_idx) => {
                            if let Ty::Union(ref ms) = st.remaining {
                                if let Some(member) = ms.get(m_idx) {
                                    if !ty_has_direct_var(&st.remaining)
                                        && !self.ty_contains_named_or_var(&st.remaining)
                                    {
                                        let next = Ty::subtract(&st.remaining, member);
                                        st.set_remaining(next);
                                    } else {
                                        let Ty::Union(mut owned_ms) =
                                            core::mem::replace(&mut st.remaining, Ty::Never)
                                        else {
                                            unreachable!();
                                        };
                                        owned_ms.remove(m_idx);
                                        let next = if owned_ms.is_empty() {
                                            Ty::Never
                                        } else {
                                            Ty::union(owned_ms)
                                        };
                                        st.set_remaining(next);
                                    }
                                }
                            } else {
                                st.set_remaining(Ty::Never);
                            }
                        }
                        SetArmTarget::Synthesized(target_ty) => {
                            if !ty_has_direct_var(&st.remaining)
                                && !ty_has_direct_var(&target_ty)
                                && !self.ty_contains_named_or_var(&st.remaining)
                                && !self.ty_contains_named_or_var(&target_ty)
                            {
                                st.set_remaining(Ty::subtract(&st.remaining, &target_ty));
                            } else if matches!(st.remaining, Ty::Union(_)) {
                                let Ty::Union(ms) =
                                    core::mem::replace(&mut st.remaining, Ty::Never)
                                else {
                                    unreachable!();
                                };
                                let kept: Vec<Ty> = ms
                                    .into_iter()
                                    .enumerate()
                                    .filter(|(idx, m)| {
                                        let in_matched = matched_indices
                                            .as_ref()
                                            .is_none_or(|mi| mi.binary_search(idx).is_ok());
                                        !(in_matched
                                            && (m == &target_ty
                                                || self.is_irrefutable_for_ty(
                                                    &arm.pattern.item,
                                                    m,
                                                )))
                                    })
                                    .map(|(_, m)| m)
                                    .collect();
                                let next = if kept.is_empty() {
                                    Ty::Never
                                } else {
                                    Ty::union(kept)
                                };
                                st.set_remaining(next);
                            } else if st.remaining == target_ty
                                || self.is_irrefutable_for_ty(&arm.pattern.item, &st.remaining)
                            {
                                st.set_remaining(Ty::Never);
                            }
                        }
                    }
                } else {
                    st.covered_structural.push(arm_idx);
                    let rem_members: &[Ty] = match &st.remaining {
                        Ty::Union(ms) => ms.as_slice(),
                        other => core::slice::from_ref(other),
                    };
                    let cov_pats: Vec<&Pattern<UniqueSymbol>> = st
                        .covered_structural
                        .iter()
                        .map(|&idx| &arms[idx].pattern.item)
                        .collect();
                    let mut pruned_rem_members = Vec::with_capacity(rem_members.len());
                    for m in rem_members {
                        let pm = self.prune_ty_for_exhaust_patterns(m, &cov_pats, span)?;
                        Self::push_flattened_union_members(&mut pruned_rem_members, pm);
                    }
                    let normal_kind = ArmGuardKind::Normal;
                    let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> = st
                        .covered_structural
                        .iter()
                        .map(|&idx| (&arms[idx].pattern.item, &normal_kind))
                        .collect();
                    let mut lookup = self.exhaust_lookup();
                    let uncovered_res = exhaust::uncovered_union_members(
                        &covered_pairs,
                        &pruned_rem_members,
                        &mut lookup,
                    );
                    if lookup.budget_hit {
                        return Err(Syntax::error(
                            "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                            span,
                        ));
                    }
                    if let Ok(uncovered) = uncovered_res {
                        let next = if uncovered.is_empty() {
                            Ty::Never
                        } else {
                            Ty::union(uncovered)
                        };
                        st.set_remaining(next);
                    }
                }
            }
        }
        if let Some(bt) = body_ty {
            self.record_set_match_output(
                &mut st.result_ty,
                &mut st.inter_inferred_outputs,
                bt,
                expected,
                st.in_inter,
                &arm.body.span,
            )?;
        }
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::boxed_local)]
    fn finish_set_match(&mut self, st: Box<SetMatchState>, span: &Span) -> Result<Ty, Syntax> {
        if !matches!(st.remaining, Ty::Never) {
            return Err(self.report_set_match_non_exhaustive(&st.remaining, span));
        }
        if st.result_ty.is_none() && st.in_inter {
            return Ok(if st.inter_inferred_outputs.is_empty() {
                Ty::Never
            } else {
                let pruned: Vec<Ty> = st
                    .inter_inferred_outputs
                    .iter()
                    .map(|t| self.prune_ty(t))
                    .collect();
                Ty::union(pruned)
            });
        }
        Ok(st.result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
    }

    #[inline(never)]
    fn report_set_match_non_exhaustive(&self, remaining: &Ty, span: &Span) -> Syntax {
        if let Some(ref ctx) = self.trackers.intersection_arm_ctx {
            let input_desc = match &ctx.param_name {
                Some(name) => format!("`{} : {}`", name, self.resolve_ty(remaining)),
                None => format!("`{}`", self.resolve_ty(remaining)),
            };
            let mut err = Syntax::error_with_note(
                &format!(
                    "Intersection arm {} of {} `{}` failed: non-exhaustive match does not handle input {}",
                    ctx.arm_index, ctx.total_arms, ctx.arm_sig, input_desc
                ),
                Note::new_with_hint(&format!("unhandled input {}", input_desc), span),
            );
            if let Some(ref arm_span) = ctx.arm_span {
                err = err.add_note(Note::new_with_hint(
                    &format!(
                        "required by intersection arm {} of {} `{}`",
                        ctx.arm_index, ctx.total_arms, ctx.arm_sig
                    ),
                    arm_span,
                ));
            }
            return err;
        }
        Syntax::error(
            &format!(
                "Non-exhaustive match: unhandled input `{}`",
                self.resolve_ty(remaining)
            ),
            span,
        )
    }

    /// Borrow-only fast path for [`Self::is_irrefutable_for_ty`].
    /// Returns `None` only when a nominal record pattern carries non-trivial
    /// field subpatterns that require `resolve_named_record_fields`.
    fn is_irrefutable_for_ty_ref(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> Option<bool> {
        let pruned = self.prune_ty_ref(ty);
        if let Some(exact) = pattern_exact_lit(pat) {
            return Some(exact_lit_matches_ty(exact, pruned));
        }
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => Some(true),
            Pattern::Tuple(elems) => match pruned {
                Ty::Tuple(ts) if ts.len() == elems.len() => {
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        match self.is_irrefutable_for_ty_ref(&e.item, t) {
                            Some(true) => {}
                            Some(false) => return Some(false),
                            None => return None,
                        }
                    }
                    Some(true)
                }
                _ => Some(false),
            },
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => match pruned {
                Ty::Record(row) => {
                    if pat_rec_name.is_some() {
                        return Some(false);
                    }
                    let (rec_fields, _) = self.flatten_field_row(row);
                    for (k, p) in pat_fields {
                        let Some(ft) = rec_fields.get(k) else {
                            return Some(false);
                        };
                        match self.is_irrefutable_for_ty_ref(&p.item, ft) {
                            Some(true) => {}
                            Some(false) => return Some(false),
                            None => return None,
                        }
                    }
                    Some(true)
                }
                Ty::Named(n, args) => {
                    if pat_rec_name.is_some()
                        && !self.pat_record_matches_named(pat_rec_name.as_deref(), n)
                    {
                        return Some(false);
                    }
                    if let Some(ctor_name) = pat_rec_name.as_deref() {
                        if self.is_struct_variant_ctor(ctor_name) {
                            let Some(TypeDef::Adt(adt)) = self.lookup_canonical_type_def(n) else {
                                return Some(false);
                            };
                            if adt.constructors.len() != 1
                                || !adt.constructors.contains_key(ctor_name)
                                || (adt.is_opaque && adt.sealed)
                            {
                                return Some(false);
                            }
                            return Some(pat_fields.iter().all(|(_, p)| {
                                matches!(p.item, Pattern::Symbol(_) | Pattern::Wildcard)
                            }));
                        }
                    }
                    if self.limits.resolve_type_budget == 0 {
                        return Some(false);
                    }
                    if pat_fields
                        .iter()
                        .all(|(_, p)| matches!(p.item, Pattern::Symbol(_) | Pattern::Wildcard))
                    {
                        let Some(TypeDef::Record(rdef)) = self.lookup_canonical_type_def(n) else {
                            return Some(false);
                        };
                        if rdef.param_count != args.len() || (rdef.is_opaque && rdef.sealed) {
                            return Some(false);
                        }
                        return Some(pat_fields.iter().all(|(k, _)| {
                            rdef.fields.iter().any(|(rk, _)| rk == k)
                        }));
                    }
                    None
                }
                _ => Some(false),
            },
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.is_irrefutable_for_ty_ref(&inner.item, pruned)
            }
            Pattern::Or(alts) => {
                let mut saw_unknown = false;
                for a in alts {
                    match self.is_irrefutable_for_ty_ref(&a.item, pruned) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => saw_unknown = true,
                    }
                }
                if saw_unknown {
                    None
                } else {
                    Some(false)
                }
            }
            _ => Some(false),
        }
    }

    /// Sound, type-aware irrefutability check: returns `true` only when `pat` is
    /// guaranteed to match EVERY runtime value of type `ty`.
    ///
    /// Crucially, `Pattern::Lit(Lit::Unit)` is irrefutable ONLY against `Ty::Unit`,
    /// never against a union like `Int | ()`.
    pub(in crate::compiler::unify) fn is_irrefutable_for_ty(
        &mut self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
    ) -> bool {
        if let Some(res) = self.is_irrefutable_for_ty_ref(pat, ty) {
            return res;
        }
        match pat {
            Pattern::Tuple(elems) => {
                let len = match self.prune_ty_ref(ty) {
                    Ty::Tuple(ts) if ts.len() == elems.len() => ts.len(),
                    _ => return false,
                };
                for i in 0..len {
                    if let Some(res) = match self.prune_ty_ref(ty) {
                        Ty::Tuple(ts) => self.is_irrefutable_for_ty_ref(&elems[i].item, &ts[i]),
                        _ => Some(false),
                    } {
                        if !res {
                            return false;
                        }
                    } else {
                        let elem_ty = match self.prune_ty_ref(ty) {
                            Ty::Tuple(ts) => ts[i].clone(),
                            _ => return false,
                        };
                        if !self.is_irrefutable_for_ty(&elems[i].item, &elem_ty) {
                            return false;
                        }
                    }
                }
                true
            }
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => {
                let named_opt = match self.prune_ty_ref(ty) {
                    Ty::Record(row) => {
                        if pat_rec_name.is_some() {
                            return false;
                        }
                        let (rec_fields, _) = self.flatten_field_row(row);
                        return pat_fields.iter().all(|(k, p)| {
                            rec_fields
                                .get(k)
                                .is_some_and(|ft| self.is_irrefutable_for_ty(&p.item, ft))
                        });
                    }
                    Ty::Named(n, args) => Some((n.clone(), args.clone())),
                    _ => None,
                };
                let Some((n, args)) = named_opt else {
                    return false;
                };
                if self.limits.resolve_type_budget == 0 {
                    return false;
                }
                let dummy_span = Span::point(&crate::common::Source::source(""), 0);
                if let Ok(Some((rec_fields, is_sealed))) =
                    self.resolve_named_record_fields(&n, &args, &dummy_span)
                {
                    if is_sealed {
                        return false;
                    }
                    return pat_fields.iter().all(|(k, p)| {
                        rec_fields
                            .get(k)
                            .is_some_and(|ft| self.is_irrefutable_for_ty(&p.item, ft))
                    });
                }
                false
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.is_irrefutable_for_ty(&inner.item, ty)
            }
            Pattern::Or(alts) => alts
                .iter()
                .any(|a| self.is_irrefutable_for_ty(&a.item, ty)),
            _ => false,
        }
    }

    /// Returns `false` when the `(pat, ty)` pair trivially exceeds
    /// `PATTERN_DOMAIN_BUDGET`, letting `enter_set_match_arm` skip Case 5
    /// pre-pruning and fall directly into budgeted Case 6.
    fn should_attempt_exact_pattern_domain(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> bool {
        let pruned = self.prune_ty_ref(ty);
        let member_count = match pruned {
            Ty::Union(members) => {
                if members.len() > PATTERN_DOMAIN_BUDGET {
                    return false;
                }
                members.len().max(1)
            }
            _ => 1,
        };
        let mut stack = vec![pat];
        let mut nodes = 0usize;
        let mut alt_count = 0usize;
        while let Some(cur) = stack.pop() {
            nodes = nodes.saturating_add(1);
            if nodes > PATTERN_DOMAIN_BUDGET
                || nodes.saturating_mul(member_count) > PATTERN_DOMAIN_BUDGET
            {
                return false;
            }
            match cur {
                Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                    stack.push(&inner.item);
                }
                Pattern::Or(alts) => {
                    alt_count = alt_count.saturating_add(alts.len());
                    if alt_count > PATTERN_DOMAIN_BUDGET
                        || alt_count.saturating_mul(member_count) > PATTERN_DOMAIN_BUDGET
                        || nodes
                            .saturating_add(stack.len())
                            .saturating_add(alts.len())
                            > PATTERN_DOMAIN_BUDGET
                    {
                        return false;
                    }
                    for alt in alts {
                        stack.push(&alt.item);
                    }
                }
                Pattern::Tuple(elems) => {
                    if nodes
                        .saturating_add(stack.len())
                        .saturating_add(elems.len())
                        > PATTERN_DOMAIN_BUDGET
                    {
                        return false;
                    }
                    for e in elems {
                        stack.push(&e.item);
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// Computes the exact set-theoretic domain matched by `pat` against `ty` for
    /// arbitrary-arity tuples and or-patterns built from literals, wildcards,
    /// symbols, and nested tuples, returning `(domain, consumed_steps)`.
    ///
    /// Returns `None` for the domain whenever a named alias/contract or type
    /// variable overlaps `pat` at runtime, or when the step budget is exceeded,
    /// so callers charge `consumed_steps` and safely fall through to
    /// conservative structural pattern narrowing (Case 6).
    fn pattern_domain_against(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> (Option<Ty>, usize) {
        let mut ctx = PatternDomainCtx::new(PATTERN_DOMAIN_BUDGET);
        let dom = self
            .pattern_domain_against_inner(pat, ty, 0, &mut ctx)
            .map(|(d, _)| d);
        (dom, ctx.consumed)
    }

    fn pattern_domain_against_inner(
        &self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
        depth: usize,
        ctx: &mut PatternDomainCtx,
    ) -> Option<(Ty, bool)> {
        ctx.charge(1)?;
        if depth > 64 {
            return None;
        }
        let pruned = self.prune_ty_ref(ty);
        if let Ty::Union(members) = pruned {
            let mut slices = Vec::new();
            let mut all_covered = !members.is_empty();
            for m in members {
                let (sub, covered) =
                    self.pattern_domain_against_inner(pat, m, depth + 1, ctx)?;
                all_covered &= covered;
                if matches!(sub, Ty::Never) {
                    continue;
                }
                let m_cost = crate::common::ty_node_count_capped(m, ctx.budget.saturating_add(1));
                ctx.charge(m_cost)?;
                if self.ty_contains_named_or_var(m) && m != &sub {
                    return None;
                }
                let inter = Ty::intersection(vec![m.clone(), sub]);
                if !matches!(inter, Ty::Never) {
                    slices.push(inter);
                }
            }
            return Some((Ty::union(slices), all_covered));
        }
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => {
                let cost =
                    crate::common::ty_node_count_capped(pruned, ctx.budget.saturating_add(1));
                ctx.charge(cost)?;
                Some((ty.clone(), true))
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.pattern_domain_against_inner(&inner.item, ty, depth + 1, ctx)
            }
            Pattern::Or(alts) => {
                let mut domains = Vec::with_capacity(alts.len().min(ctx.budget));
                for (idx, alt) in alts.iter().enumerate() {
                    match self.pattern_domain_against_inner(&alt.item, pruned, depth + 1, ctx) {
                        Some((_, true)) => return Some((ty.clone(), true)),
                        Some((sub, false)) => {
                            if !matches!(sub, Ty::Never) {
                                domains.push(sub);
                            }
                        }
                        None => {
                            if ctx.budget == 0 {
                                return None;
                            }
                            if has_unconditional_wildcard_metered(&alts[idx + 1..], ctx)? {
                                return self.pattern_domain_against_inner(
                                    &Pattern::Wildcard,
                                    ty,
                                    depth + 1,
                                    ctx,
                                );
                            }
                            return None;
                        }
                    }
                }
                Some((Ty::union(domains), false))
            }
            Pattern::Tuple(elems) => match pruned {
                Ty::Tuple(ts) if ts.len() == elems.len() => {
                    let mut slots = Vec::with_capacity(elems.len().min(ctx.budget));
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        let (slot_dom, _) =
                            self.pattern_domain_against_inner(&e.item, t, depth + 1, ctx)?;
                        if matches!(slot_dom, Ty::Never) {
                            return Some((Ty::Never, false));
                        }
                        if !ty_has_direct_var(t) && !self.ty_contains_named_or_var(t) {
                            let t_cost = crate::common::ty_node_count_capped(
                                t,
                                ctx.budget.saturating_add(1),
                            );
                            ctx.charge(t_cost)?;
                            let dom_cost = crate::common::ty_node_count_capped(
                                &slot_dom,
                                ctx.budget.saturating_add(1),
                            );
                            ctx.charge(dom_cost)?;
                            if matches!(
                                Ty::intersection(vec![t.clone(), slot_dom.clone()]),
                                Ty::Never
                            ) {
                                return Some((Ty::Never, false));
                            }
                        }
                        slots.push(slot_dom);
                    }
                    Some((Ty::Tuple(slots), false))
                }
                Ty::Tuple(_) => Some((Ty::Never, false)),
                _ => {
                    let (can_match, ticks) =
                        self.pat_can_match_ty_conservative_metered(pat, pruned);
                    // Entry already charged 1 step; debit any additional ticks.
                    ctx.charge(ticks.saturating_sub(1))?;
                    if can_match {
                        None
                    } else {
                        Some((Ty::Never, false))
                    }
                }
            },
            other => {
                let ex = pattern_exact_lit(other)?;
                if !ty_has_direct_var(pruned) && !self.ty_contains_named_or_var(pruned) {
                    let extra_cost = match ex {
                        ExactLitRef::String(s) | ExactLitRef::Keyword(s) => s.len() / 64,
                        ExactLitRef::Unit | ExactLitRef::Bool(_) | ExactLitRef::Int(_) => 0,
                    };
                    if extra_cost > 0 {
                        ctx.charge(extra_cost.min(ctx.budget.saturating_add(1)))?;
                    }
                    Some((exact_lit_to_ty(ex), false))
                } else {
                    let (may_match, ticks) = self.ty_exact_lit_outcome_metered(pruned, ex);
                    // Entry already charged 1 step; debit any additional ticks.
                    ctx.charge(ticks.saturating_sub(1))?;
                    if may_match {
                        None
                    } else {
                        Some((Ty::Never, false))
                    }
                }
            }
        }
    }
}

const PATTERN_DOMAIN_BUDGET: usize = 1024;

struct PatternDomainCtx {
    budget: usize,
    consumed: usize,
}

impl PatternDomainCtx {
    fn new(budget: usize) -> Self {
        Self {
            budget,
            consumed: 0,
        }
    }

    #[inline]
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.consumed = self.consumed.saturating_add(cost);
        crate::compiler::unify::cost::debit_budget(&mut self.budget, cost).ok()
    }
}

/// Iteratively checks whether any alternative in `alts` is an unconditional
/// wildcard (`Pattern::Wildcard` or `Pattern::Symbol`, possibly nested under
/// `Pattern::Or`, `Pattern::Typed`, or `Pattern::As`), charging `1` step to
/// `ctx` for every visited pattern node and failing closed with `None` on
/// budget exhaustion.
fn has_unconditional_wildcard_metered(
    alts: &[Spanned<Pattern<UniqueSymbol>>],
    ctx: &mut PatternDomainCtx,
) -> Option<bool> {
    let mut stack: Vec<&[Spanned<Pattern<UniqueSymbol>>]> = vec![alts];
    while let Some(slice) = stack.pop() {
        let Some((first, rest)) = slice.split_first() else {
            continue;
        };
        if !rest.is_empty() {
            stack.push(rest);
        }
        let mut cur = &first.item;
        loop {
            ctx.charge(1)?;
            match cur {
                Pattern::Wildcard | Pattern::Symbol(_) => return Some(true),
                Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                    cur = &inner.item;
                }
                Pattern::Or(nested) => {
                    if !nested.is_empty() {
                        stack.push(nested);
                    }
                    break;
                }
                _ => break,
            }
        }
    }
    Some(false)
}

/// Returns `true` if `pat` contains any `Pattern::Record` node anywhere inside
/// its tree (iteratively, avoiding deep recursion).
fn pattern_contains_record(pat: &Pattern<UniqueSymbol>) -> bool {
    let mut stack = vec![pat];
    while let Some(cur) = stack.pop() {
        match cur {
            Pattern::Record { .. } => return true,
            Pattern::Typed(inner, _) | Pattern::As(_, inner) | Pattern::Label(_, inner) => {
                stack.push(&inner.item);
            }
            Pattern::Tuple(elems) | Pattern::Or(elems) => {
                for e in elems {
                    stack.push(&e.item);
                }
            }
            Pattern::List { head, rest } => {
                for h in head {
                    stack.push(&h.item);
                }
                if let Some(r) = rest {
                    stack.push(&r.item);
                }
            }
            Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => {}
        }
    }
    false
}

/// Returns `true` when `ty` contains any syntactic `Ty::Var(_)` node without
/// dereferencing arena links (capped at 256 visited nodes, returning `true`
/// conservatively on cap exhaustion so raw `Ty::subtract`/`Ty::intersection`
/// never run on unexpanded boxed DAGs).
fn ty_has_direct_var(ty: &Ty) -> bool {
    let mut stack = vec![ty];
    let mut visited = 0usize;
    while let Some(cur) = stack.pop() {
        visited += 1;
        if visited > 256 {
            return true;
        }
        match cur {
            Ty::Var(_) => return true,
            Ty::Union(ms) | Ty::Intersection(ms) | Ty::Tuple(ms) | Ty::Named(_, ms) => {
                stack.extend(ms.iter());
            }
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => stack.push(inner),
            Ty::Map(k, v)
            | Ty::EffectHandle {
                arg: k, ret: v, ..
            } => {
                stack.push(k);
                stack.push(v);
            }
            Ty::Function { arg, ret, .. } => {
                stack.push(arg);
                stack.push(ret);
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut r = row;
                while let FieldRow::Extend { ty: ft, tail, .. } = r {
                    visited += 1;
                    if visited > 256 {
                        return true;
                    }
                    stack.push(ft);
                    r = tail;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn is_bool_lit(sst: &SST, expected: bool) -> bool {
    match sst {
        SST::Base(Base::Lit(Lit::Boolean(b))) => *b == expected,
        SST::Base(Base::Block(stmts)) if stmts.len() == 1 => is_bool_lit(&stmts[0].item, expected),
        _ => false,
    }
}

fn sst_singleton_ty(sst: &SST) -> Option<Ty> {
    match sst {
        SST::Base(Base::Lit(Lit::Unit)) => Some(Ty::Unit),
        SST::Base(Base::Lit(Lit::Boolean(b))) => Some(Ty::singleton_bool(*b)),
        SST::Base(Base::Lit(Lit::Integer(n))) => Some(Ty::singleton_int(*n)),
        SST::Base(Base::Lit(Lit::String(s))) => Some(Ty::singleton_str(s.clone())),
        SST::Base(Base::Lit(Lit::Keyword(k))) => Some(Ty::singleton_keyword(k.clone())),
        SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match &inner.item {
            SST::Base(Base::Lit(Lit::Integer(n))) => n.checked_neg().map(Ty::singleton_int),
            _ => None,
        },
        SST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match &inner.item {
            SST::Base(Base::Lit(Lit::Integer(n))) => Some(Ty::singleton_int(*n)),
            _ => None,
        },
        SST::Base(Base::Block(stmts)) if stmts.len() == 1 => sst_singleton_ty(&stmts[0].item),
        _ => None,
    }
}

fn pattern_exact_lit(pat: &Pattern<UniqueSymbol>) -> Option<ExactLitRef<'_>> {
    match pat {
        Pattern::Lit(Lit::Unit) => Some(ExactLitRef::Unit),
        Pattern::Lit(Lit::Boolean(b)) => Some(ExactLitRef::Bool(*b)),
        Pattern::Lit(Lit::Integer(n)) => Some(ExactLitRef::Int(*n)),
        Pattern::Lit(Lit::String(s)) => Some(ExactLitRef::String(s.as_str())),
        Pattern::Lit(Lit::Keyword(k)) => Some(ExactLitRef::Keyword(k.as_str())),
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => pattern_exact_lit(&inner.item),
        _ => None,
    }
}

fn exact_lit_matches_ty(lit: ExactLitRef<'_>, ty: &Ty) -> bool {
    match (lit, ty) {
        (ExactLitRef::Unit, Ty::Unit) => true,
        (ExactLitRef::Bool(a), Ty::Singleton(SingletonTy::Bool(b))) => a == *b,
        (ExactLitRef::Int(a), Ty::Singleton(SingletonTy::Int(b))) => a == *b,
        (ExactLitRef::String(a), Ty::Singleton(SingletonTy::String(b))) => a == b.as_ref(),
        (ExactLitRef::Keyword(a), Ty::Singleton(SingletonTy::Keyword(b))) => a == b.as_ref(),
        _ => false,
    }
}

fn exact_lit_to_ty(lit: ExactLitRef<'_>) -> Ty {
    match lit {
        ExactLitRef::Unit => Ty::Unit,
        ExactLitRef::Bool(b) => Ty::singleton_bool(b),
        ExactLitRef::Int(n) => Ty::singleton_int(n),
        ExactLitRef::String(s) => Ty::singleton_str(s),
        ExactLitRef::Keyword(k) => Ty::singleton_keyword(k),
    }
}

fn pattern_type_pred(pat: &Pattern<UniqueSymbol>) -> Option<TypePred> {
    match pat {
        Pattern::Lit(Lit::Unit) => Some(TypePred::Unit),
        Pattern::Lit(Lit::Integer(_)) => Some(TypePred::Int),
        Pattern::Lit(Lit::Float(_)) => Some(TypePred::Float),
        Pattern::Lit(Lit::Rat(_)) => Some(TypePred::Rat),
        Pattern::Lit(Lit::Regex(_)) => Some(TypePred::Regex),
        Pattern::Lit(Lit::Decimal(_)) => None,
        Pattern::Lit(Lit::Boolean(_)) => Some(TypePred::Bool),
        Pattern::Lit(Lit::String(_)) => Some(TypePred::String),
        Pattern::Lit(Lit::Keyword(_)) => Some(TypePred::Keyword),
        Pattern::List { .. } => Some(TypePred::List),
        Pattern::Record { .. } => Some(TypePred::Record),
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => pattern_type_pred(&inner.item),
        _ => None,
    }
}

#[cfg(test)]
mod r18_narrow_tests {
    use super::*;
    use crate::common::Source;
    use crate::compiler::hoist::HoistMeta;
    use crate::compiler::unify::AdtDef;
    use crate::construct::tree::TypeExpr;

    fn sp<T>(item: T, span: &Span) -> Spanned<T> {
        Spanned::new(item, span.clone())
    }

    #[test]
    fn r18_a_m1_case5_tuple_fallback_meters_steps_and_fails_closed() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let u = Unifier::new(&meta);

        // 1. Disjoint tuple fallback against non-tuple intersection charges
        //    string-weighted RepWalkCtx ticks and preserves exact Ty::Never.
        let s_pat = "a".repeat(64 * 120);
        let mut s_ty = "a".repeat(64 * 120 - 1);
        s_ty.push('b');
        let pat = Pattern::Tuple(vec![
            sp(Pattern::Lit(Lit::String(s_pat)), &span),
            sp(Pattern::Wildcard, &span),
        ]);
        let ty = Ty::Intersection(vec![
            Ty::Tuple(vec![Ty::singleton_str(s_ty.as_str()), Ty::Int]),
            Ty::Neg(Box::new(Ty::Unit)),
        ]);
        let (dom, steps) = u.pattern_domain_against(&pat, &ty);
        assert_eq!(dom, Some(Ty::Never));
        assert!(
            steps >= 120,
            "expected Case 5 tuple fallback to report string-weighted ticks, got {}",
            steps
        );

        // 2. Over-budget tuple fallback fails closed with None while returning
        //    all consumed steps for enter_set_match_arm accounting.
        let huge_chunks = PATTERN_DOMAIN_BUDGET + 100;
        let s_huge_pat = "a".repeat(64 * huge_chunks);
        let mut s_huge_ty = "a".repeat(64 * huge_chunks - 1);
        s_huge_ty.push('b');
        let huge_pat = Pattern::Tuple(vec![
            sp(Pattern::Lit(Lit::String(s_huge_pat)), &span),
            sp(Pattern::Wildcard, &span),
        ]);
        let huge_ty = Ty::Intersection(vec![
            Ty::Tuple(vec![Ty::singleton_str(s_huge_ty.as_str()), Ty::Int]),
            Ty::Neg(Box::new(Ty::Unit)),
        ]);
        let (huge_dom, huge_steps) = u.pattern_domain_against(&huge_pat, &huge_ty);
        assert_eq!(huge_dom, None);
        assert!(
            huge_steps >= huge_chunks,
            "expected over-budget tuple fallback to report all consumed steps, got {}",
            huge_steps
        );

        // 3. Exact tuple narrowing on concrete union preserves exact domain.
        let mix_pat = Pattern::Tuple(vec![
            sp(Pattern::Lit(Lit::Integer(1)), &span),
            sp(Pattern::Wildcard, &span),
        ]);
        let mix_ty = Ty::union(vec![Ty::Tuple(vec![Ty::Int, Ty::String]), Ty::Int]);
        let (mix_dom, mix_steps) = u.pattern_domain_against(&mix_pat, &mix_ty);
        assert_eq!(
            mix_dom,
            Some(Ty::Tuple(vec![Ty::singleton_int(1), Ty::String]))
        );
        assert!(mix_steps > 0);
    }

    #[test]
    fn r18_a_m1_case5_exact_lit_fallback_meters_steps_and_fails_closed() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // 1. Disjoint exact-literal or-pattern against named intersection
        //    charges ty_exact_lit_outcome_metered ticks and returns Some(Never).
        let s_a = "k".repeat(64 * 150);
        let mut s_b = "k".repeat(64 * 150 - 1);
        s_b.push('x');
        let mut s_c = "k".repeat(64 * 150 - 1);
        s_c.push('y');
        let or_pat = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String(s_a.clone())), &span),
            sp(Pattern::Lit(Lit::String(s_b.clone())), &span),
        ]);
        let inter_ty = Ty::Intersection(vec![
            Ty::Named("OpaqueTag".to_string(), Vec::new()),
            Ty::singleton_str(s_c.as_str()),
        ]);
        let (dom, steps) = u.pattern_domain_against(&or_pat, &inter_ty);
        assert_eq!(dom, Some(Ty::Never));
        assert!(
            steps >= 300,
            "expected exact-lit fallback to accumulate string-weighted steps, got {}",
            steps
        );

        // 2. Wide or-pattern exceeding PATTERN_DOMAIN_BUDGET via exact-lit
        //    fallback fails closed with None and reports full consumed steps.
        let wide_alts: Vec<Spanned<Pattern<UniqueSymbol>>> = (0..8usize)
            .map(|i| {
                let mut s = "k".repeat(64 * 150 - 1);
                s.push(char::from(b'a' + (i as u8)));
                sp(Pattern::Lit(Lit::String(s)), &span)
            })
            .collect();
        let wide_pat = Pattern::Or(wide_alts);
        let (wide_dom, wide_steps) = u.pattern_domain_against(&wide_pat, &inter_ty);
        assert_eq!(wide_dom, None);
        assert!(
            wide_steps >= PATTERN_DOMAIN_BUDGET,
            "expected wide exact-lit fallback to exhaust local budget, got {}",
            wide_steps
        );

        // 3. Registered nominal ADT member is provably disjoint from integer
        //    literals while concrete Int member narrows to exact singletons.
        let adt = AdtDef {
            name: "BoxedAdt".to_string(),
            qualified_name: "BoxedAdt".to_string(),
            param_count: 0,
            constructors: BTreeMap::new(),
            ctor_order: Vec::new(),
            is_opaque: false,
            sealed: false,
        };
        u.scopes
            .canonical_type_defs
            .insert("BoxedAdt".to_string(), TypeDef::Adt(adt.clone()));
        u.scopes
            .type_defs
            .insert("BoxedAdt".to_string(), TypeDef::Adt(adt));
        let int_or_pat = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::Integer(1)), &span),
            sp(Pattern::Lit(Lit::Integer(2)), &span),
        ]);
        let union_ty = Ty::union(vec![Ty::Int, Ty::Named("BoxedAdt".to_string(), Vec::new())]);
        let (union_dom, _) = u.pattern_domain_against(&int_or_pat, &union_ty);
        assert_eq!(
            union_dom,
            Some(Ty::union(vec![Ty::singleton_int(1), Ty::singleton_int(2)]))
        );

        // 4. Unknown opaque alias may overlap literal, so fallback returns None
        //    conservatively while still metering consumed steps.
        let alias_or_pat = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String("ok".to_string())), &span),
            sp(Pattern::Lit(Lit::String("err".to_string())), &span),
        ]);
        let alias_ty = Ty::Named("OpaqueAlias".to_string(), Vec::new());
        let (alias_dom, alias_steps) = u.pattern_domain_against(&alias_or_pat, &alias_ty);
        assert_eq!(alias_dom, None);
        assert!(alias_steps >= 2);
    }

    #[test]
    fn r18_a_m1_enter_set_match_arm_charges_case5_steps_and_trips_budget() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        let s_a = "m".repeat(64 * 150);
        let mut s_b = "m".repeat(64 * 150 - 1);
        s_b.push('x');
        let mut s_c = "m".repeat(64 * 150 - 1);
        s_c.push('y');
        let arm = MatchArm {
            pattern: sp(
                Pattern::Or(vec![
                    sp(Pattern::Lit(Lit::String(s_a)), &span),
                    sp(Pattern::Lit(Lit::String(s_b)), &span),
                ]),
                &span,
            ),
            guard: None,
            body: sp(SST::Base(Base::Lit(Lit::Unit)), &span),
        };
        let inter_ty = Ty::Intersection(vec![
            Ty::Named("OpaqueTag".to_string(), Vec::new()),
            Ty::singleton_str(s_c.as_str()),
        ]);

        // 1. Dead-arm skip inside intersection arm still charges Case 5 steps
        //    to self.limits.unify_steps.
        let mut u = Unifier::new(&meta);
        let mut st = SetMatchState {
            remaining: inter_ty.clone(),
            remaining_boxed: None,
            result_ty: None,
            inter_inferred_outputs: Vec::new(),
            covered_structural: Vec::new(),
            in_inter: true,
        };
        let before = u.limits.unify_steps;
        let exec = u
            .enter_set_match_arm(&mut st, &arm, &EffectRow::Empty)
            .expect("single Case 5 arm fits within MAX_UNIFY_STEPS");
        assert!(exec.is_none());
        let delta = u.limits.unify_steps - before;
        assert!(
            delta >= 300,
            "expected enter_set_match_arm to charge Case 5 fallback steps, got {}",
            delta
        );

        // 2. Repeated Case 5 arms trip MAX_UNIFY_STEPS cleanly.
        let mut u_exhaust = Unifier::new(&meta);
        let mut hit_limit = false;
        for _ in 0..(MAX_UNIFY_STEPS / delta + 5) {
            let mut st_loop = SetMatchState {
                remaining: inter_ty.clone(),
                remaining_boxed: None,
                result_ty: None,
                inter_inferred_outputs: Vec::new(),
                covered_structural: Vec::new(),
                in_inter: true,
            };
            if u_exhaust
                .enter_set_match_arm(&mut st_loop, &arm, &EffectRow::Empty)
                .is_err()
            {
                hit_limit = true;
                break;
            }
        }
        assert!(
            hit_limit,
            "repeated Case 5 fallback narrowing must trip MAX_UNIFY_STEPS"
        );

        // 3. Case 5 None fallback near MAX_UNIFY_STEPS fails closed before
        //    falling through to Case 6.
        let wide_arm = MatchArm {
            pattern: sp(
                Pattern::Or(
                    (0..8usize)
                        .map(|i| {
                            let mut s = "m".repeat(64 * 150 - 1);
                            s.push(char::from(b'a' + (i as u8)));
                            sp(Pattern::Lit(Lit::String(s)), &span)
                        })
                        .collect(),
                ),
                &span,
            ),
            guard: None,
            body: sp(SST::Base(Base::Lit(Lit::Unit)), &span),
        };
        let mut u_near = Unifier::new(&meta);
        u_near.limits.unify_steps = MAX_UNIFY_STEPS - 20;
        let mut st_near = SetMatchState {
            remaining: inter_ty,
            remaining_boxed: None,
            result_ty: None,
            inter_inferred_outputs: Vec::new(),
            covered_structural: Vec::new(),
            in_inter: true,
        };
        let err = u_near
            .enter_set_match_arm(&mut st_near, &wide_arm, &EffectRow::Empty)
            .err()
            .expect("Case 5 None fallback near MAX_UNIFY_STEPS must fail closed");
        assert!(
            err.reason().contains("complexity limit"),
            "unexpected error reason: {}",
            err.reason()
        );
    }

    #[test]
    fn r18_a_l1_is_irrefutable_for_ty_ref_literal_singletons() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Unit literal.
        let p_unit = Pattern::Lit(Lit::Unit);
        assert_eq!(u.is_irrefutable_for_ty_ref(&p_unit, &Ty::Unit), Some(true));
        assert_eq!(u.is_irrefutable_for_ty_ref(&p_unit, &Ty::Int), Some(false));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_unit, &Ty::union(vec![Ty::Int, Ty::Unit])),
            Some(false)
        );

        // Integer singleton.
        let p_int = Pattern::Lit(Lit::Integer(42));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_int, &Ty::singleton_int(42)),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_int, &Ty::singleton_int(7)),
            Some(false)
        );
        assert_eq!(u.is_irrefutable_for_ty_ref(&p_int, &Ty::Int), Some(false));

        // String singleton.
        let p_str = Pattern::Lit(Lit::String("alpha".to_string()));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_str, &Ty::singleton_str("alpha")),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_str, &Ty::singleton_str("beta")),
            Some(false)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_str, &Ty::String),
            Some(false)
        );

        // Boolean singleton.
        let p_bool = Pattern::Lit(Lit::Boolean(true));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_bool, &Ty::singleton_bool(true)),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_bool, &Ty::singleton_bool(false)),
            Some(false)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_bool, &Ty::Bool),
            Some(false)
        );

        // Keyword singleton.
        let p_kw = Pattern::Lit(Lit::Keyword("ready".to_string()));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_kw, &Ty::singleton_keyword("ready")),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_kw, &Ty::singleton_keyword("busy")),
            Some(false)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_kw, &Ty::Keyword),
            Some(false)
        );

        // Wrapped As and Typed patterns unwrap zero-copy via pattern_exact_lit.
        let p_as = Pattern::As(
            sp(UniqueSymbol(1), &span),
            Box::new(sp(Pattern::Lit(Lit::String("alpha".to_string())), &span)),
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_as, &Ty::singleton_str("alpha")),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_as, &Ty::singleton_str("gamma")),
            Some(false)
        );

        let p_typed = Pattern::Typed(
            Box::new(sp(Pattern::Lit(Lit::Keyword("ready".to_string())), &span)),
            Box::new(sp(TypeExpr::Wildcard, &span)),
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_typed, &Ty::singleton_keyword("ready")),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_typed, &Ty::singleton_keyword("idle")),
            Some(false)
        );

        // Linked Ty::Var dereferences to exact singleton cleanly.
        let v = u.fresh_ty_var(VarKind::Any);
        let Ty::Var(vid) = v else {
            panic!("expected fresh type variable");
        };
        u.arena.ty_vars[vid.0] = TyVarState::Link(Ty::singleton_str("linked"));
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&Pattern::Lit(Lit::String("linked".to_string())), &v),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&Pattern::Lit(Lit::String("other".to_string())), &v),
            Some(false)
        );

        // Nested tuple and or-patterns containing exact singletons.
        let p_tup = Pattern::Tuple(vec![
            sp(Pattern::Lit(Lit::Integer(42)), &span),
            sp(Pattern::Lit(Lit::Keyword("ready".to_string())), &span),
        ]);
        assert_eq!(
            u.is_irrefutable_for_ty_ref(
                &p_tup,
                &Ty::Tuple(vec![Ty::singleton_int(42), Ty::singleton_keyword("ready")]),
            ),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(
                &p_tup,
                &Ty::Tuple(vec![Ty::singleton_int(42), Ty::singleton_keyword("busy")]),
            ),
            Some(false)
        );

        let p_or = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String("a".to_string())), &span),
            sp(Pattern::Lit(Lit::String("b".to_string())), &span),
        ]);
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_or, &Ty::singleton_str("b")),
            Some(true)
        );
        assert_eq!(
            u.is_irrefutable_for_ty_ref(&p_or, &Ty::singleton_str("c")),
            Some(false)
        );
    }

    #[test]
    fn r1_a_m1_or_wildcard_prescan_is_metered_with_and_without_wildcard() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let u = Unifier::new(&meta);

        // Helper: wrap `leaf` inside `depth` layers of nested `Or` + `As` + `Typed`.
        let wrap_nested = |mut pat: Pattern<UniqueSymbol>, depth: usize| -> Pattern<UniqueSymbol> {
            for i in 0..depth {
                pat = match i % 3 {
                    0 => Pattern::Or(vec![
                        sp(Pattern::Lit(Lit::Integer(i as i64)), &span),
                        sp(pat, &span),
                    ]),
                    1 => Pattern::As(sp(UniqueSymbol(i + 1), &span), Box::new(sp(pat, &span))),
                    _ => Pattern::Typed(
                        Box::new(sp(pat, &span)),
                        Box::new(sp(TypeExpr::Wildcard, &span)),
                    ),
                };
            }
            pat
        };

        // 1. Nested `Pattern::Or` WITHOUT wildcard inside a tuple/union charges
        //    all scanned nodes to `ctx.consumed` even when the first alternative
        //    returns `None` on an opaque alias, and exhausts cleanly when over budget.
        let inner_non_wc = Pattern::Or(
            (0..200i64)
                .map(|i| sp(Pattern::Lit(Lit::Integer(i)), &span))
                .collect(),
        );
        let nested_non_wc = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String("stop".to_string())), &span),
            sp(wrap_nested(inner_non_wc, 18), &span),
        ]);
        let tuple_non_wc = Pattern::Tuple(vec![
            sp(nested_non_wc, &span),
            sp(Pattern::Lit(Lit::Integer(1)), &span),
        ]);
        let union_ty = Ty::union(vec![
            Ty::Tuple(vec![Ty::Named("OpaqueAlias".to_string(), Vec::new()), Ty::Int]),
            Ty::String,
        ]);
        let (dom_non_wc, steps_non_wc) = u.pattern_domain_against(&tuple_non_wc, &union_ty);
        assert_eq!(dom_non_wc, None);
        assert!(
            steps_non_wc >= 200,
            "non-wildcard pre-scan must charge every visited node, got {} steps",
            steps_non_wc
        );

        let huge_non_wc_or = Pattern::Or(
            (0..(PATTERN_DOMAIN_BUDGET + 250) as i64)
                .map(|i| sp(Pattern::Lit(Lit::Integer(i)), &span))
                .collect(),
        );
        let huge_tuple_non_wc = Pattern::Tuple(vec![
            sp(huge_non_wc_or, &span),
            sp(Pattern::Lit(Lit::Integer(1)), &span),
        ]);
        let (huge_dom_non_wc, huge_steps_non_wc) =
            u.pattern_domain_against(&huge_tuple_non_wc, &union_ty);
        assert_eq!(huge_dom_non_wc, None);
        assert!(
            huge_steps_non_wc >= PATTERN_DOMAIN_BUDGET,
            "over-budget non-wildcard pre-scan must fail closed at budget, got {}",
            huge_steps_non_wc
        );
        assert!(
            huge_steps_non_wc <= PATTERN_DOMAIN_BUDGET + 16,
            "over-budget non-wildcard pre-scan must stop immediately upon exhaustion, got {}",
            huge_steps_non_wc
        );

        // Deeply nested `Or`/`As`/`Typed` without wildcard fails closed iteratively without recursion overflow.
        let opaque_ty = Ty::Named("OpaqueAlias".to_string(), Vec::new());
        let deep_non_wc = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String("stop".to_string())), &span),
            sp(
                wrap_nested(Pattern::Lit(Lit::Integer(0)), PATTERN_DOMAIN_BUDGET * 2),
                &span,
            ),
        ]);
        let (deep_dom, deep_steps) = u.pattern_domain_against(&deep_non_wc, &opaque_ty);
        assert_eq!(deep_dom, None);
        assert!(deep_steps >= PATTERN_DOMAIN_BUDGET);
        assert!(deep_steps <= PATTERN_DOMAIN_BUDGET + 16);

        // 2. Nested `Pattern::Or` WITH wildcard within budget returns exact `Some(ty)`
        //    and charges every visited node along the way (both concrete and opaque).
        let within_wc = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::Integer(1)), &span),
            sp(wrap_nested(Pattern::Wildcard, 12), &span),
            sp(Pattern::Lit(Lit::Integer(99)), &span),
        ]);
        let concrete_ty = Ty::Tuple(vec![Ty::Int, Ty::String]);
        let (ok_dom, ok_steps) = u.pattern_domain_against(&within_wc, &concrete_ty);
        assert_eq!(ok_dom, Some(concrete_ty.clone()));
        assert!(
            ok_steps >= 14,
            "within-budget wildcard scan must charge traversed wrapper nodes, got {}",
            ok_steps
        );

        let opaque_wc = Pattern::Or(vec![
            sp(Pattern::Lit(Lit::String("stop".to_string())), &span),
            sp(wrap_nested(Pattern::Wildcard, 18), &span),
            sp(Pattern::Lit(Lit::Integer(99)), &span),
        ]);
        let (opaque_ok_dom, opaque_ok_steps) = u.pattern_domain_against(&opaque_wc, &opaque_ty);
        assert_eq!(opaque_ok_dom, Some(opaque_ty.clone()));
        assert!(
            opaque_ok_steps >= 20,
            "within-budget wildcard fallback on opaque type must charge traversed nodes, got {}",
            opaque_ok_steps
        );

        // 3. Wide `Pattern::Or` WITH trailing wildcard beyond `PATTERN_DOMAIN_BUDGET`
        //    cuts off before scanning to the wildcard and fails closed with `None`.
        let mut wide_with_wc: Vec<Spanned<Pattern<UniqueSymbol>>> =
            (0..(PATTERN_DOMAIN_BUDGET + 400) as i64)
                .map(|i| sp(Pattern::Lit(Lit::Integer(i)), &span))
                .collect();
        wide_with_wc.push(sp(Pattern::Wildcard, &span));
        let wide_wc_pat = Pattern::Or(wide_with_wc.clone());
        let (cut_dom, cut_steps) = u.pattern_domain_against(&wide_wc_pat, &Ty::Int);
        assert_eq!(cut_dom, None);
        assert!(
            cut_steps >= PATTERN_DOMAIN_BUDGET,
            "over-budget wildcard scan must reach budget before failing closed, got {}",
            cut_steps
        );
        assert!(
            cut_steps <= PATTERN_DOMAIN_BUDGET + 16,
            "over-budget wildcard scan must stop before scanning trailing alternatives, got {}",
            cut_steps
        );

        let (cut_opaque_dom, cut_opaque_steps) =
            u.pattern_domain_against(&Pattern::Or(wide_with_wc), &opaque_ty);
        assert_eq!(cut_opaque_dom, None);
        assert!(cut_opaque_steps >= PATTERN_DOMAIN_BUDGET);
        assert!(cut_opaque_steps <= PATTERN_DOMAIN_BUDGET + 16);
    }

    #[test]
    fn w12a_narrow_ty_by_exact_lit_meters_steps_and_fails_closed() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // 1. Direct `narrow_ty_by_exact_lit` charges string and union member work.
        let long_a = "a".repeat(64 * 80);
        let long_b = "b".repeat(64 * 80);
        let lit_ty = Ty::singleton_str(long_a.as_str());
        let scrut = Ty::Union(vec![
            Ty::singleton_str(long_a.as_str()),
            Ty::singleton_str(long_b.as_str()),
            Ty::Named("OpaqueAlias".to_string(), Vec::new()),
        ]);
        let mut u = Unifier::new(&meta);
        let before = u.limits.unify_steps;
        let narrowed = u
            .narrow_ty_by_exact_lit(&scrut, &lit_ty, false, &span)
            .expect("narrow_ty_by_exact_lit within budget must succeed");
        assert!(!matches!(narrowed, Ty::Never));
        let delta = u.limits.unify_steps - before;
        assert!(
            delta >= 200,
            "narrow_ty_by_exact_lit must charge string and union cost, got {}",
            delta
        );

        // 2. Near `MAX_UNIFY_STEPS`, `narrow_ty_by_exact_lit` fails closed cleanly.
        let mut u_near = Unifier::new(&meta);
        u_near.limits.unify_steps = MAX_UNIFY_STEPS - 10;
        let err = u_near
            .narrow_ty_by_exact_lit(&scrut, &lit_ty, true, &span)
            .expect_err("narrow_ty_by_exact_lit near MAX_UNIFY_STEPS must fail closed");
        assert!(
            err.reason().contains("complexity limit"),
            "unexpected error reason: {}",
            err.reason()
        );

        // 3. Case 4 literal arm pre-charges long string literal cost before allocation.
        let huge_lit = "z".repeat(64 * 120);
        let arm = MatchArm {
            pattern: sp(Pattern::Lit(Lit::String(huge_lit)), &span),
            guard: None,
            body: sp(SST::Base(Base::Lit(Lit::Unit)), &span),
        };
        let mut u_case4 = Unifier::new(&meta);
        u_case4.limits.unify_steps = MAX_UNIFY_STEPS - 15;
        let mut st = SetMatchState {
            remaining: Ty::String,
            remaining_boxed: None,
            result_ty: None,
            inter_inferred_outputs: Vec::new(),
            covered_structural: Vec::new(),
            in_inter: false,
        };
        let err_case4 = u_case4
            .enter_set_match_arm(&mut st, &arm, &EffectRow::Empty)
            .err()
            .expect("Case 4 long string pattern near MAX_UNIFY_STEPS must fail closed");
        assert!(
            err_case4.reason().contains("complexity limit"),
            "unexpected Case 4 error: {}",
            err_case4.reason()
        );
    }

    #[test]
    fn w12a_case6_reuses_boxed_remaining_and_meters_synthesize_pattern_target_ty() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // Build a 128-leaf tuple type to verify Case 6 caches `remaining_boxed`.
        let mut big = Ty::Tuple(vec![Ty::Int; 16]);
        big = Ty::Tuple(vec![big.clone(), big.clone(), big.clone(), big]);
        let pair_ty = Ty::Tuple(vec![big, Ty::singleton_int(1)]);

        let arm = MatchArm {
            pattern: sp(Pattern::Wildcard, &span),
            guard: Some(sp(SST::Base(Base::Lit(Lit::Boolean(true))), &span)),
            body: sp(SST::Base(Base::Lit(Lit::Unit)), &span),
        };

        let mut u = Unifier::new(&meta);
        let mut st = SetMatchState {
            remaining: pair_ty.clone(),
            remaining_boxed: None,
            result_ty: None,
            inter_inferred_outputs: Vec::new(),
            covered_structural: Vec::new(),
            in_inter: true,
        };
        let s0 = u.limits.unify_steps;
        let _ = u
            .enter_set_match_arm(&mut st, &arm, &EffectRow::Empty)
            .expect("first guarded Case 6 arm must succeed");
        let first_delta = u.limits.unify_steps - s0;
        assert!(
            matches!(st.remaining_boxed, Some(Ty::Var(_))),
            "first guarded Case 6 arm must populate cached remaining_boxed handle"
        );
        let s1 = u.limits.unify_steps;
        let _ = u
            .enter_set_match_arm(&mut st, &arm, &EffectRow::Empty)
            .expect("second guarded Case 6 arm must reuse cached remaining_boxed");
        let second_delta = u.limits.unify_steps - s1;
        assert!(
            second_delta < first_delta,
            "second guarded Case 6 arm must avoid re-cloning remaining: first={}, second={}",
            first_delta,
            second_delta
        );

        // `synthesize_pattern_target_ty` pre-charges clone cost and fails closed near limit.
        let matched = vec![
            Ty::Tuple(vec![pair_ty.clone(), Ty::Int]),
            Ty::Tuple(vec![pair_ty, Ty::String]),
        ];
        let pat = Pattern::Tuple(vec![
            sp(Pattern::Wildcard, &span),
            sp(Pattern::Wildcard, &span),
        ]);
        let mut u_syn = Unifier::new(&meta);
        let syn_before = u_syn.limits.unify_steps;
        let syn_ty = u_syn
            .synthesize_pattern_target_ty(&matched, &pat, &span)
            .expect("tuple target synthesis within budget must succeed");
        assert!(matches!(syn_ty, Ty::Tuple(ref xs) if xs.len() == 2));
        assert!(
            u_syn.limits.unify_steps - syn_before >= 100,
            "synthesize_pattern_target_ty must charge cloned tuple elements"
        );

        let mut u_syn_near = Unifier::new(&meta);
        u_syn_near.limits.unify_steps = MAX_UNIFY_STEPS - 5;
        let err = u_syn_near
            .synthesize_pattern_target_ty(&matched, &pat, &span)
            .expect_err("synthesize_pattern_target_ty near MAX_UNIFY_STEPS must fail closed");
        assert!(err.reason().contains("complexity limit"));
    }

    #[test]
    fn w12a_fmt_portable_renders_empty_closed_record_as_braces() {
        let meta = HoistMeta::default();
        let u = Unifier::new(&meta);

        let empty_closed = PortableRepArg::Portable(PortableTypeExpr::Record {
            fields: Vec::new(),
            open: false,
        });
        assert_eq!(u.display_rep_arg(&empty_closed), "{}");

        let empty_open = PortableRepArg::Portable(PortableTypeExpr::Record {
            fields: Vec::new(),
            open: true,
        });
        assert_eq!(u.display_rep_arg(&empty_open), "{ .. }");

        let single_closed = PortableRepArg::Portable(PortableTypeExpr::Record {
            fields: vec![("x".to_string(), PortableTypeExpr::Int)],
            open: false,
        });
        assert_eq!(u.display_rep_arg(&single_closed), "{ x :: Int }");
    }

    #[test]
    fn wave13a2_r3_negated_container_soundness_shadow_and_dag_budget() {
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // R3-C1a: Flexible open record `{ .. }` (`UnboundField`) MUST classify
        // as `Partial`, NOT `Full`, and `ty_pred_outcome` must report `(true, true)`.
        let flex_rv = u.fresh_field_row_var();
        let flex_rec = Ty::Record(FieldRow::Var(flex_rv));
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&flex_rec, TypePred::Record, 0, &mut steps),
            NegContainerRelation::Partial
        );
        let neg_flex_rec = Ty::Neg(Box::new(flex_rec));
        assert_eq!(
            u.ty_pred_outcome(&neg_flex_rec, TypePred::Record),
            (true, true)
        );
        assert_eq!(
            u.narrow_ty_by_pred(&neg_flex_rec, TypePred::Record, false),
            neg_flex_rec
        );

        // R3-C1b: Unbound `Ty::Var` carrying an empty `RecordConstraint` MUST
        // classify as `Partial`, NOT `Full`, and `ty_pred_outcome` must report `(true, true)`.
        let rc_var = u.fresh_record_var(crate::common::RecordConstraint::any());
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&rc_var, TypePred::Record, 0, &mut steps),
            NegContainerRelation::Partial
        );
        assert_eq!(
            u.classify_negated_member_for_container(&rc_var, TypePred::List, 0, &mut steps),
            NegContainerRelation::Disjoint
        );
        let neg_rc_var = Ty::Neg(Box::new(rc_var));
        assert_eq!(
            u.ty_pred_outcome(&neg_rc_var, TypePred::Record),
            (true, true)
        );
        assert_eq!(
            u.narrow_ty_by_pred(&neg_rc_var, TypePred::Record, false),
            neg_rc_var
        );

        // Positive control: a dynamic record row (explicitly registered in
        // `dynamic_record_rows`) still classifies as `Full`.
        let dyn_rec = Ty::Record(u.fresh_dynamic_record_row());
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&dyn_rec, TypePred::Record, 0, &mut steps),
            NegContainerRelation::Full
        );
        let neg_dyn_rec = Ty::Neg(Box::new(dyn_rec));
        assert_eq!(
            u.ty_pred_outcome(&neg_dyn_rec, TypePred::Record),
            (false, true)
        );
        assert_eq!(
            u.narrow_ty_by_pred(&neg_dyn_rec, TypePred::Record, false),
            Ty::Never
        );

        // R3-A-L1: User alias shadowing built-in name `Json` (`type Json = List[Int]`)
        // MUST NOT fall through to the built-in disjoint list.
        let json_qname = format!("Json{}user.1", crate::common::NOMINAL_PROVENANCE_SEP);
        u.scopes.canonical_type_defs.insert(
            json_qname.clone(),
            TypeDef::Alias {
                name: "Json".to_string(),
                qualified_name: json_qname.clone(),
                param_count: 0,
                target: PortableTypeExpr::List(Box::new(PortableTypeExpr::Int)),
            },
        );
        let user_json = Ty::Named(json_qname, Vec::new());
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&user_json, TypePred::List, 0, &mut steps),
            NegContainerRelation::Partial
        );
        assert_eq!(u.ty_pred_outcome(&user_json, TypePred::List), (true, true));
        // Unresolved built-in `Json` (lookup == None) remains disjoint from `List`.
        let builtin_json = Ty::Named("Json".to_string(), Vec::new());
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&builtin_json, TypePred::List, 0, &mut steps),
            NegContainerRelation::Disjoint
        );

        // R3-B-H2: Deep nested intersections (> 16) and branching DAGs (2^16 paths)
        // must fail closed cleanly within the step budget without stack overflow.
        let mut deep_neg = Ty::Neg(Box::new(Ty::Int));
        for _ in 0..32 {
            deep_neg = Ty::Intersection(vec![deep_neg]);
        }
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert!(!u.is_pure_negation_ty(&deep_neg, 0, &mut steps));
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_pure_neg_for_container(&deep_neg, TypePred::List, 0, &mut steps),
            NegContainerRelation::Partial
        );

        // Binary branching intersection of negations (depth 14 => 2^14 = 16384 leaves
        // if unmetered) must trip `NEG_CONTAINER_STEP_LIMIT` and fail closed.
        let mut dag_neg = Ty::Neg(Box::new(Ty::Int));
        for _ in 0..14 {
            dag_neg = Ty::Intersection(vec![dag_neg.clone(), dag_neg]);
        }
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert!(!u.is_pure_negation_ty(&dag_neg, 0, &mut steps));
        assert_eq!(steps, 0);
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_pure_neg_for_container(&dag_neg, TypePred::List, 0, &mut steps),
            NegContainerRelation::Partial
        );
        assert_eq!(steps, 0);

        // Binary branching union inside a negated member must also trip step limit.
        let mut dag_union = Ty::Int;
        for _ in 0..14 {
            dag_union = Ty::Union(vec![dag_union.clone(), dag_union]);
        }
        let mut steps = NEG_CONTAINER_STEP_LIMIT;
        assert_eq!(
            u.classify_negated_member_for_container(&dag_union, TypePred::List, 0, &mut steps),
            NegContainerRelation::Partial
        );
        assert_eq!(steps, 0);
    }
}
