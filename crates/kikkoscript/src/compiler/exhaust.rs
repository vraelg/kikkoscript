//! Compile-time `match` exhaustiveness and redundancy checking using
//! Maranget's pattern-matrix usefulness algorithm (*"Warnings for pattern
//! matching"*, JFP 2007).
//!
//! For every `match` expression verified by [`Unifier`](super::Unifier):
//! 1. **Redundancy**: Each arm `i` is checked for usefulness against arms
//!    `0..i`. Any unreachable arm fails compilation with a pinpoint span.
//! 2. **Exhaustiveness**: After all arms are added, a witness search checks
//!    whether any value of the scrutinee type could fall through; if so,
//!    compilation fails with a concrete missing counterexample pattern (such
//!    as `False`, `Branch _`, `[_, .._]`, or `(False, True)`).

use crate::{
    common::{
        Lit,
        Span,
        FieldRow, SingletonTy, Ty, TyVarId,
    },
    compat::*,
    compiler::syntax::{Note, Syntax},
    construct::{
        symbol::UniqueSymbol,
        tree::{MatchArm, Pattern},
    },
};

#[derive(Debug, Clone)]
struct CtorPat {
    ctor: Ctor,
    args: Vec<Pat>,
}

/// Normalized internal pattern representation for the usefulness matrix.
#[derive(Debug, Clone)]
enum Pat {
    Wildcard,
    /// Pure type-predicate union guard (e.g. `| s if is-string s -> ...` or
    /// `| x if not (is-int x) -> ...`) that matches any value belonging to
    /// one of `matched_members`.
    TypeGuard(Arc<[Ty]>),
    Ctor(Arc<CtorPat>),
    /// Disjunctive or-pattern kept lazily in the matrix so nested `(A | B, C | D)`
    /// avoids eager `2^k` row expansion and stays bounded by `MAX_EXHAUST_STEPS`.
    Or(Arc<[Pat]>),
}

impl Pat {
    #[inline]
    fn ctor(ctor: Ctor, args: Vec<Pat>) -> Self {
        Pat::Ctor(Arc::new(CtorPat { ctor, args }))
    }

    #[inline]
    fn or(alts: Vec<Pat>) -> Self {
        Pat::Or(Arc::from(alts))
    }

    #[inline]
    fn type_guard(matched: Vec<Ty>) -> Self {
        Pat::TypeGuard(Arc::from(matched))
    }
}

/// Visits every non-`Pat::Or` head pattern inside `pat` iteratively.
fn visit_head_pats<'a, F: FnMut(&'a Pat)>(pat: &'a Pat, f: &mut F) {
    let mut stack = vec![pat];
    while let Some(cur) = stack.pop() {
        if let Pat::Or(alts) = cur {
            for alt in alts.iter().rev() {
                stack.push(alt);
            }
        } else {
            f(cur);
        }
    }
}

fn pat_has_list_any(pat: &Pat) -> bool {
    let mut found = false;
    visit_head_pats(pat, &mut |p| {
        if matches!(p, Pat::Ctor(c) if matches!(c.ctor, Ctor::ListAny)) {
            found = true;
        }
    });
    found
}

fn normalize_list_any_pat(pat: &Pat) -> Pat {
    match pat {
        Pat::Ctor(c) if matches!(c.ctor, Ctor::ListAny) => {
            c.args.first().cloned().unwrap_or(Pat::Wildcard)
        }
        Pat::Or(alts) => Pat::or(alts.iter().map(normalize_list_any_pat).collect()),
        other => other.clone(),
    }
}

/// Optional Hybrid B union type-guard coverage metadata for a single `match` arm.
#[derive(Debug, Clone)]
pub(crate) enum ArmGuardKind {
    /// Standard pattern arm (unguarded or guarded by an arbitrary runtime predicate).
    Normal,
    /// Arm whose guard is a pure type-predicate test (`is-* x` or `not (is-* x)`)
    /// matching `matched_members` unconditionally.
    PureTypeGuard(Vec<Ty>),
    /// Arm whose guard narrows via `and (is-* x) extra_cond`: only matches
    /// `matched_members` for dead-arm checking, but cannot satisfy exhaustiveness
    /// because `extra_cond` may evaluate to `False`.
    PartialTypeGuard(Vec<Ty>),
}

/// Canonical head constructor for pattern matrix specialization.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Ctor {
    Unit,
    Bool(bool),
    Int(i64),
    /// Bit-encoded `f64` for exact `Eq`/`Ord` without NaN pitfalls.
    Float(u64),
    /// Exact normalized rational `(num, den)` for `Rat` / `Decimal` patterns.
    Rat(i128, u128),
    /// Compiled regex literal (formatted as `rx...{...}`).
    Regex(String),
    String(String),
    Keyword(String),
    Tuple(usize),
    ListNil,
    ListCons,
    /// Spread-only list pattern `[..r]` (matches any runtime list, never non-lists).
    ListAny,
    /// Product over a fixed sorted set of record field names for this column.
    /// `nominal` preserves the canonical qualified name of nominal `record`
    /// patterns (`A { x }`) so distinct nominal records in a union never erase
    /// to the same structural constructor; `None` denotes unqualified `{ x }`.
    /// `extra_keys` records pattern keys absent from an open structural record's
    /// statically known fields, expanded as `(present :: Bool, value :: unknown)`
    /// column pairs so optional tail keys remain refutable while preserving
    /// redundancy checks.
    Record {
        nominal: Option<String>,
        keys: Vec<String>,
        extra_keys: Vec<String>,
    },
    /// Nominal label or declared ADT constructor (payload arity = 1, or 0 for
    /// unit-payload nullary display formatting).
    Label(String),
}

impl Ctor {
    fn arity(&self) -> usize {
        match self {
            Ctor::Unit
            | Ctor::Bool(_)
            | Ctor::Int(_)
            | Ctor::Float(_)
            | Ctor::Rat(_, _)
            | Ctor::Regex(_)
            | Ctor::String(_)
            | Ctor::Keyword(_)
            | Ctor::ListNil => 0,
            Ctor::Tuple(n) => *n,
            Ctor::ListCons => 2,
            Ctor::ListAny => 1,
            Ctor::Record {
                keys, extra_keys, ..
            } => keys.len() + extra_keys.len() * 2,
            Ctor::Label(_) => 1,
        }
    }

    #[inline]
    fn is_nullary_scalar(&self) -> bool {
        matches!(
            self,
            Ctor::Unit
                | Ctor::Bool(_)
                | Ctor::Int(_)
                | Ctor::Float(_)
                | Ctor::Rat(_, _)
                | Ctor::Regex(_)
                | Ctor::String(_)
                | Ctor::Keyword(_)
                | Ctor::ListNil
        )
    }
}

/// Resolved structural shape of a nominal `Ty::Named` type for Maranget
/// exhaustiveness checking (either an unsealed ADT's constructor list or an
/// unsealed nominal `record`'s field map).
#[derive(Debug, Clone)]
pub(crate) enum ExhaustTypeInfo {
    Adt(Vec<(String, Ty, bool)>),
    Record(BTreeMap<String, Ty>),
}

/// Hard step cap on Maranget pattern-matrix specialization so adversarial
/// wide-tuple matches cannot cause exponential compile-time DoS.
const MAX_EXHAUST_STEPS: usize = 50_000;

#[inline]
fn charge_exhaust(steps: &mut usize, cost: usize) -> Result<(), ()> {
    *steps = steps.saturating_add(cost);
    if *steps > MAX_EXHAUST_STEPS {
        Err(())
    } else {
        Ok(())
    }
}

/// Borrowed zero-allocation lookup context supplied to Maranget pattern
/// lowering and exhaustiveness checking (`R20-A-H1`), replacing per-match
/// cloning of all in-scope struct-variant constructors and nominal records.
pub(crate) trait ExhaustLookup {
    fn is_struct_variant_ctor(&self, name: &str) -> bool;
    fn nominal_record_qname(&self, name: &str) -> Option<&str>;
    fn resolve_adt_ctors(&mut self, name: &str, args: &[Ty]) -> Option<ExhaustTypeInfo>;
}

/// Runs compile-time redundancy and exhaustiveness checks on a typed `match`.
pub(crate) fn check_match<T, L: ExhaustLookup>(
    arms: &[MatchArm<T, UniqueSymbol>],
    scrut_ty: &Ty,
    match_span: &Span,
    lookup: &mut L,
) -> Result<(), Syntax> {
    let guard_kinds = vec![ArmGuardKind::Normal; arms.len()];
    check_match_with_guards(arms, &guard_kinds, scrut_ty, match_span, lookup)
}

/// Unified Maranget pattern-matrix redundancy and exhaustiveness checker for
/// both standard HM scrutinees and Hybrid B `Ty::Union` scrutinees (including
/// pure `is-*` / `not (is-*)` type-predicate arms and arbitrarily nested unions).
pub(crate) fn check_match_with_guards<T, L: ExhaustLookup>(
    arms: &[MatchArm<T, UniqueSymbol>],
    guard_kinds: &[ArmGuardKind],
    scrut_ty: &Ty,
    match_span: &Span,
    lookup: &mut L,
) -> Result<(), Syntax> {
    let mut matrix: Vec<Vec<Pat>> = Vec::with_capacity(arms.len());
    let col_tys = vec![scrut_ty.clone()];
    let mut steps = 0usize;
    let non_union_scrut = !matches!(scrut_ty, Ty::Union(_));
    let mut matrix_only_nullary_scalars = non_union_scrut;
    let mut seen_nullary_scalars: BTreeSet<Ctor> = BTreeSet::new();

    for (arm, guard_kind) in arms.iter().zip(guard_kinds.iter()) {
        let (pat, contributes_coverage) = match guard_kind {
            ArmGuardKind::PureTypeGuard(matched) => (Pat::type_guard(matched.clone()), true),
            ArmGuardKind::PartialTypeGuard(matched) => (Pat::type_guard(matched.clone()), false),
            ArmGuardKind::Normal => (
                lower_pattern(&arm.pattern.item, lookup),
                arm.guard.is_none(),
            ),
        };

        // Fast O(log N) redundancy check for flat 1-column switches over 0-arity
        // scalar constructors (`Int`, `String`, `Keyword`, `Bool`, `Unit`, `ListNil`,
        // etc.) when every preceding matrix row is also a 0-arity scalar constructor.
        // Mathematically equivalent to `is_useful(&matrix, &[pat], &[scrut_ty])`
        // without quadratic O(N^2) matrix rescanning on multi-thousand-arm switches.
        let fast_nullary_ctor = if matrix_only_nullary_scalars {
            match &pat {
                Pat::Ctor(c) if c.ctor.is_nullary_scalar() => Some(&c.ctor),
                _ => None,
            }
        } else {
            None
        };

        let useful = if let Some(ctor) = fast_nullary_ctor {
            charge_exhaust(&mut steps, 1).map_err(|()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            })?;
            !seen_nullary_scalars.contains(ctor)
        } else {
            let mut resolve_adt = |name: &str, args: &[Ty]| lookup.resolve_adt_ctors(name, args);
            is_useful(
                &matrix,
                core::slice::from_ref(&pat),
                &col_tys,
                &mut resolve_adt,
                &mut steps,
            )
            .map_err(|()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            })?
        };
        if !useful {
            return Err(Syntax::error_with_note(
                "Unreachable match arm: earlier arms already cover this pattern",
                Note::new_with_hint(
                    "Remove this redundant arm or move more specific patterns before broader ones",
                    &arm.pattern.span,
                ),
            ));
        }

        if contributes_coverage {
            if let Some(ctor) = fast_nullary_ctor {
                seen_nullary_scalars.insert(ctor.clone());
            } else {
                matrix_only_nullary_scalars = false;
            }
            matrix.push(vec![pat]);
        }
    }

    let mut resolve_adt = |name: &str, args: &[Ty]| lookup.resolve_adt_ctors(name, args);

    // For top-level union scrutinees, check each union member individually so
    // non-exhaustiveness errors identify either the exact concrete missing
    // pattern (e.g. `(True, False)`) or the exact unhandled union member type
    // (e.g. `String`).
    if let Ty::Union(members) = scrut_ty {
        let mut missing_members: Vec<String> = Vec::new();
        for member in members {
            let sub_mat = filter_matrix_for_member(&matrix, member, &mut resolve_adt, &mut steps)
                .map_err(|()| {
                    Syntax::error(
                        "Match exhaustiveness/redundancy check exceeded complexity limit",
                        match_span,
                    )
                })?;
            let witness_opt = find_witness(
                &sub_mat,
                &[Pat::Wildcard],
                core::slice::from_ref(member),
                &mut resolve_adt,
                &mut steps,
            )
            .map_err(|()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            })?;
            if let Some(mut witnesses) = witness_opt {
                let witness = witnesses.pop().unwrap_or(Pat::Wildcard);
                if matches!(witness, Pat::Wildcard) {
                    missing_members.push(member.to_string());
                } else {
                    let rendered = format_witness(&witness, member, &mut resolve_adt);
                    let hint = format!(
                        "Add a matching arm such as `| {} -> ...` (or a wildcard `| _ -> ...`)",
                        rendered
                    );
                    return Err(Syntax::error_with_note(
                        &format!(
                            "Non-exhaustive match on union: pattern `{}` is not covered for `{}`",
                            rendered, member
                        ),
                        Note::new_with_hint(&hint, match_span),
                    ));
                }
            }
        }
        if !missing_members.is_empty() {
            return Err(Syntax::error_with_note(
                &format!(
                    "Non-exhaustive match on union: unhandled type(s): {}",
                    missing_members.join(", ")
                ),
                Note::new_with_hint(
                    "Add arms handling each remaining union member (or a catch-all `| _ -> ...`)",
                    match_span,
                ),
            ));
        }
        return Ok(());
    }

    let witness_opt =
        find_witness(&matrix, &[Pat::Wildcard], &col_tys, &mut resolve_adt, &mut steps).map_err(
            |()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    match_span,
                )
            },
        )?;
    if let Some(mut witnesses) = witness_opt {
        let witness = witnesses.pop().unwrap_or(Pat::Wildcard);
        let rendered = format_witness(&witness, scrut_ty, &mut resolve_adt);
        let hint = if rendered == "_" {
            "Add a catch-all wildcard arm `| _ -> ...` to handle all remaining values".to_string()
        } else {
            format!(
                "Add a matching arm such as `| {} -> ...` (or a wildcard `| _ -> ...`)",
                rendered
            )
        };
        return Err(Syntax::error_with_note(
            &format!("Non-exhaustive match: pattern `{}` is not covered", rendered),
            Note::new_with_hint(&hint, match_span),
        ));
    }

    Ok(())
}

/// Computes which members of a `Ty::Union` are still NOT fully covered after
/// applying `covered_arms` (each either an unguarded `Pattern` or a pure
/// `TypeGuard`), using the Maranget pattern-matrix engine directly.
///
/// Used by Hybrid B union `match` typing so flow-sensitive Castagna subtraction
/// automatically narrows later binder/wildcard arms after multi-arm structural
/// coverage (for example `(True, True)`, `(True, False)`, `(False, _)` fully
/// subtracts `(Bool, Bool)` from `(Bool, Bool) | String`).
pub(crate) fn uncovered_union_members<L: ExhaustLookup>(
    covered_arms: &[(&Pattern<UniqueSymbol>, &ArmGuardKind)],
    members: &[Ty],
    lookup: &mut L,
) -> Result<Vec<Ty>, ()> {
    let mut matrix: Vec<Vec<Pat>> = Vec::with_capacity(covered_arms.len());
    for (pat, kind) in covered_arms {
        match kind {
            ArmGuardKind::PureTypeGuard(matched) => {
                matrix.push(vec![Pat::type_guard(matched.clone())]);
            }
            ArmGuardKind::PartialTypeGuard(_) => {}
            ArmGuardKind::Normal => {
                matrix.push(vec![lower_pattern(pat, lookup)]);
            }
        }
    }

    let mut resolve_adt = |name: &str, args: &[Ty]| lookup.resolve_adt_ctors(name, args);
    let mut steps = 0usize;
    let mut uncovered = Vec::new();
    for member in members {
        let sub_mat = filter_matrix_for_member(&matrix, member, &mut resolve_adt, &mut steps)?;
        let witness = find_witness(
            &sub_mat,
            &[Pat::Wildcard],
            core::slice::from_ref(member),
            &mut resolve_adt,
            &mut steps,
        )?;
        if witness.is_some() {
            uncovered.push(member.clone());
        }
    }
    Ok(uncovered)
}

/// Converts a KikkoScript surface [`Pattern`] into a normalized [`Pat`].
fn lower_pattern<L: ExhaustLookup>(pat: &Pattern<UniqueSymbol>, lookup: &L) -> Pat {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => Pat::Wildcard,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => lower_pattern(&inner.item, lookup),
        Pattern::Lit(lit) => match lit {
            Lit::Unit => Pat::ctor(Ctor::Unit, Vec::new()),
            Lit::Boolean(b) => Pat::ctor(Ctor::Bool(*b), Vec::new()),
            Lit::Integer(n) => Pat::ctor(Ctor::Int(*n), Vec::new()),
            Lit::Float(f) => Pat::ctor(Ctor::Float(f.to_bits()), Vec::new()),
            Lit::Rat(r) => Pat::ctor(Ctor::Rat(r.num(), r.den()), Vec::new()),
            Lit::Decimal(pair) => Pat::ctor(Ctor::Rat(pair.0.num(), pair.0.den()), Vec::new()),
            Lit::Regex(rx) => Pat::ctor(Ctor::Regex(rx.to_string()), Vec::new()),
            Lit::String(s) => Pat::ctor(Ctor::String(s.clone()), Vec::new()),
            Lit::Keyword(k) => Pat::ctor(Ctor::Keyword(k.clone()), Vec::new()),
        },
        Pattern::Label(tag, inner) => {
            Pat::ctor(Ctor::Label(tag.clone()), vec![lower_pattern(&inner.item, lookup)])
        }
        Pattern::Tuple(elems) => Pat::ctor(
            Ctor::Tuple(elems.len()),
            elems
                .iter()
                .map(|e| lower_pattern(&e.item, lookup))
                .collect(),
        ),
        Pattern::List { head, rest } => {
            if head.is_empty() {
                return match rest {
                    Some(r) => Pat::ctor(Ctor::ListAny, vec![lower_pattern(&r.item, lookup)]),
                    None => Pat::ctor(Ctor::ListNil, Vec::new()),
                };
            }
            let mut acc = match rest {
                Some(r) => lower_pattern(&r.item, lookup),
                None => Pat::ctor(Ctor::ListNil, Vec::new()),
            };
            for elem in head.iter().rev() {
                acc = Pat::ctor(Ctor::ListCons, vec![lower_pattern(&elem.item, lookup), acc]);
            }
            acc
        }
        Pattern::Record { name, fields, .. } => {
            let mut sorted: BTreeMap<String, Pat> = BTreeMap::new();
            for (k, sub) in fields {
                sorted
                    .entry(k.clone())
                    .or_insert_with(|| lower_pattern(&sub.item, lookup));
            }
            let keys: Vec<String> = sorted.keys().cloned().collect();
            let args: Vec<Pat> = sorted.into_values().collect();
            if let Some(ctor_name) = name {
                if lookup.is_struct_variant_ctor(ctor_name) {
                    let rec_pat = Pat::ctor(
                        Ctor::Record {
                            nominal: None,
                            keys,
                            extra_keys: Vec::new(),
                        },
                        args,
                    );
                    return Pat::ctor(Ctor::Label(ctor_name.clone()), vec![rec_pat]);
                }
                let qname = lookup
                    .nominal_record_qname(ctor_name)
                    .unwrap_or(ctor_name.as_str())
                    .to_string();
                return Pat::ctor(
                    Ctor::Record {
                        nominal: Some(qname),
                        keys,
                        extra_keys: Vec::new(),
                    },
                    args,
                );
            }
            Pat::ctor(
                Ctor::Record {
                    nominal: None,
                    keys,
                    extra_keys: Vec::new(),
                },
                args,
            )
        }
        Pattern::Or(alts) => {
            let mut flat = Vec::with_capacity(alts.len());
            for alt in alts {
                match lower_pattern(&alt.item, lookup) {
                    Pat::Or(nested) => flat.extend(nested.iter().cloned()),
                    other => flat.push(other),
                }
            }
            if flat.is_empty() {
                Pat::Wildcard
            } else if flat.len() == 1 {
                flat.pop().unwrap()
            } else {
                Pat::or(flat)
            }
        }
    }
}

/// Computes the complete finite constructor signature (if any) for `ty`, along
/// with each constructor's argument types.
///
/// Returns `Some(ctors)` when the type has a known finite constructor set
/// (e.g. `Bool`, `Unit`, `Tuple`, `List`, `Record`, closed `Variant`, declared
/// `Named` ADT), or `None` for infinite/open types (`Int`, `Float`, `String`,
/// open `Variant`, unconstrained `Var`).
fn complete_ctors<F>(
    ty: &Ty,
    col_pats: &[&Pat],
    resolve_adt_ctors: &mut F,
) -> Option<Vec<(Ctor, Vec<Ty>)>>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match ty {
        Ty::Unit => Some(vec![(Ctor::Unit, Vec::new())]),
        Ty::Bool => Some(vec![
            (Ctor::Bool(true), Vec::new()),
            (Ctor::Bool(false), Vec::new()),
        ]),
        Ty::Tuple(elems) => Some(vec![(Ctor::Tuple(elems.len()), elems.clone())]),
        Ty::List(elem) => Some(vec![
            (Ctor::ListNil, Vec::new()),
            (Ctor::ListCons, vec![(**elem).clone(), ty.clone()]),
        ]),
        Ty::Record(row) => {
            let (row_fields, tail) = row.flatten();
            let mut key_set: BTreeSet<String> = BTreeSet::new();
            let mut extra_set: BTreeSet<String> = BTreeSet::new();
            for pat in col_pats {
                visit_head_pats(pat, &mut |p| {
                    if let Pat::Ctor(c) = p {
                        if let Ctor::Record {
                            nominal: None,
                            keys,
                            ..
                        } = &c.ctor
                        {
                            for k in keys {
                                if row_fields.contains_key(k) {
                                    key_set.insert(k.clone());
                                } else if tail.is_some() {
                                    extra_set.insert(k.clone());
                                }
                            }
                        }
                    }
                });
            }
            let keys: Vec<String> = key_set.into_iter().collect();
            let extra_keys: Vec<String> = extra_set.into_iter().collect();
            let mut field_tys: Vec<Ty> = Vec::with_capacity(keys.len() + extra_keys.len() * 2);
            for k in &keys {
                field_tys.push(row_fields.get(k).cloned().unwrap_or(Ty::Unit));
            }
            for _ in &extra_keys {
                field_tys.push(Ty::Bool);
                field_tys.push(Ty::Var(TyVarId(usize::MAX)));
            }
            Some(vec![(
                Ctor::Record {
                    nominal: None,
                    keys,
                    extra_keys,
                },
                field_tys,
            )])
        }
        Ty::Variant(row) => {
            let (fields, tail) = row.flatten();
            if tail.is_some() || fields.is_empty() {
                // Open variant row: an unknown tag can always appear unless
                // covered by a wildcard/variable arm.
                None
            } else {
                Some(
                    fields
                        .into_iter()
                        .map(|(tag, payload)| (Ctor::Label(tag), vec![payload]))
                        .collect(),
                )
            }
        }
        Ty::Named(name, args) => match resolve_adt_ctors(name, args)? {
            ExhaustTypeInfo::Adt(ctors) => Some(
                ctors
                    .into_iter()
                    .map(|(tag, payload, _)| (Ctor::Label(tag), vec![payload]))
                    .collect(),
            ),
            ExhaustTypeInfo::Record(row_fields) => {
                let mut key_set: BTreeSet<String> = BTreeSet::new();
                for pat in col_pats {
                    visit_head_pats(pat, &mut |p| {
                        if let Pat::Ctor(c) = p {
                            if let Ctor::Record { nominal, keys, .. } = &c.ctor {
                                if nominal.is_none() || nominal.as_deref() == Some(name.as_str()) {
                                    for k in keys {
                                        if row_fields.contains_key(k) {
                                            key_set.insert(k.clone());
                                        }
                                    }
                                }
                            }
                        }
                    });
                }
                let keys: Vec<String> = key_set.into_iter().collect();
                let field_tys: Vec<Ty> = keys
                    .iter()
                    .map(|k| row_fields.get(k).cloned().unwrap_or(Ty::Unit))
                    .collect();
                Some(vec![(
                    Ctor::Record {
                        nominal: Some(name.clone()),
                        keys,
                        extra_keys: Vec::new(),
                    },
                    field_tys,
                )])
            }
        },
        Ty::Singleton(s) => Some(vec![(
            match s {
                SingletonTy::Bool(b) => Ctor::Bool(*b),
                SingletonTy::Int(n) => Ctor::Int(*n),
                SingletonTy::String(st) => Ctor::String(st.to_string()),
                SingletonTy::Keyword(kw) => Ctor::Keyword(kw.to_string()),
            },
            Vec::new(),
        )]),
        Ty::Int
        | Ty::Float
        | Ty::Rat
        | Ty::String
        | Ty::Keyword
        | Ty::Bytes
        | Ty::FloatArray
        | Ty::Regex
        | Ty::Map(_, _)
        | Ty::Set(_)
        | Ty::Var(_)
        | Ty::Function { .. }
        | Ty::EffectHandle { .. }
        | Ty::Skolem(_, _)
        | Ty::Union(_)
        | Ty::Never
        | Ty::Neg(_)
        | Ty::Intersection(_)
        | _ => None,
    }
}

/// Computes the argument types for a single constructor `ctor` applied to `ty`.
fn ctor_arg_types<F>(ctor: &Ctor, ty: &Ty, resolve_adt_ctors: &mut F) -> Vec<Ty>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match (ctor, ty) {
        (Ctor::Tuple(_), Ty::Tuple(elems)) => elems.clone(),
        (Ctor::ListCons, Ty::List(elem)) => vec![(**elem).clone(), ty.clone()],
        (
            Ctor::Record {
                keys, extra_keys, ..
            },
            Ty::Record(row),
        ) => {
            let (fields, _) = row.flatten();
            let mut out = Vec::with_capacity(keys.len() + extra_keys.len() * 2);
            for k in keys {
                out.push(fields.get(k).cloned().unwrap_or(Ty::Unit));
            }
            for _ in extra_keys {
                out.push(Ty::Bool);
                out.push(Ty::Var(TyVarId(usize::MAX)));
            }
            out
        }
        (
            Ctor::Record {
                keys, extra_keys, ..
            },
            Ty::Named(name, args),
        ) => {
            if let Some(ExhaustTypeInfo::Record(fields)) = resolve_adt_ctors(name, args) {
                let mut out = Vec::with_capacity(keys.len() + extra_keys.len() * 2);
                for k in keys {
                    out.push(fields.get(k).cloned().unwrap_or(Ty::Unit));
                }
                for _ in extra_keys {
                    out.push(Ty::Bool);
                    out.push(Ty::Var(TyVarId(usize::MAX)));
                }
                return out;
            }
            vec![Ty::Unit; keys.len() + extra_keys.len() * 2]
        }
        (Ctor::Label(tag), Ty::Variant(row)) => {
            let (fields, _) = row.flatten();
            vec![fields.get(tag).cloned().unwrap_or(Ty::Unit)]
        }
        (Ctor::Label(tag), Ty::Named(name, args)) => {
            if let Some(ExhaustTypeInfo::Adt(ctors)) = resolve_adt_ctors(name, args) {
                if let Some((_, payload, _)) = ctors.into_iter().find(|(t, _, _)| t == tag) {
                    return vec![payload];
                }
            }
            vec![Ty::Unit]
        }
        (c, _) => vec![Ty::Unit; c.arity()],
    }
}

/// Aligns a record pattern against the canonical `target_nominal`,
/// `target_keys`, and open-row `target_extra_keys` of the column, charging
/// `total_cols + tail_len` output cells against `MAX_EXHAUST_STEPS` BEFORE
/// allocating the row vector.
///
/// Returns `Ok(None)` whenever the pattern requires a key absent from both
/// `target_keys` and `target_extra_keys` (such as an extra field on a closed
/// structural or nominal record), ensuring incompatible record patterns can
/// never falsely cover the column.
fn expand_record_args_metered(
    pat: &Pat,
    target_nominal: Option<&str>,
    target_keys: &[String],
    target_extra_keys: &[String],
    tail_len: usize,
    steps: &mut usize,
) -> Result<Option<Vec<Pat>>, ()> {
    let total_cols = target_keys
        .len()
        .saturating_add(target_extra_keys.len().saturating_mul(2));
    match pat {
        Pat::Wildcard => {
            let row_cells = total_cols.saturating_add(tail_len);
            charge_exhaust(steps, row_cells)?;
            let mut out = Vec::with_capacity(row_cells);
            out.resize(total_cols, Pat::Wildcard);
            Ok(Some(out))
        }
        Pat::Ctor(c) => {
            let Ctor::Record {
                nominal: pat_nominal,
                keys: pat_keys,
                ..
            } = &c.ctor
            else {
                return Ok(None);
            };
            if let Some(pn) = pat_nominal.as_deref() {
                if target_nominal != Some(pn) {
                    return Ok(None);
                }
            }
            if pat_keys.iter().any(|k| {
                target_keys.binary_search(k).is_err() && target_extra_keys.binary_search(k).is_err()
            }) {
                return Ok(None);
            }
            let row_cells = total_cols.saturating_add(tail_len);
            charge_exhaust(steps, row_cells)?;
            let mut out = Vec::with_capacity(row_cells);
            for key in target_keys {
                if let Ok(pos) = pat_keys.binary_search(key) {
                    out.push(c.args[pos].clone());
                } else {
                    out.push(Pat::Wildcard);
                }
            }
            for key in target_extra_keys {
                if let Ok(pos) = pat_keys.binary_search(key) {
                    out.push(Pat::ctor(Ctor::Bool(true), Vec::new()));
                    out.push(c.args[pos].clone());
                } else {
                    out.push(Pat::Wildcard);
                    out.push(Pat::Wildcard);
                }
            }
            Ok(Some(out))
        }
        _ => Ok(None),
    }
}

/// Specializes matrix `matrix` with respect to head constructor `ctor`,
/// lazily expanding column-0 [`Pat::Or`] alternatives and charging every
/// visited input row and output cell against `MAX_EXHAUST_STEPS`.
fn specialize_matrix(
    matrix: &[Vec<Pat>],
    ctor: &Ctor,
    steps: &mut usize,
) -> Result<Vec<Vec<Pat>>, ()> {
    let mut out = Vec::new();
    for row in matrix {
        charge_exhaust(steps, 1)?;
        if let Some((head, tail)) = row.split_first() {
            specialize_head_into(head, tail, ctor, &mut out, steps)?;
        }
    }
    Ok(out)
}

fn specialize_head_into(
    head: &Pat,
    tail: &[Pat],
    ctor: &Ctor,
    out: &mut Vec<Vec<Pat>>,
    steps: &mut usize,
) -> Result<(), ()> {
    if let Pat::Or(alts) = head {
        for alt in alts.iter() {
            charge_exhaust(steps, 1)?;
            specialize_head_into(alt, tail, ctor, out, steps)?;
        }
        return Ok(());
    }
    if let Ctor::Record {
        nominal,
        keys: target_keys,
        extra_keys: target_extra_keys,
    } = ctor
    {
        if let Some(mut expanded) = expand_record_args_metered(
            head,
            nominal.as_deref(),
            target_keys,
            target_extra_keys,
            tail.len(),
            steps,
        )? {
            expanded.extend_from_slice(tail);
            out.push(expanded);
        }
        return Ok(());
    }
    match head {
        Pat::Wildcard => {
            let arity = ctor.arity();
            let row_cells = arity.saturating_add(tail.len());
            charge_exhaust(steps, row_cells)?;
            let mut row = Vec::with_capacity(row_cells);
            row.resize(arity, Pat::Wildcard);
            row.extend_from_slice(tail);
            out.push(row);
        }
        Pat::Ctor(c) if &c.ctor == ctor => {
            let row_cells = c.args.len().saturating_add(tail.len());
            charge_exhaust(steps, row_cells)?;
            let mut row = Vec::with_capacity(row_cells);
            row.extend_from_slice(&c.args);
            row.extend_from_slice(tail);
            out.push(row);
        }
        _ => {}
    }
    Ok(())
}

fn specialize_row(
    row: &[Pat],
    ctor: &Ctor,
    steps: &mut usize,
) -> Result<Option<Vec<Pat>>, ()> {
    let Some((head, tail)) = row.split_first() else {
        return Ok(None);
    };
    if let Ctor::Record {
        nominal,
        keys: target_keys,
        extra_keys: target_extra_keys,
    } = ctor
    {
        let Some(mut expanded) = expand_record_args_metered(
            head,
            nominal.as_deref(),
            target_keys,
            target_extra_keys,
            tail.len(),
            steps,
        )?
        else {
            return Ok(None);
        };
        expanded.extend_from_slice(tail);
        return Ok(Some(expanded));
    }
    match head {
        Pat::Wildcard => {
            let arity = ctor.arity();
            let row_cells = arity.saturating_add(tail.len());
            charge_exhaust(steps, row_cells)?;
            let mut out = Vec::with_capacity(row_cells);
            out.resize(arity, Pat::Wildcard);
            out.extend_from_slice(tail);
            Ok(Some(out))
        }
        Pat::Ctor(c) if &c.ctor == ctor => {
            let row_cells = c.args.len().saturating_add(tail.len());
            charge_exhaust(steps, row_cells)?;
            let mut out = Vec::with_capacity(row_cells);
            out.extend_from_slice(&c.args);
            out.extend_from_slice(tail);
            Ok(Some(out))
        }
        _ => Ok(None),
    }
}

/// Default matrix `D(P)`: keeps only rows whose first pattern is a wildcard
/// (or contains a wildcard alternative inside column-0 [`Pat::Or`]).
fn default_matrix(matrix: &[Vec<Pat>], steps: &mut usize) -> Result<Vec<Vec<Pat>>, ()> {
    let mut out = Vec::new();
    for row in matrix {
        charge_exhaust(steps, 1)?;
        if let Some((head, tail)) = row.split_first() {
            default_head_into(head, tail, &mut out, steps)?;
        }
    }
    Ok(out)
}

fn default_head_into(
    head: &Pat,
    tail: &[Pat],
    out: &mut Vec<Vec<Pat>>,
    steps: &mut usize,
) -> Result<(), ()> {
    match head {
        Pat::Wildcard => {
            charge_exhaust(steps, tail.len())?;
            out.push(tail.to_vec());
            Ok(())
        }
        Pat::Or(alts) => {
            for alt in alts.iter() {
                charge_exhaust(steps, 1)?;
                default_head_into(alt, tail, out, steps)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Maranget's `U(P, q)` — returns `true` iff pattern vector `vec` can match
/// some value not already covered by `matrix`.
fn is_useful<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Ty],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<bool, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    Ok(find_witness(matrix, vec, col_tys, resolve_adt_ctors, steps)?.is_some())
}

/// Returns `true` iff a value of concrete non-union type `member` can match
/// constructor `ctor`.
///
/// When `for_coverage` is `true` (filtering earlier matrix rows that prove
/// coverage), open record rows only count as covered if EVERY key in
/// `pat_keys` is statically guaranteed present in the record row (never relying
/// on an unknown row tail), and `Ty::Var` is never considered covered by a
/// concrete constructor.
fn ctor_matches_member<F>(
    ctor: &Ctor,
    member: &Ty,
    for_coverage: bool,
    resolve_adt_ctors: &mut F,
) -> bool
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    if let Ty::Var(_) = member {
        return !for_coverage;
    }
    match ctor {
        Ctor::Unit => matches!(member, Ty::Unit),
        Ctor::Bool(b) => matches!(member, Ty::Bool)
            || matches!(member, Ty::Singleton(SingletonTy::Bool(sb)) if sb == b),
        Ctor::Int(n) => matches!(member, Ty::Int)
            || matches!(member, Ty::Singleton(SingletonTy::Int(sn)) if sn == n),
        Ctor::Float(_) => matches!(member, Ty::Float),
        Ctor::Rat(_, _) => matches!(member, Ty::Rat | Ty::Float),
        Ctor::Regex(_) => matches!(member, Ty::Regex),
        Ctor::String(s) => matches!(member, Ty::String)
            || matches!(member, Ty::Singleton(SingletonTy::String(ss)) if ss.as_ref() == s.as_str()),
        Ctor::Keyword(k) => matches!(member, Ty::Keyword)
            || matches!(member, Ty::Singleton(SingletonTy::Keyword(sk)) if sk.as_ref() == k.as_str()),
        Ctor::Tuple(n) => matches!(member, Ty::Tuple(ts) if ts.len() == *n),
        Ctor::ListNil | Ctor::ListCons | Ctor::ListAny => matches!(member, Ty::List(_)),
        Ctor::Record {
            nominal,
            keys: pat_keys,
            ..
        } => match member {
            Ty::Record(row) => {
                if nominal.is_some() {
                    return false;
                }
                let (fields, tail) = row.flatten();
                pat_keys.iter().all(|k| {
                    fields.contains_key(k) || (!for_coverage && tail.is_some())
                })
            }
            Ty::Named(name, args) => {
                if let Some(pat_qname) = nominal {
                    if pat_qname != name {
                        return false;
                    }
                }
                match resolve_adt_ctors(name, args) {
                    Some(ExhaustTypeInfo::Record(fields)) => {
                        pat_keys.iter().all(|k| fields.contains_key(k))
                    }
                    _ => false,
                }
            }
            _ => false,
        },
        Ctor::Label(tag) => match member {
            Ty::Named(name, args) => matches!(
                resolve_adt_ctors(name, args),
                Some(ExhaustTypeInfo::Adt(ctors)) if ctors.iter().any(|(c, _, _)| c == tag)
            ),
            Ty::Variant(row) => {
                let (fields, tail) = row.flatten();
                fields.contains_key(tag) || (!for_coverage && tail.is_some())
            }
            _ => false,
        },
    }
}

fn filter_head_for_member<F>(
    head: &Pat,
    member: &Ty,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<Pat>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match head {
        Pat::Wildcard => Ok(Some(Pat::Wildcard)),
        Pat::TypeGuard(matched) => {
            if matched.iter().any(|m| m == member) {
                Ok(Some(Pat::Wildcard))
            } else {
                Ok(None)
            }
        }
        Pat::Ctor(c) => {
            if ctor_matches_member(&c.ctor, member, true, resolve_adt_ctors) {
                Ok(Some(head.clone()))
            } else {
                Ok(None)
            }
        }
        Pat::Or(alts) => {
            let mut kept = Vec::new();
            for alt in alts.iter() {
                charge_exhaust(steps, 1)?;
                if let Some(filtered) =
                    filter_head_for_member(alt, member, resolve_adt_ctors, steps)?
                {
                    if matches!(filtered, Pat::Wildcard) {
                        return Ok(Some(Pat::Wildcard));
                    }
                    match filtered {
                        Pat::Or(nested) => kept.extend(nested.iter().cloned()),
                        other => kept.push(other),
                    }
                }
            }
            if kept.is_empty() {
                Ok(None)
            } else if kept.len() == 1 {
                Ok(Some(kept.pop().unwrap()))
            } else {
                Ok(Some(Pat::or(kept)))
            }
        }
    }
}

/// Filters `matrix` rows for a single concrete union member `member`:
/// - `Pat::Wildcard` rows remain `Pat::Wildcard`.
/// - `Pat::TypeGuard(matched)` rows matching `member` become `Pat::Wildcard`;
///   non-matching guards are dropped.
/// - `Pat::Ctor` rows compatible with `member` are kept; incompatible
///   constructors are dropped.
/// - `Pat::Or` rows keep only compatible alternatives, staying O(1) rows per arm.
fn filter_matrix_for_member<F>(
    matrix: &[Vec<Pat>],
    member: &Ty,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Vec<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let mut out = Vec::new();
    for row in matrix {
        charge_exhaust(steps, 1)?;
        let Some((head, tail)) = row.split_first() else {
            continue;
        };
        if let Some(new_head) = filter_head_for_member(head, member, resolve_adt_ctors, steps)? {
            charge_exhaust(steps, row.len())?;
            let mut new_row = Vec::with_capacity(row.len());
            new_row.push(new_head);
            new_row.extend_from_slice(tail);
            out.push(new_row);
        }
    }
    Ok(out)
}

/// Maranget's witness-constructing `U_rec(P, q)`: returns `Some(witness_row)`
/// if `vec` is useful against `matrix`, or `None` if `matrix` already covers
/// every value matched by `vec`.
fn find_witness<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Ty],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    charge_exhaust(steps, 1)?;
    if vec.is_empty() {
        return Ok(if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        });
    }
    if matrix.is_empty() {
        return Ok(Some(vec.to_vec()));
    }

    // Maranget or-pattern rule: `(p1 | ... | pk, q...)` is useful against `P`
    // iff at least one alternative `(pi, q...)` is useful against `P`.
    if let Pat::Or(alts) = &vec[0] {
        for alt in alts.iter() {
            charge_exhaust(steps, vec.len())?;
            let mut sub_vec = Vec::with_capacity(vec.len());
            sub_vec.push(alt.clone());
            sub_vec.extend_from_slice(&vec[1..]);
            if let Some(wit) =
                find_witness(matrix, &sub_vec, col_tys, resolve_adt_ctors, steps)?
            {
                return Ok(Some(wit));
            }
        }
        return Ok(None);
    }

    let head_ty = &col_tys[0];
    let tail_tys = &col_tys[1..];

    // Union column specialization: a pattern vector `vec` is useful on
    // `Ty::Union(members)` iff there exists a concrete union member `m`
    // compatible with `vec[0]` for which `vec` is useful against the
    // member-filtered sub-matrix. This unifies arbitrary nested unions (such as
    // `(Bool, Bool) | String` or `Maybe (Int | ())`) directly into Maranget.
    if let Ty::Union(members) = head_ty {
        for member in members {
            let member_vec0 = match &vec[0] {
                Pat::Wildcard => Some(Pat::Wildcard),
                Pat::TypeGuard(matched) => {
                    if matched.iter().any(|m| m == member) {
                        Some(Pat::Wildcard)
                    } else {
                        None
                    }
                }
                Pat::Ctor(c) => {
                    if ctor_matches_member(&c.ctor, member, false, resolve_adt_ctors) {
                        Some(vec[0].clone())
                    } else {
                        None
                    }
                }
                Pat::Or(_) => unreachable!("Pat::Or handled above"),
            };
            let Some(head_pat) = member_vec0 else {
                continue;
            };
            let sub_mat = filter_matrix_for_member(matrix, member, resolve_adt_ctors, steps)?;
            let mut sub_vec = Vec::with_capacity(vec.len());
            sub_vec.push(head_pat);
            sub_vec.extend_from_slice(&vec[1..]);
            let mut sub_tys = Vec::with_capacity(col_tys.len());
            sub_tys.push(member.clone());
            sub_tys.extend_from_slice(tail_tys);
            if let Some(wit) =
                find_witness(&sub_mat, &sub_vec, &sub_tys, resolve_adt_ctors, steps)?
            {
                return Ok(Some(wit));
            }
        }
        return Ok(None);
    }

    // Once narrowed to a concrete `Ty::List(_)`, a spread-only pattern `[..r]`
    // (`Ctor::ListAny(r)`) matches every list iff `r` matches it.
    if matches!(head_ty, Ty::List(_)) {
        let has_list_any = pat_has_list_any(&vec[0])
            || matrix
                .iter()
                .any(|r| r.first().is_some_and(pat_has_list_any));
        if has_list_any {
            let mut norm_mat: Vec<Vec<Pat>> = Vec::new();
            for r in matrix {
                charge_exhaust(steps, 1usize.saturating_add(r.len()))?;
                let mut nr = r.clone();
                if let Some(head) = nr.first() {
                    nr[0] = normalize_list_any_pat(head);
                }
                norm_mat.push(nr);
            }
            let mut norm_vec = vec.to_vec();
            norm_vec[0] = normalize_list_any_pat(&norm_vec[0]);
            return find_witness(&norm_mat, &norm_vec, col_tys, resolve_adt_ctors, steps);
        }
    }

    // If the column is a structural `Record` or unsealed nominal `Record`,
    // normalize every head constructor to the column's unified field set before
    // specializing (preserving nominal identity so `A { .. }` never covers `B`).
    let is_record_col = matches!(head_ty, Ty::Record(_))
        || matches!(
            head_ty,
            Ty::Named(name, args) if matches!(resolve_adt_ctors(name, args), Some(ExhaustTypeInfo::Record(_)))
        );
    if is_record_col {
        let mut col_pats: Vec<&Pat> = matrix.iter().filter_map(|r| r.first()).collect();
        col_pats.push(&vec[0]);
        let Some(complete) = complete_ctors(head_ty, &col_pats, resolve_adt_ctors) else {
            return Ok(None);
        };
        let (rec_ctor, field_tys) = complete.into_iter().next().unwrap();
        let spec_mat = specialize_matrix(matrix, &rec_ctor, steps)?;
        let Some(spec_vec) = specialize_row(vec, &rec_ctor, steps)? else {
            return Ok(None);
        };
        let mut next_tys = field_tys;
        next_tys.extend_from_slice(tail_tys);
        let Some(mut wit) = find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
        else {
            return Ok(None);
        };
        let arity = rec_ctor.arity();
        let rest = wit.split_off(arity);
        let mut res = vec![Pat::ctor(rec_ctor, wit)];
        res.extend(rest);
        return Ok(Some(res));
    }

    match &vec[0] {
        Pat::Or(_) => unreachable!("Pat::Or handled above"),
        Pat::TypeGuard(_) => {
            // Outside a `Ty::Union` column (only reachable for non-union fallback),
            // conservatively treat as wildcard.
            let def_mat = default_matrix(matrix, steps)?;
            let Some(rest) =
                find_witness(&def_mat, &vec[1..], tail_tys, resolve_adt_ctors, steps)?
            else {
                return Ok(None);
            };
            let mut res = vec![Pat::Wildcard];
            res.extend(rest);
            Ok(Some(res))
        }
        Pat::Ctor(c) => {
            let ctor = &c.ctor;
            let args = &c.args;
            let spec_mat = specialize_matrix(matrix, ctor, steps)?;
            let mut spec_vec = args.clone();
            spec_vec.extend_from_slice(&vec[1..]);
            let mut next_tys = ctor_arg_types(ctor, head_ty, resolve_adt_ctors);
            next_tys.extend_from_slice(tail_tys);
            let Some(mut wit) =
                find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
            else {
                return Ok(None);
            };
            let arity = ctor.arity();
            let rest = wit.split_off(arity);
            let mut res = vec![Pat::ctor(ctor.clone(), wit)];
            res.extend(rest);
            Ok(Some(res))
        }
        Pat::Wildcard => {
            let col_pats: Vec<&Pat> = matrix.iter().filter_map(|r| r.first()).collect();

            // Gather head constructors that actually appear in column 0.
            let mut seen_ctors: BTreeSet<Ctor> = BTreeSet::new();
            for pat in &col_pats {
                visit_head_pats(pat, &mut |p| {
                    if let Pat::Ctor(c) = p {
                        seen_ctors.insert(c.ctor.clone());
                    }
                });
            }

            if let Some(all_ctors) = complete_ctors(head_ty, &col_pats, resolve_adt_ctors) {
                let all_present = all_ctors.iter().all(|(c, _)| seen_ctors.contains(c));
                if all_present {
                    // Complete signature present: test every constructor.
                    for (ctor, arg_tys) in all_ctors {
                        let spec_mat = specialize_matrix(matrix, &ctor, steps)?;
                        let mut spec_vec = vec![Pat::Wildcard; ctor.arity()];
                        spec_vec.extend_from_slice(&vec[1..]);
                        let mut next_tys = arg_tys;
                        next_tys.extend_from_slice(tail_tys);
                        if let Some(mut wit) =
                            find_witness(&spec_mat, &spec_vec, &next_tys, resolve_adt_ctors, steps)?
                        {
                            let arity = ctor.arity();
                            let rest = wit.split_off(arity);
                            let mut res = vec![Pat::ctor(ctor, wit)];
                            res.extend(rest);
                            return Ok(Some(res));
                        }
                    }
                    Ok(None)
                } else {
                    // At least one constructor is missing from column 0: check
                    // the default matrix `D(P)` for remaining columns.
                    let def_mat = default_matrix(matrix, steps)?;
                    let Some(rest) =
                        find_witness(&def_mat, &vec[1..], tail_tys, resolve_adt_ctors, steps)?
                    else {
                        return Ok(None);
                    };
                    let head_witness = if seen_ctors.is_empty() {
                        Pat::Wildcard
                    } else {
                        let (missing_ctor, _) = all_ctors
                            .into_iter()
                            .find(|(c, _)| !seen_ctors.contains(c))
                            .unwrap();
                        let arity = missing_ctor.arity();
                        Pat::ctor(missing_ctor, vec![Pat::Wildcard; arity])
                    };
                    let mut res = vec![head_witness];
                    res.extend(rest);
                    Ok(Some(res))
                }
            } else {
                // Infinite or open type (`Int`, `String`, open `Variant`, `Var`):
                // only a default wildcard row can cover all constructors.
                let def_mat = default_matrix(matrix, steps)?;
                let Some(rest) =
                    find_witness(&def_mat, &vec[1..], tail_tys, resolve_adt_ctors, steps)?
                else {
                    return Ok(None);
                };
                let mut res = vec![Pat::Wildcard];
                res.extend(rest);
                Ok(Some(res))
            }
        }
    }
}

/// Formats a counterexample witness [`Pat`] into readable KikkoScript syntax.
fn format_witness<F>(pat: &Pat, ty: &Ty, resolve_adt_ctors: &mut F) -> String
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match pat {
        Pat::Wildcard | Pat::TypeGuard(_) => "_".to_string(),
        Pat::Or(alts) => alts
            .first()
            .map(|a| format_witness(a, ty, resolve_adt_ctors))
            .unwrap_or_else(|| "_".to_string()),
        Pat::Ctor(c) => match &c.ctor {
            Ctor::Unit => "()".to_string(),
            Ctor::Bool(true) => "true".to_string(),
            Ctor::Bool(false) => "false".to_string(),
            Ctor::Int(n) => n.to_string(),
            Ctor::Float(bits) => format!("{:?}", f64::from_bits(*bits)),
            Ctor::Rat(n, d) => {
                if *d == 1 {
                    format!("{}", n)
                } else {
                    format!("rat {} {}", n, d)
                }
            }
            Ctor::Regex(s) => s.clone(),
            Ctor::String(s) => format!("{:?}", s),
            Ctor::Keyword(k) => format!(":{}", k),
            Ctor::Tuple(_) => {
                let elem_tys = match ty {
                    Ty::Tuple(ts) => ts.as_slice(),
                    _ => &[],
                };
                let parts: Vec<String> = c
                    .args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let sub_ty = elem_tys.get(i).unwrap_or(&Ty::Unit);
                        format_witness(a, sub_ty, resolve_adt_ctors)
                    })
                    .collect();
                format!("({})", parts.join(", "))
            }
            Ctor::ListNil => "[]".to_string(),
            Ctor::ListCons => format_list_witness(pat, ty, resolve_adt_ctors),
            Ctor::ListAny => "[.._]".to_string(),
            Ctor::Record {
                nominal,
                keys,
                extra_keys,
            } => {
                let (nominal_prefix, row_fields) = match ty {
                    Ty::Record(row) => (
                        nominal.as_deref().map(crate::common::nominal_display_name),
                        row.flatten().0,
                    ),
                    Ty::Named(name, args) => {
                        let fields = match resolve_adt_ctors(name, args) {
                            Some(ExhaustTypeInfo::Record(fs)) => fs,
                            _ => BTreeMap::new(),
                        };
                        let prefix = nominal
                            .as_deref()
                            .unwrap_or(name.as_str());
                        (Some(crate::common::nominal_display_name(prefix)), fields)
                    }
                    _ => (
                        nominal.as_deref().map(crate::common::nominal_display_name),
                        BTreeMap::new(),
                    ),
                };
                let mut parts = Vec::new();
                for (k, a) in keys.iter().zip(c.args.iter()) {
                    if matches!(a, Pat::Wildcard) && keys.len() > 1 {
                        continue;
                    }
                    let fty = row_fields.get(k).unwrap_or(&Ty::Unit);
                    parts.push(format!("{} = {}", k, format_witness(a, fty, resolve_adt_ctors)));
                }
                for (idx, ek) in extra_keys.iter().enumerate() {
                    let base = keys.len() + idx * 2;
                    let present = c.args.get(base);
                    let val = c.args.get(base + 1);
                    if matches!(present, Some(Pat::Ctor(cp)) if matches!(cp.ctor, Ctor::Bool(true)))
                    {
                        if let Some(v) = val {
                            if !matches!(v, Pat::Wildcard) {
                                parts.push(format!(
                                    "{} = {}",
                                    ek,
                                    format_witness(v, &Ty::Unit, resolve_adt_ctors)
                                ));
                            }
                        }
                    }
                }
                let body = if parts.is_empty() {
                    "{}".to_string()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                };
                match nominal_prefix {
                    Some(prefix) => format!("{} {}", prefix, body),
                    None => body,
                }
            }
            Ctor::Label(tag) => {
                let (payload_ty, is_nullary) = label_payload_info(tag, ty, resolve_adt_ctors);
                let inner = c.args.first().unwrap_or(&Pat::Wildcard);
                if is_nullary || matches!(inner, Pat::Ctor(cp) if matches!(cp.ctor, Ctor::Unit)) {
                    tag.clone()
                } else {
                    let rendered = format_witness(inner, &payload_ty, resolve_adt_ctors);
                    let needs_parens =
                        matches!(inner, Pat::Ctor(cp) if matches!(cp.ctor, Ctor::Label(_)))
                            && rendered.contains(' ');
                    if needs_parens {
                        format!("{} ({})", tag, rendered)
                    } else {
                        format!("{} {}", tag, rendered)
                    }
                }
            }
        },
    }
}

fn format_list_witness<F>(pat: &Pat, ty: &Ty, resolve_adt_ctors: &mut F) -> String
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let elem_ty = match ty {
        Ty::List(e) => (**e).clone(),
        _ => Ty::Unit,
    };
    let mut heads = Vec::new();
    let mut cur = pat;
    while let Pat::Ctor(cp) = cur {
        if !matches!(cp.ctor, Ctor::ListCons) {
            break;
        }
        heads.push(format_witness(&cp.args[0], &elem_ty, resolve_adt_ctors));
        cur = &cp.args[1];
    }
    match cur {
        Pat::Ctor(cp) if matches!(cp.ctor, Ctor::ListNil) => format!("[{}]", heads.join(", ")),
        _ => {
            heads.push(".._".to_string());
            format!("[{}]", heads.join(", "))
        }
    }
}

fn label_payload_info<F>(tag: &str, ty: &Ty, resolve_adt_ctors: &mut F) -> (Ty, bool)
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match ty {
        Ty::Named(name, args) => {
            if let Some(ExhaustTypeInfo::Adt(ctors)) = resolve_adt_ctors(name, args) {
                if let Some((_, payload, is_nullary)) = ctors.into_iter().find(|(t, _, _)| t == tag)
                {
                    return (payload, is_nullary);
                }
            }
            (Ty::Unit, false)
        }
        Ty::Variant(FieldRow::Extend { .. }) => {
            let (fields, _) = match ty {
                Ty::Variant(r) => r.flatten(),
                _ => unreachable!(),
            };
            let payload = fields.get(tag).cloned().unwrap_or(Ty::Unit);
            let is_nullary = matches!(payload, Ty::Unit);
            (payload, is_nullary)
        }
        _ => (Ty::Unit, false),
    }
}
