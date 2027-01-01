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

use alloc::{borrow::Cow, collections::btree_map::Entry};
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

/// Iteratively detaches and drops arbitrarily deep [`Pat`] trees on a heap
/// worklist so destroying deep constructor chains (such as multi-thousand-element
/// flat list patterns) or nested `Pat::Or` trees never overflows the native stack.
impl Drop for Pat {
    fn drop(&mut self) {
        let mut stack: Vec<Pat> = Vec::new();
        match self {
            Pat::Wildcard | Pat::TypeGuard(_) => return,
            Pat::Ctor(arc) => {
                if let Some(cp) = Arc::get_mut(arc) {
                    if cp.args.is_empty() {
                        return;
                    }
                    for arg in core::mem::take(&mut cp.args) {
                        if Self::needs_iterative_drop(&arg) {
                            stack.push(arg);
                        }
                    }
                    if stack.is_empty() {
                        return;
                    }
                } else {
                    return;
                }
            }
            Pat::Or(arc) => {
                if let Some(slice) = Arc::get_mut(arc) {
                    if slice.is_empty() {
                        return;
                    }
                    for slot in slice.iter_mut() {
                        if Self::needs_iterative_drop(slot) {
                            stack.push(core::mem::replace(slot, Pat::Wildcard));
                        }
                    }
                    if stack.is_empty() {
                        return;
                    }
                } else {
                    return;
                }
            }
        }

        while let Some(mut node) = stack.pop() {
            match &mut node {
                Pat::Wildcard | Pat::TypeGuard(_) => {}
                Pat::Ctor(arc) => {
                    if let Some(cp) = Arc::get_mut(arc) {
                        if !cp.args.is_empty() {
                            for arg in core::mem::take(&mut cp.args) {
                                if Self::needs_iterative_drop(&arg) {
                                    stack.push(arg);
                                }
                            }
                        }
                    }
                }
                Pat::Or(arc) => {
                    if let Some(slice) = Arc::get_mut(arc) {
                        for slot in slice.iter_mut() {
                            if Self::needs_iterative_drop(slot) {
                                stack.push(core::mem::replace(slot, Pat::Wildcard));
                            }
                        }
                    }
                }
            }
        }
    }
}

impl Pat {
    #[inline]
    fn needs_iterative_drop(pat: &Pat) -> bool {
        match pat {
            Pat::Wildcard | Pat::TypeGuard(_) => false,
            Pat::Ctor(arc) => !arc.args.is_empty(),
            Pat::Or(arc) => !arc.is_empty(),
        }
    }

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

/// Visits every non-`Pat::Or` head pattern inside `pat` iteratively, charging
/// `MAX_EXHAUST_STEPS` per visited node and deduplicating shared `Pat::Or`
/// slices via caller-scoped `seen_or_ptrs`.
///
/// The callback `f` returns `Ok(true)` to continue traversal or `Ok(false)` to
/// stop early (only safe when the caller discards `seen_or_ptrs` on early stop).
fn visit_head_pats_metered<'a, F>(
    pat: &'a Pat,
    steps: &mut usize,
    seen_or_ptrs: &mut BTreeSet<usize>,
    f: &mut F,
) -> Result<(), ()>
where
    F: FnMut(&'a Pat, &mut usize) -> Result<bool, ()>,
{
    charge_exhaust(steps, 1)?;
    let Pat::Or(root_alts) = pat else {
        let _ = f(pat, steps)?;
        return Ok(());
    };
    let root_ptr = Arc::as_ptr(root_alts) as *const Pat as usize;
    if !seen_or_ptrs.insert(root_ptr) || root_alts.is_empty() {
        return Ok(());
    }
    let mut stack: Vec<core::slice::Iter<'a, Pat>> = vec![root_alts.iter()];
    while let Some(top) = stack.last_mut() {
        let Some(cur) = top.next() else {
            stack.pop();
            continue;
        };
        charge_exhaust(steps, 1)?;
        if let Pat::Or(alts) = cur {
            let ptr = Arc::as_ptr(alts) as *const Pat as usize;
            if !seen_or_ptrs.insert(ptr) || alts.is_empty() {
                continue;
            }
            stack.push(alts.iter());
        } else if !f(cur, steps)? {
            return Ok(());
        }
    }
    Ok(())
}

fn pat_has_list_any_metered(
    pat: &Pat,
    steps: &mut usize,
    seen_or_ptrs: &mut BTreeSet<usize>,
) -> Result<bool, ()> {
    let mut found = false;
    visit_head_pats_metered(pat, steps, seen_or_ptrs, &mut |p, _| {
        if matches!(p, Pat::Ctor(c) if matches!(c.ctor, Ctor::ListAny)) {
            found = true;
            return Ok(false);
        }
        Ok(true)
    })?;
    Ok(found)
}

struct NormOrFrame<'a> {
    orig: &'a Pat,
    alts: &'a [Pat],
    ptr: usize,
    idx: usize,
    rebuilt: Option<Vec<Pat>>,
}

fn push_changed_norm_child(
    frame: &mut NormOrFrame<'_>,
    child_idx: usize,
    new_child: Pat,
    steps: &mut usize,
) -> Result<(), ()> {
    match frame.rebuilt.as_mut() {
        Some(buf) => buf.push(new_child),
        None => {
            charge_exhaust(steps, frame.alts.len())?;
            let mut buf = Vec::with_capacity(frame.alts.len());
            buf.extend_from_slice(&frame.alts[..child_idx]);
            buf.push(new_child);
            frame.rebuilt = Some(buf);
        }
    }
    Ok(())
}

/// Iteratively normalizes `Ctor::ListAny` head patterns inside `pat`, charging
/// `MAX_EXHAUST_STEPS` per visited node and before allocating any rebuilt
/// `Pat::Or`, returning an O(1) `Arc` clone whenever a `Pat::Or` contains no
/// `Ctor::ListAny`, and memoizing normalized `Pat::Or` slices by pointer across
/// the column normalization loop.
fn normalize_list_any_pat_metered(
    pat: &Pat,
    steps: &mut usize,
    memo: &mut BTreeMap<usize, Pat>,
) -> Result<Pat, ()> {
    charge_exhaust(steps, 1)?;
    let root_alts = match pat {
        Pat::Ctor(c) if matches!(c.ctor, Ctor::ListAny) => {
            return Ok(c.args.first().cloned().unwrap_or(Pat::Wildcard));
        }
        Pat::Or(alts) => alts,
        other => return Ok(other.clone()),
    };

    let root_ptr = Arc::as_ptr(root_alts) as *const Pat as usize;
    if let Some(cached) = memo.get(&root_ptr) {
        return Ok(cached.clone());
    }

    let mut stack = vec![NormOrFrame {
        orig: pat,
        alts: root_alts.as_ref(),
        ptr: root_ptr,
        idx: 0,
        rebuilt: None,
    }];

    while let Some(frame) = stack.last_mut() {
        if frame.idx < frame.alts.len() {
            let child_idx = frame.idx;
            frame.idx += 1;
            let child = &frame.alts[child_idx];
            charge_exhaust(steps, 1)?;
            match child {
                Pat::Ctor(c) if matches!(c.ctor, Ctor::ListAny) => {
                    let new_child = c.args.first().cloned().unwrap_or(Pat::Wildcard);
                    push_changed_norm_child(frame, child_idx, new_child, steps)?;
                }
                Pat::Or(sub_alts) => {
                    let sub_ptr = Arc::as_ptr(sub_alts) as *const Pat as usize;
                    if let Some(cached) = memo.get(&sub_ptr) {
                        let unchanged = matches!(
                            cached,
                            Pat::Or(c_alts) if Arc::ptr_eq(c_alts, sub_alts)
                        );
                        if unchanged {
                            if let Some(buf) = frame.rebuilt.as_mut() {
                                buf.push(child.clone());
                            }
                        } else {
                            push_changed_norm_child(frame, child_idx, cached.clone(), steps)?;
                        }
                    } else {
                        stack.push(NormOrFrame {
                            orig: child,
                            alts: sub_alts.as_ref(),
                            ptr: sub_ptr,
                            idx: 0,
                            rebuilt: None,
                        });
                    }
                }
                _ => {
                    if let Some(buf) = frame.rebuilt.as_mut() {
                        buf.push(child.clone());
                    }
                }
            }
        } else {
            let Some(finished) = stack.pop() else {
                break;
            };
            let (result_pat, changed) = match finished.rebuilt {
                Some(buf) => (Pat::or(buf), true),
                None => (finished.orig.clone(), false),
            };
            memo.insert(finished.ptr, result_pat.clone());
            if let Some(parent) = stack.last_mut() {
                let slot_idx = parent.idx - 1;
                if changed {
                    push_changed_norm_child(parent, slot_idx, result_pat, steps)?;
                } else if let Some(buf) = parent.rebuilt.as_mut() {
                    buf.push(result_pat);
                }
            } else {
                return Ok(result_pat);
            }
        }
    }
    unreachable!("normalization stack always returns from root frame")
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

/// Hard recursion depth cap on Maranget pattern-matrix witness search so deep
/// constructor chains (such as multi-thousand-element flat list patterns) fail
/// closed instead of overflowing a 2 MiB debug stack.
const MAX_EXHAUST_DEPTH: usize = 256;

#[inline]
fn charge_exhaust(steps: &mut usize, cost: usize) -> Result<(), ()> {
    *steps = steps.saturating_add(cost);
    if *steps > MAX_EXHAUST_STEPS {
        Err(())
    } else {
        Ok(())
    }
}

/// Linearly weights string-bearing operations (comparisons, set/map lookups,
/// allocations) against `MAX_EXHAUST_STEPS` so long field names and literals
/// remain bounded without penalizing short identifiers.
#[inline]
fn str_exhaust_cost(s: &str) -> usize {
    1usize.saturating_add(s.len() / 64)
}

/// Binary-searches a sorted slice of strings, charging `str_exhaust_cost`
/// strictly before every string comparison so long field names cannot perform
/// unmetered byte comparisons.
fn binary_search_str_metered(
    slice: &[String],
    needle: &str,
    steps: &mut usize,
) -> Result<Result<usize, usize>, ()> {
    let mut low = 0usize;
    let mut high = slice.len();
    let cmp_cost = str_exhaust_cost(needle);
    while low < high {
        let mid = low + (high - low) / 2;
        charge_exhaust(steps, cmp_cost)?;
        match slice[mid].as_str().cmp(needle) {
            core::cmp::Ordering::Less => low = mid + 1,
            core::cmp::Ordering::Greater => high = mid,
            core::cmp::Ordering::Equal => return Ok(Ok(mid)),
        }
    }
    Ok(Err(low))
}

/// Iteratively walks a [`FieldRow`] without cloning field names or types,
/// charging `str_exhaust_cost(label)` before each map insertion and returning
/// `(fields, has_tail)` where outermost fields win on duplicate labels.
fn flatten_field_row_refs_metered<'a>(
    row: &'a FieldRow,
    steps: &mut usize,
) -> Result<(BTreeMap<&'a str, &'a Ty>, bool), ()> {
    let mut fields: BTreeMap<&'a str, &'a Ty> = BTreeMap::new();
    let mut cur = row;
    loop {
        match cur {
            FieldRow::Empty => return Ok((fields, false)),
            FieldRow::Var(_) => return Ok((fields, true)),
            FieldRow::Extend { label, ty, tail } => {
                charge_exhaust(steps, str_exhaust_cost(label))?;
                fields.entry(label.as_str()).or_insert(ty.as_ref());
                cur = tail;
            }
        }
    }
}

/// Iteratively walks a [`FieldRow`] collecting borrowed labels directly into a
/// [`BTreeSet`] without allocating an intermediate `BTreeMap`, charging
/// `str_exhaust_cost(label)` before each insertion.
fn collect_field_row_keys_metered<'a>(
    row: &'a FieldRow,
    steps: &mut usize,
) -> Result<(BTreeSet<&'a str>, bool), ()> {
    let mut keys: BTreeSet<&'a str> = BTreeSet::new();
    let mut cur = row;
    loop {
        match cur {
            FieldRow::Empty => return Ok((keys, false)),
            FieldRow::Var(_) => return Ok((keys, true)),
            FieldRow::Extend { label, tail, .. } => {
                charge_exhaust(steps, str_exhaust_cost(label))?;
                keys.insert(label.as_str());
                cur = tail;
            }
        }
    }
}

/// Iteratively walks a [`FieldRow`] without cloning field names or types for
/// error-only witness formatting.
fn flatten_field_row_refs_unmetered(row: &FieldRow) -> BTreeMap<&str, &Ty> {
    let mut fields: BTreeMap<&str, &Ty> = BTreeMap::new();
    let mut cur = row;
    while let FieldRow::Extend { label, ty, tail } = cur {
        fields.entry(label.as_str()).or_insert(ty.as_ref());
        cur = tail;
    }
    fields
}

#[inline]
fn ctor_str_payload(ctor: &Ctor) -> Option<&str> {
    match ctor {
        Ctor::String(s) | Ctor::Regex(s) | Ctor::Keyword(s) | Ctor::Label(s) => Some(s.as_str()),
        _ => None,
    }
}

#[inline]
fn ctor_str_cost(ctor: &Ctor) -> Option<usize> {
    match ctor {
        Ctor::String(s) | Ctor::Regex(s) | Ctor::Keyword(s) | Ctor::Label(s) => {
            Some(str_exhaust_cost(s))
        }
        Ctor::Record {
            nominal,
            keys,
            extra_keys,
        } => {
            let mut cost = nominal.as_deref().map_or(0, str_exhaust_cost);
            for k in keys {
                cost = cost.saturating_add(str_exhaust_cost(k));
            }
            for k in extra_keys {
                cost = cost.saturating_add(str_exhaust_cost(k));
            }
            Some(cost.max(1))
        }
        _ => None,
    }
}

/// Compares two constructors for equality, charging `str_exhaust_cost` on
/// string-bearing comparisons so distinct large literals and record keys stay
/// linearly metered.
fn ctor_eq_metered(a: &Ctor, b: &Ctor, steps: &mut usize) -> Result<bool, ()> {
    match (a, b) {
        (Ctor::String(sa), Ctor::String(sb))
        | (Ctor::Regex(sa), Ctor::Regex(sb))
        | (Ctor::Keyword(sa), Ctor::Keyword(sb))
        | (Ctor::Label(sa), Ctor::Label(sb)) => {
            if sa.len() != sb.len() {
                charge_exhaust(steps, 1)?;
                return Ok(false);
            }
            charge_exhaust(steps, str_exhaust_cost(sa))?;
            Ok(sa == sb)
        }
        (
            Ctor::Record {
                nominal: na,
                keys: ka,
                extra_keys: ea,
            },
            Ctor::Record {
                nominal: nb,
                keys: kb,
                extra_keys: eb,
            },
        ) => {
            if ka.len() != kb.len() || ea.len() != eb.len() {
                charge_exhaust(steps, 1)?;
                return Ok(false);
            }
            match (na, nb) {
                (Some(sa), Some(sb)) => {
                    if sa.len() != sb.len() {
                        charge_exhaust(steps, 1)?;
                        return Ok(false);
                    }
                    charge_exhaust(steps, str_exhaust_cost(sa))?;
                    if sa != sb {
                        return Ok(false);
                    }
                }
                (None, None) => {}
                _ => {
                    charge_exhaust(steps, 1)?;
                    return Ok(false);
                }
            }
            for (a_k, b_k) in ka.iter().zip(kb.iter()) {
                if a_k.len() != b_k.len() {
                    charge_exhaust(steps, 1)?;
                    return Ok(false);
                }
                charge_exhaust(steps, str_exhaust_cost(a_k))?;
                if a_k != b_k {
                    return Ok(false);
                }
            }
            for (a_k, b_k) in ea.iter().zip(eb.iter()) {
                if a_k.len() != b_k.len() {
                    charge_exhaust(steps, 1)?;
                    return Ok(false);
                }
                charge_exhaust(steps, str_exhaust_cost(a_k))?;
                if a_k != b_k {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(a == b),
    }
}

/// Borrowed zero-allocation lookup context supplied to Maranget pattern
/// lowering and exhaustiveness checking, replacing per-match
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
    let col_tys = [Cow::Borrowed(scrut_ty)];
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
            charge_exhaust(
                &mut steps,
                ctor_str_payload(ctor).map_or(1, str_exhaust_cost),
            )
            .map_err(|()| {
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
            let member_col = [Cow::Borrowed(member)];
            let witness_opt = find_witness(
                &sub_mat,
                &[Pat::Wildcard],
                &member_col,
                &mut resolve_adt,
                &mut steps,
                0,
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

    let witness_opt = find_witness(
        &matrix,
        &[Pat::Wildcard],
        &col_tys,
        &mut resolve_adt,
        &mut steps,
        0,
    )
    .map_err(|()| {
        Syntax::error(
            "Match exhaustiveness/redundancy check exceeded complexity limit",
            match_span,
        )
    })?;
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
        let member_col = [Cow::Borrowed(member)];
        let witness = find_witness(
            &sub_mat,
            &[Pat::Wildcard],
            &member_col,
            &mut resolve_adt,
            &mut steps,
            0,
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
                let lowered = lower_pattern(&alt.item, lookup);
                if let Pat::Or(nested) = &lowered {
                    flat.extend(nested.iter().cloned());
                } else {
                    flat.push(lowered);
                }
            }
            match flat.len() {
                0 => Pat::Wildcard,
                1 => flat.pop().unwrap_or(Pat::Wildcard),
                _ => Pat::or(flat),
            }
        }
    }
}

type CompleteCtors<'a> = Vec<(Ctor, Vec<Cow<'a, Ty>>)>;

/// Computes the complete finite constructor signature (if any) for `ty`, along
/// with each constructor's borrowed or moved argument types, charging all
/// scanned column nodes, string operations, and allocations against
/// `MAX_EXHAUST_STEPS`.
///
/// Returns `Ok(Some(ctors))` when the type has a known finite constructor set
/// (e.g. `Bool`, `Unit`, `Tuple`, `List`, `Record`, closed `Variant`, declared
/// `Named` ADT), or `Ok(None)` for infinite/open types (`Int`, `Float`,
/// `String`, open `Variant`, unconstrained `Var`).
#[cfg(test)]
fn complete_ctors<'a, F>(
    ty: &'a Ty,
    col_pats: &[&Pat],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<CompleteCtors<'a>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    complete_ctors_with_resolved(ty, col_pats, None, resolve_adt_ctors, steps)
}

fn complete_ctors_with_resolved<'a, F>(
    ty: &'a Ty,
    col_pats: &[&Pat],
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<CompleteCtors<'a>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match ty {
        Ty::Unit => Ok(Some(vec![(Ctor::Unit, Vec::new())])),
        Ty::Bool => Ok(Some(vec![
            (Ctor::Bool(true), Vec::new()),
            (Ctor::Bool(false), Vec::new()),
        ])),
        Ty::Tuple(elems) => {
            charge_exhaust(steps, elems.len())?;
            Ok(Some(vec![(
                Ctor::Tuple(elems.len()),
                elems.iter().map(Cow::Borrowed).collect(),
            )]))
        }
        Ty::List(elem) => {
            charge_exhaust(steps, 2)?;
            Ok(Some(vec![
                (Ctor::ListNil, Vec::new()),
                (
                    Ctor::ListCons,
                    vec![Cow::Borrowed(elem.as_ref()), Cow::Borrowed(ty)],
                ),
            ]))
        }
        Ty::Record(row) => {
            let (row_fields, has_tail) = flatten_field_row_refs_metered(row, steps)?;
            let mut key_set: BTreeSet<&str> = BTreeSet::new();
            let mut extra_set: BTreeSet<&str> = BTreeSet::new();
            let mut seen_or_ptrs: BTreeSet<usize> = BTreeSet::new();
            let mut seen_ctor_ptrs: BTreeSet<usize> = BTreeSet::new();
            for &pat in col_pats {
                visit_head_pats_metered(pat, steps, &mut seen_or_ptrs, &mut |p, steps| {
                    if let Pat::Ctor(c) = p {
                        let ptr = Arc::as_ptr(c) as usize;
                        if !seen_ctor_ptrs.insert(ptr) {
                            return Ok(true);
                        }
                        if let Ctor::Record {
                            nominal: None,
                            keys,
                            ..
                        } = &c.ctor
                        {
                            for k in keys {
                                charge_exhaust(steps, str_exhaust_cost(k))?;
                                if row_fields.contains_key(k.as_str()) {
                                    key_set.insert(k.as_str());
                                } else if has_tail {
                                    extra_set.insert(k.as_str());
                                }
                            }
                        }
                    }
                    Ok(true)
                })?;
            }
            let field_ty_count = key_set
                .len()
                .saturating_add(extra_set.len().saturating_mul(2));
            charge_exhaust(steps, field_ty_count)?;
            let mut keys: Vec<String> = Vec::with_capacity(key_set.len());
            let mut field_tys: Vec<Cow<'a, Ty>> = Vec::with_capacity(field_ty_count);
            for k in key_set {
                charge_exhaust(steps, str_exhaust_cost(k))?;
                keys.push(k.to_string());
                if let Some(&fty) = row_fields.get(k) {
                    field_tys.push(Cow::Borrowed(fty));
                } else {
                    field_tys.push(Cow::Owned(Ty::Unit));
                }
            }
            let mut extra_keys: Vec<String> = Vec::with_capacity(extra_set.len());
            for k in extra_set {
                charge_exhaust(steps, str_exhaust_cost(k))?;
                extra_keys.push(k.to_string());
                field_tys.push(Cow::Owned(Ty::Bool));
                field_tys.push(Cow::Owned(Ty::Var(TyVarId(usize::MAX))));
            }
            Ok(Some(vec![(
                Ctor::Record {
                    nominal: None,
                    keys,
                    extra_keys,
                },
                field_tys,
            )]))
        }
        Ty::Variant(row) => {
            let (fields, has_tail) = flatten_field_row_refs_metered(row, steps)?;
            if has_tail || fields.is_empty() {
                // Open variant row: an unknown tag can always appear unless
                // covered by a wildcard/variable arm.
                Ok(None)
            } else {
                charge_exhaust(steps, fields.len())?;
                let mut ctors = Vec::with_capacity(fields.len());
                for (tag, payload) in fields {
                    charge_exhaust(steps, str_exhaust_cost(tag))?;
                    ctors.push((Ctor::Label(tag.to_string()), vec![Cow::Borrowed(payload)]));
                }
                Ok(Some(ctors))
            }
        }
        Ty::Named(name, args) => {
            let info_opt = match pre_resolved {
                Some(resolved) => resolved,
                None => resolve_adt_ctors(name, args),
            };
            let Some(info) = info_opt else {
                return Ok(None);
            };
            match info {
                ExhaustTypeInfo::Adt(ctors) => {
                    charge_exhaust(steps, ctors.len())?;
                    let mut out = Vec::with_capacity(ctors.len());
                    for (ctor_name, payload, _) in ctors {
                        charge_exhaust(steps, str_exhaust_cost(&ctor_name))?;
                        out.push((Ctor::Label(ctor_name), vec![Cow::Owned(payload)]));
                    }
                    Ok(Some(out))
                }
                ExhaustTypeInfo::Record(mut row_fields) => {
                    let mut key_set: BTreeSet<&str> = BTreeSet::new();
                    let mut seen_or_ptrs: BTreeSet<usize> = BTreeSet::new();
                    let mut seen_ctor_ptrs: BTreeSet<usize> = BTreeSet::new();
                    for &pat in col_pats {
                        visit_head_pats_metered(pat, steps, &mut seen_or_ptrs, &mut |p, steps| {
                            if let Pat::Ctor(c) = p {
                                let ptr = Arc::as_ptr(c) as usize;
                                if !seen_ctor_ptrs.insert(ptr) {
                                    return Ok(true);
                                }
                                if let Ctor::Record { nominal, keys, .. } = &c.ctor {
                                    let nom_ok = match nominal.as_deref() {
                                        None => true,
                                        Some(pn) => {
                                            charge_exhaust(steps, str_exhaust_cost(pn))?;
                                            pn == name.as_str()
                                        }
                                    };
                                    if nom_ok {
                                        for k in keys {
                                            charge_exhaust(steps, str_exhaust_cost(k))?;
                                            if row_fields.contains_key(k.as_str()) {
                                                key_set.insert(k.as_str());
                                            }
                                        }
                                    }
                                }
                            }
                            Ok(true)
                        })?;
                    }
                    charge_exhaust(steps, str_exhaust_cost(name))?;
                    charge_exhaust(steps, key_set.len())?;
                    let mut keys: Vec<String> = Vec::with_capacity(key_set.len());
                    let mut field_tys: Vec<Cow<'a, Ty>> = Vec::with_capacity(key_set.len());
                    for k in key_set {
                        charge_exhaust(steps, str_exhaust_cost(k))?;
                        let fty = row_fields.remove(k).unwrap_or(Ty::Unit);
                        keys.push(k.to_string());
                        field_tys.push(Cow::Owned(fty));
                    }
                    Ok(Some(vec![(
                        Ctor::Record {
                            nominal: Some(name.clone()),
                            keys,
                            extra_keys: Vec::new(),
                        },
                        field_tys,
                    )]))
                }
            }
        }
        Ty::Singleton(s) => {
            let ctor = match s {
                SingletonTy::Bool(b) => Ctor::Bool(*b),
                SingletonTy::Int(n) => Ctor::Int(*n),
                SingletonTy::String(st) => {
                    charge_exhaust(steps, str_exhaust_cost(st))?;
                    Ctor::String(st.to_string())
                }
                SingletonTy::Keyword(kw) => {
                    charge_exhaust(steps, str_exhaust_cost(kw))?;
                    Ctor::Keyword(kw.to_string())
                }
            };
            Ok(Some(vec![(ctor, Vec::new())]))
        }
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
        | _ => Ok(None),
    }
}

/// Computes the argument types for a single constructor `ctor` applied to `ty`,
/// borrowing structural sub-types directly via `Cow::Borrowed` with zero deep
/// `Ty` clones and charging string-weighted lookups against `MAX_EXHAUST_STEPS`.
#[cfg(test)]
fn ctor_arg_types<'a, F>(
    ctor: &Ctor,
    ty: &'a Ty,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Vec<Cow<'a, Ty>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    ctor_arg_types_with_resolved(ctor, ty, None, resolve_adt_ctors, steps)
}

fn ctor_arg_types_with_resolved<'a, F>(
    ctor: &Ctor,
    ty: &'a Ty,
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Vec<Cow<'a, Ty>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match (ctor, ty) {
        (Ctor::Tuple(n), Ty::Tuple(elems)) if *n == elems.len() => {
            charge_exhaust(steps, elems.len())?;
            Ok(elems.iter().map(Cow::Borrowed).collect())
        }
        (Ctor::ListCons, Ty::List(elem)) => {
            charge_exhaust(steps, 2)?;
            Ok(vec![Cow::Borrowed(elem.as_ref()), Cow::Borrowed(ty)])
        }
        (
            Ctor::Record {
                keys, extra_keys, ..
            },
            Ty::Record(row),
        ) => {
            let (fields, _) = flatten_field_row_refs_metered(row, steps)?;
            let total = keys.len().saturating_add(extra_keys.len().saturating_mul(2));
            charge_exhaust(steps, total)?;
            let mut out = Vec::with_capacity(total);
            for k in keys {
                charge_exhaust(steps, str_exhaust_cost(k))?;
                if let Some(&fty) = fields.get(k.as_str()) {
                    out.push(Cow::Borrowed(fty));
                } else {
                    out.push(Cow::Owned(Ty::Unit));
                }
            }
            for _ in extra_keys {
                out.push(Cow::Owned(Ty::Bool));
                out.push(Cow::Owned(Ty::Var(TyVarId(usize::MAX))));
            }
            Ok(out)
        }
        (
            Ctor::Record {
                keys, extra_keys, ..
            },
            Ty::Named(name, args),
        ) => {
            let total = keys.len().saturating_add(extra_keys.len().saturating_mul(2));
            charge_exhaust(steps, total)?;
            let info_opt = match pre_resolved {
                Some(resolved) => resolved,
                None => resolve_adt_ctors(name, args),
            };
            if let Some(ExhaustTypeInfo::Record(mut fields)) = info_opt {
                let mut out = Vec::with_capacity(total);
                for k in keys {
                    charge_exhaust(steps, str_exhaust_cost(k))?;
                    out.push(Cow::Owned(fields.remove(k).unwrap_or(Ty::Unit)));
                }
                for _ in extra_keys {
                    out.push(Cow::Owned(Ty::Bool));
                    out.push(Cow::Owned(Ty::Var(TyVarId(usize::MAX))));
                }
                return Ok(out);
            }
            Ok(vec![Cow::Owned(Ty::Unit); total])
        }
        (Ctor::Label(tag), Ty::Variant(row)) => {
            let (fields, _) = flatten_field_row_refs_metered(row, steps)?;
            charge_exhaust(steps, str_exhaust_cost(tag))?;
            if let Some(&payload) = fields.get(tag.as_str()) {
                Ok(vec![Cow::Borrowed(payload)])
            } else {
                Ok(vec![Cow::Owned(Ty::Unit)])
            }
        }
        (Ctor::Label(tag), Ty::Named(name, args)) => {
            charge_exhaust(steps, str_exhaust_cost(tag))?;
            let info_opt = match pre_resolved {
                Some(resolved) => resolved,
                None => resolve_adt_ctors(name, args),
            };
            if let Some(ExhaustTypeInfo::Adt(ctors)) = info_opt {
                for (t, payload, _) in ctors {
                    if t.len() == tag.len() {
                        charge_exhaust(steps, str_exhaust_cost(&t))?;
                        if t == *tag {
                            return Ok(vec![Cow::Owned(payload)]);
                        }
                    } else {
                        charge_exhaust(steps, 1)?;
                    }
                }
            }
            Ok(vec![Cow::Owned(Ty::Unit)])
        }
        (c, _) => {
            let arity = c.arity();
            charge_exhaust(steps, arity)?;
            Ok(vec![Cow::Owned(Ty::Unit); arity])
        }
    }
}

/// Aligns a record pattern against the canonical `target_nominal`,
/// `target_keys`, and open-row `target_extra_keys` of the column, returning
/// only the aligned field patterns (without row tail) while charging
/// string-weighted binary-search key comparisons and output cells against
/// `MAX_EXHAUST_STEPS`.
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
    steps: &mut usize,
) -> Result<Option<Vec<Pat>>, ()> {
    let total_cols = target_keys
        .len()
        .saturating_add(target_extra_keys.len().saturating_mul(2));
    match pat {
        Pat::Wildcard => {
            charge_exhaust(steps, total_cols)?;
            Ok(Some(vec![Pat::Wildcard; total_cols]))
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
                match target_nominal {
                    Some(tn) if tn.len() == pn.len() => {
                        charge_exhaust(steps, str_exhaust_cost(pn))?;
                        if tn != pn {
                            return Ok(None);
                        }
                    }
                    _ => {
                        charge_exhaust(steps, 1)?;
                        return Ok(None);
                    }
                }
            }
            if pat_keys.len() > target_keys.len().saturating_add(target_extra_keys.len()) {
                return Ok(None);
            }
            for k in pat_keys {
                let in_target = binary_search_str_metered(target_keys, k, steps)?.is_ok();
                if !in_target {
                    let in_extra = binary_search_str_metered(target_extra_keys, k, steps)?.is_ok();
                    if !in_extra {
                        return Ok(None);
                    }
                }
            }
            charge_exhaust(steps, total_cols)?;
            let mut out = Vec::with_capacity(total_cols);
            for key in target_keys {
                if let Ok(pos) = binary_search_str_metered(pat_keys, key, steps)? {
                    out.push(c.args[pos].clone());
                } else {
                    out.push(Pat::Wildcard);
                }
            }
            for key in target_extra_keys {
                if let Ok(pos) = binary_search_str_metered(pat_keys, key, steps)? {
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

/// Per-`specialize_matrix` memoization tables keyed by `Arc::as_ptr(c) as usize`
/// (lifetime-safe because `matrix` stays immutably borrowed for the entire
/// specialization pass).
struct SpecializeMemo {
    ctor_eq: BTreeMap<usize, bool>,
    record_align: BTreeMap<usize, Option<Vec<Pat>>>,
}

/// Specializes matrix `matrix` with respect to head constructor `ctor`,
/// lazily expanding column-0 [`Pat::Or`] alternatives, memoizing constructor
/// equality and `Ctor::Record` field alignment per `Arc<CtorPat>` pointer
/// across rows, and charging every visited input row, string comparison, and
/// output cell against `MAX_EXHAUST_STEPS`.
fn specialize_matrix(
    matrix: &[Vec<Pat>],
    ctor: &Ctor,
    steps: &mut usize,
) -> Result<Vec<Vec<Pat>>, ()> {
    let mut out = Vec::new();
    let mut memo = SpecializeMemo {
        ctor_eq: BTreeMap::new(),
        record_align: BTreeMap::new(),
    };
    for row in matrix {
        charge_exhaust(steps, 1)?;
        if let Some((head, tail)) = row.split_first() {
            specialize_head_into(head, tail, ctor, &mut out, &mut memo, steps)?;
        }
    }
    Ok(out)
}

fn specialize_single_pat_into(
    cur: &Pat,
    tail: &[Pat],
    ctor: &Ctor,
    out: &mut Vec<Vec<Pat>>,
    memo: &mut SpecializeMemo,
    steps: &mut usize,
) -> Result<(), ()> {
    if let Ctor::Record {
        nominal,
        keys: target_keys,
        extra_keys: target_extra_keys,
    } = ctor
    {
        match cur {
            Pat::Wildcard => {
                let total_cols = target_keys
                    .len()
                    .saturating_add(target_extra_keys.len().saturating_mul(2));
                let row_cells = total_cols.saturating_add(tail.len());
                charge_exhaust(steps, row_cells)?;
                let mut row = Vec::with_capacity(row_cells);
                row.resize(total_cols, Pat::Wildcard);
                row.extend_from_slice(tail);
                out.push(row);
            }
            Pat::Ctor(c) => {
                let ptr = Arc::as_ptr(c) as usize;
                let aligned_opt = match memo.record_align.entry(ptr) {
                    Entry::Occupied(occ) => occ.into_mut().as_deref(),
                    Entry::Vacant(vac) => {
                        let computed = expand_record_args_metered(
                            cur,
                            nominal.as_deref(),
                            target_keys,
                            target_extra_keys,
                            steps,
                        )?;
                        vac.insert(computed).as_deref()
                    }
                };
                if let Some(aligned) = aligned_opt {
                    let row_cells = aligned.len().saturating_add(tail.len());
                    charge_exhaust(steps, row_cells)?;
                    let mut row = Vec::with_capacity(row_cells);
                    row.extend_from_slice(aligned);
                    row.extend_from_slice(tail);
                    out.push(row);
                }
            }
            _ => {}
        }
        return Ok(());
    }
    match cur {
        Pat::Wildcard => {
            let arity = ctor.arity();
            let row_cells = arity.saturating_add(tail.len());
            charge_exhaust(steps, row_cells)?;
            let mut row = Vec::with_capacity(row_cells);
            row.resize(arity, Pat::Wildcard);
            row.extend_from_slice(tail);
            out.push(row);
        }
        Pat::Ctor(c) => {
            let ptr = Arc::as_ptr(c) as usize;
            let matched = if let Some(&cached) = memo.ctor_eq.get(&ptr) {
                cached
            } else {
                let eq = ctor_eq_metered(&c.ctor, ctor, steps)?;
                memo.ctor_eq.insert(ptr, eq);
                eq
            };
            if matched {
                let row_cells = c.args.len().saturating_add(tail.len());
                charge_exhaust(steps, row_cells)?;
                let mut row = Vec::with_capacity(row_cells);
                row.extend_from_slice(&c.args);
                row.extend_from_slice(tail);
                out.push(row);
            }
        }
        _ => {}
    }
    Ok(())
}

fn specialize_head_into(
    head: &Pat,
    tail: &[Pat],
    ctor: &Ctor,
    out: &mut Vec<Vec<Pat>>,
    memo: &mut SpecializeMemo,
    steps: &mut usize,
) -> Result<(), ()> {
    let Pat::Or(root_alts) = head else {
        return specialize_single_pat_into(head, tail, ctor, out, memo, steps);
    };
    if root_alts.is_empty() {
        charge_exhaust(steps, 1)?;
        return Ok(());
    }
    let mut stack: Vec<core::slice::Iter<'_, Pat>> = vec![root_alts.iter()];
    while let Some(top) = stack.last_mut() {
        let Some(cur) = top.next() else {
            stack.pop();
            continue;
        };
        charge_exhaust(steps, 1)?;
        if let Pat::Or(alts) = cur {
            if alts.is_empty() {
                charge_exhaust(steps, 1)?;
            } else {
                stack.push(alts.iter());
            }
            continue;
        }
        specialize_single_pat_into(cur, tail, ctor, out, memo, steps)?;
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
            steps,
        )?
        else {
            return Ok(None);
        };
        charge_exhaust(steps, tail.len())?;
        expanded.reserve(tail.len());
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
        Pat::Ctor(c) if ctor_eq_metered(&c.ctor, ctor, steps)? => {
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
    let root_alts = match head {
        Pat::Wildcard => {
            charge_exhaust(steps, tail.len())?;
            out.push(tail.to_vec());
            return Ok(());
        }
        Pat::Or(alts) => alts,
        _ => return Ok(()),
    };
    if root_alts.is_empty() {
        charge_exhaust(steps, 1)?;
        return Ok(());
    }
    let mut stack: Vec<core::slice::Iter<'_, Pat>> = vec![root_alts.iter()];
    while let Some(top) = stack.last_mut() {
        let Some(cur) = top.next() else {
            stack.pop();
            continue;
        };
        charge_exhaust(steps, 1)?;
        match cur {
            Pat::Wildcard => {
                charge_exhaust(steps, tail.len())?;
                out.push(tail.to_vec());
            }
            Pat::Or(alts) => {
                if alts.is_empty() {
                    charge_exhaust(steps, 1)?;
                } else {
                    stack.push(alts.iter());
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Maranget's `U(P, q)` — returns `true` iff pattern vector `vec` can match
/// some value not already covered by `matrix`.
fn is_useful<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<bool, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    Ok(find_witness(matrix, vec, col_tys, resolve_adt_ctors, steps, 0)?.is_some())
}

enum MemberRowInfo<'a> {
    None,
    Record {
        fields: BTreeSet<&'a str>,
        has_tail: bool,
    },
    Variant {
        tags: BTreeSet<&'a str>,
        has_tail: bool,
    },
    NamedPending,
    NamedRecord(BTreeSet<String>),
    NamedAdt(BTreeSet<String>),
    NamedOpaque,
}

/// Precomputed borrowed field/tag metadata for a single concrete union member
/// so `filter_matrix_for_member` walks `Ty::Record` / `Ty::Variant` rows once
/// with zero `String` or `Ty` clones.
struct MemberFilterInfo<'a> {
    member: &'a Ty,
    row_info: MemberRowInfo<'a>,
}

impl<'a> MemberFilterInfo<'a> {
    fn new(member: &'a Ty, steps: &mut usize) -> Result<Self, ()> {
        let row_info = match member {
            Ty::Record(row) => {
                let (fields, has_tail) = collect_field_row_keys_metered(row, steps)?;
                MemberRowInfo::Record { fields, has_tail }
            }
            Ty::Variant(row) => {
                let (tags, has_tail) = collect_field_row_keys_metered(row, steps)?;
                MemberRowInfo::Variant { tags, has_tail }
            }
            Ty::Named(_, _) => MemberRowInfo::NamedPending,
            _ => MemberRowInfo::None,
        };
        Ok(Self { member, row_info })
    }

    fn ensure_named_resolved<F>(
        &mut self,
        name: &str,
        args: &[Ty],
        resolve_adt_ctors: &mut F,
        steps: &mut usize,
    ) -> Result<(), ()>
    where
        F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
    {
        if !matches!(self.row_info, MemberRowInfo::NamedPending) {
            return Ok(());
        }
        self.row_info = match resolve_adt_ctors(name, args) {
            Some(ExhaustTypeInfo::Record(fields)) => {
                let mut set = BTreeSet::new();
                for k in fields.into_keys() {
                    charge_exhaust(steps, str_exhaust_cost(&k))?;
                    set.insert(k);
                }
                MemberRowInfo::NamedRecord(set)
            }
            Some(ExhaustTypeInfo::Adt(ctors)) => {
                let mut set = BTreeSet::new();
                for (c, _, _) in ctors {
                    charge_exhaust(steps, str_exhaust_cost(&c))?;
                    set.insert(c);
                }
                MemberRowInfo::NamedAdt(set)
            }
            None => MemberRowInfo::NamedOpaque,
        };
        Ok(())
    }
}

/// Returns `Ok(true)` iff a value of concrete non-union type `info.member` can
/// match constructor `ctor`.
///
/// When `for_coverage` is `true` (filtering earlier matrix rows that prove
/// coverage), open record rows only count as covered if EVERY key in
/// `pat_keys` is statically guaranteed present in the record row (never relying
/// on an unknown row tail), and `Ty::Var` is never considered covered by a
/// concrete constructor.
fn ctor_matches_member<F>(
    ctor: &Ctor,
    info: &mut MemberFilterInfo<'_>,
    for_coverage: bool,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<bool, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    if let Ty::Var(_) = info.member {
        return Ok(!for_coverage);
    }
    match ctor {
        Ctor::Unit => Ok(matches!(info.member, Ty::Unit)),
        Ctor::Bool(b) => Ok(matches!(info.member, Ty::Bool)
            || matches!(info.member, Ty::Singleton(SingletonTy::Bool(sb)) if sb == b)),
        Ctor::Int(n) => Ok(matches!(info.member, Ty::Int)
            || matches!(info.member, Ty::Singleton(SingletonTy::Int(sn)) if sn == n)),
        Ctor::Float(_) => Ok(matches!(info.member, Ty::Float)),
        Ctor::Rat(_, _) => Ok(matches!(info.member, Ty::Rat | Ty::Float)),
        Ctor::Regex(_) => Ok(matches!(info.member, Ty::Regex)),
        Ctor::String(s) => match info.member {
            Ty::String => Ok(true),
            Ty::Singleton(SingletonTy::String(ss)) => {
                if ss.len() != s.len() {
                    return Ok(false);
                }
                charge_exhaust(steps, str_exhaust_cost(s))?;
                Ok(ss.as_ref() == s.as_str())
            }
            _ => Ok(false),
        },
        Ctor::Keyword(k) => match info.member {
            Ty::Keyword => Ok(true),
            Ty::Singleton(SingletonTy::Keyword(sk)) => {
                if sk.len() != k.len() {
                    return Ok(false);
                }
                charge_exhaust(steps, str_exhaust_cost(k))?;
                Ok(sk.as_ref() == k.as_str())
            }
            _ => Ok(false),
        },
        Ctor::Tuple(n) => Ok(matches!(info.member, Ty::Tuple(ts) if ts.len() == *n)),
        Ctor::ListNil | Ctor::ListCons | Ctor::ListAny => Ok(matches!(info.member, Ty::List(_))),
        Ctor::Record {
            nominal,
            keys: pat_keys,
            ..
        } => match info.member {
            Ty::Record(_) => {
                if nominal.is_some() {
                    return Ok(false);
                }
                if let MemberRowInfo::Record { fields, has_tail } = &info.row_info {
                    for k in pat_keys {
                        charge_exhaust(steps, str_exhaust_cost(k))?;
                        if !(fields.contains(k.as_str()) || (!for_coverage && *has_tail)) {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
            Ty::Named(name, args) => {
                if let Some(pat_qname) = nominal {
                    charge_exhaust(steps, str_exhaust_cost(pat_qname))?;
                    if pat_qname != name {
                        return Ok(false);
                    }
                }
                info.ensure_named_resolved(name, args, resolve_adt_ctors, steps)?;
                if let MemberRowInfo::NamedRecord(fields) = &info.row_info {
                    for k in pat_keys {
                        charge_exhaust(steps, str_exhaust_cost(k))?;
                        if !fields.contains(k.as_str()) {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
        Ctor::Label(tag) => match info.member {
            Ty::Named(name, args) => {
                info.ensure_named_resolved(name, args, resolve_adt_ctors, steps)?;
                if let MemberRowInfo::NamedAdt(ctors) = &info.row_info {
                    charge_exhaust(steps, str_exhaust_cost(tag))?;
                    Ok(ctors.contains(tag.as_str()))
                } else {
                    Ok(false)
                }
            }
            Ty::Variant(_) => {
                if let MemberRowInfo::Variant { tags, has_tail } = &info.row_info {
                    charge_exhaust(steps, str_exhaust_cost(tag))?;
                    Ok(tags.contains(tag.as_str()) || (!for_coverage && *has_tail))
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

fn ctor_pat_matches_member_cached<F>(
    c: &Arc<CtorPat>,
    info: &mut MemberFilterInfo<'_>,
    ctor_memo: &mut BTreeMap<usize, bool>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<bool, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let ptr = Arc::as_ptr(c) as usize;
    if let Some(&cached) = ctor_memo.get(&ptr) {
        return Ok(cached);
    }
    let matched = ctor_matches_member(&c.ctor, info, true, resolve_adt_ctors, steps)?;
    ctor_memo.insert(ptr, matched);
    Ok(matched)
}

fn filter_head_for_member<F>(
    head: &Pat,
    info: &mut MemberFilterInfo<'_>,
    ctor_memo: &mut BTreeMap<usize, bool>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<Pat>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match head {
        Pat::Wildcard => Ok(Some(Pat::Wildcard)),
        Pat::TypeGuard(matched) => {
            if matched.iter().any(|m| m == info.member) {
                Ok(Some(Pat::Wildcard))
            } else {
                Ok(None)
            }
        }
        Pat::Ctor(c) => {
            if ctor_pat_matches_member_cached(c, info, ctor_memo, resolve_adt_ctors, steps)? {
                Ok(Some(head.clone()))
            } else {
                Ok(None)
            }
        }
        Pat::Or(alts) => {
            let mut kept = Vec::new();
            let mut stack: Vec<core::slice::Iter<'_, Pat>> = vec![alts.iter()];
            while let Some(top) = stack.last_mut() {
                let Some(alt) = top.next() else {
                    stack.pop();
                    continue;
                };
                charge_exhaust(steps, 1)?;
                match alt {
                    Pat::Wildcard => return Ok(Some(Pat::Wildcard)),
                    Pat::TypeGuard(matched) => {
                        if matched.iter().any(|m| m == info.member) {
                            return Ok(Some(Pat::Wildcard));
                        }
                    }
                    Pat::Ctor(c) => {
                        if ctor_pat_matches_member_cached(
                            c,
                            info,
                            ctor_memo,
                            resolve_adt_ctors,
                            steps,
                        )? {
                            kept.push(alt.clone());
                        }
                    }
                    Pat::Or(nested) => {
                        stack.push(nested.iter());
                    }
                }
            }
            match kept.len() {
                0 => Ok(None),
                1 => Ok(kept.pop()),
                len => {
                    charge_exhaust(steps, len)?;
                    Ok(Some(Pat::or(kept)))
                }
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
    let mut info = MemberFilterInfo::new(member, steps)?;
    filter_matrix_for_member_with_info(matrix, &mut info, resolve_adt_ctors, steps)
}

fn filter_matrix_for_member_with_info<F>(
    matrix: &[Vec<Pat>],
    info: &mut MemberFilterInfo<'_>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Vec<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let mut out = Vec::new();
    let mut or_memo: BTreeMap<usize, Option<Pat>> = BTreeMap::new();
    let mut ctor_memo: BTreeMap<usize, bool> = BTreeMap::new();
    for row in matrix {
        charge_exhaust(steps, 1)?;
        let Some((head, tail)) = row.split_first() else {
            continue;
        };
        let filtered = if let Pat::Or(alts) = head {
            let ptr = Arc::as_ptr(alts) as *const Pat as usize;
            if let Some(cached) = or_memo.get(&ptr) {
                cached.clone()
            } else {
                let res = filter_head_for_member(
                    head,
                    info,
                    &mut ctor_memo,
                    resolve_adt_ctors,
                    steps,
                )?;
                or_memo.insert(ptr, res.clone());
                res
            }
        } else {
            filter_head_for_member(head, info, &mut ctor_memo, resolve_adt_ctors, steps)?
        };
        if let Some(new_head) = filtered {
            charge_exhaust(steps, row.len())?;
            let mut new_row = Vec::with_capacity(row.len());
            new_row.push(new_head);
            new_row.extend_from_slice(tail);
            out.push(new_row);
        }
    }
    Ok(out)
}

fn normalize_type_guards_for_member(
    matrix: &[Vec<Pat>],
    member: &Ty,
    steps: &mut usize,
) -> Result<Vec<Vec<Pat>>, ()> {
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        charge_exhaust(steps, 1)?;
        let Some((head, tail)) = row.split_first() else {
            out.push(Vec::new());
            continue;
        };
        match head {
            Pat::TypeGuard(matched) => {
                charge_exhaust(steps, matched.len().max(1))?;
                if matched.iter().any(|m| m == member) {
                    charge_exhaust(steps, row.len())?;
                    let mut new_row = Vec::with_capacity(row.len());
                    new_row.push(Pat::Wildcard);
                    new_row.extend_from_slice(tail);
                    out.push(new_row);
                }
            }
            _ => {
                charge_exhaust(steps, row.len())?;
                out.push(row.clone());
            }
        }
    }
    Ok(out)
}

/// Maranget's witness-constructing `U_rec(P, q)`: returns `Some(witness_row)`
/// if `vec` is useful against `matrix`, or `None` if `matrix` already covers
/// every value matched by `vec`.
///
/// Each specialized branch lives in a dedicated `#[inline(never)]` helper so
/// debug stack frames stay compact across the full `MAX_EXHAUST_DEPTH = 256`
/// recursion bound on 2 MiB stacks.
#[inline(never)]
fn find_witness<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    if depth > MAX_EXHAUST_DEPTH {
        return Err(());
    }
    charge_exhaust(steps, 1)?;
    if vec.is_empty() {
        return Ok(if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        });
    }

    let head_ty = col_tys[0].as_ref();
    let tail_tys = &col_tys[1..];

    // On concrete single-member scrutinees (including structural and nominal
    // records), evaluate column-0 `Pat::TypeGuard` strictly against `head_ty`
    // before empty-matrix or record-column dispatch so matching guards behave
    // as wildcards and non-matching guards never appear reachable or cover rows.
    if !matches!(head_ty, Ty::Union(_)) {
        if let Pat::TypeGuard(matched) = &vec[0] {
            charge_exhaust(steps, matched.len().max(1))?;
            if !matched.iter().any(|m| m == head_ty) {
                return Ok(None);
            }
            charge_exhaust(steps, vec.len())?;
            let mut norm_vec = Vec::with_capacity(vec.len());
            norm_vec.push(Pat::Wildcard);
            norm_vec.extend_from_slice(&vec[1..]);
            return find_witness(
                matrix,
                &norm_vec,
                col_tys,
                resolve_adt_ctors,
                steps,
                depth + 1,
            );
        }
    }

    if matrix.is_empty() {
        charge_exhaust(steps, vec.len())?;
        return Ok(Some(vec.to_vec()));
    }

    // Maranget or-pattern rule: `(p1 | ... | pk, q...)` is useful against `P`
    // iff at least one alternative `(pi, q...)` is useful against `P`.
    if let Pat::Or(alts) = &vec[0] {
        return find_witness_or(matrix, alts, vec, col_tys, resolve_adt_ctors, steps, depth);
    }

    // Union column specialization: a pattern vector `vec` is useful on
    // `Ty::Union(members)` iff there exists a concrete union member `m`
    // compatible with `vec[0]` for which `vec` is useful against the
    // member-filtered sub-matrix. This unifies arbitrary nested unions (such as
    // `(Bool, Bool) | String` or `Maybe (Int | ())`) directly into Maranget.
    if let Ty::Union(members) = head_ty {
        return find_witness_union_col(
            matrix,
            vec,
            members,
            tail_tys,
            resolve_adt_ctors,
            steps,
            depth,
        );
    }

    if matrix
        .iter()
        .any(|r| matches!(r.first(), Some(Pat::TypeGuard(_))))
    {
        let norm_mat = normalize_type_guards_for_member(matrix, head_ty, steps)?;
        return find_witness(
            &norm_mat,
            vec,
            col_tys,
            resolve_adt_ctors,
            steps,
            depth + 1,
        );
    }

    // Once narrowed to a concrete `Ty::List(_)`, a spread-only pattern `[..r]`
    // (`Ctor::ListAny(r)`) matches every list iff `r` matches it.
    if matches!(head_ty, Ty::List(_)) {
        if let Some(res) =
            find_witness_try_list_any(matrix, vec, col_tys, resolve_adt_ctors, steps, depth)?
        {
            return Ok(res);
        }
    }

    // Resolve nominal `Ty::Named` once and reuse the result across record-column,
    // constructor-argument, and wildcard-signature paths without double lookups.
    let pre_resolved_named: Option<Option<ExhaustTypeInfo>> = match head_ty {
        Ty::Record(_) => {
            return find_witness_record_col(
                matrix,
                vec,
                head_ty,
                None,
                tail_tys,
                resolve_adt_ctors,
                steps,
                depth,
            );
        }
        Ty::Named(name, args) => {
            let info = resolve_adt_ctors(name, args);
            if let Some(ExhaustTypeInfo::Record(fields)) = info {
                return find_witness_record_col(
                    matrix,
                    vec,
                    head_ty,
                    Some(fields),
                    tail_tys,
                    resolve_adt_ctors,
                    steps,
                    depth,
                );
            }
            Some(info)
        }
        _ => None,
    };

    match &vec[0] {
        Pat::Or(_) => unreachable!("Pat::Or handled above"),
        Pat::TypeGuard(_) => unreachable!("Pat::TypeGuard handled above for non-union head_ty"),
        Pat::Ctor(c) => find_witness_ctor(
            matrix,
            c,
            &vec[1..],
            head_ty,
            pre_resolved_named,
            tail_tys,
            resolve_adt_ctors,
            steps,
            depth,
        ),
        Pat::Wildcard => find_witness_wildcard(
            matrix,
            &vec[1..],
            head_ty,
            pre_resolved_named,
            tail_tys,
            resolve_adt_ctors,
            steps,
            depth,
        ),
    }
}

#[inline(never)]
fn find_witness_or<F>(
    matrix: &[Vec<Pat>],
    alts: &[Pat],
    vec: &[Pat],
    col_tys: &[Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    for alt in alts {
        charge_exhaust(steps, vec.len())?;
        let mut sub_vec = Vec::with_capacity(vec.len());
        sub_vec.push(alt.clone());
        sub_vec.extend_from_slice(&vec[1..]);
        if let Some(wit) = find_witness(
            matrix,
            &sub_vec,
            col_tys,
            resolve_adt_ctors,
            steps,
            depth + 1,
        )? {
            return Ok(Some(wit));
        }
    }
    Ok(None)
}

#[inline(never)]
fn find_witness_union_col<'a, F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    members: &'a [Ty],
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    for member in members {
        charge_exhaust(steps, 1)?;
        if let Pat::Ctor(c) = &vec[0] {
            if matches!(member, Ty::Record(_))
                && !matches!(c.ctor, Ctor::Record { nominal: None, .. })
            {
                continue;
            }
            if matches!(member, Ty::Variant(_)) && !matches!(c.ctor, Ctor::Label(_)) {
                continue;
            }
        }
        let mut member_info = match &vec[0] {
            Pat::TypeGuard(matched) if !matched.iter().any(|m| m == member) => continue,
            _ => MemberFilterInfo::new(member, steps)?,
        };
        let member_vec0 = match &vec[0] {
            Pat::Wildcard | Pat::TypeGuard(_) => Some(Pat::Wildcard),
            Pat::Ctor(c) => {
                if ctor_matches_member(&c.ctor, &mut member_info, false, resolve_adt_ctors, steps)?
                {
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
        let sub_mat =
            filter_matrix_for_member_with_info(matrix, &mut member_info, resolve_adt_ctors, steps)?;
        let col_len = tail_tys.len().saturating_add(1);
        charge_exhaust(steps, vec.len().saturating_add(col_len))?;
        let mut sub_vec = Vec::with_capacity(vec.len());
        sub_vec.push(head_pat);
        sub_vec.extend_from_slice(&vec[1..]);
        let mut sub_tys: Vec<Cow<'a, Ty>> = Vec::with_capacity(col_len);
        sub_tys.push(Cow::Borrowed(member));
        sub_tys.extend(tail_tys.iter().map(|c| Cow::Borrowed(c.as_ref())));
        if let Some(wit) = find_witness(
            &sub_mat,
            &sub_vec,
            &sub_tys,
            resolve_adt_ctors,
            steps,
            depth + 1,
        )? {
            return Ok(Some(wit));
        }
    }
    Ok(None)
}

#[inline(never)]
fn find_witness_try_list_any<F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    col_tys: &[Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Option<Vec<Pat>>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let mut seen_list_any_or_ptrs: BTreeSet<usize> = BTreeSet::new();
    let mut has_list_any = pat_has_list_any_metered(&vec[0], steps, &mut seen_list_any_or_ptrs)?;
    if !has_list_any {
        for r in matrix {
            if let Some(head) = r.first() {
                if pat_has_list_any_metered(head, steps, &mut seen_list_any_or_ptrs)? {
                    has_list_any = true;
                    break;
                }
            } else {
                charge_exhaust(steps, 1)?;
            }
        }
    }
    if !has_list_any {
        return Ok(None);
    }

    let (norm_mat, norm_vec) = normalize_list_any_column(matrix, vec, steps)?;
    find_witness(
        &norm_mat,
        &norm_vec,
        col_tys,
        resolve_adt_ctors,
        steps,
        depth + 1,
    )
    .map(Some)
}

#[inline(never)]
fn normalize_list_any_column(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    steps: &mut usize,
) -> Result<(Vec<Vec<Pat>>, Vec<Pat>), ()> {
    let mut norm_memo: BTreeMap<usize, Pat> = BTreeMap::new();
    let mut norm_mat: Vec<Vec<Pat>> = Vec::new();
    for r in matrix {
        charge_exhaust(steps, 1usize.saturating_add(r.len()))?;
        if let Some(head) = r.first() {
            let norm_head = normalize_list_any_pat_metered(head, steps, &mut norm_memo)?;
            let mut nr = Vec::with_capacity(r.len());
            nr.push(norm_head);
            nr.extend_from_slice(&r[1..]);
            norm_mat.push(nr);
        } else {
            norm_mat.push(Vec::new());
        }
    }
    charge_exhaust(steps, vec.len())?;
    let norm_head = normalize_list_any_pat_metered(&vec[0], steps, &mut norm_memo)?;
    let mut norm_vec = Vec::with_capacity(vec.len());
    norm_vec.push(norm_head);
    norm_vec.extend_from_slice(&vec[1..]);
    Ok((norm_mat, norm_vec))
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn find_witness_record_col<'a, F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    head_ty: &'a Ty,
    resolved_record_fields: Option<BTreeMap<String, Ty>>,
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let Some((rec_ctor, spec_mat, spec_vec, next_tys)) = prepare_record_col(
        matrix,
        vec,
        head_ty,
        resolved_record_fields,
        tail_tys,
        resolve_adt_ctors,
        steps,
    )?
    else {
        return Ok(None);
    };
    let Some(mut wit) = find_witness(
        &spec_mat,
        &spec_vec,
        &next_tys,
        resolve_adt_ctors,
        steps,
        depth + 1,
    )?
    else {
        return Ok(None);
    };
    let arity = rec_ctor.arity();
    let rest = wit.split_off(arity);
    let mut res = vec![Pat::ctor(rec_ctor, wit)];
    res.extend(rest);
    Ok(Some(res))
}

type PreparedRecordCol<'a> = (Ctor, Vec<Vec<Pat>>, Vec<Pat>, Vec<Cow<'a, Ty>>);

#[inline(never)]
fn prepare_record_col<'a, F>(
    matrix: &[Vec<Pat>],
    vec: &[Pat],
    head_ty: &'a Ty,
    resolved_record_fields: Option<BTreeMap<String, Ty>>,
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<Option<PreparedRecordCol<'a>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    charge_exhaust(steps, matrix.len().saturating_add(1))?;
    let mut col_pats: Vec<&Pat> = Vec::with_capacity(matrix.len().saturating_add(1));
    col_pats.extend(matrix.iter().filter_map(|r| r.first()));
    col_pats.push(&vec[0]);
    let pre_resolved = resolved_record_fields.map(|fields| Some(ExhaustTypeInfo::Record(fields)));
    let Some(complete) =
        complete_ctors_with_resolved(head_ty, &col_pats, pre_resolved, resolve_adt_ctors, steps)?
    else {
        return Ok(None);
    };
    let Some((rec_ctor, field_tys)) = complete.into_iter().next() else {
        return Ok(None);
    };
    let spec_mat = specialize_matrix(matrix, &rec_ctor, steps)?;
    let Some(spec_vec) = specialize_row(vec, &rec_ctor, steps)? else {
        return Ok(None);
    };
    charge_exhaust(steps, field_tys.len().saturating_add(tail_tys.len()))?;
    let mut next_tys = field_tys;
    next_tys.reserve(tail_tys.len());
    next_tys.extend(tail_tys.iter().map(|c| Cow::Borrowed(c.as_ref())));
    Ok(Some((rec_ctor, spec_mat, spec_vec, next_tys)))
}

#[inline(never)]
fn find_witness_default_wildcard<F>(
    matrix: &[Vec<Pat>],
    tail_vec: &[Pat],
    tail_tys: &[Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let def_mat = default_matrix(matrix, steps)?;
    let Some(rest) = find_witness(
        &def_mat,
        tail_vec,
        tail_tys,
        resolve_adt_ctors,
        steps,
        depth + 1,
    )?
    else {
        return Ok(None);
    };
    let mut res = vec![Pat::Wildcard];
    res.extend(rest);
    Ok(Some(res))
}

type PreparedCtorStep<'a> = (Vec<Vec<Pat>>, Vec<Pat>, Vec<Cow<'a, Ty>>);

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn prepare_ctor_step<'a, F>(
    matrix: &[Vec<Pat>],
    c: &CtorPat,
    tail_vec: &[Pat],
    head_ty: &'a Ty,
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<PreparedCtorStep<'a>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let ctor = &c.ctor;
    let args = &c.args;
    let spec_mat = specialize_matrix(matrix, ctor, steps)?;
    let spec_len = args.len().saturating_add(tail_vec.len());
    charge_exhaust(steps, spec_len)?;
    let mut spec_vec = Vec::with_capacity(spec_len);
    spec_vec.extend_from_slice(args);
    spec_vec.extend_from_slice(tail_vec);
    let mut next_tys =
        ctor_arg_types_with_resolved(ctor, head_ty, pre_resolved, resolve_adt_ctors, steps)?;
    charge_exhaust(steps, tail_tys.len())?;
    next_tys.reserve(tail_tys.len());
    next_tys.extend(tail_tys.iter().map(|ty| Cow::Borrowed(ty.as_ref())));
    Ok((spec_mat, spec_vec, next_tys))
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn find_witness_ctor<'a, F>(
    matrix: &[Vec<Pat>],
    c: &CtorPat,
    tail_vec: &[Pat],
    head_ty: &'a Ty,
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    let (spec_mat, spec_vec, next_tys) = prepare_ctor_step(
        matrix,
        c,
        tail_vec,
        head_ty,
        pre_resolved,
        tail_tys,
        resolve_adt_ctors,
        steps,
    )?;
    let Some(mut wit) = find_witness(
        &spec_mat,
        &spec_vec,
        &next_tys,
        resolve_adt_ctors,
        steps,
        depth + 1,
    )?
    else {
        return Ok(None);
    };
    let arity = c.ctor.arity();
    let rest = wit.split_off(arity);
    let mut res = vec![Pat::ctor(c.ctor.clone(), wit)];
    res.extend(rest);
    Ok(Some(res))
}

enum WildcardPlan<'a> {
    Complete(CompleteCtors<'a>),
    Missing(Pat),
    Open,
}

#[cfg(test)]
#[inline(never)]
fn plan_wildcard_col<'a, F>(
    matrix: &[Vec<Pat>],
    head_ty: &'a Ty,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<WildcardPlan<'a>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    plan_wildcard_col_with_resolved(matrix, head_ty, None, resolve_adt_ctors, steps)
}

#[inline(never)]
fn plan_wildcard_col_with_resolved<'a, F>(
    matrix: &[Vec<Pat>],
    head_ty: &'a Ty,
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
) -> Result<WildcardPlan<'a>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    charge_exhaust(steps, matrix.len())?;
    let col_pats: Vec<&Pat> = matrix.iter().filter_map(|r| r.first()).collect();

    let Some(mut all_ctors) =
        complete_ctors_with_resolved(head_ty, &col_pats, pre_resolved, resolve_adt_ctors, steps)?
    else {
        return Ok(WildcardPlan::Open);
    };

    // Gather head constructors that actually appear in column 0 without cloning
    // `Ctor` payloads or rescanning shared `Arc<CtorPat>` nodes.
    let mut seen_ctors: BTreeSet<&Ctor> = BTreeSet::new();
    let mut seen_ctor_or_ptrs: BTreeSet<usize> = BTreeSet::new();
    let mut seen_ctor_ptrs: BTreeSet<usize> = BTreeSet::new();
    for &pat in &col_pats {
        visit_head_pats_metered(pat, steps, &mut seen_ctor_or_ptrs, &mut |p, steps| {
            if let Pat::Ctor(c) = p {
                let ptr = Arc::as_ptr(c) as usize;
                if seen_ctor_ptrs.insert(ptr) {
                    if let Some(cost) = ctor_str_cost(&c.ctor) {
                        charge_exhaust(steps, cost)?;
                    }
                    seen_ctors.insert(&c.ctor);
                }
            }
            Ok(true)
        })?;
    }

    let Some(missing_idx) = all_ctors.iter().position(|(c, _)| !seen_ctors.contains(c)) else {
        return Ok(WildcardPlan::Complete(all_ctors));
    };
    let head_witness = if seen_ctors.is_empty() {
        Pat::Wildcard
    } else {
        let (missing_ctor, _) = all_ctors.swap_remove(missing_idx);
        let arity = missing_ctor.arity();
        charge_exhaust(steps, arity)?;
        Pat::ctor(missing_ctor, vec![Pat::Wildcard; arity])
    };
    Ok(WildcardPlan::Missing(head_witness))
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn find_witness_wildcard<'a, F>(
    matrix: &[Vec<Pat>],
    tail_vec: &[Pat],
    head_ty: &'a Ty,
    pre_resolved: Option<Option<ExhaustTypeInfo>>,
    tail_tys: &'a [Cow<'_, Ty>],
    resolve_adt_ctors: &mut F,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<Vec<Pat>>, ()>
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match plan_wildcard_col_with_resolved(matrix, head_ty, pre_resolved, resolve_adt_ctors, steps)?
    {
        WildcardPlan::Complete(all_ctors) => {
            // Complete signature present: test every constructor.
            for (ctor, arg_tys) in all_ctors {
                let spec_mat = specialize_matrix(matrix, &ctor, steps)?;
                let arity = ctor.arity();
                let spec_len = arity.saturating_add(tail_vec.len());
                charge_exhaust(steps, spec_len)?;
                let mut spec_vec = Vec::with_capacity(spec_len);
                spec_vec.resize(arity, Pat::Wildcard);
                spec_vec.extend_from_slice(tail_vec);
                let mut next_tys = arg_tys;
                charge_exhaust(steps, next_tys.len().saturating_add(tail_tys.len()))?;
                next_tys.reserve(tail_tys.len());
                next_tys.extend(tail_tys.iter().map(|c| Cow::Borrowed(c.as_ref())));
                if let Some(mut wit) = find_witness(
                    &spec_mat,
                    &spec_vec,
                    &next_tys,
                    resolve_adt_ctors,
                    steps,
                    depth + 1,
                )? {
                    let rest = wit.split_off(arity);
                    let mut res = vec![Pat::ctor(ctor, wit)];
                    res.extend(rest);
                    return Ok(Some(res));
                }
            }
            Ok(None)
        }
        WildcardPlan::Missing(head_witness) => {
            // At least one constructor is missing from column 0: check the
            // default matrix `D(P)` for remaining columns.
            let def_mat = default_matrix(matrix, steps)?;
            let Some(rest) = find_witness(
                &def_mat,
                tail_vec,
                tail_tys,
                resolve_adt_ctors,
                steps,
                depth + 1,
            )?
            else {
                return Ok(None);
            };
            let mut res = vec![head_witness];
            res.extend(rest);
            Ok(Some(res))
        }
        WildcardPlan::Open => {
            // Infinite or open type (`Int`, `String`, open `Variant`, `Var`):
            // only a default wildcard row can cover all constructors.
            find_witness_default_wildcard(matrix, tail_vec, tail_tys, resolve_adt_ctors, steps, depth)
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
                if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                }
            }
            Ctor::ListNil => "[]".to_string(),
            Ctor::ListCons => format_list_witness(pat, ty, resolve_adt_ctors),
            Ctor::ListAny => "[.._]".to_string(),
            Ctor::Record {
                nominal,
                keys,
                extra_keys,
            } => {
                let (nominal_prefix, owned_fields) = match ty {
                    Ty::Record(_) => (
                        nominal.as_deref().map(crate::common::nominal_display_name),
                        None,
                    ),
                    Ty::Named(name, args) => {
                        let fields = match resolve_adt_ctors(name, args) {
                            Some(ExhaustTypeInfo::Record(fs)) => fs,
                            _ => BTreeMap::new(),
                        };
                        let prefix = nominal.as_deref().unwrap_or(name.as_str());
                        (
                            Some(crate::common::nominal_display_name(prefix)),
                            Some(fields),
                        )
                    }
                    _ => (
                        nominal.as_deref().map(crate::common::nominal_display_name),
                        None,
                    ),
                };
                let row_field_refs: BTreeMap<&str, &Ty> = match ty {
                    Ty::Record(row) => flatten_field_row_refs_unmetered(row),
                    _ => BTreeMap::new(),
                };
                let mut parts = Vec::new();
                for (k, a) in keys.iter().zip(c.args.iter()) {
                    if matches!(a, Pat::Wildcard) && keys.len() > 1 {
                        continue;
                    }
                    let fty = if let Some(fs) = &owned_fields {
                        fs.get(k).unwrap_or(&Ty::Unit)
                    } else {
                        row_field_refs.get(k.as_str()).copied().unwrap_or(&Ty::Unit)
                    };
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
                let wildcard = Pat::Wildcard;
                let inner = c.args.first().unwrap_or(&wildcard);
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
        Ty::List(e) => e.as_ref(),
        _ => &Ty::Unit,
    };
    let mut heads = Vec::new();
    let mut cur = pat;
    while let Pat::Ctor(cp) = cur {
        if !matches!(cp.ctor, Ctor::ListCons) {
            break;
        }
        heads.push(format_witness(&cp.args[0], elem_ty, resolve_adt_ctors));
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

fn label_payload_info<'a, F>(
    tag: &str,
    ty: &'a Ty,
    resolve_adt_ctors: &mut F,
) -> (Cow<'a, Ty>, bool)
where
    F: FnMut(&str, &[Ty]) -> Option<ExhaustTypeInfo>,
{
    match ty {
        Ty::Named(name, args) => {
            if let Some(ExhaustTypeInfo::Adt(ctors)) = resolve_adt_ctors(name, args) {
                if let Some((_, payload, is_nullary)) = ctors.into_iter().find(|(t, _, _)| t == tag)
                {
                    return (Cow::Owned(payload), is_nullary);
                }
            }
            (Cow::Owned(Ty::Unit), false)
        }
        Ty::Variant(row) => {
            let mut cur = row;
            while let FieldRow::Extend {
                label,
                ty: fty,
                tail,
            } = cur
            {
                if label == tag {
                    let is_nullary = matches!(fty.as_ref(), Ty::Unit);
                    return (Cow::Borrowed(fty.as_ref()), is_nullary);
                }
                cur = tail;
            }
            (Cow::Owned(Ty::Unit), false)
        }
        _ => (Cow::Owned(Ty::Unit), false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{RowVarId, Source, Spanned};

    fn make_huge_ty(elems: usize) -> Ty {
        Ty::Tuple(vec![Ty::Int; elems])
    }

    fn make_long_ident(len: usize, suffix: char) -> String {
        let mut s = String::with_capacity(len);
        for _ in 0..len.saturating_sub(1) {
            s.push('k');
        }
        s.push(suffix);
        s
    }

    struct EmptyLookup;

    impl ExhaustLookup for EmptyLookup {
        fn is_struct_variant_ctor(&self, _name: &str) -> bool {
            false
        }
        fn nominal_record_qname(&self, _name: &str) -> Option<&str> {
            None
        }
        fn resolve_adt_ctors(&mut self, _name: &str, _args: &[Ty]) -> Option<ExhaustTypeInfo> {
            None
        }
    }

    #[test]
    fn open_variant_complete_ctors_returns_none_without_cloning_payload() {
        let mut fields = BTreeMap::new();
        fields.insert(String::from("Big"), make_huge_ty(MAX_EXHAUST_STEPS + 10_000));
        fields.insert(String::from("Small"), Ty::Int);
        let open_var = Ty::Variant(FieldRow::from_fields(fields, Some(RowVarId(0))));

        let mut steps = 0usize;
        let mut resolve = |_: &str, _: &[Ty]| None;
        let res = complete_ctors(&open_var, &[], &mut resolve, &mut steps);
        assert!(matches!(res, Ok(None)));
        assert_eq!(steps, 2);
    }

    #[test]
    fn ctor_arg_types_borrows_record_and_variant_fields_without_cloning() {
        let huge_elems = MAX_EXHAUST_STEPS + 10_000;
        let mut fields = BTreeMap::new();
        fields.insert(String::from("a"), Ty::Int);
        fields.insert(String::from("huge"), make_huge_ty(huge_elems));
        let rec_ty = Ty::Record(FieldRow::from_fields(fields, None));

        let mut steps = 0usize;
        let mut resolve = |_: &str, _: &[Ty]| None;
        let only_a = Ctor::Record {
            nominal: None,
            keys: vec![String::from("a")],
            extra_keys: Vec::new(),
        };
        let a_tys = ctor_arg_types(&only_a, &rec_ty, &mut resolve, &mut steps)
            .expect("selecting small field must succeed via Cow::Borrowed");
        assert!(matches!(a_tys.as_slice(), [Cow::Borrowed(Ty::Int)]));
        assert!(steps < 16);

        let want_huge = Ctor::Record {
            nominal: None,
            keys: vec![String::from("huge")],
            extra_keys: Vec::new(),
        };
        let mut steps_huge = 0usize;
        let huge_tys = ctor_arg_types(&want_huge, &rec_ty, &mut resolve, &mut steps_huge)
            .expect("selecting huge record field must borrow in O(1) without cloning");
        assert!(matches!(
            huge_tys.as_slice(),
            [Cow::Borrowed(Ty::Tuple(ts))] if ts.len() == huge_elems
        ));
        assert!(steps_huge < 16);

        // Actually expanding the huge tuple itself still charges `elems.len()` and fails closed.
        let mut steps_expand = 0usize;
        assert!(
            ctor_arg_types(
                &Ctor::Tuple(huge_elems),
                huge_tys[0].as_ref(),
                &mut resolve,
                &mut steps_expand,
            )
            .is_err()
        );

        let mut vfields = BTreeMap::new();
        vfields.insert(String::from("Big"), make_huge_ty(huge_elems));
        let var_ty = Ty::Variant(FieldRow::from_fields(vfields, Some(RowVarId(1))));
        let mut steps_var = 0usize;
        let var_tys = ctor_arg_types(
            &Ctor::Label(String::from("Big")),
            &var_ty,
            &mut resolve,
            &mut steps_var,
        )
        .expect("selecting huge variant payload must borrow in O(1) without cloning");
        assert!(matches!(
            var_tys.as_slice(),
            [Cow::Borrowed(Ty::Tuple(ts))] if ts.len() == huge_elems
        ));
        assert!(steps_var < 16);
    }

    #[test]
    fn cow_col_tys_borrows_without_deep_clones_across_list_tuple_and_union_or() {
        let huge_elems = MAX_EXHAUST_STEPS + 10_000;
        let big = make_huge_ty(huge_elems);
        let list_big = Ty::List(Box::new(big));
        let pair_ty = Ty::Tuple(vec![Ty::Int, list_big]);
        let mut resolve = |_: &str, _: &[Ty]| None;

        // `complete_ctors` and `ctor_arg_types` on `Tuple` and `List[Big]` return `Cow::Borrowed`.
        let mut steps_ctors = 0usize;
        let pair_ctors = complete_ctors(&pair_ty, &[], &mut resolve, &mut steps_ctors)
            .expect("Tuple complete_ctors must borrow elements")
            .expect("Tuple has a complete signature");
        assert_eq!(steps_ctors, 2);
        assert!(matches!(
            pair_ctors[0].1.as_slice(),
            [Cow::Borrowed(Ty::Int), Cow::Borrowed(Ty::List(_))]
        ));

        let list_ty_ref = pair_ctors[0].1[1].as_ref();
        let mut steps_list = 0usize;
        let list_ctors = complete_ctors(list_ty_ref, &[], &mut resolve, &mut steps_list)
            .expect("List[Big] complete_ctors must borrow elem and tail")
            .expect("List has Nil and Cons constructors");
        assert_eq!(steps_list, 2);
        assert!(matches!(
            list_ctors[1].1.as_slice(),
            [Cow::Borrowed(Ty::Tuple(ts)), Cow::Borrowed(Ty::List(_))] if ts.len() == huge_elems
        ));

        let mut steps_list_args = 0usize;
        let list_args = ctor_arg_types(&Ctor::ListCons, list_ty_ref, &mut resolve, &mut steps_list_args)
            .expect("ListCons ctor_arg_types must borrow without deep clones");
        assert_eq!(steps_list_args, 2);
        assert!(matches!(
            list_args.as_slice(),
            [Cow::Borrowed(Ty::Tuple(ts)), Cow::Borrowed(Ty::List(_))] if ts.len() == huge_elems
        ));

        // Covering arm 1 `| (0, _) -> 0` before 2,500-way `| (0 | ... | 0, _) -> 1`
        // proves zero deep clones of `List[Big]` through `find_witness_or` and `tail_tys`.
        let covering_arm1 = vec![Pat::ctor(
            Ctor::Tuple(2),
            vec![Pat::ctor(Ctor::Int(0), Vec::new()), Pat::Wildcard],
        )];
        let matrix = vec![covering_arm1];
        let zero = Pat::ctor(Ctor::Int(0), Vec::new());
        let or_2500 = Pat::or(vec![zero.clone(); 2_500]);
        let arm2_2500 = vec![Pat::ctor(Ctor::Tuple(2), vec![or_2500, Pat::Wildcard])];
        let col_tys = [Cow::Borrowed(&pair_ty)];
        let mut steps_2500 = 0usize;
        let wit_2500 = find_witness(&matrix, &arm2_2500, &col_tys, &mut resolve, &mut steps_2500, 0)
            .expect("2,500-way redundant or-pattern over (Int, List[Big]) must stay within budget");
        assert!(wit_2500.is_none());

        // 3,500-way `Pat::Or` stays strictly bounded without any `Ty::clone()` of `Big`.
        let or_3500 = Pat::or(vec![zero; 3_500]);
        let arm2_3500 = vec![Pat::ctor(Ctor::Tuple(2), vec![or_3500, Pat::Wildcard])];
        let mut steps_3500 = 0usize;
        let res_3500 = find_witness(&matrix, &arm2_3500, &col_tys, &mut resolve, &mut steps_3500, 0);
        assert!(matches!(res_3500, Ok(None) | Err(())));

        // Union `R | Int` with covering arm 1 `| { a } -> a` before 1,200-way `{ a } | ... | _`:
        // `find_witness_union_col` borrows `R` via `Cow::Borrowed` with zero deep clones.
        let mut rec_fields = BTreeMap::new();
        rec_fields.insert(String::from("a"), Ty::Int);
        rec_fields.insert(String::from("b"), make_huge_ty(huge_elems));
        let rec_ty = Ty::Record(FieldRow::from_fields(rec_fields, None));
        let union_ty = Ty::Union(vec![rec_ty, Ty::Int]);
        let rec_pat_a = Pat::ctor(
            Ctor::Record {
                nominal: None,
                keys: vec![String::from("a")],
                extra_keys: Vec::new(),
            },
            vec![Pat::Wildcard],
        );
        let union_matrix = vec![vec![rec_pat_a.clone()]];
        let mut alts_union = vec![rec_pat_a; 1_200];
        alts_union.push(Pat::Wildcard);
        let union_arm2 = vec![Pat::or(alts_union)];
        let union_cols = [Cow::Borrowed(&union_ty)];
        let mut steps_union = 0usize;
        let wit_union = find_witness(
            &union_matrix,
            &union_arm2,
            &union_cols,
            &mut resolve,
            &mut steps_union,
            0,
        )
        .expect("1,200-way or-pattern over (R | Int) must borrow R without cloning Big");
        assert!(wit_union.is_some());
    }

    #[test]
    fn specialize_matrix_memoizes_shared_arc_large_string_ctor_eq() {
        let mut s_a = String::with_capacity(262_144);
        for _ in 0..262_143 {
            s_a.push('x');
        }
        s_a.push('a');
        let mut s_b = String::with_capacity(262_144);
        for _ in 0..262_143 {
            s_b.push('x');
        }
        s_b.push('b');

        let shared = Pat::ctor(Ctor::String(s_a), Vec::new());
        let matrix: Vec<Vec<Pat>> = (0..5_000).map(|_| vec![shared.clone()]).collect();
        let target = Ctor::String(s_b);
        let mut steps = 0usize;
        let out = specialize_matrix(&matrix, &target, &mut steps)
            .expect("memoized shared 256 KB string specialization must stay well within budget");
        assert!(out.is_empty());
        // 5,000 rows + 1 cached 256 KB comparison (1 + 262_144 / 64 = 4,097) = 9,097 steps.
        assert_eq!(steps, 5_000 + 1 + (262_144 / 64));
    }

    #[test]
    fn specialize_matrix_memoizes_record_alignment_and_meters_long_strings() {
        let key_64k = make_long_ident(65_536, 'a');
        let key_cost = str_exhaust_cost(&key_64k);
        assert_eq!(key_cost, 1 + 65_536 / 64);

        // 1. `specialize_matrix` memoizes `Ctor::Record` alignment on a shared
        //    `Arc<CtorPat>` with a 64 KiB field name across 5,000 rows.
        let rec_ctor = Ctor::Record {
            nominal: None,
            keys: vec![key_64k.clone()],
            extra_keys: Vec::new(),
        };
        let shared_rec = Pat::ctor(rec_ctor.clone(), vec![Pat::Wildcard]);
        let matrix: Vec<Vec<Pat>> = (0..5_000).map(|_| vec![shared_rec.clone()]).collect();
        let mut spec_steps = 0usize;
        let spec_out = specialize_matrix(&matrix, &rec_ctor, &mut spec_steps)
            .expect("memoized 64 KiB record alignment across 5,000 rows must stay bounded");
        assert_eq!(spec_out.len(), 5_000);
        // 5,000 rows + 1 cache-miss alignment (key_cost + 1 + key_cost) + 5,000 emitted cells.
        assert_eq!(spec_steps, 5_000 + key_cost + 1 + key_cost + 5_000);

        // 2. `flatten_field_row_refs_metered` charges `str_exhaust_cost` per label.
        let mut single_field = BTreeMap::new();
        single_field.insert(key_64k.clone(), Ty::Int);
        let row_one = FieldRow::from_fields(single_field, None);
        let mut row_steps = 0usize;
        let (flat_one, has_tail) = flatten_field_row_refs_metered(&row_one, &mut row_steps)
            .expect("single 64 KiB field row fits budget");
        assert!(!has_tail);
        assert_eq!(flat_one.len(), 1);
        assert_eq!(row_steps, key_cost);

        let mut many_fields = BTreeMap::new();
        for i in 0..60usize {
            many_fields.insert(format!("{}{}", &key_64k[..65_530], i), Ty::Int);
        }
        let row_many = FieldRow::from_fields(many_fields, None);
        let mut row_many_steps = 0usize;
        assert!(flatten_field_row_refs_metered(&row_many, &mut row_many_steps).is_err());

        // 3. `complete_ctors` and `ctor_arg_types` charge `str_exhaust_cost` for long keys/tags.
        let rec_ty = Ty::Record(row_one);
        let mut resolve = |_: &str, _: &[Ty]| None;
        let col_pats = [&shared_rec];
        let mut comp_steps = 0usize;
        let comp = complete_ctors(&rec_ty, &col_pats, &mut resolve, &mut comp_steps)
            .expect("complete_ctors on single 64 KiB key must fit budget")
            .expect("structural record has complete constructor");
        assert_eq!(comp.len(), 1);
        // FieldRow (key_cost) + visit (1) + pat key lookup (key_cost) + field_ty_count (1) + key to_string (key_cost).
        assert_eq!(comp_steps, key_cost * 3 + 2);

        let mut arg_steps = 0usize;
        let args = ctor_arg_types(&rec_ctor, &rec_ty, &mut resolve, &mut arg_steps)
            .expect("ctor_arg_types on single 64 KiB key must fit budget");
        assert!(matches!(args.as_slice(), [Cow::Borrowed(Ty::Int)]));
        // FieldRow (key_cost) + total (1) + lookup (key_cost).
        assert_eq!(arg_steps, key_cost * 2 + 1);

        // 4. `ctor_matches_member` charges `str_exhaust_cost` for long pat_keys, nominal, and label tags.
        let mut info_rec_steps = 0usize;
        let mut rec_info = MemberFilterInfo::new(&rec_ty, &mut info_rec_steps)
            .expect("MemberFilterInfo for 64 KiB record fits budget");
        let mut match_rec_steps = 0usize;
        assert!(
            ctor_matches_member(&rec_ctor, &mut rec_info, true, &mut resolve, &mut match_rec_steps)
                .expect("matching 64 KiB record key fits budget")
        );
        assert_eq!(match_rec_steps, key_cost);

        let nom_name_64k = make_long_ident(65_536, 'N');
        let nom_ty = Ty::Named(nom_name_64k.clone(), Vec::new());
        let mut nom_info = MemberFilterInfo::new(&nom_ty, &mut 0usize)
            .expect("MemberFilterInfo for Named is lazy");
        let nom_ctor = Ctor::Record {
            nominal: Some(make_long_ident(65_536, 'M')),
            keys: vec![key_64k.clone()],
            extra_keys: Vec::new(),
        };
        let mut nom_steps = 0usize;
        assert!(
            !ctor_matches_member(&nom_ctor, &mut nom_info, true, &mut resolve, &mut nom_steps)
                .expect("nominal mismatch charges str_exhaust_cost")
        );
        assert_eq!(nom_steps, key_cost);

        let mut vfields = BTreeMap::new();
        vfields.insert(key_64k.clone(), Ty::Int);
        let var_ty = Ty::Variant(FieldRow::from_fields(vfields, None));
        let mut var_info = MemberFilterInfo::new(&var_ty, &mut 0usize)
            .expect("MemberFilterInfo for 64 KiB variant fits budget");
        let mut label_steps = 0usize;
        assert!(
            ctor_matches_member(
                &Ctor::Label(key_64k.clone()),
                &mut var_info,
                true,
                &mut resolve,
                &mut label_steps,
            )
            .expect("matching 64 KiB variant tag fits budget")
        );
        assert_eq!(label_steps, key_cost);

        // 5. `check_match_with_guards` nullary-scalar fast path charges `str_exhaust_cost`
        //    strictly before `seen_nullary_scalars.contains(ctor)` and fails closed cleanly.
        let src = Source::named("", "r9_fast_scalar.kk");
        let span = Span::point(&src, 0);
        let mut arms: Vec<MatchArm<(), UniqueSymbol>> = Vec::with_capacity(61);
        for i in 0..60usize {
            let lit_str = format!("{}{}", &key_64k[..65_530], i);
            arms.push(MatchArm {
                pattern: Spanned::new(Pattern::Lit(Lit::String(lit_str)), span.clone()),
                guard: None,
                body: (),
            });
        }
        arms.push(MatchArm {
            pattern: Spanned::new(Pattern::Wildcard, span.clone()),
            guard: None,
            body: (),
        });
        let guard_kinds = vec![ArmGuardKind::Normal; arms.len()];
        let mut lookup = EmptyLookup;
        let err = check_match_with_guards(&arms, &guard_kinds, &Ty::String, &span, &mut lookup)
            .expect_err("60 distinct 64 KiB scalar string arms must exceed MAX_EXHAUST_STEPS");
        let err_msg = format!("{}", err);
        assert!(
            err_msg.contains("Match exhaustiveness/redundancy check exceeded complexity limit"),
            "expected complexity limit error, got: {}",
            err_msg
        );
    }

    #[test]
    fn filter_matrix_and_complete_ctors_dedup_shared_record_ctors_without_cloning_unused_fields() {
        let mut fields = BTreeMap::new();
        fields.insert(String::from("a"), Ty::Int);
        fields.insert(String::from("b"), make_huge_ty(MAX_EXHAUST_STEPS + 10_000));
        let rec_ty = Ty::Record(FieldRow::from_fields(fields, None));

        let shared_rec_pat = Pat::ctor(
            Ctor::Record {
                nominal: None,
                keys: vec![String::from("a")],
                extra_keys: Vec::new(),
            },
            vec![Pat::Wildcard],
        );
        let matrix: Vec<Vec<Pat>> = (0..6_000).map(|_| vec![shared_rec_pat.clone()]).collect();
        let mut resolve = |_: &str, _: &[Ty]| None;

        // `filter_matrix_for_member` builds `MemberFilterInfo` once (2 steps for 2 fields)
        // and evaluates `ctor_matches_member` once via `ctor_memo` across all 6,000 rows.
        let mut filter_steps = 0usize;
        let filtered = filter_matrix_for_member(&matrix, &rec_ty, &mut resolve, &mut filter_steps)
            .expect("filter_matrix_for_member must stay bounded without cloning huge unused field");
        assert_eq!(filtered.len(), 6_000);
        // 2 (FieldRow fields) + 1 (unique pat_keys.len()) + 6,000 * 2 (row + kept copy) = 12,003.
        assert_eq!(filter_steps, 2 + 1 + 6_000 * 2);

        // `complete_ctors` walks `&FieldRow` without cloning `b`, deduplicates the
        // shared `Arc<CtorPat>` via `seen_ctor_ptrs`, and borrows `a :: Int`.
        let col_pats: Vec<&Pat> = matrix.iter().map(|r| &r[0]).collect();
        let mut complete_steps = 0usize;
        let ctors = complete_ctors(&rec_ty, &col_pats, &mut resolve, &mut complete_steps)
            .expect("complete_ctors must stay bounded without cloning huge unused field")
            .expect("structural record has a single complete constructor");
        assert_eq!(ctors.len(), 1);
        assert!(matches!(ctors[0].1.as_slice(), [Cow::Borrowed(Ty::Int)]));
        // 2 (FieldRow) + 6,000 (visit) + 1 (unique key lookup) + 1 (field_ty_count) + 1 (key to_string).
        assert_eq!(complete_steps, 2 + 6_000 + 1 + 1 + 1);
    }

    #[test]
    fn plan_wildcard_col_short_circuits_open_type_and_dedups_closed_singleton_string() {
        let mut big = String::with_capacity(262_144);
        for _ in 0..262_144 {
            big.push('z');
        }
        let shared = Pat::ctor(Ctor::String(big.clone()), Vec::new());
        let matrix: Vec<Vec<Pat>> = (0..5_000).map(|_| vec![shared.clone()]).collect();
        let mut resolve = |_: &str, _: &[Ty]| None;

        // Open `Ty::String`: returns `WildcardPlan::Open` immediately after `complete_ctors`
        // without scanning `col_pats` or cloning `big`.
        let mut open_steps = 0usize;
        let open_plan = plan_wildcard_col(&matrix, &Ty::String, &mut resolve, &mut open_steps)
            .expect("open String wildcard plan must succeed immediately");
        assert!(matches!(open_plan, WildcardPlan::Open));
        assert_eq!(open_steps, 5_000);

        // Closed singleton `Ty::Singleton(String(big))`: deduplicates the shared `Arc<CtorPat>`
        // via `seen_ctor_ptrs` and borrows `&Ctor` with zero string clones in `seen_ctors`.
        let singleton_ty = Ty::Singleton(SingletonTy::String(Arc::from(big.as_str())));
        let mut closed_steps = 0usize;
        let closed_plan =
            plan_wildcard_col(&matrix, &singleton_ty, &mut resolve, &mut closed_steps)
                .expect("closed singleton string wildcard plan must stay well within budget");
        assert!(matches!(closed_plan, WildcardPlan::Complete(_)));
        // 5,000 (col_pats) + 4,097 (complete_ctors singleton) + 5,000 (visit) + 4,097 (unique ctor).
        assert_eq!(closed_steps, 5_000 + 4_097 + 5_000 + 4_097);
    }

    #[test]
    fn w12a_ctor_arg_types_guards_tuple_length_mismatch() {
        let mut resolve = |_: &str, _: &[Ty]| None;
        let tuple2 = Ty::Tuple(vec![Ty::Int, Ty::Bool]);

        // Matching arity borrows element types directly.
        let mut steps_ok = 0usize;
        let args_ok = ctor_arg_types(&Ctor::Tuple(2), &tuple2, &mut resolve, &mut steps_ok)
            .expect("matching tuple arity must succeed");
        assert!(matches!(
            args_ok.as_slice(),
            [Cow::Borrowed(Ty::Int), Cow::Borrowed(Ty::Bool)]
        ));

        // Mismatched arity falls back to `n` unit slots instead of misaligning columns.
        let mut steps_mismatch = 0usize;
        let args_mismatch =
            ctor_arg_types(&Ctor::Tuple(3), &tuple2, &mut resolve, &mut steps_mismatch)
                .expect("mismatched tuple arity must fail-safe to n unit entries");
        assert_eq!(args_mismatch.len(), 3);
        assert!(args_mismatch
            .iter()
            .all(|t| matches!(t.as_ref(), Ty::Unit)));
    }

    #[test]
    fn w12a_type_guard_on_single_member_structural_and_nominal_record_scrutinees() {
        struct NominalPtLookup {
            fields: BTreeMap<String, Ty>,
        }
        impl ExhaustLookup for NominalPtLookup {
            fn is_struct_variant_ctor(&self, _: &str) -> bool {
                false
            }
            fn nominal_record_qname(&self, name: &str) -> Option<&str> {
                (name == "Pt").then_some("root.Pt")
            }
            fn resolve_adt_ctors(&mut self, name: &str, _: &[Ty]) -> Option<ExhaustTypeInfo> {
                (name == "root.Pt").then(|| ExhaustTypeInfo::Record(self.fields.clone()))
            }
        }

        let src = Source::named("", "w12a_rec_type_guard.kk");
        let span = Span::point(&src, 0);
        let mut fields = BTreeMap::new();
        fields.insert(String::from("x"), Ty::Bool);
        let structural_rec = Ty::Record(FieldRow::from_fields(fields.clone(), None));
        let nominal_rec = Ty::Named(String::from("root.Pt"), Vec::new());

        let cases: [(&str, Ty); 2] = [("structural", structural_rec), ("nominal", nominal_rec)];
        for (label, scrut_ty) in cases {
            let mut lookup = NominalPtLookup {
                fields: fields.clone(),
            };
            let sym_pat = Spanned::new(Pattern::Symbol(UniqueSymbol(1)), span.clone());
            let wild_pat = Spanned::new(Pattern::Wildcard, span.clone());

            // 1. Matching PureTypeGuard alone covers the single-member record scrutinee.
            let arm_cover = vec![MatchArm {
                pattern: sym_pat.clone(),
                guard: None,
                body: (),
            }];
            let guards_cover = vec![ArmGuardKind::PureTypeGuard(vec![scrut_ty.clone()])];
            check_match_with_guards(&arm_cover, &guards_cover, &scrut_ty, &span, &mut lookup)
                .unwrap_or_else(|e| {
                    panic!(
                        "{}: matching PureTypeGuard must cover record scrutinee: {}",
                        label, e
                    )
                });

            // 2. Trailing wildcard after matching PureTypeGuard is detected as redundant.
            let arms_redundant = vec![
                MatchArm {
                    pattern: sym_pat.clone(),
                    guard: None,
                    body: (),
                },
                MatchArm {
                    pattern: wild_pat.clone(),
                    guard: None,
                    body: (),
                },
            ];
            let guards_redundant = vec![
                ArmGuardKind::PureTypeGuard(vec![scrut_ty.clone()]),
                ArmGuardKind::Normal,
            ];
            let red_err = check_match_with_guards(
                &arms_redundant,
                &guards_redundant,
                &scrut_ty,
                &span,
                &mut lookup,
            )
            .expect_err("trailing wildcard after covering PureTypeGuard must be redundant");
            assert!(
                format!("{}", red_err).contains("Unreachable"),
                "{}: expected unreachable diagnostic, got: {}",
                label,
                red_err
            );

            // 3. Non-matching PureTypeGuard does NOT cover the record and is itself unreachable.
            let guards_mismatch = vec![ArmGuardKind::PureTypeGuard(vec![Ty::Int])];
            let non_exh_err = check_match_with_guards(
                &arm_cover,
                &guards_mismatch,
                &scrut_ty,
                &span,
                &mut lookup,
            )
            .expect_err("non-matching PureTypeGuard must not cover record scrutinee");
            let msg = format!("{}", non_exh_err);
            assert!(
                msg.contains("Unreachable") || msg.contains("Non-exhaustive"),
                "{}: expected unreachable or non-exhaustive diagnostic, got: {}",
                label,
                msg
            );
        }
    }

    #[test]
    fn w12a_single_resolve_adt_ctors_call_in_find_witness_across_record_adt_and_opaque() {
        let mut rec_fields = BTreeMap::new();
        rec_fields.insert(String::from("a"), Ty::Bool);

        // 1. Nominal record resolved at most once when checking a record column.
        let mut rec_calls = 0usize;
        let mut resolve_rec = |name: &str, _: &[Ty]| {
            rec_calls += 1;
            (name == "root.Rec").then(|| ExhaustTypeInfo::Record(rec_fields.clone()))
        };
        let rec_ty = Ty::Named(String::from("root.Rec"), Vec::new());
        let rec_pat = Pat::ctor(
            Ctor::Record {
                nominal: Some(String::from("root.Rec")),
                keys: vec![String::from("a")],
                extra_keys: Vec::new(),
            },
            vec![Pat::ctor(Ctor::Bool(true), Vec::new())],
        );
        let mut steps = 0usize;
        let wit = find_witness(
            &[vec![rec_pat]],
            &[Pat::Wildcard],
            &[Cow::Borrowed(&rec_ty)],
            &mut resolve_rec,
            &mut steps,
            0,
        )
        .expect("find_witness on nominal record must succeed");
        assert!(wit.is_some(), "missing false field must produce a witness");
        assert_eq!(
            rec_calls, 1,
            "nominal record find_witness must call resolve_adt_ctors exactly once, got {}",
            rec_calls
        );

        // 2. Nominal ADT resolved at most once for both constructor and wildcard checks.
        let mut adt_calls = 0usize;
        let mut resolve_adt = |name: &str, _: &[Ty]| {
            adt_calls += 1;
            (name == "root.Flag").then(|| {
                ExhaustTypeInfo::Adt(vec![
                    (String::from("On"), Ty::Unit, true),
                    (String::from("Off"), Ty::Unit, true),
                ])
            })
        };
        let adt_ty = Ty::Named(String::from("root.Flag"), Vec::new());
        let on_pat = Pat::ctor(Ctor::Label(String::from("On")), Vec::new());
        let mut steps_adt = 0usize;
        let wit_adt = find_witness(
            &[vec![on_pat]],
            &[Pat::Wildcard],
            &[Cow::Borrowed(&adt_ty)],
            &mut resolve_adt,
            &mut steps_adt,
            0,
        )
        .expect("find_witness on nominal ADT must succeed");
        assert!(wit_adt.is_some(), "missing Off ctor must produce a witness");
        assert_eq!(
            adt_calls, 1,
            "nominal ADT find_witness must call resolve_adt_ctors exactly once, got {}",
            adt_calls
        );

        // 3. Opaque `Ty::Named` (`None`) resolved at most once.
        let mut opaque_calls = 0usize;
        let mut resolve_opaque = |_: &str, _: &[Ty]| {
            opaque_calls += 1;
            None
        };
        let opaque_ty = Ty::Named(String::from("root.Opaque"), Vec::new());
        let mut steps_op = 0usize;
        let wit_op = find_witness(
            &[vec![Pat::ctor(Ctor::Int(1), Vec::new())]],
            &[Pat::Wildcard],
            &[Cow::Borrowed(&opaque_ty)],
            &mut resolve_opaque,
            &mut steps_op,
            0,
        )
        .expect("find_witness on opaque Ty::Named must succeed");
        assert!(wit_op.is_some());
        assert_eq!(
            opaque_calls, 1,
            "opaque Ty::Named find_witness must call resolve_adt_ctors at most once, got {}",
            opaque_calls
        );
    }

    #[test]
    fn w12a_member_filter_info_walks_field_row_keys_directly() {
        // Construct an open record FieldRow with duplicate/shadowed label `"a"`,
        // distinct label `"b"`, and a huge unused payload type.
        let huge = make_huge_ty(MAX_EXHAUST_STEPS + 5_000);
        let row = FieldRow::Extend {
            label: String::from("a"),
            ty: Box::new(huge.clone()),
            tail: Box::new(FieldRow::Extend {
                label: String::from("b"),
                ty: Box::new(huge.clone()),
                tail: Box::new(FieldRow::Extend {
                    label: String::from("a"),
                    ty: Box::new(huge),
                    tail: Box::new(FieldRow::Var(RowVarId(0))),
                }),
            }),
        };
        let rec_ty = Ty::Record(row.clone());
        let var_ty = Ty::Variant(row);

        let mut rec_steps = 0usize;
        let rec_info = MemberFilterInfo::new(&rec_ty, &mut rec_steps)
            .expect("MemberFilterInfo::new on structural Record must avoid cloning huge field types");
        match rec_info.row_info {
            MemberRowInfo::Record { fields, has_tail } => {
                assert!(has_tail, "row ending in FieldRow::Var must report has_tail=true");
                assert_eq!(fields.len(), 2);
                assert!(fields.contains("a"));
                assert!(fields.contains("b"));
            }
            _ => panic!("expected MemberRowInfo::Record"),
        }
        assert_eq!(
            rec_steps, 3,
            "direct key walk must charge exactly one step per short FieldRow::Extend node"
        );

        let mut var_steps = 0usize;
        let var_info = MemberFilterInfo::new(&var_ty, &mut var_steps)
            .expect("MemberFilterInfo::new on structural Variant must avoid cloning huge field types");
        match var_info.row_info {
            MemberRowInfo::Variant { tags, has_tail } => {
                assert!(has_tail);
                assert_eq!(tags.len(), 2);
                assert!(tags.contains("a"));
                assert!(tags.contains("b"));
            }
            _ => panic!("expected MemberRowInfo::Variant"),
        }
        assert_eq!(var_steps, 3);
    }

    #[test]
    fn wave13b15_format_witness_renders_one_tuple_with_trailing_comma() {
        let mut resolve = |_: &str, _: &[Ty]| None;
        let one_pat = Pat::ctor(Ctor::Tuple(1), vec![Pat::ctor(Ctor::Bool(false), Vec::new())]);
        let one_ty = Ty::Tuple(vec![Ty::Bool]);
        assert_eq!(format_witness(&one_pat, &one_ty, &mut resolve), "(false,)");

        let two_pat = Pat::ctor(
            Ctor::Tuple(2),
            vec![
                Pat::ctor(Ctor::Bool(false), Vec::new()),
                Pat::ctor(Ctor::Bool(true), Vec::new()),
            ],
        );
        let two_ty = Ty::Tuple(vec![Ty::Bool, Ty::Bool]);
        assert_eq!(
            format_witness(&two_pat, &two_ty, &mut resolve),
            "(false, true)"
        );
    }
}
