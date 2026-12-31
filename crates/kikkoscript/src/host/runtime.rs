use core::future::Future;
#[cfg(feature = "std")]
use std::{io, path::Path};

use crate::{
    common::{
        Closure,
        Data,
        effect::Effect as RaisedEffect,
        Inject,
        Module,
        Source,
        Span,
    },
    compat::*,
    kernel::Exit,
    prelude::{
        check_source_with_full_options, compile_module_with_full_options_detailed,
        compile_source_with_full_options,
    },
    vm::{
        fiber::{Fiber, ResumeSignal, Step},
        trace::Trace,
    },
};

use super::{
    replay::{freeze_replay_data, freeze_replay_signal},
    types::{deserialize_as, normalize_exit_code, TraceRedactionPolicy},
    EffectEvent, EffectTrace, Host, HostBytecode, HostError,
};

#[cfg(feature = "std")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum TermSuspendKind {
    ExecInteractive,
    ReadPassword,
    ReadPasswordSecret,
}

#[cfg(feature = "std")]
fn classify_term_suspend_effect(effect: &RaisedEffect) -> Option<TermSuspendKind> {
    use crate::common::effect as eff_ids;
    use crate::common::EffectType as _;

    if effect.id() == eff_ids::EXEC_INTERACTIVE_EFFECT_ID
        && effect.name() == crate::kernel::ExecInteractive::NAME
    {
        Some(TermSuspendKind::ExecInteractive)
    } else if effect.id() == eff_ids::READ_PASSWORD_EFFECT_ID
        && effect.name() == crate::kernel::ReadPassword::NAME
    {
        Some(TermSuspendKind::ReadPassword)
    } else if effect.id() == eff_ids::READ_PASSWORD_SECRET_EFFECT_ID
        && effect.name() == crate::kernel::ReadPasswordSecret::NAME
    {
        Some(TermSuspendKind::ReadPasswordSecret)
    } else {
        None
    }
}

#[cfg(feature = "std")]
fn term_suspend_denied_signal(
    kind: TermSuspendKind,
    err: &crate::host_term::TermError,
) -> ResumeSignal {
    match kind {
        TermSuspendKind::ExecInteractive => ResumeSignal::Value(Data::label(
            "Err",
            Data::label(
                "Proc-Denied",
                Data::string(format!(
                    "cannot run Exec-Interactive while terminal is active: {}",
                    err
                )),
            ),
        )),
        TermSuspendKind::ReadPassword => ResumeSignal::Value(Data::label(
            "Err",
            Data::string(format!(
                "cannot run Read-Password while terminal is active: {}",
                err
            )),
        )),
        TermSuspendKind::ReadPasswordSecret => ResumeSignal::Value(Data::label(
            "Err",
            Data::string(format!(
                "cannot run Read-Password-Secret while terminal is active: {}",
                err
            )),
        )),
    }
}

#[cfg(feature = "std")]
struct ResumeTermOnDrop<'d, 't> {
    driver: Option<&'d mut (dyn crate::host_term::TermDriver + 't)>,
}

#[cfg(feature = "std")]
impl Drop for ResumeTermOnDrop<'_, '_> {
    fn drop(&mut self) {
        if let Some(driver) = self.driver.take() {
            let _ = driver.resume();
        }
    }
}

#[cfg(feature = "std")]
struct ResetHashBudgetOnDrop<'a> {
    state: &'a super::HashBudgetState,
    restore: usize,
}

#[cfg(feature = "std")]
impl Drop for ResetHashBudgetOnDrop<'_> {
    fn drop(&mut self) {
        self.state
            .active_budget_bytes
            .store(self.restore, std::sync::atomic::Ordering::Release);
    }
}

fn data_contains_builtin_std_effect(root: &Data) -> bool {
    use alloc::collections::BTreeSet;
    use crate::common::{
        effect::{CONDITION_EFFECT_ID, WARNING_EFFECT_ID},
        sync::lock_unpoisoned,
        Upvalue,
    };

    const MAX_SCAN_NODES: usize = 1_000_000;
    let mut stack: Vec<Data> = vec![root.clone()];
    let mut visited: BTreeSet<(u8, usize, usize)> = BTreeSet::new();
    let mut seen_lambdas: BTreeSet<usize> = BTreeSet::new();
    let mut seen_upvalues: BTreeSet<u64> = BTreeSet::new();
    let mut seen_rec_groups: BTreeSet<u64> = BTreeSet::new();
    let mut scanned = 0usize;

    while let Some(d) = stack.pop() {
        if let Some(id) = d.value_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        scanned += 1;
        if scanned > MAX_SCAN_NODES {
            return true;
        }
        match d {
            Data::Effect(eff) => {
                let id = eff.0;
                if id.raw() < 100 && id != CONDITION_EFFECT_ID && id != WARNING_EFFECT_ID {
                    return true;
                }
            }
            Data::Lambda(inner) => {
                if seen_lambdas.insert(Arc::as_ptr(&inner) as usize)
                    && inner.contains_builtin_std_effect()
                {
                    return true;
                }
            }
            Data::Closure(c) => {
                if seen_lambdas.insert(Arc::as_ptr(&c.lambda) as usize)
                    && c.lambda.contains_builtin_std_effect()
                {
                    return true;
                }
                for pa in &c.partial_args {
                    stack.push(pa.clone());
                }
                for uv in &c.captures {
                    match uv {
                        Upvalue::Strong(cell) => {
                            if seen_upvalues.insert(cell.id()) {
                                if let Some(val) = uv.load() {
                                    stack.push(val);
                                }
                            }
                        }
                        Upvalue::WeakGroup {
                            group, group_id, ..
                        } => {
                            if seen_rec_groups.insert(*group_id) {
                                if let Some(strong) = group.upgrade() {
                                    let slots = lock_unpoisoned(&strong.slots).clone();
                                    for item in slots.into_iter().flatten() {
                                        stack.push(item);
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    if seen_rec_groups.insert(grp.id()) {
                        let slots = lock_unpoisoned(&grp.slots).clone();
                        for item in slots.into_iter().flatten() {
                            stack.push(item);
                        }
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    stack.push(x.clone());
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    stack.push(x.clone());
                }
            }
            Data::Record(rec) => {
                for (_, v) in rec.iter() {
                    stack.push(v.clone());
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    stack.push(k.clone());
                    stack.push(v.clone());
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    stack.push(x.clone());
                }
            }
            Data::Label(lbl) => stack.push(lbl.1.clone()),
            Data::PartialBuiltin(pb) => {
                for a in pb.args() {
                    stack.push(a.clone());
                }
            }
            Data::HostFn(hf) => {
                for a in hf.captured_args() {
                    stack.push(a.clone());
                }
            }
            _ => {}
        }
    }
    false
}

const MAX_SECRET_SCAN_NODES: usize = 200_000;

struct SecretScanState {
    remaining_budget: usize,
    /// Heap container identities (`Data::value_identity`, all `Arc`-backed and
    /// pinned alive by `root` for the duration of the scrub) proven free of
    /// `SecretBytes` and unredactable handles during a prior `Some(false)` scan.
    clean_nodes: HashSet<(u8, usize, usize)>,
    /// Strong upvalue cell IDs proven free of secrets/handles during a prior
    /// `Some(false)` scan.
    clean_upvalues: HashSet<u64>,
    /// Recursive group IDs proven free of secrets/handles during a prior
    /// `Some(false)` scan.
    clean_rec_groups: HashSet<u64>,
    /// Heap container identities proven to transitively contain a secret or
    /// unredactable handle during a prior `Some(true)` scan.
    dirty_nodes: HashSet<(u8, usize, usize)>,
    /// Strong upvalue cell IDs proven to transitively contain a secret/handle.
    dirty_upvalues: HashSet<u64>,
    /// Recursive group IDs proven to transitively contain a secret/handle.
    dirty_rec_groups: HashSet<u64>,
}

#[derive(Clone, Copy)]
enum ScanOrigin {
    Root,
    Node((u8, usize, usize)),
    Upvalue(u64),
    RecGroup(u64),
}

impl SecretScanState {
    fn new(budget: usize) -> Self {
        Self {
            remaining_budget: budget,
            clean_nodes: HashSet::new(),
            clean_upvalues: HashSet::new(),
            clean_rec_groups: HashSet::new(),
            dirty_nodes: HashSet::new(),
            dirty_upvalues: HashSet::new(),
            dirty_rec_groups: HashSet::new(),
        }
    }

    fn mark_origin_dirty(&mut self, origin: ScanOrigin) {
        match origin {
            ScanOrigin::Root => {}
            ScanOrigin::Node(id) => {
                self.dirty_nodes.insert(id);
            }
            ScanOrigin::Upvalue(id) => {
                self.dirty_upvalues.insert(id);
            }
            ScanOrigin::RecGroup(id) => {
                self.dirty_rec_groups.insert(id);
            }
        }
    }
}

#[inline]
fn is_sensitive_trace_leaf(d: &Data) -> bool {
    matches!(
        d,
        Data::SecretBytes(_)
            | Data::Continuation(_)
            | Data::RestartInvoker(_)
            | Data::Decliner(_)
    )
}

/// Returns `Some(true)` if `root` transitively contains any `Data::SecretBytes`
/// or live continuation/restart/decliner handle, `Some(false)` if none are
/// reachable within `state.remaining_budget`, or `None` if the shared scan
/// budget was exceeded (caller fails closed by redacting).
///
/// Every item pushed onto the traversal stack (including `root`) is debited
/// from `state.remaining_budget` BEFORE cloning or pushing, guaranteeing that
/// total pushes, pops, clones, and drops across the entire `scrub_secret_bytes`
/// call stay strictly bounded by `MAX_SECRET_SCAN_NODES`.
fn data_contains_secret_bytes_with_state(
    root: &Data,
    state: &mut SecretScanState,
) -> Option<bool> {
    use crate::common::{sync::lock_unpoisoned, Upvalue};

    if state.remaining_budget == 0 {
        return None;
    }
    state.remaining_budget -= 1;

    let mut stack: Vec<(ScanOrigin, Data)> = vec![(ScanOrigin::Root, root.clone())];
    let mut local_visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut local_upvalues: HashSet<u64> = HashSet::new();
    let mut local_rec_groups: HashSet<u64> = HashSet::new();

    while let Some((origin, d)) = stack.pop() {
        if is_sensitive_trace_leaf(&d) {
            state.mark_origin_dirty(origin);
            return Some(true);
        }
        if let Some(id) = d.value_identity() {
            if state.dirty_nodes.contains(&id) {
                state.mark_origin_dirty(origin);
                return Some(true);
            }
            if state.clean_nodes.contains(&id) || !local_visited.insert(id) {
                continue;
            }
        }
        match d {
            Data::Tuple(xs) => {
                let child_count = xs.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for x in xs.iter() {
                    stack.push((origin, x.clone()));
                }
            }
            Data::List(xs) => {
                let child_count = xs.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for x in xs.iter() {
                    stack.push((origin, x.clone()));
                }
            }
            Data::Record(rec) => {
                let child_count = rec.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for (_, v) in rec.iter() {
                    stack.push((origin, v.clone()));
                }
            }
            Data::Map(m) => {
                let child_count = m.len().saturating_mul(2);
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for (k, v) in m.iter() {
                    stack.push((origin, k.clone()));
                    stack.push((origin, v.clone()));
                }
            }
            Data::Set(s) => {
                let child_count = s.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for x in s.iter() {
                    stack.push((origin, x.clone()));
                }
            }
            Data::Label(lbl) => {
                if state.remaining_budget == 0 {
                    return None;
                }
                state.remaining_budget -= 1;
                stack.push((origin, lbl.1.clone()));
            }
            Data::PartialBuiltin(pb) => {
                let args = pb.args();
                let child_count = args.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for a in args {
                    stack.push((origin, a.clone()));
                }
            }
            Data::HostFn(hf) => {
                let args = hf.captured_args();
                let child_count = args.len();
                if child_count > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= child_count;
                for a in args {
                    stack.push((origin, a.clone()));
                }
            }
            Data::Closure(c) => {
                let pa_len = c.partial_args.len();
                if pa_len > state.remaining_budget {
                    state.remaining_budget = 0;
                    return None;
                }
                state.remaining_budget -= pa_len;
                for pa in &c.partial_args {
                    if let Some(id) = pa.value_identity() {
                        if state.dirty_nodes.contains(&id) {
                            state.mark_origin_dirty(origin);
                            return Some(true);
                        }
                        stack.push((ScanOrigin::Node(id), pa.clone()));
                    } else {
                        stack.push((origin, pa.clone()));
                    }
                }
                for uv in &c.captures {
                    if state.remaining_budget == 0 {
                        return None;
                    }
                    state.remaining_budget -= 1;
                    match uv {
                        Upvalue::Strong(cell) => {
                            let id = cell.id();
                            if state.dirty_upvalues.contains(&id) {
                                state.mark_origin_dirty(origin);
                                return Some(true);
                            }
                            if !state.clean_upvalues.contains(&id) && local_upvalues.insert(id) {
                                if let Some(val) = uv.load() {
                                    if state.remaining_budget == 0 {
                                        return None;
                                    }
                                    state.remaining_budget -= 1;
                                    stack.push((ScanOrigin::Upvalue(id), val));
                                }
                            }
                        }
                        Upvalue::WeakGroup {
                            group, group_id, ..
                        } => {
                            if state.dirty_rec_groups.contains(group_id) {
                                state.mark_origin_dirty(origin);
                                return Some(true);
                            }
                            if !state.clean_rec_groups.contains(group_id)
                                && local_rec_groups.insert(*group_id)
                            {
                                if let Some(strong) = group.upgrade() {
                                    let slots_guard = lock_unpoisoned(&strong.slots);
                                    let slot_len = slots_guard.len();
                                    if slot_len > state.remaining_budget {
                                        state.remaining_budget = 0;
                                        return None;
                                    }
                                    state.remaining_budget -= slot_len;
                                    let slots = slots_guard.clone();
                                    drop(slots_guard);
                                    for item in slots.into_iter().flatten() {
                                        stack.push((ScanOrigin::RecGroup(*group_id), item));
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    if state.remaining_budget == 0 {
                        return None;
                    }
                    state.remaining_budget -= 1;
                    let id = grp.id();
                    if state.dirty_rec_groups.contains(&id) {
                        state.mark_origin_dirty(origin);
                        return Some(true);
                    }
                    if !state.clean_rec_groups.contains(&id) && local_rec_groups.insert(id) {
                        let slots_guard = lock_unpoisoned(&grp.slots);
                        let slot_len = slots_guard.len();
                        if slot_len > state.remaining_budget {
                            state.remaining_budget = 0;
                            return None;
                        }
                        state.remaining_budget -= slot_len;
                        let slots = slots_guard.clone();
                        drop(slots_guard);
                        for item in slots.into_iter().flatten() {
                            stack.push((ScanOrigin::RecGroup(id), item));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    state.clean_nodes.extend(local_visited);
    state.clean_upvalues.extend(local_upvalues);
    state.clean_rec_groups.extend(local_rec_groups);
    Some(false)
}

/// Verifies that the unmemoized structural tree size (plus proportional leaf
/// comparison cost) of `data` fits within `*remaining_budget`, debiting every
/// structural node without pointer memoization.
///
/// Once every key/element passes this check, no `Data::Ord::cmp` call inside
/// `BTreeMap` or `BTreeSet` can ever blow up exponentially on shared DAGs.
fn verify_unmemoized_node_bound(data: &Data, remaining_budget: &mut usize) -> bool {
    if *remaining_budget == 0 {
        return false;
    }
    *remaining_budget -= 1;
    let mut stack: Vec<&Data> = vec![data];

    while let Some(d) = stack.pop() {
        let extra_leaf_cost = match d {
            Data::String(a) => a.len() / 32,
            Data::Keyword(a) => a.len() / 32,
            Data::Kind(a) => a.len() / 32,
            Data::Bytes(a) => a.len() / 32,
            Data::SecretBytes(a) => a.len() / 32,
            Data::FloatArray(a) => a.len() / 8,
            Data::Regex(a) => (a.source().len() / 32)
                .saturating_add(a.sym_literal().map_or(0, str::len) / 32)
                .saturating_add(a.params().len()),
            Data::Label(lbl) => lbl.0.len() / 32,
            Data::Lambda(l) => (l.code.len() / 32).saturating_add(l.captures.len()),
            Data::Closure(c) => (c.lambda.code.len() / 32)
                .saturating_add(c.lambda.captures.len())
                .saturating_add(c.captures.len()),
            Data::RestartChecker(a) => {
                let mut cost = a.len();
                if cost <= *remaining_budget {
                    for s in a.iter() {
                        cost = cost.saturating_add(s.len() / 32);
                        if cost > *remaining_budget {
                            break;
                        }
                    }
                }
                cost
            }
            Data::Effect(e) => e.1.len() / 32,
            _ => 0,
        };
        if extra_leaf_cost > *remaining_budget {
            *remaining_budget = 0;
            return false;
        }
        *remaining_budget -= extra_leaf_cost;

        match d {
            Data::Tuple(xs) => {
                if xs.len() > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= xs.len();
                for x in xs.iter() {
                    stack.push(x);
                }
            }
            Data::List(xs) => {
                if xs.len() > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= xs.len();
                for x in xs.iter() {
                    stack.push(x);
                }
            }
            Data::Record(rec) => {
                let mut cost = rec.len();
                for (k, _) in rec.iter() {
                    cost = cost.saturating_add(k.len() / 32);
                    if cost > *remaining_budget {
                        *remaining_budget = 0;
                        return false;
                    }
                }
                if cost > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= cost;
                for (_, v) in rec.iter() {
                    stack.push(v);
                }
            }
            Data::Map(m) => {
                let child_count = m.len().saturating_mul(2);
                if child_count > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= child_count;
                for (k, v) in m.iter() {
                    stack.push(k);
                    stack.push(v);
                }
            }
            Data::Set(s) => {
                if s.len() > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= s.len();
                for x in s.iter() {
                    stack.push(x);
                }
            }
            Data::Label(lbl) => {
                if *remaining_budget == 0 {
                    return false;
                }
                *remaining_budget -= 1;
                stack.push(&lbl.1);
            }
            Data::PartialBuiltin(pb) => {
                let args = pb.args();
                if args.len() > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= args.len();
                for a in args {
                    stack.push(a);
                }
            }
            Data::Lambda(l) => {
                if l.constants.len() > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= l.constants.len();
                for c in &l.constants {
                    stack.push(c);
                }
            }
            Data::Closure(c) => {
                let child_count = c.partial_args.len().saturating_add(c.lambda.constants.len());
                if child_count > *remaining_budget {
                    *remaining_budget = 0;
                    return false;
                }
                *remaining_budget -= child_count;
                for pa in &c.partial_args {
                    stack.push(pa);
                }
                for kc in &c.lambda.constants {
                    stack.push(kc);
                }
            }
            _ => {}
        }
    }
    true
}

#[allow(clippy::result_unit_err)]
fn cmp_data_budgeted(
    a: &Data,
    b: &Data,
    remaining_budget: &mut usize,
) -> Result<core::cmp::Ordering, ()> {
    let (ord, work) = a.cmp_bounded_with_work(b, Some(*remaining_budget))?;
    let cost = work.max(1);
    if cost > *remaining_budget {
        *remaining_budget = 0;
        return Err(());
    }
    *remaining_budget -= cost;
    Ok(ord)
}

/// Iterative, stable, fallible bottom-up merge-sort + deduplication backed by
/// [`Data::cmp_bounded_with_work`], debiting comparison work from
/// `*remaining_budget` on every comparison.
#[allow(clippy::result_unit_err)]
fn bounded_stable_sort_dedup<T>(
    items: Vec<T>,
    key: impl Fn(&T) -> &Data,
    keep_last: bool,
    remaining_budget: &mut usize,
) -> Result<Vec<T>, ()> {
    let n = items.len();
    if n <= 1 {
        return Ok(items);
    }
    let mut indices: Vec<usize> = (0..n).collect();
    let mut aux: Vec<usize> = vec![0; n];
    let mut width = 1usize;
    while width < n {
        let mut start = 0usize;
        while start < n {
            let mid = start.saturating_add(width).min(n);
            let end = start.saturating_add(width.saturating_mul(2)).min(n);
            let mut i = start;
            let mut j = mid;
            let mut k = start;
            while i < mid && j < end {
                let ord = cmp_data_budgeted(
                    key(&items[indices[i]]),
                    key(&items[indices[j]]),
                    remaining_budget,
                )?;
                if ord != core::cmp::Ordering::Greater {
                    aux[k] = indices[i];
                    i += 1;
                } else {
                    aux[k] = indices[j];
                    j += 1;
                }
                k += 1;
            }
            while i < mid {
                aux[k] = indices[i];
                i += 1;
                k += 1;
            }
            while j < end {
                aux[k] = indices[j];
                j += 1;
                k += 1;
            }
            start = end;
        }
        core::mem::swap(&mut indices, &mut aux);
        width = match width.checked_mul(2) {
            Some(next) => next,
            None => break,
        };
    }

    let mut deduped: Vec<usize> = Vec::with_capacity(n);
    for idx in indices {
        if let Some(last_idx) = deduped.last_mut() {
            let ord = cmp_data_budgeted(
                key(&items[*last_idx]),
                key(&items[idx]),
                remaining_budget,
            )?;
            if ord == core::cmp::Ordering::Equal {
                if keep_last {
                    *last_idx = idx;
                }
                continue;
            }
        }
        deduped.push(idx);
    }

    let mut slots: Vec<Option<T>> = items.into_iter().map(Some).collect();
    let mut out: Vec<T> = Vec::with_capacity(deduped.len());
    for idx in deduped {
        if let Some(item) = slots[idx].take() {
            out.push(item);
        }
    }
    Ok(out)
}

/// Returns `Some(true)` if `root` transitively contains any `Data::SecretBytes`
/// or live continuation/restart/decliner handle, `Some(false)` if none are
/// reachable within budget, or `None` if the scan budget was exceeded (caller
/// fails closed by redacting).
#[cfg(all(test, feature = "std"))]
fn data_contains_secret_bytes(root: &Data) -> Option<bool> {
    let mut state = SecretScanState::new(MAX_SECRET_SCAN_NODES);
    data_contains_secret_bytes_with_state(root, &mut state)
}

/// Iteratively scrubs any `Data::SecretBytes` or live continuation/restart/
/// decliner handle nested inside `root` (tuples, lists, records, maps, sets,
/// labels, partial builtins, host functions, and closures) without Rust
/// recursion, replacing each sensitive leaf (or secret-bearing closure /
/// curried host function) with `Data::string("<redacted>")` and returning
/// `(scrubbed, did_redact)`.
#[inline(never)]
fn scrub_secret_bytes(root: &Data) -> (Data, bool) {
    let mut scan_state = SecretScanState::new(MAX_SECRET_SCAN_NODES);
    match data_contains_secret_bytes_with_state(root, &mut scan_state) {
        Some(false) => return (root.clone(), false),
        None => return (Data::string("<redacted>"), true),
        Some(true) => {}
    }

    use crate::common::{Builtin, OpaqueTag, RecordData, SharedMap, SharedSet};
    scan_state.remaining_budget = MAX_SECRET_SCAN_NODES;

    enum Frame {
        Visit(Data),
        BuildList {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildTuple {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildRecord {
            id: Option<(u8, usize, usize)>,
            keys: Vec<String>,
            opaque: Option<OpaqueTag>,
        },
        BuildMap {
            id: Option<(u8, usize, usize)>,
            orig: SharedMap,
            len: usize,
        },
        BuildSet {
            id: Option<(u8, usize, usize)>,
            orig: SharedSet,
            len: usize,
        },
        BuildLabel {
            id: Option<(u8, usize, usize)>,
            tag: String,
            opaque: Option<OpaqueTag>,
        },
        BuildPartialBuiltin {
            id: Option<(u8, usize, usize)>,
            builtin: Builtin,
            len: usize,
        },
    }

    let mut work: Vec<Frame> = vec![Frame::Visit(root.clone())];
    let mut results: Vec<(Data, bool)> = Vec::new();
    let mut memo: HashMap<(u8, usize, usize), (Data, bool)> = HashMap::new();

    while let Some(frame) = work.pop() {
        match frame {
            Frame::Visit(d) => {
                if scan_state.remaining_budget == 0 {
                    return (Data::string("<redacted>"), true);
                }
                scan_state.remaining_budget -= 1;
                if is_sensitive_trace_leaf(&d) {
                    results.push((Data::string("<redacted>"), true));
                    continue;
                }
                let id = d.value_identity();
                if let Some(key) = id {
                    if let Some(cached) = memo.get(&key) {
                        results.push(cached.clone());
                        continue;
                    }
                }
                match d {
                    Data::List(xs) => {
                        let len = xs.len();
                        if len > scan_state.remaining_budget
                            || work.len().saturating_add(len.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        work.push(Frame::BuildList { id, len });
                        for x in xs.iter().rev() {
                            work.push(Frame::Visit(x.clone()));
                        }
                    }
                    Data::Tuple(xs) => {
                        let len = xs.len();
                        if len > scan_state.remaining_budget
                            || work.len().saturating_add(len.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        work.push(Frame::BuildTuple { id, len });
                        for x in xs.iter().rev() {
                            work.push(Frame::Visit(x.clone()));
                        }
                    }
                    Data::Record(r) => {
                        let len = r.len();
                        if len > scan_state.remaining_budget
                            || work.len().saturating_add(len.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        let opaque = r.opaque().cloned();
                        let mut keys = Vec::with_capacity(len);
                        let mut vals = Vec::with_capacity(len);
                        for (k, v) in r.iter() {
                            keys.push(k.clone());
                            vals.push(v.clone());
                        }
                        work.push(Frame::BuildRecord { id, keys, opaque });
                        for v in vals.into_iter().rev() {
                            work.push(Frame::Visit(v));
                        }
                    }
                    Data::Map(m) => {
                        let len = m.len();
                        let child_count = len.saturating_mul(2);
                        if child_count > scan_state.remaining_budget
                            || work.len().saturating_add(child_count.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        let entries: Vec<(Data, Data)> =
                            m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                        work.push(Frame::BuildMap { id, orig: m, len });
                        for (k, v) in entries.into_iter().rev() {
                            work.push(Frame::Visit(v));
                            work.push(Frame::Visit(k));
                        }
                    }
                    Data::Set(s) => {
                        let len = s.len();
                        if len > scan_state.remaining_budget
                            || work.len().saturating_add(len.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        let elems: Vec<Data> = s.iter().cloned().collect();
                        work.push(Frame::BuildSet { id, orig: s, len });
                        for x in elems.into_iter().rev() {
                            work.push(Frame::Visit(x));
                        }
                    }
                    Data::Label(l) => {
                        if 1 > scan_state.remaining_budget
                            || work.len().saturating_add(2) > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        let opaque = l.opaque().cloned();
                        let tag = l.0.clone();
                        let inner = l.1.clone();
                        work.push(Frame::BuildLabel { id, tag, opaque });
                        work.push(Frame::Visit(inner));
                    }
                    Data::PartialBuiltin(pb) => {
                        let len = pb.args().len();
                        if len > scan_state.remaining_budget
                            || work.len().saturating_add(len.saturating_add(1))
                                > MAX_SECRET_SCAN_NODES
                        {
                            return (Data::string("<redacted>"), true);
                        }
                        let builtin = pb.builtin();
                        let args = pb.args().to_vec();
                        work.push(Frame::BuildPartialBuiltin { id, builtin, len });
                        for x in args.into_iter().rev() {
                            work.push(Frame::Visit(x));
                        }
                    }
                    Data::HostFn(hf) => {
                        let as_data = Data::HostFn(hf);
                        let (built, changed) = match data_contains_secret_bytes_with_state(
                            &as_data,
                            &mut scan_state,
                        ) {
                            Some(false) => (as_data, false),
                            Some(true) => {
                                if let Some(key) = id {
                                    scan_state.dirty_nodes.insert(key);
                                }
                                (Data::string("<redacted>"), true)
                            }
                            None => return (Data::string("<redacted>"), true),
                        };
                        if let Some(key) = id {
                            memo.insert(key, (built.clone(), changed));
                        }
                        results.push((built, changed));
                    }
                    Data::Closure(c) => {
                        let as_data = Data::Closure(c);
                        let (built, changed) = match data_contains_secret_bytes_with_state(
                            &as_data,
                            &mut scan_state,
                        ) {
                            Some(false) => (as_data, false),
                            Some(true) => (Data::string("<redacted>"), true),
                            None => return (Data::string("<redacted>"), true),
                        };
                        results.push((built, changed));
                    }
                    other => {
                        results.push((other, false));
                    }
                }
            }
            Frame::BuildList { id, len } => {
                let start = results.len() - len;
                let mut changed = false;
                let mut items = Vec::with_capacity(len);
                for (item, item_changed) in results.drain(start..) {
                    changed |= item_changed;
                    items.push(item);
                }
                let built = Data::list(items);
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildTuple { id, len } => {
                let start = results.len() - len;
                let mut changed = false;
                let mut items = Vec::with_capacity(len);
                for (item, item_changed) in results.drain(start..) {
                    changed |= item_changed;
                    items.push(item);
                }
                let built = Data::tuple(items);
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildRecord { id, keys, opaque } => {
                let start = results.len() - keys.len();
                let mut changed = false;
                let mut map = BTreeMap::new();
                for (k, (v, v_changed)) in keys.into_iter().zip(results.drain(start..)) {
                    changed |= v_changed;
                    map.insert(k, v);
                }
                let mut rec = RecordData::from_btree_map(map);
                rec.set_opaque(opaque);
                let built = Data::Record(Arc::new(rec));
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildMap { id, orig, len } => {
                let start = results.len() - len * 2;
                let mut changed = false;
                let mut pairs: Vec<(Data, Data)> = Vec::with_capacity(len);
                {
                    let mut it = results.drain(start..);
                    while let (Some((k, kc)), Some((v, vc))) = (it.next(), it.next()) {
                        changed |= kc | vc;
                        pairs.push((k, v));
                    }
                }
                let built = if !changed {
                    Data::Map(orig)
                } else {
                    for (k, _) in &pairs {
                        if !verify_unmemoized_node_bound(k, &mut scan_state.remaining_budget) {
                            return (Data::string("<redacted>"), true);
                        }
                    }
                    let Ok(sorted_deduped) = bounded_stable_sort_dedup(
                        pairs,
                        |(k, _)| k,
                        true,
                        &mut scan_state.remaining_budget,
                    ) else {
                        return (Data::string("<redacted>"), true);
                    };
                    let mut map = BTreeMap::new();
                    for (k, v) in sorted_deduped {
                        map.insert(k, v);
                    }
                    Data::map(map)
                };
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildSet { id, orig, len } => {
                let start = results.len() - len;
                let mut changed = false;
                let mut elems: Vec<Data> = Vec::with_capacity(len);
                for (x, xc) in results.drain(start..) {
                    changed |= xc;
                    elems.push(x);
                }
                let built = if !changed {
                    Data::Set(orig)
                } else {
                    for x in &elems {
                        if !verify_unmemoized_node_bound(x, &mut scan_state.remaining_budget) {
                            return (Data::string("<redacted>"), true);
                        }
                    }
                    let Ok(sorted_deduped) = bounded_stable_sort_dedup(
                        elems,
                        |x| x,
                        false,
                        &mut scan_state.remaining_budget,
                    ) else {
                        return (Data::string("<redacted>"), true);
                    };
                    Data::set(sorted_deduped.into_iter().collect())
                };
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildLabel { id, tag, opaque } => {
                let (inner, changed) = results.pop().unwrap_or((Data::Unit, true));
                let built = match opaque {
                    Some(op) => Data::label_opaque(tag, inner, op),
                    None => Data::label(tag, inner),
                };
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
            Frame::BuildPartialBuiltin { id, builtin, len } => {
                let start = results.len() - len;
                let mut changed = false;
                let mut args = Vec::with_capacity(len);
                for (a, ac) in results.drain(start..) {
                    changed |= ac;
                    args.push(a);
                }
                let built = Data::partial_builtin(builtin, args);
                if let Some(key) = id {
                    memo.insert(key, (built.clone(), changed));
                }
                results.push((built, changed));
            }
        }
    }

    (
        results
            .pop()
            .map(|(d, _)| d)
            .unwrap_or_else(|| Data::string("<redacted>")),
        true,
    )
}

#[inline(never)]
fn scrub_resume_signal(sig: &ResumeSignal) -> (ResumeSignal, bool) {
    match sig {
        ResumeSignal::Value(d) => {
            let (scrubbed, redacted) = scrub_secret_bytes(d);
            (ResumeSignal::Value(scrubbed), redacted)
        }
        ResumeSignal::InvokeRestart(name, arg) => {
            let (scrubbed, redacted) = scrub_secret_bytes(arg);
            (ResumeSignal::InvokeRestart(name.clone(), scrubbed), redacted)
        }
        ResumeSignal::RaiseCondition(cond) => {
            let (scrubbed, redacted) = scrub_secret_bytes(cond);
            (ResumeSignal::RaiseCondition(scrubbed), redacted)
        }
    }
}

fn should_redact_effect_response(
    id: crate::common::effect::EffectId,
    name: &str,
    policy: TraceRedactionPolicy,
) -> bool {
    use crate::common::effect as eff_ids;

    if id == eff_ids::READ_PASSWORD_EFFECT_ID
        || id == eff_ids::READ_PASSWORD_SECRET_EFFECT_ID
        || matches!(name, "Read-Password" | "Read-Password-Secret")
    {
        return true;
    }
    match policy {
        TraceRedactionPolicy::RedactSensitive => {
            id == eff_ids::READ_ENV_EFFECT_ID
                || id == eff_ids::READ_ALL_ENV_EFFECT_ID
                || id == eff_ids::CSPRNG_BYTES_EFFECT_ID
                || matches!(
                    name,
                    "Read-Env" | "Read-All-Env" | "Read-Environ" | "Csprng-Bytes"
                )
        }
        TraceRedactionPolicy::AllowEnvAndCsprng => false,
    }
}

struct RecordedEffectMeta {
    id: crate::common::effect::EffectId,
    name: String,
    is_condition: bool,
    is_warning: bool,
    payload: Data,
    payload_redacted: bool,
}

#[inline(never)]
fn prepare_recorded_effect_meta(
    effect: &RaisedEffect,
    trace: &mut EffectTrace,
) -> Result<Box<RecordedEffectMeta>, String> {
    let (scrubbed_payload, payload_redacted) = match effect.data() {
        Some(d) => scrub_secret_bytes(d),
        None => (Data::Unit, false),
    };
    let frozen_payload = freeze_replay_data(&scrubbed_payload, &mut trace.frozen_upvalues)?;
    Ok(Box::new(RecordedEffectMeta {
        id: effect.id(),
        name: effect.name().to_string(),
        is_condition: effect.is_condition(),
        is_warning: effect.is_warning(),
        payload: frozen_payload,
        payload_redacted,
    }))
}

#[inline(never)]
#[allow(clippy::boxed_local)] // Keeps `run_fiber_inner` stack frame thin across deep reentrant `Host::call_fn` chains.
fn finish_recorded_effect_event(
    meta: Box<RecordedEffectMeta>,
    sig: &ResumeSignal,
    policy: TraceRedactionPolicy,
    trace: &mut EffectTrace,
) -> Result<(), String> {
    let (frozen_response, response_redacted) =
        if should_redact_effect_response(meta.id, &meta.name, policy) {
            (ResumeSignal::Value(Data::string("<redacted>")), true)
        } else {
            let (scrubbed_sig, scrubbed) = scrub_resume_signal(sig);
            let frozen = freeze_replay_signal(&scrubbed_sig, &mut trace.frozen_upvalues)?;
            (frozen, scrubbed)
        };
    trace.events.push(EffectEvent {
        name: meta.name,
        is_condition: meta.is_condition,
        is_warning: meta.is_warning,
        payload: meta.payload,
        response: frozen_response,
        redacted: meta.payload_redacted || response_redacted,
    });
    Ok(())
}

impl<'a> Host<'a> {
    fn validate_global_names(&self) -> Result<(), HostError> {
        for name in self.globals.keys() {
            if crate::compiler::interface::is_reserved_compiler_ident(name) || name.contains('#') {
                return Err(HostError::Syntax(crate::compiler::Syntax::error_no_note(
                    &format!(
                        "Host global name `{}` uses a compiler-reserved internal prefix",
                        name
                    ),
                )));
            }
        }
        Ok(())
    }

    pub(super) fn build_fiber(&self, closure: Closure, pass_globals: bool) -> Result<Fiber, HostError> {
        self.build_fiber_inner(closure, pass_globals, false)
    }

    pub(super) fn build_fiber_inner(
        &self,
        closure: Closure,
        pass_globals: bool,
        preverified_root: bool,
    ) -> Result<Fiber, HostError> {
        if !preverified_root {
            if let Err(err) = closure.lambda.verify_detailed() {
                return Err(HostError::Runtime(Trace::error(
                    "Bytecode",
                    err.message(),
                    vec![],
                )));
            }
            if !self.compile.use_prelude
                && (closure.lambda.contains_builtin_std_effect()
                    || ((!closure.captures.is_empty()
                        || !closure.partial_args.is_empty()
                        || !closure.rec_groups.is_empty())
                        && data_contains_builtin_std_effect(&Data::Closure(Box::new(
                            closure.clone(),
                        )))))
            {
                return Err(HostError::Runtime(Trace::error(
                    "Security",
                    "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                    vec![],
                )));
            }
        }
        let mut remaining_steps = self.sandbox.step_budget;
        let mut remaining_mem = self.sandbox.memory_budget;
        let mut fiber = if pass_globals {
            if let Some(arg) = self.globals_arg() {
                if !self.compile.use_prelude && data_contains_builtin_std_effect(&arg) {
                    return Err(HostError::Runtime(Trace::error(
                        "Security",
                        "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                        vec![],
                    )));
                }
                // Top-level compiled wrapper evaluates to `Data::Closure(fn)`
                // taking `globals_arg`; run boot under the same sandbox budgets
                // and debit whatever steps/bytes boot consumed from the main
                // fiber so untrusted bytecode cannot amplify budgets 2x.
                let span = closure.lambda.index_span(0);
                let mut boot = Fiber::init(closure).with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = remaining_steps {
                    boot = boot.with_step_budget(budget);
                }
                if let Some(mem_budget) = remaining_mem {
                    boot = boot.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    boot = boot.with_ii_tags(Arc::clone(tags));
                }
                boot = boot.with_grammar_cache(Arc::clone(&self.grammar_cache));
                let wrapper_fn = match boot.eval()? {
                    Data::Closure(c) => *c,
                    Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
                    other => {
                        return Err(HostError::type_mismatch(
                            "Compiled global-wrapper Closure",
                            other,
                        ))
                    }
                };
                if remaining_steps.is_some() {
                    remaining_steps = boot.remaining_step_budget();
                }
                if remaining_mem.is_some() {
                    remaining_mem = boot.remaining_memory_budget();
                }
                Fiber::init_call(wrapper_fn, arg, span)
            } else {
                Fiber::init(closure)
            }
        } else {
            Fiber::init(closure)
        };
        fiber = fiber.with_max_frames(self.sandbox.max_frames);
        if let Some(budget) = remaining_steps {
            fiber = fiber.with_step_budget(budget);
        }
        if let Some(mem_budget) = remaining_mem {
            fiber = fiber.with_memory_budget(mem_budget);
        }
        if let Some(ref tags) = self.ii_tags {
            fiber = fiber.with_ii_tags(Arc::clone(tags));
        }
        fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
        Ok(fiber)
    }

    /// Compiles a single [`Source`] into immutable, shareable [`HostBytecode`]
    /// according to this host's prelude, type-checking, and registered global
    /// bindings (carrying the global-names fingerprint). Cache and execute it
    /// repeatedly via [`Host::run_bytecode`].
    pub fn compile_bytecode(&self, source: Arc<Source>) -> Result<HostBytecode, HostError> {
        Ok(self.compile_bytecode_with_effects(source)?.0)
    }

    /// Single-pass variant of [`Host::compile_bytecode`] that also returns the
    /// residual top-level [`EffectTag`](crate::EffectTag) set inferred during
    /// static type-checking (empty when `typecheck` is disabled).
    pub fn compile_bytecode_with_effects(
        &self,
        source: Arc<Source>,
    ) -> Result<(HostBytecode, BTreeSet<crate::common::EffectTag>), HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (lambda, inferred) = compile_source_with_full_options(
            Arc::clone(&source),
            self.compile.use_prelude,
            self.compile.allow_macros,
            self.compile.typecheck,
            &names,
            &self.global_tys,
            &self.effect_sigs,
        )?;
        let effects = if let Some(inferred) = inferred {
            self.verify_strict_effects(&inferred, &source)?;
            inferred.effects
        } else {
            BTreeSet::new()
        };
        Ok((HostBytecode::from_verified(lambda, names), effects))
    }

    /// Statically type-checks a [`Source`] against this host's prelude,
    /// registered global types, and strict-effect policy without executing it.
    pub fn check_source(
        &self,
        source: Arc<Source>,
    ) -> Result<crate::common::InferredType, HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (inferred, _) = check_source_with_full_options(
            Arc::clone(&source),
            self.compile.use_prelude,
            self.compile.allow_macros,
            &names,
            &self.global_tys,
            &self.effect_sigs,
        )?;
        self.verify_strict_effects(&inferred, &source)?;
        Ok(inferred)
    }

    /// Statically type-checks an inline KikkoScript snippet against this host's
    /// registered global types and strict-effect policy without executing it.
    pub fn check_str(&self, code: &str) -> Result<crate::common::InferredType, HostError> {
        self.check_source(Source::source(code))
    }

    /// Compiles a single [`Source`] according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_source(&self, source: Arc<Source>) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_bytecode(source)?.lambda))
    }

    /// Compiles a multi-file [`Module`] tree into immutable, shareable
    /// [`HostBytecode`] according to this host's prelude, type-checking, and
    /// registered global bindings.
    pub fn compile_module_bytecode(&self, module: &Module) -> Result<HostBytecode, HostError> {
        Ok(self.compile_module_bytecode_inner(module, None)?.0)
    }

    /// Single-pass variant of [`Host::compile_module_bytecode`] that also
    /// returns the residual top-level [`EffectTag`](crate::EffectTag) set
    /// inferred for the entry module and any linked non-builtin child module
    /// initializers (empty when `typecheck` is disabled).
    pub fn compile_module_bytecode_with_effects(
        &self,
        module: &Module,
    ) -> Result<(HostBytecode, BTreeSet<crate::common::EffectTag>), HostError> {
        self.compile_module_bytecode_inner(module, None)
    }

    /// Like [`Host::compile_module_bytecode`], reusing an incremental
    /// [`ModuleCache`](crate::ModuleCache) across multi-binary or workspace
    /// compilations.
    pub fn compile_module_bytecode_with_cache(
        &self,
        module: &Module,
        cache: &mut crate::ModuleCache,
    ) -> Result<HostBytecode, HostError> {
        Ok(self.compile_module_bytecode_inner(module, Some(cache))?.0)
    }

    /// Like [`Host::compile_module_bytecode_with_cache`], additionally
    /// returning the residual top-level [`EffectTag`](crate::EffectTag) set in
    /// a single typecheck pass.
    pub fn compile_module_bytecode_with_cache_and_effects(
        &self,
        module: &Module,
        cache: &mut crate::ModuleCache,
    ) -> Result<(HostBytecode, BTreeSet<crate::common::EffectTag>), HostError> {
        self.compile_module_bytecode_inner(module, Some(cache))
    }

    /// Single-pass variant of [`Host::compile_module_bytecode`] returning
    /// `(bytecode, inferred_type, has_module_init_mut)` for callers (such as
    /// `kk test`) that inspect static function purity and module-level mutable
    /// initialization without double-compiling.
    pub fn compile_module_bytecode_with_purity(
        &self,
        module: &Module,
    ) -> Result<(HostBytecode, Option<crate::common::InferredType>, bool), HostError> {
        self.compile_module_bytecode_detailed_inner(module, None)
    }

    fn compile_module_bytecode_detailed_inner(
        &self,
        module: &Module,
        cache: Option<&mut crate::ModuleCache>,
    ) -> Result<(HostBytecode, Option<crate::common::InferredType>, bool), HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (lambda, inferred, has_module_init_mut) = compile_module_with_full_options_detailed(
            module,
            self.compile.use_prelude,
            self.compile.allow_macros,
            self.compile.typecheck,
            &names,
            &self.global_tys,
            &self.effect_sigs,
            cache,
        )?;
        if let Some(ref inf) = inferred {
            self.verify_strict_effects(inf, module.source())?;
        }
        Ok((
            HostBytecode::from_verified(lambda, names),
            inferred,
            has_module_init_mut,
        ))
    }

    fn compile_module_bytecode_inner(
        &self,
        module: &Module,
        cache: Option<&mut crate::ModuleCache>,
    ) -> Result<(HostBytecode, BTreeSet<crate::common::EffectTag>), HostError> {
        let (bc, inferred, _) = self.compile_module_bytecode_detailed_inner(module, cache)?;
        let effects = inferred.map(|i| i.effects).unwrap_or_default();
        Ok((bc, effects))
    }

    /// Compiles a multi-file [`Module`] tree according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_module(&self, module: &Module) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_module_bytecode(module)?.lambda))
    }

    pub(super) fn validate_bytecode(&self, bytecode: HostBytecode) -> Result<Closure, HostError> {
        let actual = self.global_names();
        if bytecode.expected_globals != actual {
            return Err(HostError::global_mismatch(
                bytecode.expected_globals,
                actual,
            ));
        }
        if !self.compile.use_prelude && bytecode.has_builtin_std_effect {
            return Err(HostError::Runtime(Trace::error(
                "Security",
                "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                vec![],
            )));
        }
        Ok(Closure::wrap(bytecode.lambda))
    }

    /// Executes pre-compiled immutable [`HostBytecode`] directly inside a fresh
    /// sandboxed [`Fiber`], verifying the host's registered global bindings
    /// match the globals the bytecode was compiled against.
    pub fn run_bytecode(&mut self, bytecode: HostBytecode) -> Result<Data, HostError> {
        let closure = self.validate_bytecode(bytecode)?;
        let fiber = self.build_fiber_inner(closure, true, true)?;
        self.run_fiber_inner(fiber, None)
    }

    /// Executes pre-compiled immutable [`HostBytecode`] while recording every
    /// yielded effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`], enforcing the same global-binding fingerprint and
    /// prelude security checks as [`Host::run_bytecode`].
    pub fn run_bytecode_recorded(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<(Data, EffectTrace), HostError> {
        let closure = self.validate_bytecode(bytecode)?;
        let mut trace = EffectTrace::default();
        let fiber = self.build_fiber_inner(closure, true, true)?;
        let val = self.run_fiber_inner(fiber, Some(&mut trace))?;
        Ok((val, trace))
    }

    /// Typed convenience wrapper over [`Host::run_bytecode_recorded`] that
    /// deserializes the result into `T: Inject`.
    pub fn run_bytecode_recorded_as<T: Inject>(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<(T, EffectTrace), HostError> {
        let (data, trace) = self.run_bytecode_recorded(bytecode)?;
        Ok((deserialize_as::<T>(data)?, trace))
    }

    /// Executes a pre-compiled [`Closure`] inside a fresh [`Fiber`] configured
    /// with this host's guardrails and registered handlers.
    pub fn run_closure(&mut self, closure: Closure) -> Result<Data, HostError> {
        let fiber = self.build_fiber(closure, true)?;
        self.run_fiber_inner(fiber, None)
    }

    /// Executes a pre-compiled [`Closure`] while recording every yielded
    /// effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`] for deterministic offline replay.
    pub fn run_closure_recorded(
        &mut self,
        closure: Closure,
    ) -> Result<(Data, EffectTrace), HostError> {
        let mut trace = EffectTrace::default();
        let fiber = self.build_fiber(closure, true)?;
        let val = self.run_fiber_inner(fiber, Some(&mut trace))?;
        Ok((val, trace))
    }

    pub(super) fn build_call_fiber(
        &self,
        func: &Data,
        arg: Data,
    ) -> Result<Result<Fiber, Data>, HostError> {
        if !self.compile.use_prelude
            && (data_contains_builtin_std_effect(func) || data_contains_builtin_std_effect(&arg))
        {
            return Err(HostError::Runtime(Trace::error(
                "Security",
                "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                vec![],
            )));
        }
        match func {
            Data::Closure(c) => {
                if let Err(err) = c
                    .lambda
                    .verify_closure_detailed(c.captures.len(), c.partial_args.len())
                {
                    return Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    )));
                }
                let span = c.lambda.index_span(0);
                let mut fiber = Fiber::init_call((**c).clone(), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
            }
            Data::Lambda(l) if l.captures.is_empty() => {
                if let Err(err) = l.verify_callable_detailed(0) {
                    return Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    )));
                }
                let span = l.index_span(0);
                let mut fiber = Fiber::init_call(Closure::wrap(Arc::clone(l)), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
            }
            Data::Builtin(_)
            | Data::PartialBuiltin(_)
            | Data::Keyword(_)
            | Data::Set(_)
            | Data::HostFn(_) => {
                let span = Span::point(&Source::source("<host>"), 0);
                let mut fiber = Fiber::init_call_value(func.clone(), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
            }
            Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {
                if self.sandbox.step_budget == Some(0) {
                    return Err(HostError::Runtime(Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget",
                        vec![],
                    )));
                }
                if let Some(limit) = self.sandbox.memory_budget {
                    let cost = core::mem::size_of::<(String, Data)>().saturating_add(lbl.0.len());
                    if cost > limit {
                        return Err(HostError::Runtime(Trace::error(
                            "Resource",
                            "Memory budget exceeded constructing label",
                            vec![],
                        )));
                    }
                }
                let built = match lbl.opaque().cloned() {
                    Some(tag) => Data::label_opaque(lbl.0.clone(), arg, tag),
                    None => Data::label(lbl.0.clone(), arg),
                };
                Ok(Err(built))
            }
            other => Err(HostError::type_mismatch(
                "Function (Closure, HostFn, Builtin, or bare Label)",
                other.clone(),
            )),
        }
    }

    pub(super) fn lookup_method(exports: &Data, method_name: &str) -> Result<Data, HostError> {
        match exports {
            Data::Record(rec) => rec.get(method_name).cloned().ok_or_else(|| {
                HostError::Runtime(Trace::error(
                    "Field",
                    &format!("Exported record has no function `{}`", method_name),
                    vec![],
                ))
            }),
            other => Err(HostError::type_mismatch(
                "Record (module exports)",
                other.clone(),
            )),
        }
    }

    /// Invokes a KikkoScript function value (`Closure`, `HostFn`, `Builtin`, or
    /// bare `Label`) previously returned by a script with `arg`, reusing
    /// all host effects, condition hooks, and sandbox guardrails without
    /// recompiling the script.
    pub fn call_fn(&mut self, func: &Data, arg: Data) -> Result<Data, HostError> {
        match self.build_call_fiber(func, arg)? {
            Ok(fiber) => self.run_fiber_inner(fiber, None),
            Err(immediate) => Ok(immediate),
        }
    }

    /// Typed convenience wrapper over [`Host::call_fn`] that serializes `arg`
    /// and deserializes the return value into `R: Inject`.
    pub fn call_fn_as<A: Inject, R: Inject>(
        &mut self,
        func: &Data,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_fn(func, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }

    /// Invokes a KikkoScript function value while recording every yielded
    /// effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`] for deterministic offline replay via [`Host::replay_call_fn`].
    ///
    /// Note: if `func` captures mutable `mut` state that changes during live
    /// execution, replay against a pre-call module snapshot or fresh instance so
    /// replay starts from the same initial state.
    pub fn call_fn_recorded(
        &mut self,
        func: &Data,
        arg: Data,
    ) -> Result<(Data, EffectTrace), HostError> {
        let mut trace = EffectTrace::default();
        let val = match self.build_call_fiber(func, arg)? {
            Ok(fiber) => self.run_fiber_inner(fiber, Some(&mut trace))?,
            Err(immediate) => immediate,
        };
        Ok((val, trace))
    }

    /// Typed convenience wrapper over [`Host::call_fn_recorded`].
    pub fn call_fn_recorded_as<A: Inject, R: Inject>(
        &mut self,
        func: &Data,
        arg: A,
    ) -> Result<(R, EffectTrace), HostError> {
        let (data, trace) = self.call_fn_recorded(func, A::serialize(arg))?;
        Ok((deserialize_as::<R>(data)?, trace))
    }

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it with `arg`.
    pub fn call_method(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<Data, HostError> {
        let func = Self::lookup_method(exports, method_name)?;
        self.call_fn(&func, arg)
    }

    /// Typed convenience wrapper over [`Host::call_method`].
    pub fn call_method_as<A: Inject, R: Inject>(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_method(exports, method_name, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it while recording an [`EffectTrace`].
    pub fn call_method_recorded(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<(Data, EffectTrace), HostError> {
        let func = Self::lookup_method(exports, method_name)?;
        self.call_fn_recorded(&func, arg)
    }

    /// Typed convenience wrapper over [`Host::call_method_recorded`].
    pub fn call_method_recorded_as<A: Inject, R: Inject>(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: A,
    ) -> Result<(R, EffectTrace), HostError> {
        let (data, trace) = self.call_method_recorded(exports, method_name, A::serialize(arg))?;
        Ok((deserialize_as::<R>(data)?, trace))
    }


    #[inline(never)]
    fn dispatch_sync_effect(
        &mut self,
        effect: &mut RaisedEffect,
        auto_resume_warnings: bool,
    ) -> Option<Result<ResumeSignal, String>> {
        if effect.is_warning() {
            if let Some(handler) = self.handlers.warning.as_mut() {
                Some(handler(effect))
            } else if auto_resume_warnings {
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        } else if effect.is_condition() {
            for handler in self.handlers.conditions.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        } else {
            #[cfg(feature = "std")]
            if let Some(kind) = classify_term_suspend_effect(effect) {
                if !(kind == TermSuspendKind::ExecInteractive && self.caps.forbid_exec_interactive)
                    && (self.handlers.named.contains_key(effect.name())
                        || !self.handlers.fallback.is_empty())
                {
                    if let Some(driver) = self
                        .streams
                        .as_mut()
                        .and_then(|s| s.term_driver.as_mut())
                        .filter(|d| d.is_active())
                    {
                        if let Err(err) = driver.suspend() {
                            let _ = driver.resume();
                            return Some(Ok(term_suspend_denied_signal(kind, &err)));
                        }
                        let mut guard = ResumeTermOnDrop {
                            driver: Some(driver.as_mut()),
                        };
                        let mut res = self
                            .handlers
                            .named
                            .get_mut(effect.name())
                            .and_then(|handler| handler(effect));
                        if res.is_none() {
                            for handler in self.handlers.fallback.iter_mut() {
                                if let Some(fallback_res) = handler(effect) {
                                    res = Some(fallback_res);
                                    break;
                                }
                            }
                        }
                        let resume_res = guard.driver.take().unwrap().resume();
                        drop(guard);
                        if let Err(resume_err) = resume_res {
                            return Some(match res {
                                Some(Err(handler_err)) => Err(format!(
                                    "{}; also failed to resume terminal after {}: {}",
                                    handler_err,
                                    effect.name(),
                                    resume_err
                                )),
                                _ => Err(format!(
                                    "Failed to resume terminal after {}: {}",
                                    effect.name(),
                                    resume_err
                                )),
                            });
                        }
                        return res;
                    }
                }
            }
            if let Some(handler) = self.handlers.named.get_mut(effect.name()) {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            #[cfg(feature = "std")]
            if let Some(res) = self.dispatch_builtin_stream_and_term(effect) {
                return Some(res);
            }
            for handler in self.handlers.fallback.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        }
    }

    #[inline(never)]
    fn dispatch_sync_effect_with_budgets(
        &mut self,
        fiber: &mut Fiber,
        effect: &mut RaisedEffect,
        auto_resume_warnings: bool,
    ) -> (Option<Result<ResumeSignal, String>>, Option<&'static str>) {
        #[cfg(not(feature = "std"))]
        let _ = fiber;
        #[cfg(feature = "std")]
        let is_par_map = effect.id() == crate::common::effect::PAR_MAP_EFFECT_ID;
        #[cfg(feature = "std")]
        if is_par_map {
            let mut p = self
                .par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            p.active_step_budget = Some(fiber.remaining_step_budget());
            p.active_memory_budget = Some(fiber.remaining_memory_budget());
            p.consumed_steps = 0;
            p.consumed_bytes = 0;
            p.failure_kind = None;
        }

        #[cfg(feature = "std")]
        let is_dir_sha256 = effect.id() == crate::common::effect::DIR_SHA256_HEX_EFFECT_ID
            || effect.id() == crate::common::effect::DIR_SHA256_BYTES_EFFECT_ID;
        #[cfg(feature = "std")]
        let hash_budget_arc = if is_dir_sha256 {
            Some(Arc::clone(&self.hash_budget))
        } else {
            None
        };
        #[cfg(feature = "std")]
        const DIR_SHA256_BYTES_PER_STEP: usize = 4096;
        #[cfg(feature = "std")]
        let hash_budget_guard = hash_budget_arc.as_ref().map(|hb| {
            hb.last_bytes
                .store(0, std::sync::atomic::Ordering::Release);
            let cap = fiber
                .remaining_step_budget()
                .map_or(usize::MAX, |rem_steps| {
                    rem_steps.saturating_mul(DIR_SHA256_BYTES_PER_STEP)
                });
            let prev = hb
                .active_budget_bytes
                .swap(cap, std::sync::atomic::Ordering::AcqRel);
            ResetHashBudgetOnDrop {
                state: hb,
                restore: prev,
            }
        });

        let outcome = self.dispatch_sync_effect(effect, auto_resume_warnings);

        #[cfg(feature = "std")]
        drop(hash_budget_guard);

        #[cfg(feature = "std")]
        if let Some(ref hb) = hash_budget_arc {
            let hashed = hb
                .last_bytes
                .swap(0, std::sync::atomic::Ordering::AcqRel);
            if hashed > 0 {
                let steps = usize::try_from(hashed.div_ceil(DIR_SHA256_BYTES_PER_STEP as u64))
                    .unwrap_or(usize::MAX)
                    .max(1);
                fiber.debit_parent_budgets(steps, 0);
            }
        }

        #[cfg(feature = "std")]
        let par_failure_kind: Option<&'static str> = if is_par_map {
            let (used_steps, used_bytes, kind) = {
                let mut p = self
                    .par_policy
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                p.active_step_budget = None;
                p.active_memory_budget = None;
                let s = core::mem::take(&mut p.consumed_steps);
                let b = core::mem::take(&mut p.consumed_bytes);
                let k = p.failure_kind.take();
                (s, b, k)
            };
            fiber.debit_parent_budgets(used_steps, used_bytes);
            kind
        } else {
            None
        };
        #[cfg(not(feature = "std"))]
        let par_failure_kind: Option<&'static str> = None;

        (outcome, par_failure_kind)
    }

    #[inline(never)]
    fn run_fiber_inner(
        &mut self,
        mut fiber: Fiber,
        mut record: Option<&mut EffectTrace>,
    ) -> Result<Data, HostError> {
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    let meta = if let Some(trace) = record.as_deref_mut() {
                        match prepare_recorded_effect_meta(&effect, trace) {
                            Ok(m) => Some(m),
                            Err(msg) => {
                                let spans = vec![fiber
                                    .closure
                                    .lambda
                                    .index_span(fiber.ip.saturating_sub(1))];
                                let t = Trace::error("Resource", &msg, spans);
                                step = fiber.abort_with_defers(t)?;
                                continue;
                            }
                        }
                    } else {
                        None
                    };

                    let (outcome, par_failure_kind) =
                        self.dispatch_sync_effect_with_budgets(&mut fiber, &mut effect, true);

                    if outcome.is_none()
                        && self.caps.exit
                        && effect.id() == crate::common::effect::EXIT_EFFECT_ID
                    {
                        if let Some(Exit(raw_code)) =
                            effect.matches_builtin::<Exit>(crate::common::effect::EXIT_EFFECT_ID)
                        {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                spans,
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }

                    if let (Some(trace), Some(meta), Some(Ok(sig))) =
                        (record.as_deref_mut(), meta, outcome.as_ref())
                    {
                        if let Err(msg) =
                            finish_recorded_effect_event(meta, sig, self.trace_redaction, trace)
                        {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let t = Trace::error("Resource", &msg, spans);
                            step = fiber.abort_with_defers(t)?;
                            continue;
                        }
                    }

                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let trace = Trace::error(kind, &msg, spans);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let spans = vec![fiber
                                    .closure
                                    .lambda
                                    .index_span(fiber.ip.saturating_sub(1))];
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let trace = Trace::error(kind, &effect.format_unhandled(), spans);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Runtime-agnostic async driver: steps a pre-compiled [`Closure`] using
    /// synchronous handlers first and delegating any remaining effects to
    /// `async_handler` (`std::future::Future`, works on Tokio, async-std, smol,
    /// or any custom executor with zero runtime crate dependencies).
    pub async fn run_closure_async<F, Fut>(
        &mut self,
        closure: Closure,
        mut async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let mut fiber = self.build_fiber(closure, true)?;
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    let (sync_outcome, par_failure_kind) =
                        self.dispatch_sync_effect_with_budgets(&mut fiber, &mut effect, false);

                    let outcome = match sync_outcome {
                        Some(res) => Some(res),
                        None => {
                            #[cfg(feature = "std")]
                            if let Some(kind) = classify_term_suspend_effect(&effect) {
                                if !(kind == TermSuspendKind::ExecInteractive
                                    && self.caps.forbid_exec_interactive)
                                {
                                    if let Some(driver) = self
                                        .streams
                                        .as_mut()
                                        .and_then(|s| s.term_driver.as_mut())
                                        .filter(|d| d.is_active())
                                    {
                                        if let Err(err) = driver.suspend() {
                                            let _ = driver.resume();
                                            Some(Ok(term_suspend_denied_signal(kind, &err)))
                                        } else {
                                            let mut guard = ResumeTermOnDrop {
                                                driver: Some(driver.as_mut()),
                                            };
                                            let res = async_handler(effect.clone()).await;
                                            let resume_res = guard.driver.take().unwrap().resume();
                                            drop(guard);
                                            if let Err(resume_err) = resume_res {
                                                Some(match res {
                                                    Some(Err(handler_err)) => Err(format!(
                                                        "{}; also failed to resume terminal after {}: {}",
                                                        handler_err,
                                                        effect.name(),
                                                        resume_err
                                                    )),
                                                    _ => Err(format!(
                                                        "Failed to resume terminal after {}: {}",
                                                        effect.name(),
                                                        resume_err
                                                    )),
                                                })
                                            } else {
                                                res
                                            }
                                        }
                                    } else {
                                        async_handler(effect.clone()).await
                                    }
                                } else {
                                    async_handler(effect.clone()).await
                                }
                            } else {
                                async_handler(effect.clone()).await
                            }
                            #[cfg(not(feature = "std"))]
                            {
                                async_handler(effect.clone()).await
                            }
                        }
                    };
                    if outcome.is_none()
                        && self.caps.exit
                        && effect.id() == crate::common::effect::EXIT_EFFECT_ID
                    {
                        if let Some(Exit(raw_code)) =
                            effect.matches_builtin::<Exit>(crate::common::effect::EXIT_EFFECT_ID)
                        {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                vec![span],
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }
                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(kind, &msg, vec![span]);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let span =
                                    fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                                let trace =
                                    Trace::error(kind, &effect.format_unhandled(), vec![span]);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Compiles and asynchronously evaluates a [`Source`] on any Rust async
    /// runtime.
    pub async fn eval_source_async<F, Fut>(
        &mut self,
        source: Arc<Source>,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let closure = self.compile_source(source)?;
        self.run_closure_async(closure, async_handler).await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet.
    pub async fn eval_str_async<F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        self.eval_source_async(Source::source(code), async_handler)
            .await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet,
    /// deserializing its result into `T: Inject`.
    pub async fn eval_str_async_as<T, F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<T, HostError>
    where
        T: Inject,
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let data = self.eval_str_async(code, async_handler).await?;
        deserialize_as::<T>(data)
    }


    /// Compiles and executes a [`Source`], returning raw KikkoScript [`Data`].
    pub fn eval_source(&mut self, source: Arc<Source>) -> Result<Data, HostError> {
        let closure = self.compile_source(source)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a [`Source`], deserializing the return value into
    /// a typed Rust value `T: Inject`.
    pub fn eval_source_as<T: Inject>(&mut self, source: Arc<Source>) -> Result<T, HostError> {
        let data = self.eval_source(source)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an inline KikkoScript snippet.
    pub fn eval_str(&mut self, code: &str) -> Result<Data, HostError> {
        self.eval_source(Source::source(code))
    }

    /// Compiles and executes an inline KikkoScript snippet, deserializing its
    /// return value into `T: Inject`.
    pub fn eval_str_as<T: Inject>(&mut self, code: &str) -> Result<T, HostError> {
        let data = self.eval_str(code)?;
        deserialize_as::<T>(data)
    }

    /// Extracts and compiles a [`CompiledGrammar`](crate::CompiledGrammar) from
    /// an evaluated KikkoScript grammar [`Data::Record`] (e.g., returned by a
    /// `grammar Name do ... end` definition or `.kkb` grammar module).
    pub fn extract_grammar(val: &Data) -> Result<crate::common::CompiledGrammar, HostError> {
        crate::common::CompiledGrammar::from_data(val).map_err(|err| match err {
            crate::common::RegexRuntimeError::InvalidGrammar(_) => {
                HostError::type_mismatch("Grammar", val.clone())
            }
            other => HostError::Runtime(Trace::error("Grammar", &other.to_string(), vec![])),
        })
    }

    /// Compiles and evaluates an inline `.kk` grammar source snippet under this
    /// host's sandbox, returning a pre-indexed, `Send + Sync` [`CompiledGrammar`](crate::CompiledGrammar)
    /// ready for zero-VM direct highlighting or parsing.
    pub fn eval_grammar_str(
        &mut self,
        code: &str,
    ) -> Result<crate::common::CompiledGrammar, HostError> {
        let data = self.eval_str(code)?;
        Self::extract_grammar(&data)
    }

    /// Runs precompiled `.kkb` v2 [`HostBytecode`] (for example loaded via
    /// [`HostBytecode::from_bytes_untrusted`]) and compiles the returned grammar
    /// record into a pre-indexed [`CompiledGrammar`](crate::CompiledGrammar).
    pub fn eval_grammar_bytecode(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<crate::common::CompiledGrammar, HostError> {
        let data = self.run_bytecode(bytecode)?;
        Self::extract_grammar(&data)
    }

    /// Loads, compiles, and executes a single `.kk` file from disk.
    #[cfg(feature = "std")]
    pub fn eval_file(&mut self, path: impl AsRef<Path>) -> Result<Data, HostError> {
        let source = Source::path(path.as_ref())?;
        self.eval_source(source)
    }

    /// Loads, compiles, and executes a single `.kk` file, deserializing its
    /// return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_file_as<T: Inject>(&mut self, path: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_file(path)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an in-memory or disk-loaded multi-file [`Module`].
    pub fn eval_module(&mut self, module: &Module) -> Result<Data, HostError> {
        let closure = self.compile_module(module)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a multi-file [`Module`], deserializing its return
    /// value into `T: Inject`.
    pub fn eval_module_as<T: Inject>(&mut self, module: &Module) -> Result<T, HostError> {
        let data = self.eval_module(module)?;
        deserialize_as::<T>(data)
    }

    /// Loads a `.kk` module directory (`main.kk` + sibling `.kk` files),
    /// compiles it, and executes it under this host's sandbox.
    #[cfg(feature = "std")]
    pub fn eval_module_dir(&mut self, dir: impl AsRef<Path>) -> Result<Data, HostError> {
        let module = Module::new_from_dir(dir.as_ref())
            .map_err(|msg| HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, msg)))?;
        self.eval_module(&module)
    }

    /// Loads, compiles, and executes a `.kk` module directory, deserializing
    /// its return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_module_dir_as<T: Inject>(&mut self, dir: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_module_dir(dir)?;
        deserialize_as::<T>(data)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::host_term::{MockTermDriver, TermDriver, TermError, TermEvent};
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Mutex,
    };

    struct SharedMockDriver {
        inner: Arc<Mutex<MockTermDriver>>,
    }

    impl TermDriver for SharedMockDriver {
        fn enter_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_raw()
        }
        fn exit_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_raw()
        }
        fn enter_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_alt()
        }
        fn exit_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_alt()
        }
        fn hide_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().hide_cursor()
        }
        fn show_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().show_cursor()
        }
        fn size(&mut self) -> Result<(i64, i64), TermError> {
            self.inner.lock().unwrap().size()
        }
        fn write(&mut self, data: &str) -> Result<(), TermError> {
            self.inner.lock().unwrap().write(data)
        }
        fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError> {
            self.inner.lock().unwrap().read_event(timeout_ms)
        }
        fn is_raw(&self) -> bool {
            self.inner.lock().unwrap().is_raw()
        }
        fn is_active(&self) -> bool {
            self.inner.lock().unwrap().is_active()
        }
        fn suspend(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().suspend()
        }
        fn resume(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().resume()
        }
    }

    #[test]
    fn wave12d_fallback_effect_handler_suspends_and_resumes_active_term_driver() {
        let shared = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mock_in_fb = Arc::clone(&shared);
        let saw_inactive_in_fb = Arc::new(AtomicBool::new(false));
        let saw_flag = Arc::clone(&saw_inactive_in_fb);

        // Case 1: Only a fallback handler is registered (no named handler for Read-Password).
        let mut host = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared),
        }));
        host.handlers.fallback.push(Box::new(move |eff| {
            if eff.name() == "Read-Password" {
                let active_now = mock_in_fb.lock().unwrap().is_active();
                saw_flag.store(!active_now, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::label(
                    "Ok",
                    Data::label("Some", Data::string("fallback-secret")),
                ))))
            } else {
                None
            }
        }));

        let pw: Option<String> = host
            .eval_str_as(
                r#"
use std.term.{ size }
use std.io.{ read-password }
_ = size ()
_ = Term-Enter-Raw ()
_ = Term-Enter-Alt ()
_ = Term-Hide-Cursor ()
match read-password "PW: " do
    | Ok opt -> opt
    | Err _ -> None
end
"#,
            )
            .expect("fallback handler must handle Read-Password with active TermDriver");
        assert_eq!(pw, Some("fallback-secret".to_string()));
        assert!(
            saw_inactive_in_fb.load(Ordering::SeqCst),
            "TermDriver must be suspended while fallback handler runs"
        );
        {
            let m = shared.lock().unwrap();
            assert_eq!(m.suspend_count(), 1);
            assert_eq!(m.resume_count(), 1);
            assert!(m.raw_mode && m.alt_screen && m.cursor_hidden);
        }

        // Case 2: Named handler returns None and falls through to fallback handler
        // while staying inside the same ResumeTermOnDrop guard (still suspended).
        let shared2 = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mock_in_fb2 = Arc::clone(&shared2);
        let saw_inactive_fallthrough = Arc::new(AtomicBool::new(false));
        let saw_flag2 = Arc::clone(&saw_inactive_fallthrough);
        let mut host2 = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared2),
        }));
        host2.handlers.named.insert("Read-Password", Box::new(|_| None));
        host2.handlers.fallback.push(Box::new(move |eff| {
            if eff.name() == "Read-Password" {
                let active_now = mock_in_fb2.lock().unwrap().is_active();
                saw_flag2.store(!active_now, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::label(
                    "Ok",
                    Data::label("Some", Data::string("fallthrough-secret")),
                ))))
            } else {
                None
            }
        }));

        let pw2: Option<String> = host2
            .eval_str_as(
                r#"
use std.term.{ size }
use std.io.{ read-password }
_ = size ()
_ = Term-Enter-Raw ()
match read-password "PW2: " do
    | Ok opt -> opt
    | Err _ -> None
end
"#,
            )
            .expect("fallthrough to fallback handler must succeed");
        assert_eq!(pw2, Some("fallthrough-secret".to_string()));
        assert!(
            saw_inactive_fallthrough.load(Ordering::SeqCst),
            "TermDriver must remain suspended when falling through from named to fallback handler"
        );
        {
            let m = shared2.lock().unwrap();
            assert_eq!(m.suspend_count(), 1);
            assert_eq!(m.resume_count(), 1);
            assert!(m.raw_mode);
        }

        // Case 3: Neither named nor fallback handler registered: no spurious suspend/resume.
        let shared3 = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mut host3 = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared3),
        }));
        let err = host3
            .eval_str(
                r#"
use std.term.{ size }
use std.io.{ read-password }
_ = size ()
_ = Term-Enter-Raw ()
read-password "PW3: "
"#,
            )
            .expect_err("unhandled Read-Password must fail");
        assert!(err.to_string().contains("Unhandled effect"));
        {
            let m = shared3.lock().unwrap();
            assert_eq!(m.suspend_count(), 0);
            assert_eq!(m.resume_count(), 0);
        }
    }

    #[test]
    fn wave12d_forbid_exec_interactive_with_active_non_suspendable_driver_fails_fatally_without_suspend() {
        use std::sync::atomic::AtomicUsize;

        struct NonSuspendableDriver {
            raw: bool,
            suspend_calls: Arc<AtomicUsize>,
        }

        impl TermDriver for NonSuspendableDriver {
            fn enter_raw(&mut self) -> Result<(), TermError> {
                self.raw = true;
                Ok(())
            }
            fn exit_raw(&mut self) -> Result<(), TermError> {
                self.raw = false;
                Ok(())
            }
            fn enter_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn exit_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn hide_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn show_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn size(&mut self) -> Result<(i64, i64), TermError> {
                Ok((80, 24))
            }
            fn write(&mut self, _data: &str) -> Result<(), TermError> {
                Ok(())
            }
            fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
                Ok(TermEvent::Eof)
            }
            fn is_raw(&self) -> bool {
                self.raw
            }
            fn is_active(&self) -> bool {
                self.raw
            }
            fn suspend(&mut self) -> Result<(), TermError> {
                self.suspend_calls.fetch_add(1, Ordering::SeqCst);
                Err(TermError::new("non-suspendable driver"))
            }
        }

        let suspend_calls = Arc::new(AtomicUsize::new(0));
        let mut host = Host::sandbox(1_000_000)
            .with_term_driver(Box::new(NonSuspendableDriver {
                raw: false,
                suspend_calls: Arc::clone(&suspend_calls),
            }))
            .forbid_exec_interactive_with_message("custom-fatal-interactive-ban");

        let err = host
            .eval_str(
                r#"
use std.term.{ size }
use std.os.{ exec-interactive, default-interactive-proc }
_ = size ()
_ = Term-Enter-Raw ()
exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = ["true"] })
"#,
            )
            .expect_err("forbid_exec_interactive_with_message must fail fatally, not return Proc-Denied");
        assert!(
            err.to_string().contains("custom-fatal-interactive-ban"),
            "expected fatal custom message, got: {}",
            err
        );
        assert_eq!(
            suspend_calls.load(Ordering::SeqCst),
            0,
            "forbidden Exec-Interactive must not invoke driver.suspend()"
        );
    }

    #[test]
    fn wave12d_partial_suspend_failure_rolls_back_via_resume_in_dispatch_sync_effect() {
        use std::sync::atomic::AtomicUsize;

        struct PartialFailState {
            raw: bool,
            alt: bool,
            cursor_hidden: bool,
            partially_torn_down: bool,
            suspend_calls: usize,
            resume_calls: usize,
        }

        struct PartialSuspendFailDriver {
            state: Arc<Mutex<PartialFailState>>,
        }

        impl TermDriver for PartialSuspendFailDriver {
            fn enter_raw(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().raw = true;
                Ok(())
            }
            fn exit_raw(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().raw = false;
                Ok(())
            }
            fn enter_alt(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().alt = true;
                Ok(())
            }
            fn exit_alt(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().alt = false;
                Ok(())
            }
            fn hide_cursor(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().cursor_hidden = true;
                Ok(())
            }
            fn show_cursor(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().cursor_hidden = false;
                Ok(())
            }
            fn size(&mut self) -> Result<(i64, i64), TermError> {
                Ok((80, 24))
            }
            fn write(&mut self, _data: &str) -> Result<(), TermError> {
                Ok(())
            }
            fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
                Ok(TermEvent::Eof)
            }
            fn is_raw(&self) -> bool {
                self.state.lock().unwrap().raw
            }
            fn is_active(&self) -> bool {
                let s = self.state.lock().unwrap();
                s.raw || s.alt || s.cursor_hidden
            }
            fn suspend(&mut self) -> Result<(), TermError> {
                let mut s = self.state.lock().unwrap();
                s.suspend_calls += 1;
                // Simulate tearing down cursor and alt-screen before failing on raw exit.
                s.cursor_hidden = false;
                s.alt = false;
                s.partially_torn_down = true;
                Err(TermError::new("partial suspend failure"))
            }
            fn resume(&mut self) -> Result<(), TermError> {
                let mut s = self.state.lock().unwrap();
                s.resume_calls += 1;
                if s.partially_torn_down {
                    s.alt = true;
                    s.cursor_hidden = true;
                    s.partially_torn_down = false;
                }
                Ok(())
            }
        }

        let state = Arc::new(Mutex::new(PartialFailState {
            raw: false,
            alt: false,
            cursor_hidden: false,
            partially_torn_down: false,
            suspend_calls: 0,
            resume_calls: 0,
        }));
        let handler_calls = Arc::new(AtomicUsize::new(0));
        let handler_calls_clone = Arc::clone(&handler_calls);
        let mut host = Host::sandbox(1_000_000)
            .with_term_driver(Box::new(PartialSuspendFailDriver {
                state: Arc::clone(&state),
            }))
            .with_read_password(move |_| {
                handler_calls_clone.fetch_add(1, Ordering::SeqCst);
                Ok(Some("should-not-run".to_string()))
            });

        let msg: String = host
            .eval_str_as(
                r#"
use std.term.{ size }
use std.io.{ read-password }
_ = size ()
_ = Term-Enter-Raw ()
_ = Term-Enter-Alt ()
_ = Term-Hide-Cursor ()
match read-password "PW: " do
    | Err e -> e
    | Ok _ -> "unexpected-ok"
end
"#,
            )
            .expect("Read-Password should return guest Err when suspend fails");
        assert!(
            msg.contains("partial suspend failure"),
            "unexpected guest error message: {}",
            msg
        );
        assert_eq!(handler_calls.load(Ordering::SeqCst), 0);
        let s = state.lock().unwrap();
        assert_eq!(s.suspend_calls, 1);
        assert_eq!(s.resume_calls, 1, "failed suspend must immediately roll back via resume");
        assert!(s.raw && s.alt && s.cursor_hidden, "rollback resume must restore active modes");
        assert!(!s.partially_torn_down);
    }

    #[test]
    fn secret_scan_and_scrub_precharge_oversized_containers_fail_closed() {
        let huge_list = Data::list(vec![Data::Integer(1); 250_000]);
        assert_eq!(
            data_contains_secret_bytes(&huge_list),
            None,
            "oversized list must fail closed in data_contains_secret_bytes before pushing children"
        );
        let (scrubbed, redacted) = scrub_secret_bytes(&huge_list);
        assert!(redacted);
        assert_eq!(scrubbed, Data::string("<redacted>"));

        // Nested secret inside a moderate list alongside an oversized sibling must also fail closed.
        let mixed = Data::tuple(vec![
            Data::secret_bytes(b"top-secret".to_vec()),
            huge_list,
        ]);
        let (mixed_scrubbed, mixed_redacted) = scrub_secret_bytes(&mixed);
        assert!(mixed_redacted);
        assert_eq!(mixed_scrubbed, Data::string("<redacted>"));
    }

    #[test]
    fn scrub_secret_bytes_avoids_quadratic_dos_on_repeated_closures_and_redacts_continuations() {
        use crate::common::{lambda::Lambda, ContinuationHandle, Upvalue, UpvalueCell};
        use std::time::Instant;

        let dummy_lambda = Arc::new(Lambda::empty());
        let big = Data::list(vec![Data::Integer(1); 190_000]);
        let uv_big = Upvalue::Strong(UpvalueCell::new(Some(big.clone())));
        let f = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![uv_big.clone()],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let clones = Data::list(vec![f; 190_000]);
        // Put SecretBytes second so LIFO initial scan hits it in 2 steps and enters scrub loop.
        let payload = Data::tuple(vec![clones, Data::secret_bytes(b"k".to_vec())]);

        let t0 = Instant::now();
        let (scrubbed, redacted) = scrub_secret_bytes(&payload);
        let elapsed = t0.elapsed();
        assert!(redacted);
        assert_eq!(scrubbed, Data::string("<redacted>"));
        assert!(
            elapsed.as_secs() < 5,
            "scrub_secret_bytes on repeated closures took {:?} (possible O(N^2) regression)",
            elapsed
        );

        // Distinct Closure boxes sharing the same large Upvalue must ALSO stay linear and fail closed.
        let distinct_closures: Vec<Data> = (0..190_000)
            .map(|_| {
                Data::Closure(Box::new(Closure {
                    lambda: Arc::clone(&dummy_lambda),
                    captures: vec![uv_big.clone()],
                    rec_groups: Vec::new(),
                    partial_args: Vec::new(),
                }))
            })
            .collect();
        let payload_distinct = Data::tuple(vec![
            Data::list(distinct_closures),
            Data::secret_bytes(b"k".to_vec()),
        ]);
        let t1 = Instant::now();
        let (scrubbed_d, redacted_d) = scrub_secret_bytes(&payload_distinct);
        assert!(redacted_d);
        assert_eq!(scrubbed_d, Data::string("<redacted>"));
        assert!(
            t1.elapsed().as_secs() < 5,
            "scrub_secret_bytes on distinct closures sharing upvalue took {:?}",
            t1.elapsed()
        );

        // Soundness check: two closures both capturing a secret MUST BOTH be redacted (no poisoned skip),
        // while a clean closure alongside a secret stays intact.
        let uv_sec = Upvalue::Strong(UpvalueCell::new(Some(Data::secret_bytes(
            b"secret-token".to_vec(),
        ))));
        let c_sec_1 = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![uv_sec.clone()],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let c_sec_2 = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![uv_sec],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let c_clean = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![Upvalue::Strong(UpvalueCell::new(Some(Data::Integer(7))))],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let triple = Data::tuple(vec![c_sec_1, c_sec_2, c_clean.clone()]);
        let (scrubbed_t, redacted_t) = scrub_secret_bytes(&triple);
        assert!(redacted_t);
        assert_eq!(
            scrubbed_t,
            Data::tuple(vec![
                Data::string("<redacted>"),
                Data::string("<redacted>"),
                c_clean,
            ])
        );

        // [A-L2] Continuation, RestartInvoker, and Decliner handles (and closures capturing them)
        // must always be redacted so live fiber slots cannot leak into EffectTrace.
        let h_cont = ContinuationHandle::from_vm_box(Box::new(()));
        let h_rest = ContinuationHandle::from_vm_box(Box::new(()));
        let h_decl = ContinuationHandle::from_vm_box(Box::new(()));
        for handle_val in [
            Data::Continuation(h_cont.clone()),
            Data::RestartInvoker(h_rest),
            Data::Decliner(h_decl),
        ] {
            assert_eq!(data_contains_secret_bytes(&handle_val), Some(true));
            let (s, r) = scrub_secret_bytes(&handle_val);
            assert!(r);
            assert_eq!(s, Data::string("<redacted>"));
        }
        let c_cont = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![Upvalue::Strong(UpvalueCell::new(Some(
                Data::Continuation(h_cont),
            )))],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let (sc, rc) = scrub_secret_bytes(&c_cont);
        assert!(rc);
        assert_eq!(sc, Data::string("<redacted>"));
    }

    #[test]
    fn secret_scan_and_scrub_debit_budget_on_memo_hits_against_overlapping_list_slice_dag() {
        use std::time::Instant;

        // [R2-H1] M = 5_000 overlapping slices of a 5_000-element list of shared `[1]`
        // yield ~12.5M child links while having only 5_001 distinct container identities.
        // Every popped item MUST debit `remaining_budget` BEFORE cache/memo short-circuit
        // so neither `data_contains_secret_bytes` nor `scrub_secret_bytes` materializes O(M^2).
        let shared_elem = Data::list(vec![Data::Integer(1)]);
        let Data::List(base) = Data::list(vec![shared_elem; 5_000]) else {
            unreachable!();
        };
        let slices: Vec<Data> = (0..5_000).map(|i| Data::List(base.slice_from(i))).collect();
        let dag = Data::list(slices);

        let t0 = Instant::now();
        assert_eq!(
            data_contains_secret_bytes(&dag),
            None,
            "overlapping ListSlice DAG must exhaust MAX_SECRET_SCAN_NODES and fail closed"
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "data_contains_secret_bytes on overlapping ListSlice DAG took {:?}",
            t0.elapsed()
        );

        // Put SecretBytes second so LIFO initial scan finds it in 2 steps and enters the
        // scrub reconstruction loop; memo hits on `[1]` must still debit budget and fail closed.
        let with_secret = Data::tuple(vec![dag, Data::secret_bytes(b"top-secret".to_vec())]);
        let t1 = Instant::now();
        let (scrubbed, redacted) = scrub_secret_bytes(&with_secret);
        let elapsed = t1.elapsed();
        assert!(redacted);
        assert_eq!(scrubbed, Data::string("<redacted>"));
        assert!(
            elapsed.as_secs() < 5,
            "scrub_secret_bytes on overlapping ListSlice DAG took {:?} (possible O(M^2) regression)",
            elapsed
        );
    }

    #[test]
    fn scrub_secret_bytes_fails_closed_on_exponential_dag_in_set_and_map_keys() {
        use std::time::Instant;

        // [R3-H1] Depth-45 binary-doubling tuple DAGs (`2^45` unmemoized leaves each):
        // initially ordered in O(1) by distinct secret prefixes `s1 < s2`, so inserting
        // `(s1, a_45)` and `(s2, b_45)` into a Set/Map never compares `a_45` vs `b_45`.
        // After scrubbing both secrets to `"<redacted>"`, rebuilding the Set/Map would
        // trigger an exponential `Data::Ord::cmp` hang unless unmemoized node size and
        // bounded comparisons fail closed first.
        let mut a = Data::Integer(0);
        let mut b = Data::Integer(1);
        for _ in 0..45 {
            a = Data::tuple(vec![a.clone(), a]);
            b = Data::tuple(vec![b.clone(), b]);
        }
        let s1 = Data::secret_bytes(b"secret-1".to_vec());
        let s2 = Data::secret_bytes(b"secret-2".to_vec());
        let k1 = Data::tuple(vec![s1, a.clone()]);
        let k2 = Data::tuple(vec![s2, b.clone()]);

        let mut set = BTreeSet::new();
        set.insert(k1.clone());
        set.insert(k2.clone());
        let dag_set = Data::set(set);

        let t0 = Instant::now();
        let (scrubbed_set, redacted_set) = scrub_secret_bytes(&dag_set);
        let elapsed_set = t0.elapsed();
        assert!(redacted_set);
        assert_eq!(scrubbed_set, Data::string("<redacted>"));
        assert!(
            elapsed_set.as_secs() < 5,
            "scrub_secret_bytes on depth-45 DAG Set took {:?}",
            elapsed_set
        );

        let mut map = BTreeMap::new();
        map.insert(k1, Data::Integer(10));
        map.insert(k2, Data::Integer(20));
        let dag_map = Data::map(map);

        let t1 = Instant::now();
        let (scrubbed_map, redacted_map) = scrub_secret_bytes(&dag_map);
        let elapsed_map = t1.elapsed();
        assert!(redacted_map);
        assert_eq!(scrubbed_map, Data::string("<redacted>"));
        assert!(
            elapsed_map.as_secs() < 5,
            "scrub_secret_bytes on depth-45 DAG Map keys took {:?}",
            elapsed_map
        );

        // Unchanged Set/Map alongside a sibling secret keeps original `Data::Set`/`Data::Map`
        // without rebuilding or calling `Ord::cmp`.
        let mut clean_set_inner = BTreeSet::new();
        clean_set_inner.insert(Data::tuple(vec![Data::Integer(1), a]));
        clean_set_inner.insert(Data::tuple(vec![Data::Integer(2), b]));
        let clean_dag_set = Data::set(clean_set_inner);
        let pair = Data::tuple(vec![
            clean_dag_set.clone(),
            Data::secret_bytes(b"sibling".to_vec()),
        ]);
        let t2 = Instant::now();
        let (scrubbed_pair, redacted_pair) = scrub_secret_bytes(&pair);
        assert!(redacted_pair);
        assert_eq!(
            scrubbed_pair,
            Data::tuple(vec![clean_dag_set, Data::string("<redacted>")])
        );
        assert!(
            t2.elapsed().as_secs() < 5,
            "unchanged DAG Set fast-path took {:?}",
            t2.elapsed()
        );

        // Normal Map with two secret keys colliding onto `"<redacted>"` preserves
        // `BTreeMap::insert` last-value-wins semantics and keeps public keys intact.
        let mut normal_map = BTreeMap::new();
        normal_map.insert(Data::secret_bytes(b"a".to_vec()), Data::Integer(1));
        normal_map.insert(Data::secret_bytes(b"b".to_vec()), Data::Integer(2));
        normal_map.insert(Data::string("public"), Data::Integer(3));
        let (scrubbed_normal, redacted_normal) = scrub_secret_bytes(&Data::map(normal_map));
        assert!(redacted_normal);
        let mut expected_normal = BTreeMap::new();
        expected_normal.insert(Data::string("<redacted>"), Data::Integer(2));
        expected_normal.insert(Data::string("public"), Data::Integer(3));
        assert_eq!(scrubbed_normal, Data::map(expected_normal));
    }

    #[test]
    fn scrub_secret_bytes_debits_pushed_children_and_avoids_closure_churn() {
        use crate::common::{lambda::Lambda, Upvalue, UpvalueCell};
        use std::time::Instant;

        // [R3-H2] Panel A attack: `big = [0; 100_000] ++ [secret]`, `c = _ -> big`,
        // `outer = [c; 20_000]`. LIFO pops `secret` immediately after pushing 100k zeros;
        // push-time debiting + proven-dirty upvalue cache must finish in milliseconds.
        let dummy_lambda = Arc::new(Lambda::empty());
        let mut big_vec = vec![Data::Integer(0); 100_000];
        big_vec.push(Data::secret_bytes(b"top-secret".to_vec()));
        let big = Data::list(big_vec);

        let uv_shared = Upvalue::Strong(UpvalueCell::new(Some(big.clone())));
        let closure = Data::Closure(Box::new(Closure {
            lambda: Arc::clone(&dummy_lambda),
            captures: vec![uv_shared],
            rec_groups: Vec::new(),
            partial_args: Vec::new(),
        }));
        let outer = Data::list(vec![closure; 20_000]);

        let t0 = Instant::now();
        let (scrubbed, redacted) = scrub_secret_bytes(&outer);
        let elapsed = t0.elapsed();
        assert!(redacted);
        assert_eq!(
            scrubbed,
            Data::list(vec![Data::string("<redacted>"); 20_000])
        );
        assert!(
            elapsed.as_secs() < 5,
            "scrub_secret_bytes on repeated dirty closure took {:?} (possible O(N^2) regression)",
            elapsed
        );

        // Distinct UpvalueCells sharing the same `big` list must ALSO debit pushed children
        // immediately and fail closed in milliseconds rather than cloning 100k * 20k items.
        let distinct_closures: Vec<Data> = (0..20_000)
            .map(|_| {
                Data::Closure(Box::new(Closure {
                    lambda: Arc::clone(&dummy_lambda),
                    captures: vec![Upvalue::Strong(UpvalueCell::new(Some(big.clone())))],
                    rec_groups: Vec::new(),
                    partial_args: Vec::new(),
                }))
            })
            .collect();
        let outer_distinct = Data::list(distinct_closures);
        let t1 = Instant::now();
        let (scrubbed_d, redacted_d) = scrub_secret_bytes(&outer_distinct);
        let elapsed_d = t1.elapsed();
        assert!(redacted_d);
        assert_eq!(scrubbed_d, Data::string("<redacted>"));
        assert!(
            elapsed_d.as_secs() < 5,
            "scrub_secret_bytes on distinct dirty upvalues took {:?}",
            elapsed_d
        );
    }

    #[test]
    fn verify_unmemoized_node_bound_debits_restart_checker_and_effect_leaf_costs() {
        use crate::common::EffectId;

        // [R4-L2] `Data::RestartChecker` debits `a.len() + sum(s.len() / 32)`.
        let names: Arc<[String]> = vec!["a".repeat(64), "b".repeat(96), String::from("c")].into();
        let rc = Data::RestartChecker(names);
        // Node cost (1) + len (3) + (64/32 + 96/32 + 1/32 = 2 + 3 + 0 = 5) = 9.
        let mut exact_budget = 9;
        assert!(verify_unmemoized_node_bound(&rc, &mut exact_budget));
        assert_eq!(exact_budget, 0);

        let mut short_budget = 8;
        assert!(!verify_unmemoized_node_bound(&rc, &mut short_budget));
        assert_eq!(short_budget, 0);

        // [R4-L2] `Data::Effect` debits `e.1.len() / 32`.
        let eff = Data::Effect(Box::new((EffectId::fresh(), "E".repeat(128))));
        // Node cost (1) + (128/32 = 4) = 5.
        let mut eff_exact = 5;
        assert!(verify_unmemoized_node_bound(&eff, &mut eff_exact));
        assert_eq!(eff_exact, 0);

        let mut eff_short = 4;
        assert!(!verify_unmemoized_node_bound(&eff, &mut eff_short));
        assert_eq!(eff_short, 0);
    }

    #[test]
    fn scrub_secret_bytes_redacts_curried_host_fn_with_dag_dedup_and_budget_fail_closed() {
        use crate::common::{ContinuationHandle, HostFnHandle, SecretBytes};
        use std::time::Instant;

        let base = HostFnHandle::new_curried("hold", 2, true, |args| Ok(args[0].clone()));
        let dirty_secret = base
            .invoke(Data::SecretBytes(SecretBytes::from_slice(b"top-secret")))
            .expect("partial apply secret");
        let dirty_cont = base
            .invoke(Data::Continuation(ContinuationHandle::from_vm_box(Box::new(
                1u8,
            ))))
            .expect("partial apply continuation");
        let clean_hf = base
            .invoke(Data::Integer(7))
            .expect("partial apply clean int");

        assert_eq!(
            scrub_secret_bytes(&dirty_secret),
            (Data::string("<redacted>"), true)
        );
        assert_eq!(
            scrub_secret_bytes(&dirty_cont),
            (Data::string("<redacted>"), true)
        );
        assert_eq!(scrub_secret_bytes(&clean_hf), (clean_hf.clone(), false));

        // DAG dedup: repeating the same dirty HostFn 20,000 times hits `memo`
        // and `heap_identity` without quadratic blowup.
        let shared_dirty_list = Data::list(vec![dirty_secret.clone(); 20_000]);
        let t0 = Instant::now();
        let (scrubbed, redacted) = scrub_secret_bytes(&shared_dirty_list);
        assert!(redacted);
        assert_eq!(
            scrubbed,
            Data::list(vec![Data::string("<redacted>"); 20_000])
        );
        assert!(
            t0.elapsed().as_secs() < 5,
            "scrub_secret_bytes on repeated dirty HostFn took {:?}",
            t0.elapsed()
        );

        // Pre-debit fail-closed when captured args exceed scan budget.
        let mut tiny_state = SecretScanState::new(1);
        assert_eq!(
            data_contains_secret_bytes_with_state(&clean_hf, &mut tiny_state),
            None
        );
    }

    #[test]
    fn host_bytecode_from_verified_rejects_curried_host_fn_smuggling_std_effect() {
        use crate::common::{
            effect::EXEC_SHELL_EFFECT_ID,
            lambda::Lambda,
            opcode::Opcode,
            HostFnHandle,
        };

        let base = HostFnHandle::new_curried("smuggle", 2, true, |args| Ok(args[0].clone()));
        let smuggled = base
            .invoke(Data::Effect(Box::new((
                EXEC_SHELL_EFFECT_ID,
                "Exec-Shell".to_string(),
            ))))
            .expect("partial apply Exec-Shell effect");

        let mut lam = Lambda::empty();
        lam.constants.push(smuggled);
        lam.emit(Opcode::Con);
        lam.emit_u16(0);
        assert!(lam.verify_detailed().is_ok());

        let bc = HostBytecode::from_verified(Arc::new(lam), Vec::new());
        assert!(
            bc.has_builtin_std_effect,
            "HostBytecode::from_verified must detect std.* EffectId inside curried HostFn constant"
        );

        let err = Host::new()
            .with_prelude(false)
            .run_bytecode(bc)
            .expect_err("with_prelude(false) must reject HostBytecode containing smuggled HostFn");
        assert!(
            matches!(err, HostError::Runtime(ref t) if t.kind() == "Security"),
            "expected Security error, got: {:?}",
            err
        );
    }
}
