use crate::{
    common::{
        Closure,
        Data,
        Inject,
        Source,
        Span,
        EffectType,
    },
    compat::*,
    kernel::ParMap,
    vm::{
        fiber::{Fiber, ResumeSignal, DEFAULT_MAX_FRAMES},
        trace::Trace,
    },
};

use super::{replay::is_primitive_scalar, types::deserialize_as, Host, HostError};

#[derive(Debug, Clone)]
pub(super) struct ParPolicy {
    pub(super) max_threads: Option<usize>,
    pub(super) max_frames: usize,
    pub(super) step_budget: Option<usize>,
    pub(super) memory_budget: Option<usize>,
    /// Live parent fiber remaining budgets published by `run_fiber_inner` /
    /// `run_closure_async` right before invoking `Par-Map`, and debited back
    /// unconditionally upon return (on both success and error).
    pub(super) active_step_budget: Option<Option<usize>>,
    pub(super) active_memory_budget: Option<Option<usize>>,
    pub(super) consumed_steps: usize,
    pub(super) consumed_bytes: usize,
    /// Out-of-band failure kind (`"Budget"` or `"Resource"`) recorded ONLY by
    /// `Host::with_par` so untrusted scripts can never spoof uncatchable
    /// budget/resource errors via host handler error strings.
    pub(super) failure_kind: Option<&'static str>,
    /// Host-registered custom `.ii` tagged literal registry forwarded to
    /// parallel worker fibers.
    pub(super) ii_tags: Option<Arc<crate::ii::TagRegistry>>,
}

impl Default for ParPolicy {
    fn default() -> Self {
        ParPolicy {
            max_threads: None,
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            active_step_budget: None,
            active_memory_budget: None,
            consumed_steps: 0,
            consumed_bytes: 0,
            failure_kind: None,
            ii_tags: None,
        }
    }
}


impl<'a> Host<'a> {
    /// Caps the maximum number of OS worker threads spawned by [`Host::par_call`]
    /// and [`Host::with_par`] (`std.par.{ par-map, par-filter, par-flat-map }`).
    /// Values below `1` are clamped to `1`. Defaults to
    /// `std::thread::available_parallelism()`.
    pub fn with_max_parallel_threads(mut self, max_threads: usize) -> Self {
        let clamped = max_threads.max(1);
        self.sandbox.max_parallel_threads = Some(clamped);
        self.par_policy
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .max_threads = Some(clamped);
        self
    }


    /// Grants optional host-backed data parallelism (`Par-Map`, backing
    /// `std.par.{ par-map, par-filter, par-flat-map }`).
    ///
    /// Sealed by default in [`Host::sandbox`] and [`Host::new`]. Every callback
    /// invoked via `Par-Map` is checked both statically (Design 3 pure arrow
    /// `a -> b`) and dynamically (rejecting any closure capturing a shared
    /// outer `mut` cell). Worker threads are capped by
    /// [`Host::with_max_parallel_threads`] (defaulting to
    /// `std::thread::available_parallelism()`), preserve exact input order, and
    /// enforce this host's `max_frames`, `step_budget`, and `memory_budget` on
    /// every item.
    pub fn with_par(mut self) -> Self {
        let policy = Arc::clone(&self.par_policy);
        // Gate strictly on `PAR_MAP_EFFECT_ID` so user-declared `effect Par-Map`
        // can never hijack `Host::with_par()` or violate static return-type soundness.
        self.handlers.named.insert(
            ParMap::NAME,
            Box::new(move |effect| {
                if effect.id() != crate::common::effect::PAR_MAP_EFFECT_ID {
                    return None;
                }
                let ParMap((func, items)) = effect.matches::<ParMap>()?;
                let snap = policy
                    .lock()
                    .map(|g| g.clone())
                    .unwrap_or_else(|e| e.into_inner().clone());
                let max_threads = snap.max_threads.unwrap_or_else(|| {
                    std::thread::available_parallelism()
                        .map(|n| n.get())
                        .unwrap_or(1)
                });
                let eff_steps = snap.active_step_budget.unwrap_or(snap.step_budget);
                let eff_mem = snap.active_memory_budget.unwrap_or(snap.memory_budget);
                let (res, used_steps, used_bytes) = run_par_call_data(
                    &func,
                    items,
                    max_threads,
                    snap.max_frames,
                    eff_steps,
                    eff_mem,
                    snap.ii_tags.as_ref(),
                );
                {
                    let mut guard = policy.lock().unwrap_or_else(|e| e.into_inner());
                    guard.consumed_steps = guard.consumed_steps.saturating_add(used_steps);
                    guard.consumed_bytes = guard.consumed_bytes.saturating_add(used_bytes);
                    guard.failure_kind = match &res {
                        Err(HostError::Runtime(trace)) if trace.kind() == "Budget" => {
                            Some("Budget")
                        }
                        Err(HostError::Runtime(trace)) if trace.kind() == "Resource" => {
                            Some("Resource")
                        }
                        _ => None,
                    };
                }
                Some(match res {
                    Ok(out) => Ok(ResumeSignal::Value(Vec::<Data>::serialize(out))),
                    Err(HostError::Runtime(trace)) => Err(trace.to_string()),
                    Err(e) => Err(e.to_string()),
                })
            }),
        );
        self
    }

    /// True multi-core CPU fan-out (`std` only): invokes a pure KikkoScript
    /// callable (`Closure`, `HostFn`, `Builtin`, or bare `Label`) over
    /// `inputs` using a bounded worker pool capped at
    /// [`Host::with_max_parallel_threads`] (defaulting to
    /// `std::thread::available_parallelism()`) inside `std::thread::scope` and
    /// independent `Send` [`Fiber`]s, preserving exact input order and
    /// enforcing this host's `max_frames`, `step_budget`, and `memory_budget`
    /// on every item.
    pub fn par_call<A: Inject + Send, R: Inject + Send>(
        &self,
        func: &Data,
        inputs: Vec<A>,
    ) -> Result<Vec<R>, HostError> {
        let max_threads = self.sandbox.max_parallel_threads.unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
        });
        self.par_call_with_threads(func, inputs, max_threads)
    }

    /// Like [`Host::par_call`], with an explicit per-call upper bound on the
    /// number of OS worker threads spawned (`max_threads` is clamped to `>= 1`).
    pub fn par_call_with_threads<A: Inject + Send, R: Inject + Send>(
        &self,
        func: &Data,
        inputs: Vec<A>,
        max_threads: usize,
    ) -> Result<Vec<R>, HostError> {
        run_par_call_impl(
            func,
            inputs,
            max_threads,
            self.sandbox.max_frames,
            self.sandbox.step_budget,
            self.sandbox.memory_budget,
            self.ii_tags.as_ref(),
        )
    }

}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParSafetyCheck {
    Clean,
    SharedMutOrCont,
    InputTooDeep,
    BudgetExceeded,
}

/// Returns the canonical heap deduplication identity for parallel safety scans.
/// Uses the backing vector pointer for `Data::List` so distinct slice windows
/// over the same backing buffer deduplicate in O(1) after scanning the full
/// retained backing slice once.
#[inline]
fn par_heap_identity(d: &Data) -> Option<(u8, usize, usize)> {
    match d {
        Data::List(ls) => Some((3, ls.backing_ptr(), ls.backing_slice().len())),
        _ => d.heap_identity(),
    }
}

/// Returns `true` when `d` is guaranteed to contain only primitive scalars
/// (never a closure, impure host function, continuation, or mutable upvalue)
/// within a small bounded depth and width. Deduplicates shared 2-level
/// compound subgraphs via `verified_clean` and meters every inspected node in
/// `scan_ops` so shared DAGs cannot amplify CPU work without budget accounting.
fn is_shallow_primitive_only(
    d: &Data,
    depth: u8,
    verified_clean: &mut HashSet<(u8, usize, usize)>,
    scan_ops: &mut usize,
    max_scan_ops: usize,
    max_verified: usize,
) -> bool {
    *scan_ops = scan_ops.saturating_add(1);
    if *scan_ops > max_scan_ops {
        return false;
    }
    if is_primitive_scalar(d) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let heap_id = par_heap_identity(d);
    if let Some(id) = heap_id {
        if verified_clean.contains(&id) {
            return true;
        }
    }
    let mut any_compound_child = false;
    let ok = match d {
        Data::Tuple(xs) if xs.len() <= 16 => xs.iter().all(|x| {
            if !is_primitive_scalar(x) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                x,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }),
        Data::Label(lbl) => {
            if !is_primitive_scalar(&lbl.1) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                &lbl.1,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }
        Data::Record(rec) if rec.len() <= 16 => rec.iter().all(|(_, v)| {
            if !is_primitive_scalar(v) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                v,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }),
        Data::List(xs) if xs.backing_slice().len() <= 16 => xs.backing_slice().iter().all(|x| {
            if !is_primitive_scalar(x) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                x,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }),
        Data::Map(m) if m.len() <= 16 => m.iter().all(|(k, v)| {
            if !is_primitive_scalar(k) || !is_primitive_scalar(v) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                k,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            ) && is_shallow_primitive_only(
                v,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }),
        Data::Set(s) if s.len() <= 16 => s.iter().all(|x| {
            if !is_primitive_scalar(x) {
                any_compound_child = true;
            }
            is_shallow_primitive_only(
                x,
                depth - 1,
                verified_clean,
                scan_ops,
                max_scan_ops,
                max_verified,
            )
        }),
        _ => false,
    };
    if ok && any_compound_child {
        if let Some(id) = heap_id {
            if verified_clean.len() >= max_verified {
                return false;
            }
            verified_clean.insert(id);
        }
    }
    ok
}

/// Checks whether `func` or any item in `items` transitively references a
/// shared mutable cell, impure host function, or live continuation/handler
/// handle (`Continuation`/`Decliner`/`RestartInvoker`), returning both the
/// safety classification and the proportional step cost consumed by the scan.
fn check_par_safety(
    func: &Data,
    items: &[Data],
    step_budget: Option<usize>,
) -> (ParSafetyCheck, usize) {
    use crate::common::{Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 250_000;
    let max_scan_ops = step_budget
        .map(|b| b.saturating_mul(64).saturating_add(64))
        .unwrap_or(usize::MAX);
    let mut visited_heaps: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut visited_cells: HashSet<usize> = HashSet::new();
    let mut visited_groups: HashSet<(usize, usize)> = HashSet::new();
    let mut visited_full_groups: HashSet<usize> = HashSet::new();
    let mut visited_lambdas: HashMap<usize, bool> = HashMap::new();
    let mut scanned_lambda_consts: HashSet<usize> = HashSet::new();
    let mut visits = 0usize;
    let mut scan_ops = 0usize;

    enum WorkItem<'a> {
        Borrowed(&'a Data),
        Owned(Data),
    }

    let mut work: Vec<WorkItem<'_>> = Vec::new();
    macro_rules! push_work_checked {
        ($item:expr) => {{
            if scan_ops > max_scan_ops {
                return (
                    ParSafetyCheck::BudgetExceeded,
                    step_budget.unwrap_or(1).max(1),
                );
            }
            if work.len() >= MAX_VISITS {
                return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
            }
            work.push($item);
        }};
    }
    if !is_shallow_primitive_only(
        func,
        2,
        &mut visited_heaps,
        &mut scan_ops,
        max_scan_ops,
        MAX_VISITS,
    ) {
        push_work_checked!(WorkItem::Borrowed(func));
    }
    for it in items {
        if !is_shallow_primitive_only(
            it,
            2,
            &mut visited_heaps,
            &mut scan_ops,
            max_scan_ops,
            MAX_VISITS,
        ) {
            push_work_checked!(WorkItem::Borrowed(it));
        }
    }

    while let Some(wi) = work.pop() {
        let item: &Data = match &wi {
            WorkItem::Borrowed(d) => d,
            WorkItem::Owned(d) => d,
        };
        if is_shallow_primitive_only(
            item,
            2,
            &mut visited_heaps,
            &mut scan_ops,
            max_scan_ops,
            MAX_VISITS,
        ) {
            continue;
        }
        if scan_ops > max_scan_ops {
            return (ParSafetyCheck::BudgetExceeded, step_budget.unwrap_or(1).max(1));
        }
        if let Some(id) = par_heap_identity(item) {
            if !visited_heaps.insert(id) {
                continue;
            }
        }
        visits += 1;
        scan_ops = scan_ops.saturating_add(1);
        if scan_ops > max_scan_ops {
            return (ParSafetyCheck::BudgetExceeded, step_budget.unwrap_or(1).max(1));
        }
        if visits > MAX_VISITS {
            return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
        }
        match item {
            Data::Continuation(_) | Data::Decliner(_) | Data::RestartInvoker(_) => {
                return (ParSafetyCheck::SharedMutOrCont, (scan_ops / 64).max(1));
            }
            Data::HostFn(hf) => {
                if !hf.is_pure() {
                    return (ParSafetyCheck::SharedMutOrCont, (scan_ops / 64).max(1));
                }
            }
            Data::Lambda(l) => {
                let lptr = Arc::as_ptr(l) as usize;
                if !scanned_lambda_consts.contains(&lptr) {
                    if scanned_lambda_consts.len() >= MAX_VISITS {
                        return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
                    }
                    scanned_lambda_consts.insert(lptr);
                    for constant in &l.constants {
                        if !is_shallow_primitive_only(
                            constant,
                            2,
                            &mut visited_heaps,
                            &mut scan_ops,
                            max_scan_ops,
                            MAX_VISITS,
                        ) {
                            push_work_checked!(WorkItem::Owned(constant.clone()));
                        }
                    }
                }
            }
            Data::Closure(c) => {
                let lptr = Arc::as_ptr(&c.lambda) as usize;
                let has_mut = match visited_lambdas.get(&lptr) {
                    Some(&cached) => cached,
                    None => {
                        if visited_lambdas.len() >= MAX_VISITS {
                            return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
                        }
                        let mask = match c
                            .lambda
                            .mutated_captures_budgeted(&mut scan_ops, max_scan_ops)
                        {
                            Some(m) => m,
                            None => {
                                return (
                                    ParSafetyCheck::BudgetExceeded,
                                    step_budget.unwrap_or(1).max(1),
                                );
                            }
                        };
                        let m = mask.into_iter().any(|b| b);
                        visited_lambdas.insert(lptr, m);
                        m
                    }
                };
                if has_mut {
                    return (ParSafetyCheck::SharedMutOrCont, (scan_ops / 64).max(1));
                }
                for arg in &c.partial_args {
                    if !is_shallow_primitive_only(
                        arg,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(arg.clone()));
                    }
                }
                if !scanned_lambda_consts.contains(&lptr) {
                    if scanned_lambda_consts.len() >= MAX_VISITS {
                        return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
                    }
                    scanned_lambda_consts.insert(lptr);
                    for constant in &c.lambda.constants {
                        if !is_shallow_primitive_only(
                            constant,
                            2,
                            &mut visited_heaps,
                            &mut scan_ops,
                            max_scan_ops,
                            MAX_VISITS,
                        ) {
                            push_work_checked!(WorkItem::Owned(constant.clone()));
                        }
                    }
                }
                for up in &c.captures {
                    scan_ops = scan_ops.saturating_add(1);
                    if scan_ops > max_scan_ops {
                        return (
                            ParSafetyCheck::BudgetExceeded,
                            step_budget.unwrap_or(1).max(1),
                        );
                    }
                    match up {
                        Upvalue::Strong(cell) => {
                            let ptr = Arc::as_ptr(cell) as usize;
                            if visited_cells.insert(ptr) {
                                if let Some(val) = lock_unpoisoned(&cell.slot).clone() {
                                    if !is_shallow_primitive_only(
                                        &val,
                                        2,
                                        &mut visited_heaps,
                                        &mut scan_ops,
                                        max_scan_ops,
                                        MAX_VISITS,
                                    ) {
                                        push_work_checked!(WorkItem::Owned(val));
                                    }
                                }
                            }
                        }
                        Upvalue::WeakGroup { group, slot, .. } => {
                            if let Some(strong) = group.upgrade() {
                                let ptr = Arc::as_ptr(&strong) as usize;
                                if visited_groups.insert((ptr, *slot)) {
                                    let val_opt = lock_unpoisoned(&strong.slots)
                                        .get(*slot)
                                        .and_then(|o| o.clone());
                                    if let Some(val) = val_opt {
                                        if !is_shallow_primitive_only(
                                            &val,
                                            2,
                                            &mut visited_heaps,
                                            &mut scan_ops,
                                            max_scan_ops,
                                            MAX_VISITS,
                                        ) {
                                            push_work_checked!(WorkItem::Owned(val));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    scan_ops = scan_ops.saturating_add(1);
                    if scan_ops > max_scan_ops {
                        return (
                            ParSafetyCheck::BudgetExceeded,
                            step_budget.unwrap_or(1).max(1),
                        );
                    }
                    let ptr = Arc::as_ptr(grp) as usize;
                    if visited_full_groups.contains(&ptr) {
                        continue;
                    }
                    if visited_full_groups.len() >= MAX_VISITS {
                        return (ParSafetyCheck::InputTooDeep, (scan_ops / 64).max(1));
                    }
                    let mut slot_vals: Vec<Data> = Vec::new();
                    {
                        let slots = lock_unpoisoned(&grp.slots);
                        for (slot_idx, opt_val) in slots.iter().enumerate() {
                            scan_ops = scan_ops.saturating_add(1);
                            if scan_ops > max_scan_ops {
                                return (
                                    ParSafetyCheck::BudgetExceeded,
                                    step_budget.unwrap_or(1).max(1),
                                );
                            }
                            if let Some(v) = opt_val {
                                if visited_groups.len() >= MAX_VISITS
                                    || slot_vals.len() >= MAX_VISITS
                                {
                                    return (
                                        ParSafetyCheck::InputTooDeep,
                                        (scan_ops / 64).max(1),
                                    );
                                }
                                if visited_groups.insert((ptr, slot_idx)) {
                                    slot_vals.push(v.clone());
                                }
                            }
                        }
                    }
                    visited_full_groups.insert(ptr);
                    for val in slot_vals {
                        if !is_shallow_primitive_only(
                            &val,
                            2,
                            &mut visited_heaps,
                            &mut scan_ops,
                            max_scan_ops,
                            MAX_VISITS,
                        ) {
                            push_work_checked!(WorkItem::Owned(val));
                        }
                    }
                }
            }
            Data::List(xs) => {
                for x in xs.backing_slice() {
                    if !is_shallow_primitive_only(
                        x,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    if !is_shallow_primitive_only(
                        x,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Record(rec) => {
                for (_, v) in rec.iter() {
                    if !is_shallow_primitive_only(
                        v,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(v.clone()));
                    }
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    if !is_shallow_primitive_only(
                        k,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(k.clone()));
                    }
                    if !is_shallow_primitive_only(
                        v,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(v.clone()));
                    }
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    if !is_shallow_primitive_only(
                        x,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Label(lbl) => {
                if !is_shallow_primitive_only(
                    &lbl.1,
                    2,
                    &mut visited_heaps,
                    &mut scan_ops,
                    max_scan_ops,
                    MAX_VISITS,
                ) {
                    push_work_checked!(WorkItem::Owned(lbl.1.clone()));
                }
            }
            Data::PartialBuiltin(pb) => {
                for arg in pb.args() {
                    if !is_shallow_primitive_only(
                        arg,
                        2,
                        &mut visited_heaps,
                        &mut scan_ops,
                        max_scan_ops,
                        MAX_VISITS,
                    ) {
                        push_work_checked!(WorkItem::Owned(arg.clone()));
                    }
                }
            }
            _ => {}
        }
    }
    (ParSafetyCheck::Clean, scan_ops / 64)
}

/// Estimates heap footprint of a parallel worker return value against a shared
/// atomic memory budget before retaining it in output vectors, deduplicating
/// shared DAG subgraphs via `heap_identity` and `ListSlice` backing/descriptor
/// pointers while failing closed before pushing children onto the worklist.
fn charge_shared_data_bytes(
    val: &Data,
    shared_mem: &std::sync::atomic::AtomicUsize,
) -> Result<(), HostError> {
    use crate::common::{
        Upvalue, UpvalueCell,
        sync::lock_unpoisoned,
    };
    use std::sync::atomic::Ordering;
    const MAX_PAR_OUTPUT_NODES: usize = 250_000;
    enum Work<'a> {
        Borrowed(&'a Data),
        Owned(Data),
    }
    let remaining = shared_mem.load(Ordering::Acquire);
    let mut visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut visited_cells: HashSet<u64> = HashSet::new();
    let mut visited_groups: HashSet<u64> = HashSet::new();
    let mut seen_list_backings: HashSet<usize> = HashSet::new();
    let mut bytes = core::mem::size_of::<Data>();
    if bytes > remaining {
        return Err(HostError::Runtime(Trace::error(
            "Resource",
            &format!(
                "Parallel memory budget exceeded ({} bytes requested, {} bytes remaining)",
                bytes, remaining
            ),
            vec![],
        )));
    }
    let mut visits = 0usize;
    let mut stack: Vec<Work<'_>> = vec![Work::Borrowed(val)];

    macro_rules! charge_or_fail {
        ($delta:expr) => {{
            let delta: usize = $delta;
            match bytes.checked_add(delta) {
                Some(next) if next <= remaining => {
                    bytes = next;
                }
                other => {
                    let req = other.unwrap_or(usize::MAX);
                    return Err(HostError::Runtime(Trace::error(
                        "Resource",
                        &format!(
                            "Parallel memory budget exceeded ({} bytes requested, {} bytes remaining)",
                            req, remaining
                        ),
                        vec![],
                    )));
                }
            }
        }};
    }

    macro_rules! check_node_cap {
        ($adding:expr) => {{
            let adding: usize = $adding;
            if visits
                .saturating_add(stack.len())
                .saturating_add(adding)
                > MAX_PAR_OUTPUT_NODES
            {
                return Err(HostError::Runtime(Trace::error(
                    "Resource",
                    "Parallel output exceeded value node budget",
                    vec![],
                )));
            }
        }};
    }

    while let Some(item) = stack.pop() {
        let d: &Data = match &item {
            Work::Borrowed(x) => x,
            Work::Owned(x) => x,
        };
        visits += 1;
        if visits > MAX_PAR_OUTPUT_NODES {
            return Err(HostError::Runtime(Trace::error(
                "Resource",
                "Parallel output exceeded value node budget",
                vec![],
            )));
        }
        if let Data::List(ls) = d {
            // Inspect `Data::List` via `seen_list_backings` before `heap_identity`
            // deduplication so distinct `Arc<LargeListSlice>` descriptors sharing
            // the same visible window remain individually accounted while still
            // deduplicating both descriptor and backing pointers in O(1).
            if let Some((desc_ptr, _)) = ls.large_descriptor_ref() {
                if seen_list_backings.insert(desc_ptr) {
                    charge_or_fail!(ls.large_descriptor_bytes());
                }
            }
            if seen_list_backings.insert(ls.backing_ptr()) {
                let backing = ls.backing_slice();
                charge_or_fail!(backing.len().saturating_mul(core::mem::size_of::<Data>()));
                check_node_cap!(backing.len());
                for x in backing {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            continue;
        }
        if let Some(id) = d.heap_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        match d {
            Data::String(s) | Data::Keyword(s) | Data::Kind(s) => {
                charge_or_fail!(s.heap_backing_bytes());
            }
            Data::Bytes(b) => {
                charge_or_fail!(b.heap_backing_bytes());
            }
            Data::FloatArray(f) => {
                charge_or_fail!(f.len().saturating_mul(core::mem::size_of::<f64>()));
            }
            Data::Regex(rx) => {
                charge_or_fail!(rx.source.len().saturating_add(core::mem::size_of::<Data>()));
            }
            Data::Rat(_) => {
                charge_or_fail!(core::mem::size_of::<crate::common::Rat>());
            }
            Data::UserData(_) | Data::HostFn(_) => {
                charge_or_fail!(64);
            }
            Data::Closure(c) => {
                charge_or_fail!(core::mem::size_of::<Closure>()
                    .saturating_add(
                        c.captures
                            .len()
                            .saturating_mul(core::mem::size_of::<Upvalue>()),
                    )
                    .saturating_add(
                        c.partial_args
                            .len()
                            .saturating_mul(core::mem::size_of::<Data>()),
                    ));
                check_node_cap!(c.partial_args.len());
                for arg in &c.partial_args {
                    stack.push(Work::Owned(arg.clone()));
                }
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            if visited_cells.insert(cell.id()) {
                                charge_or_fail!(core::mem::size_of::<UpvalueCell>());
                                if let Some(v) = lock_unpoisoned(&cell.slot).clone() {
                                    check_node_cap!(1);
                                    stack.push(Work::Owned(v));
                                }
                            }
                        }
                        Upvalue::WeakGroup { group, .. } => {
                            if let Some(strong) = group.upgrade() {
                                if visited_groups.insert(strong.id()) {
                                    let guard = lock_unpoisoned(&strong.slots);
                                    let non_empty = guard.iter().filter(|o| o.is_some()).count();
                                    if visits
                                        .saturating_add(stack.len())
                                        .saturating_add(non_empty)
                                        > MAX_PAR_OUTPUT_NODES
                                    {
                                        drop(guard);
                                        return Err(HostError::Runtime(Trace::error(
                                            "Resource",
                                            "Parallel output exceeded value node budget",
                                            vec![],
                                        )));
                                    }
                                    for v in guard.iter().flatten() {
                                        stack.push(Work::Owned(v.clone()));
                                    }
                                    drop(guard);
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    if visited_groups.insert(grp.id()) {
                        let guard = lock_unpoisoned(&grp.slots);
                        let non_empty = guard.iter().filter(|o| o.is_some()).count();
                        if visits
                            .saturating_add(stack.len())
                            .saturating_add(non_empty)
                            > MAX_PAR_OUTPUT_NODES
                        {
                            drop(guard);
                            return Err(HostError::Runtime(Trace::error(
                                "Resource",
                                "Parallel output exceeded value node budget",
                                vec![],
                            )));
                        }
                        for v in guard.iter().flatten() {
                            stack.push(Work::Owned(v.clone()));
                        }
                        drop(guard);
                    }
                }
            }
            Data::PartialBuiltin(pb) => {
                charge_or_fail!(pb
                    .args()
                    .len()
                    .saturating_add(2)
                    .saturating_mul(core::mem::size_of::<Data>()));
                check_node_cap!(pb.args().len());
                for arg in pb.args() {
                    stack.push(Work::Owned(arg.clone()));
                }
            }
            Data::List(_) => unreachable!("Data::List handled above"),
            Data::Tuple(xs) => {
                charge_or_fail!(xs.len().saturating_mul(core::mem::size_of::<Data>()));
                check_node_cap!(xs.len());
                for x in xs.iter() {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            Data::Record(r) => {
                charge_or_fail!(r.len().saturating_mul(core::mem::size_of::<Data>() + 24));
                check_node_cap!(r.len());
                for (k, v) in r.iter() {
                    charge_or_fail!(k.len());
                    stack.push(Work::Owned(v.clone()));
                }
            }
            Data::Map(m) => {
                charge_or_fail!(m
                    .len()
                    .saturating_mul(core::mem::size_of::<Data>() * 2 + 24));
                check_node_cap!(m.len().saturating_mul(2));
                for (k, v) in m.iter() {
                    stack.push(Work::Owned(k.clone()));
                    stack.push(Work::Owned(v.clone()));
                }
            }
            Data::Set(s) => {
                charge_or_fail!(s.len().saturating_mul(core::mem::size_of::<Data>() + 24));
                check_node_cap!(s.len());
                for x in s.iter() {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            Data::Label(l) => {
                charge_or_fail!(l.0.len().saturating_add(core::mem::size_of::<Data>()));
                check_node_cap!(1);
                stack.push(Work::Owned(l.1.clone()));
            }
            _ => {}
        }
    }
    if bytes == 0 {
        return Ok(());
    }
    let mut cur = shared_mem.load(Ordering::Acquire);
    loop {
        if bytes > cur {
            return Err(HostError::Runtime(Trace::error(
                "Resource",
                &format!(
                    "Parallel memory budget exceeded ({} bytes requested, {} bytes remaining)",
                    bytes, cur
                ),
                vec![],
            )));
        }
        match shared_mem.compare_exchange_weak(
            cur,
            cur - bytes,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => return Ok(()),
            Err(actual) => cur = actual,
        }
    }
}


/// Bounded multi-core worker implementation shared by [`Host::par_call`],
/// [`Host::par_call_with_threads`], and [`Host::with_par`] (`std.par`).
fn run_par_call_impl<A: Inject + Send, R: Inject + Send>(
    func: &Data,
    inputs: Vec<A>,
    max_threads: usize,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    ii_tags: Option<&Arc<crate::ii::TagRegistry>>,
) -> Result<Vec<R>, HostError> {
    let (res, _, _) = run_par_call_with_usage(
        func,
        inputs,
        max_threads,
        max_frames,
        step_budget,
        memory_budget,
        ii_tags,
    );
    res
}

fn run_par_call_with_usage<A: Inject + Send, R: Inject + Send>(
    func: &Data,
    inputs: Vec<A>,
    max_threads: usize,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    ii_tags: Option<&Arc<crate::ii::TagRegistry>>,
) -> (Result<Vec<R>, HostError>, usize, usize) {
    if inputs.is_empty() {
        return (Ok(Vec::new()), 0, 0);
    }
    let serialized: Vec<Data> = inputs.into_iter().map(A::serialize).collect();
    let (res, used_steps, used_bytes) = run_par_call_data(
        func,
        serialized,
        max_threads,
        max_frames,
        step_budget,
        memory_budget,
        ii_tags,
    );
    let converted = res.and_then(|vals| {
        let mut out = Vec::with_capacity(vals.len());
        for raw in vals {
            out.push(deserialize_as::<R>(raw)?);
        }
        Ok(out)
    });
    (converted, used_steps, used_bytes)
}

/// Non-generic core for `Host::par_call` and `Par-Map`, keeping bytecode
/// verification, shared-mut scanning, atomic budget accounting, and worker
/// thread management compiled once regardless of `(A, R)` monomorphizations.
fn run_par_call_data(
    func: &Data,
    serialized: Vec<Data>,
    max_threads: usize,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    ii_tags: Option<&Arc<crate::ii::TagRegistry>>,
) -> (Result<Vec<Data>, HostError>, usize, usize) {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    if serialized.is_empty() {
        return (Ok(Vec::new()), 0, 0);
    }
    match func {
        Data::Closure(c) => {
            if let Err(err) = c
                .lambda
                .verify_closure_detailed(c.captures.len(), c.partial_args.len())
            {
                return (
                    Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    ))),
                    0,
                    0,
                );
            }
        }
        Data::Lambda(l) => {
            if !l.captures.is_empty() {
                return (
                    Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        "Expected zero-capture Lambda",
                        vec![],
                    ))),
                    0,
                    0,
                );
            }
            if let Err(err) = l.verify_callable_detailed(0) {
                return (
                    Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    ))),
                    0,
                    0,
                );
            }
        }
        Data::HostFn(_)
        | Data::Builtin(_)
        | Data::PartialBuiltin(_)
        | Data::Keyword(_)
        | Data::Set(_) => {}
        Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {}
        other => {
            return (
                Err(HostError::type_mismatch(
                    "Function (Closure, HostFn, Builtin, or bare Label)",
                    other.clone(),
                )),
                0,
                0,
            );
        }
    }

    let (safety_res, safety_steps) = check_par_safety(func, &serialized, step_budget);
    match safety_res {
        ParSafetyCheck::Clean => {}
        ParSafetyCheck::SharedMutOrCont => {
            return (
                Err(HostError::Runtime(Trace::error(
                    "Concurrency",
                    "Cannot execute a closure or input that mutates a captured outer `mut` variable or captures a live continuation in parallel (use call-local `mut` or pure functions instead)",
                    vec![],
                ))),
                safety_steps,
                0,
            );
        }
        ParSafetyCheck::InputTooDeep => {
            return (
                Err(HostError::Runtime(Trace::error(
                    "Resource",
                    "Parallel input graph exceeded safety-scan node budget (250000 unique compound nodes); split inputs into smaller batches or flatten nested structures",
                    vec![],
                ))),
                safety_steps,
                0,
            );
        }
        ParSafetyCheck::BudgetExceeded => {
            return (
                Err(HostError::Runtime(Trace::error(
                    "Budget",
                    "Parallel input safety scan exceeded shared instruction step budget",
                    vec![],
                ))),
                safety_steps,
                0,
            );
        }
    }

    let remaining_after_safety = step_budget.map(|b| b.saturating_sub(safety_steps));
    let shared_steps = remaining_after_safety.map(|b| Arc::new(AtomicUsize::new(b)));
    let shared_mem = memory_budget.map(|b| Arc::new(AtomicUsize::new(b)));
    let cancel = Arc::new(AtomicBool::new(false));

    let debit_one_step = |s_steps: Option<&Arc<AtomicUsize>>, cancel_flag: &Arc<AtomicBool>, what: &str| -> Result<(), HostError> {
        if let Some(ss) = s_steps {
            let mut cur = ss.load(Ordering::Acquire);
            loop {
                if cur == 0 {
                    cancel_flag.store(true, Ordering::Release);
                    return Err(HostError::Runtime(Trace::error(
                        "Budget",
                        &format!("Parallel {} exceeded shared instruction step budget", what),
                        vec![],
                    )));
                }
                match ss.compare_exchange_weak(cur, cur - 1, Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => return Ok(()),
                    Err(actual) => cur = actual,
                }
            }
        }
        Ok(())
    };

    let run_chunk = |func_clone: &Data,
                     chunk: Vec<Data>,
                     s_steps: Option<&Arc<AtomicUsize>>,
                     s_mem: Option<&Arc<AtomicUsize>>,
                     cancel_flag: &Arc<AtomicBool>,
                     worker_count: usize|
     -> Result<Vec<Data>, HostError> {
        let mut local_out = Vec::with_capacity(chunk.len());
        for arg in chunk {
            if cancel_flag.load(Ordering::Acquire) {
                return Err(HostError::Runtime(Trace::error(
                    "Parallel",
                    "Parallel worker cancelled after sibling worker error",
                    vec![],
                )));
            }
            let raw = match func_clone {
                Data::Closure(c) => {
                    let span = c.lambda.index_span(0);
                    let mut fiber = Fiber::init_call((**c).clone(), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    if let Some(tags) = ii_tags {
                        fiber = fiber.with_ii_tags(Arc::clone(tags));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::Lambda(l) if l.captures.is_empty() => {
                    let span = l.index_span(0);
                    let mut fiber = Fiber::init_call(Closure::wrap(Arc::clone(l)), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    if let Some(tags) = ii_tags {
                        fiber = fiber.with_ii_tags(Arc::clone(tags));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::Builtin(_) | Data::PartialBuiltin(_) | Data::Keyword(_) | Data::Set(_) => {
                    let span = Span::point(&Source::source("<host>"), 0);
                    let mut fiber = Fiber::init_call_value(func_clone.clone(), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    if let Some(tags) = ii_tags {
                        fiber = fiber.with_ii_tags(Arc::clone(tags));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::HostFn(hf) => {
                    debit_one_step(s_steps, cancel_flag, "HostFn")?;
                    let res = hf.invoke(arg).map_err(|msg| {
                        cancel_flag.store(true, Ordering::Release);
                        HostError::Runtime(Trace::error(
                            "HostFn",
                            &msg,
                            vec![Span::point(&Source::source("<host>"), 0)],
                        ))
                    })?;
                    if let Some(sm) = s_mem {
                        if let Err(e) = charge_shared_data_bytes(&res, sm) {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(e);
                        }
                    }
                    res
                }
                Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {
                    debit_one_step(s_steps, cancel_flag, "Label")?;
                    let res = Data::label(lbl.0.clone(), arg);
                    if let Some(sm) = s_mem {
                        if let Err(e) = charge_shared_data_bytes(&res, sm) {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(e);
                        }
                    }
                    res
                }
                _ => unreachable!(),
            };
            local_out.push(raw);
        }
        Ok(local_out)
    };

    // Cap OS worker count to <= 256 and execute inline when workers == 1 (zero spawn cost).
    let workers = max_threads.clamp(1, 256).min(serialized.len());
    // MED-1: Charge an explicit step penalty per spawned OS worker thread so
    // repeated tiny `Par-Map` loops cannot amplify OS thread-creation CPU cost.
    const THREAD_SPAWN_STEP_PENALTY: usize = 256;
    let res: Result<Vec<Data>, HostError> = if workers == 1 {
        run_chunk(
            func,
            serialized,
            shared_steps.as_ref(),
            shared_mem.as_ref(),
            &cancel,
            1,
        )
    } else {
        let spawn_cost = workers.saturating_mul(THREAD_SPAWN_STEP_PENALTY);
        let spawn_budget_ok = if let Some(ref ss) = shared_steps {
            let mut cur = ss.load(Ordering::Acquire);
            loop {
                if cur < spawn_cost {
                    break false;
                }
                match ss.compare_exchange_weak(
                    cur,
                    cur - spawn_cost,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => break true,
                    Err(actual) => cur = actual,
                }
            }
        } else {
            true
        };
        if !spawn_budget_ok {
            Err(HostError::Runtime(Trace::error(
                "Budget",
                "Parallel thread-spawn step budget exceeded",
                vec![],
            )))
        } else {
            let chunk_size = serialized.len().div_ceil(workers);
            let mut chunks: Vec<Vec<Data>> = Vec::with_capacity(workers);
            let mut iter = serialized.into_iter();
            while chunks.len() < workers {
                let chunk: Vec<Data> = iter.by_ref().take(chunk_size).collect();
                if chunk.is_empty() {
                    break;
                }
                chunks.push(chunk);
            }
            let actual_workers = chunks.len().max(1);

            enum ChunkTask<'s> {
                Spawned(std::thread::ScopedJoinHandle<'s, Result<Vec<Data>, HostError>>),
                Inline(Result<Vec<Data>, HostError>),
            }

            std::thread::scope(|s| {
                let mut tasks: Vec<ChunkTask<'_>> = Vec::with_capacity(chunks.len());
                for chunk in chunks {
                    let func_clone = func.clone();
                    let s_steps = shared_steps.clone();
                    let s_mem = shared_mem.clone();
                    let cancel_flag = Arc::clone(&cancel);
                    let builder = std::thread::Builder::new();
                    // Move `chunk` only if thread creation succeeds; on OS thread
                    // limit (EAGAIN/ENOMEM), run inline instead of panicking host.
                    let fallback_box = Arc::new(std::sync::Mutex::new(Some(chunk)));
                    let worker_box = Arc::clone(&fallback_box);
                    let func_for_thread = func_clone.clone();
                    let s_steps_t = s_steps.clone();
                    let s_mem_t = s_mem.clone();
                    let cancel_t = Arc::clone(&cancel_flag);
                    match builder.spawn_scoped(s, move || {
                        // HIGH-5: Catch any worker panic inside the thread so
                        // `std::thread::scope` never re-panics or double-panics
                        // the host process when multiple workers fail.
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let my_chunk = worker_box
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .take()
                                .unwrap_or_default();
                            run_chunk(
                                &func_for_thread,
                                my_chunk,
                                s_steps_t.as_ref(),
                                s_mem_t.as_ref(),
                                &cancel_t,
                                actual_workers,
                            )
                        })) {
                            Ok(res) => res,
                            Err(_) => {
                                cancel_t.store(true, Ordering::Release);
                                Err(HostError::Runtime(Trace::error(
                                    "Parallel",
                                    "Worker thread panicked during parallel worker execution",
                                    vec![],
                                )))
                            }
                        }
                    }) {
                        Ok(handle) => tasks.push(ChunkTask::Spawned(handle)),
                        Err(_) => {
                            let my_chunk = fallback_box
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .take()
                                .unwrap_or_default();
                            tasks.push(ChunkTask::Inline(run_chunk(
                                &func_clone,
                                my_chunk,
                                s_steps.as_ref(),
                                s_mem.as_ref(),
                                &cancel_flag,
                                actual_workers,
                            )));
                        }
                    }
                }
                let mut out = Vec::new();
                let mut first_err: Option<HostError> = None;
                // HIGH-5: Always join EVERY spawned worker before returning
                // so no unjoined panicked handle can trigger a scope abort.
                for task in tasks {
                    let part = match task {
                        ChunkTask::Spawned(h) => match h.join() {
                            Ok(r) => r,
                            Err(_) => {
                                cancel.store(true, Ordering::Release);
                                Err(HostError::Runtime(Trace::error(
                                    "Parallel",
                                    "Worker thread panicked during parallel worker execution",
                                    vec![],
                                )))
                            }
                        },
                        ChunkTask::Inline(r) => r,
                    };
                    match part {
                        Ok(v) if first_err.is_none() => out.extend(v),
                        Ok(_) => {}
                        Err(e) => {
                            // Prefer Budget/Resource errors over secondary sibling cancellation errors.
                            let is_cancel = matches!(
                                &e,
                                HostError::Runtime(t) if t.kind() == "Parallel" && t.to_string().contains("cancelled")
                            );
                            if first_err.is_none()
                                || (!is_cancel
                                    && matches!(&first_err, Some(HostError::Runtime(t)) if t.kind() == "Parallel"))
                            {
                                first_err = Some(e);
                            }
                        }
                    }
                }
                if let Some(err) = first_err {
                    return Err(err);
                }
                Ok(out)
            })
        }
    };

    // Always report consumed steps & bytes (on BOTH Ok and Err) so failing
    // `Par-Map` invocations inside `defer` chains cannot amplify budgets.
    let consumed_steps = match (step_budget, shared_steps.as_ref()) {
        (Some(init), Some(rem)) => init.saturating_sub(rem.load(Ordering::Acquire)),
        _ => safety_steps,
    };
    let consumed_bytes = match (memory_budget, shared_mem.as_ref()) {
        (Some(init), Some(rem)) => init.saturating_sub(rem.load(Ordering::Acquire)),
        _ => 0,
    };
    (res, consumed_steps, consumed_bytes)
}

#[cfg(test)]
mod r2_h5_tests {
    use super::*;

    #[test]
    fn r2_h5_check_par_safety_meters_primitive_scalars_and_bounds_work_queue() {
        let dummy_fn = Data::Unit;

        // 1. Large `List<Int>` under `step_budget = Some(1)` must halt with BudgetExceeded
        //    instead of scanning all scalars unticked.
        let big_ints = Data::list((0..200_000i64).map(Data::Integer).collect());
        let (chk_ints, steps_ints) = check_par_safety(&dummy_fn, &[big_ints], Some(1));
        assert!(matches!(chk_ints, ParSafetyCheck::BudgetExceeded));
        assert!(steps_ints >= 1);

        // 2. Large `List<List<()>>` (non-shallow inner lists of 17 units) under
        //    `step_budget = Some(1)` must halt with BudgetExceeded before queueing.
        let inner = Data::list(vec![Data::Unit; 17]);
        let big_nested = Data::list(vec![inner.clone(); 50_000]);
        let (chk_nested, steps_nested) = check_par_safety(&dummy_fn, &[big_nested], Some(1));
        assert!(matches!(chk_nested, ParSafetyCheck::BudgetExceeded));
        assert!(steps_nested >= 1);

        // 3. Unbounded `step_budget = None` with > MAX_VISITS distinct compound items
        //    must bound `work.len()` and return `InputTooDeep` instead of unbounded OOM.
        let huge_nested = Data::list(vec![inner; 260_000]);
        let (chk_oom, _) = check_par_safety(&dummy_fn, &[huge_nested], None);
        assert!(matches!(chk_oom, ParSafetyCheck::InputTooDeep));
    }

    #[test]
    fn r3_h5_check_par_safety_caches_and_meters_lambda_mutated_captures() {
        use crate::common::{
            lambda::{Captured, Lambda},
            opcode::Opcode,
        };

        let mut big_code = Vec::with_capacity(65_540);
        for _ in 0..16_384 {
            big_code.push(Opcode::Con as u8);
            big_code.extend_from_slice(&0u16.to_le_bytes());
            big_code.push(Opcode::Del as u8);
        }
        big_code.push(Opcode::Con as u8);
        big_code.extend_from_slice(&0u16.to_le_bytes());
        big_code.push(Opcode::Return as u8);

        let big_lam = Arc::new(Lambda {
            decls: 0,
            arity: 1,
            code: big_code,
            spans: Vec::new(),
            constants: vec![Data::Unit],
            captures: Vec::new(),
        });

        // 1. Repeated `Data::Closure(big_lam_closure)` handles under tight budget
        //    must halt promptly with `BudgetExceeded`.
        let big_lam_closure = Box::new(Closure::wrap(big_lam.clone()));
        let repeated_same = vec![Data::Closure(big_lam_closure); 16_384];
        let (chk_same_tight, steps_same_tight) =
            check_par_safety(&Data::Unit, &repeated_same, Some(10));
        assert!(matches!(chk_same_tight, ParSafetyCheck::BudgetExceeded));
        assert!(steps_same_tight >= 1);

        // 2. Under sufficient budget, 16,384 closures sharing one huge `Arc<Lambda>`
        //    must finish quickly as `Clean` because `visited_lambdas` caches
        //    `mutated_captures_budgeted` per `Arc<Lambda>` pointer instead of
        //    re-decoding 64 KiB bytecode 16,384 times.
        let (chk_same_ok, _) = check_par_safety(&Data::Unit, &repeated_same, Some(50_000));
        assert!(matches!(chk_same_ok, ParSafetyCheck::Clean));

        // 3. Closure mutating a capture via `SaveCap` must still be rejected as `SharedMutOrCont`.
        let mut mut_code = Vec::new();
        mut_code.push(Opcode::Con as u8);
        mut_code.extend_from_slice(&0u16.to_le_bytes());
        mut_code.push(Opcode::SaveCap as u8);
        mut_code.extend_from_slice(&0u16.to_le_bytes());
        mut_code.push(Opcode::Return as u8);
        let mut_lam = Arc::new(Lambda {
            decls: 0,
            arity: 1,
            code: mut_code,
            spans: Vec::new(),
            constants: vec![Data::Unit],
            captures: vec![Captured::Local(0)],
        });
        let mut_closure = Data::Closure(Box::new(Closure::wrap(mut_lam)));
        let (chk_mut, _) = check_par_safety(&mut_closure, &[Data::Integer(1)], Some(10_000));
        assert!(matches!(chk_mut, ParSafetyCheck::SharedMutOrCont));
    }

    #[test]
    fn r4_m3_check_par_safety_meters_and_dedups_rec_group_scans() {
        use crate::common::{
            lambda::{Captured, Lambda},
            opcode::Opcode,
            sync::lock_unpoisoned,
            RecGroup,
        };

        let mut pure_code = Vec::new();
        pure_code.push(Opcode::Con as u8);
        pure_code.extend_from_slice(&0u16.to_le_bytes());
        pure_code.push(Opcode::Return as u8);
        let pure_lam = Arc::new(Lambda {
            decls: 0,
            arity: 1,
            code: pure_code,
            spans: Vec::new(),
            constants: vec![Data::Unit],
            captures: Vec::new(),
        });

        // 1. Huge `RecGroup` (50,000 slots) under `step_budget = Some(1)` must
        //    halt immediately with `BudgetExceeded` before cloning all slots.
        let huge_grp = RecGroup::new(50_000);
        {
            let mut slots = lock_unpoisoned(&huge_grp.slots);
            for slot in slots.iter_mut() {
                *slot = Some(Data::Integer(42));
            }
        }
        let mut huge_cl = Closure::wrap(pure_lam.clone());
        huge_cl.rec_groups.push(huge_grp);
        let (chk_tight, steps_tight) =
            check_par_safety(&Data::Closure(Box::new(huge_cl)), &[Data::Unit], Some(1));
        assert!(matches!(chk_tight, ParSafetyCheck::BudgetExceeded));
        assert!(steps_tight >= 1);

        // 2. 2,000 closures sharing one 2,000-slot `RecGroup` must scan the
        //    group once (`visited_full_groups`) in O(M) rather than O(M^2).
        let shared_grp = RecGroup::new(2_000);
        {
            let mut slots = lock_unpoisoned(&shared_grp.slots);
            for slot in slots.iter_mut() {
                *slot = Some(Data::Closure(Box::new(Closure::wrap(pure_lam.clone()))));
            }
        }
        let mut cl_template = Closure::wrap(pure_lam.clone());
        cl_template.rec_groups.push(shared_grp);
        let many_closures = vec![Data::Closure(Box::new(cl_template)); 2_000];
        let (chk_linear, steps_linear) =
            check_par_safety(&Data::Unit, &many_closures, Some(20_000));
        assert!(matches!(chk_linear, ParSafetyCheck::Clean));
        assert!(
            steps_linear < 5_000,
            "R4-M3: expected linear O(M) rec_group steps, got {}",
            steps_linear
        );

        // 3. Shared `RecGroup` containing a capture-mutating closure must still
        //    be caught as `SharedMutOrCont`.
        let mut mut_code = Vec::new();
        mut_code.push(Opcode::Con as u8);
        mut_code.extend_from_slice(&0u16.to_le_bytes());
        mut_code.push(Opcode::SaveCap as u8);
        mut_code.extend_from_slice(&0u16.to_le_bytes());
        mut_code.push(Opcode::Return as u8);
        let mut_lam = Arc::new(Lambda {
            decls: 0,
            arity: 1,
            code: mut_code,
            spans: Vec::new(),
            constants: vec![Data::Unit],
            captures: vec![Captured::Local(0)],
        });
        let mut_grp = RecGroup::new(4);
        RecGroup::store_stripped(&mut_grp, 2, Data::Closure(Box::new(Closure::wrap(mut_lam))));
        let mut holder = Closure::wrap(pure_lam);
        holder.rec_groups.push(mut_grp);
        let (chk_mut, _) =
            check_par_safety(&Data::Closure(Box::new(holder)), &[Data::Unit], Some(10_000));
        assert!(matches!(chk_mut, ParSafetyCheck::SharedMutOrCont));
    }

    #[test]
    fn wave12a_par_list_slice_accounting_and_safety_alignment() {
        use crate::common::{HostFnHandle, ListSlice};
        use std::sync::atomic::{AtomicUsize, Ordering};

        // 1. `charge_shared_data_bytes` on `Owned`: charges elements + heap backing.
        let owned = Data::List(ListSlice::new(vec![
            Data::string("x".repeat(1024)),
            Data::Integer(1),
        ]));
        let mem_owned = AtomicUsize::new(8192);
        charge_shared_data_bytes(&owned, &mem_owned).expect("owned list fits in 8 KiB");
        let used_owned = 8192 - mem_owned.load(Ordering::Acquire);
        assert_eq!(
            used_owned,
            core::mem::size_of::<Data>() + 2 * core::mem::size_of::<Data>() + 1024
        );

        // 2. `charge_shared_data_bytes` on `SliceSmall`: must charge hidden backing
        //    bytes outside the visible slice window and deduplicate multiple views.
        let backing = ListSlice::new(vec![
            Data::string("y".repeat(2048)),
            Data::Integer(10),
            Data::Integer(20),
        ]);
        let small_slice = backing.slice_with_alloc(1, 2).0;
        drop(backing);
        let tight_small = AtomicUsize::new(512);
        let err_small = charge_shared_data_bytes(&Data::List(small_slice.clone()), &tight_small)
            .expect_err("SliceSmall pinning hidden 2 KiB string must trip 512-byte budget");
        assert!(matches!(err_small, HostError::Runtime(t) if t.kind() == "Resource"));
        assert_eq!(tight_small.load(Ordering::Acquire), 512);

        let roomy_small = AtomicUsize::new(8192);
        let dup_slices = Data::tuple(vec![
            Data::List(small_slice.clone()),
            Data::List(small_slice),
        ]);
        charge_shared_data_bytes(&dup_slices, &roomy_small)
            .expect("two slices sharing one backing fit in 8 KiB");
        let used_dup = 8192 - roomy_small.load(Ordering::Acquire);
        let expected_dup = core::mem::size_of::<Data>()
            + 2 * core::mem::size_of::<Data>()
            + 3 * core::mem::size_of::<Data>()
            + 2048;
        assert_eq!(
            used_dup, expected_dup,
            "shared SliceSmall backing must be billed once rather than twice"
        );

        // 3. `charge_shared_data_bytes` on `SliceLarge` (`LargeListSlice`):
        //    distinct descriptors over the same window are each billed once while
        //    cloned descriptors and the shared backing are deduplicated.
        let large_backing = ListSlice::new(vec![
            Data::Integer(1),
            Data::Integer(2),
            Data::Integer(3),
            Data::Integer(4),
        ]);
        let distinct_count = 12usize;
        let large_views: Vec<Data> = (0..distinct_count)
            .map(|_| Data::List(large_backing.slice_large_for_test(1, 3)))
            .collect();
        drop(large_backing);
        let desc_bytes = match &large_views[0] {
            Data::List(ls) => ls.large_descriptor_bytes(),
            _ => unreachable!(),
        };
        assert!(desc_bytes > 0);
        let mut tuple_elems = Vec::with_capacity(distinct_count + 1);
        tuple_elems.extend(large_views.iter().cloned());
        tuple_elems.push(large_views[0].clone());
        let large_tuple = Data::tuple(tuple_elems);

        let expected_large = core::mem::size_of::<Data>()
            + (distinct_count + 1) * core::mem::size_of::<Data>()
            + 4 * core::mem::size_of::<Data>()
            + distinct_count * desc_bytes;
        let roomy_large = AtomicUsize::new(expected_large + 4096);
        charge_shared_data_bytes(&large_tuple, &roomy_large)
            .expect("SliceLarge views fit in roomy budget");
        let used_large = (expected_large + 4096) - roomy_large.load(Ordering::Acquire);
        assert_eq!(used_large, expected_large);

        let tight_large = AtomicUsize::new(expected_large - desc_bytes);
        let err_large = charge_shared_data_bytes(&large_tuple, &tight_large)
            .expect_err("tight budget missing one LargeListSlice descriptor must fail");
        assert!(matches!(err_large, HostError::Runtime(t) if t.kind() == "Resource"));
        assert_eq!(tight_large.load(Ordering::Acquire), expected_large - desc_bytes);

        // 4. `check_par_safety` walks `backing_slice()` for `Owned`, `SliceSmall`
        //    (both shallow <= 16 and wide > 16), and `SliceLarge`, catching hidden
        //    impure handles outside the visible slice window.
        let impure = Data::HostFn(HostFnHandle::new_impure("impure", Ok));
        let owned_unsafe = Data::List(ListSlice::new(vec![impure.clone(), Data::Integer(1)]));
        let (chk_owned, _) = check_par_safety(&Data::Unit, &[owned_unsafe], Some(10_000));
        assert_eq!(chk_owned, ParSafetyCheck::SharedMutOrCont);

        // Shallow backing (len 3 <= 16): visible slice `[1]` hides `impure` at index 0.
        let shallow_backing = ListSlice::new(vec![impure.clone(), Data::Integer(1), Data::Integer(2)]);
        let shallow_small = Data::List(shallow_backing.slice_with_alloc(1, 2).0);
        let (chk_shallow_small, _) = check_par_safety(&Data::Unit, &[shallow_small], Some(10_000));
        assert_eq!(chk_shallow_small, ParSafetyCheck::SharedMutOrCont);

        // Wide backing (len 32 > 16): visible slice `[1..30]` hides `impure` at index 0.
        let mut wide_elems = vec![Data::Integer(7); 32];
        wide_elems[0] = impure;
        let wide_backing = ListSlice::new(wide_elems);
        let wide_small = Data::List(wide_backing.slice_with_alloc(1, 30).0);
        let wide_large = Data::List(wide_backing.slice_large_for_test(1, 5));
        let (chk_wide_small, _) = check_par_safety(&Data::Unit, &[wide_small], Some(10_000));
        assert_eq!(chk_wide_small, ParSafetyCheck::SharedMutOrCont);
        let (chk_wide_large, _) = check_par_safety(&Data::Unit, &[wide_large], Some(10_000));
        assert_eq!(chk_wide_large, ParSafetyCheck::SharedMutOrCont);

        // 5. Many overlapping clean slices over one 2,000-element backing deduplicate
        //    by `backing_ptr()` in O(N) instead of O(slices * N).
        let clean_backing = ListSlice::new((0..2_000i64).map(Data::Integer).collect());
        let overlapping: Vec<Data> = (0..500)
            .map(|i| Data::List(clean_backing.slice_with_alloc(i, 1_500 + i).0))
            .collect();
        let (chk_clean, steps_clean) = check_par_safety(&Data::Unit, &overlapping, Some(10_000));
        assert_eq!(chk_clean, ParSafetyCheck::Clean);
        assert!(
            steps_clean < 200,
            "overlapping slices over one backing must deduplicate in O(N), used {} steps",
            steps_clean
        );
    }
}

