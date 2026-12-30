use alloc::{collections::VecDeque, sync::Weak};

use crate::{
    common::{
        Closure, RecGroup, Upvalue, UpvalueCell,
        drain_drop_stack, ContinuationHandle, Data, RecordData,
        effect::Effect,
        lambda::{Captured, Lambda},
        opcode::Opcode,
        regex::{CompiledGrammar, RegexRuntimeError},
        Span,
        sync::lock_unpoisoned,
    },
    compat::*,
    vm::{slot::Slot, stack::Stack, trace::Trace},
};

mod builtins;
mod effects;
pub(crate) mod json;
mod ops;

/// Default maximum non-tail call-frame depth before a [`Fiber`] raises a clean
/// stack-overflow [`Trace`] instead of exhausting host memory.
pub const DEFAULT_MAX_FRAMES: usize = 1024;

/// Hard reentrancy cap across Rust `HostFn` callbacks <-> VM `Host::call_fn`
/// invocations so mutually recursive host/guest callbacks raise a clean
/// `StackOverflow` trace instead of overflowing the native Rust call stack.
#[cfg(feature = "std")]
pub const MAX_HOST_CALLBACK_REENTRANCY: usize = 32;

#[cfg(feature = "std")]
std::thread_local! {
    static HOST_CALLBACK_DEPTH: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

pub(crate) struct HostCallbackReentrancyGuard {
    #[cfg(feature = "std")]
    _active: (),
}

impl Drop for HostCallbackReentrancyGuard {
    fn drop(&mut self) {
        #[cfg(feature = "std")]
        HOST_CALLBACK_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

pub(crate) fn enter_host_callback_reentrancy(
    span: impl FnOnce() -> Span,
) -> Result<HostCallbackReentrancyGuard, Trace> {
    #[cfg(feature = "std")]
    {
        let next = HOST_CALLBACK_DEPTH.with(|d| {
            let cur = d.get();
            if cur >= MAX_HOST_CALLBACK_REENTRANCY {
                None
            } else {
                d.set(cur + 1);
                Some(cur + 1)
            }
        });
        if next.is_none() {
            return Err(Trace::error(
                "StackOverflow",
                &format!(
                    "Host callback reentrancy limit ({}) exceeded",
                    MAX_HOST_CALLBACK_REENTRANCY
                ),
                vec![span()],
            ));
        }
        Ok(HostCallbackReentrancyGuard { _active: () })
    }
    #[cfg(not(feature = "std"))]
    {
        let _ = span;
        Ok(HostCallbackReentrancyGuard {})
    }
}

/// Maximum number of consecutive host [`ResumeSignal::RaiseCondition`]
/// re-entries without normal execution progress (`Value`, `InvokeRestart`,
/// in-script `resume`/`restart`, or an aborting handler returning a value).
/// Guards against infinite `rearm_declined_prompts()` / host `on_condition`
/// ping-pong loops even under an unbudgeted [`Host::new`](crate::Host::new).
pub const MAX_CONSECUTIVE_HOST_RAISES: usize = 128;

/// Control signal fed into a suspended [`Fiber`] via [`Fiber::resume_signal`].
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq)]
pub enum ResumeSignal {
    /// Normal value resumption (e.g. `resume 42`).
    Value(Data),
    /// Lisp-style restart invocation targeting a live `restart` scope on the
    /// suspended stack (e.g. `invoke-restart ("use-value", 0)`).
    InvokeRestart(String, Data),
    /// Signals a Lisp-style serious condition directly at the suspended effect
    /// site (dispatched first to live in-script `on-raise` / `handle` blocks
    /// with active `restart`s intact, and bubbling out to `Host::on_condition`
    /// if unhandled in-script).
    ///
    /// Note on static effect rows: `RaiseCondition` is injected dynamically by
    /// the host handler of an effect `E` already in the caller's `can ...` row,
    /// rather than adding `Condition` to `E`'s static effect row automatically.
    /// Pure functions (empty effect row) cannot trigger `on_effect_signal` or
    /// its `RaiseCondition`.
    RaiseCondition(Data),
}

impl ResumeSignal {
    /// Constructs a [`ResumeSignal::Value`] from a typed [`Inject`](crate::common::Inject) value.
    pub fn value<T: crate::common::Inject>(val: T) -> Self {
        ResumeSignal::Value(T::serialize(val))
    }

    /// Constructs a [`ResumeSignal::RaiseCondition`] carrying the canonical
    /// `(:ns/tag, payload)` tuple matched by KikkoScript `on-raise` arms and
    /// [`Effect::condition_tag_and_payload`](crate::common::effect::Effect::condition_tag_and_payload).
    /// Pass `tag` without the leading `:` (for example `"vault/not-found"`).
    pub fn raise_condition<T: crate::common::Inject>(
        tag: impl Into<crate::common::SharedString>,
        payload: T,
    ) -> Self {
        ResumeSignal::RaiseCondition(Data::tuple(vec![
            Data::keyword(tag),
            T::serialize(payload),
        ]))
    }

    /// Constructs a [`ResumeSignal::InvokeRestart`] targeting `name` (without
    /// leading `:`) with a serialized [`Inject`](crate::common::Inject) payload.
    pub fn invoke_restart<T: crate::common::Inject>(name: impl Into<String>, arg: T) -> Self {
        ResumeSignal::InvokeRestart(name.into(), T::serialize(arg))
    }
}

/// Self-contained, 0-based relocatable continuation stack slice captured when
/// an algebraic effect or condition crosses an in-language `handle` delimiter.
///
/// Splicing this segment back onto *any* executing [`Fiber`] restores the
/// suspended frames, `defer` cleanups, and nested `handle`/`restart` prompts in
/// O(segment length) with zero trampoline `Lambda` or child `Fiber` allocation.
#[derive(Debug)]
struct StackSegment {
    closure: Closure,
    ip: usize,
    frames: Vec<usize>,
    suspended: Vec<crate::vm::slot::Suspend>,
    slots: Vec<Slot>,
    frame_exits: Vec<FrameExit>,
    prompts: Vec<Prompt>,
}

/// One-shot delimited continuation state stored inside [`ContinuationHandle`].
struct Continuation {
    segment: StackSegment,
    dispatch: Closure,
    span: Span,
    /// Exact original effect/condition (including active `restarts`) so
    /// `decline ()` and handler fallthrough forward it losslessly.
    original_effect: Effect,
    /// Preserved per-prompt host `RaiseCondition` re-arm count carried across
    /// `decline ()` so inner `warn` or local `handle`/`restart` blocks inside a
    /// declining arm cannot reset the ping-pong guard.
    raise_rearms: usize,
}

#[derive(Debug)]
struct FrameExit {
    /// 0-based index into `stack.frames` owning these cleanups (`frame_depth =
    /// stack.frame_depth() - 1`). Sparse and strictly ascending across
    /// `Fiber::frame_exits`, matching `Prompt::base_frame`.
    frame_depth: usize,
    /// LIFO cleanup closures registered by `defer` in this call frame.
    defers: Vec<(Closure, Span)>,
    /// Stack of `defers.len()` watermarks pushed by `Opcode::EnterDeferScope`
    /// and popped by `Opcode::ExitDeferScope` for lexical block-scoped `defer`.
    defer_scopes: Vec<usize>,
    /// If this frame is an active `handle` dispatch closure, tracks its
    /// suspended continuation segment so aborting without calling `resume` /
    /// `invoke-restart` / `decline` still runs the segment's pending `defer`s.
    owned_cont: Option<ContinuationHandle>,
}

#[derive(Debug)]
enum CleanupItem {
    /// A registered `defer` closure to execute.
    Defer(Closure, Span),
    /// A handler's suspended continuation segment; expanded lazily in-place
    /// AFTER the handler's own `defer` closures have run and dropped any
    /// captured `k` references, preserving exact LIFO order across nested
    /// handlers and restarts.
    AbortedCont(ContinuationHandle),
}

#[derive(Debug)]
enum CleanupFinish {
    /// Finished frame cleanups during `Opcode::Return`; discard `locals`, pop
    /// the exiting frame, and deliver `val` to the restored caller frame.
    FinishReturn { val: Data, locals: usize },
    /// Finished root-frame cleanups right before top-level completion.
    CompleteRoot(Data),
    /// Finished aborted inner-segment cleanups before entering a `restart` arm.
    EnterRestart { dispatch: Closure, arg: Data },
    /// Finished block-scoped `defer` cleanups during `Opcode::ExitDeferScope`;
    /// push the block result `Data` back onto the stack and continue executing
    /// the enclosing frame.
    ResumeBlock(Data),
    /// Finished all pending cleanups during error unwinding.
    PropagateError(Trace),
}

/// Unified stack-delimiting prompt installed directly on a single [`Fiber`]'s
/// call stack for `handle`, `restart`, and `defer` cleanup scopes.
#[derive(Debug)]
struct Prompt {
    /// Index in `stack.frames` of the delimiting frame. Every frame strictly
    /// above `base_frame` belongs to this prompt's dynamic extent.
    base_frame: usize,
    kind: PromptKind,
}

#[derive(Debug)]
enum PromptKind {
    Handler {
        dispatch: Closure,
        span: Span,
        /// `true` while an inner handler called `decline ()`, causing the
        /// current yield to bypass this handler on its way outward. Reset to
        /// `false` as soon as an outer handler/host resumes.
        declined: bool,
        /// Counts consecutive times this prompt was re-armed after declining
        /// solely due to a host [`ResumeSignal::RaiseCondition`]. Reset only
        /// when real progress resumes or unwinds this prompt.
        raise_rearms: usize,
    },
    Restart {
        names: Vec<String>,
        dispatch: Closure,
    },
    Cleanup {
        /// Remaining cleanups in pop order (next to execute is at `.last()`).
        remaining: Vec<CleanupItem>,
        finish: CleanupFinish,
    },
    /// Pending trailing arguments for an over-applied `CallN` / `TailCallN`.
    /// When the intermediate call returns (or a yielded effect resumes) with a
    /// callable value, this prompt pops and iteratively dispatches the
    /// remaining arguments onto that returned callable.
    OverApply {
        remaining_argc: u8,
        tail_locals: Option<usize>,
    },
    /// Active iterative post-order reduction state over an arena-allocated
    /// [`FlatCst`](crate::common::regex::FlatCst) for `actions Name for Grammar`.
    GrammarReduce(Box<builtins::GrammarReduceState>),
}

/// Result of advancing a [`Fiber`] until it either completes or raises an
/// algebraic [`Effect`] to its host scheduler.
#[non_exhaustive]
#[derive(Debug, PartialEq)]
pub enum Step {
    Done(Data),
    Effect(Effect),
}

enum Tick {
    Continue,
    Yield(Effect),
    Done(Data),
}

/// Cold out-of-line exit payload for [`Fiber::step`]. Boxing the rare
/// yield/done/error path keeps `Result<(), Box<StepStop>>` at 8 bytes
/// (returned in a single register with null-pointer niche for `Ok(())`),
/// eliminating ~100-byte `Result<Tick, Trace>` copies on every VM instruction.
enum StepStop {
    Yield(Effect),
    Done(Data),
    Error(Trace),
}

#[cold]
#[inline(never)]
fn step_stop_err(trace: Trace) -> Box<StepStop> {
    Box::new(StepStop::Error(trace))
}

#[inline(always)]
fn step_from_unit(res: Result<(), Trace>) -> Result<(), Box<StepStop>> {
    match res {
        Ok(()) => Ok(()),
        Err(trace) => Err(step_stop_err(trace)),
    }
}

#[inline(always)]
fn step_from_tick(res: Result<Tick, Trace>) -> Result<(), Box<StepStop>> {
    match res {
        Ok(Tick::Continue) => Ok(()),
        other => step_from_tick_cold(other),
    }
}

#[cold]
#[inline(never)]
fn step_from_tick_cold(res: Result<Tick, Trace>) -> Result<(), Box<StepStop>> {
    match res {
        Ok(Tick::Continue) => Ok(()),
        Ok(Tick::Yield(effect)) => Err(Box::new(StepStop::Yield(effect))),
        Ok(Tick::Done(val)) => Err(Box::new(StepStop::Done(val))),
        Err(trace) => Err(Box::new(StepStop::Error(trace))),
    }
}

/// Per-fiber sandbox resource limits (frame depth, instruction steps, and heap
/// growth bytes).
#[derive(Debug)]
struct SandboxBudgets {
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    allocated_bytes: usize,
}

impl Default for SandboxBudgets {
    fn default() -> Self {
        SandboxBudgets {
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            allocated_bytes: 0,
        }
    }
}

/// Shared atomic budgets and cancellation state attached only to `Host::with_par`
/// worker fibers. Stored behind `Option<Box<_>>` so single-threaded fibers pay
/// only 8 bytes instead of 5 inline fields.
#[cfg(feature = "std")]
#[derive(Debug, Default)]
struct ParallelBudget {
    shared_mem_budget: Option<Arc<std::sync::atomic::AtomicUsize>>,
    shared_step_budget: Option<Arc<std::sync::atomic::AtomicUsize>>,
    shared_step_workers: usize,
    active_op_lease: usize,
    shared_cancel: Option<Arc<std::sync::atomic::AtomicBool>>,
}

const MAX_LAMBDA_MUT_CACHE_ENTRIES: usize = 256;
const UNBUDGETED_MUT_SCAN_MAX_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug)]
enum LambdaMutMask {
    AllPure,
    AllMut,
    Mask(Arc<[bool]>),
}

type LambdaMutMaskEntry = (Weak<Lambda>, LambdaMutMask);

/// Bounded per-fiber weak-keyed cache of static lambda mutability masks
/// (`AllPure` / `AllMut` avoid slice allocations on pure or fail-closed
/// lambdas). Keyed by live `Weak<Lambda>` pointer identity to prevent ABA
/// collisions across freed lambdas.
#[derive(Debug, Default)]
struct LambdaMutCache {
    locals: HashMap<usize, LambdaMutMaskEntry>,
    captures: HashMap<usize, LambdaMutMaskEntry>,
}

/// A `Fiber` executes bytecode lambda closures.
/// (That's a mouthful - think bytecode + some context).
/// Fiber initialization overhead is tiny,
/// and each Fiber's state is self-contained,
/// so more than one can be spawned—and moved safely across Rust threads (`Send`)—if needed.
#[derive(Debug)]
pub struct Fiber {
    pub(crate) closure: Closure,
    pub(crate) stack: Stack,
    pub(crate) ip: usize,
    awaiting_effect: bool,
    /// Defers allocating the root frame's `decls` local slots until execution
    /// begins so configured `step_budget` and `memory_budget` apply before
    /// allocating crafted `.kkb` root frames with up to 65,535 locals.
    root_decls_pending: bool,
    /// High-water mark of allocated `Slot` entries in `self.stack.stack` so
    /// stack growth is billed against `memory_budget` without overcharging
    /// normal frame reuse.
    stack_high_water_slots: usize,
    /// Counts consecutive host `ResumeSignal::RaiseCondition` re-entries without
    /// execution progress to prevent unbounded `rearm_declined_prompts()` /
    /// `on_condition` ping-pong even when `step_budget` is `None`.
    consecutive_host_raises: usize,
    prompts: Vec<Prompt>,
    frame_exits: Vec<FrameExit>,
    budgets: SandboxBudgets,
    #[cfg(feature = "std")]
    parallel: Option<Box<ParallelBudget>>,
    /// Weak handles to every `Upvalue::Strong` cell allocated by this fiber so
    /// [`Drop`] can deterministically break and reclaim isolated `mut` closure
    /// `Arc` reference cycles without touching cells that escaped to the host.
    allocated_upvalues: Vec<Weak<UpvalueCell>>,
    /// Watermark triggering lazy compaction of dead `Weak<UpvalueCell>` entries
    /// in `allocated_upvalues` so long-running fibers stay bounded in memory.
    upvalue_compact_threshold: usize,
    /// Bounded per-fiber weak cache of verified immutable grammar records ->
    /// compiled bytecode grammars or static left-recursion errors (O(1) hit,
    /// zero ABA), bounded both by entry count and aggregate compiled byte cap.
    grammar_lr_cache: VecDeque<GrammarLrCacheEntry>,
    grammar_lr_cache_bytes: usize,
    /// Optional host-owned shared weak-keyed LRU cache of compiled grammars
    /// reused across fibers spawned by the same [`Host`](crate::Host).
    host_grammar_cache: Option<Arc<crate::common::sync::Lock<HostGrammarCache>>>,
    /// Optional host-registered custom `.ii` tagged literal registry forwarded
    /// into `ii-parse` (`std.ii.parse`).
    ii_tags: Option<Arc<crate::ii::TagRegistry>>,
    /// Lazily allocated bounded per-fiber cache of static `mutated_locals` and
    /// `mutated_captures` masks for `Capture` and `Closure` upvalue tainting.
    lambda_mut_cache: Option<Box<LambdaMutCache>>,
}

type GrammarLrCacheEntry = (
    Weak<RecordData>,
    Result<Arc<CompiledGrammar>, RegexRuntimeError>,
    usize,
);

/// Maximum number of live compiled grammars retained in a shared [`HostGrammarCache`].
pub(crate) const HOST_GRAMMAR_CACHE_MAX_ENTRIES: usize = 32;

/// Maximum aggregate compiled footprint (bytes) retained in a shared [`HostGrammarCache`].
pub(crate) const HOST_GRAMMAR_CACHE_MAX_BYTES: usize = 16 * 1024 * 1024;

/// Bounded, `#![no_std]`-compatible weak-keyed LRU cache of compiled grammars
/// owned by [`Host`](crate::Host) and shared across its fibers and parallel workers.
///
/// Entries are keyed strictly by live `Weak<RecordData>` pointer identity
/// (`strong_count() > 0` and `Weak::as_ptr == Arc::as_ptr`), guaranteeing zero
/// ABA pointer collisions and deterministic reclamation once the host drops a
/// grammar record.
#[derive(Debug, Default)]
pub(crate) struct HostGrammarCache {
    entries: VecDeque<GrammarLrCacheEntry>,
    total_bytes: usize,
}

impl HostGrammarCache {
    pub(crate) fn new() -> Self {
        HostGrammarCache {
            entries: VecDeque::new(),
            total_bytes: 0,
        }
    }

    pub(crate) fn prune_dead(&mut self) {
        let mut kept_bytes = 0usize;
        self.entries.retain(|(w, _, bytes)| {
            let alive = w.strong_count() > 0;
            if alive {
                kept_bytes = kept_bytes.saturating_add(*bytes);
            }
            alive
        });
        self.total_bytes = kept_bytes;
    }

    pub(crate) fn get(
        &mut self,
        rec: &Arc<RecordData>,
    ) -> Option<Result<Arc<CompiledGrammar>, RegexRuntimeError>> {
        self.prune_dead();
        let idx = self
            .entries
            .iter()
            .position(|(w, _, _)| w.as_ptr() == Arc::as_ptr(rec))?;
        let cached = self.entries[idx].1.clone();
        if idx + 1 < self.entries.len() {
            if let Some(entry) = self.entries.remove(idx) {
                self.entries.push_back(entry);
            }
        }
        Some(cached)
    }

    pub(crate) fn insert(
        &mut self,
        rec: &Arc<RecordData>,
        entry: Result<Arc<CompiledGrammar>, RegexRuntimeError>,
        entry_bytes: usize,
    ) {
        self.prune_dead();
        if entry_bytes > HOST_GRAMMAR_CACHE_MAX_BYTES {
            return;
        }
        if let Some(idx) = self
            .entries
            .iter()
            .position(|(w, _, _)| w.as_ptr() == Arc::as_ptr(rec))
        {
            if idx + 1 < self.entries.len() {
                if let Some(existing) = self.entries.remove(idx) {
                    self.entries.push_back(existing);
                }
            }
            return;
        }
        while self.entries.len() >= HOST_GRAMMAR_CACHE_MAX_ENTRIES
            || self.total_bytes.saturating_add(entry_bytes) > HOST_GRAMMAR_CACHE_MAX_BYTES
        {
            let Some((_, _, evicted_bytes)) = self.entries.pop_front() else {
                break;
            };
            self.total_bytes = self.total_bytes.saturating_sub(evicted_bytes);
        }
        self.entries
            .push_back((Arc::downgrade(rec), entry, entry_bytes));
        self.total_bytes = self.total_bytes.saturating_add(entry_bytes);
    }

    pub(crate) fn len_pruned(&mut self) -> usize {
        self.prune_dead();
        self.entries.len()
    }

    pub(crate) fn bytes_pruned(&mut self) -> usize {
        self.prune_dead();
        self.total_bytes
    }
}

pub(crate) const MAX_DATA_ESTIMATE_NODES: usize = 250_000;

pub(crate) enum DataHeapEstimateError {
    BytesExceeded(usize),
    NodeLimitExceeded,
}

/// Estimates the approximate heap footprint of `val` against a remaining byte
/// budget and node cap, deduplicating shared `Arc` DAG subgraphs via
/// `heap_identity` and `ListSlice` descriptor/backing pointers while failing
/// closed before expanding traversal worklists.
pub(crate) fn estimate_data_heap_bytes(
    val: &Data,
    initial_bytes: usize,
    remaining: usize,
    dedup_after: usize,
) -> Result<usize, DataHeapEstimateError> {
    enum Work<'a> {
        Borrowed(&'a Data),
        Owned(Data),
    }

    let mut bytes = initial_bytes;
    if bytes > remaining {
        return Err(DataHeapEstimateError::BytesExceeded(bytes));
    }

    let mut stack: Vec<Work<'_>> = vec![Work::Borrowed(val)];
    let mut visited: usize = 0;
    let mut seen: Option<HashSet<(u8, usize, usize)>> = None;
    let mut seen_cells: HashSet<u64> = HashSet::new();
    let mut seen_groups: HashSet<u64> = HashSet::new();
    let mut seen_list_backings: HashSet<usize> = HashSet::new();

    macro_rules! charge_or_fail {
        ($delta:expr) => {{
            let delta: usize = $delta;
            match bytes.checked_add(delta) {
                Some(next) if next <= remaining => {
                    bytes = next;
                }
                other => {
                    return Err(DataHeapEstimateError::BytesExceeded(
                        other.unwrap_or(usize::MAX),
                    ));
                }
            }
        }};
    }

    macro_rules! check_node_cap {
        ($adding:expr) => {{
            let adding: usize = $adding;
            if visited
                .saturating_add(stack.len())
                .saturating_add(adding)
                > MAX_DATA_ESTIMATE_NODES
            {
                return Err(DataHeapEstimateError::NodeLimitExceeded);
            }
        }};
    }

    macro_rules! push_group {
        ($grp:expr) => {{
            let grp: &RecGroup = $grp;
            if seen_groups.insert(grp.id()) {
                let guard = lock_unpoisoned(&grp.slots);
                let slot_count = guard.len();
                charge_or_fail!(core::mem::size_of::<RecGroup>().saturating_add(
                    slot_count.saturating_mul(core::mem::size_of::<Option<Data>>()),
                ));
                check_node_cap!(slot_count);
                let mut pushed = 0usize;
                for v in guard.iter().flatten() {
                    stack.push(Work::Owned(v.clone()));
                    pushed += 1;
                }
                // Count empty `None` slots against `visited` so many sparse
                // `RecGroup`s cannot scan unbounded slots under the node cap.
                visited = visited.saturating_add(slot_count.saturating_sub(pushed));
            }
        }};
    }

    while let Some(item) = stack.pop() {
        let node: &Data = match &item {
            Work::Borrowed(d) => d,
            Work::Owned(d) => d,
        };
        visited += 1;
        if visited > MAX_DATA_ESTIMATE_NODES {
            return Err(DataHeapEstimateError::NodeLimitExceeded);
        }
        if let Data::List(ls) = node {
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
                for elem in backing {
                    stack.push(Work::Owned(elem.clone()));
                }
            }
            continue;
        }
        if visited > dedup_after {
            if let Some(id) = node.heap_identity() {
                if !seen.get_or_insert_with(HashSet::new).insert(id) {
                    continue;
                }
            }
        }
        match node {
            Data::String(s) | Data::Keyword(s) | Data::Kind(s) => {
                charge_or_fail!(s.heap_backing_bytes());
            }
            Data::Bytes(b) => {
                charge_or_fail!(b.heap_backing_bytes());
            }
            Data::SecretBytes(s) => {
                charge_or_fail!(s.len());
            }
            Data::FloatArray(v) => {
                charge_or_fail!(v.len().saturating_mul(core::mem::size_of::<f64>()));
            }
            Data::Regex(rx) => {
                charge_or_fail!(rx.source().len().saturating_add(core::mem::size_of::<Data>()));
            }
            Data::Rat(_) => {
                charge_or_fail!(core::mem::size_of::<crate::common::Rat>());
            }
            Data::UserData(_) => {
                charge_or_fail!(64);
            }
            Data::HostFn(hf) => {
                let captured = hf.captured_args();
                charge_or_fail!(64usize.saturating_add(
                    captured
                        .len()
                        .saturating_mul(core::mem::size_of::<Data>()),
                ));
                check_node_cap!(captured.len());
                for arg in captured {
                    stack.push(Work::Owned(arg.clone()));
                }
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
                    )
                    .saturating_add(
                        c.rec_groups
                            .len()
                            .saturating_mul(core::mem::size_of::<Arc<RecGroup>>()),
                    ));
                check_node_cap!(c.partial_args.len());
                for arg in &c.partial_args {
                    stack.push(Work::Owned(arg.clone()));
                }
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            if seen_cells.insert(cell.id()) {
                                charge_or_fail!(core::mem::size_of::<UpvalueCell>());
                                if let Some(v) = lock_unpoisoned(&cell.slot).clone() {
                                    check_node_cap!(1);
                                    stack.push(Work::Owned(v));
                                }
                            }
                        }
                        Upvalue::WeakGroup { group, .. } => {
                            if let Some(strong) = group.upgrade() {
                                push_group!(&strong);
                            }
                        }
                    }
                }
                check_node_cap!(c.rec_groups.len());
                for grp in &c.rec_groups {
                    push_group!(grp);
                }
            }
            Data::Label(lbl) => {
                charge_or_fail!(lbl.0.len().saturating_add(core::mem::size_of::<Data>()));
                check_node_cap!(1);
                stack.push(Work::Owned(lbl.1.clone()));
            }
            Data::Tuple(t) => {
                charge_or_fail!(t.len().saturating_mul(core::mem::size_of::<Data>()));
                check_node_cap!(t.len());
                for elem in t.iter() {
                    stack.push(Work::Owned(elem.clone()));
                }
            }
            Data::List(_) => unreachable!("Data::List handled above"),
            Data::Record(rec) => {
                charge_or_fail!(rec.len().saturating_mul(core::mem::size_of::<Data>() + 24));
                check_node_cap!(rec.len());
                for (k, v) in rec.iter() {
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
                for elem in s.iter() {
                    stack.push(Work::Owned(elem.clone()));
                }
            }
            Data::PartialBuiltin(pb) => {
                charge_or_fail!(pb
                    .args()
                    .len()
                    .saturating_add(2)
                    .saturating_mul(core::mem::size_of::<Data>()));
                check_node_cap!(pb.args().len());
                for elem in pb.args() {
                    stack.push(Work::Owned(elem.clone()));
                }
            }
            _ => {}
        }
    }
    Ok(bytes)
}

#[cfg(feature = "std")]
fn claim_atomic_steps(budget: &std::sync::atomic::AtomicUsize, want: usize) -> usize {
    use std::sync::atomic::Ordering;
    let mut cur = budget.load(Ordering::Acquire);
    loop {
        if cur == 0 {
            return 0;
        }
        let take = cur.min(want);
        match budget.compare_exchange_weak(cur, cur - take, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => return take,
            Err(actual) => cur = actual,
        }
    }
}

// Core interpreter loop, initialization, and helper functions.
impl Fiber {
    /// Initialize a new Fiber.
    /// To run the Fiber, a lambda must be passed to it through `run`.
    pub fn init(closure: Closure) -> Fiber {
        let stack = Stack::init();
        let stack_high_water_slots = stack.stack.len();
        Fiber {
            closure,
            stack,
            ip: 0,
            awaiting_effect: false,
            root_decls_pending: true,
            stack_high_water_slots,
            consecutive_host_raises: 0,
            prompts: Vec::new(),
            frame_exits: Vec::new(),
            budgets: SandboxBudgets::default(),
            #[cfg(feature = "std")]
            parallel: None,
            allocated_upvalues: Vec::new(),
            upvalue_compact_threshold: 256,
            grammar_lr_cache: VecDeque::new(),
            grammar_lr_cache_bytes: 0,
            host_grammar_cache: None,
            ii_tags: None,
            lambda_mut_cache: None,
        }
    }

    #[cfg(feature = "std")]
    #[inline]
    fn parallel_mut(&mut self) -> &mut ParallelBudget {
        self.parallel
            .get_or_insert_with(|| Box::new(ParallelBudget {
                shared_step_workers: 1,
                ..ParallelBudget::default()
            }))
    }

    /// Registers freshly cloned `UpvalueCell` weak handles (for example from
    /// offline `EffectTrace` replay) so `Fiber::Drop` reclaims any isolated
    /// cyclic `mut` closures deterministically.
    pub(crate) fn track_frozen_upvalues(&mut self, cells: Vec<Weak<UpvalueCell>>) {
        if cells.is_empty() {
            return;
        }
        if self.allocated_upvalues.len().saturating_add(cells.len())
            >= self.upvalue_compact_threshold
        {
            self.allocated_upvalues.retain(|w| w.strong_count() > 0);
            self.upvalue_compact_threshold = self
                .allocated_upvalues
                .len()
                .saturating_add(cells.len())
                .saturating_mul(2)
                .max(256);
        }
        self.allocated_upvalues.extend(cells);
    }

    #[inline]
    fn track_upvalue(&mut self, upvalue: &Upvalue, newly_allocated: bool) -> Result<(), Trace> {
        if !newly_allocated {
            return Ok(());
        }
        if let Upvalue::Strong(cell) = upvalue {
            self.charge_bytes(core::mem::size_of::<UpvalueCell>())?;
            if self.allocated_upvalues.len() >= self.upvalue_compact_threshold {
                self.allocated_upvalues.retain(|w| w.strong_count() > 0);
                self.upvalue_compact_threshold =
                    self.allocated_upvalues.len().saturating_mul(2).max(256);
            }
            self.allocated_upvalues.push(Arc::downgrade(cell));
        }
        Ok(())
    }

    /// Charges step budget for initializing/clearing `decls` local slots and
    /// charges `memory_budget` for any new `Stack` high-water-mark growth
    /// before allocating frame slots on the heap.
    #[inline]
    pub(super) fn charge_frame_decls(
        &mut self,
        decls: usize,
        discard_slots: usize,
        extra_slots: usize,
    ) -> Result<(), Trace> {
        self.charge_work_steps(decls)?;
        let target_len = self
            .stack
            .stack
            .len()
            .saturating_sub(discard_slots)
            .saturating_add(decls)
            .saturating_add(extra_slots);
        if target_len > self.stack_high_water_slots {
            let delta = target_len - self.stack_high_water_slots;
            self.charge_bytes(delta.saturating_mul(core::mem::size_of::<Slot>()))?;
            self.stack_high_water_slots = target_len;
        }
        Ok(())
    }

    /// Charges proportional VM step budget for `O(N)` / `O(N log N)` builtin
    /// work (`units / 64` steps), preventing single-step CPU amplification on
    /// large strings, lists, byte buffers, maps, and sets.
    #[inline]
    pub(super) fn charge_work_steps(&mut self, units: usize) -> Result<(), Trace> {
        let cost = units / 64;
        if cost == 0 {
            return Ok(());
        }
        if let Some(ref mut remaining) = self.budgets.step_budget {
            if *remaining < cost {
                #[cfg(feature = "std")]
                if let Some(shared) = self
                    .parallel
                    .as_deref()
                    .and_then(|p| p.shared_step_budget.as_ref())
                {
                    let need = (cost - *remaining).max(2048);
                    let claimed = claim_atomic_steps(shared, need);
                    *remaining = remaining.saturating_add(claimed);
                }
            }
            if *remaining < cost {
                *remaining = 0;
                return Err(Trace::error(
                    "Budget",
                    "Fiber exceeded its configured instruction step budget during collection/string operation",
                    vec![self.current_span()],
                ));
            }
            *remaining -= cost;
        }
        Ok(())
    }

    /// Deducts 1 instruction step from this fiber's optional step budget (used
    /// when a host re-enters the fiber via [`ResumeSignal::RaiseCondition`] so
    /// an infinite host condition re-raise loop cannot bypass `step_budget`).
    #[inline]
    pub(super) fn charge_single_step(&mut self) -> Result<(), Trace> {
        if let Some(ref mut remaining) = self.budgets.step_budget {
            if *remaining == 0 {
                #[cfg(feature = "std")]
                if let Some(shared) = self
                    .parallel
                    .as_deref()
                    .and_then(|p| p.shared_step_budget.as_ref())
                {
                    let claimed = claim_atomic_steps(shared, 2048);
                    *remaining = remaining.saturating_add(claimed);
                }
            }
            if *remaining == 0 {
                return Err(Trace::error(
                    "Budget",
                    "Fiber exceeded its configured instruction step budget",
                    vec![self.current_span()],
                ));
            }
            *remaining -= 1;
        }
        Ok(())
    }

    /// Configures the maximum non-tail call-frame depth for this [`Fiber`].
    pub fn with_max_frames(mut self, max_frames: usize) -> Self {
        self.budgets.max_frames = max_frames;
        self
    }

    /// Attaches a host-registered custom `.ii` [`TagRegistry`](crate::ii::TagRegistry)
    /// used by `ii-parse` (`std.ii.parse`) executed on this [`Fiber`].
    pub fn with_ii_tags(mut self, tags: Arc<crate::ii::TagRegistry>) -> Self {
        self.ii_tags = Some(tags);
        self
    }

    /// Attaches a host-owned shared weak-keyed [`HostGrammarCache`] so repeated
    /// grammar parses across fibers share compiled bytecode and LTM-DFA tables.
    pub(crate) fn with_grammar_cache(
        mut self,
        cache: Arc<crate::common::sync::Lock<HostGrammarCache>>,
    ) -> Self {
        self.host_grammar_cache = Some(cache);
        self
    }

    /// Configures an optional VM instruction step budget for this [`Fiber`].
    /// If exhausted, execution halts cleanly with a runtime `Budget` [`Trace`].
    pub fn with_step_budget(mut self, budget: usize) -> Self {
        self.budgets.step_budget = Some(budget);
        self
    }

    /// Returns the remaining instruction step budget, if one was configured.
    pub fn remaining_step_budget(&self) -> Option<usize> {
        #[cfg(feature = "std")]
        if let Some(shared) = self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_step_budget.as_ref())
        {
            return Some(
                self.budgets
                    .step_budget
                    .unwrap_or(0)
                    .saturating_add(shared.load(std::sync::atomic::Ordering::Acquire)),
            );
        }
        self.budgets.step_budget
    }

    /// Returns `(has_outer_cap, step_budget)` for a bounded builtin matcher
    /// (`regex-*` / `grammar-*`). Under parallel shared budgets, atomically
    /// leases a fair chunk from `shared_step_budget` upfront so `T` concurrent
    /// workers can never multiply the shared step budget by `T`.
    #[inline]
    pub(super) fn take_op_step_budget(&mut self, default: usize) -> (bool, usize) {
        #[cfg(feature = "std")]
        if let Some(ref mut par) = self.parallel {
            if let Some(ref shared) = par.shared_step_budget {
                let local = self.budgets.step_budget.unwrap_or(0);
                let rem_shared = shared.load(std::sync::atomic::Ordering::Acquire);
                let workers = par.shared_step_workers.max(1);
                let want = (rem_shared / workers)
                    .max(2048)
                    .min(rem_shared)
                    .min(default.saturating_sub(local));
                let leased = if want > 0 {
                    claim_atomic_steps(shared, want)
                } else {
                    0
                };
                let total = local.saturating_add(leased);
                self.budgets.step_budget = Some(total);
                par.active_op_lease = leased;
                return (true, total);
            }
        }
        match self.budgets.step_budget {
            Some(rem) => (true, rem),
            None => (false, default),
        }
    }

    /// Commits steps spent by a bounded builtin matcher (`initial - after`)
    /// back to local budget and immediately refunds any unused atomic lease
    /// back to `shared_step_budget`.
    #[inline]
    pub(super) fn commit_op_step_budget(&mut self, initial: usize, after: usize) {
        let spent = initial.saturating_sub(after);
        if let Some(ref mut local) = self.budgets.step_budget {
            *local = local.saturating_sub(spent);
            #[cfg(feature = "std")]
            if let Some(ref mut par) = self.parallel {
                if par.active_op_lease > 0 {
                    if let Some(ref shared) = par.shared_step_budget {
                        let refund = (*local).min(par.active_op_lease);
                        *local -= refund;
                        if refund > 0 {
                            shared.fetch_add(refund, std::sync::atomic::Ordering::AcqRel);
                        }
                    }
                    par.active_op_lease = 0;
                }
            }
        }
    }

    /// Returns the remaining heap allocation budget in bytes, if one was configured.
    pub fn remaining_memory_budget(&self) -> Option<usize> {
        #[cfg(feature = "std")]
        if let Some(shared) = self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_mem_budget.as_ref())
        {
            return Some(shared.load(std::sync::atomic::Ordering::Acquire));
        }
        self.budgets
            .memory_budget
            .map(|limit| limit.saturating_sub(self.budgets.allocated_bytes))
    }

    /// Debits steps and bytes consumed by parallel child workers from this
    /// parent fiber's remaining budgets.
    #[cfg(feature = "std")]
    pub(crate) fn debit_parent_budgets(&mut self, steps: usize, bytes: usize) {
        if let Some(ref mut sb) = self.budgets.step_budget {
            *sb = sb.saturating_sub(steps);
        }
        self.budgets.allocated_bytes = self.budgets.allocated_bytes.saturating_add(bytes);
    }

    /// Configures an optional cumulative heap allocation budget (in bytes) for
    /// this [`Fiber`]. Guards against exponential string/list/map OOM bombs
    /// that can allocate gigabytes within a tiny instruction step budget.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.budgets.memory_budget = Some(bytes);
        self
    }

    /// Attaches a shared atomic remaining-bytes budget for parallel worker fibers.
    #[cfg(feature = "std")]
    pub(crate) fn with_shared_memory_budget(
        mut self,
        shared: Arc<std::sync::atomic::AtomicUsize>,
    ) -> Self {
        self.budgets.memory_budget = Some(shared.load(std::sync::atomic::Ordering::Relaxed));
        self.parallel_mut().shared_mem_budget = Some(shared);
        self
    }

    /// Charges `bytes` against this fiber's optional memory budget, returning
    /// a clean `Resource` [`Trace`] if the limit would be exceeded.
    #[inline]
    pub(super) fn charge_bytes(&mut self, bytes: usize) -> Result<(), Trace> {
        if bytes == 0 {
            return Ok(());
        }
        #[cfg(feature = "std")]
        if let Some(shared) = self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_mem_budget.as_ref())
        {
            use std::sync::atomic::Ordering;
            let mut cur = shared.load(Ordering::Relaxed);
            loop {
                if bytes > cur {
                    return Err(Trace::error(
                        "Resource",
                        &format!(
                            "Parallel memory budget exceeded ({} bytes requested, {} bytes remaining)",
                            bytes, cur
                        ),
                        vec![self.current_span()],
                    ));
                }
                match shared.compare_exchange_weak(
                    cur,
                    cur - bytes,
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        self.budgets.allocated_bytes =
                            self.budgets.allocated_bytes.saturating_add(bytes);
                        return Ok(());
                    }
                    Err(actual) => cur = actual,
                }
            }
        }
        if let Some(limit) = self.budgets.memory_budget {
            let next = match self.budgets.allocated_bytes.checked_add(bytes) {
                Some(n) if n <= limit => n,
                other => {
                    let req = other.unwrap_or(usize::MAX);
                    return Err(Trace::error(
                        "Resource",
                        &format!(
                            "Memory budget exceeded ({} bytes requested, limit {} bytes)",
                            req, limit
                        ),
                        vec![self.current_span()],
                    ));
                }
            };
            self.budgets.allocated_bytes = next;
        }
        Ok(())
    }

    /// Charges the approximate heap footprint of a host-injected [`Data`] value
    /// (such as a `ReadFile` response string or `HostFn` return value) against
    /// this fiber's memory budget. Deduplicates shared `Arc` DAG nodes and fails
    /// closed with a `Resource` error before expanding traversal worklists if
    /// inspection exceeds the configured memory budget or `MAX_DATA_ESTIMATE_NODES`.
    pub fn charge_host_value(&mut self, val: &Data) -> Result<(), Trace> {
        let Some(limit) = self.budgets.memory_budget else {
            return Ok(());
        };
        let remaining = self.remaining_memory_budget().unwrap_or(0);
        match estimate_data_heap_bytes(val, 0, remaining, 256) {
            Ok(bytes) => self.charge_bytes(bytes),
            Err(DataHeapEstimateError::BytesExceeded(req)) => {
                if req > remaining {
                    self.charge_bytes(req)
                } else {
                    Err(Trace::error(
                        "Resource",
                        &format!(
                            "Memory budget exceeded (allocation accounting overflow, limit {} bytes)",
                            limit
                        ),
                        vec![self.current_span()],
                    ))
                }
            }
            Err(DataHeapEstimateError::NodeLimitExceeded) => Err(Trace::error(
                "Resource",
                &format!(
                    "Host value exceeded maximum node inspection limit ({} nodes)",
                    MAX_DATA_ESTIMATE_NODES
                ),
                vec![self.current_span()],
            )),
        }
    }

    /// Builds a fresh [`Fiber`] ready to call `callee(arg)` via a 3-instruction
    /// trampoline (`Con arg`, `Con callee`, `Call`).
    pub fn init_call(callee: Closure, arg: Data, call_span: Span) -> Fiber {
        Self::init_call_value(Data::Closure(Box::new(callee)), arg, call_span)
    }

    /// Builds a fresh [`Fiber`] ready to call any first-class callable [`Data`]
    /// (`Closure`, `HostFn`, `Builtin`, `ProtocolMethod`) with `arg`.
    pub fn init_call_value(callee: Data, arg: Data, call_span: Span) -> Fiber {
        let mut trampoline = Lambda::empty();
        let callee_idx = trampoline.constants.len();
        trampoline.constants.push(callee);
        let arg_idx = trampoline.constants.len();
        trampoline.constants.push(arg);

        trampoline.emit_span(&call_span);
        trampoline.emit(Opcode::Con);
        trampoline.emit_u16(callee_idx as u16);
        trampoline.emit(Opcode::Con);
        trampoline.emit_u16(arg_idx as u16);
        trampoline.emit(Opcode::Call);

        Fiber::init(Closure::wrap(Arc::new(trampoline)))
    }

    /// Invokes `callee` with `arg` under strict frame, step, and memory caps,
    /// returning both the result value and the number of VM steps consumed.
    pub fn call_closure_bounded_with_steps(
        callee: Closure,
        arg: Data,
        call_span: Span,
        max_frames: usize,
        step_budget: usize,
        memory_budget: usize,
    ) -> Result<(Data, usize), Trace> {
        let mut fiber = Fiber::init_call(callee, arg, call_span)
            .with_max_frames(max_frames)
            .with_step_budget(step_budget)
            .with_memory_budget(memory_budget);
        let val = fiber.eval()?;
        let used = step_budget.saturating_sub(fiber.remaining_step_budget().unwrap_or(0));
        Ok((val, used))
    }

    /// Cold bytecode error constructor shared by all zero-panic checked readers.
    #[cold]
    #[inline(never)]
    pub(super) fn bytecode_err(&self, msg: &str) -> Trace {
        Trace::error("Bytecode", msg, vec![self.current_span()])
    }

    #[cold]
    #[inline(never)]
    pub(super) fn arith_err(&self, msg: &str) -> Trace {
        Trace::error("Arithmetic", msg, vec![self.current_span()])
    }

    #[cold]
    #[inline(never)]
    pub(super) fn ref_err(&self, msg: &str) -> Trace {
        Trace::error("Reference", msg, vec![self.current_span()])
    }

    #[cold]
    #[inline(never)]
    pub(super) fn stack_overflow_err(&self) -> Trace {
        Trace::error(
            "StackOverflow",
            &format!(
                "Maximum call stack depth ({}) exceeded",
                self.budgets.max_frames
            ),
            vec![self.current_span()],
        )
    }

    #[cold]
    #[inline(never)]
    pub(super) fn budget_err(&self, msg: &str) -> Trace {
        Trace::error("Budget", msg, vec![self.current_span()])
    }

    /// Restores a popped [`Suspend`] frame, skipping `Closure` assignment/drop
    /// when `suspend.closure` is `None` (same-closure self-recursive return).
    #[inline(always)]
    pub(super) fn restore_suspend(&mut self, suspend: crate::vm::slot::Suspend) {
        self.ip = suspend.ip;
        if let Some(cl) = suspend.closure {
            self.closure = cl;
        }
    }

    /// Ensures the topmost suspended frame (if any) stores an explicit
    /// `Some(Closure)` before a non-self tail call replaces `self.closure`.
    #[inline(always)]
    pub(super) fn materialize_top_suspend(&mut self) {
        if let Some(top) = self.stack.suspended.last_mut() {
            if top.closure.is_none() {
                top.closure = Some(self.closure.clone());
            }
        }
    }

    /// Checked `u8` operand read (zero panics even on unverified bytecode).
    #[inline(always)]
    pub(super) fn read_u8(&self, offset: usize) -> Result<u8, Trace> {
        match self.closure.lambda.code.get(offset) {
            Some(&b) => Ok(b),
            None => Err(self.bytecode_err("Unexpected end of bytecode stream")),
        }
    }

    /// Checked little-endian `u16` operand read using a single slice-pattern check.
    #[inline(always)]
    pub(super) fn read_u16(&self, offset: usize) -> Result<u16, Trace> {
        match self.closure.lambda.code.get(offset..) {
            Some(&[b0, b1, ..]) => Ok(u16::from_le_bytes([b0, b1])),
            _ => Err(self.bytecode_err("Unexpected end of bytecode stream")),
        }
    }

    /// Checked little-endian `u32` operand read using a single slice-pattern check.
    #[inline(always)]
    pub(super) fn read_u32(&self, offset: usize) -> Result<u32, Trace> {
        match self.closure.lambda.code.get(offset..) {
            Some(&[b0, b1, b2, b3, ..]) => Ok(u32::from_le_bytes([b0, b1, b2, b3])),
            _ => Err(self.bytecode_err("Unexpected end of bytecode stream")),
        }
    }

    /// Checked constant pool access.
    #[inline(always)]
    pub(super) fn const_at(&self, index: usize) -> Result<&Data, Trace> {
        self.closure
            .lambda
            .constants
            .get(index)
            .ok_or_else(|| self.bytecode_err("Constant index out of bounds"))
    }

    /// Checked capture upvalue access.
    #[inline(always)]
    pub(super) fn capture_at(&self, index: usize) -> Result<&Upvalue, Trace> {
        self.closure
            .captures
            .get(index)
            .ok_or_else(|| self.bytecode_err("Capture index out of bounds"))
    }

    /// Checked local variable load.
    #[inline(always)]
    pub(super) fn load_local_val(&self, index: usize) -> Result<Data, Trace> {
        match self.stack.local_data(index) {
            Ok(Some(data)) => Ok(data),
            Ok(None) => Err(self.ref_err("Variable accessed before initialization")),
            Err(()) => Err(self.bytecode_err("Local index out of bounds")),
        }
    }

    /// Checked local variable move (Vaporization FBIP CoW preservation).
    #[inline(always)]
    pub(super) fn move_local_val(&mut self, index: usize) -> Result<Data, Trace> {
        match self.stack.move_local_data(index) {
            Ok(Some(data)) => Ok(data),
            Ok(None) => Err(self.ref_err("Variable accessed before initialization")),
            Err(()) => Err(self.bytecode_err("Local index out of bounds")),
        }
    }

    /// Advances to the next instruction (for 1-byte zero-operand opcodes).
    #[inline]
    fn next(&mut self) {
        self.ip += 1;
    }

    /// Advances IP by 1, returns `Ok`. Used in 1-byte Bytecode implementations.
    #[inline]
    fn done(&mut self) -> Result<(), Trace> {
        self.next();
        Ok(())
    }

    /// Returns whether the program has terminated.
    #[cfg(feature = "std")]
    #[inline]
    fn is_terminated(&mut self) -> bool {
        self.ip >= self.closure.lambda.code.len()
    }

    #[inline]
    fn current_span(&self) -> Span {
        self.closure.lambda.index_span(self.ip)
    }

    // core interpreter loop

    /// Disassembles and interprets a single pre-fetched bytecode op.
    /// Returns an 8-byte `Result<(), Box<StepStop>>` (`Ok(())` = continue).
    #[inline(always)]
    fn step_byte(&mut self, raw: u8) -> Result<(), Box<StepStop>> {
        let Some(opcode) = Opcode::from_byte_safe(raw) else {
            return Err(step_stop_err(self.bytecode_err("Invalid opcode byte in bytecode stream")));
        };

        match opcode {
            Opcode::Con => step_from_unit(self.con()),
            Opcode::NotInit => step_from_unit(self.not_init()),
            Opcode::Del => step_from_unit(self.del()),
            Opcode::Copy => step_from_unit(self.copy_val()),
            Opcode::Capture => step_from_unit(self.capture()),
            Opcode::Save => step_from_unit(self.save()),
            Opcode::SaveCap => step_from_unit(self.save_cap()),
            Opcode::Load => step_from_unit(self.load()),
            Opcode::Move => step_from_unit(self.move_local()),
            Opcode::LoadCap => step_from_unit(self.load_cap()),
            Opcode::TakeCap => step_from_unit(self.take_cap()),
            Opcode::Call => step_from_tick(self.call()),
            Opcode::TailCall => step_from_tick(self.tail_call()),
            Opcode::CallSelf => step_from_unit(self.call_self()),
            Opcode::TailCallSelf => step_from_unit(self.tail_call_self()),
            Opcode::CallN => step_from_tick(self.call_n()),
            Opcode::TailCallN => step_from_tick(self.tail_call_n()),
            Opcode::CallSelfN => step_from_unit(self.call_self_n()),
            Opcode::TailCallSelfN => step_from_unit(self.tail_call_self_n()),
            Opcode::Return => self.return_val(),
            Opcode::Closure => step_from_unit(self.closure()),
            Opcode::Tuple => step_from_unit(self.tuple()),
            Opcode::Effect => step_from_unit(self.effect()),
            Opcode::Handler => step_from_tick(self.handler()),
            Opcode::List => step_from_unit(self.list()),
            Opcode::Record => step_from_unit(self.record()),
            Opcode::RecordUpdate => step_from_unit(self.record_update()),
            Opcode::Field => step_from_tick(self.field()),
            Opcode::FieldAt => step_from_tick(self.field_at()),
            Opcode::UnData => step_from_unit(self.un_data()),
            Opcode::UnLabel => step_from_unit(self.un_label()),
            Opcode::UnTuple => step_from_unit(self.un_tuple()),
            Opcode::UnList => step_from_unit(self.un_list()),
            Opcode::UnListSlice => step_from_unit(self.un_list_slice()),
            Opcode::UnRecord => step_from_unit(self.un_record()),
            Opcode::Add => step_from_unit(self.add()),
            Opcode::Sub => step_from_unit(self.sub()),
            Opcode::Concat => step_from_unit(self.concat()),
            Opcode::SeqConcat => step_from_unit(self.seq_concat()),
            Opcode::Neg => step_from_unit(self.neg()),
            Opcode::Mul => step_from_unit(self.mul()),
            Opcode::Div => step_from_tick(self.div()),
            Opcode::Rem => step_from_tick(self.rem()),
            Opcode::Pow => step_from_tick(self.pow()),
            Opcode::Equal => step_from_unit(self.equal()),
            Opcode::NotEqual => step_from_unit(self.not_equal()),
            Opcode::Less => step_from_unit(self.less()),
            Opcode::Greater => step_from_unit(self.greater()),
            Opcode::LessEqual => step_from_unit(self.less_equal()),
            Opcode::GreaterEqual => step_from_unit(self.greater_equal()),
            Opcode::Jump => step_from_unit(self.jump()),
            Opcode::JumpIfFalse => step_from_unit(self.jump_if_false()),
            Opcode::TryUnData => step_from_unit(self.try_un_data()),
            Opcode::TryUnLabel => step_from_unit(self.try_un_label()),
            Opcode::TryTupleLen => step_from_unit(self.try_tuple_len()),
            Opcode::TryListLen => step_from_unit(self.try_list_len()),
            Opcode::TryRecordField => step_from_unit(self.try_record_field()),
            Opcode::MatchFail => step_from_tick(self.match_fail()),
            Opcode::LoadSelf => step_from_unit(self.load_self()),
            Opcode::InitRecGroup => step_from_unit(self.init_rec_group()),
            Opcode::Raise => step_from_tick(self.raise_condition(false)),
            Opcode::Warn => step_from_tick(self.raise_condition(true)),
            Opcode::Restart => step_from_tick(self.restart()),
            Opcode::IsCondition => step_from_unit(self.is_condition()),
            Opcode::IsRecord => step_from_unit(self.is_record()),
            Opcode::Defer => step_from_unit(self.register_defer()),
            Opcode::EnterDeferScope => step_from_unit(self.enter_defer_scope()),
            Opcode::ExitDeferScope => step_from_tick(self.exit_defer_scope()),
            Opcode::LoadAdd => step_from_unit(self.load_add()),
            Opcode::LoadSub => step_from_unit(self.load_sub()),
            Opcode::MoveAdd => step_from_unit(self.move_add()),
            Opcode::MoveSub => step_from_unit(self.move_sub()),
            Opcode::LoadAddCon => step_from_unit(self.load_add_con()),
            Opcode::LoadSubCon => step_from_unit(self.load_sub_con()),
            Opcode::MoveAddCon => step_from_unit(self.move_add_con()),
            Opcode::MoveSubCon => step_from_unit(self.move_sub_con()),
            Opcode::LoadJumpIfFalse => step_from_unit(self.load_jump_if_false()),
            Opcode::LoadConEqJump => step_from_unit(self.load_con_eq_jump()),
            Opcode::LoadConLtJump => step_from_unit(self.load_con_cmp_jump(ops::CmpOp::Lt)),
            Opcode::LoadConLeJump => step_from_unit(self.load_con_cmp_jump(ops::CmpOp::Le)),
            Opcode::LoadConGtJump => step_from_unit(self.load_con_cmp_jump(ops::CmpOp::Gt)),
            Opcode::LoadConGeJump => step_from_unit(self.load_con_cmp_jump(ops::CmpOp::Ge)),
            Opcode::LoadField => step_from_tick(self.load_field()),
            Opcode::LoadFieldAt => step_from_tick(self.load_field_at()),
            Opcode::TakeField => step_from_tick(self.take_field()),
            Opcode::TakeFieldAt => step_from_tick(self.take_field_at()),
            Opcode::Noop => step_from_unit(self.done()),
            other => Err(step_stop_err(Trace::error(
                "Bytecode",
                &format!("Unsupported bytecode opcode `{:?}`", other),
                vec![self.closure.lambda.index_span(self.ip)],
            ))),
        }
    }

    fn unwind(&mut self) {
        // restore suspended callee
        let suspend = self.stack.pop_frame(); // remove the frame
        self.restore_suspend(suspend);

        // indicate failure
        self.stack.push_not_init();
    }

    fn unwind_trace(&mut self, mut trace: Trace) -> Trace {
        while self.stack.unwind_frame() {
            self.unwind();
            self.ip = self.ip.saturating_sub(1);
            trace.add_context(self.current_span());
        }
        trace
    }

    /// Advances this fiber until it completes or yields an algebraic [`Effect`].
    ///
    /// Pass `None` on initial launch, and `Some(value)` when resuming after
    /// handling a yielded [`Step::Effect`].
    pub fn resume(&mut self, input: Option<Data>) -> Result<Step, Trace> {
        self.resume_signal(input.map(ResumeSignal::Value))
    }

    /// Advances this fiber with a full [`ResumeSignal`] (supporting both value
    /// resumption and Lisp-style [`ResumeSignal::InvokeRestart`]).
    pub fn resume_signal(&mut self, input: Option<ResumeSignal>) -> Result<Step, Trace> {
        let mut pending_error: Option<Trace> = None;

        if self.awaiting_effect {
            self.awaiting_effect = false;
            let signal = input.unwrap_or(ResumeSignal::Value(Data::Unit));

            match signal {
                ResumeSignal::Value(val) => {
                    self.rearm_declined_prompts();
                    self.consecutive_host_raises = 0;
                    if let Err(trace) = self.charge_host_value(&val) {
                        pending_error = Some(trace);
                    } else {
                        match self.deliver_resume_value(val) {
                            Ok(Tick::Continue) => {}
                            Ok(Tick::Yield(effect)) => {
                                let start = self.prompts.len();
                                match self.dispatch_yield(effect, start) {
                                    Ok(Tick::Continue) => {}
                                    Ok(Tick::Yield(escaped)) => {
                                        self.awaiting_effect = true;
                                        return Ok(Step::Effect(escaped));
                                    }
                                    Ok(Tick::Done(v)) => return Ok(Step::Done(v)),
                                    Err(trace) => pending_error = Some(trace),
                                }
                            }
                            Ok(Tick::Done(v)) => return Ok(Step::Done(v)),
                            Err(trace) => pending_error = Some(trace),
                        }
                    }
                }
                ResumeSignal::InvokeRestart(name, arg) => {
                    self.rearm_declined_prompts();
                    self.consecutive_host_raises = 0;
                    match self.dispatch_restart(name, arg) {
                        Ok(Tick::Continue) => {}
                        Ok(Tick::Yield(effect)) => {
                            self.awaiting_effect = true;
                            return Ok(Step::Effect(effect));
                        }
                        Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                        Err(trace) => pending_error = Some(trace),
                    }
                }
                ResumeSignal::RaiseCondition(cond_data) => {
                    let step_err = self.charge_single_step();
                    if let Err(trace) = step_err {
                        pending_error = Some(trace);
                    } else if self.consecutive_host_raises >= MAX_CONSECUTIVE_HOST_RAISES {
                        pending_error = Some(Trace::error(
                            "Condition",
                            &format!(
                                "Exceeded maximum consecutive host RaiseCondition re-entries ({}): possible infinite condition/decline loop",
                                MAX_CONSECUTIVE_HOST_RAISES
                            ),
                            vec![self.current_span()],
                        ));
                    } else if let Err(trace) = self.rearm_declined_prompts_for_raise() {
                        pending_error = Some(trace);
                    } else if let Err(trace) = self.charge_host_value(&cond_data) {
                        pending_error = Some(trace);
                    } else {
                        self.consecutive_host_raises += 1;
                        let eff = Effect::condition(cond_data);
                        let start = self.prompts.len();
                        match self.dispatch_yield(eff, start) {
                            Ok(Tick::Continue) => {}
                            Ok(Tick::Yield(escaped)) => {
                                self.awaiting_effect = true;
                                return Ok(Step::Effect(escaped));
                            }
                            Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                            Err(trace) => pending_error = Some(trace),
                        }
                    }
                }
            }
        }

        self.drive_loop(pending_error)
    }

    /// Returns `true` when this fiber has exhausted its configured step or
    /// memory budget (or is handling a budget/resource exhaustion trace), in
    /// which case untrusted user `defer` bodies must NOT run.
    #[inline]
    fn is_budget_exhausted(&self, trace: &Trace) -> bool {
        if trace.is_uncatchable() {
            return true;
        }
        #[cfg(feature = "std")]
        if self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_cancel.as_ref())
            .is_some_and(|c| c.load(std::sync::atomic::Ordering::Acquire))
        {
            return true;
        }
        let steps_exhausted = if self.budgets.step_budget == Some(0) {
            #[cfg(feature = "std")]
            {
                self.parallel
                    .as_deref()
                    .and_then(|p| p.shared_step_budget.as_ref())
                    .is_none_or(|s| s.load(std::sync::atomic::Ordering::Acquire) == 0)
            }
            #[cfg(not(feature = "std"))]
            {
                true
            }
        } else {
            false
        };
        if steps_exhausted {
            return true;
        }
        #[cfg(feature = "std")]
        if let Some(shared_mem) = self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_mem_budget.as_ref())
        {
            return shared_mem.load(std::sync::atomic::Ordering::Acquire) == 0;
        }
        self.budgets
            .memory_budget
            .map(|limit| self.budgets.allocated_bytes >= limit)
            .unwrap_or(false)
    }

    /// Cold out-of-line handler for non-continuing [`StepStop`] outcomes inside
    /// [`Self::drive_loop`]: returns `Ok(None)` to keep stepping, `Ok(Some(step))`
    /// to return immediately from `drive_loop`, or `Err(trace)` to unwind.
    #[cold]
    #[inline(never)]
    #[allow(clippy::boxed_local)]
    fn handle_drive_step_stop(&mut self, stop: Box<StepStop>) -> Result<Option<Step>, Trace> {
        match *stop {
            StepStop::Yield(effect) => {
                let start = self.prompts.len();
                match self.dispatch_yield(effect, start) {
                    Ok(Tick::Continue) => Ok(None),
                    Ok(Tick::Yield(escaped)) => {
                        self.awaiting_effect = true;
                        Ok(Some(Step::Effect(escaped)))
                    }
                    Ok(Tick::Done(val)) => Ok(Some(Step::Done(val))),
                    Err(trace) => Err(trace),
                }
            }
            StepStop::Done(val) => Ok(Some(Step::Done(val))),
            StepStop::Error(trace) => Err(trace),
        }
    }

    /// Flat, 100% iterative single-stack interpreter loop executing bytecode,
    /// segmented continuation prompts, and LIFO `defer` cleanups without any
    /// recursive Rust calls between error unwinding and execution.
    fn drive_loop(&mut self, mut pending_error: Option<Trace>) -> Result<Step, Trace> {
        if self.root_decls_pending && pending_error.is_none() {
            let decls = self.closure.lambda.decls;
            if let Err(err) = self.charge_frame_decls(decls, 0, 0) {
                pending_error = Some(err);
            } else {
                self.stack.declare(decls);
                self.root_decls_pending = false;
            }
        }
        loop {
            if let Some(trace) = pending_error.take() {
                match self.prepare_error_with_defers(trace) {
                    Ok(Some(step)) => return Ok(step),
                    Ok(None) => {}
                    Err(unwound) => return Err(unwound),
                }
            }

            let mut step_error: Option<Trace> = None;
            while let Some(&raw) = self.closure.lambda.code.get(self.ip) {
                if let Some(ref mut remaining) = self.budgets.step_budget {
                    if *remaining == 0 {
                        step_error = Some(self.budget_err(
                            "Fiber exceeded its configured instruction step budget",
                        ));
                        break;
                    }
                    *remaining -= 1;
                }
                if let Err(stop) = self.step_byte(raw) {
                    match self.handle_drive_step_stop(stop) {
                        Ok(None) => {}
                        Ok(Some(step)) => return Ok(step),
                        Err(trace) => {
                            step_error = Some(trace);
                            break;
                        }
                    }
                }
            }

            if let Some(trace) = step_error {
                pending_error = Some(trace);
                continue;
            }

            let value = if self.stack.has_value_above_locals(self.closure.lambda.decls) {
                self.stack.pop_data()
            } else {
                Data::Unit
            };

            let mut exec_order = Vec::new();
            while let Some(exit) = self.frame_exits.pop() {
                Self::drain_frame_exit_defers(exit, &mut exec_order);
            }
            if exec_order.is_empty() {
                return Ok(Step::Done(value));
            }
            exec_order.reverse();
            match self.start_cleanup_queue(exec_order, CleanupFinish::CompleteRoot(value)) {
                Ok(Tick::Continue) => continue,
                Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                Ok(Tick::Yield(effect)) => {
                    self.awaiting_effect = true;
                    return Ok(Step::Effect(effect));
                }
                Err(trace) => return Err(trace),
            }
        }
    }

    /// Prepares error unwinding and schedules pending `defer` cleanups onto
    /// the current fiber without recursing into `drive_loop`.
    /// Returns `Ok(None)` when `drive_loop` should continue running cleanups,
    /// `Ok(Some(step))` on immediate yield/completion, or `Err(unwound)` when
    /// no cleanups remain (or when step/memory budgets are exhausted).
    fn prepare_error_with_defers(&mut self, trace: Trace) -> Result<Option<Step>, Trace> {
        let skip_defers = self.is_budget_exhausted(&trace);
        // Unwind live stack frames BEFORE draining `frame_exits` so dead
        // handler locals release their `ContinuationHandle` clones and
        // suspended-continuation `defer` cleanups run reliably.
        let unwound = self.unwind_trace(trace);
        let mut exec_order = Vec::new();
        self.drain_all_defers(&mut exec_order);
        self.frame_exits.clear();
        if skip_defers || exec_order.is_empty() {
            return Err(unwound);
        }
        exec_order.reverse();
        match self.start_cleanup_queue(exec_order, CleanupFinish::PropagateError(unwound)) {
            Ok(Tick::Continue) => Ok(None),
            Ok(Tick::Yield(effect)) => {
                self.awaiting_effect = true;
                Ok(Some(Step::Effect(effect)))
            }
            Ok(Tick::Done(val)) => Ok(Some(Step::Done(val))),
            Err(err) => Err(err),
        }
    }

    /// Unwinds the error trace and runs any pending `defer` cleanups across
    /// all live frames and prompts (innermost-first) directly on this fiber
    /// before returning `Err(trace)`.
    pub fn abort_with_defers(&mut self, trace: Trace) -> Result<Step, Trace> {
        self.awaiting_effect = false;
        self.drive_loop(Some(trace))
    }

    /// Cleanly terminates the fiber (for `std.io.exit`), unwinding all live
    /// frames and running every registered `defer` cleanup LIFO (yielding any
    /// cleanup effects such as `Term-Exit-Raw` / `Flush` to the host) before
    /// returning `Ok(Step::Done(value))`.
    pub fn exit_with_defers(&mut self, value: Data) -> Result<Step, Trace> {
        self.awaiting_effect = false;
        while self.stack.unwind_frame() {
            self.unwind();
        }
        let mut exec_order = Vec::new();
        self.drain_all_defers(&mut exec_order);
        self.frame_exits.clear();
        if exec_order.is_empty() {
            return Ok(Step::Done(value));
        }
        exec_order.reverse();
        match self.start_cleanup_queue(exec_order, CleanupFinish::CompleteRoot(value)) {
            Ok(Tick::Continue) => self.drive_loop(None),
            Ok(Tick::Done(val)) => Ok(Step::Done(val)),
            Ok(Tick::Yield(effect)) => {
                self.awaiting_effect = true;
                Ok(Step::Effect(effect))
            }
            Err(trace) => Err(trace),
        }
    }

    /// Drains sparse `exits` and `prompts` (both ascending by frame index) in
    /// exact innermost-first LIFO execution order.
    fn drain_exits_and_prompts(
        exits: &mut Vec<FrameExit>,
        prompts: &mut Vec<Prompt>,
        exec_order: &mut Vec<CleanupItem>,
    ) {
        while let Some(exit) = exits.pop() {
            let cur_frame = exit.frame_depth;
            // Every `PromptKind::Cleanup` anchored at `base_frame >= cur_frame`
            // holds cleanups from frames strictly inner to `cur_frame` (or from
            // `cur_frame`'s own already-popped exit), so drain them BEFORE
            // `cur_frame`'s outer `FrameExit`.
            while prompts
                .last()
                .is_some_and(|p| p.base_frame >= cur_frame)
            {
                if let Some(prompt) = prompts.pop() {
                    if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                        while let Some(item) = remaining.pop() {
                            exec_order.push(item);
                        }
                    }
                }
            }
            Self::drain_frame_exit_defers(exit, exec_order);
        }
        while let Some(prompt) = prompts.pop() {
            if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                while let Some(item) = remaining.pop() {
                    exec_order.push(item);
                }
            }
        }
    }

    /// Collects every pending `defer` cleanup from `self` (live frames,
    /// unconsumed handler segments, and any queued `Cleanup` prompts) in exact
    /// innermost-first execution order.
    fn drain_all_defers(&mut self, exec_order: &mut Vec<CleanupItem>) {
        Self::drain_exits_and_prompts(&mut self.frame_exits, &mut self.prompts, exec_order);
    }

    /// Collects every pending `defer` cleanup from an aborted [`StackSegment`]
    /// in exact innermost-first execution order.
    fn drain_segment_defers(mut seg: StackSegment, exec_order: &mut Vec<CleanupItem>) {
        // Clear suspended frame locals and frame headers BEFORE draining exits
        // so inner handler frames inside `seg` release their `ContinuationHandle`
        // clones (and `seg.closure` drops on return) before any `AbortedCont`
        // item inside `exec_order` is checked for `strong_count == 1`.
        seg.slots.clear();
        seg.suspended.clear();
        seg.frames.clear();
        Self::drain_exits_and_prompts(&mut seg.frame_exits, &mut seg.prompts, exec_order);
    }

    /// Drains a single frame's `defer` cleanups followed immediately by its
    /// unconsumed handler continuation handle (if any) in exact LIFO order.
    ///
    /// Deferring the `AbortedCont` expansion until AFTER the frame's own
    /// `defer` closures have run and dropped guarantees both:
    /// 1. Handler `defer`s capturing `k` release `k` before `strong_count == 1`
    ///    is tested, and
    /// 2. Nested handlers unwind in exact LIFO order (`inner_handler` ->
    ///    `inner_body` -> `outer_handler` -> `outer_body`).
    fn drain_frame_exit_defers(mut exit: FrameExit, exec_order: &mut Vec<CleanupItem>) {
        while let Some((cl, sp)) = exit.defers.pop() {
            exec_order.push(CleanupItem::Defer(cl, sp));
        }
        if let Some(handle) = exit.owned_cont.take() {
            exec_order.push(CleanupItem::AbortedCont(handle));
        }
    }

    /// Pops the next runnable `defer` closure from a pop-ordered cleanup queue,
    /// lazily expanding any unconsumed `AbortedCont` segments in place while
    /// preserving exact LIFO order and guarding `max_frames` before removal.
    fn pop_next_cleanup(
        queue: &mut Vec<CleanupItem>,
        frame_depth: usize,
        max_frames: usize,
        span: impl FnOnce() -> Span,
    ) -> Result<Option<Closure>, Trace> {
        while let Some(item) = queue.pop() {
            match item {
                CleanupItem::Defer(cl, sp) => {
                    if frame_depth >= max_frames {
                        queue.push(CleanupItem::Defer(cl, sp));
                        return Err(Trace::error(
                            "StackOverflow",
                            &format!(
                                "Maximum call stack depth ({}) exceeded while entering defer cleanup",
                                max_frames
                            ),
                            vec![span()],
                        ));
                    }
                    return Ok(Some(cl));
                }
                CleanupItem::AbortedCont(handle) => {
                    // Only abort if no returned closure (such as `run-state` or a
                    // generator coroutine) still holds a live `resume` reference.
                    if handle.strong_count() == 1 {
                        if let Some(boxed) = handle.take_vm_box() {
                            let cont = *boxed
                                .downcast::<Continuation>()
                                .expect("ContinuationHandle must contain a Continuation");
                            let mut seg_exec = Vec::new();
                            Self::drain_segment_defers(cont.segment, &mut seg_exec);
                            for seg_item in seg_exec.into_iter().rev() {
                                queue.push(seg_item);
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Starts executing a LIFO queue (`queue.pop()` = next) of `defer` cleanup
    /// items directly on this [`Fiber`]'s stack via a [`PromptKind::Cleanup`]
    /// delimiter, running `finish` once the last cleanup returns.
    fn start_cleanup_queue(
        &mut self,
        mut queue: Vec<CleanupItem>,
        finish: CleanupFinish,
    ) -> Result<Tick, Trace> {
        let frame_depth = self.stack.frame_depth();
        let max_frames = self.budgets.max_frames;
        let next = match Self::pop_next_cleanup(&mut queue, frame_depth, max_frames, || {
            self.current_span()
        }) {
            Ok(opt) => opt,
            Err(overflow) => {
                // Preserve the entire remaining queue in `self.prompts` so
                // StackOverflow unwinding executes every pending cleanup LIFO.
                let base_frame = frame_depth - 1;
                self.prompts.push(Prompt {
                    base_frame,
                    kind: PromptKind::Cleanup {
                        remaining: queue,
                        finish,
                    },
                });
                return Err(overflow);
            }
        };
        let Some(first_closure) = next else {
            return self.complete_cleanup_finish(finish);
        };
        let base_frame = frame_depth - 1;
        self.prompts.push(Prompt {
            base_frame,
            kind: PromptKind::Cleanup {
                remaining: queue,
                finish,
            },
        });
        self.enter_closure(first_closure, Data::Unit, None)?;
        Ok(Tick::Continue)
    }

    fn complete_cleanup_finish(&mut self, finish: CleanupFinish) -> Result<Tick, Trace> {
        match finish {
            CleanupFinish::FinishReturn { val, locals } => {
                self.stack.discard(locals);
                let suspend = self.stack.pop_frame();
                self.restore_suspend(suspend);
                self.finish_return_to_frame(val)
            }
            CleanupFinish::CompleteRoot(val) => Ok(Tick::Done(val)),
            CleanupFinish::EnterRestart { dispatch, arg } => {
                self.enter_closure(dispatch, arg, None)?;
                Ok(Tick::Continue)
            }
            CleanupFinish::ResumeBlock(val) => {
                self.stack.push_data(val);
                Ok(Tick::Continue)
            }
            CleanupFinish::PropagateError(trace) => Err(trace),
        }
    }

    fn build_unhandled_effect_trace(&self, effect: &Effect) -> Trace {
        let spans = vec![self.closure.lambda.index_span(self.ip.saturating_sub(1))];
        let kind = if effect.is_condition() {
            "Condition"
        } else {
            "Effect"
        };
        Trace::error(kind, &effect.format_unhandled(), spans)
    }

    /// Runs this fiber purely without any effect handlers.
    /// Any raised effect or serious condition produces a runtime [`Trace`];
    /// advisory warnings auto-resume with `()`.
    pub fn run(&mut self) -> Result<(), Trace> {
        let val = self.eval()?;
        self.stack.push_data(val);
        Ok(())
    }

    /// Runs this fiber to completion and returns the top-of-stack result value.
    pub fn eval(&mut self) -> Result<Data, Trace> {
        self.eval_with_signal_handler(|_| None)
    }

    /// Runs a pure worker fiber while cooperatively debiting `shared_steps`
    /// in quanta of 2,048 instructions (and refilling seamlessly during
    /// `charge_work_steps` and regex/grammar builtins), respecting `shared_mem`
    /// (when attached via [`Fiber::with_shared_memory_budget`]), and halting
    /// promptly when `cancel` is signalled by a sibling worker error.
    #[cfg(feature = "std")]
    pub(crate) fn eval_shared_budget(
        mut self,
        shared_steps: Option<Arc<std::sync::atomic::AtomicUsize>>,
        cancel: Arc<std::sync::atomic::AtomicBool>,
        worker_count: usize,
    ) -> Result<Data, Trace> {
        use std::sync::atomic::Ordering;
        const STEP_QUANTUM: usize = 2048;

        {
            let par = self.parallel_mut();
            par.shared_step_budget = shared_steps.clone();
            par.shared_step_workers = worker_count.max(1);
            par.shared_cancel = Some(Arc::clone(&cancel));
        }
        if shared_steps.is_some() && self.budgets.step_budget.is_none() {
            self.budgets.step_budget = Some(0);
        }

        let refund_steps = |fiber: &mut Fiber| {
            if let Some(ref mut par) = fiber.parallel {
                if let (Some(ss), Some(rem)) = (
                    par.shared_step_budget.as_ref(),
                    fiber.budgets.step_budget.take(),
                ) {
                    if rem > 0 {
                        ss.fetch_add(rem, Ordering::AcqRel);
                    }
                }
                par.shared_step_budget = None;
                par.shared_cancel = None;
            }
        };

        let mut pending_error: Option<Trace> = None;
        loop {
            if cancel.load(Ordering::Acquire) {
                refund_steps(&mut self);
                return Err(Trace::error(
                    "Parallel",
                    "Parallel worker cancelled after sibling worker error",
                    vec![],
                ));
            }
            if let Some(trace) = pending_error.take() {
                // If the error occurred on the final step of a local quantum,
                // refill before `prepare_error_with_defers` so worker `defer`
                // cleanups still execute whenever shared steps remain.
                if !trace.is_uncatchable() && self.budgets.step_budget == Some(0) {
                    if let Some(ref ss) = shared_steps {
                        let claimed = claim_atomic_steps(ss, STEP_QUANTUM);
                        if claimed > 0 {
                            self.budgets.step_budget = Some(claimed);
                        }
                    }
                }
                match self.prepare_error_with_defers(trace) {
                    Ok(Some(Step::Done(val))) => {
                        refund_steps(&mut self);
                        return Ok(val);
                    }
                    Ok(Some(Step::Effect(eff))) => {
                        let t = self.build_unhandled_effect_trace(&eff);
                        refund_steps(&mut self);
                        return Err(t);
                    }
                    Ok(None) => {}
                    Err(unwound) => {
                        refund_steps(&mut self);
                        return Err(unwound);
                    }
                }
            }

            // Claim a quantum of steps if a shared budget is configured.
            if let Some(ref ss) = shared_steps {
                let current_rem = self.budgets.step_budget.unwrap_or(0);
                if current_rem == 0 {
                    let claimed = claim_atomic_steps(ss, STEP_QUANTUM);
                    if claimed == 0 {
                        let err = Trace::error(
                            "Budget",
                            "Parallel execution exceeded shared Fiber instruction step budget",
                            vec![self.current_span()],
                        );
                        refund_steps(&mut self);
                        return Err(err);
                    }
                    self.budgets.step_budget = Some(claimed);
                }
            }

            if self.root_decls_pending {
                let decls = self.closure.lambda.decls;
                if let Err(err) = self.charge_frame_decls(decls, 0, 0) {
                    pending_error = Some(err);
                    continue;
                }
                self.stack.declare(decls);
                self.root_decls_pending = false;
            }

            let mut step_error: Option<Trace> = None;
            let mut quantum_ran = 0usize;
            while quantum_ran < STEP_QUANTUM {
                let Some(&raw) = self.closure.lambda.code.get(self.ip) else {
                    break;
                };
                if let Some(ref mut remaining) = self.budgets.step_budget {
                    if *remaining == 0 {
                        break;
                    }
                    *remaining -= 1;
                }
                quantum_ran += 1;
                if let Err(stop) = self.step_byte(raw) {
                    match *stop {
                        StepStop::Yield(effect) => {
                            let mut pending = effect;
                            loop {
                                let start = self.prompts.len();
                                match self.dispatch_yield(pending, start) {
                                    Ok(Tick::Continue) => break,
                                    Ok(Tick::Yield(escaped)) => {
                                        if escaped.is_warning() {
                                            // Warnings auto-resume with `()` in pure workers;
                                            // re-arm declined prompts and honor `OverApply` prompts.
                                            self.rearm_declined_prompts();
                                            match self.deliver_resume_value(Data::Unit) {
                                                Ok(Tick::Continue) => break,
                                                Ok(Tick::Done(val)) => {
                                                    refund_steps(&mut self);
                                                    return Ok(val);
                                                }
                                                Ok(Tick::Yield(next_eff)) => {
                                                    pending = next_eff;
                                                }
                                                Err(trace) => {
                                                    step_error = Some(trace);
                                                    break;
                                                }
                                            }
                                        } else {
                                            step_error =
                                                Some(self.build_unhandled_effect_trace(&escaped));
                                            break;
                                        }
                                    }
                                    Ok(Tick::Done(val)) => {
                                        refund_steps(&mut self);
                                        return Ok(val);
                                    }
                                    Err(trace) => {
                                        step_error = Some(trace);
                                        break;
                                    }
                                }
                            }
                            if step_error.is_some() {
                                break;
                            }
                        }
                        StepStop::Done(val) => {
                            refund_steps(&mut self);
                            return Ok(val);
                        }
                        StepStop::Error(trace) => {
                            step_error = Some(trace);
                            break;
                        }
                    }
                }
            }

            if let Some(trace) = step_error {
                pending_error = Some(trace);
                continue;
            }
            if !self.is_terminated() {
                // Quantum slice finished; loop back to check `cancel` and claim next quantum.
                continue;
            }

            let value = if self.stack.has_value_above_locals(self.closure.lambda.decls) {
                self.stack.pop_data()
            } else {
                Data::Unit
            };
            let mut exec_order = Vec::new();
            while let Some(exit) = self.frame_exits.pop() {
                Self::drain_frame_exit_defers(exit, &mut exec_order);
            }
            if exec_order.is_empty() {
                refund_steps(&mut self);
                return Ok(value);
            }
            exec_order.reverse();
            match self.start_cleanup_queue(exec_order, CleanupFinish::CompleteRoot(value)) {
                Ok(Tick::Continue) => continue,
                Ok(Tick::Done(val)) => {
                    refund_steps(&mut self);
                    return Ok(val);
                }
                Ok(Tick::Yield(eff)) => {
                    let t = self.build_unhandled_effect_trace(&eff);
                    refund_steps(&mut self);
                    return Err(t);
                }
                Err(trace) => {
                    refund_steps(&mut self);
                    return Err(trace);
                }
            }
        }
    }

    /// Runs this fiber to completion, delegating any raised effects to `handler`.
    pub fn eval_with_handler<F>(&mut self, mut handler: F) -> Result<Data, Trace>
    where
        F: FnMut(Effect) -> Result<Data, String>,
    {
        self.eval_with_signal_handler(|eff| {
            Some(handler(eff.clone()).map(ResumeSignal::Value))
        })
    }

    /// Runs this fiber to completion, delegating raised effects, warnings, and
    /// Lisp-style conditions to `handler` with full [`ResumeSignal`] support.
    ///
    /// Returning `None` declines the effect (auto-resuming advisory warnings
    /// with `()` and turning unhandled effects/conditions into traced errors
    /// after running all registered `defer` cleanups LIFO).
    pub fn eval_with_signal_handler<F>(&mut self, mut handler: F) -> Result<Data, Trace>
    where
        F: FnMut(&mut Effect) -> Option<Result<ResumeSignal, String>>,
    {
        self.eval_with_signal_handler_dyn(&mut handler)
    }

    fn eval_with_signal_handler_dyn(
        &mut self,
        handler: &mut dyn FnMut(&mut Effect) -> Option<Result<ResumeSignal, String>>,
    ) -> Result<Data, Trace> {
        let mut step = self.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => return Ok(val),
                Step::Effect(mut effect) => match handler(&mut effect) {
                    Some(Ok(signal)) => {
                        step = self.resume_signal(Some(signal))?;
                    }
                    Some(Err(msg)) => {
                        let spans =
                            vec![self.closure.lambda.index_span(self.ip.saturating_sub(1))];
                        let kind = if effect.is_warning() {
                            "Warning"
                        } else if effect.is_condition() {
                            "Condition"
                        } else {
                            "Effect"
                        };
                        let trace = Trace::error(kind, &msg, spans);
                        step = self.abort_with_defers(trace)?;
                    }
                    None => {
                        if effect.is_warning() {
                            step = self.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                        } else {
                            let trace = self.build_unhandled_effect_trace(&effect);
                            step = self.abort_with_defers(trace)?;
                        }
                    }
                },
            }
        }
    }

    /// Load a constant and push it onto the stack (`Con <idx: u16>`).
    #[inline]
    fn con(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let data = self.const_at(index)?.clone();
        self.stack.push_data(data);
        self.ip += 3;
        Ok(())
    }

    #[inline]
    fn not_init(&mut self) -> Result<(), Trace> {
        Err(Trace::error(
            "Bytecode",
            "Opcode::NotInit cannot be executed directly",
            vec![self.current_span()],
        ))
    }

    fn available_mut_scan_ops_budget(&self) -> (usize, bool) {
        const UNBUDGETED_SCAN_CAP: usize = 250_000;
        let Some(base_rem) = self.budgets.step_budget else {
            return (UNBUDGETED_SCAN_CAP, false);
        };
        #[cfg(feature = "std")]
        let rem = if let Some(shared) = self
            .parallel
            .as_deref()
            .and_then(|p| p.shared_step_budget.as_ref())
        {
            base_rem.saturating_add(shared.load(std::sync::atomic::Ordering::Acquire))
        } else {
            base_rem
        };
        #[cfg(not(feature = "std"))]
        let rem = base_rem;
        (rem.saturating_mul(64).saturating_add(64), true)
    }

    fn insert_lambda_mut_cache_entry(
        &mut self,
        is_locals: bool,
        lambda: &Arc<Lambda>,
        stored: LambdaMutMask,
    ) -> Result<(), Trace> {
        let mut cache_bytes = core::mem::size_of::<(usize, LambdaMutMaskEntry)>();
        if self.lambda_mut_cache.is_none() {
            cache_bytes = cache_bytes.saturating_add(core::mem::size_of::<LambdaMutCache>());
        }
        if let LambdaMutMask::Mask(ref slice) = stored {
            cache_bytes = cache_bytes
                .saturating_add(slice.len().saturating_mul(core::mem::size_of::<bool>()))
                .saturating_add(core::mem::size_of::<usize>().saturating_mul(2));
        }
        self.charge_bytes(cache_bytes)?;
        let ptr = Arc::as_ptr(lambda) as usize;
        let cache = self
            .lambda_mut_cache
            .get_or_insert_with(|| Box::new(LambdaMutCache::default()));
        let map = if is_locals {
            &mut cache.locals
        } else {
            &mut cache.captures
        };
        if map.len() >= MAX_LAMBDA_MUT_CACHE_ENTRIES {
            map.retain(|_, (w, _)| w.strong_count() > 0);
            if map.len() >= MAX_LAMBDA_MUT_CACHE_ENTRIES {
                map.clear();
            }
        }
        map.insert(ptr, (Arc::downgrade(lambda), stored));
        Ok(())
    }

    fn is_current_local_mutated(&mut self, local_idx: usize) -> Result<bool, Trace> {
        let ptr = Arc::as_ptr(&self.closure.lambda) as usize;
        if let Some(cache) = self.lambda_mut_cache.as_deref() {
            if let Some((weak, entry)) = cache.locals.get(&ptr) {
                if weak.strong_count() > 0
                    && core::ptr::eq(weak.as_ptr(), Arc::as_ptr(&self.closure.lambda))
                {
                    return Ok(match entry {
                        LambdaMutMask::AllPure => false,
                        LambdaMutMask::AllMut => true,
                        LambdaMutMask::Mask(m) => m.get(local_idx).copied().unwrap_or(true),
                    });
                }
            }
        }
        let (max_scan_ops, has_step_budget) = self.available_mut_scan_ops_budget();
        let has_mem_budget = self.budgets.memory_budget.is_some();
        let max_bytes = Some(
            self.remaining_memory_budget()
                .unwrap_or(UNBUDGETED_MUT_SCAN_MAX_BYTES),
        );
        let mut scan_ops = 0usize;
        let scan_res = self.closure.lambda.mutated_locals_budgeted_with_mem(
            &mut scan_ops,
            max_scan_ops,
            max_bytes,
        );
        self.charge_work_steps(scan_ops)?;
        let mask = match scan_res {
            Ok(mask) => mask,
            Err(crate::common::lambda::MutScanBudgetErr::MemoryBudget) => {
                if has_mem_budget {
                    return Err(Trace::error(
                        "Resource",
                        "Memory budget exceeded during closure capture analysis",
                        vec![self.current_span()],
                    ));
                }
                let lam = Arc::clone(&self.closure.lambda);
                self.insert_lambda_mut_cache_entry(true, &lam, LambdaMutMask::AllMut)?;
                return Ok(true);
            }
            Err(crate::common::lambda::MutScanBudgetErr::StepBudget) => {
                if has_step_budget {
                    return Err(Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget during closure capture analysis",
                        vec![self.current_span()],
                    ));
                }
                let lam = Arc::clone(&self.closure.lambda);
                self.insert_lambda_mut_cache_entry(true, &lam, LambdaMutMask::AllMut)?;
                return Ok(true);
            }
        };
        let is_mut = mask.get(local_idx).copied().unwrap_or(true);
        let any_mut = mask.iter().any(|&b| b);
        let stored = if !any_mut {
            LambdaMutMask::AllPure
        } else if mask.iter().all(|&b| b) {
            LambdaMutMask::AllMut
        } else {
            LambdaMutMask::Mask(Arc::<[bool]>::from(mask))
        };
        let lam = Arc::clone(&self.closure.lambda);
        self.insert_lambda_mut_cache_entry(true, &lam, stored)?;
        Ok(is_mut)
    }

    fn mark_mutated_child_captures(
        &mut self,
        child_lambda: &Arc<Lambda>,
        captures: &[Upvalue],
    ) -> Result<(), Trace> {
        let has_unmarked = captures.iter().any(|up| match up {
            Upvalue::Strong(cell) => !cell.is_mutable(),
            Upvalue::WeakGroup { group, .. } => {
                group.upgrade().is_some_and(|g| !g.is_mutable())
            }
        });
        if !has_unmarked {
            return Ok(());
        }
        let mark_upvalue = |up: &Upvalue| match up {
            Upvalue::Strong(cell) => cell.mark_mutable(),
            Upvalue::WeakGroup { group, .. } => {
                if let Some(strong) = group.upgrade() {
                    strong.mark_mutable();
                }
            }
        };
        let ptr = Arc::as_ptr(child_lambda) as usize;
        if let Some(cache) = self.lambda_mut_cache.as_deref() {
            if let Some((weak, entry)) = cache.captures.get(&ptr) {
                if weak.strong_count() > 0 && core::ptr::eq(weak.as_ptr(), Arc::as_ptr(child_lambda))
                {
                    match entry {
                        LambdaMutMask::AllPure => {}
                        LambdaMutMask::AllMut => {
                            for up in captures {
                                mark_upvalue(up);
                            }
                        }
                        LambdaMutMask::Mask(mask) => {
                            for (i, up) in captures.iter().enumerate() {
                                if mask.get(i).copied().unwrap_or(true) {
                                    mark_upvalue(up);
                                }
                            }
                        }
                    }
                    return Ok(());
                }
            }
        }
        let (max_scan_ops, has_step_budget) = self.available_mut_scan_ops_budget();
        let has_mem_budget = self.budgets.memory_budget.is_some();
        let max_bytes = Some(
            self.remaining_memory_budget()
                .unwrap_or(UNBUDGETED_MUT_SCAN_MAX_BYTES),
        );
        let mut scan_ops = 0usize;
        let scan_res = child_lambda.mutated_captures_budgeted_with_mem(
            &mut scan_ops,
            max_scan_ops,
            max_bytes,
        );
        self.charge_work_steps(scan_ops)?;
        let mask = match scan_res {
            Ok(mask) => mask,
            Err(crate::common::lambda::MutScanBudgetErr::MemoryBudget) => {
                if has_mem_budget {
                    return Err(Trace::error(
                        "Resource",
                        "Memory budget exceeded during closure capture analysis",
                        vec![self.current_span()],
                    ));
                }
                self.insert_lambda_mut_cache_entry(false, child_lambda, LambdaMutMask::AllMut)?;
                for up in captures {
                    mark_upvalue(up);
                }
                return Ok(());
            }
            Err(crate::common::lambda::MutScanBudgetErr::StepBudget) => {
                if has_step_budget {
                    return Err(Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget during closure capture analysis",
                        vec![self.current_span()],
                    ));
                }
                self.insert_lambda_mut_cache_entry(false, child_lambda, LambdaMutMask::AllMut)?;
                for up in captures {
                    mark_upvalue(up);
                }
                return Ok(());
            }
        };
        let any_mut = mask.iter().any(|&b| b);
        if any_mut {
            for (i, up) in captures.iter().enumerate() {
                if mask.get(i).copied().unwrap_or(true) {
                    mark_upvalue(up);
                }
            }
        }
        let stored = if !any_mut {
            LambdaMutMask::AllPure
        } else if mask.iter().all(|&b| b) {
            LambdaMutMask::AllMut
        } else {
            LambdaMutMask::Mask(Arc::<[bool]>::from(mask))
        };
        self.insert_lambda_mut_cache_entry(false, child_lambda, stored)?;
        Ok(())
    }

    /// Moves a local slot onto the heap (`Capture <local: u16>`).
    #[inline]
    fn capture(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let (up, newly_allocated) = self
            .stack
            .local_upvalue(index)
            .map_err(|()| self.bytecode_err("Capture local index out of bounds"))?;
        self.track_upvalue(&up, newly_allocated)?;
        match up {
            Upvalue::Strong(ref cell) => {
                if !cell.is_mutable() && self.is_current_local_mutated(index)? {
                    cell.mark_mutable();
                }
            }
            Upvalue::WeakGroup { ref group, .. } => {
                if let Some(strong) = group.upgrade() {
                    if !strong.is_mutable() && self.is_current_local_mutated(index)? {
                        strong.mark_mutable();
                    }
                }
            }
        }
        self.ip += 3;
        Ok(())
    }

    /// Initializes a cycle-free [`RecGroup`] across `count` local slots
    /// (`InitRecGroup <count: u16> <local_0: u16> ...`).
    fn init_rec_group(&mut self) -> Result<(), Trace> {
        let count = self.read_u16(self.ip + 1)? as usize;
        let total = 3usize
            .checked_add(count.saturating_mul(2))
            .ok_or_else(|| self.bytecode_err("InitRecGroup length overflow"))?;
        if self.ip.saturating_add(total) > self.closure.lambda.code.len() {
            return Err(self.bytecode_err("Truncated InitRecGroup instruction"));
        }
        self.charge_work_steps(count)?;
        let alloc_bytes = count
            .saturating_mul(
                core::mem::size_of::<Option<Data>>()
                    .saturating_add(core::mem::size_of::<usize>()),
            )
            .saturating_add(core::mem::size_of::<crate::common::RecGroup>());
        self.charge_bytes(alloc_bytes)?;
        let mut locals = Vec::with_capacity(count);
        for i in 0..count {
            locals.push(self.read_u16(self.ip + 3 + i * 2)? as usize);
        }
        self.stack
            .init_rec_group(&locals)
            .map_err(|()| self.bytecode_err("InitRecGroup local index out of bounds"))?;
        self.ip += total;
        Ok(())
    }

    /// Pushes a clone of the currently executing closure onto the stack
    /// (cycle-free direct self-recursion).
    #[inline]
    fn load_self(&mut self) -> Result<(), Trace> {
        self.stack
            .push_data(Data::Closure(Box::new(self.closure.clone())));
        self.done()
    }

    /// Save the topmost value on the stack into a variable (`Save <local: u16>`).
    #[inline]
    fn save(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        self.stack
            .set_local(index)
            .map_err(|()| self.bytecode_err("Save local index out of bounds"))?;
        self.ip += 3;
        Ok(())
    }

    /// Save the topmost value on the stack into a captured variable (`SaveCap <cap: u16>`).
    #[inline]
    fn save_cap(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let cap = self.capture_at(index)?.clone();
        let data = self.stack.pop_data();
        cap.store(data);
        self.ip += 3;
        Ok(())
    }

    /// Push a copy of a variable's value onto the stack (`Load <local: u16>`).
    #[inline]
    fn load(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let data = self.load_local_val(index)?;
        self.stack.push_data(data);
        self.ip += 3;
        Ok(())
    }

    /// Moves a local variable's value onto the stack at its static last use
    /// (`Move <local: u16>`), preserving `Arc::strong_count == 1` for CoW reuse.
    #[inline]
    fn move_local(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let data = self.move_local_val(index)?;
        self.stack.push_data(data);
        self.ip += 3;
        Ok(())
    }

    /// Load a captured variable from the current closure (`LoadCap <cap: u16>`).
    #[inline]
    fn load_cap(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let data = match self.capture_at(index)?.load() {
            Some(data) => data,
            None => {
                return Err(Trace::error(
                    "Reference",
                    "Captured variable accessed before initialization",
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(data);
        self.ip += 3;
        Ok(())
    }

    /// Move a captured variable out of a `Strong` upvalue cell for an in-place
    /// pure `:=` update (`TakeCap <cap: u16>`), preserving `Arc::strong_count == 1`.
    #[inline]
    fn take_cap(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;
        let data = match self.capture_at(index)?.take_for_update() {
            Some(data) => data,
            None => {
                return Err(Trace::error(
                    "Reference",
                    "Captured variable accessed before initialization",
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(data);
        self.ip += 3;
        Ok(())
    }

    /// Delete the top item of the stack.
    #[inline]
    fn del(&mut self) -> Result<(), Trace> {
        self.stack.discard(1);
        self.done()
    }

    /// Copy the top data of the stack, i.e.
    /// `[F, D]` becomes `[F, D, D]`.
    #[inline]
    fn copy_val(&mut self) -> Result<(), Trace> {
        let data = self.stack.peek_data().clone();
        self.stack.push_data(data);
        self.done()
    }

    fn closure(&mut self) -> Result<(), Trace> {
        let index = self.read_u16(self.ip + 1)? as usize;

        let lambda = match self.const_at(index)?.clone() {
            Data::Lambda(lambda) => lambda,
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected Lambda constant for Closure opcode, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };

        self.charge_bytes(
            core::mem::size_of::<Closure>()
                .saturating_add(lambda.captures.len().saturating_mul(core::mem::size_of::<Upvalue>())),
        )?;

        let mut closure = Closure::wrap(Arc::clone(&lambda));

        let mut has_nonlocal = false;
        for captured in lambda.captures.iter() {
            let reference = match captured {
                Captured::Local(local_idx) => {
                    let (up, newly_allocated) = self
                        .stack
                        .local_upvalue(*local_idx)
                        .map_err(|()| self.bytecode_err("Closure capture local out of bounds"))?;
                    self.track_upvalue(&up, newly_allocated)?;
                    match up {
                        Upvalue::Strong(ref cell) => {
                            if !cell.is_mutable() && self.is_current_local_mutated(*local_idx)? {
                                cell.mark_mutable();
                            }
                        }
                        Upvalue::WeakGroup { ref group, .. } => {
                            if let Some(strong) = group.upgrade() {
                                if !strong.is_mutable()
                                    && self.is_current_local_mutated(*local_idx)?
                                {
                                    strong.mark_mutable();
                                }
                            }
                        }
                    }
                    up
                }
                Captured::Nonlocal(upvalue) => {
                    has_nonlocal = true;
                    self.capture_at(*upvalue)?.clone()
                }
            };
            if let Upvalue::WeakGroup { ref group, .. } = reference {
                if let Some(strong) = group.upgrade() {
                    closure.retain_rec_group(strong);
                }
            }
            closure.captures.push(reference)
        }

        if has_nonlocal {
            self.mark_mutated_child_captures(&lambda, &closure.captures)?;
        }

        self.stack.push_data(Data::Closure(Box::new(closure)));
        self.ip += 3;
        Ok(())
    }
}

impl Drop for Fiber {
    fn drop(&mut self) {
        #[cfg(feature = "std")]
        if let Some(ref mut par) = self.parallel {
            if let (Some(ss), Some(rem)) = (
                par.shared_step_budget.take(),
                self.budgets.step_budget.take(),
            ) {
                if rem > 0 {
                    ss.fetch_add(rem, std::sync::atomic::Ordering::AcqRel);
                }
            }
        }
        if self.allocated_upvalues.is_empty() {
            return;
        }

        // 1. Release all references owned directly by this fiber's live stack,
        // prompts, defers, and active closure BEFORE inspecting surviving cells.
        self.prompts.clear();
        self.frame_exits.clear();
        self.stack.stack.clear();
        self.stack.suspended.clear();
        self.stack.frames.clear();
        self.closure = Closure::wrap(Arc::new(Lambda::empty()));

        reclaim_isolated_upvalue_cycles(core::mem::take(&mut self.allocated_upvalues));
    }
}

/// Deterministically breaks and reclaims isolated cyclic `Upvalue::Strong`
/// closure reference cycles owned solely by a dropped [`Fiber`] or
/// [`EffectTrace`](crate::EffectTrace), without touching cells that escaped to
/// external roots.
pub(crate) fn reclaim_isolated_upvalue_cycles(weak_cells: Vec<Weak<UpvalueCell>>) {
        if weak_cells.is_empty() {
            return;
        }
        // 2. Collect every still-alive `Upvalue::Strong` cell allocated by this
        // owner, deduplicated by heap pointer identity.
        let mut cells: BTreeMap<usize, Arc<UpvalueCell>> = BTreeMap::new();
        for weak in weak_cells {
            if let Some(strong) = weak.upgrade() {
                let id = Arc::as_ptr(&strong) as usize;
                cells.entry(id).or_insert(strong);
            }
        }
        if cells.is_empty() {
            return;
        }

        // 3. Exact internal-vs-external reference accounting over the surviving
        // subgraph `S`:
        // - Every `Arc`-backed container visited is walked once, recording its
        //   actual `strong_count` vs. how many references to it were observed
        //   strictly inside `S`.
        // - If any `Arc` container has `strong_count > seen_inside_S`, an
        //   external root outside this dropped fiber shares that container, so
        //   every cell reachable from it is conservatively marked `LIVE`.
        // - Every `Upvalue::Strong` cell in `S` whose `(strong_count - 1)`
        //   exceeds its internal reference count from `S` is directly owned by
        //   an external root (e.g., a returned `Closure`) and marked `LIVE`.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        struct ContainerKey(u8, usize);

        struct ContainerInfo {
            strong_count: usize,
            seen_refs: usize,
            direct_cells: Vec<usize>,
            child_containers: Vec<ContainerKey>,
            force_live: bool,
        }

        let mut internal_cell_refs: BTreeMap<usize, usize> = BTreeMap::new();
        let mut cell_direct_cells: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut cell_containers: BTreeMap<usize, Vec<ContainerKey>> = BTreeMap::new();
        let mut containers: BTreeMap<ContainerKey, ContainerInfo> = BTreeMap::new();
        let mut live_cells: BTreeSet<usize> = BTreeSet::new();

        #[derive(Clone, Copy)]
        enum Owner {
            Cell(usize),
            Container(ContainerKey),
        }

        let mut rec_work: Vec<(Owner, Arc<crate::common::RecGroup>)> = Vec::new();
        let mut rec_pending_clones: BTreeMap<usize, usize> = BTreeMap::new();

        let walk_borrowed = |work: &mut Vec<(Owner, &Data)>,
                             internal_cell_refs: &mut BTreeMap<usize, usize>,
                             cell_direct_cells: &mut BTreeMap<usize, Vec<usize>>,
                             cell_containers: &mut BTreeMap<usize, Vec<ContainerKey>>,
                             containers: &mut BTreeMap<ContainerKey, ContainerInfo>,
                             live_cells: &mut BTreeSet<usize>,
                             rec_work: &mut Vec<(Owner, Arc<crate::common::RecGroup>)>,
                             rec_pending_clones: &mut BTreeMap<usize, usize>| {
            while let Some((owner, node)) = work.pop() {
                match node {
                    Data::Label(lbl) => {
                        let ptr = node
                            .heap_identity()
                            .map(|(_, p, _)| p)
                            .unwrap_or(0);
                        let key = ContainerKey(9, ptr);
                        let sc = lbl.strong_count();
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            work.push((Owner::Container(key), &lbl.1));
                        }
                    }
                    Data::Tuple(t) => {
                        let key = ContainerKey(1, Arc::as_ptr(&t.0) as usize);
                        let sc = Arc::strong_count(&t.0);
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for item in t.iter() {
                                work.push((Owner::Container(key), item));
                            }
                        }
                    }
                    Data::List(ls) => {
                        let effective_owner =
                            if let Some((desc_ptr, desc_sc)) = ls.large_descriptor_ref() {
                                let desc_key = ContainerKey(8, desc_ptr);
                                match owner {
                                    Owner::Cell(c) => {
                                        cell_containers.entry(c).or_default().push(desc_key)
                                    }
                                    Owner::Container(p) => {
                                        if let Some(info) = containers.get_mut(&p) {
                                            info.child_containers.push(desc_key);
                                        }
                                    }
                                }
                                if let Some(info) = containers.get_mut(&desc_key) {
                                    info.seen_refs += 1;
                                    continue;
                                }
                                containers.insert(
                                    desc_key,
                                    ContainerInfo {
                                        strong_count: desc_sc,
                                        seen_refs: 1,
                                        direct_cells: Vec::new(),
                                        child_containers: Vec::new(),
                                        force_live: false,
                                    },
                                );
                                Owner::Container(desc_key)
                            } else {
                                owner
                            };
                        let key = ContainerKey(2, ls.backing_ptr());
                        let sc = ls.strong_count();
                        match effective_owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for item in ls.backing_slice() {
                                work.push((Owner::Container(key), item));
                            }
                        }
                    }
                    Data::Record(rec) => {
                        let key = ContainerKey(3, Arc::as_ptr(rec) as usize);
                        let sc = Arc::strong_count(rec);
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for (_, v) in rec.iter() {
                                work.push((Owner::Container(key), v));
                            }
                        }
                    }
                    Data::Map(m) => {
                        let key = ContainerKey(4, Arc::as_ptr(&m.0) as usize);
                        let sc = m.strong_count();
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for (k, v) in m.iter() {
                                work.push((Owner::Container(key), k));
                                work.push((Owner::Container(key), v));
                            }
                        }
                    }
                    Data::Set(s) => {
                        let key = ContainerKey(5, Arc::as_ptr(&s.0) as usize);
                        let sc = s.strong_count();
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for item in s.iter() {
                                work.push((Owner::Container(key), item));
                            }
                        }
                    }
                    Data::PartialBuiltin(pb) => {
                        let key = ContainerKey(6, pb.backing_ptr());
                        let sc = pb.strong_count();
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for item in pb.args() {
                                work.push((Owner::Container(key), item));
                            }
                        }
                    }
                    Data::HostFn(hf) => {
                        let key = ContainerKey(10, hf.backing_ptr());
                        let sc = hf.strong_count();
                        match owner {
                            Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                            Owner::Container(p) => {
                                if let Some(info) = containers.get_mut(&p) {
                                    info.child_containers.push(key);
                                }
                            }
                        }
                        if let Some(info) = containers.get_mut(&key) {
                            info.seen_refs += 1;
                        } else {
                            containers.insert(
                                key,
                                ContainerInfo {
                                    strong_count: sc,
                                    seen_refs: 1,
                                    direct_cells: Vec::new(),
                                    child_containers: Vec::new(),
                                    force_live: false,
                                },
                            );
                            for item in hf.captured_args() {
                                work.push((Owner::Container(key), item));
                            }
                        }
                    }
                    Data::Closure(c) => {
                        for arg in &c.partial_args {
                            work.push((owner, arg));
                        }
                        for up in &c.captures {
                            if let Upvalue::Strong(target_cell) = up {
                                let tid = Arc::as_ptr(target_cell) as usize;
                                if cells.contains_key(&tid) {
                                    *internal_cell_refs.entry(tid).or_insert(0) += 1;
                                    match owner {
                                        Owner::Cell(src) => {
                                            cell_direct_cells.entry(src).or_default().push(tid);
                                        }
                                        Owner::Container(k) => {
                                            if let Some(info) = containers.get_mut(&k) {
                                                info.direct_cells.push(tid);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        for grp in &c.rec_groups {
                            let ptr = Arc::as_ptr(grp) as usize;
                            *rec_pending_clones.entry(ptr).or_insert(0) += 1;
                            rec_work.push((owner, Arc::clone(grp)));
                        }
                    }
                    Data::Continuation(_) | Data::RestartInvoker(_) | Data::Decliner(_) => {
                        // Conservatively treat any cell/container holding an opaque
                        // continuation handle as live.
                        match owner {
                            Owner::Cell(src) => {
                                live_cells.insert(src);
                            }
                            Owner::Container(k) => {
                                if let Some(info) = containers.get_mut(&k) {
                                    info.force_live = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        };

        // Pass 1: Walk every cell in `S` under a brief non-nested borrow of that
        // single cell's value, dropping its lock BEFORE any `RecGroup` is locked.
        let cell_ids: Vec<usize> = cells.keys().copied().collect();
        for cid in cell_ids {
            let guard = lock_unpoisoned(&cells[&cid].slot);
            if let Some(root_val) = guard.as_ref() {
                let mut work: Vec<(Owner, &Data)> = vec![(Owner::Cell(cid), root_val)];
                walk_borrowed(
                    &mut work,
                    &mut internal_cell_refs,
                    &mut cell_direct_cells,
                    &mut cell_containers,
                    &mut containers,
                    &mut live_cells,
                    &mut rec_work,
                    &mut rec_pending_clones,
                );
            }
        }

        // Pass 2: Drain encountered `RecGroup`s with zero cell locks held,
        // borrowing each single `RecGroup`'s slots through the unified container
        // tracker so externally retained containers inside `RecGroup`s are
        // never missed or double-counted and no two locks are ever nested.
        while let Some((owner, grp)) = rec_work.pop() {
            let grp_ptr = Arc::as_ptr(&grp) as usize;
            let key = ContainerKey(7, grp_ptr);
            let temp_refs = rec_pending_clones.get(&grp_ptr).copied().unwrap_or(1);
            let sc = Arc::strong_count(&grp).saturating_sub(temp_refs);
            match owner {
                Owner::Cell(c) => cell_containers.entry(c).or_default().push(key),
                Owner::Container(p) => {
                    if let Some(info) = containers.get_mut(&p) {
                        info.child_containers.push(key);
                    }
                }
            }
            if let Some(info) = containers.get_mut(&key) {
                info.seen_refs += 1;
            } else {
                containers.insert(
                    key,
                    ContainerInfo {
                        strong_count: sc,
                        seen_refs: 1,
                        direct_cells: Vec::new(),
                        child_containers: Vec::new(),
                        force_live: false,
                    },
                );
                let slot_guard = lock_unpoisoned(&grp.slots);
                let mut work: Vec<(Owner, &Data)> = slot_guard
                    .iter()
                    .filter_map(|opt| opt.as_ref().map(|v| (Owner::Container(key), v)))
                    .collect();
                walk_borrowed(
                    &mut work,
                    &mut internal_cell_refs,
                    &mut cell_direct_cells,
                    &mut cell_containers,
                    &mut containers,
                    &mut live_cells,
                    &mut rec_work,
                    &mut rec_pending_clones,
                );
                drop(slot_guard);
            }
            if let Some(rem) = rec_pending_clones.get_mut(&grp_ptr) {
                *rem = rem.saturating_sub(1);
            }
            drop(grp);
        }

        // 4. Mark all externally owned cells and externally shared containers as LIVE.
        let mut live_containers: BTreeSet<ContainerKey> = BTreeSet::new();
        let mut container_queue: Vec<ContainerKey> = Vec::new();
        for (&k, info) in &containers {
            if (info.force_live || info.strong_count > info.seen_refs)
                && live_containers.insert(k) {
                    container_queue.push(k);
                }
        }

        let mut queued_cells: BTreeSet<usize> = BTreeSet::new();
        let mut cell_queue: Vec<usize> = Vec::new();
        for (&cid, cell) in &cells {
            let ext = Arc::strong_count(cell).saturating_sub(1);
            let internal = internal_cell_refs.get(&cid).copied().unwrap_or(0);
            if ext > internal || live_cells.contains(&cid) {
                live_cells.insert(cid);
                if queued_cells.insert(cid) {
                    cell_queue.push(cid);
                }
            }
        }
        // Also seed `cell_queue` with any cells already placed in `live_cells` in O(N log N).
        for &cid in &live_cells {
            if queued_cells.insert(cid) {
                cell_queue.push(cid);
            }
        }

        // 5. Propagate liveness transitively across cells and containers.
        while !cell_queue.is_empty() || !container_queue.is_empty() {
            while let Some(ck) = container_queue.pop() {
                if let Some(info) = containers.get(&ck) {
                    for &tid in &info.direct_cells {
                        if live_cells.insert(tid) {
                            cell_queue.push(tid);
                        }
                    }
                    for &child in &info.child_containers {
                        if live_containers.insert(child) {
                            container_queue.push(child);
                        }
                    }
                }
            }
            while let Some(cid) = cell_queue.pop() {
                if let Some(nexts) = cell_direct_cells.get(&cid) {
                    for &tid in nexts {
                        if live_cells.insert(tid) {
                            cell_queue.push(tid);
                        }
                    }
                }
                if let Some(cks) = cell_containers.get(&cid) {
                    for &ck in cks {
                        if live_containers.insert(ck) {
                            container_queue.push(ck);
                        }
                    }
                }
            }
        }

        // 6. Break every unreachable garbage cycle deterministically and drop
        // extracted values iteratively via `drain_drop_stack`.
        let mut garbage: Vec<Data> = Vec::new();
        for (cid, cell) in cells {
            if !live_cells.contains(&cid) {
                if let Some(val) = lock_unpoisoned(&cell.slot).take() {
                    garbage.push(val);
                }
            }
        }
        if !garbage.is_empty() {
            drain_drop_stack(garbage);
        }
}

#[cfg(all(test, feature = "std"))]
mod r2_h1_tests {
    use super::*;
    use crate::common::{lambda::Lambda, opcode::Opcode};
    use std::sync::atomic::{AtomicBool, AtomicUsize};
    use std::sync::Arc;

    #[test]
    fn r2_h1_eval_shared_budget_declares_and_meters_root_decls() {
        // 1. Valid root closure with `decls = 4` writing and reading slot 3 must
        //    declare its root frame in `eval_shared_budget` instead of panicking.
        let mut ok_lam = Lambda::empty();
        ok_lam.decls = 4;
        let val_idx = ok_lam.index_data(Data::Integer(77)) as u16;
        ok_lam.emit(Opcode::Con);
        ok_lam.emit_u16(val_idx);
        ok_lam.emit(Opcode::Save);
        ok_lam.emit_u16(3);
        ok_lam.emit(Opcode::Load);
        ok_lam.emit_u16(3);
        let shared_steps = Arc::new(AtomicUsize::new(10_000));
        let cancel = Arc::new(AtomicBool::new(false));
        let res = Fiber::init(Closure::wrap(Arc::new(ok_lam)))
            .eval_shared_budget(Some(shared_steps), cancel, 1)
            .expect("eval_shared_budget must declare root frame decls");
        assert_eq!(res, Data::Integer(77));

        // 2. Crafted `decls = 65_535` root closure must enforce shared memory and
        //    shared step budgets before declaring the frame.
        let mut big_lam = Lambda::empty();
        big_lam.decls = 65_535;
        let u_idx = big_lam.index_data(Data::Unit) as u16;
        big_lam.emit(Opcode::Con);
        big_lam.emit_u16(u_idx);
        let big_arc = Arc::new(big_lam);

        let shared_mem = Arc::new(AtomicUsize::new(16 * 1024));
        let mem_err = Fiber::init(Closure::wrap(Arc::clone(&big_arc)))
            .with_shared_memory_budget(shared_mem)
            .eval_shared_budget(
                Some(Arc::new(AtomicUsize::new(100_000))),
                Arc::new(AtomicBool::new(false)),
                1,
            )
            .expect_err("decls = 65535 root must fail tight shared_mem in eval_shared_budget");
        assert_eq!(mem_err.kind(), "Resource");

        let step_err = Fiber::init(Closure::wrap(big_arc))
            .eval_shared_budget(
                Some(Arc::new(AtomicUsize::new(100))),
                Arc::new(AtomicBool::new(false)),
                1,
            )
            .expect_err("decls = 65535 root must fail tight shared_steps in eval_shared_budget");
        assert_eq!(step_err.kind(), "Budget");
    }
}

#[cfg(test)]
mod list_slice_fiber_tests {
    use super::*;
    use crate::common::ListSlice;

    #[test]
    fn sliced_list_cycle_reclamation_and_host_memory_accounting() {
        // 1. Isolated cycle through a dual-ended `ListSlice` is reclaimed deterministically.
        let cell = UpvalueCell::new(None);
        let weak_cell = Arc::downgrade(&cell);
        let mut clo = Closure::wrap(Arc::new(Lambda::empty()));
        clo.captures.push(Upvalue::Strong(Arc::clone(&cell)));
        let backing = ListSlice::new(vec![
            Data::Closure(Box::new(clo)),
            Data::Integer(1),
            Data::Integer(2),
        ]);
        // Visible slice `[1]` hides the cyclic closure at index 0 in the backing vector.
        let (sliced, _, _) = backing.slice_with_alloc(1, 2);
        drop(backing);
        *lock_unpoisoned(&cell.slot) = Some(Data::List(sliced));
        drop(cell);
        reclaim_isolated_upvalue_cycles(vec![weak_cell.clone()]);
        assert_eq!(weak_cell.strong_count(), 0);

        // 2. Externally retained slice sharing the backing keeps hidden cycle cells LIVE.
        let cell2 = UpvalueCell::new(None);
        let weak_cell2 = Arc::downgrade(&cell2);
        let mut clo2 = Closure::wrap(Arc::new(Lambda::empty()));
        clo2.captures.push(Upvalue::Strong(Arc::clone(&cell2)));
        let backing2 = ListSlice::new(vec![
            Data::Closure(Box::new(clo2)),
            Data::Integer(10),
            Data::Integer(20),
        ]);
        let (internal_slice, _, _) = backing2.slice_with_alloc(1, 2);
        let external_slice = backing2.slice_with_alloc(2, 3).0;
        drop(backing2);
        *lock_unpoisoned(&cell2.slot) = Some(Data::List(internal_slice));
        drop(cell2);
        reclaim_isolated_upvalue_cycles(vec![weak_cell2.clone()]);
        assert!(weak_cell2.strong_count() > 0);
        // Dropping external slice then reclaiming frees the now-isolated cycle.
        drop(external_slice);
        reclaim_isolated_upvalue_cycles(vec![weak_cell2.clone()]);
        assert_eq!(weak_cell2.strong_count(), 0);

        // 3. `charge_host_value` accounts for hidden backing memory on sliced lists
        //    and deduplicates multiple slices into the same backing.
        let payload = Data::string("x".repeat(2048));
        let host_backing = ListSlice::new(vec![payload, Data::Integer(1), Data::Integer(2)]);
        let host_slice = host_backing.slice_with_alloc(1, 2).0;
        drop(host_backing);
        let mut tight = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(512);
        let err = tight
            .charge_host_value(&Data::List(host_slice.clone()))
            .expect_err("host-injected slice pinning 2 KiB string must exceed 512-byte budget");
        assert_eq!(err.kind(), "Resource");

        let mut roomy = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(8192);
        let dup_pair = Data::tuple(vec![
            Data::List(host_slice.clone()),
            Data::List(host_slice),
        ]);
        roomy
            .charge_host_value(&dup_pair)
            .expect("deduplicated shared list slices should fit comfortably in 8 KiB");
        let used = 8192 - roomy.remaining_memory_budget().unwrap();
        assert!(
            used < 3000,
            "shared list backing must be charged once rather than twice, got {} bytes",
            used
        );
    }

    #[test]
    fn charge_host_value_accounts_for_distinct_large_list_descriptors_after_256_nodes() {
        let backing = ListSlice::new(vec![
            Data::Integer(10),
            Data::Integer(20),
            Data::Integer(30),
            Data::Integer(40),
        ]);
        let distinct_count = 16usize;
        let large_views: Vec<Data> = (0..distinct_count)
            .map(|_| Data::List(backing.slice_large_for_test(1, 3)))
            .collect();
        drop(backing);

        // Verify every distinct `SliceLarge` shares the same `(backing, start, len)`
        // `heap_identity` while owning a unique descriptor allocation.
        let shared_id = large_views[0].heap_identity().expect("list heap_identity");
        let desc_bytes = match &large_views[0] {
            Data::List(ls) => ls.large_descriptor_bytes(),
            _ => unreachable!(),
        };
        assert!(desc_bytes > 0);
        let mut unique_descs = BTreeSet::new();
        for view in &large_views {
            assert_eq!(view.heap_identity(), Some(shared_id));
            let Data::List(ls) = view else {
                unreachable!();
            };
            let (ptr, _) = ls
                .large_descriptor_ref()
                .expect("SliceLarge must report descriptor pointer");
            assert!(unique_descs.insert(ptr));
        }

        // Build a tuple whose trailing 300 filler ints pop first (LIFO), pushing
        // `visited` past 256 before any `SliceLarge` node is inspected, followed
        // by all 16 distinct descriptors plus one duplicate reference to view 0.
        let mut elems = Vec::with_capacity(distinct_count + 1 + 300);
        elems.extend(large_views.iter().cloned());
        elems.push(large_views[0].clone());
        for i in 0..300i64 {
            elems.push(Data::Integer(i));
        }
        let tuple_bytes = elems.len().saturating_mul(core::mem::size_of::<Data>());
        let backing_bytes = 4usize.saturating_mul(core::mem::size_of::<Data>());
        let expected_bytes = tuple_bytes + backing_bytes + distinct_count * desc_bytes;
        let host_val = Data::tuple(elems);

        let mut roomy = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(expected_bytes + 4096);
        roomy
            .charge_host_value(&host_val)
            .expect("host value with 16 distinct SliceLarge descriptors fits in roomy budget");
        let used = (expected_bytes + 4096) - roomy.remaining_memory_budget().unwrap();
        assert_eq!(
            used, expected_bytes,
            "every distinct SliceLarge descriptor after 256 nodes must be charged once while deduplicating both shared backing and cloned descriptor"
        );

        // A budget allowing only 1 descriptor (what the buggy `seen` short-circuit
        // charged) must fail closed with a Resource error.
        let too_small = tuple_bytes + backing_bytes + desc_bytes * 4;
        let mut tight = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(too_small);
        let err = tight
            .charge_host_value(&host_val)
            .expect_err("distinct SliceLarge descriptors after 256 nodes must trip tight budget");
        assert_eq!(err.kind(), "Resource");
    }

    #[test]
    fn wave12a_charge_host_value_rejects_budget_before_pushing_children() {
        // 1. Wide `List` and `Tuple` exceeding both tight budget (512 bytes) and
        //    `MAX_DATA_ESTIMATE_NODES` (300_000 > 250_000) must trip the memory budget
        //    immediately before expanding children onto the traversal stack, and
        //    must leave remaining_memory_budget untouched on rejection.
        let wide_list = Data::list(vec![Data::Integer(1); 300_000]);
        let mut tight_list = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(512);
        let err = tight_list
            .charge_host_value(&wide_list)
            .expect_err("wide list must fail closed on tight budget before pushing children");
        assert_eq!(err.kind(), "Resource");
        assert!(
            err.to_string().contains("Memory budget exceeded"),
            "expected memory budget error before node cap, got: {}",
            err
        );
        assert_eq!(tight_list.remaining_memory_budget(), Some(512));

        let wide_tuple = Data::tuple(vec![Data::Integer(2); 300_000]);
        let mut tight_tuple = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(512);
        let err = tight_tuple
            .charge_host_value(&wide_tuple)
            .expect_err("wide tuple must fail closed on tight budget before pushing children");
        assert_eq!(err.kind(), "Resource");
        assert!(err.to_string().contains("Memory budget exceeded"));
        assert_eq!(tight_tuple.remaining_memory_budget(), Some(512));

        // 2. Wide `Map`, `Record`, and `Set` also fail closed before pushing children.
        let mut wide_map = BTreeMap::new();
        let mut wide_rec = BTreeMap::new();
        let mut wide_set = BTreeSet::new();
        for i in 0..512i64 {
            wide_map.insert(Data::Integer(i), Data::Integer(i));
            wide_rec.insert(format!("f_{}", i), Data::Integer(i));
            wide_set.insert(Data::Integer(i));
        }
        for val in [Data::map(wide_map), Data::record(wide_rec), Data::set(wide_set)] {
            let mut f = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
                .with_memory_budget(256);
            let e = f
                .charge_host_value(&val)
                .expect_err("wide container must fail closed on tight budget");
            assert_eq!(e.kind(), "Resource");
            assert!(e.to_string().contains("Memory budget exceeded"));
            assert_eq!(f.remaining_memory_budget(), Some(256));
        }

        // 3. Wide `List` that fits in a generous memory budget (64 MiB) still fails
        //    closed immediately on `MAX_DATA_ESTIMATE_NODES` before pushing 300,000 items.
        let mut roomy = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(64 * 1024 * 1024);
        let err_nodes = roomy
            .charge_host_value(&wide_list)
            .expect_err("300,000-item list must fail closed on MAX_DATA_ESTIMATE_NODES pre-push check");
        assert_eq!(err_nodes.kind(), "Resource");
        assert!(
            err_nodes.to_string().contains("maximum node inspection limit"),
            "unexpected error: {}",
            err_nodes
        );
        assert_eq!(roomy.remaining_memory_budget(), Some(64 * 1024 * 1024));

        // 4. `SliceLarge` whose descriptor alone exceeds remaining budget fails
        //    before inspecting or pushing its backing slice.
        let backing = ListSlice::new(vec![Data::Integer(1); 10_000]);
        let large_view = Data::List(backing.slice_large_for_test(1, 5));
        let mut tiny_desc = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(8);
        let err_desc = tiny_desc
            .charge_host_value(&large_view)
            .expect_err("SliceLarge descriptor exceeding tiny budget must fail closed");
        assert_eq!(err_desc.kind(), "Resource");
        assert_eq!(tiny_desc.remaining_memory_budget(), Some(8));

        // 5. Exponential shared DAG (2^30 logical leaves) under tight budget fails
        //    promptly before worklist amplification.
        let mut dag = Data::string("a".repeat(256));
        for _ in 0..30 {
            dag = Data::tuple(vec![dag.clone(), dag]);
        }
        let mut tight_dag = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(512);
        let err_dag = tight_dag
            .charge_host_value(&dag)
            .expect_err("deep shared DAG must trip tight budget immediately");
        assert_eq!(err_dag.kind(), "Resource");
        assert_eq!(tight_dag.remaining_memory_budget(), Some(512));
    }

    #[test]
    fn wave12a_charge_host_value_bills_rec_groups_and_slots() {
        let empty_lambda = Arc::new(Lambda::empty());

        // 1. A `RecGroup` filled with `None` slots must be billed for both the
        //    `RecGroup` header and every `Option<Data>` slot, failing closed
        //    when the budget is 1 byte short and succeeding at the exact bill.
        let sparse_slots = 4_096usize;
        let sparse_group = RecGroup::new(sparse_slots);
        let mut sparse_closure = Closure::wrap(Arc::clone(&empty_lambda));
        sparse_closure.rec_groups.push(Arc::clone(&sparse_group));
        let sparse_val = Data::Closure(Box::new(sparse_closure));

        let expected_sparse_bytes = core::mem::size_of::<Closure>()
            + core::mem::size_of::<Arc<RecGroup>>()
            + core::mem::size_of::<RecGroup>()
            + sparse_slots * core::mem::size_of::<Option<Data>>();

        let mut tight_sparse = Fiber::init(Closure::wrap(Arc::clone(&empty_lambda)))
            .with_memory_budget(expected_sparse_bytes - 1);
        let err = tight_sparse
            .charge_host_value(&sparse_val)
            .expect_err("sparse RecGroup must fail closed when budget is 1 byte short");
        assert_eq!(err.kind(), "Resource");
        assert!(
            err.to_string().contains("Memory budget exceeded"),
            "unexpected error: {}",
            err
        );
        assert_eq!(
            tight_sparse.remaining_memory_budget(),
            Some(expected_sparse_bytes - 1)
        );

        let mut exact_sparse = Fiber::init(Closure::wrap(Arc::clone(&empty_lambda)))
            .with_memory_budget(expected_sparse_bytes);
        exact_sparse
            .charge_host_value(&sparse_val)
            .expect("sparse RecGroup must fit at exact byte bill");
        assert_eq!(exact_sparse.remaining_memory_budget(), Some(0));

        // 2. A `RecGroup` filled with inline scalar `Some(Data::Integer(_))`
        //    slots reached via `Upvalue::WeakGroup` is also billed per slot.
        let scalar_slots = 2_048usize;
        let scalar_group = RecGroup::new(scalar_slots);
        {
            let mut guard = lock_unpoisoned(&scalar_group.slots);
            for (idx, slot) in guard.iter_mut().enumerate() {
                *slot = Some(Data::Integer(idx as i64));
            }
        }
        let mut weak_closure = Closure::wrap(Arc::clone(&empty_lambda));
        weak_closure.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&scalar_group),
            slot: 0,
            group_id: scalar_group.id(),
        });
        let weak_val = Data::Closure(Box::new(weak_closure));
        let min_scalar_bytes = core::mem::size_of::<Closure>()
            + core::mem::size_of::<Upvalue>()
            + core::mem::size_of::<RecGroup>()
            + scalar_slots * core::mem::size_of::<Option<Data>>();

        let mut tight_scalar = Fiber::init(Closure::wrap(Arc::clone(&empty_lambda)))
            .with_memory_budget(min_scalar_bytes - 1);
        let err_scalar = tight_scalar
            .charge_host_value(&weak_val)
            .expect_err("scalar-filled RecGroup via WeakGroup must fail closed on tight budget");
        assert_eq!(err_scalar.kind(), "Resource");
        assert!(err_scalar.to_string().contains("Memory budget exceeded"));

        // 3. Many `rec_groups` entries in a `Closure` are billed for the
        //    `Vec<Arc<RecGroup>>` storage before iterating groups.
        let tiny_group = RecGroup::new(1);
        let mut many_refs_closure = Closure::wrap(Arc::clone(&empty_lambda));
        for _ in 0..512 {
            many_refs_closure.rec_groups.push(Arc::clone(&tiny_group));
        }
        let many_refs_val = Data::Closure(Box::new(many_refs_closure));
        let tight_vec_budget = core::mem::size_of::<Closure>() + 64;
        let mut tight_vec = Fiber::init(Closure::wrap(Arc::clone(&empty_lambda)))
            .with_memory_budget(tight_vec_budget);
        let err_vec = tight_vec
            .charge_host_value(&many_refs_val)
            .expect_err("rec_groups vector storage must trip tight budget before iterating");
        assert_eq!(err_vec.kind(), "Resource");
        assert!(err_vec.to_string().contains("Memory budget exceeded"));
        assert_eq!(tight_vec.remaining_memory_budget(), Some(tight_vec_budget));

        // 4. A `None`-only `RecGroup` exceeding `MAX_DATA_ESTIMATE_NODES` fails
        //    closed on the node inspection cap even under a generous memory budget.
        let huge_sparse = RecGroup::new(MAX_DATA_ESTIMATE_NODES + 1);
        let mut huge_closure = Closure::wrap(Arc::clone(&empty_lambda));
        huge_closure.rec_groups.push(huge_sparse);
        let huge_val = Data::Closure(Box::new(huge_closure));
        let mut roomy = Fiber::init(Closure::wrap(empty_lambda))
            .with_memory_budget(64 * 1024 * 1024);
        let err_nodes = roomy
            .charge_host_value(&huge_val)
            .expect_err("huge None-only RecGroup must trip MAX_DATA_ESTIMATE_NODES");
        assert_eq!(err_nodes.kind(), "Resource");
        assert!(
            err_nodes.to_string().contains("maximum node inspection limit"),
            "unexpected error: {}",
            err_nodes
        );
    }

    #[test]
    fn wave12c_arc_label_cycle_reclamation_and_host_grammar_cache() {
        // 1. Isolated cycle through Arc-backed `Data::Label` is cleanly reclaimed.
        let cell1 = UpvalueCell::new(None);
        let weak_cell1 = Arc::downgrade(&cell1);
        let mut clo1 = Closure::wrap(Arc::new(Lambda::empty()));
        clo1.captures.push(Upvalue::Strong(Arc::clone(&cell1)));
        let lbl1 = Data::label("Wrap", Data::Closure(Box::new(clo1)));
        *lock_unpoisoned(&cell1.slot) = Some(lbl1);
        drop(cell1);
        assert!(weak_cell1.strong_count() > 0);
        reclaim_isolated_upvalue_cycles(vec![weak_cell1.clone()]);
        assert_eq!(
            weak_cell1.strong_count(),
            0,
            "isolated cycle through Arc-backed Label must be reclaimed"
        );

        // 2. Externally retained clone of Arc-backed `Data::Label` must prevent
        //    cycle reclamation until the external handle is dropped.
        let cell2 = UpvalueCell::new(None);
        let weak_cell2 = Arc::downgrade(&cell2);
        let mut clo2 = Closure::wrap(Arc::new(Lambda::empty()));
        clo2.captures.push(Upvalue::Strong(Arc::clone(&cell2)));
        let lbl2 = Data::label("Wrap", Data::Closure(Box::new(clo2)));
        let external_lbl = lbl2.clone();
        *lock_unpoisoned(&cell2.slot) = Some(lbl2);
        drop(cell2);
        reclaim_isolated_upvalue_cycles(vec![weak_cell2.clone()]);
        assert!(
            weak_cell2.strong_count() > 0,
            "externally retained Arc Label clone must keep cycle alive"
        );
        drop(external_lbl);
        reclaim_isolated_upvalue_cycles(vec![weak_cell2.clone()]);
        assert_eq!(
            weak_cell2.strong_count(),
            0,
            "dropping external Label clone must allow cycle reclamation"
        );

        // 3. `HostGrammarCache` weak-keyed eviction, duplicate dedup, and entry/byte caps.
        let mut cache = HostGrammarCache::new();
        let rx = Arc::new(
            crate::common::regex::RegexProgram::compile_with_inline_adverbs("\\d+")
                .expect("compile test regex"),
        );
        let mut rules = BTreeMap::new();
        rules.insert(String::from("num"), Arc::clone(&rx));
        let cg = Arc::new(
            crate::common::regex::CompiledGrammar::compile(rules)
                .expect("compile test grammar"),
        );
        let make_rec = || {
            Arc::new(crate::common::RecordData::from_sorted_small(vec![(
                String::from("num"),
                Data::Regex(Arc::clone(&rx)),
            )]))
        };

        let g1 = make_rec();
        cache.insert(&g1, Ok(Arc::clone(&cg)), 1024);
        assert_eq!(cache.len_pruned(), 1);
        assert_eq!(cache.bytes_pruned(), 1024);
        assert!(cache.get(&g1).is_some());

        // Duplicate pointer insert (simulating concurrent par_call race) deduplicates.
        cache.insert(&g1, Ok(Arc::clone(&cg)), 1024);
        assert_eq!(cache.len_pruned(), 1);
        assert_eq!(cache.bytes_pruned(), 1024);

        // Dropping the grammar RecordData evicts the weak entry automatically.
        drop(g1);
        assert_eq!(cache.len_pruned(), 0);
        assert_eq!(cache.bytes_pruned(), 0);

        // Entry cap (HOST_GRAMMAR_CACHE_MAX_ENTRIES = 32) evicts oldest live entries.
        let mut live_grammars = Vec::new();
        for _ in 0..(HOST_GRAMMAR_CACHE_MAX_ENTRIES + 4) {
            let g = make_rec();
            cache.insert(&g, Ok(Arc::clone(&cg)), 256);
            live_grammars.push(g);
        }
        assert_eq!(cache.len_pruned(), HOST_GRAMMAR_CACHE_MAX_ENTRIES);
        assert!(cache.get(&live_grammars[0]).is_none());
        assert!(cache.get(live_grammars.last().unwrap()).is_some());
    }
}
