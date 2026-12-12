use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{ContinuationHandle, Data},
        effect::Effect,
        lambda::{Captured, Lambda},
        number::{build_number, split_number},
        opcode::Opcode,
        span::Span,
        sync::lock_unpoisoned,
    },
    compat::*,
    vm::{slot::Slot, stack::Stack, trace::Trace},
};

mod builtins;
mod effects;
mod grapheme;
mod ops;

/// Default maximum non-tail call-frame depth before a [`Fiber`] raises a clean
/// stack-overflow [`Trace`] instead of exhausting host memory.
pub const DEFAULT_MAX_FRAMES: usize = 1024;

/// Control signal fed into a suspended [`Fiber`] via [`Fiber::resume_signal`].
#[derive(Debug, Clone, PartialEq)]
pub enum ResumeSignal {
    /// Normal value resumption (e.g. `resume 42`).
    Value(Data),
    /// Lisp-style restart invocation targeting a live `restart` scope on the
    /// suspended stack (e.g. `invoke-restart ("use-value", 0)`).
    InvokeRestart(String, Data),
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
}

#[derive(Debug, Default)]
struct FrameExit {
    /// LIFO cleanup closures registered by `defer` in this call frame.
    defers: Vec<(Closure, Span)>,
    /// If this frame is an active `handle` dispatch closure, tracks its
    /// suspended continuation segment so aborting without calling `resume` /
    /// `invoke-restart` / `decline` still runs the segment's pending `defer`s.
    owned_cont: Option<ContinuationHandle>,
}

#[derive(Debug)]
enum CleanupFinish {
    /// Finished frame cleanups during `Opcode::Return`; discard `locals`, pop
    /// the exiting frame, and deliver `val` to the restored caller frame.
    FinishReturn { val: Data, locals: usize },
    /// Finished root-frame cleanups right before top-level completion.
    CompleteRoot(Data),
    /// Finished aborted inner-segment cleanups before entering a `restart` arm.
    EnterRestart {
        dispatch: Closure,
        arg: Data,
    },
    /// Finished all pending cleanups during error unwinding; return `trace`.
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
    },
    Restart {
        names: Vec<String>,
        dispatch: Closure,
    },
    Cleanup {
        /// Remaining `defer` cleanups in pop order (next to run is at `.last()`).
        remaining: Vec<(Closure, Span)>,
        finish: CleanupFinish,
    },
}

/// Result of advancing a [`Fiber`] until it either completes or raises an
/// algebraic [`Effect`] to its host scheduler.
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

/// A `Fiber` executes bytecode lambda closures.
/// (That's a mouthful - think bytecode + some context).
/// Fiber initialization overhead is tiny,
/// and each Fiber's state is self-contained,
/// so more than one can be spawned—and moved safely across Rust threads (`Send`)—if needed.
#[derive(Debug)]
pub struct Fiber {
    pub closure: Closure,
    pub stack: Stack,
    pub ip: usize,
    awaiting_effect: bool,
    prompts: Vec<Prompt>,
    frame_exits: Vec<FrameExit>,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    allocated_bytes: usize,
}

// Core interpreter loop, initialization, and helper functions.
impl Fiber {
    /// Initialize a new Fiber.
    /// To run the Fiber, a lambda must be passed to it through `run`.
    pub fn init(closure: Closure) -> Fiber {
        let mut fiber = Fiber {
            closure,
            stack: Stack::init(),
            ip: 0,
            awaiting_effect: false,
            prompts: Vec::new(),
            frame_exits: vec![FrameExit::default()],
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            allocated_bytes: 0,
        };
        fiber.stack.declare(fiber.closure.lambda.decls);
        return fiber;
    }

    /// Configures the maximum non-tail call-frame depth for this [`Fiber`].
    pub fn with_max_frames(mut self, max_frames: usize) -> Self {
        self.max_frames = max_frames;
        self
    }

    /// Configures an optional VM instruction step budget for this [`Fiber`].
    /// If exhausted, execution halts cleanly with a runtime `Budget` [`Trace`].
    pub fn with_step_budget(mut self, budget: usize) -> Self {
        self.step_budget = Some(budget);
        self
    }

    /// Returns the remaining instruction step budget, if one was configured.
    pub fn remaining_step_budget(&self) -> Option<usize> {
        self.step_budget
    }

    /// Configures an optional cumulative heap allocation budget (in bytes) for
    /// this [`Fiber`]. Guards against exponential string/list/map OOM bombs
    /// that can allocate gigabytes within a tiny instruction step budget.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.memory_budget = Some(bytes);
        self
    }

    /// Charges `bytes` against this fiber's optional memory budget, returning
    /// a clean `Resource` [`Trace`] if the limit would be exceeded.
    #[inline]
    pub(super) fn charge_bytes(&mut self, bytes: usize) -> Result<(), Trace> {
        if let Some(limit) = self.memory_budget {
            let next = self.allocated_bytes.saturating_add(bytes);
            if next > limit {
                return Err(Trace::error(
                    "Resource",
                    &format!(
                        "Memory budget exceeded ({} bytes requested, limit {} bytes)",
                        next, limit
                    ),
                    vec![self.current_span()],
                ));
            }
            self.allocated_bytes = next;
        }
        Ok(())
    }

    /// Charges the approximate heap footprint of a host-injected [`Data`] value
    /// (such as a `ReadFile` response string or `HostFn` return value) against
    /// this fiber's memory budget. Deduplicates shared `Arc` DAG nodes and fails
    /// closed with a `Resource` error if inspection exceeds `MAX_HOST_VALUE_NODES`.
    pub fn charge_host_value(&mut self, val: &Data) -> Result<(), Trace> {
        let Some(limit) = self.memory_budget else {
            return Ok(());
        };
        const MAX_HOST_VALUE_NODES: usize = 250_000;
        let mut bytes: usize = 0;
        let mut stack: Vec<&Data> = vec![val];
        let mut visited: usize = 0;
        let mut seen: Option<BTreeSet<(u8, usize, usize)>> = None;
        while let Some(node) = stack.pop() {
            visited += 1;
            if visited > MAX_HOST_VALUE_NODES {
                return Err(Trace::error(
                    "Resource",
                    &format!(
                        "Host value exceeded maximum node inspection limit ({} nodes)",
                        MAX_HOST_VALUE_NODES
                    ),
                    vec![self.current_span()],
                ));
            }
            if visited > 256 {
                if let Some(id) = node.heap_identity() {
                    if !seen.get_or_insert_with(BTreeSet::new).insert(id) {
                        continue;
                    }
                }
            }
            match node {
                Data::String(s) | Data::Kind(s) => bytes = bytes.saturating_add(s.len()),
                Data::Bytes(b) => bytes = bytes.saturating_add(b.len()),
                Data::FloatArray(v) => {
                    bytes = bytes.saturating_add(v.len().saturating_mul(core::mem::size_of::<f64>()))
                }
                Data::Regex(rx) => {
                    bytes = bytes.saturating_add(rx.source.len() + core::mem::size_of::<Data>())
                }
                Data::Rat(_) => bytes = bytes.saturating_add(core::mem::size_of::<crate::common::rat::Rat>()),
                Data::Label(lbl) => {
                    bytes = bytes.saturating_add(lbl.0.len() + core::mem::size_of::<Data>());
                    stack.push(&lbl.1);
                }
                Data::Tuple(t) => {
                    bytes = bytes.saturating_add(t.len().saturating_mul(core::mem::size_of::<Data>()));
                    for item in t.iter() {
                        stack.push(item);
                    }
                }
                Data::List(ls) => {
                    bytes = bytes.saturating_add(ls.len().saturating_mul(core::mem::size_of::<Data>()));
                    for item in ls.iter() {
                        stack.push(item);
                    }
                }
                Data::Record(rec) => {
                    bytes = bytes.saturating_add(rec.len().saturating_mul(core::mem::size_of::<Data>() + 24));
                    for (k, v) in rec.iter() {
                        bytes = bytes.saturating_add(k.len());
                        stack.push(v);
                    }
                }
                Data::Map(m) => {
                    bytes = bytes.saturating_add(m.len().saturating_mul(core::mem::size_of::<Data>() * 2 + 24));
                    for (k, v) in m.iter() {
                        stack.push(k);
                        stack.push(v);
                    }
                }
                Data::Set(s) => {
                    bytes = bytes.saturating_add(s.len().saturating_mul(core::mem::size_of::<Data>() + 24));
                    for item in s.iter() {
                        stack.push(item);
                    }
                }
                Data::PartialBuiltin(pb) => {
                    bytes = bytes.saturating_add(
                        pb.0.args
                            .len()
                            .saturating_add(2)
                            .saturating_mul(core::mem::size_of::<Data>()),
                    );
                    for item in &pb.0.args {
                        stack.push(item);
                    }
                }
                _ => {}
            }
            if self.allocated_bytes.saturating_add(bytes) > limit {
                return self.charge_bytes(bytes);
            }
        }
        self.charge_bytes(bytes)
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
        trampoline.emit_bytes(&mut split_number(arg_idx));
        trampoline.emit(Opcode::Con);
        trampoline.emit_bytes(&mut split_number(callee_idx));
        trampoline.emit(Opcode::Call);

        Fiber::init(Closure::wrap(Arc::new(trampoline)))
    }

    /// Invokes a compiled [`Closure`] with a single argument inside a fresh,
    /// pure [`Fiber`].
    pub fn call_closure(callee: Closure, arg: Data, call_span: Span) -> Result<Data, Trace> {
        Fiber::init_call(callee, arg, call_span).eval()
    }

    /// Invokes a compiled [`Closure`] inside a resource-bounded pure [`Fiber`].
    /// Used by compile-time macro expansion (`Expander`) so untrusted macros
    /// cannot hang or OOM the compiler host.
    pub fn call_closure_bounded(
        callee: Closure,
        arg: Data,
        call_span: Span,
        max_frames: usize,
        step_budget: usize,
        memory_budget: usize,
    ) -> Result<Data, Trace> {
        Self::call_closure_bounded_with_steps(
            callee,
            arg,
            call_span,
            max_frames,
            step_budget,
            memory_budget,
        )
        .map(|(val, _)| val)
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

    /// Advances to the next instruction.
    #[inline]
    fn next(&mut self) {
        self.ip += 1;
    }

    /// Advances IP, returns `Ok`. Used in Bytecode implementations.
    #[inline]
    fn done(&mut self) -> Result<(), Trace> {
        self.next();
        Ok(())
    }

    /// Returns the current instruction as a byte.
    #[inline]
    fn peek_byte(&mut self) -> u8 {
        self.closure.lambda.code[self.ip]
    }

    /// Returns whether the program has terminated
    #[inline]
    fn is_terminated(&mut self) -> bool {
        self.ip >= self.closure.lambda.code.len()
    }

    /// Builds the next number in the bytecode stream.
    /// See `utils::number` for more.
    #[inline]
    fn next_number(&mut self) -> usize {
        self.next();
        let remaining = &self.closure.lambda.code[self.ip..];
        let (index, eaten) = build_number(remaining);
        self.ip += eaten - 1; // ip left on next op
        return index;
    }

    #[inline]
    fn current_span(&self) -> Span {
        self.closure.lambda.index_span(self.ip)
    }

    // core interpreter loop

    /// Disassembles and interprets a single (potentially fallible) bytecode op.
    /// The op definitions follow in the next `impl` block.
    /// To see what each op does, check `common::opcode::Opcode`.
    fn step(&mut self) -> Result<Tick, Trace> {
        let opcode = Opcode::from_byte(self.peek_byte());

        match opcode {
            Opcode::Con => self.con().map(|()| Tick::Continue),
            Opcode::NotInit => self.not_init().map(|()| Tick::Continue),
            Opcode::Del => self.del().map(|()| Tick::Continue),
            Opcode::Copy => self.copy_val().map(|()| Tick::Continue),
            Opcode::Capture => self.capture().map(|()| Tick::Continue),
            Opcode::Save => self.save().map(|()| Tick::Continue),
            Opcode::SaveCap => self.save_cap().map(|()| Tick::Continue),
            Opcode::Load => self.load().map(|()| Tick::Continue),
            Opcode::Move => self.move_local().map(|()| Tick::Continue),
            Opcode::LoadCap => self.load_cap().map(|()| Tick::Continue),
            Opcode::Call => self.call(),
            Opcode::Return => self.return_val(),
            Opcode::Closure => self.closure().map(|()| Tick::Continue),
            Opcode::Label => self.label().map(|()| Tick::Continue),
            Opcode::Tuple => self.tuple().map(|()| Tick::Continue),
            Opcode::Effect => self.effect().map(|()| Tick::Continue),
            Opcode::Handler => self.handler(),
            Opcode::List => self.list().map(|()| Tick::Continue),
            Opcode::Record => self.record().map(|()| Tick::Continue),
            Opcode::RecordUpdate => self.record_update().map(|()| Tick::Continue),
            Opcode::Field => self.field(),
            Opcode::UnData => self.un_data().map(|()| Tick::Continue),
            Opcode::UnLabel => self.un_label().map(|()| Tick::Continue),
            Opcode::UnTuple => self.un_tuple().map(|()| Tick::Continue),
            Opcode::UnList => self.un_list().map(|()| Tick::Continue),
            Opcode::UnListSlice => self.un_list_slice().map(|()| Tick::Continue),
            Opcode::UnRecord => self.un_record().map(|()| Tick::Continue),
            Opcode::Add => self.add().map(|()| Tick::Continue),
            Opcode::Sub => self.sub().map(|()| Tick::Continue),
            Opcode::Neg => self.neg().map(|()| Tick::Continue),
            Opcode::Mul => self.mul().map(|()| Tick::Continue),
            Opcode::Div => self.div(),
            Opcode::Rem => self.rem(),
            Opcode::Pow => self.pow(),
            Opcode::Equal => self.equal().map(|()| Tick::Continue),
            Opcode::NotEqual => self.not_equal().map(|()| Tick::Continue),
            Opcode::Less => self.less().map(|()| Tick::Continue),
            Opcode::Greater => self.greater().map(|()| Tick::Continue),
            Opcode::LessEqual => self.less_equal().map(|()| Tick::Continue),
            Opcode::GreaterEqual => self.greater_equal().map(|()| Tick::Continue),
            Opcode::Jump => self.jump().map(|()| Tick::Continue),
            Opcode::JumpIfFalse => self.jump_if_false().map(|()| Tick::Continue),
            Opcode::TryUnData => self.try_un_data().map(|()| Tick::Continue),
            Opcode::TryUnLabel => self.try_un_label().map(|()| Tick::Continue),
            Opcode::TryTupleLen => self.try_tuple_len().map(|()| Tick::Continue),
            Opcode::TryListLen => self.try_list_len().map(|()| Tick::Continue),
            Opcode::TryRecordField => self.try_record_field().map(|()| Tick::Continue),
            Opcode::MatchFail => self.match_fail(),
            Opcode::LoadSelf => self.load_self().map(|()| Tick::Continue),
            Opcode::InitRecGroup => self.init_rec_group().map(|()| Tick::Continue),
            Opcode::Raise => self.raise_condition(false),
            Opcode::Warn => self.raise_condition(true),
            Opcode::Restart => self.restart(),
            Opcode::IsCondition => self.is_condition().map(|()| Tick::Continue),
            Opcode::Defer => self.register_defer().map(|()| Tick::Continue),
            Opcode::Noop => self.done().map(|()| Tick::Continue),
        }
    }

    fn unwind(&mut self) {
        // restore suspended callee
        let suspend = self.stack.pop_frame(); // remove the frame
        self.ip = suspend.ip;
        self.closure = suspend.closure;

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
            self.rearm_declined_prompts();
            let signal = input.unwrap_or(ResumeSignal::Value(Data::Unit));

            match signal {
                ResumeSignal::Value(val) => {
                    if let Err(trace) = self.charge_host_value(&val) {
                        pending_error = Some(trace);
                    } else {
                        self.stack.push_data(val);
                    }
                }
                ResumeSignal::InvokeRestart(name, arg) => match self.dispatch_restart(name, arg) {
                    Ok(Tick::Continue) => {}
                    Ok(Tick::Yield(effect)) => {
                        self.awaiting_effect = true;
                        return Ok(Step::Effect(effect));
                    }
                    Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                    Err(trace) => pending_error = Some(trace),
                },
            }
        }

        self.drive_loop(pending_error)
    }

    /// Returns `true` when this fiber has exhausted its configured step or
    /// memory budget (or is handling a budget/resource exhaustion trace), in
    /// which case untrusted user `defer` bodies must NOT run.
    #[inline]
    fn is_budget_exhausted(&self, trace: &Trace) -> bool {
        matches!(trace.kind(), "Budget" | "Resource")
            || self.step_budget == Some(0)
            || self
                .memory_budget
                .map(|limit| self.allocated_bytes >= limit)
                .unwrap_or(false)
    }

    /// Flat, 100% iterative single-stack interpreter loop executing bytecode,
    /// segmented continuation prompts, and LIFO `defer` cleanups without any
    /// recursive Rust calls between error unwinding and execution.
    fn drive_loop(&mut self, mut pending_error: Option<Trace>) -> Result<Step, Trace> {
        loop {
            if let Some(trace) = pending_error.take() {
                match self.prepare_error_with_defers(trace) {
                    Ok(Some(step)) => return Ok(step),
                    Ok(None) => {}
                    Err(unwound) => return Err(unwound),
                }
            }

            let mut step_error: Option<Trace> = None;
            while !self.is_terminated() {
                if let Some(ref mut remaining) = self.step_budget {
                    if *remaining == 0 {
                        step_error = Some(Trace::error(
                            "Budget",
                            "Fiber exceeded its configured instruction step budget",
                            vec![self.current_span()],
                        ));
                        break;
                    }
                    *remaining -= 1;
                }
                match self.step() {
                    Ok(Tick::Continue) => {}
                    Ok(Tick::Yield(effect)) => {
                        let start = self.prompts.len();
                        match self.dispatch_yield(effect, start) {
                            Ok(Tick::Continue) => {}
                            Ok(Tick::Yield(escaped)) => {
                                self.awaiting_effect = true;
                                return Ok(Step::Effect(escaped));
                            }
                            Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                            Err(trace) => {
                                step_error = Some(trace);
                                break;
                            }
                        }
                    }
                    Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                    Err(trace) => {
                        step_error = Some(trace);
                        break;
                    }
                }
            }

            if let Some(trace) = step_error {
                pending_error = Some(trace);
                continue;
            }

            let value = if self.stack.has_value_above_frame() {
                self.stack.pop_data()
            } else {
                Data::Unit
            };

            let mut exec_order = Vec::new();
            while let Some(exit) = self.frame_exits.pop() {
                Self::drain_frame_exit_defers(exit, &mut exec_order);
            }
            // Restore empty root exit slot so root cleanups have valid frame_exits alignment.
            self.frame_exits.push(FrameExit::default());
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
        // After unwinding to root frame, keep `frame_exits` aligned with `stack.frames` (len 1).
        self.frame_exits.clear();
        self.frame_exits.push(FrameExit::default());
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

    /// Collects every pending `defer` cleanup from `self` (live frames,
    /// unconsumed handler segments, and any queued `Cleanup` prompts) in exact
    /// innermost-first execution order.
    fn drain_all_defers(&mut self, exec_order: &mut Vec<(Closure, Span)>) {
        // Walk frames from innermost (top) down to root, interleaving any
        // queued `Cleanup` prompts anchored at each frame level.
        while let Some(exit) = self.frame_exits.pop() {
            let cur_frame = self.frame_exits.len();
            Self::drain_frame_exit_defers(exit, exec_order);
            while self
                .prompts
                .last()
                .map(|p| p.base_frame >= cur_frame)
                .unwrap_or(false)
            {
                if let Some(prompt) = self.prompts.pop() {
                    if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                        while let Some(item) = remaining.pop() {
                            exec_order.push(item);
                        }
                    }
                }
            }
        }
        while let Some(prompt) = self.prompts.pop() {
            if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                while let Some(item) = remaining.pop() {
                    exec_order.push(item);
                }
            }
        }
    }

    /// Collects every pending `defer` cleanup from an aborted [`StackSegment`]
    /// in exact innermost-first execution order.
    fn drain_segment_defers(mut seg: StackSegment, exec_order: &mut Vec<(Closure, Span)>) {
        while let Some(exit) = seg.frame_exits.pop() {
            let cur_frame = seg.frame_exits.len();
            Self::drain_frame_exit_defers(exit, exec_order);
            while seg
                .prompts
                .last()
                .map(|p| p.base_frame >= cur_frame)
                .unwrap_or(false)
            {
                if let Some(prompt) = seg.prompts.pop() {
                    if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                        while let Some(item) = remaining.pop() {
                            exec_order.push(item);
                        }
                    }
                }
            }
        }
        while let Some(prompt) = seg.prompts.pop() {
            if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                while let Some(item) = remaining.pop() {
                    exec_order.push(item);
                }
            }
        }
    }

    /// Drains a single frame's `defer` cleanups and any unconsumed aborted
    /// handler continuation's inner `defer`s in innermost-first execution order.
    fn drain_frame_exit_defers(mut exit: FrameExit, exec_order: &mut Vec<(Closure, Span)>) {
        if let Some(handle) = exit.owned_cont.take() {
            // Only abort if no returned closure (such as `run-state` or a
            // generator coroutine) still holds a live `resume` reference.
            if Arc::strong_count(&handle.0) == 1 {
                if let Some(boxed) = lock_unpoisoned(&handle.0).take() {
                    let cont = *boxed
                        .downcast::<Continuation>()
                        .expect("ContinuationHandle must contain a Continuation");
                    Self::drain_segment_defers(cont.segment, exec_order);
                }
            }
        }
        while let Some(item) = exit.defers.pop() {
            exec_order.push(item);
        }
    }

    /// Starts executing a LIFO queue (`queue.pop()` = next) of `defer` cleanup
    /// closures directly on this [`Fiber`]'s stack via a [`PromptKind::Cleanup`]
    /// delimiter, running `finish` once the last cleanup returns.
    fn start_cleanup_queue(
        &mut self,
        mut queue: Vec<(Closure, Span)>,
        finish: CleanupFinish,
    ) -> Result<Tick, Trace> {
        if let Some((first_closure, _span)) = queue.pop() {
            let base_frame = self.stack.frame_depth() - 1;
            self.prompts.push(Prompt {
                base_frame,
                kind: PromptKind::Cleanup {
                    remaining: queue,
                    finish,
                },
            });
            self.enter_closure(first_closure, Data::Unit, None)?;
            Ok(Tick::Continue)
        } else {
            self.complete_cleanup_finish(finish)
        }
    }

    fn complete_cleanup_finish(&mut self, finish: CleanupFinish) -> Result<Tick, Trace> {
        match finish {
            CleanupFinish::FinishReturn { val, locals } => {
                self.stack.discard(locals);
                let suspend = self.stack.pop_frame();
                self.ip = suspend.ip;
                self.closure = suspend.closure;
                self.frame_exits.pop();
                self.finish_return_to_frame(val)
            }
            CleanupFinish::CompleteRoot(val) => Ok(Tick::Done(val)),
            CleanupFinish::EnterRestart { dispatch, arg } => {
                self.enter_closure(dispatch, arg, None)?;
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

    /// Load a constant and push it onto the stack.
    #[inline]
    fn con(&mut self) -> Result<(), Trace> {
        // get the constant index
        let index = self.next_number();

        self.stack
            .push_data(self.closure.lambda.constants[index].clone());
        self.done()
    }

    #[inline]
    fn not_init(&mut self) -> Result<(), Trace> {
        Err(Trace::error(
            "Bytecode",
            "Opcode::NotInit cannot be executed directly",
            vec![self.current_span()],
        ))
    }

    /// Moves the top value on the stack to the heap,
    /// replacing it with a reference to the heapified value (preserving
    /// existing `Slot::RecSlot` cells intact).
    #[inline]
    fn capture(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let _ = self.stack.local_upvalue(index);
        self.done()
    }

    /// Initializes a cycle-free [`RecGroup`] across `count` local slots in the
    /// current stack frame.
    fn init_rec_group(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut locals = Vec::with_capacity(count);
        for _ in 0..count {
            locals.push(self.next_number());
        }
        self.stack.init_rec_group(&locals);
        self.done()
    }

    /// Pushes a clone of the currently executing closure onto the stack
    /// (cycle-free direct self-recursion).
    #[inline]
    fn load_self(&mut self) -> Result<(), Trace> {
        self.stack
            .push_data(Data::Closure(Box::new(self.closure.clone())));
        self.done()
    }

    /// Save the topmost value on the stack into a variable.
    #[inline]
    fn save(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        self.stack.set_local(index);
        self.done()
    }

    /// Save the topmost value on the stack into a captured variable.
    #[inline]
    fn save_cap(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let data = self.stack.pop_data();
        self.closure.captures[index].store(data);
        self.done()
    }

    /// Push a copy of a variable's value onto the stack.
    #[inline]
    fn load(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let data = match self.stack.local_data(index) {
            Some(data) => data,
            None => {
                return Err(Trace::error(
                    "Reference",
                    "Variable accessed before initialization",
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(data);
        self.done()
    }

    /// Moves a local variable's value onto the stack at its static last use,
    /// preserving `Arc::strong_count == 1` for Functional-but-in-Place CoW reuse.
    #[inline]
    fn move_local(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let data = match self.stack.move_local_data(index) {
            Some(data) => data,
            None => {
                return Err(Trace::error(
                    "Reference",
                    "Variable accessed before initialization",
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(data);
        self.done()
    }

    /// Load a captured variable from the current closure.
    #[inline]
    fn load_cap(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let data = match self.closure.captures[index].load() {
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
        self.done()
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
        let index = self.next_number();

        let lambda = match self.closure.lambda.constants[index].clone() {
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

        for captured in lambda.captures.iter() {
            let reference = match captured {
                Captured::Local(index) => self.stack.local_upvalue(*index),
                Captured::Nonlocal(upvalue) => self.closure.captures[*upvalue].clone(),
            };
            if let Upvalue::WeakGroup { ref group, .. } = reference {
                if let Some(strong) = group.upgrade() {
                    closure.retain_rec_group(strong);
                }
            }
            closure.captures.push(reference)
        }

        self.stack.push_data(Data::Closure(Box::new(closure)));
        self.done()
    }
}
