use std::sync::Arc;

use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{ContinuationHandle, Data, ProtocolHandle},
        effect::Effect,
        lambda::{Captured, Lambda},
        number::{build_number, split_number},
        opcode::Opcode,
        span::Span,
    },
    vm::{stack::Stack, trace::Trace},
};

mod builtins;
mod effects;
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

/// One-shot delimited continuation state stored inside [`ContinuationHandle`].
struct Continuation {
    fiber: Fiber,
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
    /// suspended child continuation so aborting without calling `resume` /
    /// `invoke-restart` / `decline` still runs the child's pending `defer`s.
    owned_cont: Option<ContinuationHandle>,
    /// Strong handles to protocols currently dispatching in this frame so
    /// weakened self-recursive captures remain alive until the frame exits.
    pinned_protocols: Vec<ProtocolHandle>,
}

#[derive(Debug)]
enum CleanupFinish {
    /// Finished frame cleanups during `Opcode::Return`; push `val` onto the
    /// restored caller stack and keep running.
    PushReturn(Data),
    /// Finished root-frame cleanups right before top-level completion.
    CompleteRoot(Data),
    /// Finished aborted inner-fiber cleanups before entering a `restart` arm.
    EnterRestart {
        dispatch: Closure,
        arg: Data,
        tail_locals: Option<usize>,
    },
    /// Finished all pending cleanups during error unwinding; return `trace`.
    PropagateError(Trace),
}

#[derive(Debug)]
enum PendingResume {
    /// A `handle` block declined/forwarded an effect upward and is awaiting
    /// the outer handler's [`ResumeSignal`] to pass back into `child`.
    Forward {
        child: Box<Fiber>,
        dispatch: Closure,
        span: Span,
        tail_locals: Option<usize>,
    },
    /// A `restart` scope appended its restart names to a bubbling condition
    /// and yielded it upward; on resume, either catches a matching
    /// `InvokeRestart` or forwards the signal down into `child`.
    Restart {
        child: Box<Fiber>,
        names: Vec<String>,
        dispatch: Closure,
        span: Span,
        tail_locals: Option<usize>,
    },
    /// Running one or more `defer` cleanup thunks (one of which yielded an
    /// algebraic effect) before finishing a return, restart, or error unwind.
    Cleanup {
        queue: Vec<(Closure, Span)>,
        active: Box<Fiber>,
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
    pending: Option<PendingResume>,
    frame_exits: Vec<FrameExit>,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    allocated_bytes: usize,
}

// NOTE: use Opcode::same and Opcode.to_byte() rather than actual bytes
// Don't worry, the compiler *should* get rid of this overhead and just use
// bytes

// this impl contains initialization, helper functions, and the core interpreter
// loop the next impl contains opcode implementations
impl Fiber {
    /// Initialize a new Fiber.
    /// To run the Fiber, a lambda must be passed to it through `run`.
    pub fn init(closure: Closure) -> Fiber {
        let mut fiber = Fiber {
            closure,
            stack: Stack::init(),
            ip: 0,
            awaiting_effect: false,
            pending: None,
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

    /// Builds a fresh [`Fiber`] ready to call `callee(arg)` via a 3-instruction
    /// trampoline (`Con arg`, `Con callee`, `Call`).
    pub fn init_call(callee: Closure, arg: Data, call_span: Span) -> Fiber {
        let mut trampoline = Lambda::empty();
        let callee_idx = trampoline.constants.len();
        trampoline.constants.push(Data::Closure(Box::new(callee)));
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
        Fiber::init_call(callee, arg, call_span)
            .with_max_frames(max_frames)
            .with_step_budget(step_budget)
            .with_memory_budget(memory_budget)
            .eval()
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

    /// Advances IP and returns the current instruction as a byte.
    #[allow(dead_code)]
    #[inline]
    fn next_byte(&mut self) -> u8 {
        self.next();
        self.peek_byte()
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
            Opcode::FFICall => self.ffi_call().map(|()| Tick::Continue),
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
            Opcode::Print => self.print().map(|()| Tick::Continue),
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
            Opcode::Pow => self.pow().map(|()| Tick::Continue),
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
            Opcode::Protocol => self.protocol().map(|()| Tick::Continue),
            Opcode::ProtocolMethod => self.protocol_method().map(|()| Tick::Continue),
            Opcode::ExtendProtocol => self.extend_protocol(),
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
            self.ip -= 1;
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
        if self.awaiting_effect {
            self.awaiting_effect = false;
            let signal = input.unwrap_or(ResumeSignal::Value(Data::Unit));

            if let Some(pending) = self.pending.take() {
                let tick = match pending {
                    PendingResume::Forward {
                        child,
                        dispatch,
                        span,
                        tail_locals,
                    } => self.drive_handled(*child, dispatch, span, Some(signal), tail_locals),
                    PendingResume::Restart {
                        child,
                        names,
                        dispatch,
                        span,
                        tail_locals,
                    } => self.resume_restart(*child, names, dispatch, span, signal, tail_locals),
                    PendingResume::Cleanup {
                        queue,
                        active,
                        finish,
                    } => self.run_cleanup_queue(queue, Some((active, signal)), finish),
                };
                match tick {
                    Ok(Tick::Continue) => {}
                    Ok(Tick::Yield(effect)) => {
                        self.awaiting_effect = true;
                        return Ok(Step::Effect(effect));
                    }
                    Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                    Err(trace) => return self.handle_error_with_defers(trace),
                }
            } else {
                match signal {
                    ResumeSignal::Value(val) => self.stack.push_data(val),
                    ResumeSignal::InvokeRestart(name, _) => {
                        let span = self.closure.lambda.index_span(self.ip.saturating_sub(1));
                        let trace = Trace::error(
                            "Restart",
                            &format!("No active restart named `{}` on the live stack", name),
                            vec![span],
                        );
                        return self.handle_error_with_defers(trace);
                    }
                }
            }
        }

        while !self.is_terminated() {
            if let Some(ref mut remaining) = self.step_budget {
                if *remaining == 0 {
                    let trace = Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget",
                        vec![self.current_span()],
                    );
                    return self.handle_error_with_defers(trace);
                }
                *remaining -= 1;
            }
            match self.step() {
                Ok(Tick::Continue) => {}
                Ok(Tick::Yield(effect)) => {
                    self.awaiting_effect = true;
                    return Ok(Step::Effect(effect));
                }
                Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                Err(trace) => return self.handle_error_with_defers(trace),
            }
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
        if !exec_order.is_empty() {
            exec_order.reverse();
            match self.run_cleanup_queue(exec_order, None, CleanupFinish::CompleteRoot(value)) {
                Ok(Tick::Done(val)) => return Ok(Step::Done(val)),
                Ok(Tick::Yield(effect)) => {
                    self.awaiting_effect = true;
                    return Ok(Step::Effect(effect));
                }
                Ok(Tick::Continue) => unreachable!("CompleteRoot must yield or return Done"),
                Err(trace) => return Err(trace),
            }
        }

        Ok(Step::Done(value))
    }

    /// Unwinds the error trace and drains any remaining `defer` cleanups across
    /// all live frames (innermost-first) before returning `Err(trace)`.
    fn handle_error_with_defers(&mut self, trace: Trace) -> Result<Step, Trace> {
        let mut exec_order = Vec::new();
        self.drain_all_defers(&mut exec_order);
        let unwound = self.unwind_trace(trace);
        if exec_order.is_empty() {
            return Err(unwound);
        }
        exec_order.reverse();
        match self.run_cleanup_queue(exec_order, None, CleanupFinish::PropagateError(unwound)) {
            Ok(Tick::Yield(effect)) => {
                self.awaiting_effect = true;
                Ok(Step::Effect(effect))
            }
            Ok(Tick::Done(val)) => Ok(Step::Done(val)),
            Ok(Tick::Continue) => unreachable!("PropagateError must yield or return Err"),
            Err(err) => Err(err),
        }
    }

    /// Recursively collects every pending `defer` cleanup from `self` and any
    /// nested child fibers in exact innermost-first execution order.
    fn drain_all_defers(&mut self, exec_order: &mut Vec<(Closure, Span)>) {
        if let Some(pending) = self.pending.take() {
            match pending {
                PendingResume::Forward { mut child, .. }
                | PendingResume::Restart { mut child, .. } => {
                    child.drain_all_defers(exec_order);
                }
                PendingResume::Cleanup {
                    mut queue,
                    mut active,
                    ..
                } => {
                    active.drain_all_defers(exec_order);
                    while let Some(item) = queue.pop() {
                        exec_order.push(item);
                    }
                }
            }
        }
        while let Some(exit) = self.frame_exits.pop() {
            Self::drain_frame_exit_defers(exit, exec_order);
        }
    }

    /// Drains a single frame's `defer` cleanups and any unconsumed aborted
    /// handler continuation's inner `defer`s in innermost-first execution order.
    fn drain_frame_exit_defers(mut exit: FrameExit, exec_order: &mut Vec<(Closure, Span)>) {
        if let Some(handle) = exit.owned_cont.take() {
            // Only abort if no returned closure (such as `run-state` or a
            // generator coroutine) still holds a live `resume` reference.
            if Arc::strong_count(&handle.0) == 1 {
                if let Some(boxed) = handle.0.lock().unwrap().take() {
                    let mut cont = *boxed
                        .downcast::<Continuation>()
                        .expect("ContinuationHandle must contain a Continuation");
                    cont.fiber.drain_all_defers(exec_order);
                }
            }
        }
        while let Some(item) = exit.defers.pop() {
            exec_order.push(item);
        }
    }

    /// Runs a LIFO stack (`queue.pop()`) of `defer` cleanup closures, yielding
    /// any algebraic effects they raise to outer handlers/hosts before running
    /// `finish`.
    fn run_cleanup_queue(
        &mut self,
        mut queue: Vec<(Closure, Span)>,
        mut active_resume: Option<(Box<Fiber>, ResumeSignal)>,
        finish: CleanupFinish,
    ) -> Result<Tick, Trace> {
        loop {
            let (mut child, input) = if let Some((active, sig)) = active_resume.take() {
                (*active, Some(sig))
            } else if let Some((cleanup_closure, span)) = queue.pop() {
                let mut f = Fiber::init_call(cleanup_closure, Data::Unit, span);
                f.max_frames = self.max_frames;
                (f, None)
            } else {
                break;
            };

            child.step_budget = self.step_budget;
            child.memory_budget = self.memory_budget;
            child.allocated_bytes = self.allocated_bytes;
            let stepped = child.resume_signal(input);
            self.step_budget = child.step_budget;
            self.allocated_bytes = child.allocated_bytes;

            match stepped? {
                Step::Done(_) => {}
                Step::Effect(effect) => {
                    self.pending = Some(PendingResume::Cleanup {
                        queue,
                        active: Box::new(child),
                        finish,
                    });
                    return Ok(Tick::Yield(effect));
                }
            }
        }

        match finish {
            CleanupFinish::PushReturn(val) => {
                self.stack.push_data(val);
                Ok(Tick::Continue)
            }
            CleanupFinish::CompleteRoot(val) => Ok(Tick::Done(val)),
            CleanupFinish::EnterRestart {
                dispatch,
                arg,
                tail_locals,
            } => {
                self.enter_closure(dispatch, arg, tail_locals)?;
                Ok(Tick::Continue)
            }
            CleanupFinish::PropagateError(trace) => Err(trace),
        }
    }

    fn collect_pending_spans(&self, spans: &mut Vec<Span>) {
        if let Some(pending) = &self.pending {
            let child = match pending {
                PendingResume::Forward { child, .. } => child,
                PendingResume::Restart { child, .. } => child,
                PendingResume::Cleanup { active, .. } => active,
            };
            child.collect_pending_spans(spans);
            let child_span = child.closure.lambda.index_span(child.ip.saturating_sub(1));
            spans.push(child_span);
        }
    }

    fn build_unhandled_effect_trace(&self, effect: &Effect) -> Trace {
        let mut spans = Vec::new();
        self.collect_pending_spans(&mut spans);
        spans.push(self.closure.lambda.index_span(self.ip.saturating_sub(1)));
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
                        let mut spans = Vec::new();
                        self.collect_pending_spans(&mut spans);
                        spans.push(self.closure.lambda.index_span(self.ip.saturating_sub(1)));
                        let kind = if effect.is_condition() {
                            "Condition"
                        } else {
                            "Effect"
                        };
                        let trace = Trace::error(kind, &msg, spans);
                        self.awaiting_effect = false;
                        step = self.handle_error_with_defers(trace)?;
                    }
                    None => {
                        if effect.is_warning() {
                            step = self.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                        } else {
                            let trace = self.build_unhandled_effect_trace(&effect);
                            self.awaiting_effect = false;
                            step = self.handle_error_with_defers(trace)?;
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
        self.stack.push_not_init();
        self.done()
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
        let data = self.stack.pop_data();
        self.stack.push_data(data.clone());
        self.stack.push_data(data);
        self.done()
    }

    #[inline]
    fn print(&mut self) -> Result<(), Trace> {
        let data = self.stack.pop_data();
        println!("{}", data);
        self.stack.push_data(data);
        self.done()
    }


    fn closure(&mut self) -> Result<(), Trace> {
        let index = self.next_number();

        let lambda = match self.closure.lambda.constants[index].clone() {
            Data::Lambda(lambda) => lambda,
            _ => unreachable!("Expected a lambda to be wrapped with a closure"),
        };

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


    fn ffi_call(&mut self) -> Result<(), Trace> {
        Err(Trace::error(
            "FFI",
            "Legacy FFI opcode is deprecated; use algebraic effects instead",
            vec![self.current_span()],
        ))
    }
}
