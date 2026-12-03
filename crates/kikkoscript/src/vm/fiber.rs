use std::{
    collections::{BTreeMap, BTreeSet},
    mem,
    sync::{Arc, Mutex},
};

use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{Builtin, ContinuationHandle, Data, ProtocolHandle},
        effect::{Effect, EffectId},
        lambda::{Captured, Lambda},
        number::{build_number, split_number},
        opcode::Opcode,
        span::Span,
    },
    vm::{slot::Suspend, stack::Stack, trace::Trace},
};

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
    /// pure [`Fiber`]. Used by compile-time macro expansion (`Expander`).
    pub fn call_closure(callee: Closure, arg: Data, call_span: Span) -> Result<Data, Trace> {
        Fiber::init_call(callee, arg, call_span).eval()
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
            Opcode::ExtendProtocol => self.extend_protocol().map(|()| Tick::Continue),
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
            let stepped = child.resume_signal(input);
            self.step_budget = child.step_budget;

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

    #[inline]
    fn label(&mut self) -> Result<(), Trace> {
        let kind = match self.stack.pop_data() {
            Data::Kind(name) => name,
            _ => unreachable!(),
        };
        let data = self.stack.pop_data();
        self.stack.push_data(Data::Label(kind, Box::new(data)));
        self.done()
    }

    #[inline]
    fn tuple(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let mut items = vec![];
        for _ in 0..index {
            items.push(self.stack.pop_data())
        }

        items.reverse();
        self.stack.push_data(Data::Tuple(items));
        self.done()
    }

    fn un_data(&mut self) -> Result<(), Trace> {
        let expected = self.stack.pop_data();
        let data = self.stack.pop_data();

        if data != expected {
            return Err(Trace::error(
                "Pattern Matching",
                &format!(
                    "The data '{}' does not match the expected data '{}'",
                    data, expected
                ),
                vec![self.current_span()],
            ));
        }

        self.done()
    }

    fn un_label(&mut self) -> Result<(), Trace> {
        let kind = match self.stack.pop_data() {
            Data::Kind(name) => name,
            _ => unreachable!(),
        };

        let d = match self.stack.pop_data() {
            Data::Label(n, d) if n == kind => d,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' does not match the Label '{}'", other, kind),
                    vec![self.current_span()],
                ))
            }
        };

        self.stack.push_data(*d);
        self.done()
    }

    fn un_tuple(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let t = match self.stack.pop_data() {
            Data::Tuple(t) => t,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a tuple", other),
                    vec![self.current_span()],
                ))
            }
        };

        let length = t.len();
        if index >= length {
            return Err(Trace::error(
                "Indexing",
                &format!(
                    "The tuple '{}' is of length {}, so the index {} is out-of-bounds",
                    Data::Tuple(t),
                    length,
                    index
                ),
                vec![self.current_span()],
            ));
        }

        let data = t[index].clone();
        self.stack.push_data(Data::Tuple(t));
        self.stack.push_data(data);
        self.done()
    }

    /// Allocates a fresh generative [`EffectId`] for an `effect Name`
    /// declaration, popping its name string and pushing `Data::Effect(id, name)`.
    fn effect(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String effect name, found {:?}", other),
        };
        self.stack.push_data(Data::Effect(EffectId::fresh(), name));
        self.done()
    }

    /// Signals a Lisp-style condition (`raise`) or advisory warning (`warn`).
    fn raise_condition(&mut self, is_warning: bool) -> Result<Tick, Trace> {
        let cond = self.stack.pop_data();
        self.next();
        let eff = if is_warning {
            Effect::warning(cond)
        } else {
            Effect::condition(cond)
        };
        Ok(Tick::Yield(eff))
    }

    /// Checks whether the top-of-stack value is a Condition or Warning effect.
    #[inline]
    fn is_condition(&mut self) -> Result<(), Trace> {
        let val = self.stack.pop_data();
        let matched = matches!(val, Data::Effect(id, _) if id.is_condition());
        self.stack.push_data(Data::Boolean(matched));
        self.done()
    }

    /// Installs a `restart <body> { | <name> <pat> -> <recovery> }` scope.
    fn restart(&mut self) -> Result<Tick, Trace> {
        let dispatch = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected restart dispatch Closure, found {:?}", other),
        };
        let names = match self.stack.pop_data() {
            Data::List(items) => items
                .iter()
                .map(|d| match d {
                    Data::String(s) => s.clone(),
                    other => unreachable!("Expected String restart name, found {:?}", other),
                })
                .collect::<Vec<String>>(),
            other => unreachable!("Expected restart names List, found {:?}", other),
        };
        let body_thunk = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected restart body thunk Closure, found {:?}", other),
        };
        let span = self.current_span();

        self.next();
        let tail_locals = self.tail_return_locals();

        let mut child = Fiber::init_call(body_thunk, Data::Unit, span.clone());
        child.max_frames = self.max_frames;
        child.step_budget = self.step_budget;
        self.drive_restart(child, names, dispatch, span, None, tail_locals)
    }

    fn drive_restart(
        &mut self,
        mut child: Fiber,
        names: Vec<String>,
        dispatch: Closure,
        span: Span,
        resume_input: Option<ResumeSignal>,
        tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        child.step_budget = self.step_budget;
        let stepped = child.resume_signal(resume_input);
        self.step_budget = child.step_budget;
        match stepped? {
            Step::Done(val) => {
                self.stack.push_data(val);
                Ok(Tick::Continue)
            }
            Step::Effect(mut effect) => {
                if effect.is_condition() {
                    effect.add_restarts(&names);
                }
                self.pending = Some(PendingResume::Restart {
                    child: Box::new(child),
                    names,
                    dispatch,
                    span,
                    tail_locals,
                });
                Ok(Tick::Yield(effect))
            }
        }
    }

    fn resume_restart(
        &mut self,
        mut child: Fiber,
        names: Vec<String>,
        dispatch: Closure,
        span: Span,
        signal: ResumeSignal,
        tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        match signal {
            ResumeSignal::InvokeRestart(ref name, ref arg)
                if names.iter().any(|offered| offered == name) =>
            {
                // This `restart` scope owns `name`: drain any pending `defer`
                // cleanups from the suspended inner fiber before dropping it
                // and entering the matching recovery arm.
                let mut exec_order = Vec::new();
                child.drain_all_defers(&mut exec_order);
                drop(child);
                let dispatch_arg = Data::Tuple(vec![Data::String(name.clone()), arg.clone()]);
                if exec_order.is_empty() {
                    self.enter_closure(dispatch, dispatch_arg, tail_locals)?;
                    Ok(Tick::Continue)
                } else {
                    exec_order.reverse();
                    self.run_cleanup_queue(
                        exec_order,
                        None,
                        CleanupFinish::EnterRestart {
                            dispatch,
                            arg: dispatch_arg,
                            tail_locals,
                        },
                    )
                }
            }
            other => self.drive_restart(child, names, dispatch, span, Some(other), tail_locals),
        }
    }

    /// Installs an in-language deep effect/condition handler (`handle <body> { ... }`).
    /// Pops `dispatch_fn` and `body_thunk` off the stack and starts executing
    /// `body_thunk ()` inside a child [`Fiber`].
    fn handler(&mut self) -> Result<Tick, Trace> {
        let dispatch = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected handler dispatch Closure, found {:?}", other),
        };
        let body_thunk = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected handle body thunk Closure, found {:?}", other),
        };
        let span = self.current_span();

        self.next();
        let tail_locals = self.tail_return_locals();

        let mut child = Fiber::init_call(body_thunk, Data::Unit, span.clone());
        child.max_frames = self.max_frames;
        child.step_budget = self.step_budget;
        self.drive_handled(child, dispatch, span, None, tail_locals)
    }

    /// Advances a handled child [`Fiber`] until it completes or yields an
    /// effect/condition. If yielded, wraps the suspended child in a one-shot
    /// [`ContinuationHandle`] and enters `dispatch` with all 7 handler
    /// capabilities (`raised_eff`, `payload`, `resume`, `invoke-restart`,
    /// `has-restart`, `available-restarts`, `decline`).
    fn drive_handled(
        &mut self,
        mut child: Fiber,
        dispatch: Closure,
        span: Span,
        resume_input: Option<ResumeSignal>,
        tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        child.step_budget = self.step_budget;
        let stepped = child.resume_signal(resume_input);
        self.step_budget = child.step_budget;
        match stepped? {
            Step::Done(val) => {
                self.stack.push_data(val);
                Ok(Tick::Continue)
            }
            Step::Effect(effect) => {
                let original_effect = effect.clone();
                let restarts_vec = effect.restarts().to_vec();
                let restarts_arc = Arc::new(restarts_vec.clone());
                let available_restarts =
                    Data::list(restarts_vec.into_iter().map(Data::String).collect());
                let raised_eff = Data::Effect(effect.id(), effect.name().to_owned());
                let payload = effect.into_data();
                let cont = ContinuationHandle(Arc::new(Mutex::new(Some(Box::new(
                    Continuation {
                        fiber: child,
                        dispatch: dispatch.clone(),
                        span,
                        original_effect,
                    },
                )))));
                let dispatch_arg = Data::Tuple(vec![
                    raised_eff,
                    payload,
                    Data::Continuation(cont.clone()),
                    Data::RestartInvoker(cont.clone()),
                    Data::RestartChecker(restarts_arc),
                    available_restarts,
                    Data::Decliner(cont.clone()),
                ]);
                self.enter_closure(dispatch, dispatch_arg, tail_locals)?;
                if let Some(exit) = self.frame_exits.last_mut() {
                    exit.owned_cont = Some(cont);
                }
                Ok(Tick::Continue)
            }
        }
    }

    /// Checks whether `self.ip` is in tail position — either directly at
    /// `Opcode::Return`, or following a chain of unconditional `Opcode::Jump`
    /// instructions (e.g. `if` `then`-branch or any `match` arm) directly to
    /// `Opcode::Return`. Returns `Some(locals)` to discard when true.
    ///
    /// Automatically disables frame reuse when the current frame has pending
    /// `defer` cleanups or an unconsumed handler continuation so those cleanups
    /// run *after* the callee returns.
    fn tail_return_locals(&self) -> Option<usize> {
        if let Some(exit) = self.frame_exits.last() {
            if !exit.defers.is_empty() || exit.owned_cont.is_some() {
                return None;
            }
        }
        let code = &self.closure.lambda.code;
        let mut pc = self.ip;
        for _ in 0..64 {
            if pc >= code.len() {
                return None;
            }
            match Opcode::from_byte_safe(code[pc])? {
                Opcode::Return => {
                    if pc + 1 >= code.len() {
                        return None;
                    }
                    let (locals, _) = build_number(&code[pc + 1..]);
                    return Some(locals);
                }
                Opcode::Jump => {
                    if pc + 5 > code.len() {
                        return None;
                    }
                    pc = u32::from_le_bytes([
                        code[pc + 1],
                        code[pc + 2],
                        code[pc + 3],
                        code[pc + 4],
                    ]) as usize;
                }
                _ => return None,
            }
        }
        None
    }

    /// Transitions this fiber into calling `fun(arg)`, reusing the current
    /// frame when `tail_locals` is `Some(locals)`. Expects `self.ip` to already
    /// point past the invoking opcode.
    fn enter_closure(
        &mut self,
        fun: Closure,
        arg: Data,
        tail_locals: Option<usize>,
    ) -> Result<(), Trace> {
        if tail_locals.is_none() && self.stack.frame_depth() >= self.max_frames {
            return Err(Trace::error(
                "StackOverflow",
                &format!(
                    "Maximum call stack depth ({}) exceeded",
                    self.max_frames
                ),
                vec![self.current_span()],
            ));
        }

        // clear the stack if there's a tail call
        // we must do this before we suspend the calling context
        if let Some(locals) = tail_locals {
            self.stack.discard(locals);
        }

        // suspend the calling context
        let old_closure = mem::replace(&mut self.closure, fun);
        let old_ip = mem::replace(&mut self.ip, 0);
        let suspend = Suspend {
            ip: old_ip,
            closure: old_closure,
        };

        // if there's a tail call, we don't bother pushing a new frame
        // the topmost frame doesn't carry any context;
        // that context is intrinsic to the Fiber itself.
        if tail_locals.is_none() {
            self.stack.push_frame(suspend);
            self.frame_exits.push(FrameExit::default());
        }

        // set up the stack for the function call
        self.stack.declare(self.closure.lambda.decls);
        self.stack.push_data(arg);
        Ok(())
    }

    /// Call a function, label constructor, algebraic effect, or delimited
    /// continuation on the top of the stack, passing the next value as an
    /// argument.
    fn call(&mut self) -> Result<Tick, Trace> {
        // get the callable and argument
        let mut callee = self.stack.pop_data();
        let arg = self.stack.pop_data();

        let fun = loop {
            match callee {
                Data::Closure(c) => break *c,
                Data::ProtocolMethod(proto, method) => {
                    let tag = Self::protocol_dispatch_tag(&arg).to_string();
                    let found = {
                        let map = proto.0.impls.lock().unwrap();
                        map.get(&(method.clone(), tag.clone()))
                            .or_else(|| map.get(&(method.clone(), "Any".to_string())))
                            .cloned()
                    };
                    match found {
                        Some(impl_fn) => {
                            callee = impl_fn;
                            continue;
                        }
                        None => {
                            let message = format!(
                                "Protocol `{}.{}` is not implemented for `{}`",
                                proto.0.name, method, tag
                            );
                            let mut fields = BTreeMap::new();
                            fields.insert("protocol".into(), Data::String(proto.0.name.clone()));
                            fields.insert("method".into(), Data::String(method));
                            fields.insert("tag".into(), Data::String(tag));
                            fields.insert("value".into(), arg);
                            fields.insert("message".into(), Data::String(message));
                            self.next();
                            return Ok(Tick::Yield(Effect::condition(Data::Label(
                                "Protocol-Not-Implemented".into(),
                                Box::new(Data::record(fields)),
                            ))));
                        }
                    }
                }
                Data::Label(name, inner) if *inner == Data::Unit => {
                // First-class label constructor: `Some 7` constructs `Label("Some", 7)`.
                self.stack.push_data(Data::Label(name, Box::new(arg)));
                self.next();
                return Ok(Tick::Continue);
            }
            Data::Builtin(builtin) => {
                let res = self.call_builtin(builtin, arg)?;
                self.stack.push_data(res);
                self.next();
                return Ok(Tick::Continue);
            }
            Data::Effect(id, name) => {
                // Advance past `Opcode::Call` so resuming continues cleanly
                // with the handler's return value pushed onto the stack.
                self.next();
                return Ok(Tick::Yield(Effect::new(id, name, arg)));
            }
            Data::Continuation(handle) => {
                let boxed = handle.0.lock().unwrap().take().ok_or_else(|| {
                    Trace::error(
                        "Effect",
                        "One-shot continuation `resume` has already been invoked",
                        vec![self.current_span()],
                    )
                })?;
                let cont = *boxed
                    .downcast::<Continuation>()
                    .expect("ContinuationHandle must contain a Continuation");

                if let Some(exit) = self.frame_exits.last_mut() {
                    if exit.owned_cont.as_ref() == Some(&handle) {
                        exit.owned_cont = None;
                    }
                }
                self.next();
                let tail_locals = self.tail_return_locals();

                return self.drive_handled(
                    cont.fiber,
                    cont.dispatch,
                    cont.span,
                    Some(ResumeSignal::Value(arg)),
                    tail_locals,
                );
            }
            Data::RestartInvoker(handle) => {
                let (restart_name, restart_arg) = match arg {
                    Data::String(name) => (name, Data::Unit),
                    Data::Tuple(mut elems) if elems.len() == 2 => {
                        let val = elems.pop().unwrap();
                        let name = match elems.pop().unwrap() {
                            Data::String(s) => s,
                            other => {
                                return Err(Trace::error(
                                    "Restart",
                                    &format!(
                                        "Expected restart name String as first tuple element, found '{}'",
                                        other
                                    ),
                                    vec![self.current_span()],
                                ))
                            }
                        };
                        (name, val)
                    }
                    other => {
                        return Err(Trace::error(
                            "Restart",
                            &format!(
                                "Expected `invoke-restart (\"name\", value)` or `invoke-restart \"name\"`, found '{}'",
                                other
                            ),
                            vec![self.current_span()],
                        ))
                    }
                };

                let boxed = handle.0.lock().unwrap().take().ok_or_else(|| {
                    Trace::error(
                        "Effect",
                        "One-shot continuation has already been invoked or declined",
                        vec![self.current_span()],
                    )
                })?;
                let cont = *boxed
                    .downcast::<Continuation>()
                    .expect("ContinuationHandle must contain a Continuation");

                if let Some(exit) = self.frame_exits.last_mut() {
                    if exit.owned_cont.as_ref() == Some(&handle) {
                        exit.owned_cont = None;
                    }
                }
                self.next();
                let tail_locals = self.tail_return_locals();

                return self.drive_handled(
                    cont.fiber,
                    cont.dispatch,
                    cont.span,
                    Some(ResumeSignal::InvokeRestart(restart_name, restart_arg)),
                    tail_locals,
                );
            }
            Data::RestartChecker(names) => {
                let name = match arg {
                    Data::String(s) => s,
                    other => {
                        return Err(Trace::error(
                            "Restart",
                            &format!("`has-restart` expects a restart name String, found '{}'", other),
                            vec![self.current_span()],
                        ))
                    }
                };
                self.stack
                    .push_data(Data::Boolean(names.iter().any(|n| n == &name)));
                self.next();
                return Ok(Tick::Continue);
            }
            Data::Decliner(handle) => {
                let boxed = handle.0.lock().unwrap().take().ok_or_else(|| {
                    Trace::error(
                        "Effect",
                        "Cannot `decline`: continuation has already been invoked",
                        vec![self.current_span()],
                    )
                })?;
                let cont = *boxed
                    .downcast::<Continuation>()
                    .expect("ContinuationHandle must contain a Continuation");

                if let Some(exit) = self.frame_exits.last_mut() {
                    if exit.owned_cont.as_ref() == Some(&handle) {
                        exit.owned_cont = None;
                    }
                }
                self.next();
                let tail_locals = self.tail_return_locals();

                self.pending = Some(PendingResume::Forward {
                    child: Box::new(cont.fiber),
                    dispatch: cont.dispatch,
                    span: cont.span,
                    tail_locals,
                });
                return Ok(Tick::Yield(cont.original_effect));
            }
            o => {
                return Err(Trace::error(
                    "Call",
                    &format!("The data '{}' is not a function and can not be called", o),
                    vec![self.current_span()],
                ))
            }
            }
        };

        // TODO: make all programs end in return,
        // so bounds check (i.e. is_terminated) is never required
        self.next();
        let tail_locals = self.tail_return_locals();

        self.enter_closure(fun, arg, tail_locals)?;
        Ok(Tick::Continue)
    }

    /// Registers a zero-arg cleanup closure (`defer <expr>`) to execute LIFO
    /// when the current frame exits (normally, on error, or on aborted
    /// continuation / restart drop).
    fn register_defer(&mut self) -> Result<(), Trace> {
        let closure = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected defer cleanup Closure, found {:?}", other),
        };
        let span = self.current_span();
        if let Some(exit) = self.frame_exits.last_mut() {
            exit.defers.push((closure, span));
        }
        self.done()
    }

    fn protocol_dispatch_tag(val: &Data) -> &str {
        match val {
            Data::Unit => "Unit",
            Data::Boolean(_) => "Bool",
            Data::Integer(_) => "Int",
            Data::Float(_) => "Float",
            Data::String(_) => "String",
            Data::Label(tag, _) | Data::Kind(tag) => tag.as_str(),
            Data::Tuple(_) => "Tuple",
            Data::List(_) => "List",
            Data::Record(_) => "Record",
            Data::Map(_) => "Map",
            Data::Set(_) => "Set",
            Data::Closure(_)
            | Data::Lambda(_)
            | Data::Builtin(_)
            | Data::ProtocolMethod(_, _) => "Function",
            Data::Effect(_, _) => "Effect",
            Data::Protocol(_) => "Protocol",
            _ => "Value",
        }
    }

    fn protocol(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String protocol name, found {:?}", other),
        };
        self.stack
            .push_data(Data::Protocol(ProtocolHandle::fresh(name)));
        self.done()
    }

    fn protocol_method(&mut self) -> Result<(), Trace> {
        let method = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String protocol method name, found {:?}", other),
        };
        let proto = match self.stack.pop_data() {
            Data::Protocol(p) => p,
            other => unreachable!("Expected Data::Protocol handle, found {:?}", other),
        };
        self.stack.push_data(Data::ProtocolMethod(proto, method));
        self.done()
    }

    fn extend_protocol(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let impl_fn = self.stack.pop_data();
            let method_name = match self.stack.pop_data() {
                Data::String(s) => s,
                other => unreachable!("Expected String method name, found {:?}", other),
            };
            pairs.push((method_name, impl_fn));
        }
        pairs.reverse();

        let tags = match self.stack.pop_data() {
            Data::List(items) => items,
            other => unreachable!("Expected target tags List, found {:?}", other),
        };
        let proto = match self.stack.pop_data() {
            Data::Protocol(p) => p,
            other => {
                return Err(Trace::error(
                    "Protocol",
                    &format!("Cannot `extend` non-protocol value '{}'", other),
                    vec![self.current_span()],
                ))
            }
        };

        let mut table = proto.0.impls.lock().unwrap();
        for (method_name, impl_fn) in pairs {
            for tag_data in tags.iter() {
                if let Data::String(tag) = tag_data {
                    table.insert((method_name.clone(), tag.clone()), impl_fn.clone());
                }
            }
        }
        drop(table);

        self.stack.push_data(Data::Unit);
        self.done()
    }

    /// Return a value from a function.
    /// End the execution of the current lambda.
    /// Takes the number of locals on the stack
    /// Relpaces the last frame with the value on the top of the stack.
    /// Expects the stack to be a `[..., Frame, Local 1, ..., Local N, Data]`
    fn return_val(&mut self) -> Result<Tick, Trace> {
        // the value to be returned
        let val = self.stack.pop_data();

        // clear all locals
        let locals = self.next_number();
        self.stack.discard(locals);

        // restore suspended callee
        let suspend = self.stack.pop_frame(); // remove the frame
        self.ip = suspend.ip;
        self.closure = suspend.closure;

        // drain any `defer` cleanups (and aborted handler continuations)
        // belonging to the exiting frame before delivering `val` to the caller.
        let mut exec_order = Vec::new();
        if let Some(exit) = self.frame_exits.pop() {
            Self::drain_frame_exit_defers(exit, &mut exec_order);
        }
        if exec_order.is_empty() {
            self.stack.push_data(val);
            Ok(Tick::Continue)
        } else {
            exec_order.reverse();
            self.run_cleanup_queue(exec_order, None, CleanupFinish::PushReturn(val))
        }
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

    fn add(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l + r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_add(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in addition",
                        vec![self.current_span()],
                    )
                },
            )?),
            (Data::String(mut l), Data::String(r)) => {
                l.push_str(&r);
                Data::String(l)
            }
            (Data::List(mut l), Data::List(r)) => {
                // Functional-but-in-place CoW: appends in-place when `l` is
                // uniquely owned (`Arc::strong_count == 1`, enabled by static
                // `Opcode::Move`) and moves RHS elements without cloning when
                // `r` is also uniquely owned.
                let target = Arc::make_mut(&mut l);
                match Arc::try_unwrap(r) {
                    Ok(rhs_vec) => target.extend(rhs_vec),
                    Err(rhs_arc) => target.extend(rhs_arc.iter().cloned()),
                }
                Data::List(l)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot add '{}' and '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    fn sub(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l - r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_sub(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in subtraction",
                        vec![self.current_span()],
                    )
                },
            )?),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot subtract '{}' from '{}'", r, l),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    fn neg(&mut self) -> Result<(), Trace> {
        let value = self.stack.pop_data();
        let result = match value {
            Data::Float(n) => Data::Float(-n),
            Data::Integer(n) => Data::Integer(n.checked_neg().ok_or_else(|| {
                Trace::error(
                    "Arithmetic",
                    "Integer overflow in negation",
                    vec![self.current_span()],
                )
            })?),
            other => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot negate '{}'", other),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    fn mul(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l * r),
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_mul(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in multiplication",
                        vec![self.current_span()],
                    )
                },
            )?),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot multiply '{}' and '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    fn zero_div_condition(dividend: Data, divisor: Data, op: &str) -> Effect {
        let mut fields = BTreeMap::new();
        fields.insert("dividend".into(), dividend);
        fields.insert("divisor".into(), divisor);
        fields.insert("op".into(), Data::String(op.into()));
        fields.insert(
            "message".into(),
            Data::String(if op == "%" {
                "Division by zero in remainder".into()
            } else {
                "Division by zero".into()
            }),
        );
        Effect::condition(Data::Label("Zero-Div".into(), Box::new(Data::record(fields))))
    }

    fn div(&mut self) -> Result<Tick, Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Float(l),
                    Data::Float(r),
                    "/",
                )));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l / r),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Integer(l),
                    Data::Integer(0),
                    "/",
                )));
            }
            (Data::Integer(l), Data::Integer(r)) => Data::Integer(l.checked_div(r).ok_or_else(
                || {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in division",
                        vec![self.current_span()],
                    )
                },
            )?),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot divide '{}' by '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()?;
        Ok(Tick::Continue)
    }

    fn rem(&mut self) -> Result<Tick, Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) if r == 0.0 => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Float(l),
                    Data::Float(r),
                    "%",
                )));
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l.rem_euclid(r)),
            (Data::Integer(l), Data::Integer(0)) => {
                self.next();
                return Ok(Tick::Yield(Fiber::zero_div_condition(
                    Data::Integer(l),
                    Data::Integer(0),
                    "%",
                )));
            }
            (Data::Integer(l), Data::Integer(r)) => {
                Data::Integer(l.checked_rem_euclid(r).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in remainder",
                        vec![self.current_span()],
                    )
                })?)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot take remainder of '{}' by '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()?;
        Ok(Tick::Continue)
    }

    fn pow(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => Data::Float(l.powf(r)),
            (Data::Integer(l), Data::Integer(r)) => {
                let exp = u32::try_from(r).map_err(|_| {
                    Trace::error(
                        "Arithmetic",
                        &format!("Invalid integer exponent '{}'", r),
                        vec![self.current_span()],
                    )
                })?;
                Data::Integer(l.checked_pow(exp).ok_or_else(|| {
                    Trace::error(
                        "Arithmetic",
                        "Integer overflow in exponentiation",
                        vec![self.current_span()],
                    )
                })?)
            }
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot raise '{}' to the power of '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(result);
        self.done()
    }

    fn equal(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        self.stack.push_data(Data::Boolean(left == right));
        self.done()
    }

    fn not_equal(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        self.stack.push_data(Data::Boolean(left != right));
        self.done()
    }

    fn compare_numbers(
        &mut self,
        cmp_float: fn(f64, f64) -> bool,
        cmp_int: fn(i64, i64) -> bool,
    ) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(l), Data::Float(r)) => cmp_float(l, r),
            (Data::Integer(l), Data::Integer(r)) => cmp_int(l, r),
            (l, r) => {
                return Err(Trace::error(
                    "Type",
                    &format!("Cannot compare '{}' and '{}'", l, r),
                    vec![self.current_span()],
                ))
            }
        };
        self.stack.push_data(Data::Boolean(result));
        self.done()
    }

    fn less(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l < r, |l, r| l < r)
    }

    fn greater(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l > r, |l, r| l > r)
    }

    fn less_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l <= r, |l, r| l <= r)
    }

    fn greater_equal(&mut self) -> Result<(), Trace> {
        self.compare_numbers(|l, r| l >= r, |l, r| l >= r)
    }

    #[inline]
    fn read_jump_target(&mut self) -> usize {
        let start = self.ip + 1;
        let bytes = &self.closure.lambda.code[start..start + 4];
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize
    }

    #[inline]
    fn jump(&mut self) -> Result<(), Trace> {
        self.ip = self.read_jump_target();
        Ok(())
    }

    #[inline]
    fn jump_if_false(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        match self.stack.pop_data() {
            Data::Boolean(true) => {
                self.ip += 5;
                Ok(())
            }
            Data::Boolean(false) => {
                self.ip = target;
                Ok(())
            }
            other => Err(Trace::error(
                "Type",
                &format!(
                    "Condition in `if` expression must be a Boolean, found '{}'",
                    other
                ),
                vec![self.current_span()],
            )),
        }
    }

    #[inline]
    fn try_un_data(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        let expected = self.stack.pop_data();
        let actual = self.stack.pop_data();
        if actual == expected {
            self.ip += 5;
        } else {
            self.ip = target;
        }
        Ok(())
    }

    #[inline]
    fn try_un_label(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        let kind = match self.stack.pop_data() {
            Data::Kind(name) => name,
            _ => unreachable!("Expected Data::Kind for TryUnLabel"),
        };
        match self.stack.pop_data() {
            Data::Label(name, inner) if name == kind => {
                self.stack.push_data(*inner);
                self.ip += 5;
            }
            _ => {
                self.ip = target;
            }
        }
        Ok(())
    }

    #[inline]
    fn try_tuple_len(&mut self) -> Result<(), Trace> {
        let start = self.ip + 1;
        let expected_len = u32::from_le_bytes([
            self.closure.lambda.code[start],
            self.closure.lambda.code[start + 1],
            self.closure.lambda.code[start + 2],
            self.closure.lambda.code[start + 3],
        ]) as usize;
        let target = u32::from_le_bytes([
            self.closure.lambda.code[start + 4],
            self.closure.lambda.code[start + 5],
            self.closure.lambda.code[start + 6],
            self.closure.lambda.code[start + 7],
        ]) as usize;

        match self.stack.pop_data() {
            Data::Tuple(elems) if elems.len() == expected_len => {
                self.stack.push_data(Data::Tuple(elems));
                self.ip += 9;
            }
            _ => {
                self.ip = target;
            }
        }
        Ok(())
    }

    fn match_fail(&mut self) -> Result<Tick, Trace> {
        let unmatched = self.stack.pop_data();
        let message = format!(
            "Non-exhaustive match: value '{}' did not match any arm",
            unmatched
        );
        let mut fields = BTreeMap::new();
        fields.insert("value".into(), unmatched);
        fields.insert("message".into(), Data::String(message));
        self.next();
        Ok(Tick::Yield(Effect::condition(Data::Label(
            "Match-Fail".into(),
            Box::new(Data::record(fields)),
        ))))
    }

    #[inline]
    fn list(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(self.stack.pop_data());
        }
        items.reverse();
        self.stack.push_data(Data::list(items));
        self.done()
    }

    fn un_list(&mut self) -> Result<(), Trace> {
        let index = self.next_number();
        let list = match self.stack.pop_data() {
            Data::List(l) => l,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a list", other),
                    vec![self.current_span()],
                ))
            }
        };
        if index >= list.len() {
            return Err(Trace::error(
                "Indexing",
                &format!(
                    "The list '{}' has length {}, so index {} is out of bounds",
                    Data::List(list.clone()),
                    list.len(),
                    index
                ),
                vec![self.current_span()],
            ));
        }
        let elem = list[index].clone();
        self.stack.push_data(Data::List(list));
        self.stack.push_data(elem);
        self.done()
    }

    fn un_list_slice(&mut self) -> Result<(), Trace> {
        let start = self.next_number();
        let list = match self.stack.pop_data() {
            Data::List(l) => l,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a list", other),
                    vec![self.current_span()],
                ))
            }
        };
        if start > list.len() {
            return Err(Trace::error(
                "Pattern Matching",
                &format!(
                    "The list '{}' has length {}, fewer than {} required elements",
                    Data::List(list.clone()),
                    list.len(),
                    start
                ),
                vec![self.current_span()],
            ));
        }
        let tail = list[start..].to_vec();
        self.stack.push_data(Data::List(list));
        self.stack.push_data(Data::list(tail));
        self.done()
    }

    #[inline]
    fn try_list_len(&mut self) -> Result<(), Trace> {
        let start = self.ip + 1;
        let expected_len = u32::from_le_bytes([
            self.closure.lambda.code[start],
            self.closure.lambda.code[start + 1],
            self.closure.lambda.code[start + 2],
            self.closure.lambda.code[start + 3],
        ]) as usize;
        let exact = self.closure.lambda.code[start + 4] != 0;
        let target = u32::from_le_bytes([
            self.closure.lambda.code[start + 5],
            self.closure.lambda.code[start + 6],
            self.closure.lambda.code[start + 7],
            self.closure.lambda.code[start + 8],
        ]) as usize;

        match self.stack.pop_data() {
            Data::List(items)
                if (exact && items.len() == expected_len)
                    || (!exact && items.len() >= expected_len) =>
            {
                self.stack.push_data(Data::List(items));
                self.ip += 10;
            }
            _ => {
                self.ip = target;
            }
        }
        Ok(())
    }

    fn record(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
                other => unreachable!("Expected String record key, found {:?}", other),
            };
            pairs.push((key, val));
        }
        pairs.reverse();
        let mut map = BTreeMap::new();
        for (k, v) in pairs {
            map.insert(k, v);
        }
        self.stack.push_data(Data::record(map));
        self.done()
    }

    /// Executes a built-in pure immutable `Map` or `Set` primitive.
    /// Mutating-style transforms (`map-assoc`, `map-dissoc`, `map-merge`,
    /// `set-conj`, `set-disj`, `set-union`, `set-diff`) take ownership of
    /// moved `Arc` collections and reuse storage in-place via `Arc::make_mut`
    /// whenever uniquely owned.
    fn call_builtin(&self, builtin: Builtin, arg: Data) -> Result<Data, Trace> {
        let type_err = |msg: &str| Trace::error("Type", msg, vec![self.current_span()]);
        let expect_map = |d: Data, op: &str| -> Result<Arc<BTreeMap<Data, Data>>, Trace> {
            match d {
                Data::Map(m) => Ok(m),
                other => Err(type_err(&format!(
                    "`{}` expects a Map, found '{}'",
                    op, other
                ))),
            }
        };
        let expect_set = |d: Data, op: &str| -> Result<Arc<BTreeSet<Data>>, Trace> {
            match d {
                Data::Set(s) => Ok(s),
                other => Err(type_err(&format!(
                    "`{}` expects a Set, found '{}'",
                    op, other
                ))),
            }
        };
        let expect_str = |d: Data, op: &str| -> Result<String, Trace> {
            match d {
                Data::String(s) => Ok(s),
                other => Err(type_err(&format!(
                    "`{}` expects a String, found '{}'",
                    op, other
                ))),
            }
        };
        let expect_int = |d: Data, op: &str| -> Result<i64, Trace> {
            match d {
                Data::Integer(n) => Ok(n),
                other => Err(type_err(&format!(
                    "`{}` expects an Int, found '{}'",
                    op, other
                ))),
            }
        };
        let expect_tuple2 = |d: Data, op: &str| -> Result<(Data, Data), Trace> {
            match d {
                Data::Tuple(mut elems) if elems.len() == 2 => {
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 2-tuple, found '{}'",
                    op, other
                ))),
            }
        };
        let expect_tuple3 = |d: Data, op: &str| -> Result<(Data, Data, Data), Trace> {
            match d {
                Data::Tuple(mut elems) if elems.len() == 3 => {
                    let c = elems.pop().unwrap();
                    let b = elems.pop().unwrap();
                    let a = elems.pop().unwrap();
                    Ok((a, b, c))
                }
                other => Err(type_err(&format!(
                    "`{}` expects a 3-tuple, found '{}'",
                    op, other
                ))),
            }
        };

        match builtin {
            Builtin::MapEmpty => match arg {
                Data::Unit => Ok(Data::map(BTreeMap::new())),
                other => Err(type_err(&format!(
                    "`map-empty` expects `()`, found '{}'",
                    other
                ))),
            },
            Builtin::MapFrom => match arg {
                Data::List(items) => {
                    let raw = match Arc::try_unwrap(items) {
                        Ok(v) => v,
                        Err(shared) => (*shared).clone(),
                    };
                    let mut out = BTreeMap::new();
                    for item in raw {
                        let (k, v) = expect_tuple2(item, "map-from")?;
                        out.insert(k, v);
                    }
                    Ok(Data::map(out))
                }
                other => Err(type_err(&format!(
                    "`map-from` expects a list of `(key, value)` pairs, found '{}'",
                    other
                ))),
            },
            Builtin::MapGet => {
                let (m_data, key) = expect_tuple2(arg, "map-get")?;
                let m = expect_map(m_data, "map-get")?;
                match m.get(&key).cloned() {
                    Some(v) => Ok(Data::Label("Some".into(), Box::new(v))),
                    None => Ok(Data::Label("None".into(), Box::new(Data::Unit))),
                }
            }
            Builtin::MapAssoc => {
                let (m_data, key, val) = expect_tuple3(arg, "map-assoc")?;
                let mut m = expect_map(m_data, "map-assoc")?;
                Arc::make_mut(&mut m).insert(key, val);
                Ok(Data::Map(m))
            }
            Builtin::MapDissoc => {
                let (m_data, key) = expect_tuple2(arg, "map-dissoc")?;
                let mut m = expect_map(m_data, "map-dissoc")?;
                if m.contains_key(&key) {
                    Arc::make_mut(&mut m).remove(&key);
                }
                Ok(Data::Map(m))
            }
            Builtin::MapMerge => {
                let (l_data, r_data) = expect_tuple2(arg, "map-merge")?;
                let mut left = expect_map(l_data, "map-merge")?;
                let right = expect_map(r_data, "map-merge")?;
                if !right.is_empty() {
                    let target = Arc::make_mut(&mut left);
                    match Arc::try_unwrap(right) {
                        Ok(owned) => {
                            for (k, v) in owned {
                                target.insert(k, v);
                            }
                        }
                        Err(shared) => {
                            for (k, v) in shared.iter() {
                                target.insert(k.clone(), v.clone());
                            }
                        }
                    }
                }
                Ok(Data::Map(left))
            }
            Builtin::MapHas => {
                let (m_data, key) = expect_tuple2(arg, "map-has")?;
                let m = expect_map(m_data, "map-has")?;
                Ok(Data::Boolean(m.contains_key(&key)))
            }
            Builtin::MapCount => {
                let m = expect_map(arg, "map-count")?;
                Ok(Data::Integer(m.len() as i64))
            }
            Builtin::MapKeys => {
                let m = expect_map(arg, "map-keys")?;
                Ok(Data::list(m.keys().cloned().collect()))
            }
            Builtin::MapVals => {
                let m = expect_map(arg, "map-vals")?;
                Ok(Data::list(m.values().cloned().collect()))
            }
            Builtin::MapEntries => {
                let m = expect_map(arg, "map-entries")?;
                Ok(Data::list(
                    m.iter()
                        .map(|(k, v)| Data::Tuple(vec![k.clone(), v.clone()]))
                        .collect(),
                ))
            }
            Builtin::SetEmpty => match arg {
                Data::Unit => Ok(Data::set(BTreeSet::new())),
                other => Err(type_err(&format!(
                    "`set-empty` expects `()`, found '{}'",
                    other
                ))),
            },
            Builtin::SetFrom => match arg {
                Data::List(items) => {
                    let out: BTreeSet<Data> = match Arc::try_unwrap(items) {
                        Ok(v) => v.into_iter().collect(),
                        Err(shared) => shared.iter().cloned().collect(),
                    };
                    Ok(Data::set(out))
                }
                other => Err(type_err(&format!(
                    "`set-from` expects a List, found '{}'",
                    other
                ))),
            },
            Builtin::SetConj => {
                let (s_data, item) = expect_tuple2(arg, "set-conj")?;
                let mut s = expect_set(s_data, "set-conj")?;
                if !s.contains(&item) {
                    Arc::make_mut(&mut s).insert(item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetDisj => {
                let (s_data, item) = expect_tuple2(arg, "set-disj")?;
                let mut s = expect_set(s_data, "set-disj")?;
                if s.contains(&item) {
                    Arc::make_mut(&mut s).remove(&item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetHas => {
                let (s_data, item) = expect_tuple2(arg, "set-has")?;
                let s = expect_set(s_data, "set-has")?;
                Ok(Data::Boolean(s.contains(&item)))
            }
            Builtin::SetCount => {
                let s = expect_set(arg, "set-count")?;
                Ok(Data::Integer(s.len() as i64))
            }
            Builtin::SetUnion => {
                let (l_data, r_data) = expect_tuple2(arg, "set-union")?;
                let mut left = expect_set(l_data, "set-union")?;
                let right = expect_set(r_data, "set-union")?;
                if !right.is_empty() {
                    let target = Arc::make_mut(&mut left);
                    match Arc::try_unwrap(right) {
                        Ok(owned) => {
                            for item in owned {
                                target.insert(item);
                            }
                        }
                        Err(shared) => {
                            for item in shared.iter() {
                                target.insert(item.clone());
                            }
                        }
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetIntersect => {
                let (l_data, r_data) = expect_tuple2(arg, "set-intersect")?;
                let left = expect_set(l_data, "set-intersect")?;
                let right = expect_set(r_data, "set-intersect")?;
                let out: BTreeSet<Data> = left.intersection(&right).cloned().collect();
                Ok(Data::set(out))
            }
            Builtin::SetDiff => {
                let (l_data, r_data) = expect_tuple2(arg, "set-diff")?;
                let mut left = expect_set(l_data, "set-diff")?;
                let right = expect_set(r_data, "set-diff")?;
                if !right.is_empty() && !left.is_empty() {
                    let target = Arc::make_mut(&mut left);
                    for item in right.iter() {
                        target.remove(item);
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetToList => {
                let s = expect_set(arg, "set-to-list")?;
                Ok(Data::list(s.iter().cloned().collect()))
            }
            Builtin::StrLen => {
                let s = expect_str(arg, "str-len")?;
                Ok(Data::Integer(s.chars().count() as i64))
            }
            Builtin::StrSplit => {
                let (s_data, delim_data) = expect_tuple2(arg, "str-split")?;
                let s = expect_str(s_data, "str-split")?;
                let delim = expect_str(delim_data, "str-split")?;
                let parts: Vec<Data> = if delim.is_empty() {
                    s.chars().map(|c| Data::String(c.to_string())).collect()
                } else {
                    s.split(&delim)
                        .map(|part| Data::String(part.to_string()))
                        .collect()
                };
                Ok(Data::list(parts))
            }
            Builtin::StrJoin => {
                let (sep_data, list_data) = expect_tuple2(arg, "str-join")?;
                let sep = expect_str(sep_data, "str-join")?;
                let items = match list_data {
                    Data::List(items) => items,
                    other => {
                        return Err(type_err(&format!(
                            "`str-join` expects a List of Strings, found '{}'",
                            other
                        )))
                    }
                };
                let mut parts = Vec::with_capacity(items.len());
                for item in items.iter() {
                    match item {
                        Data::String(s) => parts.push(s.as_str()),
                        other => {
                            return Err(type_err(&format!(
                                "`str-join` expects a List of Strings, found element '{}'",
                                other
                            )))
                        }
                    }
                }
                Ok(Data::String(parts.join(&sep)))
            }
            Builtin::StrTrim => {
                let s = expect_str(arg, "str-trim")?;
                Ok(Data::String(s.trim().to_string()))
            }
            Builtin::StrContains => {
                let (s_data, sub_data) = expect_tuple2(arg, "str-contains")?;
                let s = expect_str(s_data, "str-contains")?;
                let sub = expect_str(sub_data, "str-contains")?;
                Ok(Data::Boolean(s.contains(&sub)))
            }
            Builtin::StrStartsWith => {
                let (s_data, pre_data) = expect_tuple2(arg, "str-starts-with")?;
                let s = expect_str(s_data, "str-starts-with")?;
                let pre = expect_str(pre_data, "str-starts-with")?;
                Ok(Data::Boolean(s.starts_with(&pre)))
            }
            Builtin::StrEndsWith => {
                let (s_data, suf_data) = expect_tuple2(arg, "str-ends-with")?;
                let s = expect_str(s_data, "str-ends-with")?;
                let suf = expect_str(suf_data, "str-ends-with")?;
                Ok(Data::Boolean(s.ends_with(&suf)))
            }
            Builtin::StrReplace => {
                let (s_data, from_data, to_data) = expect_tuple3(arg, "str-replace")?;
                let s = expect_str(s_data, "str-replace")?;
                let from = expect_str(from_data, "str-replace")?;
                let to = expect_str(to_data, "str-replace")?;
                Ok(Data::String(s.replace(&from, &to)))
            }
            Builtin::StrUpper => {
                let s = expect_str(arg, "str-upper")?;
                Ok(Data::String(s.to_uppercase()))
            }
            Builtin::StrLower => {
                let s = expect_str(arg, "str-lower")?;
                Ok(Data::String(s.to_lowercase()))
            }
            Builtin::StrChars => {
                let s = expect_str(arg, "str-chars")?;
                let chars: Vec<Data> = s.chars().map(|c| Data::String(c.to_string())).collect();
                Ok(Data::list(chars))
            }
            Builtin::StrSlice => {
                let (s_data, start_data, end_data) = expect_tuple3(arg, "str-slice")?;
                let s = expect_str(s_data, "str-slice")?;
                let start = expect_int(start_data, "str-slice")?;
                let end = expect_int(end_data, "str-slice")?;
                let char_len = s.chars().count();
                let lo = start.max(0) as usize;
                let hi = end.max(0).min(char_len as i64) as usize;
                if lo >= hi || lo >= char_len {
                    Ok(Data::String(String::new()))
                } else {
                    let sliced: String = s.chars().skip(lo).take(hi - lo).collect();
                    Ok(Data::String(sliced))
                }
            }
            Builtin::ToString => match arg {
                Data::String(s) => Ok(Data::String(s)),
                other => Ok(Data::String(format!("{}", other))),
            },
        }
    }

    /// Functional record update (`{ ..base, k1: v1, ... }`).
    /// Expects stack `[..., k1, v1, ..., kn, vn, base_record]`. Mutates
    /// `base_record` in-place via `Arc::make_mut` when uniquely owned.
    fn record_update(&mut self) -> Result<(), Trace> {
        let count = self.next_number();
        let mut map = match self.stack.pop_data() {
            Data::Record(map) => map,
            other => {
                return Err(Trace::error(
                    "Record",
                    &format!(
                        "Cannot spread non-record '{}' inside `{{ ..base, ... }}`",
                        other
                    ),
                    vec![self.current_span()],
                ))
            }
        };
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            let val = self.stack.pop_data();
            let key = match self.stack.pop_data() {
                Data::String(s) => s,
                other => unreachable!("Expected String record key, found {:?}", other),
            };
            pairs.push((key, val));
        }
        pairs.reverse();
        let target = Arc::make_mut(&mut map);
        for (k, v) in pairs {
            target.insert(k, v);
        }
        self.stack.push_data(Data::Record(map));
        self.done()
    }

    fn field(&mut self) -> Result<Tick, Trace> {
        let key = match self.stack.pop_data() {
            Data::String(s) => s,
            other => unreachable!("Expected String field name, found {:?}", other),
        };
        let record = match self.stack.pop_data() {
            Data::Record(map) => map,
            other => {
                return Err(Trace::error(
                    "Field",
                    &format!("Cannot access field `{}` on non-record '{}'", key, other),
                    vec![self.current_span()],
                ))
            }
        };
        match record.get(&key).cloned() {
            Some(value) => {
                self.stack.push_data(value);
                self.done()?;
                Ok(Tick::Continue)
            }
            None => {
                let message = format!("Record has no field `{}`", key);
                let mut fields = BTreeMap::new();
                fields.insert("field".into(), Data::String(key));
                fields.insert("record".into(), Data::Record(record));
                fields.insert("message".into(), Data::String(message));
                self.next();
                Ok(Tick::Yield(Effect::condition(Data::Label(
                    "Missing-Field".into(),
                    Box::new(Data::record(fields)),
                ))))
            }
        }
    }

    fn un_record(&mut self) -> Result<(), Trace> {
        let key = match self.stack.pop_data() {
            Data::String(s) => s,
            other => unreachable!("Expected String field name, found {:?}", other),
        };
        let record = match self.stack.pop_data() {
            Data::Record(map) => map,
            other => {
                return Err(Trace::error(
                    "Pattern Matching",
                    &format!("The data '{}' is not a record", other),
                    vec![self.current_span()],
                ))
            }
        };
        let value = record.get(&key).cloned().ok_or_else(|| {
            Trace::error(
                "Pattern Matching",
                &format!("Record does not contain required field `{}`", key),
                vec![self.current_span()],
            )
        })?;
        self.stack.push_data(Data::Record(record));
        self.stack.push_data(value);
        self.done()
    }

    #[inline]
    fn try_record_field(&mut self) -> Result<(), Trace> {
        let target = self.read_jump_target();
        let key = match self.stack.pop_data() {
            Data::String(s) => s,
            other => unreachable!("Expected String field name, found {:?}", other),
        };
        match self.stack.pop_data() {
            Data::Record(map) => {
                if let Some(val) = map.get(&key).cloned() {
                    self.stack.push_data(Data::Record(map));
                    self.stack.push_data(val);
                    self.ip += 5;
                } else {
                    self.stack.push_data(Data::Record(map));
                    self.ip = target;
                }
            }
            other => {
                self.stack.push_data(other);
                self.ip = target;
            }
        }
        Ok(())
    }

    fn ffi_call(&mut self) -> Result<(), Trace> {
        Err(Trace::error(
            "FFI",
            "Legacy FFI opcode is deprecated; use algebraic effects instead",
            vec![self.current_span()],
        ))
    }
}
