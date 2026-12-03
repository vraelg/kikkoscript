use std::{
    collections::BTreeMap,
    mem,
    sync::{Arc, Mutex},
};

use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{ContinuationHandle, Data},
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

/// One-shot delimited continuation state stored inside [`ContinuationHandle`].
struct Continuation {
    fiber: Fiber,
    dispatch: Closure,
    span: Span,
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
            Opcode::LoadCap => self.load_cap().map(|()| Tick::Continue),
            Opcode::Call => self.call(),
            Opcode::Return => self.return_val().map(|()| Tick::Continue),
            Opcode::Closure => self.closure().map(|()| Tick::Continue),
            Opcode::Print => self.print().map(|()| Tick::Continue),
            Opcode::Label => self.label().map(|()| Tick::Continue),
            Opcode::Tuple => self.tuple().map(|()| Tick::Continue),
            Opcode::Effect => self.effect().map(|()| Tick::Continue),
            Opcode::Handler => self.handler(),
            Opcode::List => self.list().map(|()| Tick::Continue),
            Opcode::Record => self.record().map(|()| Tick::Continue),
            Opcode::Field => self.field().map(|()| Tick::Continue),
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
            Opcode::Div => self.div().map(|()| Tick::Continue),
            Opcode::Rem => self.rem().map(|()| Tick::Continue),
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
            Opcode::MatchFail => self.match_fail().map(|()| Tick::Continue),
            Opcode::LoadSelf => self.load_self().map(|()| Tick::Continue),
            Opcode::InitRecGroup => self.init_rec_group().map(|()| Tick::Continue),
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
        if self.awaiting_effect {
            self.awaiting_effect = false;
            self.stack.push_data(input.unwrap_or(Data::Unit));
        }

        while !self.is_terminated() {
            if let Some(ref mut remaining) = self.step_budget {
                if *remaining == 0 {
                    let trace = Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget",
                        vec![self.current_span()],
                    );
                    return Err(self.unwind_trace(trace));
                }
                *remaining -= 1;
            }
            match self.step() {
                Ok(Tick::Continue) => {}
                Ok(Tick::Yield(effect)) => {
                    self.awaiting_effect = true;
                    return Ok(Step::Effect(effect));
                }
                Err(trace) => return Err(self.unwind_trace(trace)),
            }
        }

        let value = if self.stack.has_value_above_frame() {
            self.stack.pop_data()
        } else {
            Data::Unit
        };
        Ok(Step::Done(value))
    }

    /// Runs this fiber purely without any effect handlers.
    /// Any raised effect produces an unhandled-effect runtime [`Trace`].
    pub fn run(&mut self) -> Result<(), Trace> {
        match self.resume(None)? {
            Step::Done(val) => {
                self.stack.push_data(val);
                Ok(())
            }
            Step::Effect(effect) => {
                let span = self.closure.lambda.index_span(self.ip.saturating_sub(1));
                let trace = Trace::error(
                    "Effect",
                    &format!("Unhandled effect `{}`", effect.name()),
                    vec![span],
                );
                Err(self.unwind_trace(trace))
            }
        }
    }

    /// Runs this fiber to completion and returns the top-of-stack result value.
    pub fn eval(&mut self) -> Result<Data, Trace> {
        match self.resume(None)? {
            Step::Done(val) => Ok(val),
            Step::Effect(effect) => {
                let span = self.closure.lambda.index_span(self.ip.saturating_sub(1));
                let trace = Trace::error(
                    "Effect",
                    &format!("Unhandled effect `{}`", effect.name()),
                    vec![span],
                );
                Err(self.unwind_trace(trace))
            }
        }
    }

    /// Runs this fiber to completion, delegating any raised effects to `handler`.
    pub fn eval_with_handler<F>(&mut self, mut handler: F) -> Result<Data, Trace>
    where
        F: FnMut(Effect) -> Result<Data, String>,
    {
        let mut input = None;
        loop {
            match self.resume(input)? {
                Step::Done(val) => return Ok(val),
                Step::Effect(effect) => {
                    let response = match handler(effect) {
                        Ok(data) => data,
                        Err(msg) => {
                            let span = self.closure.lambda.index_span(self.ip.saturating_sub(1));
                            let trace = Trace::error("Effect", &msg, vec![span]);
                            return Err(self.unwind_trace(trace));
                        }
                    };
                    input = Some(response);
                }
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

    /// Installs an in-language deep effect handler (`handle <body> { ... }`).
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
        let tail_call =
            !self.is_terminated() && Opcode::Return == Opcode::from_byte(self.peek_byte());

        let mut child = Fiber::init_call(body_thunk, Data::Unit, span.clone());
        child.max_frames = self.max_frames;
        child.step_budget = self.step_budget;
        self.drive_handled(child, dispatch, span, None, tail_call)
    }

    /// Advances a handled child [`Fiber`] until it completes or yields an
    /// effect. If an effect is raised, wraps the suspended child in a one-shot
    /// [`ContinuationHandle`] and enters `dispatch((eff, payload, resume))`
    /// in the current fiber (preserving tail-call optimization when `tail_call`
    /// is true).
    fn drive_handled(
        &mut self,
        mut child: Fiber,
        dispatch: Closure,
        span: Span,
        resume_input: Option<Data>,
        tail_call: bool,
    ) -> Result<Tick, Trace> {
        child.step_budget = self.step_budget;
        let stepped = child.resume(resume_input);
        self.step_budget = child.step_budget;
        match stepped? {
            Step::Done(val) => {
                self.stack.push_data(val);
                Ok(Tick::Continue)
            }
            Step::Effect(effect) => {
                let raised_eff = Data::Effect(effect.id(), effect.name().to_owned());
                let payload = effect.into_data();
                let cont = ContinuationHandle(Arc::new(Mutex::new(Some(Box::new(
                    Continuation {
                        fiber: child,
                        dispatch: dispatch.clone(),
                        span,
                    },
                )))));
                let dispatch_arg = Data::Tuple(vec![
                    raised_eff,
                    payload,
                    Data::Continuation(cont),
                ]);
                self.enter_closure(dispatch, dispatch_arg, tail_call)?;
                Ok(Tick::Continue)
            }
        }
    }

    /// Transitions this fiber into calling `fun(arg)`, reusing the current
    /// frame when `tail_call` is true. Expects `self.ip` to already point past
    /// the invoking opcode.
    fn enter_closure(&mut self, fun: Closure, arg: Data, tail_call: bool) -> Result<(), Trace> {
        if !tail_call && self.stack.frame_depth() >= self.max_frames {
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
        if tail_call {
            let locals = self.next_number();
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
        if !tail_call {
            self.stack.push_frame(suspend);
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
        let callee = self.stack.pop_data();
        let arg = self.stack.pop_data();

        let fun = match callee {
            Data::Closure(c) => *c,
            Data::Label(name, inner) if *inner == Data::Unit => {
                // First-class label constructor: `Some 7` constructs `Label("Some", 7)`.
                self.stack.push_data(Data::Label(name, Box::new(arg)));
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

                self.next();
                let tail_call = !self.is_terminated()
                    && Opcode::Return == Opcode::from_byte(self.peek_byte());

                return self.drive_handled(
                    cont.fiber,
                    cont.dispatch,
                    cont.span,
                    Some(arg),
                    tail_call,
                );
            }
            o => {
                return Err(Trace::error(
                    "Call",
                    &format!("The data '{}' is not a function and can not be called", o),
                    vec![self.current_span()],
                ))
            }
        };

        // TODO: make all programs end in return,
        // so bounds check (i.e. is_terminated) is never required
        self.next();
        let tail_call =
            !self.is_terminated() && Opcode::Return == Opcode::from_byte(self.peek_byte());

        self.enter_closure(fun, arg, tail_call)?;
        Ok(Tick::Continue)
    }

    /// Return a value from a function.
    /// End the execution of the current lambda.
    /// Takes the number of locals on the stack
    /// Relpaces the last frame with the value on the top of the stack.
    /// Expects the stack to be a `[..., Frame, Local 1, ..., Local N, Data]`
    fn return_val(&mut self) -> Result<(), Trace> {
        // the value to be returned
        let val = self.stack.pop_data();

        // clear all locals
        let locals = self.next_number();
        self.stack.discard(locals);

        // restore suspended callee
        let suspend = self.stack.pop_frame(); // remove the frame
        self.ip = suspend.ip;
        self.closure = suspend.closure;

        // push return value
        self.stack.push_data(val); // push the return value
        Ok(())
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
                // Copy-on-write: appends in-place when uniquely owned (`Arc::strong_count == 1`).
                let target = Arc::make_mut(&mut l);
                target.extend(r.iter().cloned());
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

    fn div(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(_), Data::Float(r)) if r == 0.0 => {
                return Err(Trace::error(
                    "Arithmetic",
                    "Division by zero",
                    vec![self.current_span()],
                ))
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l / r),
            (Data::Integer(_), Data::Integer(0)) => {
                return Err(Trace::error(
                    "Arithmetic",
                    "Division by zero",
                    vec![self.current_span()],
                ))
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
        self.done()
    }

    fn rem(&mut self) -> Result<(), Trace> {
        let right = self.stack.pop_data();
        let left = self.stack.pop_data();
        let result = match (left, right) {
            (Data::Float(_), Data::Float(r)) if r == 0.0 => {
                return Err(Trace::error(
                    "Arithmetic",
                    "Division by zero in remainder",
                    vec![self.current_span()],
                ))
            }
            (Data::Float(l), Data::Float(r)) => Data::Float(l.rem_euclid(r)),
            (Data::Integer(_), Data::Integer(0)) => {
                return Err(Trace::error(
                    "Arithmetic",
                    "Division by zero in remainder",
                    vec![self.current_span()],
                ))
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
        self.done()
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

    fn match_fail(&mut self) -> Result<(), Trace> {
        let unmatched = self.stack.pop_data();
        Err(Trace::error(
            "Pattern Matching",
            &format!(
                "Non-exhaustive match: value '{}' did not match any arm",
                unmatched
            ),
            vec![self.current_span()],
        ))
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

    fn field(&mut self) -> Result<(), Trace> {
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
        let value = record.get(&key).cloned().ok_or_else(|| {
            Trace::error(
                "Field",
                &format!("Record has no field `{}`", key),
                vec![self.current_span()],
            )
        })?;
        self.stack.push_data(value);
        self.done()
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
