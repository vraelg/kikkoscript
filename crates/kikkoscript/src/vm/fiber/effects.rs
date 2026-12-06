use std::{
    collections::BTreeMap,
    mem,
    sync::{Arc, Mutex},
};

use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{ContinuationHandle, Data, ProtocolHandle, ProtocolRef},
        effect::{Effect, EffectId},
        number::build_number,
        opcode::Opcode,
        span::Span,
    },
    vm::{slot::Suspend, trace::Trace},
};

use super::{CleanupFinish, Continuation, Fiber, FrameExit, PendingResume, ResumeSignal, Step, Tick};

impl Fiber {
    /// Allocates a fresh generative [`EffectId`] for an `effect Name`
    /// declaration, popping its name string and pushing `Data::Effect(id, name)`.
    pub(super) fn effect(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String effect name, found {:?}", other),
        };
        self.stack.push_data(Data::Effect(EffectId::fresh(), name));
        self.done()
    }

    /// Signals a Lisp-style condition (`raise`) or advisory warning (`warn`).
    pub(super) fn raise_condition(&mut self, is_warning: bool) -> Result<Tick, Trace> {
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
    pub(super) fn is_condition(&mut self) -> Result<(), Trace> {
        let val = self.stack.pop_data();
        let matched = matches!(val, Data::Effect(id, _) if id.is_condition());
        self.stack.push_data(Data::Boolean(matched));
        self.done()
    }

    /// Installs a `restart <body> { | <name> <pat> -> <recovery> }` scope.
    pub(super) fn restart(&mut self) -> Result<Tick, Trace> {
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

    pub(super) fn drive_restart(
        &mut self,
        mut child: Fiber,
        names: Vec<String>,
        dispatch: Closure,
        span: Span,
        resume_input: Option<ResumeSignal>,
        tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        child.step_budget = self.step_budget;
        child.memory_budget = self.memory_budget;
        child.allocated_bytes = self.allocated_bytes;
        let stepped = child.resume_signal(resume_input);
        self.step_budget = child.step_budget;
        self.allocated_bytes = child.allocated_bytes;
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

    pub(super) fn resume_restart(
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
    pub(super) fn handler(&mut self) -> Result<Tick, Trace> {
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
    pub(super) fn drive_handled(
        &mut self,
        mut child: Fiber,
        dispatch: Closure,
        span: Span,
        resume_input: Option<ResumeSignal>,
        tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        child.step_budget = self.step_budget;
        child.memory_budget = self.memory_budget;
        child.allocated_bytes = self.allocated_bytes;
        let stepped = child.resume_signal(resume_input);
        self.step_budget = child.step_budget;
        self.allocated_bytes = child.allocated_bytes;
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
    pub(super) fn tail_return_locals(&self) -> Option<usize> {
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
    pub(super) fn enter_closure(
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
    pub(super) fn call(&mut self) -> Result<Tick, Trace> {
        // get the callable and argument
        let mut callee = self.stack.pop_data();
        let arg = self.stack.pop_data();
        let mut pinned_protocols: Vec<ProtocolHandle> = Vec::new();

        let fun = loop {
            match callee {
                Data::Closure(c) => break *c,
                Data::ProtocolMethod(proto_ref, method) => {
                    let Some(proto) = proto_ref.upgrade() else {
                        return Err(Trace::error(
                            "Protocol",
                            &format!(
                                "Protocol `{}.{}` is no longer alive (protocol handle was dropped)",
                                proto_ref.name(),
                                method
                            ),
                            vec![self.current_span()],
                        ));
                    };
                    let tag = Self::protocol_dispatch_tag(&arg).to_string();
                    let found = {
                        let map = proto.0.lock_impls();
                        map.get(&(method.clone(), tag.clone()))
                            .or_else(|| map.get(&(method.clone(), "Any".to_string())))
                            .cloned()
                    };
                    match found {
                        Some(impl_fn) => {
                            pinned_protocols.push(proto);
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
        if !pinned_protocols.is_empty() {
            if let Some(exit) = self.frame_exits.last_mut() {
                exit.pinned_protocols.extend(pinned_protocols);
            }
        }
        Ok(Tick::Continue)
    }

    /// Registers a zero-arg cleanup closure (`defer <expr>`) to execute LIFO
    /// when the current frame exits (normally, on error, or on aborted
    /// continuation / restart drop).
    pub(super) fn register_defer(&mut self) -> Result<(), Trace> {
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

    pub(super) fn protocol_dispatch_tag(val: &Data) -> &str {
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

    pub(super) fn protocol(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String protocol name, found {:?}", other),
        };
        self.stack
            .push_data(Data::Protocol(ProtocolHandle::fresh(name)));
        self.done()
    }

    pub(super) fn protocol_method(&mut self) -> Result<(), Trace> {
        let method = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String protocol method name, found {:?}", other),
        };
        let proto = match self.stack.pop_data() {
            Data::Protocol(p) => p,
            other => unreachable!("Expected Data::Protocol handle, found {:?}", other),
        };
        self.stack
            .push_data(Data::ProtocolMethod(ProtocolRef::strong(proto), method));
        self.done()
    }

    /// Replaces any strong self-capture of `proto` inside a registered protocol
    /// implementation closure with a [`ProtocolRef::Weak`] reference so local
    /// recursively extended protocols drop cleanly with zero `Arc` cycles.
    fn weaken_protocol_self_capture(impl_fn: Data, proto: &ProtocolHandle) -> Data {
        match impl_fn {
            Data::Closure(mut c) => {
                for upval in &mut c.captures {
                    if let Upvalue::Strong(cell) = upval {
                        let replacement = {
                            let guard = cell.lock().unwrap_or_else(|e| e.into_inner());
                            match guard.as_ref() {
                                Some(Data::ProtocolMethod(ProtocolRef::Strong(p), m))
                                    if p.0.id == proto.0.id =>
                                {
                                    Some(Data::ProtocolMethod(
                                        ProtocolRef::weak(proto),
                                        m.clone(),
                                    ))
                                }
                                _ => None,
                            }
                        };
                        if let Some(weak_method) = replacement {
                            *upval = Upvalue::Strong(Arc::new(Mutex::new(Some(weak_method))));
                        }
                    }
                }
                Data::Closure(c)
            }
            other => other,
        }
    }

    pub(super) fn extend_protocol(&mut self) -> Result<Tick, Trace> {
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

        if proto.0.is_sealed() {
            let message = format!(
                "Protocol `{}` is sealed and cannot be extended further",
                proto.0.name
            );
            let mut fields = BTreeMap::new();
            fields.insert("protocol".into(), Data::String(proto.0.name.clone()));
            fields.insert("message".into(), Data::String(message));
            self.next();
            return Ok(Tick::Yield(Effect::condition(Data::Label(
                "Protocol-Sealed".into(),
                Box::new(Data::record(fields)),
            ))));
        }

        let mut table = proto.0.lock_impls();
        for (method_name, impl_fn) in pairs {
            let cycle_free = Self::weaken_protocol_self_capture(impl_fn, &proto);
            for tag_data in tags.iter() {
                if let Data::String(tag) = tag_data {
                    table.insert((method_name.clone(), tag.clone()), cycle_free.clone());
                }
            }
        }
        drop(table);

        self.stack.push_data(Data::Unit);
        self.done()?;
        Ok(Tick::Continue)
    }

    /// Return a value from a function.
    /// End the execution of the current lambda.
    /// Takes the number of locals on the stack
    /// Relpaces the last frame with the value on the top of the stack.
    /// Expects the stack to be a `[..., Frame, Local 1, ..., Local N, Data]`
    pub(super) fn return_val(&mut self) -> Result<Tick, Trace> {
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

}
