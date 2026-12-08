use core::mem;

use crate::{
    common::{
        closure::{Closure, Upvalue},
        data::{ContinuationHandle, Data, ProtocolHandle, ProtocolRef},
        effect::{Effect, EffectId, CONDITION_EFFECT_ID},
        number::build_number,
        opcode::Opcode,
        sync::{lock_unpoisoned, Lock},
    },
    compat::*,
    vm::{slot::Suspend, trace::Trace},
};

use super::{
    CleanupFinish, Continuation, Fiber, FrameExit, Prompt, PromptKind, StackSegment, Tick,
};

impl Fiber {
    /// Allocates a fresh generative [`EffectId`] for an `effect Name`
    /// declaration, popping its name string and pushing `Data::Effect`.
    pub(super) fn effect(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name,
            other => unreachable!("Expected String effect name, found {:?}", other),
        };
        self.stack.push_data(Data::effect(EffectId::fresh(), name));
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

    /// Checks whether the top-of-stack value is a serious `Condition` effect
    /// (exclusively `CONDITION_EFFECT_ID`, never advisory `WARNING_EFFECT_ID`).
    #[inline]
    pub(super) fn is_condition(&mut self) -> Result<(), Trace> {
        // Perceus borrowed read: check in place and overwrite top slot.
        let matched = matches!(self.stack.peek_data(), Data::Effect(e) if e.0 == CONDITION_EFFECT_ID);
        self.stack.replace_top_data(Data::Boolean(matched));
        self.done()
    }

    /// Resets any `declined` handler flags on live prompts once an outer
    /// handler or host resumes execution.
    pub(super) fn rearm_declined_prompts(&mut self) {
        for prompt in &mut self.prompts {
            if let PromptKind::Handler { declined, .. } = &mut prompt.kind {
                *declined = false;
            }
        }
    }

    /// Splices a detached [`StackSegment`] back onto this fiber's live call
    /// stack, relocating all frame indices and prompt base frames while
    /// enforcing `self.max_frames`.
    fn splice_segment(&mut self, mut seg: StackSegment) -> Result<(), Trace> {
        let resulting_frames = self.stack.frame_depth().saturating_add(seg.frames.len());
        if resulting_frames > self.max_frames {
            return Err(Trace::error(
                "StackOverflow",
                &format!(
                    "Maximum call stack depth ({}) exceeded while resuming continuation",
                    self.max_frames
                ),
                vec![self.current_span()],
            ));
        }
        let old_closure = mem::replace(&mut self.closure, seg.closure);
        let old_ip = mem::replace(&mut self.ip, seg.ip);
        let caller_suspend = Suspend {
            ip: old_ip,
            closure: old_closure,
        };
        let base_frame_offset = self.stack.frame_depth();
        self.stack
            .splice_segment(caller_suspend, seg.frames, seg.slots);
        self.frame_exits.extend(seg.frame_exits);
        for p in &mut seg.prompts {
            p.base_frame += base_frame_offset;
        }
        self.prompts.extend(seg.prompts);
        Ok(())
    }

    /// Dispatches a yielded [`Effect`] outward across live [`Prompt`]s starting
    /// strictly below `start_prompt_idx`.
    ///
    /// - Live `Restart` prompts append their offered restart names to conditions.
    /// - The innermost active (non-declined) `Handler` prompt detaches the stack
    ///   segment strictly above its `base_frame` into a one-shot [`Continuation`]
    ///   and enters its dispatch closure on the **same** [`Fiber`] stack.
    /// - If no active handler catches the effect, yields it to the Rust host
    ///   while keeping the full stack intact.
    pub(super) fn dispatch_yield(
        &mut self,
        mut effect: Effect,
        start_prompt_idx: usize,
    ) -> Result<Tick, Trace> {
        let mut idx = start_prompt_idx.min(self.prompts.len());
        while idx > 0 {
            idx -= 1;
            match &self.prompts[idx].kind {
                PromptKind::Restart { names, .. } => {
                    if effect.is_condition() {
                        effect.add_restarts(names);
                    }
                }
                PromptKind::Handler { declined: true, .. } | PromptKind::Cleanup { .. } => {}
                PromptKind::Handler {
                    declined: false, ..
                } => {
                    let mut inner_prompts = self.prompts.split_off(idx + 1);
                    let handler_prompt = self.prompts.pop().unwrap();
                    let base_frame = handler_prompt.base_frame;
                    let (dispatch, span) = match handler_prompt.kind {
                        PromptKind::Handler { dispatch, span, .. } => (dispatch, span),
                        _ => unreachable!(),
                    };

                    let (caller_suspend, seg_frames, seg_slots) =
                        self.stack.split_segment(base_frame);
                    let seg_exits = self.frame_exits.split_off(base_frame + 1);
                    for p in &mut inner_prompts {
                        p.base_frame -= base_frame + 1;
                    }
                    let seg_closure = mem::replace(&mut self.closure, caller_suspend.closure);
                    let seg_ip = mem::replace(&mut self.ip, caller_suspend.ip);

                    let seg_bytes = seg_frames
                        .len()
                        .saturating_mul(core::mem::size_of::<usize>())
                        .saturating_add(seg_slots.len().saturating_mul(core::mem::size_of::<crate::vm::slot::Slot>()));
                    self.charge_bytes(seg_bytes)?;

                    let segment = StackSegment {
                        closure: seg_closure,
                        ip: seg_ip,
                        frames: seg_frames,
                        slots: seg_slots,
                        frame_exits: seg_exits,
                        prompts: inner_prompts,
                    };

                    let original_effect = effect.clone();
                    let restarts_vec = effect.restarts().to_vec();
                    let restarts_arc = Arc::new(restarts_vec.clone());
                    let available_restarts =
                        Data::list(restarts_vec.into_iter().map(Data::string).collect());
                    let raised_eff = Data::effect(effect.id(), effect.name().to_owned());
                    let payload = effect.into_data();
                    let cont = ContinuationHandle(Arc::new(Lock::new(Some(Box::new(
                        Continuation {
                            segment,
                            dispatch: dispatch.clone(),
                            span,
                            original_effect,
                        },
                    )))));
                    let dispatch_arg = Data::tuple(vec![
                        raised_eff,
                        payload,
                        Data::Continuation(cont.clone()),
                        Data::RestartInvoker(cont.clone()),
                        Data::RestartChecker(restarts_arc),
                        available_restarts,
                        Data::Decliner(cont.clone()),
                    ]);
                    self.enter_closure(dispatch, dispatch_arg, None)?;
                    if let Some(exit) = self.frame_exits.last_mut() {
                        exit.owned_cont = Some(cont);
                    }
                    return Ok(Tick::Continue);
                }
            }
        }
        Ok(Tick::Yield(effect))
    }

    /// Unwinds directly to the innermost live `restart` prompt offering `name`,
    /// running all aborted frames' `defer` cleanups LIFO before entering the
    /// matching recovery arm.
    pub(super) fn dispatch_restart(&mut self, name: String, arg: Data) -> Result<Tick, Trace> {
        self.rearm_declined_prompts();
        let found_idx = self.prompts.iter().rposition(|p| match &p.kind {
            PromptKind::Restart { names, .. } => names.iter().any(|n| n == &name),
            _ => false,
        });
        let Some(idx) = found_idx else {
            let span = self.closure.lambda.index_span(self.ip.saturating_sub(1));
            return Err(Trace::error(
                "Restart",
                &format!("No active restart named `{}` on the live stack", name),
                vec![span],
            ));
        };

        let mut aborted_prompts = self.prompts.split_off(idx + 1);
        let restart_prompt = self.prompts.pop().unwrap();
        let base_frame = restart_prompt.base_frame;
        let dispatch = match restart_prompt.kind {
            PromptKind::Restart { dispatch, .. } => dispatch,
            _ => unreachable!(),
        };

        // Truncate stack frames strictly above `base_frame` BEFORE draining
        // `frame_exits` so dead handler locals drop their `ContinuationHandle`
        // clones and inner suspended-continuation `defer`s run reliably.
        let caller_suspend = self.stack.truncate_to_frame(base_frame);
        self.closure = caller_suspend.closure;
        self.ip = caller_suspend.ip;

        // Drain all `defer` cleanups strictly above `base_frame` in exact
        // innermost-first order.
        let mut exec_order = Vec::new();
        let mut aborted_exits = self.frame_exits.split_off(base_frame + 1);
        while let Some(exit) = aborted_exits.pop() {
            let cur_frame = base_frame + 1 + aborted_exits.len();
            Self::drain_frame_exit_defers(exit, &mut exec_order);
            while aborted_prompts
                .last()
                .map(|p| p.base_frame >= cur_frame)
                .unwrap_or(false)
            {
                if let Some(prompt) = aborted_prompts.pop() {
                    if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                        while let Some(item) = remaining.pop() {
                            exec_order.push(item);
                        }
                    }
                }
            }
        }
        while let Some(prompt) = aborted_prompts.pop() {
            if let PromptKind::Cleanup { mut remaining, .. } = prompt.kind {
                while let Some(item) = remaining.pop() {
                    exec_order.push(item);
                }
            }
        }

        let dispatch_arg = Data::tuple(vec![Data::string(name), arg]);
        if exec_order.is_empty() {
            self.enter_closure(dispatch, dispatch_arg, None)?;
            Ok(Tick::Continue)
        } else {
            exec_order.reverse();
            self.start_cleanup_queue(
                exec_order,
                CleanupFinish::EnterRestart {
                    dispatch,
                    arg: dispatch_arg,
                },
            )
        }
    }

    /// Installs a `restart <body> { | <name> <pat> -> <recovery> }` delimiter
    /// directly onto this fiber's call stack (zero child-fiber allocation).
    pub(super) fn restart(&mut self) -> Result<Tick, Trace> {
        let dispatch = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected restart dispatch Closure, found {:?}", other),
        };
        let names = match self.stack.pop_data() {
            Data::List(items) => items
                .iter()
                .map(|d| match d {
                    Data::String(s) => s.as_str().to_string(),
                    other => unreachable!("Expected String restart name, found {:?}", other),
                })
                .collect::<Vec<String>>(),
            other => unreachable!("Expected restart names List, found {:?}", other),
        };
        let body_thunk = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            other => unreachable!("Expected restart body thunk Closure, found {:?}", other),
        };
        self.next();
        let base_frame = self.stack.frame_depth() - 1;
        self.prompts.push(Prompt {
            base_frame,
            kind: PromptKind::Restart { names, dispatch },
        });
        self.enter_closure(body_thunk, Data::Unit, None)?;
        Ok(Tick::Continue)
    }

    /// Installs an in-language deep effect/condition handler (`handle <body> { ... }`)
    /// directly onto this fiber's call stack (zero child-fiber allocation).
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
        let base_frame = self.stack.frame_depth() - 1;
        self.prompts.push(Prompt {
            base_frame,
            kind: PromptKind::Handler {
                dispatch,
                span,
                declined: false,
            },
        });
        self.enter_closure(body_thunk, Data::Unit, None)?;
        Ok(Tick::Continue)
    }

    /// Checks whether `self.ip` is in tail position — either directly at
    /// `Opcode::Return`, or following a chain of unconditional `Opcode::Jump`
    /// instructions (e.g. `if` `then`-branch or any `match` arm) directly to
    /// `Opcode::Return`. Returns `Some(locals)` to discard when true.
    ///
    /// Automatically disables frame reuse when the current frame has pending
    /// `defer` cleanups, an unconsumed handler continuation, or an anchored
    /// continuation prompt so cleanups and delimiters execute cleanly after the
    /// callee returns.
    /// Like [`Self::tail_return_locals`], additionally verifying that the caller
    /// frame (`cur_frame - 1`) does not already own a prompt so popping
    /// `cur_frame` before reinstalling a resumed prompt never places two prompts
    /// on the same `base_frame`.
    fn tail_resumptive_locals(&self) -> Option<usize> {
        let cur_frame = self.stack.frame_depth() - 1;
        if cur_frame == 0 {
            return None;
        }
        if self
            .prompts
            .last()
            .is_some_and(|p| p.base_frame + 1 >= cur_frame)
        {
            return None;
        }
        self.tail_return_locals()
    }

    pub(super) fn tail_return_locals(&self) -> Option<usize> {
        if let Some(exit) = self.frame_exits.last() {
            if !exit.defers.is_empty() || exit.owned_cont.is_some() {
                return None;
            }
        }
        let cur_frame = self.stack.frame_depth() - 1;
        if self
            .prompts
            .last()
            .map(|p| p.base_frame == cur_frame)
            .unwrap_or(false)
        {
            return None;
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
        const MAX_PROTOCOL_HOPS: usize = 16;
        let mut protocol_hops: usize = 0;

        let fun = loop {
            match callee {
                Data::Closure(c) => break *c,
                Data::ProtocolMethod(pm) => {
                    protocol_hops += 1;
                    if protocol_hops > MAX_PROTOCOL_HOPS {
                        return Err(Trace::error(
                            "Protocol",
                            &format!(
                                "Protocol dispatch exceeded maximum delegation depth ({})",
                                MAX_PROTOCOL_HOPS
                            ),
                            vec![self.current_span()],
                        ));
                    }
                    if let Some(ref mut remaining) = self.step_budget {
                        if *remaining == 0 {
                            return Err(Trace::error(
                                "Budget",
                                "Fiber exceeded its configured instruction step budget",
                                vec![self.current_span()],
                            ));
                        }
                        *remaining -= 1;
                    }
                    let (proto_ref, method) = *pm;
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
                            fields.insert("protocol".into(), Data::string(proto.0.name.clone()));
                            fields.insert("method".into(), Data::string(method));
                            fields.insert("tag".into(), Data::string(tag));
                            fields.insert("value".into(), arg);
                            fields.insert("message".into(), Data::string(message));
                            self.next();
                            return Ok(Tick::Yield(Effect::condition(Data::label(
                                "Protocol-Not-Implemented",
                                Data::record(fields),
                            ))));
                        }
                    }
                }
                Data::Label(lbl) if lbl.1 == Data::Unit => {
                    // First-class label constructor: `Some 7` constructs `Label("Some", 7)`.
                    self.stack.push_data(Data::label(lbl.into_parts().0, arg));
                    self.next();
                    return Ok(Tick::Continue);
                }
                Data::Builtin(builtin) => match self.call_builtin_tick(builtin, arg)? {
                    super::builtins::BuiltinOutcome::Value(res) => {
                        self.stack.push_data(res);
                        self.next();
                        return Ok(Tick::Continue);
                    }
                    super::builtins::BuiltinOutcome::Condition(cond) => {
                        self.next();
                        return Ok(Tick::Yield(cond));
                    }
                },
                Data::HostFn(hf) => {
                    let res = hf.invoke(arg).map_err(|msg| {
                        Trace::error("HostFn", &msg, vec![self.current_span()])
                    })?;
                    self.charge_host_value(&res)?;
                    self.stack.push_data(res);
                    self.next();
                    return Ok(Tick::Continue);
                }
                Data::Effect(eff) => {
                    // Advance past `Opcode::Call` so resuming continues cleanly
                    // with the handler's return value pushed onto the stack.
                    self.next();
                    return Ok(Tick::Yield(Effect::new(eff.0, eff.1, arg)));
                }
                Data::Continuation(handle) => {
                    let boxed = lock_unpoisoned(&handle.0).take().ok_or_else(|| {
                        Trace::error(
                            "Effect",
                            "One-shot continuation `resume` has already been invoked",
                            vec![self.current_span()],
                        )
                    })?;
                    let mut cont = *boxed
                        .downcast::<Continuation>()
                        .expect("ContinuationHandle must contain a Continuation");

                    if let Some(exit) = self.frame_exits.last_mut() {
                        if exit.owned_cont.as_ref() == Some(&handle) {
                            exit.owned_cont = None;
                        }
                    }
                    self.next();

                    // Re-arm any previously declined prompts inside the resumed segment.
                    for p in &mut cont.segment.prompts {
                        if let PromptKind::Handler { declined, .. } = &mut p.kind {
                            *declined = false;
                        }
                    }
                    // Tail-resumptive handler optimization: when `resume` is in
                    // tail position of the handler arm, pop the handler frame
                    // before splicing so deep effect loops run in O(1) stack.
                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.ip = suspend.ip;
                        self.closure = suspend.closure;
                        self.frame_exits.pop();
                    }
                    let base_frame = self.stack.frame_depth() - 1;
                    self.prompts.push(Prompt {
                        base_frame,
                        kind: PromptKind::Handler {
                            dispatch: cont.dispatch,
                            span: cont.span,
                            declined: false,
                        },
                    });
                    self.splice_segment(cont.segment)?;
                    self.stack.push_data(arg);
                    return Ok(Tick::Continue);
                }
                Data::RestartInvoker(handle) => {
                    let (restart_name, restart_arg) = match arg {
                        Data::String(name) => (name.into_string(), Data::Unit),
                        Data::Tuple(elems) if elems.len() == 2 => {
                            let mut elems = elems.into_vec();
                            let val = elems.pop().unwrap();
                            let name = match elems.pop().unwrap() {
                                Data::String(s) => s.into_string(),
                                other => {
                                    return Err(Trace::error(
                                        "Restart",
                                        &format!(
                                            "Expected restart name String as first tuple element, found '{}'",
                                            other.format_preview(256)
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
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };

                    let boxed = lock_unpoisoned(&handle.0).take().ok_or_else(|| {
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

                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.ip = suspend.ip;
                        self.closure = suspend.closure;
                        self.frame_exits.pop();
                    }
                    let base_frame = self.stack.frame_depth() - 1;
                    self.prompts.push(Prompt {
                        base_frame,
                        kind: PromptKind::Handler {
                            dispatch: cont.dispatch,
                            span: cont.span,
                            declined: false,
                        },
                    });
                    self.splice_segment(cont.segment)?;
                    return self.dispatch_restart(restart_name, restart_arg);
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
                    let boxed = lock_unpoisoned(&handle.0).take().ok_or_else(|| {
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

                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.ip = suspend.ip;
                        self.closure = suspend.closure;
                        self.frame_exits.pop();
                    }
                    let base_frame = self.stack.frame_depth() - 1;
                    let declined_prompt_idx = self.prompts.len();
                    self.prompts.push(Prompt {
                        base_frame,
                        kind: PromptKind::Handler {
                            dispatch: cont.dispatch,
                            span: cont.span,
                            declined: true,
                        },
                    });
                    self.splice_segment(cont.segment)?;
                    return self.dispatch_yield(cont.original_effect, declined_prompt_idx);
                }
                o => {
                    return Err(Trace::error(
                        "Call",
                        &format!(
                            "The data '{}' is not a function and can not be called",
                            o.format_preview(256)
                        ),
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
                for proto in pinned_protocols {
                    if !exit
                        .pinned_protocols
                        .iter()
                        .any(|existing| Arc::ptr_eq(&existing.0, &proto.0))
                    {
                        exit.pinned_protocols.push(proto);
                    }
                }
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
        self.charge_bytes(core::mem::size_of::<(Closure, crate::common::span::Span)>())?;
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
            Data::Rat(_) => "Rat",
            Data::String(_) => "String",
            Data::Bytes(_) => "Bytes",
            Data::FloatArray(_) => "F64Array",
            Data::Regex(_) => "Regex",
            Data::Label(lbl) => lbl.0.as_str(),
            Data::Kind(tag) => tag.as_str(),
            Data::Tuple(_) => "Tuple",
            Data::List(_) => "List",
            Data::Record(_) => "Record",
            Data::Map(_) => "Map",
            Data::Set(_) => "Set",
            Data::Closure(_)
            | Data::Lambda(_)
            | Data::Builtin(_)
            | Data::HostFn(_)
            | Data::ProtocolMethod(_) => "Function",
            Data::UserData(_) => "UserData",
            Data::Effect(_) => "Effect",
            Data::Protocol(_) => "Protocol",
            _ => "Value",
        }
    }

    pub(super) fn protocol(&mut self) -> Result<(), Trace> {
        let name = match self.stack.pop_data() {
            Data::String(name) => name.into_string(),
            other => unreachable!("Expected String protocol name, found {:?}", other),
        };
        self.stack
            .push_data(Data::Protocol(ProtocolHandle::fresh(name)));
        self.done()
    }

    pub(super) fn protocol_method(&mut self) -> Result<(), Trace> {
        let method = match self.stack.pop_data() {
            Data::String(name) => name.into_string(),
            other => unreachable!("Expected String protocol method name, found {:?}", other),
        };
        let proto = match self.stack.pop_data() {
            Data::Protocol(p) => p,
            other => unreachable!("Expected Data::Protocol handle, found {:?}", other),
        };
        self.stack
            .push_data(Data::protocol_method(ProtocolRef::strong(proto), method));
        self.done()
    }

    /// Recursively replaces any strong self-capture of `proto` (including inside
    /// nested records, tuples, lists, or labels) inside a registered protocol
    /// implementation closure with a [`ProtocolRef::Weak`] reference so local
    /// recursively extended protocols drop cleanly with zero `Arc` cycles.
    fn weaken_protocol_self_capture(impl_fn: Data, proto: &ProtocolHandle) -> Data {
        fn weaken_data(val: &mut Data, proto: &ProtocolHandle, depth: usize) -> bool {
            if depth > 64 {
                return false;
            }
            match val {
                Data::ProtocolMethod(pm) => match &pm.0 {
                    ProtocolRef::Strong(p) if p.0.id == proto.0.id => {
                        *val = Data::protocol_method(ProtocolRef::weak(proto), pm.1.clone());
                        true
                    }
                    _ => false,
                },
                Data::Label(lbl) => {
                    let mut inner = lbl.1.clone();
                    let changed = weaken_data(&mut inner, proto, depth + 1);
                    if changed {
                        *val = Data::label(lbl.0.clone(), inner);
                    }
                    changed
                }
                Data::Tuple(elems) => {
                    let mut v = elems.to_vec();
                    let mut changed = false;
                    for item in &mut v {
                        changed |= weaken_data(item, proto, depth + 1);
                    }
                    if changed {
                        *val = Data::tuple(v);
                    }
                    changed
                }
                Data::List(items) => {
                    let mut v = items.to_vec();
                    let mut changed = false;
                    for item in &mut v {
                        changed |= weaken_data(item, proto, depth + 1);
                    }
                    if changed {
                        *val = Data::list(v);
                    }
                    changed
                }
                Data::Record(rec) => {
                    let mut map = BTreeMap::new();
                    let mut changed = false;
                    for (k, v) in rec.iter() {
                        let mut cloned = v.clone();
                        changed |= weaken_data(&mut cloned, proto, depth + 1);
                        map.insert(k.clone(), cloned);
                    }
                    if changed {
                        *val = Data::record(map);
                    }
                    changed
                }
                _ => false,
            }
        }

        match impl_fn {
            Data::Closure(mut c) => {
                for upval in &mut c.captures {
                    if let Upvalue::Strong(cell) = upval {
                        let replacement = {
                            let guard = lock_unpoisoned(cell);
                            if let Some(mut cloned) = guard.clone() {
                                if weaken_data(&mut cloned, proto, 0) {
                                    Some(cloned)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        };
                        if let Some(weakened) = replacement {
                            *upval = Upvalue::Strong(Arc::new(Lock::new(Some(weakened))));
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
            fields.insert("protocol".into(), Data::string(proto.0.name.clone()));
            fields.insert("message".into(), Data::string(message));
            self.next();
            return Ok(Tick::Yield(Effect::condition(Data::label(
                "Protocol-Sealed",
                Data::record(fields),
            ))));
        }

        self.charge_bytes(
            pairs
                .len()
                .saturating_mul(tags.len().max(1))
                .saturating_mul(core::mem::size_of::<Data>() + 48),
        )?;

        let mut replaced = Vec::new();
        {
            let mut table = proto.0.lock_impls();
            for (method_name, impl_fn) in pairs {
                let cycle_free = Self::weaken_protocol_self_capture(impl_fn, &proto);
                let method_str = method_name.into_string();
                for tag_data in tags.iter() {
                    if let Data::String(tag) = tag_data {
                        if let Some(old) = table.insert(
                            (method_str.clone(), tag.as_str().to_string()),
                            cycle_free.clone(),
                        ) {
                            replaced.push(old);
                        }
                    }
                }
            }
        }
        // Drop overwritten protocol implementations *after* releasing the lock
        // guard so `no_std` `RefCell` locks can never re-entrantly panic.
        drop(replaced);

        self.stack.push_data(Data::Unit);
        self.done()?;
        Ok(Tick::Continue)
    }

    /// Return a value from a function.
    /// End the execution of the current lambda.
    /// Takes the number of locals on the stack
    /// Replaces the last frame with the value on the top of the stack.
    /// Expects the stack to be a `[..., Frame, Local 1, ..., Local N, Data]`
    pub(super) fn return_val(&mut self) -> Result<Tick, Trace> {
        // the value to be returned
        let val = self.stack.pop_data();

        // Discard this frame's local slots immediately so uncaptured handler
        // capabilities (`resume`/`invoke-restart`/`decline`) drop their strong
        // `Arc` refs before we check whether `owned_cont` was aborted.
        // (Captured variables live in heap `Upvalue` cells and stay alive for
        // any `defer` closures that captured them.)
        let locals = self.next_number();
        self.stack.discard(locals);

        // Drain any `defer` cleanups (and aborted handler continuations) while
        // the exiting frame is still on the stack so nested `handle` delimiters
        // strictly below this frame stay cleanly ordered (`p.base_frame > base_frame`).
        let mut exec_order = Vec::new();
        if let Some(exit) = self.frame_exits.last_mut() {
            let taken = mem::take(exit);
            Self::drain_frame_exit_defers(taken, &mut exec_order);
        }
        if !exec_order.is_empty() {
            exec_order.reverse();
            return self.start_cleanup_queue(
                exec_order,
                CleanupFinish::FinishReturn { val, locals: 0 },
            );
        }

        // Fast path: no cleanups, tear down the frame immediately.
        let suspend = self.stack.pop_frame();
        self.ip = suspend.ip;
        self.closure = suspend.closure;
        self.frame_exits.pop();

        self.finish_return_to_frame(val)
    }

    /// Completes returning `val` into the now-restored caller frame, popping
    /// any completed `Handler` / `Restart` prompt or advancing an active
    /// `Cleanup` prompt anchored at this frame.
    pub(super) fn finish_return_to_frame(&mut self, val: Data) -> Result<Tick, Trace> {
        let restored_frame = self.stack.frame_depth() - 1;
        while self
            .prompts
            .last()
            .map(|p| p.base_frame == restored_frame)
            .unwrap_or(false)
        {
            match self.prompts.last_mut().unwrap().kind {
                PromptKind::Handler { .. } | PromptKind::Restart { .. } => {
                    self.prompts.pop();
                }
                PromptKind::Cleanup {
                    ref mut remaining, ..
                } => {
                    if let Some((next_closure, _span)) = remaining.pop() {
                        self.enter_closure(next_closure, Data::Unit, None)?;
                        return Ok(Tick::Continue);
                    }
                    let prompt = self.prompts.pop().unwrap();
                    let PromptKind::Cleanup { finish, .. } = prompt.kind else {
                        unreachable!()
                    };
                    return self.complete_cleanup_finish(finish);
                }
            }
        }
        self.stack.push_data(val);
        Ok(Tick::Continue)
    }
}
