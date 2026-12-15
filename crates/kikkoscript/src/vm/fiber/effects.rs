use core::mem;

use crate::{
    common::{
        closure::Closure,
        data::{ContinuationHandle, Data},
        effect::{Effect, EffectId, CONDITION_EFFECT_ID},
        number::build_number,
        opcode::Opcode,
        sync::lock_unpoisoned,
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
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected String effect name, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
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
            // Preserve all suspended `defer` cleanups inside `seg` before
            // returning StackOverflow so unwinding executes them in LIFO order.
            let mut seg_exec = Vec::new();
            Self::drain_segment_defers(seg, &mut seg_exec);
            if !seg_exec.is_empty() {
                seg_exec.reverse();
                let base_frame = self.stack.frame_depth() - 1;
                self.prompts.push(Prompt {
                    base_frame,
                    kind: PromptKind::Cleanup {
                        remaining: seg_exec,
                        finish: CleanupFinish::CompleteRoot(Data::Unit),
                    },
                });
            }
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
            .splice_segment(caller_suspend, seg.frames, seg.suspended, seg.slots);
        for e in &mut seg.frame_exits {
            e.frame_depth += base_frame_offset;
        }
        self.frame_exits.extend(seg.frame_exits);
        for p in &mut seg.prompts {
            p.base_frame += base_frame_offset;
        }
        self.prompts.extend(seg.prompts);
        Ok(())
    }

    #[inline]
    fn frame_exit_for_current_mut(&mut self) -> &mut FrameExit {
        let cur_frame = self.stack.frame_depth() - 1;
        if self
            .frame_exits
            .last()
            .is_some_and(|e| e.frame_depth == cur_frame)
        {
            return self.frame_exits.last_mut().unwrap();
        }
        self.frame_exits.push(FrameExit {
            frame_depth: cur_frame,
            defers: Vec::new(),
            owned_cont: None,
        });
        self.frame_exits.last_mut().unwrap()
    }

    #[inline]
    fn clear_current_owned_cont(&mut self, handle: &ContinuationHandle) {
        let cur_frame = self.stack.frame_depth() - 1;
        if let Some(exit) = self.frame_exits.last_mut() {
            if exit.frame_depth == cur_frame && exit.owned_cont.as_ref() == Some(handle) {
                exit.owned_cont = None;
                if exit.defers.is_empty() {
                    self.frame_exits.pop();
                }
            }
        }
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

                    let (caller_suspend, seg_frames, seg_suspended, seg_slots) =
                        self.stack.split_segment(base_frame);
                    let split_exit_idx = self
                        .frame_exits
                        .partition_point(|e| e.frame_depth <= base_frame);
                    let mut seg_exits = self.frame_exits.split_off(split_exit_idx);
                    for e in &mut seg_exits {
                        e.frame_depth -= base_frame + 1;
                    }
                    for p in &mut inner_prompts {
                        p.base_frame -= base_frame + 1;
                    }
                    let seg_closure = mem::replace(&mut self.closure, caller_suspend.closure);
                    let seg_ip = mem::replace(&mut self.ip, caller_suspend.ip);

                    let seg_bytes = seg_frames
                        .len()
                        .saturating_mul(core::mem::size_of::<usize>())
                        .saturating_add(
                            seg_suspended
                                .len()
                                .saturating_mul(core::mem::size_of::<Suspend>()),
                        )
                        .saturating_add(seg_slots.len().saturating_mul(core::mem::size_of::<crate::vm::slot::Slot>()));
                    self.charge_bytes(seg_bytes)?;

                    let segment = StackSegment {
                        closure: seg_closure,
                        ip: seg_ip,
                        frames: seg_frames,
                        suspended: seg_suspended,
                        slots: seg_slots,
                        frame_exits: seg_exits,
                        prompts: inner_prompts,
                    };

                    let original_effect = effect.clone();
                    let restarts_vec = effect.restarts().to_vec();
                    let restarts_arc = Arc::new(restarts_vec.clone());
                    let available_restarts =
                        Data::list(restarts_vec.into_iter().map(Data::keyword).collect());
                    let raised_eff = Data::effect(effect.id(), effect.name().to_owned());
                    let payload = effect.into_data();
                    let cont = ContinuationHandle::new(Box::new(Continuation {
                        segment,
                        dispatch: dispatch.clone(),
                        span,
                        original_effect,
                    }));
                    let mut cap_fields = BTreeMap::new();
                    cap_fields.insert("decline".into(), Data::Decliner(cont.clone()));
                    cap_fields.insert("has-restart".into(), Data::RestartChecker(restarts_arc.clone()));
                    cap_fields.insert(
                        "restart".into(),
                        Data::partial_builtin(
                            crate::common::data::Builtin::InvokeRestart,
                            vec![Data::RestartInvoker(cont.clone())],
                        ),
                    );
                    cap_fields.insert("restarts".into(), available_restarts);
                    cap_fields.insert("resume".into(), Data::Continuation(cont.clone()));
                    cap_fields.insert(
                        "try-restart".into(),
                        Data::partial_builtin(
                            crate::common::data::Builtin::TryRestart,
                            vec![
                                Data::RestartInvoker(cont.clone()),
                                Data::RestartChecker(restarts_arc),
                            ],
                        ),
                    );
                    let cap_record = Data::record(cap_fields);
                    let dispatch_arg = Data::tuple(vec![
                        raised_eff,
                        payload,
                        cap_record,
                        Data::Decliner(cont.clone()),
                    ]);
                    self.enter_closure(dispatch, dispatch_arg, None)?;
                    self.frame_exit_for_current_mut().owned_cont = Some(cont);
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
        // innermost-first order (keeping `AbortedCont` handles inline in exact
        // LIFO position so handler `defer`s capturing `k` drop `k` before the
        // aborted continuation segment is checked).
        let mut exec_order = Vec::new();
        let split_exit_idx = self
            .frame_exits
            .partition_point(|e| e.frame_depth <= base_frame);
        let mut aborted_exits = self.frame_exits.split_off(split_exit_idx);
        Self::drain_exits_and_prompts(
            &mut aborted_exits,
            &mut aborted_prompts,
            &mut exec_order,
        );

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
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected restart dispatch Closure, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        let names = match self.stack.pop_data() {
            Data::List(items) => {
                let mut out = Vec::with_capacity(items.len());
                for d in items.iter() {
                    match d {
                        Data::String(s) => out.push(s.as_str().to_string()),
                        other => {
                            return Err(Trace::error(
                                "Bytecode",
                                &format!("Expected String restart name, found '{}'", other.format_preview(128)),
                                vec![self.current_span()],
                            ))
                        }
                    }
                }
                out
            }
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected restart names List, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        let body_thunk = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected restart body thunk Closure, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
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
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected handler dispatch Closure, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        let body_thunk = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected handle body thunk Closure, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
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

    #[inline]
    fn can_tail_reuse_current_frame(&self) -> bool {
        let cur_frame = self.stack.frame_depth() - 1;
        if let Some(exit) = self.frame_exits.last() {
            if exit.frame_depth == cur_frame
                && (!exit.defers.is_empty() || exit.owned_cont.is_some())
            {
                return false;
            }
        }
        if self
            .prompts
            .last()
            .is_some_and(|p| p.base_frame == cur_frame)
        {
            return false;
        }
        true
    }

    pub(super) fn tail_return_locals(&self) -> Option<usize> {
        if !self.can_tail_reuse_current_frame() {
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
    #[inline]
    pub(super) fn enter_closure(
        &mut self,
        fun: Closure,
        arg: Data,
        tail_locals: Option<usize>,
    ) -> Result<(), Trace> {
        if let Some(locals) = tail_locals {
            self.stack.discard(locals);
            self.closure = fun;
            self.ip = 0;
        } else {
            if self.stack.frame_depth() >= self.max_frames {
                return Err(Trace::error(
                    "StackOverflow",
                    &format!(
                        "Maximum call stack depth ({}) exceeded",
                        self.max_frames
                    ),
                    vec![self.current_span()],
                ));
            }
            let old_closure = mem::replace(&mut self.closure, fun);
            let old_ip = mem::replace(&mut self.ip, 0);
            self.stack.push_frame(Suspend {
                ip: old_ip,
                closure: old_closure,
            });
        }

        // set up the stack for the function call
        self.stack.declare(self.closure.lambda.decls);
        self.stack.push_data(arg);
        Ok(())
    }

    /// Non-tail call (`Opcode::Call`).
    #[inline]
    pub(super) fn call(&mut self) -> Result<Tick, Trace> {
        self.call_impl(None)
    }

    /// Static tail-position call (`Opcode::TailCall <locals>`).
    #[inline]
    pub(super) fn tail_call(&mut self) -> Result<Tick, Trace> {
        let locals = self.next_number();
        self.call_impl(Some(locals))
    }

    /// Direct non-tail self-recursive call (`Opcode::CallSelf`): avoids
    /// `LoadSelf` + `Box<Closure>` allocation completely.
    #[inline]
    pub(super) fn call_self(&mut self) -> Result<Tick, Trace> {
        let arg = self.stack.pop_data();
        self.next();
        if self.stack.frame_depth() >= self.max_frames {
            return Err(Trace::error(
                "StackOverflow",
                &format!(
                    "Maximum call stack depth ({}) exceeded",
                    self.max_frames
                ),
                vec![self.current_span()],
            ));
        }
        let suspend = Suspend {
            ip: self.ip,
            closure: self.closure.clone(),
        };
        self.stack.push_frame(suspend);
        self.ip = 0;
        self.stack.declare(self.closure.lambda.decls);
        self.stack.push_data(arg);
        Ok(Tick::Continue)
    }

    /// Direct tail-position self-recursive call (`Opcode::TailCallSelf <locals>`):
    /// reuses both the active frame and `self.closure` in place with zero
    /// cloning or allocation when no `defer` or prompt is anchored on the frame.
    #[inline]
    pub(super) fn tail_call_self(&mut self) -> Result<Tick, Trace> {
        let locals = self.next_number();
        let arg = self.stack.pop_data();
        if self.can_tail_reuse_current_frame() {
            self.stack.discard(locals);
            self.ip = 0;
            self.stack.declare(self.closure.lambda.decls);
            self.stack.push_data(arg);
            return Ok(Tick::Continue);
        }
        self.next();
        let fun = self.closure.clone();
        self.enter_closure(fun, arg, None)?;
        Ok(Tick::Continue)
    }

    /// Call a function, label constructor, algebraic effect, or delimited
    /// continuation on the top of the stack, passing the next value as an
    /// argument.
    fn call_impl(&mut self, static_tail_locals: Option<usize>) -> Result<Tick, Trace> {
        // get the callable and argument
        let callee = self.stack.pop_data();
        let arg = self.stack.pop_data();
        self.call_callee_arg(callee, arg, static_tail_locals)
    }

    fn call_callee_arg(
        &mut self,
        callee: Data,
        arg: Data,
        static_tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        let fun = match callee {
            Data::Closure(c) => *c,
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            Data::Label(lbl) if lbl.1 == Data::Unit => {
                // First-class label constructor: `Some 7` constructs `Label("Some", 7)`.
                self.stack.push_data(Data::label(lbl.into_parts().0, arg));
                self.next();
                return Ok(Tick::Continue);
            }
            Data::Builtin(builtin) => {
                if builtin == crate::common::data::Builtin::SmartMatch {
                    let (lhs, rhs) = match arg {
                        Data::Tuple(elems) if elems.len() == 2 => {
                            let mut elems = elems.into_vec();
                            let r = elems.pop().unwrap();
                            let l = elems.pop().unwrap();
                            (l, r)
                        }
                        other => {
                            return Err(Trace::error(
                                "Type",
                                &format!(
                                    "`~~` expects a 2-tuple operand, found '{}'",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ));
                        }
                    };
                    match rhs {
                        Data::Regex(rx) => {
                            let matched = match lhs {
                                Data::String(s) => {
                                    let (_, init_budget) = self.take_op_step_budget(5_000_000);
                                    let mut budget = init_budget;
                                    let max_out =
                                        self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                                    let res = rx.find_first_bounded(s.as_str(), &mut budget, max_out);
                                    self.commit_op_step_budget(init_budget, budget);
                                    match res {
                                        Ok(opt) => opt.is_some(),
                                        Err(e) => {
                                            let span = self.current_span();
                                            match super::builtins::regex_err_to_outcome(e, "~~", &span)? {
                                                super::builtins::BuiltinOutcome::Value(v) => {
                                                    self.stack.push_data(v);
                                                    self.next();
                                                    return Ok(Tick::Continue);
                                                }
                                                super::builtins::BuiltinOutcome::Condition(cond) => {
                                                    self.next();
                                                    return Ok(Tick::Yield(cond));
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => false,
                            };
                            self.stack.push_data(Data::Boolean(matched));
                            self.next();
                            return Ok(Tick::Continue);
                        }
                        Data::Closure(_)
                        | Data::Lambda(_)
                        | Data::HostFn(_)
                        | Data::Builtin(_)
                        | Data::PartialBuiltin(_)
                        | Data::Continuation(_)
                        | Data::Effect(_) => {
                            return self.call_callee_arg(rhs, lhs, static_tail_locals);
                        }
                        Data::Set(set) => {
                            let found = set.0.contains(&lhs);
                            self.stack.push_data(Data::Boolean(found));
                            self.next();
                            return Ok(Tick::Continue);
                        }
                        Data::Map(map) => {
                            let found = map.0.contains_key(&lhs);
                            self.stack.push_data(Data::Boolean(found));
                            self.next();
                            return Ok(Tick::Continue);
                        }
                        other_rhs => {
                            let eq = self.eq_bounded(&lhs, &other_rhs)?;
                            self.stack.push_data(Data::Boolean(eq));
                            self.next();
                            return Ok(Tick::Continue);
                        }
                    }
                }
                let arity = builtin.arity();
                if arity > 1 {
                    self.charge_bytes(core::mem::size_of::<Data>())?;
                    let mut args = Vec::with_capacity(arity);
                    args.push(arg);
                    self.stack.push_data(Data::partial_builtin(builtin, args));
                    self.next();
                    return Ok(Tick::Continue);
                }
                match self.call_builtin_tick(builtin, arg)? {
                    super::builtins::BuiltinOutcome::Value(res) => {
                        self.stack.push_data(res);
                        self.next();
                        return Ok(Tick::Continue);
                    }
                    super::builtins::BuiltinOutcome::Condition(cond) => {
                        self.next();
                        return Ok(Tick::Yield(cond));
                    }
                }
            }
            Data::PartialBuiltin(pb) => {
                let (builtin, mut args, cloned) = pb.into_parts();
                args.push(arg);
                if args.len() < builtin.arity() {
                    let charge_elems = if cloned { args.len() } else { 1 };
                    self.charge_bytes(core::mem::size_of::<Data>() * charge_elems)?;
                    self.stack.push_data(Data::partial_builtin(builtin, args));
                    self.next();
                    return Ok(Tick::Continue);
                }
                if builtin == crate::common::data::Builtin::InvokeRestart {
                    let restart_arg = args.pop().unwrap();
                    let tag_arg = args.pop().unwrap();
                    let invoker = args.pop().unwrap();
                    let restart_name = match tag_arg {
                        Data::Keyword(k) => k.into_string(),
                        other => {
                            return Err(Trace::error(
                                "Restart",
                                &format!(
                                    "`restart` expects a `:keyword` restart name (e.g. `:use-value`, `:skip`), found '{}'",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };
                    let Data::RestartInvoker(handle) = invoker else {
                        return Err(Trace::error(
                            "Restart",
                            "Internal `restart` missing restart invoker handle",
                            vec![self.current_span()],
                        ));
                    };
                    return self.invoke_restart_handle(handle, restart_name, restart_arg);
                }
                if builtin == crate::common::data::Builtin::TryRestart {
                    let fallback = args.pop().unwrap();
                    let restart_arg = args.pop().unwrap();
                    let tag_arg = args.pop().unwrap();
                    let checker = args.pop().unwrap();
                    let invoker = args.pop().unwrap();
                    let restart_name = match tag_arg {
                        Data::Keyword(k) => k.into_string(),
                        other => {
                            return Err(Trace::error(
                                "Restart",
                                &format!(
                                    "`try-restart` expects a `:keyword` restart name (e.g. `:use-value`, `:skip`), found '{}'",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };
                    let has_match = match checker {
                        Data::RestartChecker(names) => names.iter().any(|n| n == &restart_name),
                        _ => false,
                    };
                    if !has_match {
                        self.stack.push_data(fallback);
                        self.next();
                        return Ok(Tick::Continue);
                    }
                    let Data::RestartInvoker(handle) = invoker else {
                        return Err(Trace::error(
                            "Restart",
                            "Internal `try-restart` missing restart invoker handle",
                            vec![self.current_span()],
                        ));
                    };
                    return self.invoke_restart_handle(handle, restart_name, restart_arg);
                }
                match self.call_builtin_tick(builtin, Data::tuple(args))? {
                    super::builtins::BuiltinOutcome::Value(res) => {
                        self.stack.push_data(res);
                        self.next();
                        return Ok(Tick::Continue);
                    }
                    super::builtins::BuiltinOutcome::Condition(cond) => {
                        self.next();
                        return Ok(Tick::Yield(cond));
                    }
                }
            }
                Data::HostFn(hf) => {
                    let _guard = super::enter_host_callback_reentrancy(|| self.current_span())?;
                    let res = hf.invoke(arg).map_err(|msg| {
                        Trace::error("HostFn", &msg, vec![self.current_span()])
                    })?;
                    drop(_guard);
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
                    let boxed = lock_unpoisoned(&handle.0.slot).take().ok_or_else(|| {
                        Trace::error(
                            "Effect",
                            "One-shot continuation `resume` has already been invoked",
                            vec![self.current_span()],
                        )
                    })?;
                    let mut cont = *boxed
                        .downcast::<Continuation>()
                        .expect("ContinuationHandle must contain a Continuation");

                    self.clear_current_owned_cont(&handle);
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
                        Data::Tuple(elems) if elems.len() == 2 => {
                            let mut v = elems.into_vec();
                            let payload = v.pop().unwrap();
                            match v.pop().unwrap() {
                                Data::Keyword(k) => (k.into_string(), payload),
                                other => {
                                    return Err(Trace::error(
                                        "Restart",
                                        &format!(
                                            "Expected a `:keyword` restart name, found '{}'",
                                            other.format_preview(256)
                                        ),
                                        vec![self.current_span()],
                                    ))
                                }
                            }
                        }
                        other => {
                            return Err(Trace::error(
                                "Restart",
                                &format!(
                                    "Expected a `:keyword` restart call (`err.restart :use-value 42`), found '{}'",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };
                    return self.invoke_restart_handle(handle, restart_name, restart_arg);
                }
                Data::RestartChecker(names) => {
                    let name = match arg {
                        Data::Keyword(k) => k,
                        other => {
                            return Err(Trace::error(
                                "Restart",
                                &format!(
                                    "`has-restart` expects a `:keyword` restart name (e.g. `:use-value`), found '{}'",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };
                    self.stack
                        .push_data(Data::Boolean(names.iter().any(|n| n.as_str() == name.as_str())));
                    self.next();
                    return Ok(Tick::Continue);
                }
                Data::Decliner(handle) => {
                    let boxed = lock_unpoisoned(&handle.0.slot).take().ok_or_else(|| {
                        Trace::error(
                            "Effect",
                            "Cannot `decline`: continuation has already been invoked",
                            vec![self.current_span()],
                        )
                    })?;
                    let cont = *boxed
                        .downcast::<Continuation>()
                        .expect("ContinuationHandle must contain a Continuation");

                    self.clear_current_owned_cont(&handle);
                    self.next();

                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.ip = suspend.ip;
                        self.closure = suspend.closure;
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
                Data::Keyword(kw) => {
                    let Data::Map(m) = arg else {
                        return Err(Trace::error(
                            "Type",
                            &format!(
                                "Keyword ':{}' expects a Map argument, found '{}'",
                                kw.as_str(),
                                arg.format_preview(256)
                            ),
                            vec![self.current_span()],
                        ));
                    };
                    let key = Data::Keyword(kw);
                    let res = match m.0.get(&key) {
                        Some(v) => Data::label("Some", v.clone()),
                        None => Data::label("None", Data::Unit),
                    };
                    self.stack.push_data(res);
                    self.next();
                    return Ok(Tick::Continue);
                }
                Data::Set(set) => {
                    let found = set.0.contains(&arg);
                    self.stack.push_data(Data::Boolean(found));
                    self.next();
                    return Ok(Tick::Continue);
                }
                Data::Regex(rx) => {
                    let Data::String(s) = arg else {
                        return Err(Trace::error(
                            "Type",
                            &format!(
                                "Callable Regex expects a String argument, found '{}'",
                                arg.format_preview(256)
                            ),
                            vec![self.current_span()],
                        ));
                    };
                    let (_, init_budget) = self.take_op_step_budget(5_000_000);
                    let mut budget = init_budget;
                    let max_out = self.remaining_memory_budget().unwrap_or(64 * 1024 * 1024);
                    let res = rx.find_first_bounded(s.as_str(), &mut budget, max_out);
                    self.commit_op_step_budget(init_budget, budget);
                    match res {
                        Ok(opt) => {
                            self.stack.push_data(Data::Boolean(opt.is_some()));
                            self.next();
                            return Ok(Tick::Continue);
                        }
                        Err(e) => {
                            let span = self.current_span();
                            match super::builtins::regex_err_to_outcome(e, "regex-call", &span)? {
                                super::builtins::BuiltinOutcome::Value(v) => {
                                    self.stack.push_data(v);
                                    self.next();
                                    return Ok(Tick::Continue);
                                }
                                super::builtins::BuiltinOutcome::Condition(cond) => {
                                    self.next();
                                    return Ok(Tick::Yield(cond));
                                }
                            }
                        }
                    }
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
        };

        self.next();
        let tail_locals = static_tail_locals.filter(|_| self.can_tail_reuse_current_frame());

        self.enter_closure(fun, arg, tail_locals)?;
        Ok(Tick::Continue)
    }

    /// Registers a zero-arg cleanup closure (`defer <expr>`) to execute LIFO
    /// when the current frame exits (normally, on error, or on aborted
    /// continuation / restart drop).
    pub(super) fn register_defer(&mut self) -> Result<(), Trace> {
        let closure = match self.stack.pop_data() {
            Data::Closure(c) => *c,
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => {
                return Err(Trace::error(
                    "Bytecode",
                    &format!("Expected defer cleanup Closure, found '{}'", other.format_preview(128)),
                    vec![self.current_span()],
                ))
            }
        };
        self.charge_bytes(core::mem::size_of::<(Closure, crate::common::span::Span)>())?;
        let span = self.current_span();
        self.frame_exit_for_current_mut()
            .defers
            .push((closure, span));
        self.done()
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

        // Sparse fast path: 99%+ of calls register neither `defer` nor a
        // handler continuation, so this is a single predicted-not-taken check
        // with zero allocation or `FrameExit` pop.
        let cur_frame = self.stack.frame_depth() - 1;
        if self
            .frame_exits
            .last()
            .is_some_and(|e| e.frame_depth == cur_frame)
        {
            let exit = self.frame_exits.pop().unwrap();
            let mut exec_order = Vec::new();
            Self::drain_frame_exit_defers(exit, &mut exec_order);
            if !exec_order.is_empty() {
                exec_order.reverse();
                return self.start_cleanup_queue(
                    exec_order,
                    CleanupFinish::FinishReturn { val, locals: 0 },
                );
            }
        }

        // Fast path: no cleanups, tear down the frame immediately.
        let suspend = self.stack.pop_frame();
        self.ip = suspend.ip;
        self.closure = suspend.closure;

        self.finish_return_to_frame(val)
    }

    /// Completes returning `val` into the now-restored caller frame, popping
    /// any completed `Handler` / `Restart` prompt or advancing an active
    /// `Cleanup` prompt anchored at this frame.
    #[inline]
    pub(super) fn finish_return_to_frame(&mut self, val: Data) -> Result<Tick, Trace> {
        if !self.prompts.is_empty() {
            let restored_frame = self.stack.frame_depth() - 1;
            while self
                .prompts
                .last()
                .is_some_and(|p| p.base_frame == restored_frame)
            {
                let is_cleanup = matches!(
                    self.prompts.last().unwrap().kind,
                    PromptKind::Cleanup { .. }
                );
                if !is_cleanup {
                    self.prompts.pop();
                    continue;
                }
                let frame_depth = self.stack.frame_depth();
                let max_frames = self.max_frames;
                let span_closure = &self.closure;
                let span_ip = self.ip;
                let next_cleanup = {
                    let PromptKind::Cleanup {
                        ref mut remaining, ..
                    } = self.prompts.last_mut().unwrap().kind
                    else {
                        unreachable!()
                    };
                    Self::pop_next_cleanup(remaining, frame_depth, max_frames, || {
                        span_closure.lambda.index_span(span_ip.saturating_sub(1))
                    })?
                };
                if let Some(next_closure) = next_cleanup {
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
        self.stack.push_data(val);
        Ok(Tick::Continue)
    }

    /// Consumes a one-shot handler continuation handle and dispatches directly
    /// to the innermost live restart matching `restart_name` with `restart_arg`,
    /// preserving the O(1) tail-resumptive handler frame optimization.
    fn invoke_restart_handle(
        &mut self,
        handle: ContinuationHandle,
        restart_name: String,
        restart_arg: Data,
    ) -> Result<Tick, Trace> {
        let boxed = lock_unpoisoned(&handle.0.slot).take().ok_or_else(|| {
            Trace::error(
                "Effect",
                "One-shot continuation has already been invoked or declined",
                vec![self.current_span()],
            )
        })?;
        let cont = *boxed
            .downcast::<Continuation>()
            .expect("ContinuationHandle must contain a Continuation");

        self.clear_current_owned_cont(&handle);
        self.next();

        if let Some(locals) = self.tail_resumptive_locals() {
            self.stack.discard(locals);
            let suspend = self.stack.pop_frame();
            self.ip = suspend.ip;
            self.closure = suspend.closure;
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
        self.dispatch_restart(restart_name, restart_arg)
    }
}
