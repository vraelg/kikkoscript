use core::mem;

use crate::{
    common::{
        Closure,
        ContinuationHandle, Data,
        effect::{Effect, EffectId, CONDITION_EFFECT_ID},
        opcode::Opcode,
    },
    compat::*,
    vm::{slot::Suspend, trace::Trace},
};

use super::{
    CleanupFinish, CleanupItem, Continuation, Fiber, FrameExit, Prompt, PromptKind, StackSegment,
    StepStop, Tick, step_from_tick, step_stop_err,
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

    /// Resets any `declined` handler flags (and their `raise_rearms` counters)
    /// on live prompts once an outer handler or host resolves a yield with
    /// real progress (`Value`, `InvokeRestart`, or warning auto-resume).
    pub(super) fn rearm_declined_prompts(&mut self) {
        for prompt in &mut self.prompts {
            if let PromptKind::Handler {
                declined,
                raise_rearms,
                ..
            } = &mut prompt.kind
            {
                *declined = false;
                *raise_rearms = 0;
            }
        }
    }

    /// Re-arms `declined` handler prompts for a host [`ResumeSignal::RaiseCondition`]
    /// while incrementing each declined prompt's per-prompt `raise_rearms` counter,
    /// halting cleanly if any prompt exceeds [`super::MAX_CONSECUTIVE_HOST_RAISES`]
    /// (defeating bypasses where a declining `on-raise` arm calls `warn` or runs
    /// a local `handle`/`restart` before `err.decline ()`).
    pub(super) fn rearm_declined_prompts_for_raise(&mut self) -> Result<(), Trace> {
        let limit = super::MAX_CONSECUTIVE_HOST_RAISES;
        for prompt in &mut self.prompts {
            if let PromptKind::Handler {
                declined,
                raise_rearms,
                ..
            } = &mut prompt.kind
            {
                if *declined {
                    *declined = false;
                    *raise_rearms += 1;
                    if *raise_rearms > limit {
                        return Err(Trace::error(
                            "Condition",
                            &format!(
                                "Exceeded maximum consecutive host RaiseCondition re-entries ({}): possible infinite condition/decline loop",
                                limit
                            ),
                            vec![self.current_span()],
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Splices a detached [`StackSegment`] back onto this fiber's live call
    /// stack, relocating all frame indices and prompt base frames while
    /// enforcing `self.max_frames`.
    fn splice_segment(&mut self, mut seg: StackSegment) -> Result<(), Trace> {
        let resulting_frames = self.stack.frame_depth().saturating_add(seg.frames.len());
        if resulting_frames > self.budgets.max_frames {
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
                    self.budgets.max_frames
                ),
                vec![self.current_span()],
            ));
        }
        self.charge_work_steps(seg.slots.len())?;
        let old_closure = mem::replace(&mut self.closure, seg.closure);
        let old_ip = mem::replace(&mut self.ip, seg.ip);
        let caller_suspend = Suspend {
            ip: old_ip,
            closure: Some(old_closure),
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
            defer_scopes: Vec::new(),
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
                if exit.defers.is_empty() && exit.defer_scopes.is_empty() {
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
                    effect.add_restarts(names);
                }
                PromptKind::Handler { declined: true, .. }
                | PromptKind::Cleanup { .. }
                | PromptKind::OverApply { .. }
                | PromptKind::GrammarReduce(_) => {}
                PromptKind::Handler {
                    declined: false, ..
                } => {
                    let base_frame = self.prompts[idx].base_frame;
                    let (seg_frames_len, seg_suspended_len, seg_slots_len) =
                        self.stack.segment_sizes(base_frame);
                    let seg_bytes = seg_frames_len
                        .saturating_mul(core::mem::size_of::<usize>())
                        .saturating_add(
                            seg_suspended_len.saturating_mul(core::mem::size_of::<Suspend>()),
                        )
                        .saturating_add(
                            seg_slots_len
                                .saturating_mul(core::mem::size_of::<crate::vm::slot::Slot>()),
                        );
                    self.charge_work_steps(seg_slots_len)?;
                    self.charge_bytes(seg_bytes)?;

                    let mut inner_prompts = self.prompts.split_off(idx + 1);
                    let handler_prompt = self.prompts.pop().unwrap();
                    let (dispatch, span, raise_rearms) = match handler_prompt.kind {
                        PromptKind::Handler {
                            dispatch,
                            span,
                            raise_rearms,
                            ..
                        } => (dispatch, span, raise_rearms),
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
                    let resolved_caller = caller_suspend
                        .closure
                        .unwrap_or_else(|| self.closure.clone());
                    let seg_closure = mem::replace(&mut self.closure, resolved_caller);
                    let seg_ip = mem::replace(&mut self.ip, caller_suspend.ip);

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
                    let restarts_arc: Arc<[String]> = Arc::from(restarts_vec.as_slice());
                    let available_restarts =
                        Data::list(restarts_vec.into_iter().map(Data::keyword).collect());
                    let raised_eff = Data::effect(effect.id(), effect.name().to_owned());
                    let payload = effect.into_data();
                    let cont = ContinuationHandle::from_vm_box(Box::new(Continuation {
                        segment,
                        dispatch: dispatch.clone(),
                        span,
                        original_effect,
                        raise_rearms,
                    }));
                    let mut cap_fields = BTreeMap::new();
                    cap_fields.insert("decline".into(), Data::Decliner(cont.clone()));
                    cap_fields.insert("has-restart".into(), Data::RestartChecker(restarts_arc.clone()));
                    cap_fields.insert(
                        "restart".into(),
                        Data::partial_builtin(
                            crate::common::Builtin::InvokeRestart,
                            vec![Data::RestartInvoker(cont.clone())],
                        ),
                    );
                    cap_fields.insert("restarts".into(), available_restarts);
                    cap_fields.insert("resume".into(), Data::Continuation(cont.clone()));
                    cap_fields.insert(
                        "try-restart".into(),
                        Data::partial_builtin(
                            crate::common::Builtin::TryRestart,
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
        self.consecutive_host_raises = 0;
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
        self.restore_suspend(caller_suspend);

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
        self.validate_unary_closure(&dispatch, "restart dispatch")?;
        self.validate_unary_closure(&body_thunk, "restart body thunk")?;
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
        self.validate_unary_closure(&dispatch, "handler dispatch")?;
        self.validate_unary_closure(&body_thunk, "handler body thunk")?;
        let span = self.current_span();

        self.next();
        let base_frame = self.stack.frame_depth() - 1;
        self.prompts.push(Prompt {
            base_frame,
            kind: PromptKind::Handler {
                dispatch,
                span,
                declined: false,
                raise_rearms: 0,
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
                && (!exit.defers.is_empty()
                    || !exit.defer_scopes.is_empty()
                    || exit.owned_cont.is_some())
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
        let lambda = &self.closure.lambda;
        let mut pc = self.ip;
        for _ in 0..64 {
            let (opcode, _) = lambda.decode_instr_at(pc)?;
            match opcode {
                Opcode::Return => {
                    return Some(lambda.read_u16_at(pc + 1)? as usize);
                }
                Opcode::Jump => {
                    pc = lambda.read_u32_at(pc + 1)? as usize;
                }
                _ => return None,
            }
        }
        None
    }

    /// Transitions this fiber into calling a unary `fun(arg)` (e.g. handler /
    /// restart / defer thunks), reusing the current frame when `tail_locals`
    /// Validates that `fun` is a callable unary closure (`arity > 0` and
    /// `arity == 1 + partial_args.len()`), preventing crafted `.kkb` bytecode
    /// from entering an `arity == 0` root lambda or multi-arg lambda via
    /// `Handler`, `Restart`, or `Defer`.
    #[inline]
    fn validate_unary_closure(&self, fun: &Closure, role: &str) -> Result<(), Trace> {
        let arity = fun.lambda.arity as usize;
        let expected = fun.partial_args.len().saturating_add(1);
        if arity == 0 || arity != expected {
            return Err(Trace::error(
                "Bytecode",
                &format!(
                    "Invalid {} closure arity: expected 1 remaining argument, found lambda arity {} with {} partial argument(s)",
                    role,
                    arity,
                    fun.partial_args.len()
                ),
                vec![self.current_span()],
            ));
        }
        Ok(())
    }

    /// Transitions this fiber into calling `fun` with `arg`, either pushing a
    /// new call frame (`tail_locals == None`) or reusing the current frame in
    /// place (`tail_locals == Some(locals)`). Expects `self.ip` to already point
    /// past the invoking opcode.
    #[inline]
    pub(super) fn enter_closure(
        &mut self,
        mut fun: Closure,
        arg: Data,
        tail_locals: Option<usize>,
    ) -> Result<(), Trace> {
        self.validate_unary_closure(&fun, "callback")?;
        if tail_locals.is_none() && self.stack.frame_depth() >= self.budgets.max_frames {
            return Err(self.stack_overflow_err());
        }
        let decls = fun.lambda.decls;
        let extra = fun
            .partial_args
            .len()
            .saturating_add(if tail_locals.is_some() { 1 } else { 2 });
        self.charge_frame_decls(decls, tail_locals.unwrap_or(0), extra)?;
        let partial = mem::take(&mut fun.partial_args);
        if let Some(locals) = tail_locals {
            self.stack.discard(locals);
            self.materialize_top_suspend();
            self.closure = fun;
            self.ip = 0;
        } else {
            let old_closure = mem::replace(&mut self.closure, fun);
            let old_ip = mem::replace(&mut self.ip, 0);
            self.stack.push_frame(Suspend {
                ip: old_ip,
                closure: Some(old_closure),
            });
        }

        // Set up frame locals and push arguments in forward order (`[p_0, ..., p_{m-1}, arg]`)
        // so `arg_{arity-1}` sits on top of the stack for the reverse prologue.
        self.stack.declare(decls);
        for p in partial {
            self.stack.push_data(p);
        }
        self.stack.push_data(arg);
        Ok(())
    }

    /// Transitions this fiber into calling a multi-argument `fun` with
    /// `incoming` arguments (in call order `[arg_0, ..., arg_{k-1}]`) appended
    /// after `fun.partial_args`. Always clears `fun.partial_args` on entry so
    /// `self.closure` inside the frame represents the un-applied function.
    fn enter_closure_n(
        &mut self,
        mut fun: Closure,
        incoming_inline: &mut [Data; 8],
        incoming_overflow: Vec<Data>,
        incoming_len: usize,
        tail_locals: Option<usize>,
    ) -> Result<(), Trace> {
        if tail_locals.is_none() && self.stack.frame_depth() >= self.budgets.max_frames {
            return Err(self.stack_overflow_err());
        }
        let decls = fun.lambda.decls;
        let extra = fun
            .partial_args
            .len()
            .saturating_add(incoming_len)
            .saturating_add(if tail_locals.is_some() { 0 } else { 1 });
        self.charge_frame_decls(decls, tail_locals.unwrap_or(0), extra)?;
        let partial = mem::take(&mut fun.partial_args);
        if let Some(locals) = tail_locals {
            self.stack.discard(locals);
            self.materialize_top_suspend();
            self.closure = fun;
            self.ip = 0;
        } else {
            let old_closure = mem::replace(&mut self.closure, fun);
            let old_ip = mem::replace(&mut self.ip, 0);
            self.stack.push_frame(Suspend {
                ip: old_ip,
                closure: Some(old_closure),
            });
        }

        self.stack.declare(decls);
        // Push partial args forward, then incoming args forward (`[p_0, ..., arg_{k-1}]`)
        // so the last argument sits on top of the stack, matching `TailCallSelfN`.
        for p in partial {
            self.stack.push_data(p);
        }
        if incoming_len <= 8 {
            for slot in incoming_inline.iter_mut().take(incoming_len) {
                self.stack.push_data(mem::replace(slot, Data::Unit));
            }
        } else {
            for arg in incoming_overflow {
                self.stack.push_data(arg);
            }
        }
        Ok(())
    }

    /// Extracts `callee` from a left-to-right call frame `[callee, arg_0, ..., arg_{n-1}]`
    /// on top of the stack and leaves `[arg_{n-1}, ..., arg_0]` (`arg_0` on top)
    /// for `call_callee_n`.
    #[inline(always)]
    fn pop_callee_ltr(&mut self, argc: usize) -> Data {
        let len = self.stack.stack.len();
        if argc == 1 {
            self.stack.stack.swap(len - 2, len - 1);
        } else {
            self.stack.stack[len - 1 - argc..len].reverse();
        }
        self.stack.pop_data()
    }

    /// Non-tail unary call (`Opcode::Call`).
    #[inline]
    pub(super) fn call(&mut self) -> Result<Tick, Trace> {
        let callee = self.pop_callee_ltr(1);
        self.call_callee_n(callee, 1, None, 1)
    }

    /// Static tail-position unary call (`Opcode::TailCall <locals: u16>`).
    #[inline]
    pub(super) fn tail_call(&mut self) -> Result<Tick, Trace> {
        let locals = self.read_u16(self.ip + 1)? as usize;
        let callee = self.pop_callee_ltr(1);
        self.call_callee_n(callee, 1, Some(locals), 3)
    }

    /// Non-tail multi-argument call (`Opcode::CallN <argc: u8>`).
    #[inline]
    pub(super) fn call_n(&mut self) -> Result<Tick, Trace> {
        let argc = self.read_u8(self.ip + 1)?;
        if argc == 0 {
            return Err(self.bytecode_err("CallN argc must be >= 1"));
        }
        let callee = self.pop_callee_ltr(argc as usize);
        self.call_callee_n(callee, argc, None, 2)
    }

    /// Static tail-position multi-argument call
    /// (`Opcode::TailCallN <argc: u8> <locals: u16>`).
    #[inline]
    pub(super) fn tail_call_n(&mut self) -> Result<Tick, Trace> {
        let argc = self.read_u8(self.ip + 1)?;
        if argc == 0 {
            return Err(self.bytecode_err("TailCallN argc must be >= 1"));
        }
        let locals = self.read_u16(self.ip + 2)? as usize;
        let callee = self.pop_callee_ltr(argc as usize);
        self.call_callee_n(callee, argc, Some(locals), 4)
    }

    /// Direct non-tail unary self-recursive call (`Opcode::CallSelf`): avoids
    /// `LoadSelf` + `Box<Closure>` allocation and skips `Closure::clone` by
    /// pushing `Suspend { closure: None }` for same-closure returns.
    #[inline]
    pub(super) fn call_self(&mut self) -> Result<(), Trace> {
        let arg = self.stack.pop_data();
        self.ip += 1;
        if self.stack.frame_depth() >= self.budgets.max_frames {
            return Err(self.stack_overflow_err());
        }
        let decls = self.closure.lambda.decls;
        self.charge_frame_decls(decls, 0, 2)?;
        self.stack.stack.reserve(decls + 2);
        self.stack.push_frame(Suspend {
            ip: self.ip,
            closure: None,
        });
        self.ip = 0;
        self.stack.declare(decls);
        self.stack.push_data(arg);
        Ok(())
    }

    /// Direct tail-position unary self-recursive call (`Opcode::TailCallSelf <locals: u16>`):
    /// reuses both the active frame and `self.closure` in place with zero
    /// cloning or allocation when no `defer` or prompt is anchored on the frame.
    #[inline]
    pub(super) fn tail_call_self(&mut self) -> Result<(), Trace> {
        let locals = self.read_u16(self.ip + 1)? as usize;
        if self.can_tail_reuse_current_frame() {
            let decls = self.closure.lambda.decls;
            if locals == decls {
                self.charge_work_steps(decls)?;
                if self.stack.reset_locals_preserving_tail_args(decls, 1) {
                    self.ip = 0;
                    return Ok(());
                }
            }
            self.charge_frame_decls(decls, locals, 1)?;
            let arg = self.stack.pop_data();
            self.stack.discard(locals);
            self.stack.declare(decls);
            self.ip = 0;
            self.stack.push_data(arg);
            return Ok(());
        }
        let arg = self.stack.pop_data();
        self.ip += 3;
        let fun = self.closure.clone();
        self.enter_closure(fun, arg, None)
    }

    /// Direct non-tail multi-argument self-recursive call
    /// (`Opcode::CallSelfN <argc: u8>`).
    #[inline]
    pub(super) fn call_self_n(&mut self) -> Result<(), Trace> {
        let argc = self.read_u8(self.ip + 1)? as usize;
        if argc == 0 || argc != self.closure.lambda.arity as usize {
            return Err(self.bytecode_err("CallSelfN argc does not match active lambda arity"));
        }
        let (mut inline, overflow) = self.pop_small_args(argc);
        self.ip += 2;
        if self.stack.frame_depth() >= self.budgets.max_frames {
            return Err(self.stack_overflow_err());
        }
        let decls = self.closure.lambda.decls;
        self.charge_frame_decls(decls, 0, argc + 1)?;
        self.stack.stack.reserve(decls + argc + 1);
        self.stack.push_frame(Suspend {
            ip: self.ip,
            closure: None,
        });
        self.ip = 0;
        self.stack.declare(decls);
        self.push_small_args_rev(&mut inline, overflow, argc);
        Ok(())
    }

    /// Direct tail-position multi-argument self-recursive call
    /// (`Opcode::TailCallSelfN <argc: u8> <locals: u16>`): reuses active frame
    /// and `self.closure` in place with zero cloning, arg copying, or heap allocation.
    #[inline]
    pub(super) fn tail_call_self_n(&mut self) -> Result<(), Trace> {
        let argc = self.read_u8(self.ip + 1)? as usize;
        if argc == 0 || argc != self.closure.lambda.arity as usize {
            return Err(self.bytecode_err("TailCallSelfN argc does not match active lambda arity"));
        }
        let locals = self.read_u16(self.ip + 2)? as usize;
        if self.can_tail_reuse_current_frame() {
            let decls = self.closure.lambda.decls;
            if locals == decls {
                self.charge_work_steps(decls)?;
                if self.stack.reset_locals_preserving_tail_args(decls, argc) {
                    self.ip = 0;
                    return Ok(());
                }
            }
            self.charge_frame_decls(decls, locals, argc)?;
            let (mut inline, overflow) = self.pop_small_args(argc);
            self.stack.discard(locals);
            self.stack.declare(decls);
            self.ip = 0;
            self.push_small_args_rev(&mut inline, overflow, argc);
            return Ok(());
        }
        let (mut inline, mut overflow) = self.pop_small_args(argc);
        if argc <= 8 {
            inline[..argc].reverse();
        } else {
            overflow.reverse();
        }
        self.ip += 4;
        let fun = self.closure.clone();
        self.enter_closure_n(fun, &mut inline, overflow, argc, None)
    }

    #[inline]
    fn pop_small_args(&mut self, count: usize) -> ([Data; 8], Vec<Data>) {
        let mut inline = [
            Data::Unit,
            Data::Unit,
            Data::Unit,
            Data::Unit,
            Data::Unit,
            Data::Unit,
            Data::Unit,
            Data::Unit,
        ];
        if count <= 8 {
            for slot in inline.iter_mut().take(count) {
                *slot = self.stack.pop_data();
            }
            (inline, Vec::new())
        } else {
            let mut overflow = Vec::with_capacity(count);
            for _ in 0..count {
                overflow.push(self.stack.pop_data());
            }
            (inline, overflow)
        }
    }

    #[inline]
    fn push_small_args_rev(
        &mut self,
        inline: &mut [Data; 8],
        overflow: Vec<Data>,
        count: usize,
    ) {
        if count <= 8 {
            for slot in inline.iter_mut().take(count).rev() {
                self.stack.push_data(mem::replace(slot, Data::Unit));
            }
        } else {
            for arg in overflow.into_iter().rev() {
                self.stack.push_data(arg);
            }
        }
    }

    /// Delivers a resumed value (`resume` or host `resume_signal`) into the
    /// active frame, immediately dispatching any pending `PromptKind::OverApply`
    /// or `PromptKind::GrammarReduce` anchored at the current frame.
    pub(super) fn deliver_resume_value(&mut self, mut val: Data) -> Result<Tick, Trace> {
        loop {
            let cur_frame = self.stack.frame_depth() - 1;
            if let Some(prompt) = self.prompts.last() {
                if prompt.base_frame == cur_frame {
                    match &prompt.kind {
                        PromptKind::OverApply { .. } => {
                            let prompt = self.prompts.pop().unwrap();
                            let PromptKind::OverApply {
                                remaining_argc,
                                tail_locals,
                            } = prompt.kind
                            else {
                                unreachable!()
                            };
                            return self.call_callee_n(val, remaining_argc, tail_locals, 0);
                        }
                        PromptKind::GrammarReduce(_) => {
                            match self.resume_grammar_reduce(val)? {
                                super::builtins::GrammarReduceStep::Continue(tick) => {
                                    return Ok(tick);
                                }
                                super::builtins::GrammarReduceStep::Finished(final_val) => {
                                    val = final_val;
                                    continue;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            self.stack.push_data(val);
            return Ok(Tick::Continue);
        }
    }

    /// Unified iterative multi-argument call dispatcher handling saturated,
    /// partially applied, and over-applied calls across closures, builtins,
    /// host functions, effects, continuations, restarts, labels, keywords,
    /// sets, and regex predicates with zero Rust recursion.
    pub(super) fn call_callee_n(
        &mut self,
        mut callee: Data,
        mut argc: u8,
        static_tail_locals: Option<usize>,
        mut ip_advance: usize,
    ) -> Result<Tick, Trace> {
        loop {
            let n = argc as usize;
            match callee {
                Data::Closure(_) | Data::Lambda(_) => {
                    let mut fun = match callee {
                        Data::Closure(c) => *c,
                        Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
                        other => {
                            return Err(Trace::error(
                                "Call",
                                &format!(
                                    "The data '{}' is not a function and can not be called",
                                    other.format_preview(256)
                                ),
                                vec![self.current_span()],
                            ))
                        }
                    };
                    let arity = fun.lambda.arity as usize;
                    if arity == 0 || fun.partial_args.len() >= arity {
                        return Err(self.bytecode_err("Invalid closure arity or partial_args count"));
                    }
                    let need = arity - fun.partial_args.len();
                    if n == need {
                        if n == 1 {
                            let arg = self.stack.pop_data();
                            self.ip += ip_advance;
                            let tail_locals =
                                static_tail_locals.filter(|_| self.can_tail_reuse_current_frame());
                            self.enter_closure(fun, arg, tail_locals)?;
                            return Ok(Tick::Continue);
                        }
                        let (mut inline, overflow) = self.pop_small_args(n);
                        self.ip += ip_advance;
                        let tail_locals =
                            static_tail_locals.filter(|_| self.can_tail_reuse_current_frame());
                        self.enter_closure_n(fun, &mut inline, overflow, n, tail_locals)?;
                        return Ok(Tick::Continue);
                    } else if n < need {
                        self.charge_bytes(
                            core::mem::size_of::<Closure>()
                                .saturating_add(n.saturating_mul(core::mem::size_of::<Data>())),
                        )?;
                        fun.partial_args.reserve(n);
                        for _ in 0..n {
                            fun.partial_args.push(self.stack.pop_data());
                        }
                        self.stack.push_data(Data::Closure(Box::new(fun)));
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    } else {
                        // Over-application (`n > need`): leave `n - need`
                        // trailing args on the caller stack and install an
                        // `OverApply` prompt at the caller's frame.
                        let rem = (n - need) as u8;
                        let (mut inline, overflow) = self.pop_small_args(need);
                        self.ip += ip_advance;
                        let cur_frame = self.stack.frame_depth() - 1;
                        self.prompts.push(Prompt {
                            base_frame: cur_frame,
                            kind: PromptKind::OverApply {
                                remaining_argc: rem,
                                tail_locals: static_tail_locals,
                            },
                        });
                        if need == 1 {
                            let arg = mem::replace(&mut inline[0], Data::Unit);
                            self.enter_closure(fun, arg, None)?;
                        } else {
                            self.enter_closure_n(fun, &mut inline, overflow, need, None)?;
                        }
                        return Ok(Tick::Continue);
                    }
                }
                Data::Label(lbl) if lbl.1 == Data::Unit => {
                    // First-class label constructor: `Some 7` constructs `Label("Some", 7)`.
                    // Preserve any opaque provenance attached to the nullary constructor.
                    let arg = self.stack.pop_data();
                    let opaque = lbl.opaque().cloned();
                    let tag_name = lbl.into_parts().0;
                    let res = match opaque {
                        Some(tag) => Data::label_opaque(tag_name, arg, tag),
                        None => Data::label(tag_name, arg),
                    };
                    if n == 1 {
                        self.stack.push_data(res);
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    self.ip += ip_advance;
                    ip_advance = 0;
                    callee = res;
                    argc -= 1;
                }
                Data::Builtin(crate::common::Builtin::SmartMatch) => {
                    let arg = self.stack.pop_data();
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
                                    let max_out = self
                                        .remaining_memory_budget()
                                        .unwrap_or(64 * 1024 * 1024);
                                    let res =
                                        rx.find_first_bounded(s.as_str(), &mut budget, max_out);
                                    self.commit_op_step_budget(init_budget, budget);
                                    match res {
                                        Ok(opt) => opt.is_some(),
                                        Err(e) => {
                                            let span = self.current_span();
                                            match super::builtins::regex_err_to_outcome(
                                                e, "~~", &span,
                                            )? {
                                                super::builtins::BuiltinOutcome::Value(v) => {
                                                    if n == 1 {
                                                        self.stack.push_data(v);
                                                        self.ip += ip_advance;
                                                        return Ok(Tick::Continue);
                                                    }
                                                    self.ip += ip_advance;
                                                    ip_advance = 0;
                                                    callee = v;
                                                    argc -= 1;
                                                    continue;
                                                }
                                                super::builtins::BuiltinOutcome::Condition(
                                                    cond,
                                                ) => {
                                                    self.ip += ip_advance;
                                                    if n > 1 {
                                                        let cur_frame =
                                                            self.stack.frame_depth() - 1;
                                                        self.prompts.push(Prompt {
                                                            base_frame: cur_frame,
                                                            kind: PromptKind::OverApply {
                                                                remaining_argc: argc - 1,
                                                                tail_locals: static_tail_locals,
                                                            },
                                                        });
                                                    }
                                                    return Ok(Tick::Yield(cond));
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => false,
                            };
                            let res = Data::Boolean(matched);
                            if n == 1 {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc -= 1;
                        }
                        Data::Closure(_)
                        | Data::Lambda(_)
                        | Data::HostFn(_)
                        | Data::Builtin(_)
                        | Data::PartialBuiltin(_)
                        | Data::Continuation(_)
                        | Data::Effect(_) => {
                            self.stack.push_data(lhs);
                            callee = rhs;
                        }
                        Data::Set(set) => {
                            self.charge_collection_key(&lhs, set.0.len())?;
                            let res = Data::Boolean(set.0.contains(&lhs));
                            if n == 1 {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc -= 1;
                        }
                        Data::Map(map) => {
                            self.charge_collection_key(&lhs, map.0.len())?;
                            let res = Data::Boolean(map.0.contains_key(&lhs));
                            if n == 1 {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc -= 1;
                        }
                        other_rhs => {
                            let res = Data::Boolean(self.eq_bounded(&lhs, &other_rhs)?);
                            if n == 1 {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc -= 1;
                        }
                    }
                }
                Data::Builtin(builtin) => {
                    let arity = builtin.arity();
                    if n < arity {
                        self.charge_bytes(n.saturating_mul(core::mem::size_of::<Data>()))?;
                        let mut args = Vec::with_capacity(arity);
                        for _ in 0..n {
                            args.push(self.stack.pop_data());
                        }
                        self.stack.push_data(Data::partial_builtin(builtin, args));
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    if matches!(
                        builtin,
                        crate::common::Builtin::SealOpaqueRecord
                            | crate::common::Builtin::SealOpaqueLabel
                    ) {
                        let res = self.seal_opaque_from_stack(builtin)?;
                        if n == arity {
                            self.stack.push_data(res);
                            self.ip += ip_advance;
                            return Ok(Tick::Continue);
                        }
                        self.ip += ip_advance;
                        ip_advance = 0;
                        callee = res;
                        argc = (n - arity) as u8;
                        continue;
                    }
                    if matches!(
                        builtin,
                        crate::common::Builtin::GrammarReduceFlat
                            | crate::common::Builtin::GrammarReduceFlatOpts
                    ) {
                        let mut args = Vec::with_capacity(arity);
                        for _ in 0..arity {
                            args.push(self.stack.pop_data());
                        }
                        let span = self.current_span();
                        self.ip += ip_advance;
                        let cur_frame = self.stack.frame_depth() - 1;
                        let extra = (n - arity) as u8;
                        let over_apply = (extra > 0).then_some((extra, static_tail_locals));
                        let with_opts =
                            builtin == crate::common::Builtin::GrammarReduceFlatOpts;
                        match self.start_grammar_reduce_flat_dispatch(
                            with_opts,
                            args,
                            cur_frame,
                            over_apply,
                            &span,
                        )? {
                            super::builtins::GrammarReduceStep::Continue(tick) => return Ok(tick),
                            super::builtins::GrammarReduceStep::Finished(res) => {
                                if extra == 0 {
                                    self.stack.push_data(res);
                                    return Ok(Tick::Continue);
                                }
                                ip_advance = 0;
                                callee = res;
                                argc = extra;
                                continue;
                            }
                        }
                    }
                    let call_arg = if arity == 1 {
                        self.stack.pop_data()
                    } else {
                        let mut args = Vec::with_capacity(arity);
                        for _ in 0..arity {
                            args.push(self.stack.pop_data());
                        }
                        Data::tuple(args)
                    };
                    match self.call_builtin_tick(builtin, call_arg)? {
                        super::builtins::BuiltinOutcome::Value(res) => {
                            if n == arity {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc = (n - arity) as u8;
                        }
                        super::builtins::BuiltinOutcome::Condition(cond) => {
                            self.ip += ip_advance;
                            if n > arity {
                                let cur_frame = self.stack.frame_depth() - 1;
                                self.prompts.push(Prompt {
                                    base_frame: cur_frame,
                                    kind: PromptKind::OverApply {
                                        remaining_argc: (n - arity) as u8,
                                        tail_locals: static_tail_locals,
                                    },
                                });
                            }
                            return Ok(Tick::Yield(cond));
                        }
                    }
                }
                Data::PartialBuiltin(pb) => {
                    let (builtin, mut args, cloned) = pb.into_parts();
                    let arity = builtin.arity();
                    if args.len() >= arity {
                        return Err(Trace::error(
                            "Bytecode",
                            &format!(
                                "Malformed PartialBuiltin `{:?}` with {} pre-applied args for arity {}",
                                builtin,
                                args.len(),
                                arity
                            ),
                            vec![self.current_span()],
                        ));
                    }
                    let need = arity - args.len();
                    if n < need {
                        for _ in 0..n {
                            args.push(self.stack.pop_data());
                        }
                        let charge_elems = if cloned { args.len() } else { n };
                        self.charge_bytes(core::mem::size_of::<Data>() * charge_elems)?;
                        self.stack.push_data(Data::partial_builtin(builtin, args));
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    for _ in 0..need {
                        args.push(self.stack.pop_data());
                    }
                    if builtin == crate::common::Builtin::InvokeRestart {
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
                        return self.invoke_restart_handle(
                            handle,
                            restart_name,
                            restart_arg,
                            ip_advance,
                            (n - need) as u8,
                            static_tail_locals,
                        );
                    }
                    if builtin == crate::common::Builtin::TryRestart {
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
                            if n == need {
                                self.stack.push_data(fallback);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = fallback;
                            argc = (n - need) as u8;
                            continue;
                        }
                        let Data::RestartInvoker(handle) = invoker else {
                            return Err(Trace::error(
                                "Restart",
                                "Internal `try-restart` missing restart invoker handle",
                                vec![self.current_span()],
                            ));
                        };
                        return self.invoke_restart_handle(
                            handle,
                            restart_name,
                            restart_arg,
                            ip_advance,
                            (n - need) as u8,
                            static_tail_locals,
                        );
                    }
                    if matches!(
                        builtin,
                        crate::common::Builtin::SealOpaqueRecord
                            | crate::common::Builtin::SealOpaqueLabel
                    ) {
                        let res = self.seal_opaque_from_args(builtin, args)?;
                        if n == need {
                            self.stack.push_data(res);
                            self.ip += ip_advance;
                            return Ok(Tick::Continue);
                        }
                        self.ip += ip_advance;
                        ip_advance = 0;
                        callee = res;
                        argc = (n - need) as u8;
                        continue;
                    }
                    if matches!(
                        builtin,
                        crate::common::Builtin::GrammarReduceFlat
                            | crate::common::Builtin::GrammarReduceFlatOpts
                    ) {
                        let span = self.current_span();
                        self.ip += ip_advance;
                        let cur_frame = self.stack.frame_depth() - 1;
                        let extra = (n - need) as u8;
                        let over_apply = (extra > 0).then_some((extra, static_tail_locals));
                        let with_opts =
                            builtin == crate::common::Builtin::GrammarReduceFlatOpts;
                        match self.start_grammar_reduce_flat_dispatch(
                            with_opts,
                            args,
                            cur_frame,
                            over_apply,
                            &span,
                        )? {
                            super::builtins::GrammarReduceStep::Continue(tick) => return Ok(tick),
                            super::builtins::GrammarReduceStep::Finished(res) => {
                                if extra == 0 {
                                    self.stack.push_data(res);
                                    return Ok(Tick::Continue);
                                }
                                ip_advance = 0;
                                callee = res;
                                argc = extra;
                                continue;
                            }
                        }
                    }
                    match self.call_builtin_tick(builtin, Data::tuple(args))? {
                        super::builtins::BuiltinOutcome::Value(res) => {
                            if n == need {
                                self.stack.push_data(res);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = res;
                            argc = (n - need) as u8;
                        }
                        super::builtins::BuiltinOutcome::Condition(cond) => {
                            self.ip += ip_advance;
                            if n > need {
                                let cur_frame = self.stack.frame_depth() - 1;
                                self.prompts.push(Prompt {
                                    base_frame: cur_frame,
                                    kind: PromptKind::OverApply {
                                        remaining_argc: (n - need) as u8,
                                        tail_locals: static_tail_locals,
                                    },
                                });
                            }
                            return Ok(Tick::Yield(cond));
                        }
                    }
                }
                Data::HostFn(hf) => {
                    let (res, consumed) = self.call_host_fn(hf, n)?;
                    if n == consumed {
                        self.stack.push_data(res);
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    self.ip += ip_advance;
                    ip_advance = 0;
                    callee = res;
                    argc = (n - consumed) as u8;
                }
                Data::Effect(eff) => {
                    let arg = self.stack.pop_data();
                    // Advance past invoking call opcode so resuming continues
                    // cleanly (and dispatches `OverApply` if `n > 1`).
                    self.ip += ip_advance;
                    if n > 1 {
                        let cur_frame = self.stack.frame_depth() - 1;
                        self.prompts.push(Prompt {
                            base_frame: cur_frame,
                            kind: PromptKind::OverApply {
                                remaining_argc: argc - 1,
                                tail_locals: static_tail_locals,
                            },
                        });
                    }
                    return Ok(Tick::Yield(Effect::new(eff.0, eff.1, arg)));
                }
                Data::Continuation(handle) => {
                    let arg = self.stack.pop_data();
                    let boxed = handle.take_vm_box().ok_or_else(|| {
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
                    self.ip += ip_advance;
                    if n > 1 {
                        let cur_frame = self.stack.frame_depth() - 1;
                        self.prompts.push(Prompt {
                            base_frame: cur_frame,
                            kind: PromptKind::OverApply {
                                remaining_argc: argc - 1,
                                tail_locals: static_tail_locals,
                            },
                        });
                    }

                    // Re-arm any previously declined prompts inside the resumed segment.
                    for p in &mut cont.segment.prompts {
                        if let PromptKind::Handler {
                            declined,
                            raise_rearms,
                            ..
                        } = &mut p.kind
                        {
                            *declined = false;
                            *raise_rearms = 0;
                        }
                    }
                    // Tail-resumptive handler optimization: when `resume` is in
                    // tail position of the handler arm, pop the handler frame
                    // before splicing so deep effect loops run in O(1) stack.
                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.restore_suspend(suspend);
                    }
                    let base_frame = self.stack.frame_depth() - 1;
                    self.prompts.push(Prompt {
                        base_frame,
                        kind: PromptKind::Handler {
                            dispatch: cont.dispatch,
                            span: cont.span,
                            declined: false,
                            raise_rearms: 0,
                        },
                    });
                    self.splice_segment(cont.segment)?;
                    self.consecutive_host_raises = 0;
                    return self.deliver_resume_value(arg);
                }
                Data::RestartInvoker(handle) => {
                    let arg = self.stack.pop_data();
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
                    return self.invoke_restart_handle(
                        handle,
                        restart_name,
                        restart_arg,
                        ip_advance,
                        argc - 1,
                        static_tail_locals,
                    );
                }
                Data::RestartChecker(names) => {
                    let arg = self.stack.pop_data();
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
                    let res = Data::Boolean(names.iter().any(|n| n.as_str() == name.as_str()));
                    if n == 1 {
                        self.stack.push_data(res);
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    self.ip += ip_advance;
                    ip_advance = 0;
                    callee = res;
                    argc -= 1;
                }
                Data::Decliner(handle) => {
                    let _arg = self.stack.pop_data();
                    let boxed = handle.take_vm_box().ok_or_else(|| {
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
                    self.ip += ip_advance;
                    if n > 1 {
                        let cur_frame = self.stack.frame_depth() - 1;
                        self.prompts.push(Prompt {
                            base_frame: cur_frame,
                            kind: PromptKind::OverApply {
                                remaining_argc: argc - 1,
                                tail_locals: static_tail_locals,
                            },
                        });
                    }

                    if let Some(locals) = self.tail_resumptive_locals() {
                        self.stack.discard(locals);
                        let suspend = self.stack.pop_frame();
                        self.restore_suspend(suspend);
                    }
                    let base_frame = self.stack.frame_depth() - 1;
                    let declined_prompt_idx = self.prompts.len();
                    self.prompts.push(Prompt {
                        base_frame,
                        kind: PromptKind::Handler {
                            dispatch: cont.dispatch,
                            span: cont.span,
                            declined: true,
                            raise_rearms: cont.raise_rearms,
                        },
                    });
                    self.splice_segment(cont.segment)?;
                    return self.dispatch_yield(cont.original_effect, declined_prompt_idx);
                }
                Data::Keyword(kw) => {
                    let arg = self.stack.pop_data();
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
                    self.charge_collection_key(&key, m.0.len())?;
                    let res = match m.0.get(&key) {
                        Some(v) => Data::label("Some", v.clone()),
                        None => Data::label("None", Data::Unit),
                    };
                    if n == 1 {
                        self.stack.push_data(res);
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    self.ip += ip_advance;
                    ip_advance = 0;
                    callee = res;
                    argc -= 1;
                }
                Data::Set(set) => {
                    let arg = self.stack.pop_data();
                    self.charge_collection_key(&arg, set.0.len())?;
                    let res = Data::Boolean(set.0.contains(&arg));
                    if n == 1 {
                        self.stack.push_data(res);
                        self.ip += ip_advance;
                        return Ok(Tick::Continue);
                    }
                    self.ip += ip_advance;
                    ip_advance = 0;
                    callee = res;
                    argc -= 1;
                }
                Data::Regex(rx) => {
                    let arg = self.stack.pop_data();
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
                            let val = Data::Boolean(opt.is_some());
                            if n == 1 {
                                self.stack.push_data(val);
                                self.ip += ip_advance;
                                return Ok(Tick::Continue);
                            }
                            self.ip += ip_advance;
                            ip_advance = 0;
                            callee = val;
                            argc -= 1;
                        }
                        Err(e) => {
                            let span = self.current_span();
                            match super::builtins::regex_err_to_outcome(e, "regex-call", &span)? {
                                super::builtins::BuiltinOutcome::Value(v) => {
                                    if n == 1 {
                                        self.stack.push_data(v);
                                        self.ip += ip_advance;
                                        return Ok(Tick::Continue);
                                    }
                                    self.ip += ip_advance;
                                    ip_advance = 0;
                                    callee = v;
                                    argc -= 1;
                                }
                                super::builtins::BuiltinOutcome::Condition(cond) => {
                                    self.ip += ip_advance;
                                    if n > 1 {
                                        let cur_frame = self.stack.frame_depth() - 1;
                                        self.prompts.push(Prompt {
                                            base_frame: cur_frame,
                                            kind: PromptKind::OverApply {
                                                remaining_argc: argc - 1,
                                                tail_locals: static_tail_locals,
                                            },
                                        });
                                    }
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
            }
        }
    }

    #[inline(never)]
    fn call_host_fn(
        &mut self,
        hf: crate::common::HostFnHandle,
        n: usize,
    ) -> Result<(Data, usize), Trace> {
        if hf.remaining_arity() > 1 {
            return self.call_host_fn_curried(hf, n);
        }
        if !hf.captured_args().is_empty() {
            self.charge_work_steps(hf.captured_args().len().saturating_add(1))?;
        }
        let arg = self.stack.pop_data();
        let _guard = super::enter_host_callback_reentrancy(|| self.current_span())?;
        let res = hf
            .invoke(arg)
            .map_err(|msg| Trace::error("HostFn", &msg, vec![self.current_span()]))?;
        drop(_guard);
        self.charge_host_value(&res)?;
        Ok((res, 1))
    }

    #[inline(never)]
    fn call_host_fn_curried(
        &mut self,
        hf: crate::common::HostFnHandle,
        n: usize,
    ) -> Result<(Data, usize), Trace> {
        let rem = hf.remaining_arity();
        let take = n.min(rem);
        let total_args = hf.captured_args().len().saturating_add(take);
        self.charge_work_steps(total_args)?;
        if take < rem {
            self.charge_bytes(
                64usize.saturating_add(
                    total_args.saturating_mul(core::mem::size_of::<Data>()),
                ),
            )?;
            let mut args = Vec::with_capacity(take);
            for _ in 0..take {
                args.push(self.stack.pop_data());
            }
            let res = hf
                .invoke_many(args)
                .map_err(|msg| Trace::error("HostFn", &msg, vec![self.current_span()]))?;
            return Ok((res, take));
        }
        let mut args = Vec::with_capacity(rem);
        for _ in 0..rem {
            args.push(self.stack.pop_data());
        }
        let _guard = super::enter_host_callback_reentrancy(|| self.current_span())?;
        let res = hf
            .invoke_many(args)
            .map_err(|msg| Trace::error("HostFn", &msg, vec![self.current_span()]))?;
        drop(_guard);
        self.charge_host_value(&res)?;
        Ok((res, rem))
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
        self.validate_unary_closure(&closure, "defer cleanup")?;
        self.charge_bytes(core::mem::size_of::<(Closure, crate::common::Span)>())?;
        let span = self.current_span();
        self.frame_exit_for_current_mut()
            .defers
            .push((closure, span));
        self.done()
    }

    /// Enters a lexical `do ... end` defer scope in the active frame.
    #[inline]
    pub(super) fn enter_defer_scope(&mut self) -> Result<(), Trace> {
        let exit = self.frame_exit_for_current_mut();
        let mark = exit.defers.len();
        exit.defer_scopes.push(mark);
        self.done()
    }

    /// Exits the innermost lexical `defer` scope in the active frame, executing
    /// all `defer` thunks registered since the matching `EnterDeferScope` in
    /// LIFO order while preserving the block's result value on top of the stack.
    #[inline]
    pub(super) fn exit_defer_scope(&mut self) -> Result<Tick, Trace> {
        self.ip += 1;
        let cur_frame = self.stack.frame_depth() - 1;
        let mut scoped_defers: Vec<(Closure, crate::common::Span)> = Vec::new();
        let mut found_scope = false;
        if let Some(exit) = self.frame_exits.last_mut() {
            if exit.frame_depth == cur_frame {
                if let Some(mark) = exit.defer_scopes.pop() {
                    found_scope = true;
                    if mark <= exit.defers.len() {
                        scoped_defers = exit.defers.split_off(mark);
                    }
                    if exit.defers.is_empty()
                        && exit.defer_scopes.is_empty()
                        && exit.owned_cont.is_none()
                    {
                        self.frame_exits.pop();
                    }
                }
            }
        }
        if !found_scope {
            return Err(self.bytecode_err("ExitDeferScope without matching EnterDeferScope"));
        }
        if scoped_defers.is_empty() {
            return Ok(Tick::Continue);
        }
        let val = self.stack.pop_data();
        // `start_cleanup_queue` pops from the back, so keeping `scoped_defers`
        // in registration order executes the last-registered defer first (LIFO).
        let queue: Vec<CleanupItem> = scoped_defers
            .into_iter()
            .map(|(cl, sp)| CleanupItem::Defer(cl, sp))
            .collect();
        self.start_cleanup_queue(queue, CleanupFinish::ResumeBlock(val))
    }

    /// Pops top-of-stack and pushes `true` if it is a `Data::Record`, else `false`.
    #[inline]
    pub(super) fn is_record(&mut self) -> Result<(), Trace> {
        let val = self.stack.pop_data();
        self.stack.push_data(Data::Boolean(matches!(val, Data::Record(_))));
        self.done()
    }

    /// Return a value from a function (`Return <locals: u16>`).
    /// End the execution of the current lambda.
    /// Replaces the last frame with the value on the top of the stack.
    /// Expects the stack to be a `[..., Frame, Local 1, ..., Local N, Data]`
    #[inline]
    pub(super) fn return_val(&mut self) -> Result<(), Box<StepStop>> {
        let locals = match self.read_u16(self.ip + 1) {
            Ok(v) => v as usize,
            Err(e) => return Err(step_stop_err(e)),
        };

        // Sparse fast path: 99%+ of calls register neither `defer` nor a
        // handler continuation or prompt anchored on the caller frame.
        let cur_frame = self.stack.frame_depth() - 1;
        if !self
            .frame_exits
            .last()
            .is_some_and(|e| e.frame_depth == cur_frame)
            && !self
                .prompts
                .last()
                .is_some_and(|p| p.base_frame + 1 >= cur_frame)
        {
            if let Some(suspend) = self.stack.return_frame_fast(locals) {
                self.restore_suspend(suspend);
                return Ok(());
            }
        }

        // Slow path (cleanups, prompts, or unusual stack layout).
        let val = self.stack.pop_data();
        self.stack.discard(locals);
        self.return_val_slow(val, cur_frame)
    }

    #[cold]
    #[inline(never)]
    fn return_val_slow(&mut self, val: Data, cur_frame: usize) -> Result<(), Box<StepStop>> {
        if self
            .frame_exits
            .last()
            .is_some_and(|e| e.frame_depth == cur_frame)
        {
            let exit = self.frame_exits.pop().unwrap();
            if exit.owned_cont.is_some() {
                self.consecutive_host_raises = 0;
            }
            let mut exec_order = Vec::new();
            Self::drain_frame_exit_defers(exit, &mut exec_order);
            if !exec_order.is_empty() {
                exec_order.reverse();
                return step_from_tick(self.start_cleanup_queue(
                    exec_order,
                    CleanupFinish::FinishReturn { val, locals: 0 },
                ));
            }
        }

        let suspend = self.stack.pop_frame();
        self.restore_suspend(suspend);
        step_from_tick(self.finish_return_to_frame(val))
    }

    /// Completes returning `val` into the now-restored caller frame, popping
    /// any completed `Handler` / `Restart` prompt, advancing an active
    /// `Cleanup` or `GrammarReduce` prompt, or dispatching a pending
    /// `OverApply` prompt anchored at this frame.
    #[inline]
    pub(super) fn finish_return_to_frame(&mut self, mut val: Data) -> Result<Tick, Trace> {
        if !self.prompts.is_empty() {
            let restored_frame = self.stack.frame_depth() - 1;
            while self
                .prompts
                .last()
                .is_some_and(|p| p.base_frame == restored_frame)
            {
                match &self.prompts.last().unwrap().kind {
                    PromptKind::Handler { .. } | PromptKind::Restart { .. } => {
                        self.prompts.pop();
                        continue;
                    }
                    PromptKind::OverApply { .. } => {
                        let prompt = self.prompts.pop().unwrap();
                        let PromptKind::OverApply {
                            remaining_argc,
                            tail_locals,
                        } = prompt.kind
                        else {
                            unreachable!()
                        };
                        return self.call_callee_n(val, remaining_argc, tail_locals, 0);
                    }
                    PromptKind::GrammarReduce(_) => {
                        match self.resume_grammar_reduce(val)? {
                            super::builtins::GrammarReduceStep::Continue(tick) => {
                                return Ok(tick);
                            }
                            super::builtins::GrammarReduceStep::Finished(final_val) => {
                                val = final_val;
                                continue;
                            }
                        }
                    }
                    PromptKind::Cleanup { .. } => {}
                }
                let frame_depth = self.stack.frame_depth();
                let max_frames = self.budgets.max_frames;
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
        ip_advance: usize,
        extra_argc: u8,
        static_tail_locals: Option<usize>,
    ) -> Result<Tick, Trace> {
        let boxed = handle.take_vm_box().ok_or_else(|| {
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
        self.ip += ip_advance;

        if extra_argc > 0 {
            let cur_frame = self.stack.frame_depth() - 1;
            self.prompts.push(Prompt {
                base_frame: cur_frame,
                kind: PromptKind::OverApply {
                    remaining_argc: extra_argc,
                    tail_locals: static_tail_locals,
                },
            });
        }

        if let Some(locals) = self.tail_resumptive_locals() {
            self.stack.discard(locals);
            let suspend = self.stack.pop_frame();
            self.restore_suspend(suspend);
        }
        let base_frame = self.stack.frame_depth() - 1;
        self.prompts.push(Prompt {
            base_frame,
            kind: PromptKind::Handler {
                dispatch: cont.dispatch,
                span: cont.span,
                declined: false,
                raise_rearms: 0,
            },
        });
        self.splice_segment(cont.segment)?;
        self.dispatch_restart(restart_name, restart_arg)
    }
}
