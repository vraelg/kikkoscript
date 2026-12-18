use core::future::Future;
#[cfg(feature = "std")]
use std::{io, path::Path};

use crate::{
    common::{
        Closure,
        Data,
        effect::Effect as RaisedEffect,
        Inject,
        Module,
        Source,
        Span,
    },
    compat::*,
    kernel::Exit,
    prelude::{
        check_source_with_full_options, compile_module_with_full_options,
        compile_source_with_full_options,
    },
    vm::{
        fiber::{Fiber, ResumeSignal, Step},
        trace::Trace,
    },
};

use super::{
    replay::{freeze_replay_data, freeze_replay_signal},
    types::{deserialize_as, normalize_exit_code},
    EffectEvent, EffectTrace, Host, HostBytecode, HostError,
};

impl<'a> Host<'a> {
    fn validate_global_names(&self) -> Result<(), HostError> {
        for name in self.globals.keys() {
            if crate::compiler::interface::is_reserved_compiler_ident(name) || name.contains('#') {
                return Err(HostError::Syntax(crate::compiler::Syntax::error_no_note(
                    &format!(
                        "Host global name `{}` uses a compiler-reserved internal prefix",
                        name
                    ),
                )));
            }
        }
        Ok(())
    }

    pub(super) fn build_fiber(&self, closure: Closure, pass_globals: bool) -> Result<Fiber, HostError> {
        if let Err(err) = closure.lambda.verify_detailed() {
            return Err(HostError::Runtime(Trace::error(
                "Bytecode",
                err.message(),
                vec![],
            )));
        }
        let mut remaining_steps = self.sandbox.step_budget;
        let mut remaining_mem = self.sandbox.memory_budget;
        let mut fiber = if pass_globals {
            if let Some(arg) = self.globals_arg() {
                // Top-level compiled wrapper evaluates to `Data::Closure(fn)`
                // taking `globals_arg`; run boot under the same sandbox budgets
                // and debit whatever steps/bytes boot consumed from the main
                // fiber so untrusted bytecode cannot amplify budgets 2x.
                let span = closure.lambda.index_span(0);
                let mut boot = Fiber::init(closure).with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = remaining_steps {
                    boot = boot.with_step_budget(budget);
                }
                if let Some(mem_budget) = remaining_mem {
                    boot = boot.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    boot = boot.with_ii_tags(Arc::clone(tags));
                }
                let wrapper_fn = match boot.eval()? {
                    Data::Closure(c) => *c,
                    Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
                    other => {
                        return Err(HostError::type_mismatch(
                            "Compiled global-wrapper Closure",
                            other,
                        ))
                    }
                };
                if remaining_steps.is_some() {
                    remaining_steps = boot.remaining_step_budget();
                }
                if remaining_mem.is_some() {
                    remaining_mem = boot.remaining_memory_budget();
                }
                Fiber::init_call(wrapper_fn, arg, span)
            } else {
                Fiber::init(closure)
            }
        } else {
            Fiber::init(closure)
        };
        fiber = fiber.with_max_frames(self.sandbox.max_frames);
        if let Some(budget) = remaining_steps {
            fiber = fiber.with_step_budget(budget);
        }
        if let Some(mem_budget) = remaining_mem {
            fiber = fiber.with_memory_budget(mem_budget);
        }
        if let Some(ref tags) = self.ii_tags {
            fiber = fiber.with_ii_tags(Arc::clone(tags));
        }
        Ok(fiber)
    }

    /// Compiles a single [`Source`] into immutable, shareable [`HostBytecode`]
    /// according to this host's prelude, type-checking, and registered global
    /// bindings (carrying the global-names fingerprint). Cache and execute it
    /// repeatedly via [`Host::run_bytecode`].
    pub fn compile_bytecode(&self, source: Arc<Source>) -> Result<HostBytecode, HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (lambda, inferred) = compile_source_with_full_options(
            Arc::clone(&source),
            self.compile.use_prelude,
            self.compile.allow_macros,
            self.compile.typecheck,
            &names,
            &self.global_tys,
            &self.effect_sigs,
        )?;
        if let Some(inferred) = inferred {
            self.verify_strict_effects(&inferred, &source)?;
        }
        Ok(HostBytecode {
            lambda,
            expected_globals: names,
        })
    }

    /// Statically type-checks a [`Source`] against this host's prelude,
    /// registered global types, and strict-effect policy without executing it.
    pub fn check_source(
        &self,
        source: Arc<Source>,
    ) -> Result<crate::common::InferredType, HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (inferred, _) = check_source_with_full_options(
            Arc::clone(&source),
            self.compile.use_prelude,
            self.compile.allow_macros,
            &names,
            &self.global_tys,
            &self.effect_sigs,
        )?;
        self.verify_strict_effects(&inferred, &source)?;
        Ok(inferred)
    }

    /// Statically type-checks an inline KikkoScript snippet against this host's
    /// registered global types and strict-effect policy without executing it.
    pub fn check_str(&self, code: &str) -> Result<crate::common::InferredType, HostError> {
        self.check_source(Source::source(code))
    }

    /// Compiles a single [`Source`] according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_source(&self, source: Arc<Source>) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_bytecode(source)?.lambda))
    }

    /// Compiles a multi-file [`Module`] tree into immutable, shareable
    /// [`HostBytecode`] according to this host's prelude, type-checking, and
    /// registered global bindings.
    pub fn compile_module_bytecode(&self, module: &Module) -> Result<HostBytecode, HostError> {
        self.compile_module_bytecode_inner(module, None)
    }

    /// Like [`Host::compile_module_bytecode`], reusing an incremental
    /// [`ModuleCache`](crate::ModuleCache) across multi-binary or workspace
    /// compilations.
    pub fn compile_module_bytecode_with_cache(
        &self,
        module: &Module,
        cache: &mut crate::ModuleCache,
    ) -> Result<HostBytecode, HostError> {
        self.compile_module_bytecode_inner(module, Some(cache))
    }

    fn compile_module_bytecode_inner(
        &self,
        module: &Module,
        cache: Option<&mut crate::ModuleCache>,
    ) -> Result<HostBytecode, HostError> {
        self.validate_global_names()?;
        let names = self.global_names();
        let (lambda, inferred) = compile_module_with_full_options(
            module,
            self.compile.use_prelude,
            self.compile.allow_macros,
            self.compile.typecheck,
            &names,
            &self.global_tys,
            &self.effect_sigs,
            cache,
        )?;
        if let Some(inferred) = inferred {
            self.verify_strict_effects(&inferred, module.source())?;
        }
        Ok(HostBytecode {
            lambda,
            expected_globals: names,
        })
    }

    /// Compiles a multi-file [`Module`] tree according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_module(&self, module: &Module) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_module_bytecode(module)?.lambda))
    }

    /// Executes pre-compiled immutable [`HostBytecode`] directly inside a fresh
    /// sandboxed [`Fiber`], verifying the host's registered global bindings
    /// match the globals the bytecode was compiled against.
    pub fn run_bytecode(&mut self, bytecode: HostBytecode) -> Result<Data, HostError> {
        let actual = self.global_names();
        if bytecode.expected_globals != actual {
            return Err(HostError::global_mismatch(
                bytecode.expected_globals,
                actual,
            ));
        }
        if !self.compile.use_prelude && bytecode.lambda.contains_builtin_std_effect() {
            return Err(HostError::Runtime(Trace::error(
                "Security",
                "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                vec![],
            )));
        }
        self.run_closure(Closure::wrap(bytecode.lambda))
    }

    /// Executes a pre-compiled [`Closure`] inside a fresh [`Fiber`] configured
    /// with this host's guardrails and registered handlers.
    pub fn run_closure(&mut self, closure: Closure) -> Result<Data, HostError> {
        let fiber = self.build_fiber(closure, true)?;
        self.run_fiber_inner(fiber, None)
    }

    /// Executes a pre-compiled [`Closure`] while recording every yielded
    /// effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`] for deterministic offline replay.
    pub fn run_closure_recorded(
        &mut self,
        closure: Closure,
    ) -> Result<(Data, EffectTrace), HostError> {
        let mut trace = EffectTrace::default();
        let fiber = self.build_fiber(closure, true)?;
        let val = self.run_fiber_inner(fiber, Some(&mut trace))?;
        Ok((val, trace))
    }

    /// Invokes a KikkoScript function value (`Closure`, `HostFn`, `Builtin`, or
    /// bare `Label`) previously returned by a script with `arg`, reusing
    /// all host effects, condition hooks, and sandbox guardrails without
    /// recompiling the script.
    pub fn call_fn(&mut self, func: &Data, arg: Data) -> Result<Data, HostError> {
        match func {
            Data::Closure(c) => {
                if let Err(err) = c
                    .lambda
                    .verify_closure_detailed(c.captures.len(), c.partial_args.len())
                {
                    return Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    )));
                }
                let span = c.lambda.index_span(0);
                let mut fiber = Fiber::init_call((**c).clone(), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Lambda(l) if l.captures.is_empty() => {
                if let Err(err) = l.verify_callable_detailed(0) {
                    return Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        err.message(),
                        vec![],
                    )));
                }
                let span = l.index_span(0);
                let mut fiber = Fiber::init_call(Closure::wrap(Arc::clone(l)), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Builtin(_)
            | Data::PartialBuiltin(_)
            | Data::Keyword(_)
            | Data::Set(_)
            | Data::HostFn(_) => {
                let span = Span::point(&Source::source("<host>"), 0);
                let mut fiber = Fiber::init_call_value(func.clone(), arg, span)
                    .with_max_frames(self.sandbox.max_frames);
                if let Some(budget) = self.sandbox.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.sandbox.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                if let Some(ref tags) = self.ii_tags {
                    fiber = fiber.with_ii_tags(Arc::clone(tags));
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {
                if self.sandbox.step_budget == Some(0) {
                    return Err(HostError::Runtime(Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget",
                        vec![],
                    )));
                }
                if let Some(limit) = self.sandbox.memory_budget {
                    let cost = core::mem::size_of::<(String, Data)>().saturating_add(lbl.0.len());
                    if cost > limit {
                        return Err(HostError::Runtime(Trace::error(
                            "Resource",
                            "Memory budget exceeded constructing label",
                            vec![],
                        )));
                    }
                }
                Ok(Data::label(lbl.0.clone(), arg))
            }
            other => Err(HostError::type_mismatch(
                "Function (Closure, HostFn, Builtin, or bare Label)",
                other.clone(),
            )),
        }
    }

    /// Typed convenience wrapper over [`Host::call_fn`] that serializes `arg`
    /// and deserializes the return value into `R: Inject`.
    pub fn call_fn_as<A: Inject, R: Inject>(
        &mut self,
        func: &Data,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_fn(func, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it with `arg`.
    pub fn call_method(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<Data, HostError> {
        let func = match exports {
            Data::Record(rec) => rec.get(method_name).cloned().ok_or_else(|| {
                HostError::Runtime(Trace::error(
                    "Field",
                    &format!("Exported record has no function `{}`", method_name),
                    vec![],
                ))
            })?,
            other => {
                return Err(HostError::type_mismatch(
                    "Record (module exports)",
                    other.clone(),
                ))
            }
        };
        self.call_fn(&func, arg)
    }

    /// Typed convenience wrapper over [`Host::call_method`].
    pub fn call_method_as<A: Inject, R: Inject>(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_method(exports, method_name, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }


    #[inline(never)]
    fn dispatch_sync_effect(
        &mut self,
        effect: &mut RaisedEffect,
        auto_resume_warnings: bool,
    ) -> Option<Result<ResumeSignal, String>> {
        if effect.is_warning() {
            if let Some(handler) = self.handlers.warning.as_mut() {
                Some(handler(effect))
            } else if auto_resume_warnings {
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        } else if effect.is_condition() {
            for handler in self.handlers.conditions.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        } else {
            if let Some(handler) = self.handlers.named.get_mut(effect.name()) {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            #[cfg(feature = "std")]
            if let Some(res) = self.dispatch_builtin_stream_and_term(effect) {
                return Some(res);
            }
            for handler in self.handlers.fallback.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        }
    }

    #[inline(never)]
    fn run_fiber_inner(
        &mut self,
        mut fiber: Fiber,
        mut record: Option<&mut EffectTrace>,
    ) -> Result<Data, HostError> {
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    let meta = if let Some(trace) = record.as_deref_mut() {
                        let frozen_payload = match effect.data() {
                            Some(d) => match freeze_replay_data(d, &mut trace.frozen_upvalues) {
                                Ok(v) => v,
                                Err(msg) => {
                                    let spans = vec![fiber
                                        .closure
                                        .lambda
                                        .index_span(fiber.ip.saturating_sub(1))];
                                    let t = Trace::error("Resource", &msg, spans);
                                    step = fiber.abort_with_defers(t)?;
                                    continue;
                                }
                            },
                            None => Data::Unit,
                        };
                        Some((
                            effect.name().to_string(),
                            effect.is_condition(),
                            effect.is_warning(),
                            frozen_payload,
                        ))
                    } else {
                        None
                    };

                    #[cfg(feature = "std")]
                    let is_par_map = effect.id() == crate::common::effect::PAR_MAP_EFFECT_ID;
                    #[cfg(feature = "std")]
                    if is_par_map {
                        let mut p = self
                            .par_policy
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        p.active_step_budget = Some(fiber.remaining_step_budget());
                        p.active_memory_budget = Some(fiber.remaining_memory_budget());
                        p.consumed_steps = 0;
                        p.consumed_bytes = 0;
                        p.failure_kind = None;
                    }

                    let outcome = self.dispatch_sync_effect(&mut effect, true);

                    #[cfg(feature = "std")]
                    let par_failure_kind: Option<&'static str> = if is_par_map {
                        let (used_steps, used_bytes, kind) = {
                            let mut p = self
                                .par_policy
                                .lock()
                                .unwrap_or_else(|e| e.into_inner());
                            p.active_step_budget = None;
                            p.active_memory_budget = None;
                            let s = core::mem::take(&mut p.consumed_steps);
                            let b = core::mem::take(&mut p.consumed_bytes);
                            let k = p.failure_kind.take();
                            (s, b, k)
                        };
                        fiber.debit_parent_budgets(used_steps, used_bytes);
                        kind
                    } else {
                        None
                    };
                    #[cfg(not(feature = "std"))]
                    let par_failure_kind: Option<&'static str> = None;

                    if outcome.is_none()
                        && self.caps.exit
                        && effect.id() == crate::common::effect::EXIT_EFFECT_ID
                    {
                        if let Some(Exit(raw_code)) =
                            effect.matches_builtin::<Exit>(crate::common::effect::EXIT_EFFECT_ID)
                        {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                spans,
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }

                    if let (
                        Some(trace),
                        Some((name, is_condition, is_warning, payload)),
                        Some(Ok(sig)),
                    ) = (record.as_deref_mut(), meta, outcome.as_ref())
                    {
                        let frozen_response =
                            match freeze_replay_signal(sig, &mut trace.frozen_upvalues) {
                                Ok(r) => r,
                                Err(msg) => {
                                    let spans = vec![fiber
                                        .closure
                                        .lambda
                                        .index_span(fiber.ip.saturating_sub(1))];
                                    let t = Trace::error("Resource", &msg, spans);
                                    step = fiber.abort_with_defers(t)?;
                                    continue;
                                }
                            };
                        trace.events.push(EffectEvent {
                            name,
                            is_condition,
                            is_warning,
                            payload,
                            response: frozen_response,
                        });
                    }

                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let trace = Trace::error(kind, &msg, spans);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let spans = vec![fiber
                                    .closure
                                    .lambda
                                    .index_span(fiber.ip.saturating_sub(1))];
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let trace = Trace::error(kind, &effect.format_unhandled(), spans);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Runtime-agnostic async driver: steps a pre-compiled [`Closure`] using
    /// synchronous handlers first and delegating any remaining effects to
    /// `async_handler` (`std::future::Future`, works on Tokio, async-std, smol,
    /// or any custom executor with zero runtime crate dependencies).
    pub async fn run_closure_async<F, Fut>(
        &mut self,
        closure: Closure,
        mut async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let mut fiber = self.build_fiber(closure, true)?;
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    #[cfg(feature = "std")]
                    let is_par_map = effect.id() == crate::common::effect::PAR_MAP_EFFECT_ID;
                    #[cfg(feature = "std")]
                    if is_par_map {
                        let mut p = self
                            .par_policy
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        p.active_step_budget = Some(fiber.remaining_step_budget());
                        p.active_memory_budget = Some(fiber.remaining_memory_budget());
                        p.consumed_steps = 0;
                        p.consumed_bytes = 0;
                        p.failure_kind = None;
                    }

                    let sync_outcome = self.dispatch_sync_effect(&mut effect, false);

                    #[cfg(feature = "std")]
                    let par_failure_kind: Option<&'static str> = if is_par_map {
                        let (used_steps, used_bytes, kind) = {
                            let mut p = self
                                .par_policy
                                .lock()
                                .unwrap_or_else(|e| e.into_inner());
                            p.active_step_budget = None;
                            p.active_memory_budget = None;
                            let s = core::mem::take(&mut p.consumed_steps);
                            let b = core::mem::take(&mut p.consumed_bytes);
                            let k = p.failure_kind.take();
                            (s, b, k)
                        };
                        fiber.debit_parent_budgets(used_steps, used_bytes);
                        kind
                    } else {
                        None
                    };
                    #[cfg(not(feature = "std"))]
                    let par_failure_kind: Option<&'static str> = None;

                    let outcome = match sync_outcome {
                        Some(res) => Some(res),
                        None => async_handler(effect.clone()).await,
                    };
                    if outcome.is_none()
                        && self.caps.exit
                        && effect.id() == crate::common::effect::EXIT_EFFECT_ID
                    {
                        if let Some(Exit(raw_code)) =
                            effect.matches_builtin::<Exit>(crate::common::effect::EXIT_EFFECT_ID)
                        {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                vec![span],
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }
                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(kind, &msg, vec![span]);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let span =
                                    fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                                let trace =
                                    Trace::error(kind, &effect.format_unhandled(), vec![span]);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Compiles and asynchronously evaluates a [`Source`] on any Rust async
    /// runtime.
    pub async fn eval_source_async<F, Fut>(
        &mut self,
        source: Arc<Source>,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let closure = self.compile_source(source)?;
        self.run_closure_async(closure, async_handler).await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet.
    pub async fn eval_str_async<F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        self.eval_source_async(Source::source(code), async_handler)
            .await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet,
    /// deserializing its result into `T: Inject`.
    pub async fn eval_str_async_as<T, F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<T, HostError>
    where
        T: Inject,
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let data = self.eval_str_async(code, async_handler).await?;
        deserialize_as::<T>(data)
    }


    /// Compiles and executes a [`Source`], returning raw KikkoScript [`Data`].
    pub fn eval_source(&mut self, source: Arc<Source>) -> Result<Data, HostError> {
        let closure = self.compile_source(source)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a [`Source`], deserializing the return value into
    /// a typed Rust value `T: Inject`.
    pub fn eval_source_as<T: Inject>(&mut self, source: Arc<Source>) -> Result<T, HostError> {
        let data = self.eval_source(source)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an inline KikkoScript snippet.
    pub fn eval_str(&mut self, code: &str) -> Result<Data, HostError> {
        self.eval_source(Source::source(code))
    }

    /// Compiles and executes an inline KikkoScript snippet, deserializing its
    /// return value into `T: Inject`.
    pub fn eval_str_as<T: Inject>(&mut self, code: &str) -> Result<T, HostError> {
        let data = self.eval_str(code)?;
        deserialize_as::<T>(data)
    }

    /// Loads, compiles, and executes a single `.kk` file from disk.
    #[cfg(feature = "std")]
    pub fn eval_file(&mut self, path: impl AsRef<Path>) -> Result<Data, HostError> {
        let source = Source::path(path.as_ref())?;
        self.eval_source(source)
    }

    /// Loads, compiles, and executes a single `.kk` file, deserializing its
    /// return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_file_as<T: Inject>(&mut self, path: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_file(path)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an in-memory or disk-loaded multi-file [`Module`].
    pub fn eval_module(&mut self, module: &Module) -> Result<Data, HostError> {
        let closure = self.compile_module(module)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a multi-file [`Module`], deserializing its return
    /// value into `T: Inject`.
    pub fn eval_module_as<T: Inject>(&mut self, module: &Module) -> Result<T, HostError> {
        let data = self.eval_module(module)?;
        deserialize_as::<T>(data)
    }

    /// Loads a `.kk` module directory (`main.kk` + sibling `.kk` files),
    /// compiles it, and executes it under this host's sandbox.
    #[cfg(feature = "std")]
    pub fn eval_module_dir(&mut self, dir: impl AsRef<Path>) -> Result<Data, HostError> {
        let module = Module::new_from_dir(dir.as_ref())
            .map_err(|msg| HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, msg)))?;
        self.eval_module(&module)
    }

    /// Loads, compiles, and executes a `.kk` module directory, deserializing
    /// its return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_module_dir_as<T: Inject>(&mut self, dir: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_module_dir(dir)?;
        deserialize_as::<T>(data)
    }
}
