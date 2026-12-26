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

#[cfg(feature = "std")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum TermSuspendKind {
    ExecInteractive,
    ReadPassword,
}

#[cfg(feature = "std")]
fn classify_term_suspend_effect(effect: &RaisedEffect) -> Option<TermSuspendKind> {
    use crate::common::effect as eff_ids;
    use crate::common::EffectType as _;

    if effect.id() == eff_ids::EXEC_INTERACTIVE_EFFECT_ID
        && effect.name() == crate::kernel::ExecInteractive::NAME
    {
        Some(TermSuspendKind::ExecInteractive)
    } else if effect.id() == eff_ids::READ_PASSWORD_EFFECT_ID
        && effect.name() == crate::kernel::ReadPassword::NAME
    {
        Some(TermSuspendKind::ReadPassword)
    } else {
        None
    }
}

#[cfg(feature = "std")]
fn term_suspend_denied_signal(
    kind: TermSuspendKind,
    err: &crate::host_term::TermError,
) -> ResumeSignal {
    match kind {
        TermSuspendKind::ExecInteractive => ResumeSignal::Value(Data::label(
            "Err",
            Data::label(
                "Proc-Denied",
                Data::string(format!(
                    "cannot run Exec-Interactive while terminal is active: {}",
                    err
                )),
            ),
        )),
        TermSuspendKind::ReadPassword => ResumeSignal::Value(Data::label(
            "Err",
            Data::string(format!(
                "cannot run Read-Password while terminal is active: {}",
                err
            )),
        )),
    }
}

#[cfg(feature = "std")]
struct ResumeTermOnDrop<'d, 't> {
    driver: Option<&'d mut (dyn crate::host_term::TermDriver + 't)>,
}

#[cfg(feature = "std")]
impl Drop for ResumeTermOnDrop<'_, '_> {
    fn drop(&mut self) {
        if let Some(driver) = self.driver.take() {
            let _ = driver.resume();
        }
    }
}

#[cfg(feature = "std")]
struct ResetHashBudgetOnDrop<'a> {
    state: &'a super::HashBudgetState,
    restore: usize,
}

#[cfg(feature = "std")]
impl Drop for ResetHashBudgetOnDrop<'_> {
    fn drop(&mut self) {
        self.state
            .active_budget_bytes
            .store(self.restore, std::sync::atomic::Ordering::Release);
    }
}

fn data_contains_builtin_std_effect(root: &Data) -> bool {
    use alloc::collections::BTreeSet;
    use crate::common::{
        effect::{CONDITION_EFFECT_ID, WARNING_EFFECT_ID},
        sync::lock_unpoisoned,
        Upvalue,
    };

    const MAX_SCAN_NODES: usize = 1_000_000;
    let mut stack: Vec<Data> = vec![root.clone()];
    let mut visited: BTreeSet<(u8, usize, usize)> = BTreeSet::new();
    let mut seen_lambdas: BTreeSet<usize> = BTreeSet::new();
    let mut seen_upvalues: BTreeSet<u64> = BTreeSet::new();
    let mut seen_rec_groups: BTreeSet<u64> = BTreeSet::new();
    let mut scanned = 0usize;

    while let Some(d) = stack.pop() {
        if let Some(id) = d.value_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        scanned += 1;
        if scanned > MAX_SCAN_NODES {
            return true;
        }
        match d {
            Data::Effect(eff) => {
                let id = eff.0;
                if id.raw() < 100 && id != CONDITION_EFFECT_ID && id != WARNING_EFFECT_ID {
                    return true;
                }
            }
            Data::Lambda(inner) => {
                if seen_lambdas.insert(Arc::as_ptr(&inner) as usize)
                    && inner.contains_builtin_std_effect()
                {
                    return true;
                }
            }
            Data::Closure(c) => {
                if seen_lambdas.insert(Arc::as_ptr(&c.lambda) as usize)
                    && c.lambda.contains_builtin_std_effect()
                {
                    return true;
                }
                for pa in &c.partial_args {
                    stack.push(pa.clone());
                }
                for uv in &c.captures {
                    match uv {
                        Upvalue::Strong(cell) => {
                            if seen_upvalues.insert(cell.id()) {
                                if let Some(val) = uv.load() {
                                    stack.push(val);
                                }
                            }
                        }
                        Upvalue::WeakGroup {
                            group, group_id, ..
                        } => {
                            if seen_rec_groups.insert(*group_id) {
                                if let Some(strong) = group.upgrade() {
                                    let slots = lock_unpoisoned(&strong.slots).clone();
                                    for item in slots.into_iter().flatten() {
                                        stack.push(item);
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    if seen_rec_groups.insert(grp.id()) {
                        let slots = lock_unpoisoned(&grp.slots).clone();
                        for item in slots.into_iter().flatten() {
                            stack.push(item);
                        }
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    stack.push(x.clone());
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    stack.push(x.clone());
                }
            }
            Data::Record(rec) => {
                for (_, v) in rec.iter() {
                    stack.push(v.clone());
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    stack.push(k.clone());
                    stack.push(v.clone());
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    stack.push(x.clone());
                }
            }
            Data::Label(lbl) => stack.push(lbl.1.clone()),
            Data::PartialBuiltin(pb) => {
                for a in pb.args() {
                    stack.push(a.clone());
                }
            }
            _ => {}
        }
    }
    false
}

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
        self.build_fiber_inner(closure, pass_globals, false)
    }

    pub(super) fn build_fiber_inner(
        &self,
        closure: Closure,
        pass_globals: bool,
        preverified_root: bool,
    ) -> Result<Fiber, HostError> {
        if !preverified_root {
            if let Err(err) = closure.lambda.verify_detailed() {
                return Err(HostError::Runtime(Trace::error(
                    "Bytecode",
                    err.message(),
                    vec![],
                )));
            }
            if !self.compile.use_prelude
                && (closure.lambda.contains_builtin_std_effect()
                    || ((!closure.captures.is_empty()
                        || !closure.partial_args.is_empty()
                        || !closure.rec_groups.is_empty())
                        && data_contains_builtin_std_effect(&Data::Closure(Box::new(
                            closure.clone(),
                        )))))
            {
                return Err(HostError::Runtime(Trace::error(
                    "Security",
                    "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                    vec![],
                )));
            }
        }
        let mut remaining_steps = self.sandbox.step_budget;
        let mut remaining_mem = self.sandbox.memory_budget;
        let mut fiber = if pass_globals {
            if let Some(arg) = self.globals_arg() {
                if !self.compile.use_prelude && data_contains_builtin_std_effect(&arg) {
                    return Err(HostError::Runtime(Trace::error(
                        "Security",
                        "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                        vec![],
                    )));
                }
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
                boot = boot.with_grammar_cache(Arc::clone(&self.grammar_cache));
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
        fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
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
        Ok(HostBytecode::from_verified(lambda, names))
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
        Ok(HostBytecode::from_verified(lambda, names))
    }

    /// Compiles a multi-file [`Module`] tree according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_module(&self, module: &Module) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_module_bytecode(module)?.lambda))
    }

    pub(super) fn validate_bytecode(&self, bytecode: HostBytecode) -> Result<Closure, HostError> {
        let actual = self.global_names();
        if bytecode.expected_globals != actual {
            return Err(HostError::global_mismatch(
                bytecode.expected_globals,
                actual,
            ));
        }
        if !self.compile.use_prelude && bytecode.has_builtin_std_effect {
            return Err(HostError::Runtime(Trace::error(
                "Security",
                "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                vec![],
            )));
        }
        Ok(Closure::wrap(bytecode.lambda))
    }

    /// Executes pre-compiled immutable [`HostBytecode`] directly inside a fresh
    /// sandboxed [`Fiber`], verifying the host's registered global bindings
    /// match the globals the bytecode was compiled against.
    pub fn run_bytecode(&mut self, bytecode: HostBytecode) -> Result<Data, HostError> {
        let closure = self.validate_bytecode(bytecode)?;
        let fiber = self.build_fiber_inner(closure, true, true)?;
        self.run_fiber_inner(fiber, None)
    }

    /// Executes pre-compiled immutable [`HostBytecode`] while recording every
    /// yielded effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`], enforcing the same global-binding fingerprint and
    /// prelude security checks as [`Host::run_bytecode`].
    pub fn run_bytecode_recorded(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<(Data, EffectTrace), HostError> {
        let closure = self.validate_bytecode(bytecode)?;
        let mut trace = EffectTrace::default();
        let fiber = self.build_fiber_inner(closure, true, true)?;
        let val = self.run_fiber_inner(fiber, Some(&mut trace))?;
        Ok((val, trace))
    }

    /// Typed convenience wrapper over [`Host::run_bytecode_recorded`] that
    /// deserializes the result into `T: Inject`.
    pub fn run_bytecode_recorded_as<T: Inject>(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<(T, EffectTrace), HostError> {
        let (data, trace) = self.run_bytecode_recorded(bytecode)?;
        Ok((deserialize_as::<T>(data)?, trace))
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

    pub(super) fn build_call_fiber(
        &self,
        func: &Data,
        arg: Data,
    ) -> Result<Result<Fiber, Data>, HostError> {
        if !self.compile.use_prelude
            && (data_contains_builtin_std_effect(func) || data_contains_builtin_std_effect(&arg))
        {
            return Err(HostError::Runtime(Trace::error(
                "Security",
                "Bytecode containing reserved built-in std.* EffectIds cannot run when prelude is disabled",
                vec![],
            )));
        }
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
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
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
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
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
                fiber = fiber.with_grammar_cache(Arc::clone(&self.grammar_cache));
                Ok(Ok(fiber))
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
                Ok(Err(Data::label(lbl.0.clone(), arg)))
            }
            other => Err(HostError::type_mismatch(
                "Function (Closure, HostFn, Builtin, or bare Label)",
                other.clone(),
            )),
        }
    }

    pub(super) fn lookup_method(exports: &Data, method_name: &str) -> Result<Data, HostError> {
        match exports {
            Data::Record(rec) => rec.get(method_name).cloned().ok_or_else(|| {
                HostError::Runtime(Trace::error(
                    "Field",
                    &format!("Exported record has no function `{}`", method_name),
                    vec![],
                ))
            }),
            other => Err(HostError::type_mismatch(
                "Record (module exports)",
                other.clone(),
            )),
        }
    }

    /// Invokes a KikkoScript function value (`Closure`, `HostFn`, `Builtin`, or
    /// bare `Label`) previously returned by a script with `arg`, reusing
    /// all host effects, condition hooks, and sandbox guardrails without
    /// recompiling the script.
    pub fn call_fn(&mut self, func: &Data, arg: Data) -> Result<Data, HostError> {
        match self.build_call_fiber(func, arg)? {
            Ok(fiber) => self.run_fiber_inner(fiber, None),
            Err(immediate) => Ok(immediate),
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

    /// Invokes a KikkoScript function value while recording every yielded
    /// effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`] for deterministic offline replay via [`Host::replay_call_fn`].
    ///
    /// Note: if `func` captures mutable `mut` state that changes during live
    /// execution, replay against a pre-call module snapshot or fresh instance so
    /// replay starts from the same initial state.
    pub fn call_fn_recorded(
        &mut self,
        func: &Data,
        arg: Data,
    ) -> Result<(Data, EffectTrace), HostError> {
        let mut trace = EffectTrace::default();
        let val = match self.build_call_fiber(func, arg)? {
            Ok(fiber) => self.run_fiber_inner(fiber, Some(&mut trace))?,
            Err(immediate) => immediate,
        };
        Ok((val, trace))
    }

    /// Typed convenience wrapper over [`Host::call_fn_recorded`].
    pub fn call_fn_recorded_as<A: Inject, R: Inject>(
        &mut self,
        func: &Data,
        arg: A,
    ) -> Result<(R, EffectTrace), HostError> {
        let (data, trace) = self.call_fn_recorded(func, A::serialize(arg))?;
        Ok((deserialize_as::<R>(data)?, trace))
    }

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it with `arg`.
    pub fn call_method(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<Data, HostError> {
        let func = Self::lookup_method(exports, method_name)?;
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

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it while recording an [`EffectTrace`].
    pub fn call_method_recorded(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<(Data, EffectTrace), HostError> {
        let func = Self::lookup_method(exports, method_name)?;
        self.call_fn_recorded(&func, arg)
    }

    /// Typed convenience wrapper over [`Host::call_method_recorded`].
    pub fn call_method_recorded_as<A: Inject, R: Inject>(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: A,
    ) -> Result<(R, EffectTrace), HostError> {
        let (data, trace) = self.call_method_recorded(exports, method_name, A::serialize(arg))?;
        Ok((deserialize_as::<R>(data)?, trace))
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
            #[cfg(feature = "std")]
            if let Some(kind) = classify_term_suspend_effect(effect) {
                if !(kind == TermSuspendKind::ExecInteractive && self.caps.forbid_exec_interactive)
                    && (self.handlers.named.contains_key(effect.name())
                        || !self.handlers.fallback.is_empty())
                {
                    if let Some(driver) = self
                        .streams
                        .as_mut()
                        .and_then(|s| s.term_driver.as_mut())
                        .filter(|d| d.is_active())
                    {
                        if let Err(err) = driver.suspend() {
                            let _ = driver.resume();
                            return Some(Ok(term_suspend_denied_signal(kind, &err)));
                        }
                        let mut guard = ResumeTermOnDrop {
                            driver: Some(driver.as_mut()),
                        };
                        let mut res = self
                            .handlers
                            .named
                            .get_mut(effect.name())
                            .and_then(|handler| handler(effect));
                        if res.is_none() {
                            for handler in self.handlers.fallback.iter_mut() {
                                if let Some(fallback_res) = handler(effect) {
                                    res = Some(fallback_res);
                                    break;
                                }
                            }
                        }
                        let resume_res = guard.driver.take().unwrap().resume();
                        drop(guard);
                        if let Err(resume_err) = resume_res {
                            return Some(match res {
                                Some(Err(handler_err)) => Err(format!(
                                    "{}; also failed to resume terminal after {}: {}",
                                    handler_err,
                                    effect.name(),
                                    resume_err
                                )),
                                _ => Err(format!(
                                    "Failed to resume terminal after {}: {}",
                                    effect.name(),
                                    resume_err
                                )),
                            });
                        }
                        return res;
                    }
                }
            }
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
    fn dispatch_sync_effect_with_budgets(
        &mut self,
        fiber: &mut Fiber,
        effect: &mut RaisedEffect,
        auto_resume_warnings: bool,
    ) -> (Option<Result<ResumeSignal, String>>, Option<&'static str>) {
        #[cfg(not(feature = "std"))]
        let _ = fiber;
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

        #[cfg(feature = "std")]
        let is_dir_sha256 = effect.id() == crate::common::effect::DIR_SHA256_HEX_EFFECT_ID;
        #[cfg(feature = "std")]
        let hash_budget_arc = if is_dir_sha256 {
            Some(Arc::clone(&self.hash_budget))
        } else {
            None
        };
        #[cfg(feature = "std")]
        let hash_budget_guard = if let Some(ref hb) = hash_budget_arc {
            hb.last_bytes
                .store(0, std::sync::atomic::Ordering::Release);
            fiber.remaining_step_budget().map(|rem_steps| {
                let cap = rem_steps.saturating_mul(4096);
                let prev = hb
                    .active_budget_bytes
                    .swap(cap, std::sync::atomic::Ordering::AcqRel);
                ResetHashBudgetOnDrop {
                    state: hb,
                    restore: prev,
                }
            })
        } else {
            None
        };

        let outcome = self.dispatch_sync_effect(effect, auto_resume_warnings);

        #[cfg(feature = "std")]
        drop(hash_budget_guard);

        #[cfg(feature = "std")]
        if let Some(ref hb) = hash_budget_arc {
            let hashed = hb
                .last_bytes
                .swap(0, std::sync::atomic::Ordering::AcqRel);
            if hashed > 0 {
                let steps = usize::try_from(hashed.div_ceil(4096))
                    .unwrap_or(usize::MAX)
                    .max(1);
                fiber.debit_parent_budgets(steps, 0);
            }
        }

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

        (outcome, par_failure_kind)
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

                    let (outcome, par_failure_kind) =
                        self.dispatch_sync_effect_with_budgets(&mut fiber, &mut effect, true);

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
                    let (sync_outcome, par_failure_kind) =
                        self.dispatch_sync_effect_with_budgets(&mut fiber, &mut effect, false);

                    let outcome = match sync_outcome {
                        Some(res) => Some(res),
                        None => {
                            #[cfg(feature = "std")]
                            if let Some(kind) = classify_term_suspend_effect(&effect) {
                                if !(kind == TermSuspendKind::ExecInteractive
                                    && self.caps.forbid_exec_interactive)
                                {
                                    if let Some(driver) = self
                                        .streams
                                        .as_mut()
                                        .and_then(|s| s.term_driver.as_mut())
                                        .filter(|d| d.is_active())
                                    {
                                        if let Err(err) = driver.suspend() {
                                            let _ = driver.resume();
                                            Some(Ok(term_suspend_denied_signal(kind, &err)))
                                        } else {
                                            let mut guard = ResumeTermOnDrop {
                                                driver: Some(driver.as_mut()),
                                            };
                                            let res = async_handler(effect.clone()).await;
                                            let resume_res = guard.driver.take().unwrap().resume();
                                            drop(guard);
                                            if let Err(resume_err) = resume_res {
                                                Some(match res {
                                                    Some(Err(handler_err)) => Err(format!(
                                                        "{}; also failed to resume terminal after {}: {}",
                                                        handler_err,
                                                        effect.name(),
                                                        resume_err
                                                    )),
                                                    _ => Err(format!(
                                                        "Failed to resume terminal after {}: {}",
                                                        effect.name(),
                                                        resume_err
                                                    )),
                                                })
                                            } else {
                                                res
                                            }
                                        }
                                    } else {
                                        async_handler(effect.clone()).await
                                    }
                                } else {
                                    async_handler(effect.clone()).await
                                }
                            } else {
                                async_handler(effect.clone()).await
                            }
                            #[cfg(not(feature = "std"))]
                            {
                                async_handler(effect.clone()).await
                            }
                        }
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

    /// Extracts and compiles a [`CompiledGrammar`](crate::CompiledGrammar) from
    /// an evaluated KikkoScript grammar [`Data::Record`] (e.g., returned by a
    /// `grammar Name do ... end` definition or `.kkb` grammar module).
    pub fn extract_grammar(val: &Data) -> Result<crate::common::CompiledGrammar, HostError> {
        crate::common::CompiledGrammar::from_data(val).map_err(|err| match err {
            crate::common::RegexRuntimeError::InvalidGrammar(_) => {
                HostError::type_mismatch("Grammar", val.clone())
            }
            other => HostError::Runtime(Trace::error("Grammar", &other.to_string(), vec![])),
        })
    }

    /// Compiles and evaluates an inline `.kk` grammar source snippet under this
    /// host's sandbox, returning a pre-indexed, `Send + Sync` [`CompiledGrammar`](crate::CompiledGrammar)
    /// ready for zero-VM direct highlighting or parsing.
    pub fn eval_grammar_str(
        &mut self,
        code: &str,
    ) -> Result<crate::common::CompiledGrammar, HostError> {
        let data = self.eval_str(code)?;
        Self::extract_grammar(&data)
    }

    /// Runs precompiled `.kkb` v2 [`HostBytecode`] (for example loaded via
    /// [`HostBytecode::from_bytes_untrusted`]) and compiles the returned grammar
    /// record into a pre-indexed [`CompiledGrammar`](crate::CompiledGrammar).
    pub fn eval_grammar_bytecode(
        &mut self,
        bytecode: HostBytecode,
    ) -> Result<crate::common::CompiledGrammar, HostError> {
        let data = self.run_bytecode(bytecode)?;
        Self::extract_grammar(&data)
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

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::host_term::{MockTermDriver, TermDriver, TermError, TermEvent};
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Mutex,
    };

    struct SharedMockDriver {
        inner: Arc<Mutex<MockTermDriver>>,
    }

    impl TermDriver for SharedMockDriver {
        fn enter_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_raw()
        }
        fn exit_raw(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_raw()
        }
        fn enter_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().enter_alt()
        }
        fn exit_alt(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().exit_alt()
        }
        fn hide_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().hide_cursor()
        }
        fn show_cursor(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().show_cursor()
        }
        fn size(&mut self) -> Result<(i64, i64), TermError> {
            self.inner.lock().unwrap().size()
        }
        fn write(&mut self, data: &str) -> Result<(), TermError> {
            self.inner.lock().unwrap().write(data)
        }
        fn read_event(&mut self, timeout_ms: i64) -> Result<TermEvent, TermError> {
            self.inner.lock().unwrap().read_event(timeout_ms)
        }
        fn is_raw(&self) -> bool {
            self.inner.lock().unwrap().is_raw()
        }
        fn is_active(&self) -> bool {
            self.inner.lock().unwrap().is_active()
        }
        fn suspend(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().suspend()
        }
        fn resume(&mut self) -> Result<(), TermError> {
            self.inner.lock().unwrap().resume()
        }
    }

    #[test]
    fn wave12d_fallback_effect_handler_suspends_and_resumes_active_term_driver() {
        let shared = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mock_in_fb = Arc::clone(&shared);
        let saw_inactive_in_fb = Arc::new(AtomicBool::new(false));
        let saw_flag = Arc::clone(&saw_inactive_in_fb);

        // Case 1: Only a fallback handler is registered (no named handler for Read-Password).
        let mut host = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared),
        }));
        host.handlers.fallback.push(Box::new(move |eff| {
            if eff.name() == "Read-Password" {
                let active_now = mock_in_fb.lock().unwrap().is_active();
                saw_flag.store(!active_now, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::label(
                    "Ok",
                    Data::label("Some", Data::string("fallback-secret")),
                ))))
            } else {
                None
            }
        }));

        let pw: Option<String> = host
            .eval_str_as(
                r#"
use std.term.{ term-size }
use std.io.{ read-password }
_ = term-size ()
_ = Term-Enter-Raw ()
_ = Term-Enter-Alt ()
_ = Term-Hide-Cursor ()
match read-password "PW: " do
    | Ok opt -> opt
    | Err _ -> None
end
"#,
            )
            .expect("fallback handler must handle Read-Password with active TermDriver");
        assert_eq!(pw, Some("fallback-secret".to_string()));
        assert!(
            saw_inactive_in_fb.load(Ordering::SeqCst),
            "TermDriver must be suspended while fallback handler runs"
        );
        {
            let m = shared.lock().unwrap();
            assert_eq!(m.suspend_count(), 1);
            assert_eq!(m.resume_count(), 1);
            assert!(m.raw_mode && m.alt_screen && m.cursor_hidden);
        }

        // Case 2: Named handler returns None and falls through to fallback handler
        // while staying inside the same ResumeTermOnDrop guard (still suspended).
        let shared2 = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mock_in_fb2 = Arc::clone(&shared2);
        let saw_inactive_fallthrough = Arc::new(AtomicBool::new(false));
        let saw_flag2 = Arc::clone(&saw_inactive_fallthrough);
        let mut host2 = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared2),
        }));
        host2.handlers.named.insert("Read-Password", Box::new(|_| None));
        host2.handlers.fallback.push(Box::new(move |eff| {
            if eff.name() == "Read-Password" {
                let active_now = mock_in_fb2.lock().unwrap().is_active();
                saw_flag2.store(!active_now, Ordering::SeqCst);
                Some(Ok(ResumeSignal::Value(Data::label(
                    "Ok",
                    Data::label("Some", Data::string("fallthrough-secret")),
                ))))
            } else {
                None
            }
        }));

        let pw2: Option<String> = host2
            .eval_str_as(
                r#"
use std.term.{ term-size }
use std.io.{ read-password }
_ = term-size ()
_ = Term-Enter-Raw ()
match read-password "PW2: " do
    | Ok opt -> opt
    | Err _ -> None
end
"#,
            )
            .expect("fallthrough to fallback handler must succeed");
        assert_eq!(pw2, Some("fallthrough-secret".to_string()));
        assert!(
            saw_inactive_fallthrough.load(Ordering::SeqCst),
            "TermDriver must remain suspended when falling through from named to fallback handler"
        );
        {
            let m = shared2.lock().unwrap();
            assert_eq!(m.suspend_count(), 1);
            assert_eq!(m.resume_count(), 1);
            assert!(m.raw_mode);
        }

        // Case 3: Neither named nor fallback handler registered: no spurious suspend/resume.
        let shared3 = Arc::new(Mutex::new(MockTermDriver::new(80, 24, [])));
        let mut host3 = Host::sandbox(1_000_000).with_term_driver(Box::new(SharedMockDriver {
            inner: Arc::clone(&shared3),
        }));
        let err = host3
            .eval_str(
                r#"
use std.term.{ term-size }
use std.io.{ read-password }
_ = term-size ()
_ = Term-Enter-Raw ()
read-password "PW3: "
"#,
            )
            .expect_err("unhandled Read-Password must fail");
        assert!(err.to_string().contains("Unhandled effect"));
        {
            let m = shared3.lock().unwrap();
            assert_eq!(m.suspend_count(), 0);
            assert_eq!(m.resume_count(), 0);
        }
    }

    #[test]
    fn wave12d_forbid_exec_interactive_with_active_non_suspendable_driver_fails_fatally_without_suspend() {
        use std::sync::atomic::AtomicUsize;

        struct NonSuspendableDriver {
            raw: bool,
            suspend_calls: Arc<AtomicUsize>,
        }

        impl TermDriver for NonSuspendableDriver {
            fn enter_raw(&mut self) -> Result<(), TermError> {
                self.raw = true;
                Ok(())
            }
            fn exit_raw(&mut self) -> Result<(), TermError> {
                self.raw = false;
                Ok(())
            }
            fn enter_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn exit_alt(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn hide_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn show_cursor(&mut self) -> Result<(), TermError> {
                Ok(())
            }
            fn size(&mut self) -> Result<(i64, i64), TermError> {
                Ok((80, 24))
            }
            fn write(&mut self, _data: &str) -> Result<(), TermError> {
                Ok(())
            }
            fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
                Ok(TermEvent::Eof)
            }
            fn is_raw(&self) -> bool {
                self.raw
            }
            fn is_active(&self) -> bool {
                self.raw
            }
            fn suspend(&mut self) -> Result<(), TermError> {
                self.suspend_calls.fetch_add(1, Ordering::SeqCst);
                Err(TermError::new("non-suspendable driver"))
            }
        }

        let suspend_calls = Arc::new(AtomicUsize::new(0));
        let mut host = Host::sandbox(1_000_000)
            .with_term_driver(Box::new(NonSuspendableDriver {
                raw: false,
                suspend_calls: Arc::clone(&suspend_calls),
            }))
            .forbid_exec_interactive_with_message("custom-fatal-interactive-ban");

        let err = host
            .eval_str(
                r#"
use std.term.{ term-size }
use std.os.{ exec-interactive, default-interactive-proc }
_ = term-size ()
_ = Term-Enter-Raw ()
exec-interactive (Interactive-Proc-Req { ..default-interactive-proc, argv = ["true"] })
"#,
            )
            .expect_err("forbid_exec_interactive_with_message must fail fatally, not return Proc-Denied");
        assert!(
            err.to_string().contains("custom-fatal-interactive-ban"),
            "expected fatal custom message, got: {}",
            err
        );
        assert_eq!(
            suspend_calls.load(Ordering::SeqCst),
            0,
            "forbidden Exec-Interactive must not invoke driver.suspend()"
        );
    }

    #[test]
    fn wave12d_partial_suspend_failure_rolls_back_via_resume_in_dispatch_sync_effect() {
        use std::sync::atomic::AtomicUsize;

        struct PartialFailState {
            raw: bool,
            alt: bool,
            cursor_hidden: bool,
            partially_torn_down: bool,
            suspend_calls: usize,
            resume_calls: usize,
        }

        struct PartialSuspendFailDriver {
            state: Arc<Mutex<PartialFailState>>,
        }

        impl TermDriver for PartialSuspendFailDriver {
            fn enter_raw(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().raw = true;
                Ok(())
            }
            fn exit_raw(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().raw = false;
                Ok(())
            }
            fn enter_alt(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().alt = true;
                Ok(())
            }
            fn exit_alt(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().alt = false;
                Ok(())
            }
            fn hide_cursor(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().cursor_hidden = true;
                Ok(())
            }
            fn show_cursor(&mut self) -> Result<(), TermError> {
                self.state.lock().unwrap().cursor_hidden = false;
                Ok(())
            }
            fn size(&mut self) -> Result<(i64, i64), TermError> {
                Ok((80, 24))
            }
            fn write(&mut self, _data: &str) -> Result<(), TermError> {
                Ok(())
            }
            fn read_event(&mut self, _timeout_ms: i64) -> Result<TermEvent, TermError> {
                Ok(TermEvent::Eof)
            }
            fn is_raw(&self) -> bool {
                self.state.lock().unwrap().raw
            }
            fn is_active(&self) -> bool {
                let s = self.state.lock().unwrap();
                s.raw || s.alt || s.cursor_hidden
            }
            fn suspend(&mut self) -> Result<(), TermError> {
                let mut s = self.state.lock().unwrap();
                s.suspend_calls += 1;
                // Simulate tearing down cursor and alt-screen before failing on raw exit.
                s.cursor_hidden = false;
                s.alt = false;
                s.partially_torn_down = true;
                Err(TermError::new("partial suspend failure"))
            }
            fn resume(&mut self) -> Result<(), TermError> {
                let mut s = self.state.lock().unwrap();
                s.resume_calls += 1;
                if s.partially_torn_down {
                    s.alt = true;
                    s.cursor_hidden = true;
                    s.partially_torn_down = false;
                }
                Ok(())
            }
        }

        let state = Arc::new(Mutex::new(PartialFailState {
            raw: false,
            alt: false,
            cursor_hidden: false,
            partially_torn_down: false,
            suspend_calls: 0,
            resume_calls: 0,
        }));
        let handler_calls = Arc::new(AtomicUsize::new(0));
        let handler_calls_clone = Arc::clone(&handler_calls);
        let mut host = Host::sandbox(1_000_000)
            .with_term_driver(Box::new(PartialSuspendFailDriver {
                state: Arc::clone(&state),
            }))
            .with_read_password(move |_| {
                handler_calls_clone.fetch_add(1, Ordering::SeqCst);
                Ok(Some("should-not-run".to_string()))
            });

        let msg: String = host
            .eval_str_as(
                r#"
use std.term.{ term-size }
use std.io.{ read-password }
_ = term-size ()
_ = Term-Enter-Raw ()
_ = Term-Enter-Alt ()
_ = Term-Hide-Cursor ()
match read-password "PW: " do
    | Err e -> e
    | Ok _ -> "unexpected-ok"
end
"#,
            )
            .expect("Read-Password should return guest Err when suspend fails");
        assert!(
            msg.contains("partial suspend failure"),
            "unexpected guest error message: {}",
            msg
        );
        assert_eq!(handler_calls.load(Ordering::SeqCst), 0);
        let s = state.lock().unwrap();
        assert_eq!(s.suspend_calls, 1);
        assert_eq!(s.resume_calls, 1, "failed suspend must immediately roll back via resume");
        assert!(s.raw && s.alt && s.cursor_hidden, "rollback resume must restore active modes");
        assert!(!s.partially_torn_down);
    }
}
