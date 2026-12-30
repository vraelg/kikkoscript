use alloc::sync::Weak;

use crate::{
    common::{
        Closure,
        Data,
        Inject,
        Source,
    },
    compat::*,
    vm::fiber::{Fiber, ResumeSignal},
};

use super::{types::deserialize_as, EffectTrace, Host, HostBytecode, HostError};

impl<'a> Host<'a> {
    fn replay_fiber(&self, mut fiber: Fiber, trace: &EffectTrace) -> Result<Data, HostError> {
        let mut cursor = 0usize;
        let mut divergence: Option<String> = None;
        let mut replay_upvalues: Vec<Weak<crate::common::UpvalueCell>> = Vec::new();
        let mut scope_map = ReplayScopeBijection::default();

        let res = fiber.eval_with_signal_handler(|effect| {
            let actual_name = effect.name().to_string();
            let actual_payload = effect.data().cloned().unwrap_or(Data::Unit);
            let Some(expected) = trace.events.get(cursor) else {
                let msg = format!(
                    "Script yielded unexpected extra effect `{}` ({}) at event #{} (trace ended after {} event(s))",
                    actual_name,
                    actual_payload.format_preview(256),
                    cursor,
                    trace.events.len()
                );
                divergence.get_or_insert_with(|| msg.clone());
                return Some(Err(msg));
            };
            if expected.redacted {
                let msg = format!(
                    "Cannot replay redacted sensitive effect `{}` at event #{} from a redacted EffectTrace",
                    expected.name,
                    cursor
                );
                divergence.get_or_insert_with(|| msg.clone());
                return Some(Err(msg));
            }
            if expected.name != actual_name
                || expected.is_condition != effect.is_condition()
                || expected.is_warning != effect.is_warning()
                || !replay_data_eq_with_scopes(&expected.payload, &actual_payload, &mut scope_map)
            {
                let msg = format!(
                    "Replay diverged at event #{}: expected `{}` ({}), observed `{}` ({})",
                    cursor,
                    expected.name,
                    expected.payload.format_preview(256),
                    actual_name,
                    actual_payload.format_preview(256)
                );
                divergence.get_or_insert_with(|| msg.clone());
                return Some(Err(msg));
            }
            cursor += 1;
            match freeze_replay_signal(&expected.response, &mut replay_upvalues) {
                Ok(frozen) => Some(Ok(frozen)),
                Err(msg) => {
                    divergence.get_or_insert_with(|| msg.clone());
                    Some(Err(msg))
                }
            }
        });
        fiber.track_frozen_upvalues(replay_upvalues);

        if let Some(msg) = divergence {
            return Err(HostError::replay_divergence(msg));
        }
        let val = res?;
        if cursor != trace.events.len() {
            return Err(HostError::replay_divergence(format!(
                "Script completed after {} effect(s), leaving {} unconsumed event(s) in trace",
                cursor,
                trace.events.len() - cursor
            )));
        }
        Ok(val)
    }

    /// Deterministically replays a pre-compiled [`Closure`] against a recorded
    /// [`EffectTrace`] with zero real host capabilities, returning
    /// [`HostError::ReplayDivergence`] if the script yields a different effect
    /// name, kind, payload, or count than recorded.
    pub fn replay_closure(
        &self,
        closure: Closure,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let fiber = self.build_fiber(closure, true)?;
        self.replay_fiber(fiber, trace)
    }

    /// Deterministically replays pre-compiled [`HostBytecode`] against a
    /// recorded [`EffectTrace`] while enforcing the same global-binding
    /// fingerprint and prelude security checks as [`Host::run_bytecode`].
    pub fn replay_bytecode(
        &self,
        bytecode: HostBytecode,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let closure = self.validate_bytecode(bytecode)?;
        self.replay_closure(closure, trace)
    }

    /// Typed convenience wrapper over [`Host::replay_bytecode`].
    pub fn replay_bytecode_as<T: Inject>(
        &self,
        bytecode: HostBytecode,
        trace: &EffectTrace,
    ) -> Result<T, HostError> {
        let data = self.replay_bytecode(bytecode, trace)?;
        deserialize_as::<T>(data)
    }

    /// Deterministically replays a function call against a recorded
    /// [`EffectTrace`] captured via [`Host::call_fn_recorded`].
    ///
    /// Snapshots mutable closure upvalues in `func` and `arg` before executing
    /// so repeated replay calls are idempotent and never mutate live caller
    /// state. (If `func` captures mutable state that changed during live
    /// recording, replay against a pre-call module snapshot or fresh instance.)
    pub fn replay_call_fn(
        &self,
        func: &Data,
        arg: Data,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        // Declared first so any error / early return drops `frozen_pair`,
        // `frozen_func`, and `frozen_arg` BEFORE breaking isolated cycles.
        struct FrozenUpvalueGuard(Vec<Weak<crate::common::UpvalueCell>>);
        impl Drop for FrozenUpvalueGuard {
            fn drop(&mut self) {
                if !self.0.is_empty() {
                    crate::vm::fiber::reclaim_isolated_upvalue_cycles(core::mem::take(&mut self.0));
                }
            }
        }
        let mut entry_guard = FrozenUpvalueGuard(Vec::new());
        let frozen_pair =
            freeze_replay_data(&Data::tuple(vec![func.clone(), arg]), &mut entry_guard.0)
                .map_err(HostError::replay_divergence)?;
        let (frozen_func, frozen_arg) = match frozen_pair {
            Data::Tuple(elems) if elems.len() == 2 => (elems[0].clone(), elems[1].clone()),
            _ => unreachable!("freeze_replay_data preserves 2-element tuple shape"),
        };
        match self.build_call_fiber(&frozen_func, frozen_arg)? {
            Ok(mut fiber) => {
                fiber.track_frozen_upvalues(core::mem::take(&mut entry_guard.0));
                self.replay_fiber(fiber, trace)
            }
            Err(immediate) => {
                if !trace.events.is_empty() {
                    return Err(HostError::replay_divergence(format!(
                        "Script completed after 0 effect(s), leaving {} unconsumed event(s) in trace",
                        trace.events.len()
                    )));
                }
                Ok(immediate)
            }
        }
    }

    /// Typed convenience wrapper over [`Host::replay_call_fn`].
    pub fn replay_call_fn_as<A: Inject, R: Inject>(
        &self,
        func: &Data,
        arg: A,
        trace: &EffectTrace,
    ) -> Result<R, HostError> {
        let data = self.replay_call_fn(func, A::serialize(arg), trace)?;
        deserialize_as::<R>(data)
    }

    /// Deterministically replays a module/record method call against a
    /// recorded [`EffectTrace`] captured via [`Host::call_method_recorded`].
    pub fn replay_call_method(
        &self,
        exports: &Data,
        method_name: &str,
        arg: Data,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let func = Self::lookup_method(exports, method_name)?;
        self.replay_call_fn(&func, arg, trace)
    }

    /// Typed convenience wrapper over [`Host::replay_call_method`].
    pub fn replay_call_method_as<A: Inject, R: Inject>(
        &self,
        exports: &Data,
        method_name: &str,
        arg: A,
        trace: &EffectTrace,
    ) -> Result<R, HostError> {
        let data = self.replay_call_method(exports, method_name, A::serialize(arg), trace)?;
        deserialize_as::<R>(data)
    }

    /// Compiles and executes a [`Source`], returning both the resulting [`Data`]
    /// and its recorded [`EffectTrace`].
    pub fn eval_source_recorded(
        &mut self,
        source: Arc<Source>,
    ) -> Result<(Data, EffectTrace), HostError> {
        let closure = self.compile_source(source)?;
        self.run_closure_recorded(closure)
    }

    /// Typed convenience wrapper over [`Host::eval_source_recorded`].
    pub fn eval_source_recorded_as<T: Inject>(
        &mut self,
        source: Arc<Source>,
    ) -> Result<(T, EffectTrace), HostError> {
        let (data, trace) = self.eval_source_recorded(source)?;
        Ok((deserialize_as::<T>(data)?, trace))
    }

    /// Compiles and executes an inline KikkoScript snippet while recording its
    /// [`EffectTrace`].
    pub fn eval_str_recorded(&mut self, code: &str) -> Result<(Data, EffectTrace), HostError> {
        self.eval_source_recorded(Source::source(code))
    }

    /// Typed convenience wrapper over [`Host::eval_str_recorded`].
    pub fn eval_str_recorded_as<T: Inject>(
        &mut self,
        code: &str,
    ) -> Result<(T, EffectTrace), HostError> {
        self.eval_source_recorded_as(Source::source(code))
    }

    /// Compiles and deterministically replays a [`Source`] against a recorded
    /// [`EffectTrace`] with zero real host capabilities.
    ///
    /// # Replay Caveats
    ///
    /// - Functions registered via [`Host::with_fn`] / [`Host::with_raw_fn`]
    ///   execute outside `EffectTrace` and must be pure to preserve replay
    ///   determinism.
    /// - Traces containing opaque [`UserDataHandle`](crate::UserDataHandle)
    ///   values replay cleanly within the same process, but cannot be
    ///   serialized across separate OS processes.
    pub fn replay_source(
        &self,
        source: Arc<Source>,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let closure = self.compile_source(source)?;
        self.replay_closure(closure, trace)
    }

    /// Typed convenience wrapper over [`Host::replay_source`].
    pub fn replay_source_as<T: Inject>(
        &self,
        source: Arc<Source>,
        trace: &EffectTrace,
    ) -> Result<T, HostError> {
        let data = self.replay_source(source, trace)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and deterministically replays an inline KikkoScript snippet
    /// against a recorded [`EffectTrace`].
    pub fn replay_str(&self, code: &str, trace: &EffectTrace) -> Result<Data, HostError> {
        self.replay_source(Source::source(code), trace)
    }

    /// Typed convenience wrapper over [`Host::replay_str`].
    pub fn replay_str_as<T: Inject>(
        &self,
        code: &str,
        trace: &EffectTrace,
    ) -> Result<T, HostError> {
        self.replay_source_as(Source::source(code), trace)
    }

}

/// Fast check whether a `Data` value transitively contains any `Data::Closure`
/// holding an `Upvalue::Strong` cell (used by `freeze_replay_data` so pure
/// payloads incur zero deep-copy overhead during trace recording).
pub(super) fn data_has_strong_upvalue(root: &Data) -> bool {
    use crate::common::{Upvalue, sync::lock_unpoisoned};
    let mut visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut visited_groups: HashSet<usize> = HashSet::new();
    let mut stack: Vec<Data> = vec![root.clone()];
    let mut visits = 0usize;
    while let Some(d) = stack.pop() {
        if let Some(id) = d.value_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        visits += 1;
        if visits > 100_000 {
            // Fail closed: conservatively freeze if graph exceeds scan budget.
            return true;
        }
        match d {
            Data::Closure(c) => {
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(_) => return true,
                        Upvalue::WeakGroup { group, .. } => {
                            if let Some(grp) = group.upgrade() {
                                if visited_groups.insert(Arc::as_ptr(&grp) as usize) {
                                    let slot_vals: Vec<Data> = lock_unpoisoned(&grp.slots)
                                        .iter()
                                        .filter_map(|opt| opt.clone())
                                        .collect();
                                    for v in slot_vals {
                                        if !is_primitive_scalar(&v) {
                                            stack.push(v);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for arg in &c.partial_args {
                    if !is_primitive_scalar(arg) {
                        stack.push(arg.clone());
                    }
                }
                for grp in &c.rec_groups {
                    if visited_groups.insert(Arc::as_ptr(grp) as usize) {
                        let slot_vals: Vec<Data> = lock_unpoisoned(&grp.slots)
                            .iter()
                            .filter_map(|opt| opt.clone())
                            .collect();
                        for v in slot_vals {
                            if !is_primitive_scalar(&v) {
                                stack.push(v);
                            }
                        }
                    }
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x.clone());
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x.clone());
                    }
                }
            }
            Data::Record(r) => {
                for (_, v) in r.iter() {
                    if !is_primitive_scalar(v) {
                        stack.push(v.clone());
                    }
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    if !is_primitive_scalar(k) {
                        stack.push(k.clone());
                    }
                    if !is_primitive_scalar(v) {
                        stack.push(v.clone());
                    }
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x.clone());
                    }
                }
            }
            Data::Label(l) => {
                if !is_primitive_scalar(&l.1) {
                    stack.push(l.1.clone());
                }
            }
            Data::PartialBuiltin(pb) => {
                for x in pb.args() {
                    if !is_primitive_scalar(x) {
                        stack.push(x.clone());
                    }
                }
            }
            Data::HostFn(hf) => {
                for x in hf.captured_args() {
                    if !is_primitive_scalar(x) {
                        stack.push(x.clone());
                    }
                }
            }
            _ => {}
        }
    }
    false
}

#[inline]
pub(super) fn is_primitive_scalar(d: &Data) -> bool {
    matches!(
        d,
        Data::Integer(_)
            | Data::Float(_)
            | Data::Boolean(_)
            | Data::Unit
            | Data::String(_)
            | Data::Keyword(_)
            | Data::Bytes(_)
            | Data::SecretBytes(_)
            | Data::Rat(_)
            | Data::FloatArray(_)
            | Data::Builtin(_)
            | Data::Regex(_)
            | Data::Effect(_)
            | Data::Kind(_)
            | Data::RestartChecker(_)
            | Data::UserData(_)
    )
}

/// Maximum unique heap nodes snapshotted during a single `freeze_replay_data`
/// call (DAG sharing is memoized in O(unique nodes), so shared diamond DAGs
/// count each unique container once while oversized distinct graphs fail closed).
const MAX_FREEZE_NODES: usize = 200_000;

/// Iteratively snapshots any `Data::Closure` `Upvalue::Strong` cells and
/// `RecGroup` slots inside an effect payload or response while preserving DAG
/// sharing in O(unique nodes), avoiding Rust stack recursion (no depth-64
/// bypass), failing closed if `MAX_FREEZE_NODES` is exceeded, and recording
/// weak handles to newly allocated `UpvalueCell`s for deterministic cycle
/// reclamation on drop.
pub(super) fn freeze_replay_data(
    root: &Data,
    tracked_upvalues: &mut Vec<Weak<crate::common::UpvalueCell>>,
) -> Result<Data, String> {
    if !data_has_strong_upvalue(root) {
        return Ok(root.clone());
    }
    use crate::common::{sync::lock_unpoisoned, Builtin, RecGroup, Upvalue, UpvalueCell};

    enum Frame {
        Visit(Data),
        BuildList {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildTuple {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildRecord {
            id: Option<(u8, usize, usize)>,
            keys: Vec<String>,
            opaque: Option<crate::common::OpaqueTag>,
        },
        BuildMap {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildSet {
            id: Option<(u8, usize, usize)>,
            len: usize,
        },
        BuildLabel {
            id: Option<(u8, usize, usize)>,
            tag: String,
            opaque: Option<crate::common::OpaqueTag>,
        },
        BuildPartialBuiltin {
            id: Option<(u8, usize, usize)>,
            builtin: Builtin,
            len: usize,
        },
        BuildHostFn {
            id: Option<(u8, usize, usize)>,
            handle: crate::common::HostFnHandle,
            len: usize,
        },
        BuildClosure {
            id: Option<(u8, usize, usize)>,
            lambda: Arc<crate::common::lambda::Lambda>,
            captures: Vec<Upvalue>,
            rec_groups: Vec<Arc<RecGroup>>,
            partial_len: usize,
        },
    }

    struct FreezeCtx<'a> {
        memo: HashMap<(u8, usize, usize), Data>,
        cells: HashMap<usize, Arc<UpvalueCell>>,
        groups: HashMap<usize, Arc<RecGroup>>,
        pending_cells: Vec<(Arc<UpvalueCell>, Data)>,
        pending_groups: Vec<(Arc<RecGroup>, Vec<Option<Data>>)>,
        tracked_upvalues: &'a mut Vec<Weak<UpvalueCell>>,
        visited_nodes: usize,
    }

    impl<'a> FreezeCtx<'a> {
        fn get_or_alloc_cell(&mut self, cell: &Arc<UpvalueCell>) -> Arc<UpvalueCell> {
            let ptr = Arc::as_ptr(cell) as usize;
            if let Some(existing) = self.cells.get(&ptr) {
                return Arc::clone(existing);
            }
            let frozen_cell = UpvalueCell::new(None);
            if cell.is_mutable() {
                frozen_cell.mark_mutable();
            }
            self.cells.insert(ptr, Arc::clone(&frozen_cell));
            self.tracked_upvalues.push(Arc::downgrade(&frozen_cell));
            if let Some(inner) = lock_unpoisoned(&cell.slot).clone() {
                self.pending_cells.push((Arc::clone(&frozen_cell), inner));
            }
            frozen_cell
        }

        fn get_or_alloc_group(&mut self, grp: &Arc<RecGroup>) -> Arc<RecGroup> {
            let ptr = Arc::as_ptr(grp) as usize;
            if let Some(existing) = self.groups.get(&ptr) {
                return Arc::clone(existing);
            }
            let slot_vals: Vec<Option<Data>> = lock_unpoisoned(&grp.slots).clone();
            let frozen_grp = RecGroup::new(slot_vals.len());
            if grp.is_mutable() {
                frozen_grp.mark_mutable();
            }
            self.groups.insert(ptr, Arc::clone(&frozen_grp));
            self.pending_groups
                .push((Arc::clone(&frozen_grp), slot_vals));
            frozen_grp
        }

        fn freeze_one(&mut self, root: &Data) -> Result<Data, String> {
            let mut work: Vec<Frame> = vec![Frame::Visit(root.clone())];
            let mut results: Vec<Data> = Vec::new();

            while let Some(frame) = work.pop() {
                match frame {
                    Frame::Visit(d) => {
                        if is_primitive_scalar(&d) {
                            results.push(d);
                            continue;
                        }
                        let id = d.value_identity();
                        if let Some(key) = id {
                            if let Some(cached) = self.memo.get(&key) {
                                results.push(cached.clone());
                                continue;
                            }
                        }
                        self.visited_nodes = self.visited_nodes.saturating_add(1);
                        if self.visited_nodes > MAX_FREEZE_NODES {
                            return Err(format!(
                                "EffectTrace replay snapshot exceeded maximum graph node budget ({})",
                                MAX_FREEZE_NODES
                            ));
                        }
                        match d {
                            Data::Closure(c) => {
                                let mut new_caps = Vec::with_capacity(c.captures.len());
                                for up in &c.captures {
                                    match up {
                                        Upvalue::Strong(cell) => {
                                            new_caps
                                                .push(Upvalue::Strong(self.get_or_alloc_cell(cell)));
                                        }
                                        Upvalue::WeakGroup { group, slot, .. } => {
                                            if let Some(strong) = group.upgrade() {
                                                let frozen = self.get_or_alloc_group(&strong);
                                                new_caps.push(Upvalue::WeakGroup {
                                                    group_id: frozen.id(),
                                                    group: Arc::downgrade(&frozen),
                                                    slot: *slot,
                                                });
                                            } else {
                                                new_caps.push(up.clone());
                                            }
                                        }
                                    }
                                }
                                let new_rec_groups: Vec<Arc<RecGroup>> = c
                                    .rec_groups
                                    .iter()
                                    .map(|g| self.get_or_alloc_group(g))
                                    .collect();
                                let partial_len = c.partial_args.len();
                                let lambda = Arc::clone(&c.lambda);
                                work.push(Frame::BuildClosure {
                                    id,
                                    lambda,
                                    captures: new_caps,
                                    rec_groups: new_rec_groups,
                                    partial_len,
                                });
                                for arg in c.partial_args.iter().rev() {
                                    work.push(Frame::Visit(arg.clone()));
                                }
                            }
                            Data::List(xs) => {
                                let len = xs.len();
                                work.push(Frame::BuildList { id, len });
                                for x in xs.iter().rev() {
                                    work.push(Frame::Visit(x.clone()));
                                }
                            }
                            Data::Tuple(xs) => {
                                let len = xs.len();
                                work.push(Frame::BuildTuple { id, len });
                                for x in xs.iter().rev() {
                                    work.push(Frame::Visit(x.clone()));
                                }
                            }
                            Data::Record(r) => {
                                let opaque = r.opaque().cloned();
                                let mut keys = Vec::with_capacity(r.len());
                                let mut vals = Vec::with_capacity(r.len());
                                for (k, v) in r.iter() {
                                    keys.push(k.clone());
                                    vals.push(v.clone());
                                }
                                work.push(Frame::BuildRecord { id, keys, opaque });
                                for v in vals.into_iter().rev() {
                                    work.push(Frame::Visit(v));
                                }
                            }
                            Data::Map(m) => {
                                let len = m.len();
                                let entries: Vec<(Data, Data)> =
                                    m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                                work.push(Frame::BuildMap { id, len });
                                for (k, v) in entries.into_iter().rev() {
                                    work.push(Frame::Visit(v));
                                    work.push(Frame::Visit(k));
                                }
                            }
                            Data::Set(s) => {
                                let len = s.len();
                                let elems: Vec<Data> = s.iter().cloned().collect();
                                work.push(Frame::BuildSet { id, len });
                                for x in elems.into_iter().rev() {
                                    work.push(Frame::Visit(x));
                                }
                            }
                            Data::Label(l) => {
                                let opaque = l.opaque().cloned();
                                let tag = l.0.clone();
                                let inner = l.1.clone();
                                work.push(Frame::BuildLabel { id, tag, opaque });
                                work.push(Frame::Visit(inner));
                            }
                            Data::PartialBuiltin(pb) => {
                                let builtin = pb.builtin();
                                let args = pb.args().to_vec();
                                let len = args.len();
                                work.push(Frame::BuildPartialBuiltin { id, builtin, len });
                                for x in args.into_iter().rev() {
                                    work.push(Frame::Visit(x));
                                }
                            }
                            Data::HostFn(hf) => {
                                let captured = hf.captured_args();
                                if captured.is_empty() {
                                    results.push(Data::HostFn(hf));
                                } else {
                                    let args = captured.to_vec();
                                    let len = args.len();
                                    work.push(Frame::BuildHostFn {
                                        id,
                                        handle: hf,
                                        len,
                                    });
                                    for x in args.into_iter().rev() {
                                        work.push(Frame::Visit(x));
                                    }
                                }
                            }
                            other => {
                                results.push(other);
                            }
                        }
                    }
                    Frame::BuildList { id, len } => {
                        let start = results.len() - len;
                        let built = Data::list(results.split_off(start));
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildTuple { id, len } => {
                        let start = results.len() - len;
                        let built = Data::tuple(results.split_off(start));
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildRecord { id, keys, opaque } => {
                        let start = results.len() - keys.len();
                        let vals = results.split_off(start);
                        let mut rec =
                            crate::common::RecordData::from_btree_map(keys.into_iter().zip(vals).collect());
                        rec.set_opaque(opaque);
                        let built = Data::Record(Arc::new(rec));
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildMap { id, len } => {
                        let start = results.len() - len * 2;
                        let flat = results.split_off(start);
                        let mut map = BTreeMap::new();
                        let mut it = flat.into_iter();
                        while let (Some(k), Some(v)) = (it.next(), it.next()) {
                            map.insert(k, v);
                        }
                        let built = Data::map(map);
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildSet { id, len } => {
                        let start = results.len() - len;
                        let elems = results.split_off(start);
                        let built = Data::set(elems.into_iter().collect());
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildLabel { id, tag, opaque } => {
                        let inner = results.pop().unwrap_or(Data::Unit);
                        let built = match opaque {
                            Some(op) => Data::label_opaque(tag, inner, op),
                            None => Data::label(tag, inner),
                        };
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildPartialBuiltin { id, builtin, len } => {
                        let start = results.len() - len;
                        let built = Data::partial_builtin(builtin, results.split_off(start));
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildHostFn { id, handle, len } => {
                        let start = results.len() - len;
                        let captured = results.split_off(start);
                        let rebuilt = handle.with_captured_args(captured).ok_or_else(|| {
                            format!(
                                "EffectTrace replay snapshot failed to rebuild captured arguments for host function `{}`",
                                handle.name()
                            )
                        })?;
                        let built = Data::HostFn(rebuilt);
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                    Frame::BuildClosure {
                        id,
                        lambda,
                        captures,
                        rec_groups,
                        partial_len,
                    } => {
                        let start = results.len() - partial_len;
                        let partial_args = results.split_off(start);
                        let built = Data::Closure(Box::new(Closure {
                            lambda,
                            captures,
                            rec_groups,
                            partial_args,
                        }));
                        if let Some(key) = id {
                            self.memo.insert(key, built.clone());
                        }
                        results.push(built);
                    }
                }
            }
            Ok(results.pop().unwrap_or(Data::Unit))
        }

        fn drain_pending(&mut self) -> Result<(), String> {
            while !self.pending_cells.is_empty() || !self.pending_groups.is_empty() {
                while let Some((frozen_cell, inner)) = self.pending_cells.pop() {
                    let snapped = self.freeze_one(&inner)?;
                    *lock_unpoisoned(&frozen_cell.slot) = Some(snapped);
                }
                while let Some((frozen_grp, slots)) = self.pending_groups.pop() {
                    let mut frozen_slots = Vec::with_capacity(slots.len());
                    for opt in slots {
                        let next = match opt {
                            Some(v) => Some(self.freeze_one(&v)?),
                            None => None,
                        };
                        frozen_slots.push(next);
                    }
                    *lock_unpoisoned(&frozen_grp.slots) = frozen_slots;
                }
            }
            Ok(())
        }
    }

    let mut ctx = FreezeCtx {
        memo: HashMap::new(),
        cells: HashMap::new(),
        groups: HashMap::new(),
        pending_cells: Vec::new(),
        pending_groups: Vec::new(),
        tracked_upvalues,
        visited_nodes: 0,
    };
    let frozen_root = ctx.freeze_one(root)?;
    ctx.drain_pending()?;
    Ok(frozen_root)
}

/// Snapshots any `Upvalue::Strong` cells carried inside a [`ResumeSignal`]
/// (`Value`, `InvokeRestart`, or `RaiseCondition`) so subsequent `mut`
/// mutations never corrupt recorded `EffectEvent.response` snapshots (and
/// repeated replays of an immutable `&EffectTrace` stay isolated).
pub(super) fn freeze_replay_signal(
    signal: &ResumeSignal,
    tracked_upvalues: &mut Vec<Weak<crate::common::UpvalueCell>>,
) -> Result<ResumeSignal, String> {
    match signal {
        ResumeSignal::Value(data) => Ok(ResumeSignal::Value(freeze_replay_data(
            data,
            tracked_upvalues,
        )?)),
        ResumeSignal::InvokeRestart(name, arg) => Ok(ResumeSignal::InvokeRestart(
            name.clone(),
            freeze_replay_data(arg, tracked_upvalues)?,
        )),
        ResumeSignal::RaiseCondition(cond) => Ok(ResumeSignal::RaiseCondition(freeze_replay_data(
            cond,
            tracked_upvalues,
        )?)),
    }
}

/// Maximum number of distinct `(expected_scope_id, actual_scope_id)` pairs
/// tracked by [`ReplayScopeBijection`] across a single replay session before
/// failing closed.
const MAX_REPLAY_SCOPE_PAIRS: usize = 4096;

/// Bounded 1-to-1 bijection between generative `OpaqueTag::scope_id`s across
/// an [`EffectTrace`] replay session, with an O(1) checkpoint/rollback trail
/// for speculative unordered map/set matching.
#[derive(Default)]
pub(super) struct ReplayScopeBijection {
    exp_to_act: BTreeMap<u64, u64>,
    act_to_exp: BTreeMap<u64, u64>,
    trail: Vec<(u64, u64)>,
}

impl ReplayScopeBijection {
    #[inline]
    fn checkpoint(&self) -> usize {
        self.trail.len()
    }

    #[inline]
    fn rollback(&mut self, mark: usize) {
        while self.trail.len() > mark {
            if let Some((exp, act)) = self.trail.pop() {
                self.exp_to_act.remove(&exp);
                self.act_to_exp.remove(&act);
            }
        }
    }

    fn match_opaque(
        &mut self,
        exp: Option<&crate::common::OpaqueTag>,
        act: Option<&crate::common::OpaqueTag>,
    ) -> bool {
        match (exp, act) {
            (None, None) => true,
            (Some(ta), Some(tb)) => {
                if ta.type_name != tb.type_name {
                    return false;
                }
                match (
                    self.exp_to_act.get(&ta.scope_id),
                    self.act_to_exp.get(&tb.scope_id),
                ) {
                    (Some(&mapped_act), Some(&mapped_exp)) => {
                        mapped_act == tb.scope_id && mapped_exp == ta.scope_id
                    }
                    (None, None) => {
                        if self.exp_to_act.len() >= MAX_REPLAY_SCOPE_PAIRS {
                            return false;
                        }
                        self.exp_to_act.insert(ta.scope_id, tb.scope_id);
                        self.act_to_exp.insert(tb.scope_id, ta.scope_id);
                        self.trail.push((ta.scope_id, tb.scope_id));
                        true
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

/// Structural equality helper for [`EffectTrace`] replay that compares
/// `Data::Closure` payloads by bytecode (`Lambda`) and dereferenced upvalue
/// contents, `Data::Effect` values by name / reserved id, and `OpaqueTag`
/// sealing metadata under a consistent 1-to-1 `scope_id` bijection instead of
/// raw heap `Arc::as_ptr` addresses or fresh generative ids.
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn replay_data_eq(left: &Data, right: &Data) -> bool {
    let mut scope_map = ReplayScopeBijection::default();
    replay_data_eq_with_scopes(left, right, &mut scope_map)
}

pub(super) fn replay_data_eq_with_scopes(
    left: &Data,
    right: &Data,
    scope_map: &mut ReplayScopeBijection,
) -> bool {
    let mut visits = 0usize;
    replay_data_eq_budgeted(left, right, &mut visits, 0, scope_map)
}

fn replay_key_is_order_sensitive(d: &Data) -> bool {
    matches!(d, Data::Closure(_) | Data::Effect(_))
}

fn replay_data_eq_budgeted(
    left: &Data,
    right: &Data,
    visits: &mut usize,
    fallback_depth: usize,
    scope_map: &mut ReplayScopeBijection,
) -> bool {
    let mark = scope_map.checkpoint();
    let ok = replay_data_eq_budgeted_inner(left, right, visits, fallback_depth, scope_map);
    if !ok {
        scope_map.rollback(mark);
    }
    ok
}

fn replay_data_eq_budgeted_inner(
    left: &Data,
    right: &Data,
    visits: &mut usize,
    fallback_depth: usize,
    scope_map: &mut ReplayScopeBijection,
) -> bool {
    use crate::common::{Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 500_000;
    const MAX_FALLBACK_DEPTH: usize = 16;
    if fallback_depth > MAX_FALLBACK_DEPTH {
        return false;
    }
    type HeapIdentity = (u8, usize, usize);
    let mut visited_cells: HashSet<(usize, usize)> = HashSet::new();
    let mut visited_heaps: HashSet<(HeapIdentity, HeapIdentity)> = HashSet::new();
    let mut stack: Vec<(Data, Data)> = vec![(left.clone(), right.clone())];

    while let Some((a, b)) = stack.pop() {
        if let (Some(ida), Some(idb)) = (a.value_identity(), b.value_identity()) {
            if (ida == idb && is_primitive_scalar(&a)) || !visited_heaps.insert((ida, idb)) {
                continue;
            }
        }
        *visits = visits.saturating_add(1);
        if *visits > MAX_VISITS {
            return false;
        }
        match (a, b) {
            (Data::Effect(ea), Data::Effect(eb)) => {
                // Generative user EffectIds (>= 100) differ across runs; match
                // reserved ids strictly and generative effects by effect name.
                if ea.0.raw() < 100 || eb.0.raw() < 100 {
                    if ea.0 != eb.0 || ea.1 != eb.1 {
                        return false;
                    }
                } else if ea.1 != eb.1 {
                    return false;
                }
            }
            (Data::Closure(ca), Data::Closure(cb)) => {
                if ca.lambda != cb.lambda
                    || ca.captures.len() != cb.captures.len()
                    || ca.partial_args.len() != cb.partial_args.len()
                {
                    return false;
                }
                for (pa, pb) in ca.partial_args.iter().zip(cb.partial_args.iter()) {
                    stack.push((pa.clone(), pb.clone()));
                }
                for (ua, ub) in ca.captures.iter().zip(cb.captures.iter()) {
                    match (ua, ub) {
                        (Upvalue::Strong(xa), Upvalue::Strong(xb)) => {
                            let pa = Arc::as_ptr(xa) as usize;
                            let pb = Arc::as_ptr(xb) as usize;
                            if !visited_cells.insert((pa, pb)) {
                                continue;
                            }
                            let va = lock_unpoisoned(&xa.slot).clone();
                            let vb = lock_unpoisoned(&xb.slot).clone();
                            match (va, vb) {
                                (Some(da), Some(db)) => stack.push((da, db)),
                                (None, None) => {}
                                _ => return false,
                            }
                        }
                        (
                            Upvalue::WeakGroup {
                                group: ga,
                                slot: sa,
                                ..
                            },
                            Upvalue::WeakGroup {
                                group: gb,
                                slot: sb,
                                ..
                            },
                        ) => {
                            if sa != sb {
                                return false;
                            }
                            match (ga.upgrade(), gb.upgrade()) {
                                (Some(a_grp), Some(b_grp)) => {
                                    let pa = Arc::as_ptr(&a_grp) as usize ^ (*sa << 1);
                                    let pb = Arc::as_ptr(&b_grp) as usize ^ (*sb << 1);
                                    if !visited_cells.insert((pa, pb)) {
                                        continue;
                                    }
                                    let va = lock_unpoisoned(&a_grp.slots)
                                        .get(*sa)
                                        .and_then(|o| o.clone());
                                    let vb = lock_unpoisoned(&b_grp.slots)
                                        .get(*sb)
                                        .and_then(|o| o.clone());
                                    match (va, vb) {
                                        (Some(da), Some(db)) => stack.push((da, db)),
                                        (None, None) => {}
                                        _ => return false,
                                    }
                                }
                                (None, None) => {}
                                _ => return false,
                            }
                        }
                        _ => return false,
                    }
                }
            }
            (Data::List(la), Data::List(lb)) => {
                if la.len() != lb.len() {
                    return false;
                }
                for (xa, xb) in la.iter().zip(lb.iter()) {
                    if is_primitive_scalar(xa) && is_primitive_scalar(xb) {
                        if !matches!((xa, xb), (Data::Effect(_), Data::Effect(_))) && xa != xb {
                            return false;
                        }
                        if let (Data::Effect(ea), Data::Effect(eb)) = (xa, xb) {
                            if ea.1 != eb.1
                                || ((ea.0.raw() < 100 || eb.0.raw() < 100) && ea.0 != eb.0)
                            {
                                return false;
                            }
                        }
                    } else {
                        stack.push((xa.clone(), xb.clone()));
                    }
                }
            }
            (Data::Tuple(ta), Data::Tuple(tb)) => {
                if ta.len() != tb.len() {
                    return false;
                }
                for (xa, xb) in ta.iter().zip(tb.iter()) {
                    if is_primitive_scalar(xa) && is_primitive_scalar(xb)
                        && !matches!(xa, Data::Effect(_))
                    {
                        if xa != xb {
                            return false;
                        }
                    } else {
                        stack.push((xa.clone(), xb.clone()));
                    }
                }
            }
            (Data::Record(ra), Data::Record(rb)) => {
                if !scope_map.match_opaque(ra.opaque(), rb.opaque()) {
                    return false;
                }
                if ra.len() != rb.len() {
                    return false;
                }
                for ((ka, va), (kb, vb)) in ra.iter().zip(rb.iter()) {
                    if ka != kb {
                        return false;
                    }
                    stack.push((va.clone(), vb.clone()));
                }
            }
            (Data::Map(ma), Data::Map(mb)) => {
                if ma.len() != mb.len() {
                    return false;
                }
                let needs_unordered = ma
                    .keys()
                    .any(|k| replay_key_is_order_sensitive(k) || !is_primitive_scalar(k))
                    || mb
                        .keys()
                        .any(|k| replay_key_is_order_sensitive(k) || !is_primitive_scalar(k));
                if !needs_unordered {
                    // Iterative positional comparison shares the single stack
                    // and `visits` budget (zero recursion, stack-safe to arbitrary depth).
                    for ((ka, va), (kb, vb)) in ma.iter().zip(mb.iter()) {
                        stack.push((va.clone(), vb.clone()));
                        stack.push((ka.clone(), kb.clone()));
                    }
                } else {
                    let pos_mark = scope_map.checkpoint();
                    let positional_ok = ma.iter().zip(mb.iter()).all(|((ka, va), (kb, vb))| {
                        replay_data_eq_budgeted(ka, kb, visits, fallback_depth + 1, scope_map)
                            && replay_data_eq_budgeted(
                                va,
                                vb,
                                visits,
                                fallback_depth + 1,
                                scope_map,
                            )
                    });
                    if !positional_ok {
                        scope_map.rollback(pos_mark);
                        if ma.len() > 256 || *visits > MAX_VISITS {
                            return false;
                        }
                        let mut matched = vec![false; mb.len()];
                        for (ka, va) in ma.iter() {
                            let mut found = false;
                            for (idx, (kb, vb)) in mb.iter().enumerate() {
                                if !matched[idx] {
                                    let cand_mark = scope_map.checkpoint();
                                    if replay_data_eq_budgeted(
                                        ka,
                                        kb,
                                        visits,
                                        fallback_depth + 1,
                                        scope_map,
                                    ) && replay_data_eq_budgeted(
                                        va,
                                        vb,
                                        visits,
                                        fallback_depth + 1,
                                        scope_map,
                                    ) {
                                        matched[idx] = true;
                                        found = true;
                                        break;
                                    }
                                    scope_map.rollback(cand_mark);
                                }
                            }
                            if !found {
                                return false;
                            }
                        }
                    }
                }
            }
            (Data::Set(sa), Data::Set(sb)) => {
                if sa.len() != sb.len() {
                    return false;
                }
                let needs_unordered = sa
                    .iter()
                    .any(|x| replay_key_is_order_sensitive(x) || !is_primitive_scalar(x))
                    || sb
                        .iter()
                        .any(|x| replay_key_is_order_sensitive(x) || !is_primitive_scalar(x));
                if !needs_unordered {
                    for (xa, xb) in sa.iter().zip(sb.iter()) {
                        stack.push((xa.clone(), xb.clone()));
                    }
                } else {
                    let pos_mark = scope_map.checkpoint();
                    let positional_ok = sa.iter().zip(sb.iter()).all(|(xa, xb)| {
                        replay_data_eq_budgeted(xa, xb, visits, fallback_depth + 1, scope_map)
                    });
                    if !positional_ok {
                        scope_map.rollback(pos_mark);
                        if sa.len() > 256 || *visits > MAX_VISITS {
                            return false;
                        }
                        let mut matched = vec![false; sb.len()];
                        for xa in sa.iter() {
                            let mut found = false;
                            for (idx, xb) in sb.iter().enumerate() {
                                if !matched[idx] {
                                    let cand_mark = scope_map.checkpoint();
                                    if replay_data_eq_budgeted(
                                        xa,
                                        xb,
                                        visits,
                                        fallback_depth + 1,
                                        scope_map,
                                    ) {
                                        matched[idx] = true;
                                        found = true;
                                        break;
                                    }
                                    scope_map.rollback(cand_mark);
                                }
                            }
                            if !found {
                                return false;
                            }
                        }
                    }
                }
            }
            (Data::Label(la), Data::Label(lb)) => {
                if !scope_map.match_opaque(la.opaque(), lb.opaque()) {
                    return false;
                }
                if la.0 != lb.0 {
                    return false;
                }
                stack.push((la.1.clone(), lb.1.clone()));
            }
            (Data::PartialBuiltin(pa), Data::PartialBuiltin(pb)) => {
                if pa.builtin() != pb.builtin() || pa.args().len() != pb.args().len() {
                    return false;
                }
                for (xa, xb) in pa.args().iter().zip(pb.args().iter()) {
                    stack.push((xa.clone(), xb.clone()));
                }
            }
            (Data::HostFn(ha), Data::HostFn(hb)) => {
                if ha.name() != hb.name()
                    || ha.is_pure() != hb.is_pure()
                    || ha.remaining_arity() != hb.remaining_arity()
                    || ha.captured_args().len() != hb.captured_args().len()
                {
                    return false;
                }
                for (xa, xb) in ha.captured_args().iter().zip(hb.captured_args().iter()) {
                    stack.push((xa.clone(), xb.clone()));
                }
            }
            (x, y) => {
                if x != y {
                    return false;
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{OpaqueTag, RecordData};

    fn sealed_rec(name: &str, scope_id: u64, n: i64) -> Data {
        Data::Record(Arc::new(
            RecordData::from_pairs(vec![("v".into(), Data::Integer(n))])
                .with_opaque(OpaqueTag::new(name, scope_id)),
        ))
    }

    fn sealed_lbl(name: &str, scope_id: u64, n: i64) -> Data {
        Data::label_opaque("Mk", Data::Integer(n), OpaqueTag::new(name, scope_id))
    }

    #[test]
    fn replay_scope_bijection_enforces_one_to_one_mapping_rollback_and_cap() {
        // 1. Valid monotonic cross-run remap `(1, 1)` vs `(3, 3)` passes.
        let exp_pair = Data::tuple(vec![sealed_rec("Tok", 1, 10), sealed_rec("Tok", 1, 20)]);
        let act_pair_ok = Data::tuple(vec![sealed_rec("Tok", 3, 10), sealed_rec("Tok", 3, 20)]);
        assert!(replay_data_eq(&exp_pair, &act_pair_ok));

        // 2. Cross-scope spoofing `(1, 1)` vs `(3, 4)` fails.
        let act_pair_spoof = Data::tuple(vec![sealed_rec("Tok", 3, 10), sealed_rec("Tok", 4, 20)]);
        assert!(!replay_data_eq(&exp_pair, &act_pair_spoof));

        // 3. Reverse collapsing spoofing `(1, 2)` vs `(3, 3)` fails.
        let exp_distinct = Data::tuple(vec![sealed_lbl("Tok", 1, 10), sealed_lbl("Tok", 2, 20)]);
        let act_collapsed = Data::tuple(vec![sealed_lbl("Tok", 3, 10), sealed_lbl("Tok", 3, 20)]);
        assert!(!replay_data_eq(&exp_distinct, &act_collapsed));

        // 4. Persistent session bijection across events rolls back failed attempts cleanly.
        let mut scopes = ReplayScopeBijection::default();
        assert!(replay_data_eq_with_scopes(
            &sealed_rec("Tok", 1, 1),
            &sealed_rec("Tok", 5, 1),
            &mut scopes,
        ));
        // Failed comparison introducing `(2, 9)` before failing on payload must not leak `2 <-> 9`.
        let exp_fail = Data::tuple(vec![sealed_rec("Tok", 2, 1), Data::Integer(1)]);
        let act_fail = Data::tuple(vec![sealed_rec("Tok", 9, 1), Data::Integer(2)]);
        assert!(!replay_data_eq_with_scopes(&exp_fail, &act_fail, &mut scopes));
        // After rollback, `2` may still map cleanly to `10`.
        assert!(replay_data_eq_with_scopes(
            &sealed_rec("Tok", 2, 1),
            &sealed_rec("Tok", 10, 1),
            &mut scopes,
        ));
        // Existing `1 <-> 5` rejects `(1, 6)` and `(3, 5)`.
        assert!(!replay_data_eq_with_scopes(
            &sealed_rec("Tok", 1, 1),
            &sealed_rec("Tok", 6, 1),
            &mut scopes,
        ));
        assert!(!replay_data_eq_with_scopes(
            &sealed_rec("Tok", 3, 1),
            &sealed_rec("Tok", 5, 1),
            &mut scopes,
        ));

        // 5. Shared `Arc` (`ida == idb`) still registers and checks its `scope_id`.
        let shared = sealed_rec("SharedTok", 7, 99);
        let mut shared_scopes = ReplayScopeBijection::default();
        assert!(replay_data_eq_with_scopes(&shared, &shared, &mut shared_scopes));
        assert!(!replay_data_eq_with_scopes(
            &shared,
            &sealed_rec("SharedTok", 8, 99),
            &mut shared_scopes,
        ));

        // 6. Unordered Map fallback rolls back tentative bindings from failed positional scan.
        let mut exp_map = BTreeMap::new();
        exp_map.insert(sealed_rec("Key", 10, 1), Data::Integer(100));
        exp_map.insert(sealed_rec("Key", 20, 1), Data::Integer(200));
        let mut act_map = BTreeMap::new();
        // Flip scope ordering so BTreeMap iteration order swaps keys:
        // expected visits (10 -> 100, 20 -> 200), actual visits (40 -> 200, 50 -> 100).
        act_map.insert(sealed_rec("Key", 40, 1), Data::Integer(200));
        act_map.insert(sealed_rec("Key", 50, 1), Data::Integer(100));
        let mut map_scopes = ReplayScopeBijection::default();
        assert!(replay_data_eq_with_scopes(
            &Data::map(exp_map),
            &Data::map(act_map),
            &mut map_scopes,
        ));
        // Bijection established must be `10 <-> 50` and `20 <-> 40`.
        assert!(replay_data_eq_with_scopes(
            &sealed_rec("Key", 10, 1),
            &sealed_rec("Key", 50, 1),
            &mut map_scopes,
        ));
        assert!(replay_data_eq_with_scopes(
            &sealed_rec("Key", 20, 1),
            &sealed_rec("Key", 40, 1),
            &mut map_scopes,
        ));

        // 7. Bounded cap fails closed once `MAX_REPLAY_SCOPE_PAIRS` distinct pairs are recorded.
        let mut capped = ReplayScopeBijection::default();
        for i in 0..(MAX_REPLAY_SCOPE_PAIRS as u64) {
            let ta = OpaqueTag::new("T", i);
            let tb = OpaqueTag::new("T", i + 10_000);
            assert!(capped.match_opaque(Some(&ta), Some(&tb)));
        }
        let overflow_a = OpaqueTag::new("T", MAX_REPLAY_SCOPE_PAIRS as u64);
        let overflow_b = OpaqueTag::new("T", (MAX_REPLAY_SCOPE_PAIRS as u64) + 10_000);
        assert!(!capped.match_opaque(Some(&overflow_a), Some(&overflow_b)));
    }
}

