use crate::{
    common::{
        closure::Closure,
        data::Data,
        source::Source,
    },
    compat::*,
};

use super::{EffectTrace, Host, HostError};

impl<'a> Host<'a> {
    /// Deterministically replays a pre-compiled [`Closure`] against a recorded
    /// [`EffectTrace`] with zero real host capabilities, returning
    /// [`HostError::ReplayDivergence`] if the script yields a different effect
    /// name, kind, payload, or count than recorded.
    pub fn replay_closure(
        &self,
        closure: Closure,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let mut fiber = self.build_fiber(closure, true)?;
        let mut cursor = 0usize;
        let mut divergence: Option<String> = None;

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
            if expected.name != actual_name
                || expected.is_condition != effect.is_condition()
                || expected.is_warning != effect.is_warning()
                || !replay_data_eq(&expected.payload, &actual_payload)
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
            Some(Ok(expected.response.clone()))
        });

        if let Some(msg) = divergence {
            return Err(HostError::ReplayDivergence(msg));
        }
        let val = res?;
        if cursor != trace.events.len() {
            return Err(HostError::ReplayDivergence(format!(
                "Script completed after {} effect(s), leaving {} unconsumed event(s) in trace",
                cursor,
                trace.events.len() - cursor
            )));
        }
        Ok(val)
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

    /// Compiles and executes an inline KikkoScript snippet while recording its
    /// [`EffectTrace`].
    pub fn eval_str_recorded(&mut self, code: &str) -> Result<(Data, EffectTrace), HostError> {
        self.eval_source_recorded(Source::source(code))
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

    /// Compiles and deterministically replays an inline KikkoScript snippet
    /// against a recorded [`EffectTrace`].
    pub fn replay_str(&self, code: &str, trace: &EffectTrace) -> Result<Data, HostError> {
        self.replay_source(Source::source(code), trace)
    }

}

/// Fast check whether a `Data` value transitively contains any `Data::Closure`
/// holding an `Upvalue::Strong` cell (used by `freeze_replay_data` so pure
/// payloads incur zero deep-copy overhead during trace recording).
pub(super) fn data_has_strong_upvalue(root: &Data) -> bool {
    use crate::common::closure::Upvalue;
    let mut visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut stack: Vec<&Data> = vec![root];
    let mut visits = 0usize;
    while let Some(d) = stack.pop() {
        if let Some(id) = d.heap_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        visits += 1;
        if visits > 100_000 {
            return false;
        }
        match d {
            Data::Closure(c) => {
                if c.captures
                    .iter()
                    .any(|u| matches!(u, Upvalue::Strong(_)))
                {
                    return true;
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Record(r) => {
                for (_, v) in r.iter() {
                    if !is_primitive_scalar(v) {
                        stack.push(v);
                    }
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    if !is_primitive_scalar(k) {
                        stack.push(k);
                    }
                    if !is_primitive_scalar(v) {
                        stack.push(v);
                    }
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Label(l) => {
                if !is_primitive_scalar(&l.1) {
                    stack.push(&l.1);
                }
            }
            Data::PartialBuiltin(pb) => {
                for x in &pb.0.args {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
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

/// Snapshots any `Data::Closure` `Upvalue::Strong` cells inside an effect
/// payload when recording an [`EffectTrace`] so later `mut` mutations in the
/// script never corrupt previously recorded `EffectEvent.payload` snapshots.
pub(super) fn freeze_replay_data(root: &Data) -> Data {
    if !data_has_strong_upvalue(root) {
        return root.clone();
    }
    use crate::common::{
        closure::Upvalue,
        sync::lock_unpoisoned,
    };
    fn freeze_inner(
        d: &Data,
        cells: &mut HashMap<usize, Arc<crate::common::closure::UpvalueCell>>,
        depth: usize,
    ) -> Data {
        if depth > 64 || is_primitive_scalar(d) {
            return d.clone();
        }
        match d {
            Data::Closure(c) => {
                let mut new_caps = Vec::with_capacity(c.captures.len());
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            let ptr = Arc::as_ptr(cell) as usize;
                            if let Some(existing) = cells.get(&ptr) {
                                new_caps.push(Upvalue::Strong(Arc::clone(existing)));
                            } else {
                                let frozen_cell = crate::common::closure::UpvalueCell::new(None);
                                cells.insert(ptr, Arc::clone(&frozen_cell));
                                let current = lock_unpoisoned(&cell.slot).clone();
                                let snapped = current
                                    .map(|inner| freeze_inner(&inner, cells, depth + 1));
                                *lock_unpoisoned(&frozen_cell.slot) = snapped;
                                new_caps.push(Upvalue::Strong(frozen_cell));
                            }
                        }
                        other => new_caps.push(other.clone()),
                    }
                }
                let new_partial_args = c
                    .partial_args
                    .iter()
                    .map(|arg| freeze_inner(arg, cells, depth + 1))
                    .collect();
                Data::Closure(Box::new(Closure {
                    lambda: Arc::clone(&c.lambda),
                    captures: new_caps,
                    rec_groups: c.rec_groups.clone(),
                    partial_args: new_partial_args,
                }))
            }
            Data::List(xs) => Data::list(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            Data::Tuple(xs) => Data::tuple(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            Data::Record(r) => Data::record(
                r.iter()
                    .map(|(k, v)| (k.clone(), freeze_inner(v, cells, depth + 1)))
                    .collect(),
            ),
            Data::Label(l) => {
                Data::label(l.0.clone(), freeze_inner(&l.1, cells, depth + 1))
            }
            Data::PartialBuiltin(pb) => Data::partial_builtin(
                pb.0.builtin,
                pb.0.args
                    .iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut cells = HashMap::new();
    freeze_inner(root, &mut cells, 0)
}

/// Structural equality helper for [`EffectTrace`] replay that compares
/// `Data::Closure` payloads by bytecode (`Lambda`) and dereferenced upvalue
/// contents (and `Data::Effect` values by name / reserved id) instead of raw
/// heap `Arc::as_ptr` addresses or fresh generative `EffectId`s.
pub(super) fn replay_data_eq(left: &Data, right: &Data) -> bool {
    use crate::common::{closure::Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 500_000;
    let mut visited_cells: HashSet<(usize, usize)> = HashSet::new();
    let mut visited_heaps: HashSet<((u8, usize, usize), (u8, usize, usize))> = HashSet::new();
    let mut stack: Vec<(Data, Data)> = vec![(left.clone(), right.clone())];
    let mut visits = 0usize;

    while let Some((a, b)) = stack.pop() {
        if let (Some(ida), Some(idb)) = (a.heap_identity(), b.heap_identity()) {
            if ida == idb || !visited_heaps.insert((ida, idb)) {
                continue;
            }
        }
        visits += 1;
        if visits > MAX_VISITS {
            return false;
        }
        match (a, b) {
            (Data::Effect(ea), Data::Effect(eb)) => {
                // Generative user EffectIds (>= 100) differ across runs; match
                // reserved ids strictly and generative effects by effect name.
                if ea.0 .0 < 100 || eb.0 .0 < 100 {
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
                            if pa == pb || !visited_cells.insert((pa, pb)) {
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
                                    if pa == pb || !visited_cells.insert((pa, pb)) {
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
                            if ea.1 != eb.1 || ((ea.0 .0 < 100 || eb.0 .0 < 100) && ea.0 != eb.0) {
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
                let positional_ok = ma
                    .iter()
                    .zip(mb.iter())
                    .all(|((ka, va), (kb, vb))| replay_data_eq(ka, kb) && replay_data_eq(va, vb));
                if !positional_ok {
                    // Fallback for maps whose keys include `Closure`s whose
                    // `Upvalue::cmp` heap-address order changed between runs.
                    if ma.len() > 256 {
                        return false;
                    }
                    let mut matched = vec![false; mb.len()];
                    for (ka, va) in ma.iter() {
                        let mut found = false;
                        for (idx, (kb, vb)) in mb.iter().enumerate() {
                            if !matched[idx] && replay_data_eq(ka, kb) && replay_data_eq(va, vb) {
                                matched[idx] = true;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            return false;
                        }
                    }
                }
            }
            (Data::Set(sa), Data::Set(sb)) => {
                if sa.len() != sb.len() {
                    return false;
                }
                let positional_ok = sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(xa, xb)| replay_data_eq(xa, xb));
                if !positional_ok {
                    if sa.len() > 256 {
                        return false;
                    }
                    let mut matched = vec![false; sb.len()];
                    for xa in sa.iter() {
                        let mut found = false;
                        for (idx, xb) in sb.iter().enumerate() {
                            if !matched[idx] && replay_data_eq(xa, xb) {
                                matched[idx] = true;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            return false;
                        }
                    }
                }
            }
            (Data::Label(la), Data::Label(lb)) => {
                if la.0 != lb.0 {
                    return false;
                }
                stack.push((la.1.clone(), lb.1.clone()));
            }
            (Data::PartialBuiltin(pa), Data::PartialBuiltin(pb)) => {
                if pa.0.builtin != pb.0.builtin || pa.0.args.len() != pb.0.args.len() {
                    return false;
                }
                for (xa, xb) in pa.0.args.iter().zip(pb.0.args.iter()) {
                    stack.push((xa.clone(), xb.clone()));
                }
            }
            (Data::HostFn(ha), Data::HostFn(hb)) => {
                if ha.name() != hb.name() || ha.is_pure() != hb.is_pure() {
                    return false;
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

