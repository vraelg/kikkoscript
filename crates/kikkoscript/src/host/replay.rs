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
    use crate::common::{closure::Upvalue, sync::lock_unpoisoned};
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
                if c.captures
                    .iter()
                    .any(|u| matches!(u, Upvalue::Strong(_)))
                {
                    return true;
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
                for x in &pb.0.args {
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
    fn freeze_rec_group(
        grp: &Arc<crate::common::closure::RecGroup>,
        cells: &mut HashMap<usize, Arc<crate::common::closure::UpvalueCell>>,
        groups: &mut HashMap<usize, Arc<crate::common::closure::RecGroup>>,
        depth: usize,
    ) -> Arc<crate::common::closure::RecGroup> {
        let ptr = Arc::as_ptr(grp) as usize;
        if let Some(existing) = groups.get(&ptr) {
            return Arc::clone(existing);
        }
        let slot_vals: Vec<Option<Data>> = lock_unpoisoned(&grp.slots).clone();
        let frozen_grp = crate::common::closure::RecGroup::new(slot_vals.len());
        groups.insert(ptr, Arc::clone(&frozen_grp));
        let mut frozen_slots = Vec::with_capacity(slot_vals.len());
        for opt in slot_vals {
            frozen_slots.push(opt.map(|inner| freeze_inner(&inner, cells, groups, depth + 1)));
        }
        *lock_unpoisoned(&frozen_grp.slots) = frozen_slots;
        frozen_grp
    }

    fn freeze_inner(
        d: &Data,
        cells: &mut HashMap<usize, Arc<crate::common::closure::UpvalueCell>>,
        groups: &mut HashMap<usize, Arc<crate::common::closure::RecGroup>>,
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
                                let snapped = current.map(|inner| {
                                    freeze_inner(&inner, cells, groups, depth + 1)
                                });
                                *lock_unpoisoned(&frozen_cell.slot) = snapped;
                                new_caps.push(Upvalue::Strong(frozen_cell));
                            }
                        }
                        Upvalue::WeakGroup { group, slot, .. } => {
                            if let Some(strong) = group.upgrade() {
                                let frozen = freeze_rec_group(&strong, cells, groups, depth + 1);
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
                let new_rec_groups = c
                    .rec_groups
                    .iter()
                    .map(|g| freeze_rec_group(g, cells, groups, depth + 1))
                    .collect();
                let new_partial_args = c
                    .partial_args
                    .iter()
                    .map(|arg| freeze_inner(arg, cells, groups, depth + 1))
                    .collect();
                Data::Closure(Box::new(Closure {
                    lambda: Arc::clone(&c.lambda),
                    captures: new_caps,
                    rec_groups: new_rec_groups,
                    partial_args: new_partial_args,
                }))
            }
            Data::List(xs) => Data::list(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, groups, depth + 1))
                    .collect(),
            ),
            Data::Tuple(xs) => Data::tuple(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, groups, depth + 1))
                    .collect(),
            ),
            Data::Record(r) => Data::record(
                r.iter()
                    .map(|(k, v)| (k.clone(), freeze_inner(v, cells, groups, depth + 1)))
                    .collect(),
            ),
            Data::Map(m) => Data::map(
                m.iter()
                    .map(|(k, v)| {
                        (
                            freeze_inner(k, cells, groups, depth + 1),
                            freeze_inner(v, cells, groups, depth + 1),
                        )
                    })
                    .collect(),
            ),
            Data::Set(s) => Data::set(
                s.iter()
                    .map(|x| freeze_inner(x, cells, groups, depth + 1))
                    .collect(),
            ),
            Data::Label(l) => {
                Data::label(l.0.clone(), freeze_inner(&l.1, cells, groups, depth + 1))
            }
            Data::PartialBuiltin(pb) => Data::partial_builtin(
                pb.0.builtin,
                pb.0.args
                    .iter()
                    .map(|x| freeze_inner(x, cells, groups, depth + 1))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut cells = HashMap::new();
    let mut groups = HashMap::new();
    freeze_inner(root, &mut cells, &mut groups, 0)
}

/// Structural equality helper for [`EffectTrace`] replay that compares
/// `Data::Closure` payloads by bytecode (`Lambda`) and dereferenced upvalue
/// contents (and `Data::Effect` values by name / reserved id) instead of raw
/// heap `Arc::as_ptr` addresses or fresh generative `EffectId`s.
pub(super) fn replay_data_eq(left: &Data, right: &Data) -> bool {
    let mut visits = 0usize;
    replay_data_eq_budgeted(left, right, &mut visits, 0)
}

fn replay_key_is_order_sensitive(d: &Data) -> bool {
    matches!(d, Data::Closure(_) | Data::Effect(_))
}

fn replay_data_eq_budgeted(
    left: &Data,
    right: &Data,
    visits: &mut usize,
    fallback_depth: usize,
) -> bool {
    use crate::common::{closure::Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 500_000;
    const MAX_FALLBACK_DEPTH: usize = 16;
    if fallback_depth > MAX_FALLBACK_DEPTH {
        return false;
    }
    let mut visited_cells: HashSet<(usize, usize)> = HashSet::new();
    let mut visited_heaps: HashSet<((u8, usize, usize), (u8, usize, usize))> = HashSet::new();
    let mut stack: Vec<(Data, Data)> = vec![(left.clone(), right.clone())];

    while let Some((a, b)) = stack.pop() {
        if let (Some(ida), Some(idb)) = (a.value_identity(), b.value_identity()) {
            if ida == idb || !visited_heaps.insert((ida, idb)) {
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
                    let positional_ok = ma.iter().zip(mb.iter()).all(|((ka, va), (kb, vb))| {
                        replay_data_eq_budgeted(ka, kb, visits, fallback_depth + 1)
                            && replay_data_eq_budgeted(va, vb, visits, fallback_depth + 1)
                    });
                    if !positional_ok {
                        if ma.len() > 256 || *visits > MAX_VISITS {
                            return false;
                        }
                        let mut matched = vec![false; mb.len()];
                        for (ka, va) in ma.iter() {
                            let mut found = false;
                            for (idx, (kb, vb)) in mb.iter().enumerate() {
                                if !matched[idx]
                                    && replay_data_eq_budgeted(ka, kb, visits, fallback_depth + 1)
                                    && replay_data_eq_budgeted(va, vb, visits, fallback_depth + 1)
                                {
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
                    let positional_ok = sa
                        .iter()
                        .zip(sb.iter())
                        .all(|(xa, xb)| replay_data_eq_budgeted(xa, xb, visits, fallback_depth + 1));
                    if !positional_ok {
                        if sa.len() > 256 || *visits > MAX_VISITS {
                            return false;
                        }
                        let mut matched = vec![false; sb.len()];
                        for xa in sa.iter() {
                            let mut found = false;
                            for (idx, xb) in sb.iter().enumerate() {
                                if !matched[idx]
                                    && replay_data_eq_budgeted(xa, xb, visits, fallback_depth + 1)
                                {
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

