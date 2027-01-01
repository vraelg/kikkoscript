use crate::{
    common::{
        Builtin, Data, ListSlice, SharedMap,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::helpers::{expect_int, expect_map, expect_set, expect_str_ref, expect_tuple2, expect_tuple3, type_err};
use crate::vm::fiber::Fiber;

fn expect_list(span: &Span, d: Data, op: &str) -> Result<ListSlice, Trace> {
    match d {
        Data::List(xs) => Ok(xs),
        other => Err(type_err(
            span,
            &format!(
                "`{}` expects a List, found '{}'",
                op,
                other.format_preview(256)
            ),
        )),
    }
}

impl Fiber {
    /// Pre-charges worst-case `Ord for Data` structural comparison work for a
    /// `BTreeMap`/`BTreeSet` key before invoking Rust's infallible `Ord::cmp`,
    /// closing both large-leaf key scan amplification and quadratic shift-DAG
    /// `seen_pairs` CPU/OOM bombs while keeping scalar keys O(1) with zero cost.
    #[inline]
    pub(crate) fn charge_collection_key(
        &mut self,
        key: &Data,
        collection_len: usize,
    ) -> Result<(), Trace> {
        let limit = self
            .remaining_step_budget()
            .map(|b| b.saturating_mul(2).saturating_add(64))
            .unwrap_or(4_000_000);
        let key_work = match key.key_structural_cost_bounded(limit) {
            Ok(0) => return Ok(()),
            Ok(w) => w,
            Err(()) => {
                return Err(Trace::error(
                    "Budget",
                    "Collection key exceeded maximum structural comparison budget",
                    vec![self.current_span()],
                ))
            }
        };
        let tree_depth = (usize::BITS - collection_len.leading_zeros()) as usize + 1;
        let scaled = key_work.saturating_mul(tree_depth).saturating_mul(32);
        self.charge_work_steps(scaled)
    }

    pub(super) fn call_builtin_collections(
        &mut self,
        builtin: Builtin,
        arg: Data,
        span: &Span,
    ) -> Result<Data, Trace> {
        match builtin {
            Builtin::MapEmpty => match arg {
                Data::Unit => Ok(Data::map(BTreeMap::new())),
                other => Err(type_err(span, &format!(
                    "`map-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::MapFrom => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(
                        items
                            .len()
                            .saturating_mul(core::mem::size_of::<Data>() * 2 + 24),
                    )?;
                    let raw = items.into_vec();
                    let mut out = BTreeMap::new();
                    for item in raw {
                        let (k, v) = expect_tuple2(span, item, "map-from")?;
                        self.charge_collection_key(&k, out.len())?;
                        out.insert(k, v);
                    }
                    Ok(Data::map(out))
                }
                other => Err(type_err(span, &format!(
                    "`map-from` expects a list of `(key, value)` pairs, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::MapGet => {
                let (key, m_data) = expect_tuple2(span, arg, "map-get")?;
                let m = expect_map(span, m_data, "map-get")?;
                self.charge_collection_key(&key, m.len())?;
                match m.get(&key).cloned() {
                    Some(v) => Ok(Data::label("Some", v)),
                    None => Ok(Data::label("None", Data::Unit)),
                }
            }
            Builtin::MapGetIn => {
                let (path_data, m_data) = expect_tuple2(span, arg, "map-get-in")?;
                let path = match path_data {
                    Data::List(xs) => xs,
                    other => {
                        return Err(type_err(span, &format!(
                            "`map-get-in` expects a key path list, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                let m = expect_map(span, m_data, "map-get-in")?;
                self.charge_work_steps(path.len())?;
                let mut cur = Data::Map(m);
                for key in path.iter() {
                    match cur {
                        Data::Map(ref inner) => {
                            self.charge_collection_key(key, inner.len())?;
                            match inner.get(key) {
                                Some(next) => cur = next.clone(),
                                None => return Ok(Data::label("None", Data::Unit)),
                            }
                        }
                        _ => return Ok(Data::label("None", Data::Unit)),
                    }
                }
                Ok(Data::label("Some", cur))
            }
            Builtin::MapAssoc => {
                let (key, val, m_data) = expect_tuple3(span, arg, "map-assoc")?;
                let mut m = expect_map(span, m_data, "map-assoc")?;
                self.charge_collection_key(&key, m.len())?;
                let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                let needed = if m.strong_count() == 1 {
                    entry_bytes
                } else {
                    self.charge_work_steps(m.len())?;
                    m.len().saturating_add(1).saturating_mul(entry_bytes)
                };
                self.charge_bytes(needed)?;
                m.make_mut().insert(key, val);
                Ok(Data::Map(m))
            }
            Builtin::MapAssocIn => {
                const MAX_ASSOC_IN_DEPTH: usize = 256;
                let (path_data, val, m_data) = expect_tuple3(span, arg, "map-assoc-in")?;
                let path = match path_data {
                    Data::List(xs) => xs,
                    other => {
                        return Err(type_err(span, &format!(
                            "`map-assoc-in` expects a key path list, found '{}'",
                            other.format_preview(256)
                        )))
                    }
                };
                let root = expect_map(span, m_data, "map-assoc-in")?;
                if path.is_empty() {
                    return Ok(Data::Map(root));
                }
                if path.len() > MAX_ASSOC_IN_DEPTH {
                    return Err(type_err(span, &format!(
                        "`map-assoc-in` path depth {} exceeds maximum {}",
                        path.len(),
                        MAX_ASSOC_IN_DEPTH
                    )));
                }
                self.charge_work_steps(path.len())?;
                let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                let mut trail: Vec<(SharedMap, Data)> = Vec::with_capacity(path.len() - 1);
                let mut cur = root;
                for key in &path[..path.len() - 1] {
                    self.charge_collection_key(key, cur.len())?;
                    let next = match cur.get(key) {
                        Some(Data::Map(sub)) => sub.clone(),
                        None => SharedMap::new(BTreeMap::new()),
                        Some(other) => {
                            return Err(type_err(span, &format!(
                                "`map-assoc-in` cannot traverse through non-map value '{}' at key '{}'",
                                other.format_preview(128),
                                key.format_preview(64)
                            )));
                        }
                    };
                    trail.push((cur, key.clone()));
                    cur = next;
                }
                let leaf_key = path[path.len() - 1].clone();
                self.charge_collection_key(&leaf_key, cur.len())?;
                let needed = if cur.strong_count() == 1 {
                    entry_bytes
                } else {
                    self.charge_work_steps(cur.len())?;
                    cur.len().saturating_add(1).saturating_mul(entry_bytes)
                };
                self.charge_bytes(needed)?;
                cur.make_mut().insert(leaf_key, val);
                while let Some((mut parent, key)) = trail.pop() {
                    self.charge_collection_key(&key, parent.len())?;
                    let needed = if parent.strong_count() == 1 {
                        entry_bytes
                    } else {
                        self.charge_work_steps(parent.len())?;
                        parent.len().saturating_add(1).saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    parent.make_mut().insert(key, Data::Map(cur));
                    cur = parent;
                }
                Ok(Data::Map(cur))
            }
            Builtin::MapDissoc => {
                let (key, m_data) = expect_tuple2(span, arg, "map-dissoc")?;
                let mut m = expect_map(span, m_data, "map-dissoc")?;
                self.charge_collection_key(&key, m.len())?;
                if m.contains_key(&key) {
                    if m.strong_count() > 1 {
                        self.charge_work_steps(m.len())?;
                        self.charge_bytes(
                            m.len()
                                .saturating_mul(core::mem::size_of::<Data>() * 2 + 24),
                        )?;
                    }
                    m.make_mut().remove(&key);
                }
                Ok(Data::Map(m))
            }
            Builtin::MapMerge => {
                let (r_data, l_data) = expect_tuple2(span, arg, "map-merge")?;
                let mut left = expect_map(span, l_data, "map-merge")?;
                let right = expect_map(span, r_data, "map-merge")?;
                if !right.is_empty() {
                    self.charge_work_steps(left.len().saturating_add(right.len()))?;
                    let merged_len = left.len().saturating_add(right.len());
                    for k in right.keys() {
                        self.charge_collection_key(k, merged_len)?;
                    }
                    let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                    let needed = if left.strong_count() == 1 {
                        right.len().saturating_mul(entry_bytes)
                    } else {
                        merged_len.saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    let target = left.make_mut();
                    if right.strong_count() == 1 {
                        for (k, v) in right.into_btree_map() {
                            target.insert(k, v);
                        }
                    } else {
                        for (k, v) in right.iter() {
                            target.insert(k.clone(), v.clone());
                        }
                    }
                }
                Ok(Data::Map(left))
            }
            Builtin::MapDeepMerge => {
                const MAX_DEEP_MERGE_DEPTH: usize = 256;
                let (ov_data, base_data) = expect_tuple2(span, arg, "deep-merge")?;
                let base_map = expect_map(span, base_data, "deep-merge")?;
                let ov_map = expect_map(span, ov_data, "deep-merge")?;
                if ov_map.is_empty() {
                    return Ok(Data::Map(base_map));
                }
                let entry_bytes = core::mem::size_of::<Data>() * 2 + 24;
                let drain_entries = |m: SharedMap| -> Vec<(Data, Data)> {
                    let mut entries: Vec<(Data, Data)> = if m.strong_count() == 1 {
                        m.into_btree_map().into_iter().collect()
                    } else {
                        m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
                    };
                    entries.reverse();
                    entries
                };
                let mut pending_work: usize = ov_map.len();
                let flush_work = |fiber: &mut Fiber, acc: &mut usize| -> Result<(), Trace> {
                    if *acc >= 64 {
                        let chunk = *acc - (*acc % 64);
                        *acc %= 64;
                        fiber.charge_work_steps(chunk)?;
                    }
                    Ok(())
                };
                flush_work(self, &mut pending_work)?;
                if ov_map.strong_count() > 1 {
                    self.charge_bytes(ov_map.len().saturating_mul(entry_bytes))?;
                }
                struct DeepMergeFrame {
                    base: SharedMap,
                    pending: Vec<(Data, Data)>,
                    parent_key: Option<Data>,
                }
                let mut stack = vec![DeepMergeFrame {
                    base: base_map,
                    pending: drain_entries(ov_map),
                    parent_key: None,
                }];
                loop {
                    let next_item = stack.last_mut().unwrap().pending.pop();
                    match next_item {
                        Some((k, ov_val)) => {
                            let base_len = stack.last().unwrap().base.len();
                            pending_work = pending_work.saturating_add(1);
                            flush_work(self, &mut pending_work)?;
                            self.charge_collection_key(&k, base_len)?;
                            let both_maps = matches!(
                                (stack.last().unwrap().base.get(&k), &ov_val),
                                (Some(Data::Map(_)), Data::Map(_))
                            );
                            if both_maps {
                                if stack.len() >= MAX_DEEP_MERGE_DEPTH {
                                    return Err(type_err(
                                        span,
                                        &format!(
                                            "`deep-merge` exceeded maximum nesting depth ({})",
                                            MAX_DEEP_MERGE_DEPTH
                                        ),
                                    ));
                                }
                                let sub_ov = match ov_val {
                                    Data::Map(m) => m,
                                    _ => unreachable!(),
                                };
                                if sub_ov.is_empty() {
                                    continue;
                                }
                                let cur_frame = stack.last_mut().unwrap();
                                // Extract `sub_base` cleanly: when `cur_frame.base` is uniquely
                                // owned, removing `k` preserves refcount == 1 for in-place CoW.
                                let sub_base = if cur_frame.base.strong_count() == 1 {
                                    match cur_frame.base.make_mut().remove(&k) {
                                        Some(Data::Map(m)) => m,
                                        _ => unreachable!(),
                                    }
                                } else {
                                    match cur_frame.base.get(&k) {
                                        Some(Data::Map(m)) => m.clone(),
                                        _ => unreachable!(),
                                    }
                                };
                                pending_work = pending_work.saturating_add(sub_ov.len());
                                flush_work(self, &mut pending_work)?;
                                if sub_ov.strong_count() > 1 {
                                    self.charge_bytes(sub_ov.len().saturating_mul(entry_bytes))?;
                                }
                                stack.push(DeepMergeFrame {
                                    base: sub_base,
                                    pending: drain_entries(sub_ov),
                                    parent_key: Some(k),
                                });
                            } else {
                                let cur_frame = stack.last_mut().unwrap();
                                let needed = if cur_frame.base.strong_count() == 1 {
                                    entry_bytes
                                } else {
                                    pending_work =
                                        pending_work.saturating_add(cur_frame.base.len());
                                    flush_work(self, &mut pending_work)?;
                                    cur_frame
                                        .base
                                        .len()
                                        .saturating_add(1)
                                        .saturating_mul(entry_bytes)
                                };
                                self.charge_bytes(needed)?;
                                cur_frame.base.make_mut().insert(k, ov_val);
                            }
                        }
                        None => {
                            let done = stack.pop().unwrap();
                            match done.parent_key {
                                Some(pk) => {
                                    let parent = stack.last_mut().unwrap();
                                    let needed = if parent.base.strong_count() == 1 {
                                        entry_bytes
                                    } else {
                                        pending_work =
                                            pending_work.saturating_add(parent.base.len());
                                        flush_work(self, &mut pending_work)?;
                                        parent
                                            .base
                                            .len()
                                            .saturating_add(1)
                                            .saturating_mul(entry_bytes)
                                    };
                                    self.charge_bytes(needed)?;
                                    parent.base.make_mut().insert(pk, Data::Map(done.base));
                                }
                                None => return Ok(Data::Map(done.base)),
                            }
                        }
                    }
                }
            }
            Builtin::MapHas => {
                let (key, m_data) = expect_tuple2(span, arg, "map-has")?;
                let m = expect_map(span, m_data, "map-has")?;
                self.charge_collection_key(&key, m.len())?;
                Ok(Data::Boolean(m.contains_key(&key)))
            }
            Builtin::MapCount => {
                let m = expect_map(span, arg, "map-count")?;
                Ok(Data::Integer(m.len() as i64))
            }
            Builtin::MapKeys => {
                let m = expect_map(span, arg, "map-keys")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(m.keys().cloned().collect()))
            }
            Builtin::MapVals => {
                let m = expect_map(span, arg, "map-vals")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(m.values().cloned().collect()))
            }
            Builtin::MapEntries => {
                let m = expect_map(span, arg, "map-entries")?;
                self.charge_work_steps(m.len())?;
                self.charge_bytes(m.len().saturating_mul(core::mem::size_of::<Data>() * 3))?;
                Ok(Data::list(
                    m.iter()
                        .map(|(k, v)| Data::tuple(vec![k.clone(), v.clone()]))
                        .collect(),
                ))
            }
            Builtin::SetEmpty => match arg {
                Data::Unit => Ok(Data::set(BTreeSet::new())),
                other => Err(type_err(span, &format!(
                    "`set-empty` expects `()`, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::SetFrom => match arg {
                Data::List(items) => {
                    self.charge_work_steps(items.len())?;
                    self.charge_bytes(
                        items
                            .len()
                            .saturating_mul(core::mem::size_of::<Data>() + 24),
                    )?;
                    let mut out = BTreeSet::new();
                    for item in items.into_vec() {
                        self.charge_collection_key(&item, out.len())?;
                        out.insert(item);
                    }
                    Ok(Data::set(out))
                }
                other => Err(type_err(span, &format!(
                    "`set-from` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::SetConj => {
                let (item, s_data) = expect_tuple2(span, arg, "set-conj")?;
                let mut s = expect_set(span, s_data, "set-conj")?;
                self.charge_collection_key(&item, s.len())?;
                if !s.contains(&item) {
                    let entry_bytes = core::mem::size_of::<Data>() + 24;
                    let needed = if s.strong_count() == 1 {
                        entry_bytes
                    } else {
                        self.charge_work_steps(s.len())?;
                        s.len().saturating_add(1).saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    s.make_mut().insert(item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetDisj => {
                let (item, s_data) = expect_tuple2(span, arg, "set-disj")?;
                let mut s = expect_set(span, s_data, "set-disj")?;
                self.charge_collection_key(&item, s.len())?;
                if s.contains(&item) {
                    if s.strong_count() > 1 {
                        self.charge_work_steps(s.len())?;
                        self.charge_bytes(
                            s.len().saturating_mul(core::mem::size_of::<Data>() + 24),
                        )?;
                    }
                    s.make_mut().remove(&item);
                }
                Ok(Data::Set(s))
            }
            Builtin::SetHas => {
                let (item, s_data) = expect_tuple2(span, arg, "set-has")?;
                let s = expect_set(span, s_data, "set-has")?;
                self.charge_collection_key(&item, s.len())?;
                Ok(Data::Boolean(s.contains(&item)))
            }
            Builtin::SetCount => {
                let s = expect_set(span, arg, "set-count")?;
                Ok(Data::Integer(s.len() as i64))
            }
            Builtin::SetUnion => {
                let (r_data, l_data) = expect_tuple2(span, arg, "set-union")?;
                let mut left = expect_set(span, l_data, "set-union")?;
                let right = expect_set(span, r_data, "set-union")?;
                if !right.is_empty() {
                    let merged_len = left.len().saturating_add(right.len());
                    self.charge_work_steps(merged_len)?;
                    for item in right.iter() {
                        self.charge_collection_key(item, merged_len)?;
                    }
                    let entry_bytes = core::mem::size_of::<Data>() + 24;
                    let needed = if left.strong_count() == 1 {
                        right.len().saturating_mul(entry_bytes)
                    } else {
                        merged_len.saturating_mul(entry_bytes)
                    };
                    self.charge_bytes(needed)?;
                    let target = left.make_mut();
                    if right.strong_count() == 1 {
                        for item in right.into_btree_set() {
                            target.insert(item);
                        }
                    } else {
                        for item in right.iter() {
                            target.insert(item.clone());
                        }
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetIntersect => {
                let (l_data, r_data) = expect_tuple2(span, arg, "set-intersect")?;
                let left = expect_set(span, l_data, "set-intersect")?;
                let right = expect_set(span, r_data, "set-intersect")?;
                let merged_len = left.len().saturating_add(right.len());
                self.charge_work_steps(merged_len)?;
                for item in left.iter() {
                    self.charge_collection_key(item, right.len())?;
                }
                for item in right.iter() {
                    self.charge_collection_key(item, left.len())?;
                }
                let cap = left.len().min(right.len());
                self.charge_bytes(cap.saturating_mul(core::mem::size_of::<Data>() + 24))?;
                let out: BTreeSet<Data> = left.0.intersection(&right.0).cloned().collect();
                Ok(Data::set(out))
            }
            Builtin::SetDiff => {
                let (r_data, l_data) = expect_tuple2(span, arg, "set-diff")?;
                let mut left = expect_set(span, l_data, "set-diff")?;
                let right = expect_set(span, r_data, "set-diff")?;
                if !right.is_empty() && !left.is_empty() {
                    self.charge_work_steps(left.len().saturating_add(right.len()))?;
                    for item in right.iter() {
                        self.charge_collection_key(item, left.len())?;
                    }
                    if left.strong_count() > 1 {
                        self.charge_bytes(
                            left.len()
                                .saturating_mul(core::mem::size_of::<Data>() + 24),
                        )?;
                    }
                    let target = left.make_mut();
                    for item in right.iter() {
                        target.remove(item);
                    }
                }
                Ok(Data::Set(left))
            }
            Builtin::SetToList => {
                let s = expect_set(span, arg, "set-to-list")?;
                self.charge_work_steps(s.len())?;
                self.charge_bytes(s.len().saturating_mul(core::mem::size_of::<Data>()))?;
                Ok(Data::list(s.iter().cloned().collect()))
            }
            Builtin::RecordKeys => match arg {
                Data::Record(rec) => {
                    if rec.opaque().is_some() {
                        return Err(type_err(
                            span,
                            &format!(
                                "`record-keys` cannot inspect opaque record '{}'",
                                Data::Record(rec).format_preview(128)
                            ),
                        ));
                    }
                    self.charge_work_steps(rec.len())?;
                    self.charge_bytes(rec.len().saturating_mul(core::mem::size_of::<Data>() + 16))?;
                    Ok(Data::list(rec.keys().map(Data::string).collect()))
                }
                other => Err(type_err(span, &format!(
                    "`record-keys` expects a Record, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::RecordHas => {
                let (k_data, r_data) = expect_tuple2(span, arg, "record-has")?;
                let key = expect_str_ref(span, &k_data, "record-has")?;
                match r_data {
                    Data::Record(rec) => {
                        if rec.opaque().is_some() {
                            return Err(type_err(
                                span,
                                &format!(
                                    "`record-has` cannot inspect opaque record '{}'",
                                    Data::Record(rec).format_preview(128)
                                ),
                            ));
                        }
                        Ok(Data::Boolean(rec.contains_key(key)))
                    }
                    other => Err(type_err(span, &format!(
                        "`record-has` expects a Record, found '{}'",
                        other.format_preview(256)
                    ))),
                }
            }
            Builtin::RecordToMap => match arg {
                Data::Record(rec) => {
                    if rec.opaque().is_some() {
                        return Err(type_err(
                            span,
                            &format!(
                                "`record-to-map` cannot inspect opaque record '{}'",
                                Data::Record(rec).format_preview(128)
                            ),
                        ));
                    }
                    self.charge_work_steps(rec.len())?;
                    self.charge_bytes(rec.len().saturating_mul(core::mem::size_of::<Data>() + 32))?;
                    let mut out = BTreeMap::new();
                    for (k, v) in rec.iter() {
                        out.insert(Data::string(k.clone()), v.clone());
                    }
                    Ok(Data::map(out))
                }
                other => Err(type_err(span, &format!(
                    "`record-to-map` expects a Record, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::RecordMerge => {
                let (override_data, base_data) = expect_tuple2(span, arg, "record-merge")?;
                match (override_data, base_data) {
                    (Data::Record(ovr), Data::Record(base)) => {
                        if ovr.opaque().is_some() {
                            return Err(type_err(
                                span,
                                &format!(
                                    "`record-merge` cannot merge opaque record '{}'",
                                    Data::Record(ovr).format_preview(128)
                                ),
                            ));
                        }
                        if base.opaque().is_some() {
                            return Err(type_err(
                                span,
                                &format!(
                                    "`record-merge` cannot merge opaque record '{}'",
                                    Data::Record(base).format_preview(128)
                                ),
                            ));
                        }
                        let total = base.len().saturating_add(ovr.len());
                        self.charge_work_steps(total)?;
                        self.charge_bytes(total.saturating_mul(core::mem::size_of::<Data>() + 24))?;
                        let mut out = BTreeMap::new();
                        for (k, v) in base.iter() {
                            out.insert(k.clone(), v.clone());
                        }
                        for (k, v) in ovr.iter() {
                            out.insert(k.clone(), v.clone());
                        }
                        Ok(Data::record(out))
                    }
                    (ovr, base) => Err(type_err(span, &format!(
                        "`record-merge` expects two Records, found '{}' and '{}'",
                        ovr.format_preview(128),
                        base.format_preview(128)
                    ))),
                }
            }
            Builtin::ListGet => {
                let (idx_data, list_data) = expect_tuple2(span, arg, "list-get")?;
                let idx = expect_int(span, idx_data, "list-get")?;
                let items = expect_list(span, list_data, "list-get")?;
                match usize::try_from(idx)
                    .ok()
                    .and_then(|i| items.as_slice().get(i))
                {
                    Some(val) => Ok(Data::label("Some", val.clone())),
                    None => Ok(Data::label("None", Data::Unit)),
                }
            }
            Builtin::ListSlice => {
                let (start_data, end_data, list_data) = expect_tuple3(span, arg, "list-slice")?;
                let start = usize::try_from(expect_int(span, start_data, "list-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let end = usize::try_from(expect_int(span, end_data, "list-slice")?.max(0))
                    .unwrap_or(usize::MAX);
                let xs = expect_list(span, list_data, "list-slice")?;
                let len = xs.len();
                let start = start.min(len);
                let end = end.min(len).max(start);
                let (copied_elems, alloc_bytes) = xs.slice_alloc_cost(start, end);
                if copied_elems > 0 {
                    self.charge_work_steps(copied_elems)?;
                }
                if alloc_bytes > 0 {
                    self.charge_bytes(alloc_bytes)?;
                }
                let (sliced, actual_copied, actual_bytes) = xs.slice_with_alloc(start, end);
                debug_assert_eq!((copied_elems, alloc_bytes), (actual_copied, actual_bytes));
                Ok(Data::List(sliced))
            }
            Builtin::ListSet => {
                let (idx_data, val, list_data) = expect_tuple3(span, arg, "list-set")?;
                let idx = expect_int(span, idx_data, "list-set")?;
                let mut xs = expect_list(span, list_data, "list-set")?;
                let Ok(i) = usize::try_from(idx) else {
                    return Ok(Data::label("None", Data::Unit));
                };
                if i >= xs.len() {
                    return Ok(Data::label("None", Data::Unit));
                }
                match xs.set_at_if_unique(i, val) {
                    Ok(()) => Ok(Data::label("Some", Data::List(xs))),
                    Err(val) => {
                        self.charge_work_steps(xs.len())?;
                        self.charge_bytes(
                            xs.len().saturating_mul(core::mem::size_of::<Data>()),
                        )?;
                        let mut v = xs.as_slice().to_vec();
                        v[i] = val;
                        Ok(Data::label("Some", Data::list(v)))
                    }
                }
            }
            Builtin::ListReverse => match arg {
                Data::List(mut list) => {
                    self.charge_work_steps(list.len())?;
                    if !list.is_unique_owned() {
                        self.charge_bytes(list.len().saturating_mul(core::mem::size_of::<Data>()))?;
                    }
                    list.reverse_in_place();
                    Ok(Data::List(list))
                }
                other => Err(type_err(span, &format!(
                    "`list-reverse` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            Builtin::ListLen => match arg {
                Data::List(list) => Ok(Data::Integer(list.len() as i64)),
                other => Err(type_err(span, &format!(
                    "`list-len` expects a List, found '{}'",
                    other.format_preview(256)
                ))),
            },
            _ => unreachable!("non-collection builtin routed to collections"),
        }
    }
}

#[cfg(test)]
mod list_slice_and_set_tests {
    use super::*;
    use crate::{
        common::{lambda::Lambda, Closure, Source},
        compile_with_prelude_checked, Host,
    };

    fn eval_checked(src: &str) -> Data {
        let (closure, _) = compile_with_prelude_checked(Source::source(src))
            .expect("source should typecheck and compile");
        Fiber::init(closure).eval().expect("program should evaluate")
    }

    #[test]
    fn list_slice_semantics_clamping_chaining_and_zero_copy_step_budget() {
        let src = r#"
xs = [10, 20, 30, 40, 50, 60]
a = list-slice 1 4 xs
b = list-slice (-5) 2 xs
c = list-slice 4 2 xs
d = list-slice 2 99 xs
e = list-slice 10 20 xs
f = list-slice 1 3 a
;; Pattern matching `[h, ..t]` on a dual-ended slice must respect the end bound
p = match a do
    | [h, ..t] -> (h, t, list-len t)
    | _ -> (0, [], 0)
end
;; Reversing and concatenating a slice must not corrupt the parent list
rev-a = list-reverse a
cat-a = a ++ [99]
(a, b, c, d, e, f, p, rev-a, cat-a, xs)
"#;
        let out = eval_checked(src);
        assert_eq!(
            out,
            Data::tuple(vec![
                Data::list(vec![Data::Integer(20), Data::Integer(30), Data::Integer(40)]),
                Data::list(vec![Data::Integer(10), Data::Integer(20)]),
                Data::list(vec![]),
                Data::list(vec![
                    Data::Integer(30),
                    Data::Integer(40),
                    Data::Integer(50),
                    Data::Integer(60),
                ]),
                Data::list(vec![]),
                Data::list(vec![Data::Integer(30), Data::Integer(40)]),
                Data::tuple(vec![
                    Data::Integer(20),
                    Data::list(vec![Data::Integer(30), Data::Integer(40)]),
                    Data::Integer(2),
                ]),
                Data::list(vec![Data::Integer(40), Data::Integer(30), Data::Integer(20)]),
                Data::list(vec![
                    Data::Integer(20),
                    Data::Integer(30),
                    Data::Integer(40),
                    Data::Integer(99),
                ]),
                Data::list(vec![
                    Data::Integer(10),
                    Data::Integer(20),
                    Data::Integer(30),
                    Data::Integer(40),
                    Data::Integer(50),
                    Data::Integer(60),
                ]),
            ])
        );

        // Zero-copy O(1) `list-slice` charges 0 element work steps and 0 bytes.
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(10)
            .with_memory_budget(64);
        let big = Data::list((0..10_000i64).map(Data::Integer).collect());
        let span = Span::point(&Source::source(""), 0);
        let sliced = fiber
            .call_builtin_collections(
                Builtin::ListSlice,
                Data::tuple(vec![Data::Integer(1000), Data::Integer(6000), big.clone()]),
                &span,
            )
            .expect("zero-copy O(1) list-slice should consume zero steps and bytes");
        assert_eq!(fiber.remaining_step_budget(), Some(10));
        assert_eq!(fiber.remaining_memory_budget(), Some(64));
        if let (Data::List(orig_ls), Data::List(sl_ls)) = (&big, &sliced) {
            assert_eq!(sl_ls.len(), 5000);
            assert_eq!(sl_ls.backing_ptr(), orig_ls.backing_ptr());
        } else {
            panic!("expected Data::List");
        }

        // Compaction slice (<= 1/4 of >= 128 backing) pre-charges memory budget cleanly before allocating.
        let mut tight_mem = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(1_000)
            .with_memory_budget(512);
        let err = tight_mem
            .call_builtin_collections(
                Builtin::ListSlice,
                Data::tuple(vec![Data::Integer(0), Data::Integer(500), big.clone()]),
                &span,
            )
            .expect_err("compacting 500 elements must exceed 512-byte memory budget");
        assert!(err.to_string().contains("Memory budget") || err.to_string().contains("Resource"));
        assert_eq!(tight_mem.remaining_memory_budget(), Some(512));

        // Tight step budget rejects compaction before touching the memory budget or allocating.
        let mut tight_steps = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(2)
            .with_memory_budget(64 * 1024);
        let step_err = tight_steps
            .call_builtin_collections(
                Builtin::ListSlice,
                Data::tuple(vec![Data::Integer(0), Data::Integer(500), big.clone()]),
                &span,
            )
            .expect_err("compacting 500 elements must exceed 2-step work budget");
        assert!(step_err.to_string().contains("Budget") || step_err.to_string().contains("budget"));
        assert_eq!(tight_steps.remaining_memory_budget(), Some(64 * 1024));

        // Compaction slice with sufficient budget materializes fresh owned backing and charges exact cost.
        let expected_cost = match &big {
            Data::List(ls) => ls.slice_alloc_cost(10, 110),
            _ => unreachable!(),
        };
        assert_eq!(expected_cost, (100, 100 * core::mem::size_of::<Data>()));
        let mut ok_mem = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(10_000)
            .with_memory_budget(64 * 1024);
        let compacted = ok_mem
            .call_builtin_collections(
                Builtin::ListSlice,
                Data::tuple(vec![Data::Integer(10), Data::Integer(110), big.clone()]),
                &span,
            )
            .expect("compaction slice should fit inside 64 KiB budget");
        assert_eq!(
            ok_mem.remaining_memory_budget(),
            Some(64 * 1024 - expected_cost.1)
        );
        if let (Data::List(orig_ls), Data::List(comp_ls)) = (&big, &compacted) {
            assert_eq!(comp_ls.len(), 100);
            assert_ne!(comp_ls.backing_ptr(), orig_ls.backing_ptr());
            assert!(comp_ls.is_unique_owned());
        } else {
            panic!("expected Data::List");
        }
    }

    #[test]
    fn list_set_fbip_cow_bounds_slices_and_budget() {
        let src = r#"
xs = [1, 2, 3, 4]
ok1 = list-set 1 20 xs
neg = list-set (-1) 99 xs
oob = list-set 4 99 xs
empty-set = list-set 0 1 []
;; `list-set` on a `list-slice` view detaches cleanly without mutating parent
view = list-slice 1 3 xs
view-upd = list-set 0 77 view
(ok1, neg, oob, empty-set, view, view-upd, xs)
"#;
        let out = eval_checked(src);
        assert_eq!(
            out,
            Data::tuple(vec![
                Data::label(
                    "Some",
                    Data::list(vec![
                        Data::Integer(1),
                        Data::Integer(20),
                        Data::Integer(3),
                        Data::Integer(4),
                    ]),
                ),
                Data::label("None", Data::Unit),
                Data::label("None", Data::Unit),
                Data::label("None", Data::Unit),
                Data::list(vec![Data::Integer(2), Data::Integer(3)]),
                Data::label("Some", Data::list(vec![Data::Integer(77), Data::Integer(3)])),
                Data::list(vec![
                    Data::Integer(1),
                    Data::Integer(2),
                    Data::Integer(3),
                    Data::Integer(4),
                ]),
            ])
        );

        let span = Span::point(&Source::source(""), 0);

        // 1. Unique owned list mutates in-place in O(1) with 0 step and 0 byte charge.
        let mut fbip_fiber = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(5)
            .with_memory_budget(16);
        let unique = ListSlice::new((0..4096i64).map(Data::Integer).collect());
        let orig_ptr = unique.backing_ptr();
        let res = fbip_fiber
            .call_builtin_collections(
                Builtin::ListSet,
                Data::tuple(vec![Data::Integer(100), Data::Integer(-7), Data::List(unique)]),
                &span,
            )
            .expect("unique FBIP list-set must succeed in O(1) under tiny budget");
        assert_eq!(fbip_fiber.remaining_step_budget(), Some(5));
        assert_eq!(fbip_fiber.remaining_memory_budget(), Some(16));
        match res {
            Data::Label(lbl) if lbl.0 == "Some" => match &lbl.1 {
                Data::List(ls) => {
                    assert_eq!(ls.backing_ptr(), orig_ptr);
                    assert_eq!(ls.as_slice()[100], Data::Integer(-7));
                }
                other => panic!("expected List inside Some, got {:?}", other),
            },
            other => panic!("expected Some(List), got {:?}", other),
        }

        // 2. Shared list (`strong_count > 1`) charges memory/step budget before copying.
        let shared = Data::list((0..4096i64).map(Data::Integer).collect());
        let mut cow_tight = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_memory_budget(1024);
        let cow_err = cow_tight
            .call_builtin_collections(
                Builtin::ListSet,
                Data::tuple(vec![Data::Integer(5), Data::Integer(99), shared.clone()]),
                &span,
            )
            .expect_err("shared 4096-element list-set must trip 1 KiB memory budget");
        assert!(
            cow_err.to_string().contains("Memory budget")
                || cow_err.to_string().contains("Resource")
        );

        // Out-of-bounds on a shared large list returns `None` with 0 budget charge.
        let mut oob_tight = Fiber::init(Closure::wrap(Arc::new(Lambda::empty())))
            .with_step_budget(1)
            .with_memory_budget(1);
        let oob_res = oob_tight
            .call_builtin_collections(
                Builtin::ListSet,
                Data::tuple(vec![Data::Integer(4096), Data::Integer(99), shared.clone()]),
                &span,
            )
            .expect("OOB list-set must return None without charging copy budget");
        assert_eq!(oob_res, Data::label("None", Data::Unit));
        assert_eq!(oob_tight.remaining_step_budget(), Some(1));
        assert_eq!(oob_tight.remaining_memory_budget(), Some(1));

        // 3. End-to-end FBIP loop mutating a 1,500-element list 1,500 times fits in a tight
        //    512 KiB budget (a copying implementation would require ~54 MiB).
        let fbip_loop = r#"
build = (n, acc) -> if n == 0 do acc else build (n - 1, [..acc, 0]) end
fill = (i, xs) -> if i == 0 do xs else
    match list-set (i - 1) (i * 2) xs do
        | Some next -> fill (i - 1, next)
        | None -> []
    end
end
res = fill (1500, build (1500, []))
(list-len res, list-get 0 res, list-get 1499 res)
"#;
        let mut host = Host::sandbox(2_000_000).with_memory_budget(512 * 1024);
        let loop_val = host
            .eval_str(fbip_loop)
            .expect("1500-step FBIP list-set loop should stay well inside 512 KiB budget");
        assert_eq!(
            loop_val,
            Data::tuple(vec![
                Data::Integer(1500),
                Data::label("Some", Data::Integer(2)),
                Data::label("Some", Data::Integer(3000)),
            ])
        );
    }

    #[test]
    fn list_builtins_hm_type_inference_and_currying() {
        let src = r#"
slice-mid :: List[Int] -> List[Int]
slice-mid = list-slice 1 3
set-head :: Int -> List[Int] -> Option[List[Int]]
set-head = list-set 0
a = slice-mid [10, 20, 30, 40]
b = set-head 99 a
(a, b)
"#;
        let (closure, inferred) = compile_with_prelude_checked(Source::source(src))
            .expect("list-slice and list-set annotations and currying must typecheck");
        assert_eq!(inferred.to_string(), "(List[Int], Option[List[Int]])");
        let val = Fiber::init(closure).eval().expect("program should run");
        assert_eq!(
            val,
            Data::tuple(vec![
                Data::list(vec![Data::Integer(20), Data::Integer(30)]),
                Data::label(
                    "Some",
                    Data::list(vec![Data::Integer(99), Data::Integer(30)]),
                ),
            ])
        );
    }
}
