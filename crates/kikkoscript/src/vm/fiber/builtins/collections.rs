use crate::{
    common::{
        Builtin, Data, SharedMap,
        Span,
    },
    compat::*,
    vm::trace::Trace,
};

use super::helpers::{expect_int, expect_map, expect_set, expect_str_ref, expect_tuple2, expect_tuple3, type_err};
use crate::vm::fiber::Fiber;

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
                    Data::Record(rec) => Ok(Data::Boolean(rec.contains_key(key))),
                    other => Err(type_err(span, &format!(
                        "`record-has` expects a Record, found '{}'",
                        other.format_preview(256)
                    ))),
                }
            }
            Builtin::RecordToMap => match arg {
                Data::Record(rec) => {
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
                match list_data {
                    Data::List(items) => {
                        match usize::try_from(idx)
                            .ok()
                            .and_then(|i| items.as_slice().get(i))
                        {
                            Some(val) => Ok(Data::label("Some", val.clone())),
                            None => Ok(Data::label("None", Data::Unit)),
                        }
                    }
                    other => Err(type_err(span, &format!(
                        "`list-get` expects a List, found '{}'",
                        other.format_preview(256)
                    ))),
                }
            }
            Builtin::ListReverse => match arg {
                Data::List(mut list) => {
                    self.charge_work_steps(list.len())?;
                    if list.offset() > 0 || list.strong_count() > 1 {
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
