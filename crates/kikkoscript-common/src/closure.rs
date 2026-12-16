use alloc::{
    sync::{Arc, Weak},
    vec,
    vec::Vec,
};
use core::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use crate::{
    data::Data,
    lambda::Lambda,
    sync::{lock_unpoisoned, Lock},
};

static NEXT_UPVALUE_ID: AtomicU64 = AtomicU64::new(1);
static NEXT_REC_GROUP_ID: AtomicU64 = AtomicU64::new(1);

/// Heap-allocated capture cell carrying a deterministic monotonic [`u64`] ID
/// so [`Upvalue`] ordering never depends on ASLR heap addresses.
#[derive(Debug)]
pub struct UpvalueCell {
    id: u64,
    pub slot: Lock<Option<Data>>,
}

impl UpvalueCell {
    pub fn new(initial: Option<Data>) -> Arc<Self> {
        Arc::new(UpvalueCell {
            id: NEXT_UPVALUE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            slot: Lock::new(initial),
        })
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.id
    }
}

/// Shared slot table owning a set of mutually recursive closures (e.g.
/// `even`/`odd`).
///
/// External handles to any closure in the group hold a strong `Arc<RecGroup>`
/// inside [`Closure::rec_groups`]. Intra-group captures between siblings hold a
/// [`Upvalue::WeakGroup`] (`Weak<RecGroup>`), and the closures stored inside
/// `slots` have their own `Arc<RecGroup>` stripped so the group never owns
/// itself. When the last external reference drops, the entire cycle frees
/// deterministically with zero leaked memory.
#[derive(Debug)]
pub struct RecGroup {
    id: u64,
    pub slots: Lock<Vec<Option<Data>>>,
}

impl RecGroup {
    pub fn new(size: usize) -> Arc<RecGroup> {
        Arc::new(RecGroup {
            id: NEXT_REC_GROUP_ID.fetch_add(1, AtomicOrdering::Relaxed),
            slots: Lock::new(vec![None; size]),
        })
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.id
    }

    /// Stores `data` into `slot`, recursively stripping any strong reference
    /// back to `self_arc` (including closures nested inside records, tuples,
    /// lists, and labels) so `RecGroup` remains strictly acyclical.
    /// Drops any replaced value *after* releasing the lock guard so custom
    /// `Drop` hooks cannot re-enter the same `Lock`.
    pub fn store_stripped(self_arc: &Arc<RecGroup>, slot: usize, mut data: Data) {
        let mut budget = 16_384usize;
        Self::strip_rec_group(&mut data, self_arc, 0, &mut budget);
        let old = {
            let mut guard = lock_unpoisoned(&self_arc.slots);
            core::mem::replace(&mut guard[slot], Some(data))
        };
        drop(old);
    }

    fn strip_rec_group(
        data: &mut Data,
        self_arc: &Arc<RecGroup>,
        depth: usize,
        budget: &mut usize,
    ) {
        if depth > 64 || *budget == 0 {
            return;
        }
        *budget -= 1;
        match data {
            Data::Closure(closure) => {
                closure.rec_groups.retain(|g| !Arc::ptr_eq(g, self_arc));
                for arg in &mut closure.partial_args {
                    Self::strip_rec_group(arg, self_arc, depth + 1, budget);
                }
            }
            Data::Label(lbl) => {
                let mut inner = lbl.1.clone();
                Self::strip_rec_group(&mut inner, self_arc, depth + 1, budget);
                *data = Data::label(lbl.0.clone(), inner);
            }
            Data::Tuple(elems) => {
                let mut v = elems.to_vec();
                for item in &mut v {
                    Self::strip_rec_group(item, self_arc, depth + 1, budget);
                }
                *data = Data::tuple(v);
            }
            Data::List(items) => {
                let mut v = items.to_vec();
                for item in &mut v {
                    Self::strip_rec_group(item, self_arc, depth + 1, budget);
                }
                *data = Data::list(v);
            }
            Data::Record(rec) => {
                let mut map = alloc::collections::BTreeMap::new();
                for (k, v) in rec.iter() {
                    let mut cloned = v.clone();
                    Self::strip_rec_group(&mut cloned, self_arc, depth + 1, budget);
                    map.insert(k.clone(), cloned);
                }
                *data = Data::record(map);
            }
            Data::Map(entries) => {
                let mut map = alloc::collections::BTreeMap::new();
                for (k, v) in entries.iter() {
                    let mut kc = k.clone();
                    let mut vc = v.clone();
                    Self::strip_rec_group(&mut kc, self_arc, depth + 1, budget);
                    Self::strip_rec_group(&mut vc, self_arc, depth + 1, budget);
                    map.insert(kc, vc);
                }
                *data = Data::map(map);
            }
            Data::Set(items) => {
                let mut set = alloc::collections::BTreeSet::new();
                for item in items.iter() {
                    let mut ic = item.clone();
                    Self::strip_rec_group(&mut ic, self_arc, depth + 1, budget);
                    set.insert(ic);
                }
                *data = Data::set(set);
            }
            Data::PartialBuiltin(pb) => {
                let mut args = pb.0.args.clone();
                for item in &mut args {
                    Self::strip_rec_group(item, self_arc, depth + 1, budget);
                }
                *data = Data::partial_builtin(pb.0.builtin, args);
            }
            _ => {}
        }
    }

    /// Loads `slot`, recursively attaching a strong ownership handle to
    /// `self_arc` on any returned `Data::Closure` (including inside containers)
    /// so the caller keeps the group alive for as long as the closure remains
    /// reachable.
    pub fn load_with_owner(self_arc: &Arc<RecGroup>, slot: usize) -> Option<Data> {
        let mut data = lock_unpoisoned(&self_arc.slots)[slot].clone()?;
        let mut budget = 16_384usize;
        Self::retain_rec_group_in_data(&mut data, self_arc, 0, &mut budget);
        Some(data)
    }

    fn retain_rec_group_in_data(
        data: &mut Data,
        self_arc: &Arc<RecGroup>,
        depth: usize,
        budget: &mut usize,
    ) {
        if depth > 64 || *budget == 0 {
            return;
        }
        *budget -= 1;
        match data {
            Data::Closure(closure) => {
                closure.retain_rec_group(Arc::clone(self_arc));
                for arg in &mut closure.partial_args {
                    Self::retain_rec_group_in_data(arg, self_arc, depth + 1, budget);
                }
            }
            Data::Label(lbl) => {
                let mut inner = lbl.1.clone();
                Self::retain_rec_group_in_data(&mut inner, self_arc, depth + 1, budget);
                *data = Data::label(lbl.0.clone(), inner);
            }
            Data::Tuple(elems) => {
                let mut v = elems.to_vec();
                for item in &mut v {
                    Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                }
                *data = Data::tuple(v);
            }
            Data::List(items) => {
                let mut v = items.to_vec();
                for item in &mut v {
                    Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                }
                *data = Data::list(v);
            }
            Data::Record(rec) => {
                let mut map = alloc::collections::BTreeMap::new();
                for (k, v) in rec.iter() {
                    let mut cloned = v.clone();
                    Self::retain_rec_group_in_data(&mut cloned, self_arc, depth + 1, budget);
                    map.insert(k.clone(), cloned);
                }
                *data = Data::record(map);
            }
            Data::Map(entries) => {
                let mut map = alloc::collections::BTreeMap::new();
                for (k, v) in entries.iter() {
                    let mut kc = k.clone();
                    let mut vc = v.clone();
                    Self::retain_rec_group_in_data(&mut kc, self_arc, depth + 1, budget);
                    Self::retain_rec_group_in_data(&mut vc, self_arc, depth + 1, budget);
                    map.insert(kc, vc);
                }
                *data = Data::map(map);
            }
            Data::Set(items) => {
                let mut set = alloc::collections::BTreeSet::new();
                for item in items.iter() {
                    let mut ic = item.clone();
                    Self::retain_rec_group_in_data(&mut ic, self_arc, depth + 1, budget);
                    set.insert(ic);
                }
                *data = Data::set(set);
            }
            Data::PartialBuiltin(pb) => {
                let mut args = pb.0.args.clone();
                for item in &mut args {
                    Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                }
                *data = Data::partial_builtin(pb.0.builtin, args);
            }
            _ => {}
        }
    }
}

/// A captured variable slot held by a [`Closure`].
#[derive(Debug, Clone)]
pub enum Upvalue {
    /// Standard mutable/immutable capture cell.
    Strong(Arc<UpvalueCell>),
    /// Cycle-free weak back-edge into a mutually recursive [`RecGroup`].
    WeakGroup {
        group: Weak<RecGroup>,
        group_id: u64,
        slot: usize,
    },
}

impl Upvalue {
    /// Reads the current value from this upvalue, returning `None` if a hoisted
    /// binding has not yet been initialized or its [`RecGroup`] was already
    /// dropped.
    pub fn load(&self) -> Option<Data> {
        match self {
            Upvalue::Strong(cell) => lock_unpoisoned(&cell.slot).clone(),
            Upvalue::WeakGroup { group, slot, .. } => {
                let strong = group.upgrade()?;
                RecGroup::load_with_owner(&strong, *slot)
            }
        }
    }

    /// Writes `data` into this upvalue, dropping any previous value *after*
    /// releasing the lock guard.
    pub fn store(&self, data: Data) {
        match self {
            Upvalue::Strong(cell) => {
                let old = {
                    let mut guard = lock_unpoisoned(&cell.slot);
                    guard.replace(data)
                };
                drop(old);
            }
            Upvalue::WeakGroup { group, slot, .. } => {
                if let Some(strong) = group.upgrade() {
                    RecGroup::store_stripped(&strong, *slot, data);
                }
            }
        }
    }
}

impl PartialEq for Upvalue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == core::cmp::Ordering::Equal
    }
}

impl Eq for Upvalue {}

impl Ord for Upvalue {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        match (self, other) {
            (Upvalue::Strong(a), Upvalue::Strong(b)) => a.id().cmp(&b.id()),
            (Upvalue::Strong(_), Upvalue::WeakGroup { .. }) => Ordering::Less,
            (Upvalue::WeakGroup { .. }, Upvalue::Strong(_)) => Ordering::Greater,
            (
                Upvalue::WeakGroup {
                    group_id: ga,
                    slot: sa,
                    ..
                },
                Upvalue::WeakGroup {
                    group_id: gb,
                    slot: sb,
                    ..
                },
            ) => ga.cmp(gb).then_with(|| sa.cmp(sb)),
        }
    }
}

impl PartialOrd for Upvalue {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Wraps a `Lambda` with some scope context.
/// Each closure is unique when constructed,
/// Because it depends on the surrounding environment it was constructed in.
/// It holds a set of references to variables it captures.
#[derive(Debug, Clone)]
pub struct Closure {
    pub lambda: Arc<Lambda>,
    pub captures: Vec<Upvalue>,
    /// Strong ownership handles to any [`RecGroup`]s referenced weakly by this
    /// closure (empty for non-recursive closures, so zero allocation overhead).
    pub rec_groups: Vec<Arc<RecGroup>>,
    /// Arguments accumulated by partial application of a multi-argument lambda
    /// (`partial_args.len() < lambda.arity`). Empty for normal closures (zero
    /// heap allocation).
    pub partial_args: Vec<Data>,
}

impl PartialEq for Closure {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.lambda, &other.lambda) || *self.lambda == *other.lambda)
            && self.captures == other.captures
            && self.partial_args == other.partial_args
    }
}

impl Eq for Closure {}

impl Ord for Closure {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        let lam_cmp = if Arc::ptr_eq(&self.lambda, &other.lambda) {
            core::cmp::Ordering::Equal
        } else {
            self.lambda.cmp(&other.lambda)
        };
        lam_cmp
            .then_with(|| self.captures.cmp(&other.captures))
            .then_with(|| self.partial_args.cmp(&other.partial_args))
    }
}

impl PartialOrd for Closure {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Closure {
    /// Constructs a new `Closure` by wrapping a `Lambda`.
    /// This closure has no captured variables when constructed.
    pub fn wrap(lambda: Arc<Lambda>) -> Closure {
        Closure {
            lambda,
            captures: vec![],
            rec_groups: vec![],
            partial_args: vec![],
        }
    }

    /// Ensures `group` is retained in `self.rec_groups` (deduplicated by
    /// pointer identity).
    pub fn retain_rec_group(&mut self, group: Arc<RecGroup>) {
        if !self.rec_groups.iter().any(|g| Arc::ptr_eq(g, &group)) {
            self.rec_groups.push(group);
        }
    }
}

impl Drop for Closure {
    fn drop(&mut self) {
        let mut pending = core::mem::take(&mut self.partial_args);
        for up in core::mem::take(&mut self.captures) {
            if let Upvalue::Strong(cell) = up {
                if Arc::strong_count(&cell) == 1 {
                    if let Some(inner) = lock_unpoisoned(&cell.slot).take() {
                        pending.push(inner);
                    }
                }
            }
        }
        for group in core::mem::take(&mut self.rec_groups) {
            if Arc::strong_count(&group) == 1 {
                let mut guard = lock_unpoisoned(&group.slots);
                for slot in guard.iter_mut() {
                    if let Some(inner) = slot.take() {
                        pending.push(inner);
                    }
                }
            }
        }
        if !pending.is_empty() {
            crate::data::drain_drop_stack(pending);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::boxed::Box;

    #[test]
    fn rec_group_drops_without_leaking_mutual_closures() {
        let l1 = Arc::new(Lambda::empty());
        let l2 = Arc::new(Lambda::empty());
        let w1 = Arc::downgrade(&l1);
        let w2 = Arc::downgrade(&l2);

        let group = RecGroup::new(2);
        let mut c1 = Closure::wrap(l1);
        c1.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&group),
            group_id: group.id(),
            slot: 1,
        });
        let mut c2 = Closure::wrap(l2);
        c2.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&group),
            group_id: group.id(),
            slot: 0,
        });

        RecGroup::store_stripped(&group, 0, Data::Closure(Box::new(c1)));
        RecGroup::store_stripped(&group, 1, Data::Closure(Box::new(c2)));

        let external = RecGroup::load_with_owner(&group, 0).unwrap();
        drop(group);

        // External handle holds a clone of `c1`'s `Arc<Lambda>` (count 2) and
        // keeps `group` alive, which holds `c2`'s `Arc<Lambda>` (count 1).
        assert_eq!(w1.strong_count(), 2);
        assert_eq!(w2.strong_count(), 1);

        // Dropping the external handle frees the entire cycle immediately.
        drop(external);
        assert_eq!(w1.strong_count(), 0);
        assert_eq!(w2.strong_count(), 0);
    }
}
