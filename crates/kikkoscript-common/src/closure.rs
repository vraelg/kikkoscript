use alloc::{
    sync::{Arc, Weak},
    vec,
    vec::Vec,
};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering as AtomicOrdering};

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
    mutable: AtomicBool,
    #[doc(hidden)]
    pub slot: Lock<Option<Data>>,
}

impl UpvalueCell {
    pub fn new(initial: Option<Data>) -> Arc<Self> {
        Arc::new(UpvalueCell {
            id: NEXT_UPVALUE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            mutable: AtomicBool::new(false),
            slot: Lock::new(initial),
        })
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.id
    }

    /// Returns `true` if this capture cell has been marked mutable via static
    /// bytecode analysis or runtime overwrite/mutation.
    #[inline]
    pub fn is_mutable(&self) -> bool {
        self.mutable.load(AtomicOrdering::Acquire)
    }

    /// Permanently marks this capture cell as mutable so parallel safety checks
    /// reject any read-only `LoadCap` closure aliasing it.
    #[inline]
    pub fn mark_mutable(&self) {
        self.mutable.store(true, AtomicOrdering::Release);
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
    mutable: AtomicBool,
    #[doc(hidden)]
    pub slots: Lock<Vec<Option<Data>>>,
}

impl RecGroup {
    pub fn new(size: usize) -> Arc<RecGroup> {
        Arc::new(RecGroup {
            id: NEXT_REC_GROUP_ID.fetch_add(1, AtomicOrdering::Relaxed),
            mutable: AtomicBool::new(false),
            slots: Lock::new(vec![None; size]),
        })
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.id
    }

    /// Returns `true` if any slot of this recursive group has been marked
    /// mutable via static bytecode analysis or runtime overwrite/mutation.
    #[inline]
    pub fn is_mutable(&self) -> bool {
        self.mutable.load(AtomicOrdering::Acquire)
    }

    /// Permanently marks this recursive group as mutable so parallel safety
    /// checks reject any closure aliasing it.
    #[inline]
    pub fn mark_mutable(&self) {
        self.mutable.store(true, AtomicOrdering::Release);
    }

    /// Stores `data` into `slot`, recursively stripping any strong reference
    /// back to `self_arc` (including closures nested inside records, tuples,
    /// lists, and labels) so `RecGroup` remains strictly acyclical.
    /// Drops any replaced value *after* releasing the lock guard so custom
    /// `Drop` hooks cannot re-enter the same `Lock`.
    pub fn store_stripped(self_arc: &Arc<RecGroup>, slot: usize, mut data: Data) {
        let mut scan_budget = 16_384usize;
        if Self::contains_closure(&data, 0, &mut scan_budget) {
            let mut budget = 16_384usize;
            Self::strip_rec_group(&mut data, self_arc, 0, &mut budget);
        }
        let old = {
            let mut guard = lock_unpoisoned(&self_arc.slots);
            if let Some(entry) = guard.get_mut(slot) {
                if entry.is_some() {
                    self_arc.mark_mutable();
                }
                entry.replace(data)
            } else {
                None
            }
        };
        drop(old);
    }

    fn contains_closure(data: &Data, depth: usize, budget: &mut usize) -> bool {
        if depth > 64 || *budget == 0 {
            return true;
        }
        *budget -= 1;
        match data {
            Data::Closure(_) => true,
            Data::Label(lbl) => Self::contains_closure(&lbl.1, depth + 1, budget),
            Data::Tuple(elems) => elems
                .iter()
                .any(|item| Self::contains_closure(item, depth + 1, budget)),
            Data::List(items) => items
                .backing_slice()
                .iter()
                .any(|item| Self::contains_closure(item, depth + 1, budget)),
            Data::Record(rec) => rec
                .iter()
                .any(|(_, v)| Self::contains_closure(v, depth + 1, budget)),
            Data::Map(entries) => entries.iter().any(|(k, v)| {
                Self::contains_closure(k, depth + 1, budget)
                    || Self::contains_closure(v, depth + 1, budget)
            }),
            Data::Set(items) => items
                .iter()
                .any(|item| Self::contains_closure(item, depth + 1, budget)),
            Data::PartialBuiltin(pb) => pb
                .0
                .args
                .iter()
                .any(|item| Self::contains_closure(item, depth + 1, budget)),
            Data::HostFn(hf) => hf
                .captured_args()
                .iter()
                .any(|item| Self::contains_closure(item, depth + 1, budget)),
            _ => false,
        }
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
                let mut scan = *budget;
                if Self::contains_closure(&lbl.1, depth + 1, &mut scan) {
                    Self::strip_rec_group(lbl.payload_mut(), self_arc, depth + 1, budget);
                }
            }
            Data::Tuple(elems) => {
                let mut scan = *budget;
                if elems
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    for item in Arc::make_mut(&mut elems.0) {
                        Self::strip_rec_group(item, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::List(items) => {
                let mut scan = *budget;
                if items
                    .backing_slice()
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    if let Some(slice) = items.as_mut_slice_if_unique() {
                        for item in slice {
                            Self::strip_rec_group(item, self_arc, depth + 1, budget);
                        }
                    } else {
                        let mut v = items.to_vec();
                        for item in &mut v {
                            Self::strip_rec_group(item, self_arc, depth + 1, budget);
                        }
                        *data = Data::list(v);
                    }
                }
            }
            Data::Record(rec) => {
                let mut scan = *budget;
                if rec
                    .iter()
                    .any(|(_, v)| Self::contains_closure(v, depth + 1, &mut scan))
                {
                    Arc::make_mut(rec).for_each_value_mut(|val| {
                        Self::strip_rec_group(val, self_arc, depth + 1, budget);
                    });
                }
            }
            Data::Map(entries) => {
                let mut scan = *budget;
                let key_has = entries
                    .iter()
                    .any(|(k, _)| Self::contains_closure(k, depth + 1, &mut scan));
                let val_has = entries
                    .iter()
                    .any(|(_, v)| Self::contains_closure(v, depth + 1, &mut scan));
                if key_has {
                    let mut map = alloc::collections::BTreeMap::new();
                    for (k, v) in entries.iter() {
                        let mut kc = k.clone();
                        let mut vc = v.clone();
                        Self::strip_rec_group(&mut kc, self_arc, depth + 1, budget);
                        Self::strip_rec_group(&mut vc, self_arc, depth + 1, budget);
                        map.insert(kc, vc);
                    }
                    *data = Data::map(map);
                } else if val_has {
                    for v in entries.make_mut().values_mut() {
                        Self::strip_rec_group(v, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::Set(items) => {
                let mut scan = *budget;
                if items
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    let mut set = alloc::collections::BTreeSet::new();
                    for item in items.iter() {
                        let mut ic = item.clone();
                        Self::strip_rec_group(&mut ic, self_arc, depth + 1, budget);
                        set.insert(ic);
                    }
                    *data = Data::set(set);
                }
            }
            Data::PartialBuiltin(pb) => {
                let mut scan = *budget;
                if pb
                    .0
                    .args
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    for item in &mut Arc::make_mut(&mut pb.0).args {
                        Self::strip_rec_group(item, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::HostFn(hf) => {
                if depth >= 64 || *budget == 0 {
                    return;
                }
                let mut scan = *budget;
                if hf
                    .captured_args()
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    let mut args = hf.captured_args().to_vec();
                    for item in &mut args {
                        Self::strip_rec_group(item, self_arc, depth + 1, budget);
                    }
                    if let Some(updated) = hf.with_captured_args_preserving_id(args) {
                        *hf = updated;
                    }
                }
            }
            _ => {}
        }
    }

    /// Loads `slot`, recursively attaching a strong ownership handle to
    /// `self_arc` on any returned `Data::Closure` (including inside containers)
    /// so the caller keeps the group alive for as long as the closure remains
    /// reachable.
    pub fn load_with_owner(self_arc: &Arc<RecGroup>, slot: usize) -> Option<Data> {
        let mut data = lock_unpoisoned(&self_arc.slots)
            .get(slot)
            .and_then(|opt| opt.clone())?;
        let mut scan_budget = 16_384usize;
        if Self::contains_closure(&data, 0, &mut scan_budget) {
            let mut budget = 16_384usize;
            Self::retain_rec_group_in_data(&mut data, self_arc, 0, &mut budget);
        }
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
                let mut scan = *budget;
                if Self::contains_closure(&lbl.1, depth + 1, &mut scan) {
                    Self::retain_rec_group_in_data(lbl.payload_mut(), self_arc, depth + 1, budget);
                }
            }
            Data::Tuple(elems) => {
                let mut scan = *budget;
                if elems
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    for item in Arc::make_mut(&mut elems.0) {
                        Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::List(items) => {
                let mut scan = *budget;
                if items
                    .as_slice()
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    if let Some(slice) = items.as_mut_slice_if_unique() {
                        for item in slice {
                            Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                        }
                    } else {
                        let mut v = items.to_vec();
                        for item in &mut v {
                            Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                        }
                        *data = Data::list(v);
                    }
                }
            }
            Data::Record(rec) => {
                let mut scan = *budget;
                if rec
                    .iter()
                    .any(|(_, v)| Self::contains_closure(v, depth + 1, &mut scan))
                {
                    Arc::make_mut(rec).for_each_value_mut(|val| {
                        Self::retain_rec_group_in_data(val, self_arc, depth + 1, budget);
                    });
                }
            }
            Data::Map(entries) => {
                let mut scan = *budget;
                let key_has = entries
                    .iter()
                    .any(|(k, _)| Self::contains_closure(k, depth + 1, &mut scan));
                let val_has = entries
                    .iter()
                    .any(|(_, v)| Self::contains_closure(v, depth + 1, &mut scan));
                if key_has {
                    let mut map = alloc::collections::BTreeMap::new();
                    for (k, v) in entries.iter() {
                        let mut kc = k.clone();
                        let mut vc = v.clone();
                        Self::retain_rec_group_in_data(&mut kc, self_arc, depth + 1, budget);
                        Self::retain_rec_group_in_data(&mut vc, self_arc, depth + 1, budget);
                        map.insert(kc, vc);
                    }
                    *data = Data::map(map);
                } else if val_has {
                    for v in entries.make_mut().values_mut() {
                        Self::retain_rec_group_in_data(v, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::Set(items) => {
                let mut scan = *budget;
                if items
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    let mut set = alloc::collections::BTreeSet::new();
                    for item in items.iter() {
                        let mut ic = item.clone();
                        Self::retain_rec_group_in_data(&mut ic, self_arc, depth + 1, budget);
                        set.insert(ic);
                    }
                    *data = Data::set(set);
                }
            }
            Data::PartialBuiltin(pb) => {
                let mut scan = *budget;
                if pb
                    .0
                    .args
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    for item in &mut Arc::make_mut(&mut pb.0).args {
                        Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                    }
                }
            }
            Data::HostFn(hf) => {
                if depth >= 64 || *budget == 0 {
                    return;
                }
                let mut scan = *budget;
                if hf
                    .captured_args()
                    .iter()
                    .any(|item| Self::contains_closure(item, depth + 1, &mut scan))
                {
                    let mut args = hf.captured_args().to_vec();
                    for item in &mut args {
                        Self::retain_rec_group_in_data(item, self_arc, depth + 1, budget);
                    }
                    if let Some(updated) = hf.with_captured_args_preserving_id(args) {
                        *hf = updated;
                    }
                }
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

    /// Moves the current value out of a `Strong` capture cell (replacing it with
    /// `Some(Data::Unit)`) so uniquely owned CoW collections stay
    /// `Arc::strong_count == 1` across `:=` mutations (`Opcode::TakeCap`).
    /// Falls back to `load()` for `WeakGroup` back-edges and leaves `None`
    /// untouched for uninitialized slots.
    pub fn take_for_update(&self) -> Option<Data> {
        match self {
            Upvalue::Strong(cell) => {
                cell.mark_mutable();
                let mut guard = lock_unpoisoned(&cell.slot);
                let prev = guard.take()?;
                *guard = Some(Data::Unit);
                Some(prev)
            }
            Upvalue::WeakGroup { group, .. } => {
                if let Some(strong) = group.upgrade() {
                    strong.mark_mutable();
                }
                self.load()
            }
        }
    }

    /// Writes `data` into this upvalue, dropping any previous value *after*
    /// releasing the lock guard.
    pub fn store(&self, data: Data) {
        match self {
            Upvalue::Strong(cell) => {
                cell.mark_mutable();
                let old = {
                    let mut guard = lock_unpoisoned(&cell.slot);
                    guard.replace(data)
                };
                drop(old);
            }
            Upvalue::WeakGroup { group, slot, .. } => {
                if let Some(strong) = group.upgrade() {
                    strong.mark_mutable();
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

    #[test]
    fn rec_group_store_stripped_detaches_sliced_list_with_hidden_closure() {
        use crate::data::ListSlice;

        let l1 = Arc::new(Lambda::empty());
        let w1 = Arc::downgrade(&l1);
        let group = RecGroup::new(2);
        let mut c1 = Closure::wrap(l1);
        c1.retain_rec_group(Arc::clone(&group));

        // Build a sliced list whose visible window `[42]` hides `c1` in its backing.
        let backing = ListSlice::new(vec![Data::Closure(Box::new(c1)), Data::Integer(42)]);
        let (sliced, _, _) = backing.slice_with_alloc(1, 2);
        drop(backing);

        RecGroup::store_stripped(&group, 0, Data::List(sliced));
        drop(group);

        // Detaching the sliced view releases the hidden closure and avoids a RecGroup cycle.
        assert_eq!(w1.strong_count(), 0);
    }

    #[test]
    fn rec_group_store_stripped_and_load_with_owner_handle_curried_host_fn() {
        use crate::data::HostFnHandle;

        let l1 = Arc::new(Lambda::empty());
        let l2 = Arc::new(Lambda::empty());
        let w1 = Arc::downgrade(&l1);
        let w2 = Arc::downgrade(&l2);

        let group = RecGroup::new(2);
        let group_weak = Arc::downgrade(&group);

        let mut c1 = Closure::wrap(l1);
        c1.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&group),
            group_id: group.id(),
            slot: 1,
        });
        c1.retain_rec_group(Arc::clone(&group));

        let mut c2 = Closure::wrap(l2);
        c2.captures.push(Upvalue::WeakGroup {
            group: Arc::downgrade(&group),
            group_id: group.id(),
            slot: 0,
        });
        c2.retain_rec_group(Arc::clone(&group));

        // Build a curried HostFn capturing `c1` (which owns a strong `Arc<RecGroup>`).
        let base_hf = HostFnHandle::new_curried("wrap_rec", 2, true, |args| Ok(args[0].clone()));
        let partial_hf = base_hf
            .invoke(Data::Closure(Box::new(c1)))
            .expect("partial application of 2-arg HostFn");
        assert_eq!(Arc::strong_count(&group), 3);

        // Keep `original` alive across store and repeated loads to verify handle
        // identity equality (`load1 == load2` and `load1 == original`) and CoW isolation.
        let original = partial_hf.clone();
        RecGroup::store_stripped(&group, 0, partial_hf);
        RecGroup::store_stripped(&group, 1, Data::Closure(Box::new(c2)));

        let load1 = RecGroup::load_with_owner(&group, 0).expect("slot 0 must be populated");
        let load2 = RecGroup::load_with_owner(&group, 0).expect("slot 0 must be populated");
        assert_eq!(load1, load2);
        assert_eq!(load1, original);
        if let (Data::HostFn(orig_hf), Data::HostFn(h1), Data::HostFn(h2)) =
            (&original, &load1, &load2)
        {
            assert_eq!(h1.id(), orig_hf.id());
            assert_eq!(h2.id(), orig_hf.id());
            assert_ne!(h1.backing_ptr(), orig_hf.backing_ptr());
            assert_ne!(h1.backing_ptr(), h2.backing_ptr());
        } else {
            panic!("expected Data::HostFn");
        }
        drop(original);
        drop(load1);
        drop(load2);

        // After stripping both slots and dropping external clones, only the local
        // `group` owns the RecGroup (zero cycle).
        assert_eq!(Arc::strong_count(&group), 1);

        // Loading slot 0 re-attaches a strong `Arc<RecGroup>` inside the curried HostFn.
        let loaded = RecGroup::load_with_owner(&group, 0).expect("slot 0 must be populated");
        assert_eq!(Arc::strong_count(&group), 2);

        // Dropping the defining frame's `group` keeps the RecGroup live via the loaded HostFn.
        drop(group);
        assert_eq!(group_weak.strong_count(), 1);
        assert_eq!(w1.strong_count(), 2);
        assert_eq!(w2.strong_count(), 1);

        // Invoking the loaded curried HostFn yields `c1` with live access to sibling slot 1.
        let Data::HostFn(loaded_hf) = loaded else {
            panic!("expected Data::HostFn");
        };
        let returned = loaded_hf
            .invoke(Data::Unit)
            .expect("saturating loaded curried HostFn");
        let Data::Closure(returned_closure) = returned else {
            panic!("expected Data::Closure");
        };
        assert_eq!(returned_closure.rec_groups.len(), 1);
        assert!(returned_closure.captures[0].load().is_some());

        // Dropping all external handles reclaims the entire RecGroup with zero leak.
        drop(returned_closure);
        drop(loaded_hf);
        assert_eq!(group_weak.strong_count(), 0);
        assert_eq!(w1.strong_count(), 0);
        assert_eq!(w2.strong_count(), 0);
    }

    #[test]
    fn high3b_upvalue_cell_mutable_flag_and_mutations() {
        let cell = UpvalueCell::new(Some(Data::Integer(1)));
        assert!(!cell.is_mutable());
        let up = Upvalue::Strong(Arc::clone(&cell));
        assert_eq!(up.load(), Some(Data::Integer(1)));
        assert!(!cell.is_mutable());

        up.store(Data::Integer(2));
        assert!(cell.is_mutable());
        assert_eq!(up.load(), Some(Data::Integer(2)));

        let cell2 = UpvalueCell::new(Some(Data::Integer(10)));
        assert!(!cell2.is_mutable());
        let up2 = Upvalue::Strong(Arc::clone(&cell2));
        assert_eq!(up2.take_for_update(), Some(Data::Integer(10)));
        assert!(cell2.is_mutable());

        let cell3 = UpvalueCell::new(None);
        assert!(!cell3.is_mutable());
        cell3.mark_mutable();
        assert!(cell3.is_mutable());
    }
}
