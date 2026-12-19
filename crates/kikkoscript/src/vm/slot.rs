use alloc::sync::Arc;
use core::fmt::{Debug, Formatter, Result};

use crate::common::{
    Closure, RecGroup, Upvalue, UpvalueCell,
    Data,
    sync::lock_unpoisoned,
};

/// Represents a suspended caller frame stored inline in [`Stack::suspended`](crate::vm::stack::Stack).
///
/// `closure == None` encodes a same-closure self-recursive call (`CallSelf` /
/// `CallSelfN`), meaning this frame's closure is identical to the next frame
/// above it (inductively resolving to `Fiber::closure`). `Option<Closure>`
/// exploits `Arc<Lambda>`'s non-null niche so `size_of::<Suspend>()` stays
/// unchanged while eliminating all `Closure::clone` / `Closure::drop` traffic
/// on direct self-recursion.
#[derive(Debug, Clone)]
pub struct Suspend {
    pub ip: usize,
    pub closure: Option<Closure>,
}

/// Represents the value a slot on the VM stack can take.
#[derive(Clone)]
pub enum Slot {
    /// Call-frame boundary marker (suspended caller metadata lives inline in
    /// `Stack::suspended` with zero per-call heap allocation).
    Frame,

    /// Inline value (integers, floats, booleans, unit, and O(1) Arc collections).
    Data(Data),

    /// Uninitialized local slot.
    NotInit,

    /// Refers to a captured variable stored on the heap.
    /// Uses `Option<Data>` so hoisted/forward-referenced locals can be captured
    /// before their assignment executes.
    Ref(Arc<UpvalueCell>),

    /// Refers to a slot inside a cycle-free mutually recursive `RecGroup`.
    /// The stack frame owns a strong `Arc<RecGroup>`, while sibling closures
    /// capture `Upvalue::WeakGroup` back-edges so dropping the last external
    /// closure frees the entire cycle cleanly.
    #[allow(clippy::enum_variant_names)]
    RecSlot { group: Arc<RecGroup>, slot: usize },
}

const _: () = assert!(core::mem::size_of::<Slot>() <= 32);

impl Slot {
    #[inline(always)]
    pub fn data(self) -> Data {
        match self {
            Slot::Data(d) => d,
            other => other.data_slow(),
        }
    }

    #[cold]
    #[inline(never)]
    fn data_slow(self) -> Data {
        match self {
            Slot::Ref(r) => lock_unpoisoned(&r.slot)
                .clone()
                .expect("expected initialized data in capture cell"),
            Slot::RecSlot { group, slot } => RecGroup::load_with_owner(&group, slot)
                .expect("expected initialized closure in RecGroup slot"),
            Slot::Frame | Slot::NotInit => {
                unreachable!("expected data on top of stack, found {:?}", self)
            }
            Slot::Data(d) => d,
        }
    }

    /// Promotes this slot to a heap-captured [`Upvalue`], returning
    /// `(preserved_slot, upvalue, newly_allocated)` where `newly_allocated` is
    /// `true` iff a fresh [`UpvalueCell`] was heap-allocated.
    pub fn into_upvalue(self) -> (Slot, Upvalue, bool) {
        match self {
            Slot::RecSlot { group, slot } => {
                let upvalue = Upvalue::WeakGroup {
                    group: Arc::downgrade(&group),
                    group_id: group.id(),
                    slot,
                };
                (Slot::RecSlot { group, slot }, upvalue, false)
            }
            Slot::Ref(r) => {
                let upvalue = Upvalue::Strong(Arc::clone(&r));
                (Slot::Ref(r), upvalue, false)
            }
            Slot::Data(d) => {
                let r = UpvalueCell::new(Some(d));
                let upvalue = Upvalue::Strong(Arc::clone(&r));
                (Slot::Ref(r), upvalue, true)
            }
            Slot::NotInit => {
                let r = UpvalueCell::new(None);
                let upvalue = Upvalue::Strong(Arc::clone(&r));
                (Slot::Ref(r), upvalue, true)
            }
            Slot::Frame => {
                unreachable!("expected local slot to capture, found {:?}", self)
            }
        }
    }
}

impl Debug for Slot {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Slot::Frame => write!(f, "Frame"),
            Slot::Data(d) => write!(f, "Data({:?})", d),
            Slot::Ref(_) => write!(f, "Ref(...)"),
            Slot::RecSlot { slot, .. } => write!(f, "RecSlot({})", slot),
            Slot::NotInit => write!(f, "NotInit"),
        }
    }
}
