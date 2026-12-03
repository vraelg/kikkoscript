use std::{
    cell::RefCell,
    fmt::{Debug, Formatter, Result},
    rc::Rc,
};

use crate::common::{
    closure::{Closure, RecGroup, Upvalue},
    data::Data,
};

/// Represents a suspended closure.
#[derive(Debug, Clone)]
pub struct Suspend {
    pub ip: usize,
    pub closure: Closure,
}

/// Represents the value a slot on the VM can take.
#[derive(Clone)]
pub enum Slot {
    // The topmost frame is stored in the VM.
    Frame,
    // All other frames are suspended.
    Suspend(Suspend),

    // Data
    Data(Data),

    // Uninitialized Data
    NotInit,

    // Refers to a capture stored in the current closure.
    // Uses `Option<Data>` so hoisted/forward-referenced locals can be captured
    // before their assignment executes.
    Ref(Rc<RefCell<Option<Data>>>),

    // Refers to a slot inside a cycle-free mutually recursive `RecGroup`.
    // The stack frame owns a strong `Rc<RecGroup>`, while sibling closures
    // capture `Upvalue::WeakGroup` back-edges so dropping the last external
    // closure frees the entire cycle cleanly.
    RecSlot { group: Rc<RecGroup>, slot: usize },
}

impl Slot {
    pub fn data(self) -> Data {
        match self {
            Slot::Data(d) => d,
            Slot::Ref(r) => r
                .borrow()
                .clone()
                .expect("expected initialized data in capture cell"),
            Slot::RecSlot { group, slot } => RecGroup::load_with_owner(&group, slot)
                .expect("expected initialized closure in RecGroup slot"),
            Slot::Frame | Slot::Suspend(_) | Slot::NotInit => {
                unreachable!("expected data on top of stack, found {:?}", self)
            }
        }
    }

    pub fn try_data(self) -> Option<Data> {
        match self {
            Slot::Data(d) => Some(d),
            Slot::Ref(r) => r.borrow().clone(),
            Slot::RecSlot { group, slot } => RecGroup::load_with_owner(&group, slot),
            Slot::NotInit => None,
            Slot::Frame | Slot::Suspend(_) => {
                unreachable!("expected data slot, found {:?}", self)
            }
        }
    }

    pub fn into_upvalue(self) -> (Slot, Upvalue) {
        match self {
            Slot::RecSlot { group, slot } => {
                let upvalue = Upvalue::WeakGroup {
                    group: Rc::downgrade(&group),
                    slot,
                };
                (Slot::RecSlot { group, slot }, upvalue)
            }
            Slot::Ref(r) => {
                let upvalue = Upvalue::Strong(Rc::clone(&r));
                (Slot::Ref(r), upvalue)
            }
            Slot::Data(d) => {
                let r = Rc::new(RefCell::new(Some(d)));
                let upvalue = Upvalue::Strong(Rc::clone(&r));
                (Slot::Ref(r), upvalue)
            }
            Slot::NotInit => {
                let r = Rc::new(RefCell::new(None));
                let upvalue = Upvalue::Strong(Rc::clone(&r));
                (Slot::Ref(r), upvalue)
            }
            Slot::Frame | Slot::Suspend(_) => {
                unreachable!("expected local slot to capture, found {:?}", self)
            }
        }
    }
}

impl Debug for Slot {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Slot::Frame => write!(f, "Frame"),
            Slot::Suspend(s) => write!(f, "Suspend({})", s.ip),
            Slot::Data(d) => write!(f, "Data({:?})", d),
            Slot::Ref(r) => write!(f, "Ref({:?})", r),
            Slot::RecSlot { slot, .. } => write!(f, "RecSlot({})", slot),
            Slot::NotInit => write!(f, "NotInit"),
        }
    }
}
