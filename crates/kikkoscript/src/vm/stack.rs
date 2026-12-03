use std::{mem, rc::Rc};

use crate::{
    common::{
        closure::{RecGroup, Upvalue},
        Data,
    },
    vm::{
        slot::{Slot, Suspend},
        tag::Tagged,
    },
};

/// A stack of `Tagged` `Data`.
/// Note that in general the stack is expected to follow the following pattern:
/// ```plain
/// FV...V...F V...T... ...
/// ```
/// Or in other words, a frame followed by a block of *n* values that are locals
/// followed by *n* temporaries, ad infinitum.
#[derive(Debug)]
pub struct Stack {
    pub frames: Vec<usize>,
    pub stack: Vec<Tagged>,
}

impl Stack {
    /// Create a new `Stack` with a single frame.
    pub fn init() -> Stack {
        Stack {
            frames: vec![0],
            stack: vec![Tagged::frame()],
        }
    }

    /// Return the index of the topmost `Tagged(Slot::Frame)`.
    #[inline]
    fn frame_index(&self) -> usize {
        *self.frames.last().unwrap()
    }

    /// Pop and return the topmost `Tagged` item.
    #[inline]
    fn pop(&mut self) -> Tagged {
        self.stack
            .pop()
            .expect("VM tried to pop empty stack, stack should never be empty")
    }

    /// Swaps out a `Tagged` item without another `Tagged` item, provided its
    /// index.
    #[inline]
    fn swap(&mut self, index: usize, tagged: Tagged) -> Tagged {
        mem::replace(&mut self.stack[index], tagged)
    }

    /// Pushes some `Data` onto the `Stack`, tagging it along the way
    #[inline]
    pub fn push_data(&mut self, data: Data) {
        self.stack.push(Tagged::new(Slot::Data(data)))
    }

    /// Pushes some `Tagged` `Data` onto the `Stack` without unwrapping it.
    #[inline]
    pub fn push_tagged(&mut self, tagged: Tagged) {
        self.stack.push(tagged)
    }

    /// Pops some `Data` of the `Stack`, panicking if what it pops is not
    /// `Data`. Note that this will never return a `Heaped` value, rather
    /// cloning the value inside.
    #[inline]
    pub fn pop_data(&mut self) -> Data {
        let value = self
            .stack
            .pop()
            .expect("VM tried to pop empty stack, stack should never be empty");

        // match value.slot().data() {
        //     // Data::Heaped(h) => h.borrow().clone(),
        //     d => d,
        // }

        value.slot().data()
    }

    /// Pops a stack frame from the `Stack`, restoring the previous frame.
    /// Panics if there are no frames left on the stack.
    #[inline]
    pub fn pop_frame(&mut self) -> Suspend {
        if let Slot::Frame = self.pop().slot() {
        } else {
            unreachable!("Expected frame on top of stack");
        }

        self.frames.pop();
        let old_slot = self.swap(self.frame_index(), Tagged::frame()).slot();

        if let Slot::Suspend(s) = old_slot {
            return s;
        } else {
            unreachable!("Expected frame on top of stack");
        }
    }

    /// Pushes a new stack frame onto the `Stack`.
    /// Takes the old suspended closure / ip, and stores that on the stack.
    #[inline]
    pub fn push_frame(&mut self, suspend: Suspend) {
        let frame_index = self.frame_index();
        self.stack[frame_index] = Tagged::new(Slot::Suspend(suspend));
        self.frames.push(self.stack.len());
        self.stack.push(Tagged::frame());
    }

    /// Shorcut for pushing a `Tagged(Slot::NotInit)` on top of the stack.
    #[inline]
    pub fn push_not_init(&mut self) {
        self.stack.push(Tagged::not_init());
    }

    /// Shortcut for calling `push_not_init` N times.
    #[inline]
    pub fn declare(&mut self, decls: usize) {
        for _ in 0..decls {
            self.push_not_init();
        }
    }

    /// Truncates the stack to the last frame.
    /// Returns `true` if the stack can not be unwound further.
    #[inline]
    pub fn unwind_frame(&mut self) -> bool {
        self.stack.truncate(self.frame_index() + 1);
        return self.frames.len() > 1;
    }

    /// Pops and discards `count` raw stack slots (including `NotInit` or `Ref`).
    #[inline]
    pub fn discard(&mut self, count: usize) {
        for _ in 0..count {
            self.pop();
        }
    }

    /// Returns whether the stack currently holds a value above the active frame.
    #[inline]
    pub fn has_value_above_frame(&self) -> bool {
        self.stack.len() > self.frame_index() + 1
    }

    /// returns a copy of the `Slot` of a local variable on the stack.
    pub fn local_slot(&self, index: usize) -> Slot {
        let local_index = self.frame_index() + index + 1;
        self.stack[local_index].copy()
    }

    /// Installs a cycle-free [`RecGroup`] across the given local indices in
    /// the active stack frame.
    pub fn init_rec_group(&mut self, local_indices: &[usize]) {
        let group = RecGroup::new(local_indices.len());
        let frame = self.frame_index();
        for (slot, &index) in local_indices.iter().enumerate() {
            let local_index = frame + index + 1;
            mem::drop(self.swap(
                local_index,
                Tagged::new(Slot::RecSlot {
                    group: Rc::clone(&group),
                    slot,
                }),
            ));
        }
    }

    pub fn local_upvalue(&mut self, index: usize) -> Upvalue {
        let local_index = self.frame_index() + index + 1;

        let (preserved_slot, upvalue) = self
            .swap(local_index, Tagged::not_init())
            .slot()
            .into_upvalue();
        mem::drop(self.swap(local_index, Tagged::new(preserved_slot)));

        upvalue
    }

    /// Returns a copy of the `Data` stored in a local variable on the stack,
    /// without disturbing `Slot::Ref` or `Slot::RecSlot` cells.
    pub fn local_data(&self, index: usize) -> Option<Data> {
        let local_index = self.frame_index() + index + 1;
        self.stack[local_index].copy().try_data()
    }

    /// Sets a local variable from the topmost value on the stack.
    pub fn set_local(&mut self, index: usize) {
        let local_index = self.frame_index() + index + 1;

        match self.stack.len() - 1 {
            // local is already in the correct spot; we declare it
            n if n == local_index => return,
            n if n < local_index => {
                unreachable!("Can not set local that is not yet on stack");
            }
            _ => (),
        }

        // get the old local
        let slot = self.swap(local_index, Tagged::not_init()).slot();

        // replace the old value with the new one; preserve heap cells in place
        let tagged = match slot {
            Slot::NotInit | Slot::Data(_) => self.pop(),
            Slot::Ref(ref cell) => {
                mem::drop(cell.replace(Some(self.pop_data())));
                Tagged::new(slot)
            }
            Slot::RecSlot {
                ref group,
                slot: rec_slot,
            } => {
                RecGroup::store_stripped(group, rec_slot, self.pop_data());
                Tagged::new(slot)
            }
            Slot::Frame => unreachable!("Expected data, found frame"),
            Slot::Suspend(_) => unreachable!(
                "Expected data, found *suspended* frame buried deep in the stack"
            ),
        };

        mem::drop(self.swap(local_index, tagged))
    }
}
