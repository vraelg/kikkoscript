use std::{mem, sync::Arc};

use crate::{
    common::{
        closure::{RecGroup, Upvalue},
        Data,
    },
    vm::slot::{Slot, Suspend},
};

/// A safe, unboxed-primitive stack of [`Slot`]s.
///
/// Follows the frame layout:
/// ```plain
/// FV...V...F V...T... ...
/// ```
/// Each active frame marker `F` is followed by its declared local slots `V` and
/// temporary expression values `T`. Storing [`Slot`] directly avoids heap-boxing
/// integers on every push and keeps the entire VM 100% safe and portable.
#[derive(Debug)]
pub struct Stack {
    pub frames: Vec<usize>,
    pub stack: Vec<Slot>,
}

impl Stack {
    /// Create a new `Stack` with a single root frame.
    pub fn init() -> Stack {
        Stack {
            frames: vec![0],
            stack: vec![Slot::Frame],
        }
    }

    /// Number of active call frames on the stack (root frame = 1).
    #[inline]
    pub fn frame_depth(&self) -> usize {
        self.frames.len()
    }

    /// Return the index of the topmost `Slot::Frame`.
    #[inline]
    fn frame_index(&self) -> usize {
        *self.frames.last().unwrap()
    }

    /// Pop and return the topmost `Slot`.
    #[inline]
    fn pop(&mut self) -> Slot {
        self.stack
            .pop()
            .expect("VM tried to pop empty stack, stack should never be empty")
    }

    /// Swaps out a `Slot` with another `Slot` at `index`.
    #[inline]
    fn swap(&mut self, index: usize, slot: Slot) -> Slot {
        mem::replace(&mut self.stack[index], slot)
    }

    /// Pushes `Data` onto the `Stack`.
    #[inline]
    pub fn push_data(&mut self, data: Data) {
        self.stack.push(Slot::Data(data))
    }

    /// Pops `Data` off the `Stack`.
    #[inline]
    pub fn pop_data(&mut self) -> Data {
        self.pop().data()
    }

    /// Pops a stack frame from the `Stack`, restoring the previous frame.
    #[inline]
    pub fn pop_frame(&mut self) -> Suspend {
        if let Slot::Frame = self.pop() {
        } else {
            unreachable!("Expected frame on top of stack");
        }

        self.frames.pop();
        let old_slot = self.swap(self.frame_index(), Slot::Frame);

        if let Slot::Suspend(s) = old_slot {
            s
        } else {
            unreachable!("Expected suspended frame on stack");
        }
    }

    /// Pushes a new stack frame onto the `Stack`.
    #[inline]
    pub fn push_frame(&mut self, suspend: Suspend) {
        let frame_index = self.frame_index();
        self.stack[frame_index] = Slot::Suspend(suspend);
        self.frames.push(self.stack.len());
        self.stack.push(Slot::Frame);
    }

    /// Shortcut for pushing `Slot::NotInit` on top of the stack.
    #[inline]
    pub fn push_not_init(&mut self) {
        self.stack.push(Slot::NotInit);
    }

    /// Shortcut for calling `push_not_init` `decls` times.
    #[inline]
    pub fn declare(&mut self, decls: usize) {
        for _ in 0..decls {
            self.push_not_init();
        }
    }

    /// Truncates the stack to the last frame.
    /// Returns `true` if there is a suspended caller frame to unwind into.
    #[inline]
    pub fn unwind_frame(&mut self) -> bool {
        self.stack.truncate(self.frame_index() + 1);
        self.frames.len() > 1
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

    /// Returns a copy of the `Slot` of a local variable on the stack.
    pub fn local_slot(&self, index: usize) -> Slot {
        let local_index = self.frame_index() + index + 1;
        self.stack[local_index].clone()
    }

    /// Installs a cycle-free [`RecGroup`] across the given local indices in
    /// the active stack frame.
    pub fn init_rec_group(&mut self, local_indices: &[usize]) {
        let group = RecGroup::new(local_indices.len());
        let frame = self.frame_index();
        for (slot, &index) in local_indices.iter().enumerate() {
            let local_index = frame + index + 1;
            self.stack[local_index] = Slot::RecSlot {
                group: Arc::clone(&group),
                slot,
            };
        }
    }

    pub fn local_upvalue(&mut self, index: usize) -> Upvalue {
        let local_index = self.frame_index() + index + 1;
        let (preserved_slot, upvalue) = self.swap(local_index, Slot::NotInit).into_upvalue();
        self.stack[local_index] = preserved_slot;
        upvalue
    }

    /// Returns a copy of the `Data` stored in a local variable on the stack,
    /// without disturbing `Slot::Ref` or `Slot::RecSlot` cells.
    pub fn local_data(&self, index: usize) -> Option<Data> {
        let local_index = self.frame_index() + index + 1;
        match &self.stack[local_index] {
            Slot::Data(d) => Some(d.clone()),
            Slot::Ref(r) => r.lock().unwrap().clone(),
            Slot::RecSlot { group, slot } => RecGroup::load_with_owner(group, *slot),
            Slot::NotInit => None,
            Slot::Frame | Slot::Suspend(_) => {
                unreachable!("expected data slot at local index {}", index)
            }
        }
    }

    /// Moves `Data` out of a dead non-captured local slot onto the operand
    /// stack, replacing it with `Slot::NotInit` so uniquely owned `Arc`
    /// collections keep `Arc::strong_count == 1` for in-place CoW reuse
    /// (Vaporization / FbiP). Safely falls back to cloning for shared cells.
    pub fn move_local_data(&mut self, index: usize) -> Option<Data> {
        let local_index = self.frame_index() + index + 1;
        match &self.stack[local_index] {
            Slot::Data(_) => match mem::replace(&mut self.stack[local_index], Slot::NotInit) {
                Slot::Data(d) => Some(d),
                _ => unreachable!(),
            },
            Slot::Ref(r) => r.lock().unwrap().clone(),
            Slot::RecSlot { group, slot } => RecGroup::load_with_owner(group, *slot),
            Slot::NotInit => None,
            Slot::Frame | Slot::Suspend(_) => {
                unreachable!("expected data slot at local index {}", index)
            }
        }
    }

    /// Sets a local variable from the topmost value on the stack.
    pub fn set_local(&mut self, index: usize) {
        let local_index = self.frame_index() + index + 1;

        match self.stack.len() - 1 {
            n if n == local_index => return,
            n if n < local_index => {
                unreachable!("Can not set local that is not yet on stack");
            }
            _ => (),
        }

        let slot = self.swap(local_index, Slot::NotInit);

        let replacement = match slot {
            Slot::NotInit | Slot::Data(_) => self.pop(),
            Slot::Ref(ref cell) => {
                *cell.lock().unwrap() = Some(self.pop_data());
                slot
            }
            Slot::RecSlot {
                ref group,
                slot: rec_slot,
            } => {
                RecGroup::store_stripped(group, rec_slot, self.pop_data());
                slot
            }
            Slot::Frame => unreachable!("Expected data, found frame"),
            Slot::Suspend(_) => {
                unreachable!("Expected data, found *suspended* frame buried deep in the stack")
            }
        };

        self.stack[local_index] = replacement;
    }
}
