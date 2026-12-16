use alloc::{sync::Arc, vec, vec::Vec};
use core::mem;

use crate::{
    common::{
        closure::{RecGroup, Upvalue},
        sync::lock_unpoisoned,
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
/// temporary expression values `T`. Suspended caller metadata (`ip`, `closure`)
/// lives in the contiguous side stack `suspended` (invariant:
/// `suspended.len() + 1 == frames.len()`), eliminating per-call `Box<Suspend>`
/// heap allocations while keeping `size_of::<Slot>() <= 32`.
#[derive(Debug)]
pub struct Stack {
    pub frames: Vec<usize>,
    pub suspended: Vec<Suspend>,
    pub stack: Vec<Slot>,
}

impl Stack {
    /// Create a new `Stack` with a single root frame.
    pub fn init() -> Stack {
        Stack {
            frames: vec![0],
            suspended: Vec::new(),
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

    /// Perceus borrowed read: borrows the topmost `Data` slot in place without
    /// popping, pushing, or bumping any `Arc` reference counts.
    #[inline]
    pub fn peek_data(&self) -> &Data {
        self.peek_at(0)
    }

    /// Perceus borrowed read: borrows the `Data` slot `depth_from_top` slots
    /// below the top of the stack (`0` = top, `1` = second from top).
    #[inline]
    pub fn peek_at(&self, depth_from_top: usize) -> &Data {
        let idx = self
            .stack
            .len()
            .checked_sub(1 + depth_from_top)
            .expect("VM tried to peek past bottom of stack");
        match &self.stack[idx] {
            Slot::Data(d) => d,
            other => unreachable!("expected inline Data slot at stack peek {}, found {:?}", depth_from_top, other),
        }
    }

    /// Replaces the top `Data` slot in place without mutating `Vec` length.
    #[inline]
    pub fn replace_top_data(&mut self, data: Data) {
        let last = self
            .stack
            .last_mut()
            .expect("VM tried to replace top of empty stack");
        *last = Slot::Data(data);
    }

    /// Pops a stack frame from the `Stack`, restoring the previous frame.
    #[inline]
    pub fn pop_frame(&mut self) -> Suspend {
        if let Slot::Frame = self.pop() {
        } else {
            unreachable!("Expected frame on top of stack");
        }

        self.frames.pop();
        self.suspended
            .pop()
            .expect("Expected suspended frame on stack")
    }

    /// Pushes a new stack frame onto the `Stack` with zero heap allocation.
    #[inline]
    pub fn push_frame(&mut self, suspend: Suspend) {
        self.suspended.push(suspend);
        self.frames.push(self.stack.len());
        self.stack.push(Slot::Frame);
    }

    /// Detaches all frames strictly above `base_frame_idx` into a 0-based,
    /// relocatable continuation segment `(caller_suspend, seg_frames, seg_suspended, seg_slots)`.
    pub fn split_segment(
        &mut self,
        base_frame_idx: usize,
    ) -> (Suspend, Vec<usize>, Vec<Suspend>, Vec<Slot>) {
        debug_assert!(base_frame_idx + 1 < self.frames.len());
        let cut_slot = self.frames[base_frame_idx + 1];
        let seg_slots = self.stack.split_off(cut_slot);
        let mut seg_frames = self.frames.split_off(base_frame_idx + 1);
        for f in &mut seg_frames {
            *f -= cut_slot;
        }
        let seg_suspended = self.suspended.split_off(base_frame_idx + 1);
        let caller_suspend = self
            .suspended
            .pop()
            .expect("Expected suspended caller frame at prompt boundary");
        (caller_suspend, seg_frames, seg_suspended, seg_slots)
    }

    /// Splices a previously detached continuation segment directly onto the top
    /// of this stack, suspending the current active frame with `caller_suspend`.
    pub fn splice_segment(
        &mut self,
        caller_suspend: Suspend,
        seg_frames: Vec<usize>,
        seg_suspended: Vec<Suspend>,
        seg_slots: Vec<Slot>,
    ) {
        self.suspended.push(caller_suspend);
        self.suspended.extend(seg_suspended);
        let base_slot = self.stack.len();
        self.frames.extend(seg_frames.into_iter().map(|f| f + base_slot));
        self.stack.extend(seg_slots);
    }

    /// Truncates and discards all frames strictly above `base_frame_idx`,
    /// returning the `Suspend` of `base_frame_idx`.
    pub fn truncate_to_frame(&mut self, base_frame_idx: usize) -> Suspend {
        debug_assert!(base_frame_idx + 1 < self.frames.len());
        let cut_slot = self.frames[base_frame_idx + 1];
        self.stack.truncate(cut_slot);
        self.frames.truncate(base_frame_idx + 1);
        self.suspended.truncate(base_frame_idx + 1);
        self.suspended
            .pop()
            .expect("Expected suspended frame at truncate boundary")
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

    /// Returns whether the stack currently holds a value above the active frame's
    /// `decls` local variable slots.
    #[inline]
    pub fn has_value_above_locals(&self, decls: usize) -> bool {
        self.stack.len() > self.frame_index() + 1 + decls
    }

    /// Installs a cycle-free [`RecGroup`] across the given local indices in
    /// the active stack frame. Returns `Err(())` if any index is out of bounds.
    pub fn init_rec_group(&mut self, local_indices: &[usize]) -> Result<(), ()> {
        let frame = self.frame_index();
        for &index in local_indices {
            let local_index = frame.checked_add(index).and_then(|n| n.checked_add(1)).ok_or(())?;
            if local_index >= self.stack.len() {
                return Err(());
            }
        }
        let group = RecGroup::new(local_indices.len());
        for (slot, &index) in local_indices.iter().enumerate() {
            let local_index = frame + index + 1;
            self.stack[local_index] = Slot::RecSlot {
                group: Arc::clone(&group),
                slot,
            };
        }
        Ok(())
    }

    /// Checked Perceus borrowed read of a local slot (`None` if out of bounds).
    #[inline]
    pub fn get_local_slot(&self, index: usize) -> Option<&Slot> {
        let local_index = self.frame_index().checked_add(index)?.checked_add(1)?;
        self.stack.get(local_index)
    }

    pub fn local_upvalue(&mut self, index: usize) -> Result<(Upvalue, bool), ()> {
        let local_index = self
            .frame_index()
            .checked_add(index)
            .and_then(|n| n.checked_add(1))
            .ok_or(())?;
        if local_index >= self.stack.len() || matches!(self.stack[local_index], Slot::Frame) {
            return Err(());
        }
        let (preserved_slot, upvalue, newly_allocated) =
            self.swap(local_index, Slot::NotInit).into_upvalue();
        self.stack[local_index] = preserved_slot;
        Ok((upvalue, newly_allocated))
    }

    /// Returns a copy of the `Data` stored in a local variable on the stack,
    /// without disturbing `Slot::Ref` or `Slot::RecSlot` cells.
    /// Returns `Err(())` if `index` is out of bounds or points at a `Frame`.
    #[inline]
    pub fn local_data(&self, index: usize) -> Result<Option<Data>, ()> {
        let local_index = self
            .frame_index()
            .checked_add(index)
            .and_then(|n| n.checked_add(1))
            .ok_or(())?;
        match self.stack.get(local_index).ok_or(())? {
            Slot::Data(d) => Ok(Some(d.clone())),
            Slot::Ref(r) => Ok(lock_unpoisoned(&r.slot).clone()),
            Slot::RecSlot { group, slot } => Ok(RecGroup::load_with_owner(group, *slot)),
            Slot::NotInit => Ok(None),
            Slot::Frame => Err(()),
        }
    }

    /// Moves `Data` out of a dead non-captured local slot onto the operand
    /// stack, replacing it with `Slot::NotInit` so uniquely owned `Arc`
    /// collections keep `Arc::strong_count == 1` for in-place CoW reuse
    /// (Vaporization / FbiP). Safely falls back to cloning for shared cells.
    #[inline]
    pub fn move_local_data(&mut self, index: usize) -> Result<Option<Data>, ()> {
        let local_index = self
            .frame_index()
            .checked_add(index)
            .and_then(|n| n.checked_add(1))
            .ok_or(())?;
        match self.stack.get(local_index).ok_or(())? {
            Slot::Data(_) => match mem::replace(&mut self.stack[local_index], Slot::NotInit) {
                Slot::Data(d) => Ok(Some(d)),
                _ => unreachable!(),
            },
            Slot::Ref(r) => Ok(lock_unpoisoned(&r.slot).clone()),
            Slot::RecSlot { group, slot } => Ok(RecGroup::load_with_owner(group, *slot)),
            Slot::NotInit => Ok(None),
            Slot::Frame => Err(()),
        }
    }

    /// Sets a local variable from the topmost value on the stack.
    #[inline]
    pub fn set_local(&mut self, index: usize) -> Result<(), ()> {
        let local_index = self
            .frame_index()
            .checked_add(index)
            .and_then(|n| n.checked_add(1))
            .ok_or(())?;

        let last = self.stack.len().checked_sub(1).ok_or(())?;
        if last == local_index {
            return Ok(());
        }
        if last < local_index {
            return Err(());
        }

        let slot = self.swap(local_index, Slot::NotInit);

        let replacement = match slot {
            Slot::NotInit | Slot::Data(_) => self.pop(),
            Slot::Ref(ref cell) => {
                *lock_unpoisoned(&cell.slot) = Some(self.pop_data());
                slot
            }
            Slot::RecSlot {
                ref group,
                slot: rec_slot,
            } => {
                RecGroup::store_stripped(group, rec_slot, self.pop_data());
                slot
            }
            Slot::Frame => {
                self.stack[local_index] = Slot::Frame;
                return Err(());
            }
        };

        self.stack[local_index] = replacement;
        Ok(())
    }
}
