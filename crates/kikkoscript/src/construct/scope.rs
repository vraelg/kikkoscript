//! Lexical [`Scope`] tracking for local variables, closure captures, and
//! isolated `match`-arm bindings.
//!
//! A `match` arm executes inside its enclosing function’s stack frame (avoiding
//! per-arm closure allocation and preserving tail-call optimization), yet its
//! pattern variables must be lexically isolated from sibling arms and allowed
//! to shadow outer variables of the same name.
//!
//! [`Scope`] achieves this cleanly:
//! - Every pattern variable receives a fresh [`UniqueSymbol`] stored in
//!   `locals` (reserving a real slot in the enclosing frame so nested closures
//!   inside the arm can capture it normally).
//! - While walking an arm, its bindings are pushed onto `arm_shadows` so name
//!   resolution sees them before outer variables.
//! - When leaving the arm, the shadow map is popped and those unique symbols
//!   are added to `expired_arm_locals`: they keep their stack slots in
//!   `locals`, while future name lookups ignore them so sibling arms resolve
//!   outer variables instead.

use core::{fmt::Debug, hash::Hash};

use crate::{
    compat::*,
    construct::symbol::{SharedSymbol, UniqueSymbol},
};

/// Represents an ordered set of elements with O(1) membership checking.
/// Keeps indices dense (`0..self.len()`) across insertions and removals.
#[derive(Clone, PartialEq)]
pub struct VecSet<T: Eq + Ord + Hash + Clone> {
    order: Vec<T>,
    members: HashMap<T, usize>,
}

impl<T> Debug for VecSet<T>
where
    T: Eq + Ord + Hash + Clone + Debug,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{:?}", self.order)
    }
}

impl<T: Eq + Ord + Hash + Clone + Debug> VecSet<T> {
    pub fn new() -> Self {
        VecSet {
            order: vec![],
            members: HashMap::new(),
        }
    }

    pub fn push(&mut self, item: T) {
        if !self.contains(&item) {
            self.members.insert(item.clone(), self.order.len());
            self.order.push(item);
        }
    }

    pub fn contains(&self, item: &T) -> bool {
        self.members.contains_key(item)
    }

    pub fn index_of(&self, item: &T) -> Option<usize> {
        self.members.get(item).copied()
    }

    /// Removes an item from the set and compacts indices so `0..self.len()`
    /// stays dense and contiguous.
    pub fn remove(&mut self, item: &T) -> bool {
        if let Some(index) = self.members.remove(item) {
            self.order.remove(index);
            for (i, existing) in self.order.iter().enumerate().skip(index) {
                self.members.insert(existing.clone(), i);
            }
            true
        } else {
            false
        }
    }

    /// Zero-allocation slice view over the set in insertion order.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.order
    }

    pub fn items(&self) -> Vec<T> {
        self.order.clone()
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    #[allow(dead_code)]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Scope {
    pub locals: VecSet<UniqueSymbol>,
    pub nonlocals: VecSet<UniqueSymbol>,
    /// Stack of active `match`-arm lexical bindings shadowing outer locals.
    arm_shadows: Vec<HashMap<SharedSymbol, UniqueSymbol>>,
    /// Unique locals belonging to completed `match` arms (still occupying frame
    /// slots for codegen, but invisible to later name lookups).
    expired_arm_locals: HashSet<UniqueSymbol>,
}

impl Scope {
    pub fn new() -> Scope {
        Scope {
            locals: VecSet::new(),
            nonlocals: VecSet::new(),
            arm_shadows: Vec::new(),
            expired_arm_locals: HashSet::new(),
        }
    }

    pub fn enter_arm(&mut self) {
        self.arm_shadows.push(HashMap::new());
    }

    pub fn is_in_arm(&self) -> bool {
        !self.arm_shadows.is_empty()
    }

    pub fn bind_arm_local(&mut self, shared: SharedSymbol, unique: UniqueSymbol) {
        self.locals.push(unique);
        if let Some(frame) = self.arm_shadows.last_mut() {
            if let Some(previous) = frame.insert(shared, unique) {
                self.expired_arm_locals.insert(previous);
            }
        }
    }

    pub fn exit_arm(&mut self) {
        if let Some(frame) = self.arm_shadows.pop() {
            for unique in frame.into_values() {
                self.expired_arm_locals.insert(unique);
            }
        }
    }

    pub fn lookup_arm_shadow(&self, shared: SharedSymbol) -> Option<UniqueSymbol> {
        for frame in self.arm_shadows.iter().rev() {
            if let Some(&unique) = frame.get(&shared) {
                return Some(unique);
            }
        }
        None
    }

    pub fn is_expired_arm_local(&self, unique: UniqueSymbol) -> bool {
        self.expired_arm_locals.contains(&unique)
    }

    pub fn is_local(&self, unique_symbol: UniqueSymbol) -> bool {
        self.locals.contains(&unique_symbol)
    }

    pub fn local_index(&self, unique_symbol: UniqueSymbol) -> Option<usize> {
        self.locals.index_of(&unique_symbol)
    }

    pub fn nonlocal_index(&self, unique_symbol: UniqueSymbol) -> Option<usize> {
        self.nonlocals.index_of(&unique_symbol)
    }
}

impl Default for VecSet<UniqueSymbol> {
    fn default() -> Self {
        Self::new()
    }
}

impl Default for Scope {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vecset_remove_keeps_indices_dense() {
        let mut set = VecSet::new();
        set.push(10);
        set.push(20);
        set.push(30);
        assert!(set.remove(&20));
        assert_eq!(set.len(), 2);
        assert_eq!(set.index_of(&10), Some(0));
        assert_eq!(set.index_of(&20), None);
        assert_eq!(set.index_of(&30), Some(1));
        set.push(40);
        assert_eq!(set.index_of(&40), Some(2));
        assert_eq!(set.as_slice(), &[10, 30, 40]);
    }
}
