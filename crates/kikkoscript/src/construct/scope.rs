use std::{collections::HashMap, fmt::Debug, hash::Hash};

use crate::construct::symbol::UniqueSymbol;

/// Represents an ordered set of elements with O(1) membership checking.
/// Note that this is insert-only.
/// Should be treated like an allocation pool.
#[derive(Clone, PartialEq)]
pub struct VecSet<T: Eq + Hash + Clone> {
    order: Vec<T>,
    members: HashMap<T, usize>,
}

impl<T> Debug for VecSet<T>
where
    T: Eq + Hash + Clone + Debug,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.items())
    }
}

impl<T: Eq + Hash + Clone + Debug> VecSet<T> {
    pub fn new() -> Self {
        VecSet {
            order: vec![],
            members: HashMap::new(),
        }
    }

    /// Push a member onto the Vec.
    /// Does not check if the member already exists in the Vec.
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

    pub fn items(&self) -> Vec<T> {
        self.order.clone()
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Scope {
    pub locals: VecSet<UniqueSymbol>,
    pub nonlocals: VecSet<UniqueSymbol>,
}

impl Scope {
    pub fn new() -> Scope {
        Scope {
            locals: VecSet::new(),
            nonlocals: VecSet::new(),
        }
    }

    pub fn is_local(&self, unique_symbol: UniqueSymbol) -> bool {
        self.locals.contains(&unique_symbol)
    }

    pub fn is_nonlocal(&self, unique_symbol: UniqueSymbol) -> bool {
        self.nonlocals.contains(&unique_symbol)
    }

    pub fn local_index(&self, unique_symbol: UniqueSymbol) -> Option<usize> {
        self.locals.index_of(&unique_symbol)
    }

    pub fn nonlocal_index(&self, unique_symbol: UniqueSymbol) -> Option<usize> {
        self.nonlocals.index_of(&unique_symbol)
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
        assert_eq!(set.items(), vec![10, 30, 40]);
    }
}
