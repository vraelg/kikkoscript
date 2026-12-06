//! Safe synchronization primitive supporting both multi-threaded `std` hosts
//! (`std::sync::Mutex`) and `#![forbid(unsafe_code)]`, zero-dep `no_std + alloc`
//! environments (`core::cell::RefCell`, single-threaded — e.g. WASM / embedded).

#[cfg(feature = "std")]
pub use std::sync::{Mutex as Lock, MutexGuard as LockGuard};

#[cfg(not(feature = "std"))]
#[derive(Debug, Default)]
pub struct Lock<T>(core::cell::RefCell<T>);

#[cfg(not(feature = "std"))]
pub type LockGuard<'a, T> = core::cell::RefMut<'a, T>;

#[cfg(not(feature = "std"))]
impl<T> Lock<T> {
    pub const fn new(value: T) -> Self {
        Lock(core::cell::RefCell::new(value))
    }

    pub fn lock(&self) -> core::result::Result<core::cell::RefMut<'_, T>, ()> {
        self.0.try_borrow_mut().map_err(|_| ())
    }
}

/// Poison-safe lock acquisition working identically in both `std` and `no_std`.
#[inline]
pub fn lock_unpoisoned<T>(lock: &Lock<T>) -> LockGuard<'_, T> {
    #[cfg(feature = "std")]
    {
        lock.lock().unwrap_or_else(|e| e.into_inner())
    }
    #[cfg(not(feature = "std"))]
    {
        lock.lock().expect("RefCell lock re-entrancy")
    }
}
