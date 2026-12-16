//! Safe synchronization primitive supporting both multi-threaded `std` hosts
//! (`std::sync::Mutex`) and `#![forbid(unsafe_code)]`, zero-dep `no_std + alloc`
//! environments (`core::cell::RefCell`, single-threaded — e.g. WASM / embedded).
//!
//! Exposes a uniform API across `std` and `no_std` so enabling the `std`
//! feature is strictly additive.

#[cfg(feature = "std")]
pub type LockGuard<'a, T> = std::sync::MutexGuard<'a, T>;

#[cfg(not(feature = "std"))]
pub type LockGuard<'a, T> = core::cell::RefMut<'a, T>;

/// Opaque interior-mutability lock with uniform methods across `std` and `no_std`.
#[derive(Debug, Default)]
pub struct Lock<T> {
    #[cfg(feature = "std")]
    inner: std::sync::Mutex<T>,
    #[cfg(not(feature = "std"))]
    inner: core::cell::RefCell<T>,
}

impl<T> Lock<T> {
    #[inline]
    pub const fn new(value: T) -> Self {
        #[cfg(feature = "std")]
        {
            Self {
                inner: std::sync::Mutex::new(value),
            }
        }
        #[cfg(not(feature = "std"))]
        {
            Self {
                inner: core::cell::RefCell::new(value),
            }
        }
    }

    /// Acquires the lock guard, recovering cleanly from mutex poisoning under
    /// `std` and returning a mutable borrow under `no_std`.
    #[inline]
    pub fn lock_unpoisoned(&self) -> LockGuard<'_, T> {
        #[cfg(feature = "std")]
        {
            self.inner.lock().unwrap_or_else(|e| e.into_inner())
        }
        #[cfg(not(feature = "std"))]
        {
            self.inner.borrow_mut()
        }
    }
}

/// Poison-safe lock acquisition working identically in both `std` and `no_std`.
#[inline]
pub fn lock_unpoisoned<T>(lock: &Lock<T>) -> LockGuard<'_, T> {
    lock.lock_unpoisoned()
}
