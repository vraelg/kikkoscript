//! Compatibility prelude bridging `std` and zero-dep `#![no_std]` (`alloc`)
//! builds across `kikkoscript`.

#[allow(unused_imports)]
pub(crate) use alloc::{
    borrow::ToOwned,
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};

#[cfg(feature = "std")]
#[allow(unused_imports)]
pub(crate) use std::collections::{HashMap, HashSet};

#[cfg(not(feature = "std"))]
#[allow(unused_imports)]
pub(crate) use alloc::collections::{BTreeMap as HashMap, BTreeSet as HashSet};
