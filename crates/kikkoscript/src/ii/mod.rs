//! `#![no_std]` + `alloc` inert, non-Turing-complete `ii` (`.ii`) data format
//! parser, canonical pretty-printer, and comment-preserving formatter.
//!
//! `ii` is KikkoScript's native declarative data format:
//! - `;` line comments, `#_` structural form discard, `()` unit, `true` / `false`.
//! - Exact 64-bit integers (`42`, `-7`, `0x2a`, `0o52`, `0b101010`), exact [`Rat`]
//!   decimals (`0.1`, `-3.25`, plus `#rat "1/3"` for non-terminating rationals),
//!   and scientific-notation IEEE-754 floats (`1.5e0`, `1e-3`).
//! - Double-quoted strings `"..."` (standard escapes, strictly zero `${...}`
//!   interpolation), single-quoted `'raw'` strings, and Raku-tier dedenting
//!   heredocs `"""..."""` / `'''...'''` (any delimiter width `N >= 3`).
//! - First-class `:keyword` / `:ns/name` keywords, `[...]` lists, `{ :k v }`
//!   maps, `#{...}` sets, nominal
//!   `Record { k = v }` records, `Some` / `None` options, and extensible tagged
//!   literals (`#inst`, `#uuid`, `#rat`, `#float`, and host-registered custom
//!   tags via [`TagRegistry`]).
//! - Strictly inert: zero evaluation, zero variable lookups, zero function calls,
//!   duplicate-key/element/field rejection, hard nesting depth caps
//!   ([`MAX_II_DEPTH`] / [`MAX_SAFE_II_DEPTH`]), iterative serialization,
//!   comparison, cloning, and depth-bounded debug formatting, plus Fiber
//!   step/memory budget accounting.

use core::cmp::Ordering;

use crate::{
    common::{cmp_f64_canonical, Data, Rat},
    compat::*,
};

mod emit;
mod format;
mod parse;

pub use emit::{stringify, stringify_pretty, try_stringify, try_stringify_pretty};
pub use format::format;
pub use parse::{is_valid_inst, is_valid_tag_name, is_valid_uuid};

pub(crate) use emit::stringify_ii_data;
pub(crate) use format::format_ii_bounded;
pub(crate) use parse::parse_ii_data;

/// Default maximum container/wrapper nesting depth permitted by [`parse`].
pub const MAX_II_DEPTH: usize = 64;

/// Hard stack-safe ceiling applied to caller-supplied `max_depth` in
/// [`ParseOptions`].
pub const MAX_SAFE_II_DEPTH: usize = 256;

/// Default maximum memory allocation cap (64 MiB) for standalone Rust parsing.
pub const DEFAULT_MAX_II_BYTES: usize = 64 * 1024 * 1024;

/// Failure mode for `ii` parsing, serialization, and formatting.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IIError {
    /// Syntax, validation, or tag-handler error.
    Syntax(Box<String>),
    /// Memory budget exceeded.
    MemoryLimit(usize),
    /// Step budget exceeded.
    StepBudget,
    /// Invalid runtime value passed to `ii-stringify` (not an `II` ADT).
    Type(Box<String>),
}

const _: () = assert!(core::mem::size_of::<IIError>() <= 16);

impl IIError {
    /// Constructs a syntax or validation error.
    pub fn syntax(msg: String) -> Self {
        IIError::Syntax(Box::new(msg))
    }

    /// Constructs a runtime type error.
    pub fn type_error(msg: String) -> Self {
        IIError::Type(Box::new(msg))
    }
}

impl core::fmt::Display for IIError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            IIError::Syntax(msg) => write!(f, "ii syntax error: {}", msg),
            IIError::MemoryLimit(limit) => {
                write!(f, "ii memory budget exceeded (limit {} bytes)", limit)
            }
            IIError::StepBudget => write!(f, "ii step budget exceeded"),
            IIError::Type(msg) => write!(f, "ii type error: {}", msg),
        }
    }
}

impl core::error::Error for IIError {}

/// Pure `#![no_std]` + `alloc` representation of an inert `.ii` value.
///
/// Implements a mathematically consistent, iterative total ordering ([`Ord`]),
/// iterative [`Clone`], and depth-bounded [`Debug`] so arbitrary values work
/// safely as `BTreeMap` / `BTreeSet` keys while keeping by-value pattern
/// matching (`match val { IIValue::Str(s) => ... }`) ergonomic in Rust. Every
/// value constructed via [`parse`], [`parse_with_registry`],
/// [`parse_with_options`], or [`IIValue::from_ii_data`] is depth-capped to
/// [`MAX_SAFE_II_DEPTH`]; callers constructing deeper trees manually in Rust
/// can drop them without stack growth via [`IIValue::drop_iterative`].
#[non_exhaustive]
pub enum IIValue {
    Unit,
    Bool(bool),
    Int(i64),
    Rat(Rat),
    Float(f64),
    Str(String),
    /// Keyword stored without the leading `:` (e.g. `"db/host"` for `:db/host`).
    Keyword(String),
    List(Vec<IIValue>),
    Map(BTreeMap<IIValue, IIValue>),
    Set(BTreeSet<IIValue>),
    Record {
        name: String,
        fields: BTreeMap<String, IIValue>,
    },
    Some(Box<IIValue>),
    None,
    Tag(String, Box<IIValue>),
}

impl IIValue {
    #[inline]
    fn discriminant_rank(&self) -> u8 {
        match self {
            IIValue::Unit => 0,
            IIValue::Bool(_) => 1,
            IIValue::Int(_) => 2,
            IIValue::Rat(_) => 3,
            IIValue::Float(_) => 4,
            IIValue::Str(_) => 5,
            IIValue::Keyword(_) => 6,
            IIValue::List(_) => 7,
            IIValue::Map(_) => 8,
            IIValue::Set(_) => 9,
            IIValue::Record { .. } => 10,
            IIValue::None => 11,
            IIValue::Some(_) => 12,
            IIValue::Tag(_, _) => 13,
        }
    }

    /// Looks up `key` when `self` is an [`IIValue::Map`].
    pub fn get_key(&self, key: &IIValue) -> Option<&IIValue> {
        match self {
            IIValue::Map(m) => m.get(key),
            _ => None,
        }
    }

    /// Looks up a keyword key (without leading `:`, e.g. `"db/host"`) when
    /// `self` is an [`IIValue::Map`].
    pub fn get_kw(&self, kw: &str) -> Option<&IIValue> {
        match self {
            IIValue::Map(m) => m.get(&IIValue::Keyword(kw.to_string())),
            _ => None,
        }
    }

    /// Looks up a named field when `self` is an [`IIValue::Record`], or a
    /// string key when `self` is an [`IIValue::Map`].
    pub fn get_field(&self, name: &str) -> Option<&IIValue> {
        match self {
            IIValue::Record { fields, .. } => fields.get(name),
            IIValue::Map(m) => m.get(&IIValue::Str(name.to_string())),
            _ => None,
        }
    }

    /// Looks up element `idx` when `self` is an [`IIValue::List`].
    pub fn get_index(&self, idx: usize) -> Option<&IIValue> {
        match self {
            IIValue::List(xs) => xs.get(idx),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            IIValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            IIValue::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_rat(&self) -> Option<Rat> {
        match self {
            IIValue::Rat(r) => Some(*r),
            _ => None,
        }
    }

    pub fn as_float(&self) -> Option<f64> {
        match self {
            IIValue::Float(f) => Some(*f),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            IIValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_keyword(&self) -> Option<&str> {
        match self {
            IIValue::Keyword(k) => Some(k.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[IIValue]> {
        match self {
            IIValue::List(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn as_map(&self) -> Option<&BTreeMap<IIValue, IIValue>> {
        match self {
            IIValue::Map(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_set(&self) -> Option<&BTreeSet<IIValue>> {
        match self {
            IIValue::Set(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_record(&self) -> Option<(&str, &BTreeMap<String, IIValue>)> {
        match self {
            IIValue::Record { name, fields } => Some((name.as_str(), fields)),
            _ => None,
        }
    }

    pub fn as_option(&self) -> Option<Option<&IIValue>> {
        match self {
            IIValue::Some(v) => Some(Some(v.as_ref())),
            IIValue::None => Some(None),
            _ => None,
        }
    }

    pub fn as_tag(&self) -> Option<(&str, &IIValue)> {
        match self {
            IIValue::Tag(tag, val) => Some((tag.as_str(), val.as_ref())),
            _ => None,
        }
    }

    /// Serializes `self` into compact single-line `.ii` text (see [`stringify`]
    /// for identifier/tag preconditions, or [`Self::try_to_string_compact`] for
    /// validated emission).
    pub fn to_string_compact(&self) -> String {
        stringify(self)
    }

    /// Serializes `self` into canonical 4-space indented `.ii` text (see
    /// [`stringify_pretty`] for preconditions, or [`Self::try_to_string_pretty`]
    /// for validated emission).
    pub fn to_string_pretty(&self) -> String {
        stringify_pretty(self)
    }

    /// Validates identifiers/tags and serializes `self` into compact `.ii` text.
    pub fn try_to_string_compact(&self) -> Result<String, IIError> {
        try_stringify(self)
    }

    /// Validates identifiers/tags and serializes `self` into canonical 4-space
    /// indented `.ii` text.
    pub fn try_to_string_pretty(&self) -> Result<String, IIError> {
        try_stringify_pretty(self)
    }

    /// Converts this [`IIValue`] iteratively into a KikkoScript `II` ADT [`Data`]
    /// value compatible with `std.ii`.
    pub fn to_ii_data(&self) -> Data {
        ii_value_to_data(self)
    }

    /// Converts a KikkoScript `II` ADT [`Data`] value iteratively into an
    /// [`IIValue`] while enforcing [`MAX_SAFE_II_DEPTH`] and
    /// [`DEFAULT_MAX_II_BYTES`] (preventing shared-DAG host OOM amplification).
    pub fn from_ii_data(data: &Data) -> Result<IIValue, IIError> {
        data_to_ii_value_bounded(data, MAX_SAFE_II_DEPTH, DEFAULT_MAX_II_BYTES)
    }

    /// Converts a KikkoScript `II` ADT [`Data`] value iteratively into an
    /// [`IIValue`] with explicit `max_depth` and `max_bytes` caps.
    pub fn from_ii_data_bounded(
        data: &Data,
        max_depth: usize,
        max_bytes: usize,
    ) -> Result<IIValue, IIError> {
        data_to_ii_value_bounded(data, max_depth, max_bytes)
    }

    /// Drops an arbitrarily deep [`IIValue`] iteratively using an explicit heap
    /// worklist so even manually constructed trees deeper than
    /// [`MAX_SAFE_II_DEPTH`] cannot overflow the native Rust stack.
    pub fn drop_iterative(self) {
        let mut stack: Vec<IIValue> = vec![self];
        while let Some(mut node) = stack.pop() {
            match &mut node {
                IIValue::List(xs) => stack.append(xs),
                IIValue::Map(m) => {
                    let old = core::mem::take(m);
                    for (k, v) in old {
                        stack.push(k);
                        stack.push(v);
                    }
                }
                IIValue::Set(s) => {
                    let old = core::mem::take(s);
                    for x in old {
                        stack.push(x);
                    }
                }
                IIValue::Record { fields, .. } => {
                    let old = core::mem::take(fields);
                    for (_, v) in old {
                        stack.push(v);
                    }
                }
                IIValue::Some(inner) => {
                    let moved = core::mem::replace(inner.as_mut(), IIValue::Unit);
                    stack.push(moved);
                }
                IIValue::Tag(_, inner) => {
                    let moved = core::mem::replace(inner.as_mut(), IIValue::Unit);
                    stack.push(moved);
                }
                _ => {}
            }
        }
    }
}

impl Clone for IIValue {
    /// Iteratively clones an [`IIValue`] tree without native stack recursion.
    fn clone(&self) -> Self {
        enum CloneFrame<'a> {
            List {
                items: &'a [IIValue],
                idx: usize,
                built: Vec<IIValue>,
            },
            Set {
                iter: alloc::collections::btree_set::Iter<'a, IIValue>,
                built: BTreeSet<IIValue>,
            },
            MapKey {
                iter: alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
                cur_val: &'a IIValue,
                built: BTreeMap<IIValue, IIValue>,
            },
            MapVal {
                iter: alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
                key_val: IIValue,
                built: BTreeMap<IIValue, IIValue>,
            },
            Record {
                name: String,
                iter: alloc::collections::btree_map::Iter<'a, String, IIValue>,
                pending_key: String,
                built: BTreeMap<String, IIValue>,
            },
            SomeWrap,
            TagWrap(String),
        }

        let mut frames: Vec<CloneFrame<'_>> = Vec::new();
        let mut cur: Option<&IIValue> = Some(self);
        let mut produced: Option<IIValue> = None;

        loop {
            if let Some(val) = cur.take() {
                match val {
                    IIValue::Unit => produced = Some(IIValue::Unit),
                    IIValue::Bool(b) => produced = Some(IIValue::Bool(*b)),
                    IIValue::Int(n) => produced = Some(IIValue::Int(*n)),
                    IIValue::Rat(r) => produced = Some(IIValue::Rat(*r)),
                    IIValue::Float(f) => produced = Some(IIValue::Float(*f)),
                    IIValue::Str(s) => produced = Some(IIValue::Str(s.clone())),
                    IIValue::Keyword(k) => produced = Some(IIValue::Keyword(k.clone())),
                    IIValue::None => produced = Some(IIValue::None),
                    IIValue::Some(inner) => {
                        frames.push(CloneFrame::SomeWrap);
                        cur = Some(inner);
                        continue;
                    }
                    IIValue::Tag(tag, inner) => {
                        frames.push(CloneFrame::TagWrap(tag.clone()));
                        cur = Some(inner);
                        continue;
                    }
                    IIValue::List(xs) => {
                        if xs.is_empty() {
                            produced = Some(IIValue::List(Vec::new()));
                        } else {
                            frames.push(CloneFrame::List {
                                items: xs.as_slice(),
                                idx: 1,
                                built: Vec::with_capacity(xs.len()),
                            });
                            cur = Some(&xs[0]);
                            continue;
                        }
                    }
                    IIValue::Set(s) => {
                        let mut iter = s.iter();
                        if let Some(first) = iter.next() {
                            frames.push(CloneFrame::Set {
                                iter,
                                built: BTreeSet::new(),
                            });
                            cur = Some(first);
                            continue;
                        } else {
                            produced = Some(IIValue::Set(BTreeSet::new()));
                        }
                    }
                    IIValue::Map(m) => {
                        let mut iter = m.iter();
                        if let Some((k, v)) = iter.next() {
                            frames.push(CloneFrame::MapKey {
                                iter,
                                cur_val: v,
                                built: BTreeMap::new(),
                            });
                            cur = Some(k);
                            continue;
                        } else {
                            produced = Some(IIValue::Map(BTreeMap::new()));
                        }
                    }
                    IIValue::Record { name, fields } => {
                        let mut iter = fields.iter();
                        if let Some((k, v)) = iter.next() {
                            frames.push(CloneFrame::Record {
                                name: name.clone(),
                                iter,
                                pending_key: k.clone(),
                                built: BTreeMap::new(),
                            });
                            cur = Some(v);
                            continue;
                        } else {
                            produced = Some(IIValue::Record {
                                name: name.clone(),
                                fields: BTreeMap::new(),
                            });
                        }
                    }
                }
            }

            let val = produced.take().expect("ii clone produced value");
            let Some(top) = frames.pop() else {
                return val;
            };
            match top {
                CloneFrame::SomeWrap => produced = Some(IIValue::Some(Box::new(val))),
                CloneFrame::TagWrap(tag) => produced = Some(IIValue::Tag(tag, Box::new(val))),
                CloneFrame::List {
                    items,
                    mut idx,
                    mut built,
                } => {
                    built.push(val);
                    if idx < items.len() {
                        let next = &items[idx];
                        idx += 1;
                        frames.push(CloneFrame::List { items, idx, built });
                        cur = Some(next);
                    } else {
                        produced = Some(IIValue::List(built));
                    }
                }
                CloneFrame::Set {
                    mut iter,
                    mut built,
                } => {
                    built.insert(val);
                    if let Some(next) = iter.next() {
                        frames.push(CloneFrame::Set { iter, built });
                        cur = Some(next);
                    } else {
                        produced = Some(IIValue::Set(built));
                    }
                }
                CloneFrame::MapKey {
                    iter,
                    cur_val,
                    built,
                } => {
                    frames.push(CloneFrame::MapVal {
                        iter,
                        key_val: val,
                        built,
                    });
                    cur = Some(cur_val);
                }
                CloneFrame::MapVal {
                    mut iter,
                    key_val,
                    mut built,
                } => {
                    built.insert(key_val, val);
                    if let Some((k, v)) = iter.next() {
                        frames.push(CloneFrame::MapKey {
                            iter,
                            cur_val: v,
                            built,
                        });
                        cur = Some(k);
                    } else {
                        produced = Some(IIValue::Map(built));
                    }
                }
                CloneFrame::Record {
                    name,
                    mut iter,
                    pending_key,
                    mut built,
                } => {
                    built.insert(pending_key, val);
                    if let Some((k, v)) = iter.next() {
                        frames.push(CloneFrame::Record {
                            name,
                            iter,
                            pending_key: k.clone(),
                            built,
                        });
                        cur = Some(v);
                    } else {
                        produced = Some(IIValue::Record { name, fields: built });
                    }
                }
            }
        }
    }
}

impl core::fmt::Debug for IIValue {
    /// Depth- and node-budget-bounded [`Debug`] formatting so arbitrarily deep
    /// trees cannot overflow the native stack during diagnostic printing.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fn fmt_bounded(
            val: &IIValue,
            f: &mut core::fmt::Formatter<'_>,
            depth: usize,
            budget: &mut usize,
        ) -> core::fmt::Result {
            if depth > 64 || *budget == 0 {
                return write!(f, "...");
            }
            *budget -= 1;
            match val {
                IIValue::Unit => write!(f, "Unit"),
                IIValue::Bool(b) => write!(f, "Bool({:?})", b),
                IIValue::Int(n) => write!(f, "Int({:?})", n),
                IIValue::Rat(r) => write!(f, "Rat({})", r),
                IIValue::Float(x) => write!(f, "Float({:?})", x),
                IIValue::Str(s) => write!(f, "Str({:?})", s),
                IIValue::Keyword(k) => write!(f, "Keyword(:{})", k),
                IIValue::None => write!(f, "None"),
                IIValue::Some(inner) => {
                    write!(f, "Some(")?;
                    fmt_bounded(inner, f, depth + 1, budget)?;
                    write!(f, ")")
                }
                IIValue::Tag(tag, inner) => {
                    write!(f, "Tag({:?}, ", tag)?;
                    fmt_bounded(inner, f, depth + 1, budget)?;
                    write!(f, ")")
                }
                IIValue::List(xs) => {
                    write!(f, "List([")?;
                    for (i, x) in xs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_bounded(x, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                IIValue::Set(s) => {
                    write!(f, "Set(#{{")?;
                    for (i, x) in s.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_bounded(x, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                IIValue::Map(m) => {
                    write!(f, "Map({{")?;
                    for (i, (k, v)) in m.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_bounded(k, f, depth + 1, budget)?;
                        write!(f, ": ")?;
                        fmt_bounded(v, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                IIValue::Record { name, fields } => {
                    write!(f, "Record({}, {{", name)?;
                    for (i, (k, v)) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        write!(f, "{}: ", k)?;
                        fmt_bounded(v, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
            }
        }
        let mut budget = 4096usize;
        fmt_bounded(self, f, 0, &mut budget)
    }
}

/// Shared step and byte budget tracker for `.ii` parsing and formatting.
pub(super) struct IIBudget {
    pub(super) max_bytes: usize,
    pub(super) max_steps: usize,
    pub(super) used_bytes: usize,
    pub(super) steps: usize,
}

impl IIBudget {
    pub(super) fn new(max_bytes: usize, max_steps: usize, initial_steps: usize) -> Self {
        Self {
            max_bytes,
            max_steps,
            used_bytes: 0,
            steps: initial_steps,
        }
    }

    #[inline]
    pub(super) fn charge_steps(&mut self, delta: usize) -> Result<(), IIError> {
        self.steps = self.steps.saturating_add(delta);
        if self.steps > self.max_steps {
            return Err(IIError::StepBudget);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn charge_bytes(&mut self, delta: usize) -> Result<(), IIError> {
        self.used_bytes = self.used_bytes.saturating_add(delta);
        if self.used_bytes > self.max_bytes {
            return Err(IIError::MemoryLimit(self.max_bytes));
        }
        Ok(())
    }

    #[inline]
    pub(super) fn release_bytes(&mut self, delta: usize) {
        self.used_bytes = self.used_bytes.saturating_sub(delta);
    }

    #[inline]
    pub(super) fn remaining_bytes(&self) -> usize {
        self.max_bytes.saturating_sub(self.used_bytes)
    }
}

/// Scans the tail of a kebab-case / snake_case `.ii` identifier starting at
/// byte offset `pos` (after the leading character).
pub(super) fn scan_ident_tail(s: &str, mut pos: usize) -> usize {
    let bytes = s.as_bytes();
    while pos < bytes.len() {
        let ch = s[pos..].chars().next().unwrap();
        if ch.is_alphanumeric() || ch == '_' {
            pos += ch.len_utf8();
        } else if ch == '-' {
            let next_pos = pos + 1;
            if let Some(next_ch) = s[next_pos..].chars().next() {
                if next_ch.is_alphanumeric() {
                    pos = next_pos + next_ch.len_utf8();
                    continue;
                }
            }
            break;
        } else {
            break;
        }
    }
    pos
}

impl PartialEq for IIValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for IIValue {}

impl PartialOrd for IIValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IIValue {
    fn cmp(&self, other: &Self) -> Ordering {
        enum CmpTask<'a> {
            Val(&'a IIValue, &'a IIValue),
            Str(&'a str, &'a str),
            Usize(usize, usize),
            Slices(&'a [IIValue], &'a [IIValue]),
            MapIters(
                alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
                alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
            ),
            SetIters(
                alloc::collections::btree_set::Iter<'a, IIValue>,
                alloc::collections::btree_set::Iter<'a, IIValue>,
            ),
            FieldIters(
                alloc::collections::btree_map::Iter<'a, String, IIValue>,
                alloc::collections::btree_map::Iter<'a, String, IIValue>,
            ),
        }

        let mut stack: Vec<CmpTask<'_>> = vec![CmpTask::Val(self, other)];
        while let Some(task) = stack.pop() {
            match task {
                CmpTask::Usize(a, b) => {
                    let ord = a.cmp(&b);
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                CmpTask::Str(a, b) => {
                    let ord = a.cmp(b);
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                CmpTask::Slices(a, b) => {
                    if let (Some((ah, at)), Some((bh, bt))) = (a.split_first(), b.split_first()) {
                        if !at.is_empty() && !bt.is_empty() {
                            stack.push(CmpTask::Slices(at, bt));
                        }
                        stack.push(CmpTask::Val(ah, bh));
                    }
                }
                CmpTask::MapIters(mut ia, mut ib) => {
                    if let (Some((ka, va)), Some((kb, vb))) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::MapIters(ia, ib));
                        stack.push(CmpTask::Val(va, vb));
                        stack.push(CmpTask::Val(ka, kb));
                    }
                }
                CmpTask::SetIters(mut ia, mut ib) => {
                    if let (Some(xa), Some(xb)) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::SetIters(ia, ib));
                        stack.push(CmpTask::Val(xa, xb));
                    }
                }
                CmpTask::FieldIters(mut ia, mut ib) => {
                    if let (Some((ka, va)), Some((kb, vb))) = (ia.next(), ib.next()) {
                        stack.push(CmpTask::FieldIters(ia, ib));
                        stack.push(CmpTask::Val(va, vb));
                        stack.push(CmpTask::Str(ka.as_str(), kb.as_str()));
                    }
                }
                CmpTask::Val(lhs, rhs) => {
                    if core::ptr::eq(lhs, rhs) {
                        continue;
                    }
                    let rank_ord = lhs.discriminant_rank().cmp(&rhs.discriminant_rank());
                    if rank_ord != Ordering::Equal {
                        return rank_ord;
                    }
                    let ord = match (lhs, rhs) {
                        (IIValue::Unit, IIValue::Unit) | (IIValue::None, IIValue::None) => {
                            Ordering::Equal
                        }
                        (IIValue::Bool(a), IIValue::Bool(b)) => a.cmp(b),
                        (IIValue::Int(a), IIValue::Int(b)) => a.cmp(b),
                        (IIValue::Rat(a), IIValue::Rat(b)) => a.cmp(b),
                        (IIValue::Float(a), IIValue::Float(b)) => cmp_f64_canonical(*a, *b),
                        (IIValue::Str(a), IIValue::Str(b))
                        | (IIValue::Keyword(a), IIValue::Keyword(b)) => a.cmp(b),
                        (IIValue::List(a), IIValue::List(b)) => {
                            stack.push(CmpTask::Usize(a.len(), b.len()));
                            if !a.is_empty() && !b.is_empty() {
                                stack.push(CmpTask::Slices(a.as_slice(), b.as_slice()));
                            }
                            Ordering::Equal
                        }
                        (IIValue::Map(a), IIValue::Map(b)) => {
                            stack.push(CmpTask::Usize(a.len(), b.len()));
                            if !a.is_empty() && !b.is_empty() {
                                stack.push(CmpTask::MapIters(a.iter(), b.iter()));
                            }
                            Ordering::Equal
                        }
                        (IIValue::Set(a), IIValue::Set(b)) => {
                            stack.push(CmpTask::Usize(a.len(), b.len()));
                            if !a.is_empty() && !b.is_empty() {
                                stack.push(CmpTask::SetIters(a.iter(), b.iter()));
                            }
                            Ordering::Equal
                        }
                        (
                            IIValue::Record {
                                name: na,
                                fields: fa,
                            },
                            IIValue::Record {
                                name: nb,
                                fields: fb,
                            },
                        ) => {
                            let name_ord = na.cmp(nb);
                            if name_ord != Ordering::Equal {
                                name_ord
                            } else {
                                stack.push(CmpTask::Usize(fa.len(), fb.len()));
                                if !fa.is_empty() && !fb.is_empty() {
                                    stack.push(CmpTask::FieldIters(fa.iter(), fb.iter()));
                                }
                                Ordering::Equal
                            }
                        }
                        (IIValue::Some(a), IIValue::Some(b)) => {
                            stack.push(CmpTask::Val(a, b));
                            Ordering::Equal
                        }
                        (IIValue::Tag(ta, va), IIValue::Tag(tb, vb)) => {
                            let tag_ord = ta.cmp(tb);
                            if tag_ord != Ordering::Equal {
                                tag_ord
                            } else {
                                stack.push(CmpTask::Val(va, vb));
                                Ordering::Equal
                            }
                        }
                        _ => unreachable!("discriminant ranks matched"),
                    };
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
            }
        }
        Ordering::Equal
    }
}

/// Callback transforming or validating a tagged literal payload `#tag <val>`.
pub type TagHandler = Arc<dyn Fn(IIValue) -> Result<IIValue, String> + Send + Sync>;

/// Registry of host-registered custom `.ii` tagged literal handlers.
///
/// Built-in tags (`#inst`, `#uuid`, `#rat`, `#float`) are always validated by
/// default; registering a custom handler for a tag overrides or extends how
/// that tag is decoded during [`parse_with_registry`], [`parse_with_options`],
/// or `std.ii.parse` inside a configured [`Host`](crate::Host).
#[derive(Clone, Default)]
pub struct TagRegistry {
    handlers: BTreeMap<String, TagHandler>,
    strict: bool,
}

impl core::fmt::Debug for TagRegistry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TagRegistry")
            .field("tags", &self.handlers.keys().collect::<Vec<_>>())
            .field("strict", &self.strict)
            .finish()
    }
}

impl TagRegistry {
    /// Creates an empty tag registry (unknown tags pass through as
    /// [`IIValue::Tag`] while built-ins `#inst`, `#uuid`, `#rat`, `#float` are
    /// validated).
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a custom tag handler for `tag` (without the leading `#`, e.g.
    /// `"cents"` or `"vault/secret"`). Returns [`IIError::Syntax`] if `tag` is
    /// not a valid `.ii` tag identifier.
    pub fn register<F>(&mut self, tag: impl Into<String>, handler: F) -> Result<&mut Self, IIError>
    where
        F: Fn(IIValue) -> Result<IIValue, String> + Send + Sync + 'static,
    {
        let name = tag.into();
        if !is_valid_tag_name(&name) {
            return Err(IIError::syntax(format!(
                "Invalid ii tag name `{}` (must match `[a-zA-Z][a-zA-Z0-9_-]*(.[a-zA-Z_][a-zA-Z0-9_-]*)*(/[a-zA-Z_][a-zA-Z0-9_-]*)?`)",
                name
            )));
        }
        self.handlers.insert(name, Arc::new(handler));
        Ok(self)
    }

    /// Builder variant of [`TagRegistry::register`].
    pub fn with_tag<F>(mut self, tag: impl Into<String>, handler: F) -> Result<Self, IIError>
    where
        F: Fn(IIValue) -> Result<IIValue, String> + Send + Sync + 'static,
    {
        self.register(tag, handler)?;
        Ok(self)
    }

    /// When `strict` is `true`, parsing rejects any tag that is neither a
    /// built-in (`inst`, `uuid`, `rat`, `float`) nor registered in this
    /// registry.
    pub fn with_strict(mut self, strict: bool) -> Self {
        self.strict = strict;
        self
    }

    /// Returns whether unknown tags are rejected.
    pub fn is_strict(&self) -> bool {
        self.strict
    }

    /// Looks up a registered handler by tag name.
    pub fn get(&self, tag: &str) -> Option<&TagHandler> {
        self.handlers.get(tag)
    }

    /// Returns `true` if no custom handlers are registered and strict mode is off.
    pub fn is_empty(&self) -> bool {
        self.handlers.is_empty() && !self.strict
    }
}

/// Configurable bounds and tag registry for [`parse_with_options`].
#[derive(Debug, Clone)]
pub struct ParseOptions<'a> {
    pub max_depth: usize,
    pub max_bytes: usize,
    pub max_steps: usize,
    pub tags: Option<&'a TagRegistry>,
}

impl Default for ParseOptions<'_> {
    fn default() -> Self {
        Self {
            max_depth: MAX_II_DEPTH,
            max_bytes: DEFAULT_MAX_II_BYTES,
            max_steps: usize::MAX,
            tags: None,
        }
    }
}

/// Parses an inert `.ii` document into an [`IIValue`] using default safety
/// limits (`MAX_II_DEPTH = 64`, 64 MiB allocation cap) and built-in tag
/// validation (`#inst`, `#uuid`, `#rat`, `#float`).
pub fn parse(input: &str) -> Result<IIValue, IIError> {
    parse_with_options(input, &ParseOptions::default())
}

/// Parses an inert `.ii` document with host-registered custom tags in
/// `registry` and default safety limits.
pub fn parse_with_registry(input: &str, registry: &TagRegistry) -> Result<IIValue, IIError> {
    let opts = ParseOptions {
        tags: Some(registry),
        ..ParseOptions::default()
    };
    parse_with_options(input, &opts)
}

/// Parses an inert `.ii` document with explicit depth (clamped to
/// [`MAX_SAFE_II_DEPTH`]), memory, step, and custom-tag options.
pub fn parse_with_options(input: &str, opts: &ParseOptions<'_>) -> Result<IIValue, IIError> {
    let capped_depth = opts.max_depth.min(MAX_SAFE_II_DEPTH);
    let (val, _, _) = parse::parse_ii_value(
        input,
        opts.tags,
        capped_depth,
        opts.max_bytes,
        opts.max_steps,
    )?;
    Ok(val)
}

/// Computes iterative depth and approximate byte footprint of an [`IIValue`]
/// returned by a custom tag handler so callbacks cannot bypass sandbox limits.
pub(crate) fn measure_ii_value(
    root: &IIValue,
    max_depth: usize,
    max_bytes: usize,
) -> Result<usize, IIError> {
    let mut stack: Vec<(&IIValue, usize)> = vec![(root, 0)];
    let mut bytes = 0usize;
    let mut charge = |n: usize| -> Result<(), IIError> {
        bytes = bytes.saturating_add(n);
        if bytes > max_bytes {
            return Err(IIError::MemoryLimit(max_bytes));
        }
        Ok(())
    };
    while let Some((node, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(IIError::syntax(format!(
                "ii nesting depth limit ({}) exceeded",
                max_depth
            )));
        }
        charge(core::mem::size_of::<IIValue>())?;
        match node {
            IIValue::Unit
            | IIValue::Bool(_)
            | IIValue::Int(_)
            | IIValue::Rat(_)
            | IIValue::Float(_)
            | IIValue::None => {}
            IIValue::Str(s) | IIValue::Keyword(s) => charge(s.len())?,
            IIValue::List(xs) => {
                for x in xs {
                    stack.push((x, depth + 1));
                }
            }
            IIValue::Set(s) => {
                for x in s {
                    stack.push((x, depth + 1));
                }
            }
            IIValue::Map(m) => {
                for (k, v) in m {
                    stack.push((k, depth + 1));
                    stack.push((v, depth + 1));
                }
            }
            IIValue::Record { name, fields } => {
                charge(name.len())?;
                for (k, v) in fields {
                    charge(k.len())?;
                    stack.push((v, depth + 1));
                }
            }
            IIValue::Some(inner) => stack.push((inner, depth + 1)),
            IIValue::Tag(tag, inner) => {
                charge(tag.len())?;
                stack.push((inner, depth + 1));
            }
        }
    }
    Ok(bytes)
}

/// Iteratively converts an [`IIValue`] into the KikkoScript `II` ADT [`Data`].
pub(crate) fn ii_value_to_data(root: &IIValue) -> Data {
    enum BuildFrame<'a> {
        List {
            items: &'a [IIValue],
            idx: usize,
            built: Vec<Data>,
        },
        Set {
            iter: alloc::collections::btree_set::Iter<'a, IIValue>,
            built: BTreeSet<Data>,
        },
        MapKey {
            iter: alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
            cur_val: &'a IIValue,
            built: BTreeMap<Data, Data>,
        },
        MapVal {
            iter: alloc::collections::btree_map::Iter<'a, IIValue, IIValue>,
            key_data: Data,
            built: BTreeMap<Data, Data>,
        },
        Record {
            name: &'a str,
            iter: alloc::collections::btree_map::Iter<'a, String, IIValue>,
            pending_key: String,
            built: BTreeMap<Data, Data>,
        },
        SomeWrap,
        TagWrap(&'a str),
    }

    let mut frames: Vec<BuildFrame<'_>> = Vec::new();
    let mut cur: Option<&IIValue> = Some(root);
    let mut produced: Option<Data> = None;

    loop {
        if let Some(val) = cur.take() {
            match val {
                IIValue::Unit => produced = Some(Data::label("II-Unit", Data::Unit)),
                IIValue::Bool(b) => produced = Some(Data::label("II-Bool", Data::Boolean(*b))),
                IIValue::Int(n) => produced = Some(Data::label("II-Int", Data::Integer(*n))),
                IIValue::Rat(r) => {
                    produced = Some(Data::label("II-Rat", Data::Rat(Box::new(*r))));
                }
                IIValue::Float(f) => produced = Some(Data::label("II-Float", Data::Float(*f))),
                IIValue::Str(s) => {
                    produced = Some(Data::label("II-Str", Data::string(s.clone())));
                }
                IIValue::Keyword(k) => {
                    produced = Some(Data::label("II-Keyword", Data::keyword(k.clone())));
                }
                IIValue::None => produced = Some(Data::label("II-None", Data::Unit)),
                IIValue::Some(inner) => {
                    frames.push(BuildFrame::SomeWrap);
                    cur = Some(inner);
                    continue;
                }
                IIValue::Tag(tag, inner) => {
                    frames.push(BuildFrame::TagWrap(tag.as_str()));
                    cur = Some(inner);
                    continue;
                }
                IIValue::List(xs) => {
                    if xs.is_empty() {
                        produced = Some(Data::label("II-List", Data::list(Vec::new())));
                    } else {
                        frames.push(BuildFrame::List {
                            items: xs.as_slice(),
                            idx: 1,
                            built: Vec::with_capacity(xs.len()),
                        });
                        cur = Some(&xs[0]);
                        continue;
                    }
                }
                IIValue::Set(s) => {
                    let mut iter = s.iter();
                    if let Some(first) = iter.next() {
                        frames.push(BuildFrame::Set {
                            iter,
                            built: BTreeSet::new(),
                        });
                        cur = Some(first);
                        continue;
                    } else {
                        produced = Some(Data::label("II-Set", Data::set(BTreeSet::new())));
                    }
                }
                IIValue::Map(m) => {
                    let mut iter = m.iter();
                    if let Some((k, v)) = iter.next() {
                        frames.push(BuildFrame::MapKey {
                            iter,
                            cur_val: v,
                            built: BTreeMap::new(),
                        });
                        cur = Some(k);
                        continue;
                    } else {
                        produced = Some(Data::label("II-Map", Data::map(BTreeMap::new())));
                    }
                }
                IIValue::Record { name, fields } => {
                    let mut iter = fields.iter();
                    if let Some((k, v)) = iter.next() {
                        frames.push(BuildFrame::Record {
                            name: name.as_str(),
                            iter,
                            pending_key: k.clone(),
                            built: BTreeMap::new(),
                        });
                        cur = Some(v);
                        continue;
                    } else {
                        produced = Some(Data::label(
                            "II-Record",
                            Data::tuple(vec![
                                Data::string(name.clone()),
                                Data::map(BTreeMap::new()),
                            ]),
                        ));
                    }
                }
            }
        }

        let val = produced.take().expect("ii conversion produced value");
        let Some(top) = frames.pop() else {
            return val;
        };
        match top {
            BuildFrame::SomeWrap => {
                produced = Some(Data::label("II-Some", val));
            }
            BuildFrame::TagWrap(tag) => {
                produced = Some(Data::label(
                    "II-Tag",
                    Data::tuple(vec![Data::string(tag.to_string()), val]),
                ));
            }
            BuildFrame::List {
                items,
                mut idx,
                mut built,
            } => {
                built.push(val);
                if idx < items.len() {
                    let next = &items[idx];
                    idx += 1;
                    frames.push(BuildFrame::List { items, idx, built });
                    cur = Some(next);
                } else {
                    produced = Some(Data::label("II-List", Data::list(built)));
                }
            }
            BuildFrame::Set {
                mut iter,
                mut built,
            } => {
                built.insert(val);
                if let Some(next) = iter.next() {
                    frames.push(BuildFrame::Set { iter, built });
                    cur = Some(next);
                } else {
                    produced = Some(Data::label("II-Set", Data::set(built)));
                }
            }
            BuildFrame::MapKey {
                iter,
                cur_val,
                built,
            } => {
                frames.push(BuildFrame::MapVal {
                    iter,
                    key_data: val,
                    built,
                });
                cur = Some(cur_val);
            }
            BuildFrame::MapVal {
                mut iter,
                key_data,
                mut built,
            } => {
                built.insert(key_data, val);
                if let Some((k, v)) = iter.next() {
                    frames.push(BuildFrame::MapKey {
                        iter,
                        cur_val: v,
                        built,
                    });
                    cur = Some(k);
                } else {
                    produced = Some(Data::label("II-Map", Data::map(built)));
                }
            }
            BuildFrame::Record {
                name,
                mut iter,
                pending_key,
                mut built,
            } => {
                built.insert(Data::string(pending_key), val);
                if let Some((k, v)) = iter.next() {
                    frames.push(BuildFrame::Record {
                        name,
                        iter,
                        pending_key: k.clone(),
                        built,
                    });
                    cur = Some(v);
                } else {
                    produced = Some(Data::label(
                        "II-Record",
                        Data::tuple(vec![Data::string(name.to_string()), Data::map(built)]),
                    ));
                }
            }
        }
    }
}

/// Iteratively converts a KikkoScript `II` ADT [`Data`] value into an [`IIValue`]
/// while enforcing explicit depth and cumulative byte/node caps (preventing
/// shared-`Arc` DAG amplification from exhausting host memory).
pub(crate) fn data_to_ii_value_bounded(
    root: &Data,
    max_depth: usize,
    max_bytes: usize,
) -> Result<IIValue, IIError> {
    let capped_depth = max_depth.min(MAX_SAFE_II_DEPTH);
    let node_cost = core::mem::size_of::<IIValue>().max(32);
    let mut bytes_used: usize = 0;
    let charge = |used: &mut usize, delta: usize| -> Result<(), IIError> {
        let next = used.saturating_add(delta);
        if next > max_bytes {
            return Err(IIError::MemoryLimit(max_bytes));
        }
        *used = next;
        Ok(())
    };

    enum BuildFrame<'a> {
        List {
            items: &'a [Data],
            idx: usize,
            built: Vec<IIValue>,
        },
        Set {
            iter: alloc::collections::btree_set::Iter<'a, Data>,
            built: BTreeSet<IIValue>,
        },
        MapKey {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            cur_val: &'a Data,
            built: BTreeMap<IIValue, IIValue>,
        },
        MapVal {
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            key_val: IIValue,
            built: BTreeMap<IIValue, IIValue>,
        },
        Record {
            name: String,
            iter: alloc::collections::btree_map::Iter<'a, Data, Data>,
            pending_key: String,
            built: BTreeMap<String, IIValue>,
        },
        SomeWrap,
        TagWrap(String),
    }

    let mut frames: Vec<BuildFrame<'_>> = Vec::new();
    let mut cur: Option<&Data> = Some(root);
    let mut produced: Option<IIValue> = None;

    loop {
        if let Some(val) = cur.take() {
            if frames.len() > capped_depth {
                return Err(IIError::syntax(format!(
                    "ii nesting depth limit ({}) exceeded",
                    capped_depth
                )));
            }
            charge(&mut bytes_used, node_cost)?;
            let Data::Label(lbl) = val else {
                return Err(IIError::type_error(format!(
                    "Expected an `II` ADT value, found '{}'",
                    val.format_preview(128)
                )));
            };
            match lbl.0.as_str() {
                "II-Unit" => match lbl.1 {
                    Data::Unit => produced = Some(IIValue::Unit),
                    _ => return Err(IIError::type_error("Invalid `II-Unit` payload".into())),
                },
                "II-Bool" => match lbl.1 {
                    Data::Boolean(b) => produced = Some(IIValue::Bool(b)),
                    _ => return Err(IIError::type_error("Invalid `II-Bool` payload".into())),
                },
                "II-Int" => match lbl.1 {
                    Data::Integer(n) => produced = Some(IIValue::Int(n)),
                    _ => return Err(IIError::type_error("Invalid `II-Int` payload".into())),
                },
                "II-Rat" => match &lbl.1 {
                    Data::Rat(r) => produced = Some(IIValue::Rat(**r)),
                    _ => return Err(IIError::type_error("Invalid `II-Rat` payload".into())),
                },
                "II-Float" => match lbl.1 {
                    Data::Float(f) => produced = Some(IIValue::Float(f)),
                    _ => return Err(IIError::type_error("Invalid `II-Float` payload".into())),
                },
                "II-Str" => match &lbl.1 {
                    Data::String(s) => {
                        charge(&mut bytes_used, s.as_str().len())?;
                        produced = Some(IIValue::Str(s.as_str().to_string()));
                    }
                    _ => return Err(IIError::type_error("Invalid `II-Str` payload".into())),
                },
                "II-Keyword" => match &lbl.1 {
                    Data::Keyword(k) => {
                        charge(&mut bytes_used, k.as_str().len())?;
                        produced = Some(IIValue::Keyword(k.as_str().to_string()));
                    }
                    _ => return Err(IIError::type_error("Invalid `II-Keyword` payload".into())),
                },
                "II-None" => match lbl.1 {
                    Data::Unit => produced = Some(IIValue::None),
                    _ => return Err(IIError::type_error("Invalid `II-None` payload".into())),
                },
                "II-Some" => {
                    frames.push(BuildFrame::SomeWrap);
                    cur = Some(&lbl.1);
                    continue;
                }
                "II-Tag" => match &lbl.1 {
                    Data::Tuple(items) if items.len() == 2 => {
                        let Data::String(tag) = &items[0] else {
                            return Err(IIError::type_error(
                                "`II-Tag` expects `(String, II)` payload".into(),
                            ));
                        };
                        charge(&mut bytes_used, tag.as_str().len())?;
                        frames.push(BuildFrame::TagWrap(tag.as_str().to_string()));
                        cur = Some(&items[1]);
                        continue;
                    }
                    _ => {
                        return Err(IIError::type_error(
                            "`II-Tag` expects `(String, II)` payload".into(),
                        ))
                    }
                },
                "II-List" => match &lbl.1 {
                    Data::List(xs) => {
                        if xs.is_empty() {
                            produced = Some(IIValue::List(Vec::new()));
                        } else {
                            let cap = xs.len().min(64);
                            frames.push(BuildFrame::List {
                                items: xs.as_slice(),
                                idx: 1,
                                built: Vec::with_capacity(cap),
                            });
                            cur = Some(&xs[0]);
                            continue;
                        }
                    }
                    _ => return Err(IIError::type_error("Invalid `II-List` payload".into())),
                },
                "II-Set" => match &lbl.1 {
                    Data::Set(s) => {
                        let mut iter = s.iter();
                        if let Some(first) = iter.next() {
                            frames.push(BuildFrame::Set {
                                iter,
                                built: BTreeSet::new(),
                            });
                            cur = Some(first);
                            continue;
                        } else {
                            produced = Some(IIValue::Set(BTreeSet::new()));
                        }
                    }
                    _ => return Err(IIError::type_error("Invalid `II-Set` payload".into())),
                },
                "II-Map" => match &lbl.1 {
                    Data::Map(m) => {
                        let mut iter = m.iter();
                        if let Some((k, v)) = iter.next() {
                            frames.push(BuildFrame::MapKey {
                                iter,
                                cur_val: v,
                                built: BTreeMap::new(),
                            });
                            cur = Some(k);
                            continue;
                        } else {
                            produced = Some(IIValue::Map(BTreeMap::new()));
                        }
                    }
                    _ => return Err(IIError::type_error("Invalid `II-Map` payload".into())),
                },
                "II-Record" => match &lbl.1 {
                    Data::Tuple(items) if items.len() == 2 => {
                        let (Data::String(name), Data::Map(fields)) = (&items[0], &items[1]) else {
                            return Err(IIError::type_error(
                                "`II-Record` expects `(String, Map[String, II])` payload".into(),
                            ));
                        };
                        charge(&mut bytes_used, name.as_str().len())?;
                        let mut iter = fields.iter();
                        if let Some((k, v)) = iter.next() {
                            let Data::String(ks) = k else {
                                return Err(IIError::type_error(
                                    "`II-Record` field keys must be Strings".into(),
                                ));
                            };
                            charge(&mut bytes_used, ks.as_str().len().saturating_add(32))?;
                            frames.push(BuildFrame::Record {
                                name: name.as_str().to_string(),
                                iter,
                                pending_key: ks.as_str().to_string(),
                                built: BTreeMap::new(),
                            });
                            cur = Some(v);
                            continue;
                        } else {
                            produced = Some(IIValue::Record {
                                name: name.as_str().to_string(),
                                fields: BTreeMap::new(),
                            });
                        }
                    }
                    _ => {
                        return Err(IIError::type_error(
                            "`II-Record` expects `(String, Map[String, II])` payload".into(),
                        ))
                    }
                },
                other => {
                    return Err(IIError::type_error(format!(
                        "Unknown `II` constructor `{}`",
                        other
                    )));
                }
            }
        }

        let Some(val) = produced.take() else {
            return Err(IIError::type_error(
                "Internal ii conversion state error".into(),
            ));
        };
        let Some(top) = frames.pop() else {
            return Ok(val);
        };
        match top {
            BuildFrame::SomeWrap => produced = Some(IIValue::Some(Box::new(val))),
            BuildFrame::TagWrap(tag) => produced = Some(IIValue::Tag(tag, Box::new(val))),
            BuildFrame::List {
                items,
                mut idx,
                mut built,
            } => {
                built.push(val);
                if idx < items.len() {
                    let next = &items[idx];
                    idx += 1;
                    frames.push(BuildFrame::List { items, idx, built });
                    cur = Some(next);
                } else {
                    produced = Some(IIValue::List(built));
                }
            }
            BuildFrame::Set {
                mut iter,
                mut built,
            } => {
                built.insert(val);
                if let Some(next) = iter.next() {
                    frames.push(BuildFrame::Set { iter, built });
                    cur = Some(next);
                } else {
                    produced = Some(IIValue::Set(built));
                }
            }
            BuildFrame::MapKey {
                iter,
                cur_val,
                built,
            } => {
                frames.push(BuildFrame::MapVal {
                    iter,
                    key_val: val,
                    built,
                });
                cur = Some(cur_val);
            }
            BuildFrame::MapVal {
                mut iter,
                key_val,
                mut built,
            } => {
                built.insert(key_val, val);
                if let Some((k, v)) = iter.next() {
                    frames.push(BuildFrame::MapKey {
                        iter,
                        cur_val: v,
                        built,
                    });
                    cur = Some(k);
                } else {
                    produced = Some(IIValue::Map(built));
                }
            }
            BuildFrame::Record {
                name,
                mut iter,
                pending_key,
                mut built,
            } => {
                built.insert(pending_key, val);
                if let Some((k, v)) = iter.next() {
                    let Data::String(ks) = k else {
                        return Err(IIError::type_error(
                            "`II-Record` field keys must be Strings".into(),
                        ));
                    };
                    charge(&mut bytes_used, ks.as_str().len().saturating_add(32))?;
                    frames.push(BuildFrame::Record {
                        name,
                        iter,
                        pending_key: ks.as_str().to_string(),
                        built,
                    });
                    cur = Some(v);
                } else {
                    produced = Some(IIValue::Record { name, fields: built });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_std_core_ii_roundtrip() {
        let doc = r#"
;; Header comment
{
    :db/host "127.0.0.1",
    :db/port 5432,
    :env :prod,
    :db/timeout 0.1,
    :db/ratio #rat "1/3",
    :db/scale 1.5e-2,
    :db/flags #{:tls, :pool},
    :db/tags [Some "a", None, ()],
    :db/created #inst "2026-12-18T06:00:00Z",
    :db/id #uuid "550e8400-e29b-41d4-a716-446655440000",
    :db/raw 'C:\Users\name\${not-eval}',
    :db/heredoc '''
        line 1
          line 2
        ''',
    :db/cfg Server-Cfg { host = "app", retries = 3 },
    #_ :discarded-key #_ 999
}
"#;
        let val = parse(doc).expect("valid ii document");
        assert_eq!(val.get_kw("db/host"), Some(&IIValue::Str("127.0.0.1".into())));
        assert_eq!(val.get_kw("db/port"), Some(&IIValue::Int(5432)));
        assert_eq!(val.get_kw("env"), Some(&IIValue::Keyword("prod".into())));
        assert_eq!(
            val.get_kw("db/timeout"),
            Some(&IIValue::Rat(Rat::new(1, 10).unwrap()))
        );
        assert_eq!(
            val.get_kw("db/ratio"),
            Some(&IIValue::Rat(Rat::new(1, 3).unwrap()))
        );
        assert_eq!(val.get_kw("db/scale"), Some(&IIValue::Float(1.5e-2)));
        assert_eq!(
            val.get_kw("db/raw"),
            Some(&IIValue::Str(r"C:\Users\name\${not-eval}".into()))
        );
        assert_eq!(
            val.get_kw("db/heredoc"),
            Some(&IIValue::Str("line 1\n  line 2".into()))
        );
        let cfg = val.get_kw("db/cfg").unwrap();
        assert_eq!(cfg.get_field("host"), Some(&IIValue::Str("app".into())));
        assert_eq!(cfg.get_field("retries"), Some(&IIValue::Int(3)));

        // Compact and pretty round-trip losslessly.
        let compact = stringify(&val);
        let pretty = stringify_pretty(&val);
        assert_eq!(parse(&compact).unwrap(), val);
        assert_eq!(parse(&pretty).unwrap(), val);

        // Comment-preserving formatter is idempotent and semantically identical.
        let formatted = format(doc).expect("format ii");
        assert!(formatted.contains(";; Header comment"));
        assert!(formatted.contains("#_"));
        assert!(formatted.contains(":db/host"));
        assert_eq!(format(&formatted).unwrap(), formatted);
        assert_eq!(parse(&formatted).unwrap(), val);

        // Single-semicolon comments are rejected uniformly in `.ii`.
        assert!(parse("; single semi\n1").is_err());
        assert!(format("; single semi\n1").is_err());
        assert!(parse(";; double\n;;; triple\n;;;; quad\n1").is_ok());
        assert!(format(";; double\n;;; triple\n;;;; quad\n1").is_ok());

        // Data round-trip preserves exact structure.
        let data = val.to_ii_data();
        assert_eq!(IIValue::from_ii_data(&data).unwrap(), val);
    }

    #[test]
    fn no_std_rejects_duplicates_bad_tags_and_deep_nesting() {
        assert!(parse("{ :a 1, :a 2 }").is_err());
        assert!(parse("#:db{ :host \"a\" }").is_err());
        assert!(parse("#{:a, :a}").is_err());
        assert!(parse("Rec { a = 1, a = 2 }").is_err());
        assert!(parse(r#"#inst "2026-02-29T00:00:00Z""#).is_err());
        assert!(parse(r#"#inst "2024-02-29T00:00:00Z""#).is_ok());
        assert!(parse(r#"#uuid "not-a-uuid""#).is_err());
        assert!(parse(r#"#rat "1/0""#).is_err());
        assert!(parse("#_").is_err());
        assert!(parse("[1, , 2]").is_err());
        assert!(parse("1 2").is_err());

        // Deep wrappers hit depth limit cleanly without stack overflow.
        let deep_some = format!("{}1", "Some ".repeat(300));
        assert!(parse(&deep_some).is_err());
        let deep_tag = format!("{}1", "#x ".repeat(300));
        assert!(parse(&deep_tag).is_err());
        let deep_parens = format!("{}1{}", "(".repeat(300), ")".repeat(300));
        assert!(parse(&deep_parens).is_err());
    }

    #[test]
    fn no_std_custom_tag_registry() {
        let reg = TagRegistry::new()
            .with_tag("cents", |v| match v {
                IIValue::Int(n) => Rat::new(n as i128, 100)
                    .map(IIValue::Rat)
                    .map_err(|e| e.to_string()),
                _ => Err("expected Int for #cents".into()),
            })
            .unwrap()
            .with_strict(true);

        let parsed = parse_with_registry("{ :price #cents 1999 }", &reg).unwrap();
        assert_eq!(
            parsed.get_kw("price"),
            Some(&IIValue::Rat(Rat::new(1999, 100).unwrap()))
        );
        assert!(parse_with_registry("#unknown 1", &reg).is_err());
        assert!(parse_with_registry(r#"#uuid "550e8400-e29b-41d4-a716-446655440000""#, &reg).is_ok());
    }
}
