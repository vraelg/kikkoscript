use std::sync::atomic::{AtomicU64, Ordering};

use crate::{data::Data, inject::Inject};

static NEXT_EFFECT_ID: AtomicU64 = AtomicU64::new(1);

/// Generative nominal identity allocated whenever an `effect Name` declaration
/// executes at runtime.
///
/// Two unrelated `effect Read` declarations in different modules (or different
/// instantiations of a parameterized module) receive distinct `EffectId`s and
/// never collide when matched by an in-language `handle` block.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EffectId(pub u64);

impl EffectId {
    /// Allocates a globally unique monotonic [`EffectId`].
    pub fn fresh() -> EffectId {
        EffectId(NEXT_EFFECT_ID.fetch_add(1, Ordering::Relaxed))
    }
}

/// Marker trait implemented by `#[derive(Effect)]` associating a Rust effect
/// struct with its KikkoScript effect name.
pub trait EffectType: Inject {
    const NAME: &'static str;
}

/// An algebraic effect raised by a suspended [`Fiber`] to an enclosing `handle`
/// block or its host scheduler.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    id: EffectId,
    name: String,
    unmatched_data: Option<Data>,
}

impl Effect {
    pub fn new(id: EffectId, name: impl Into<String>, data: Data) -> Self {
        Effect {
            id,
            name: name.into(),
            unmatched_data: Some(data),
        }
    }

    pub fn id(&self) -> EffectId {
        self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn data(&self) -> Option<&Data> {
        self.unmatched_data.as_ref()
    }

    /// Consumes this effect and returns its payload `Data` (or `Data::Unit` if
    /// already consumed).
    pub fn into_data(mut self) -> Data {
        self.unmatched_data.take().unwrap_or(Data::Unit)
    }

    /// Attempts to match and deserialize this effect into a typed Rust struct
    /// implementing [`EffectType`] (typically via `#[derive(Effect)]`).
    pub fn matches<T: EffectType>(&mut self) -> Option<T> {
        if self.name != T::NAME {
            return None;
        }
        let data = self.unmatched_data.take()?;
        match T::deserialize(data) {
            Some(typed) => Some(typed),
            None => None,
        }
    }

    /// Matches this effect by name without deserializing its payload.
    pub fn matches_raw(&mut self, name: &str) -> Option<Data> {
        if self.name == name {
            self.unmatched_data.take()
        } else {
            None
        }
    }
}
