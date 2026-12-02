use crate::{data::Data, inject::Inject};

/// Marker trait implemented by `#[derive(Effect)]` associating a Rust effect
/// struct with its KikkoScript effect name.
pub trait EffectType: Inject {
    const NAME: &'static str;
}

/// An algebraic effect raised by a suspended [`Fiber`] to its host scheduler.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    name: String,
    unmatched_data: Option<Data>,
}

impl Effect {
    pub fn new(name: impl Into<String>, data: Data) -> Self {
        Effect {
            name: name.into(),
            unmatched_data: Some(data),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn data(&self) -> Option<&Data> {
        self.unmatched_data.as_ref()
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
