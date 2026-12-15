use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::sync::atomic::{AtomicU64, Ordering};

use crate::{data::Data, inject::Inject};

/// Reserved [`EffectId`] for serious/fatal conditions raised by `raise` or
/// recoverable VM errors (`Zero-Div`, `Missing-Field`, `Match-Fail`).
pub const CONDITION_EFFECT_ID: EffectId = EffectId(1);

/// Reserved [`EffectId`] for advisory warnings raised by `warn`. Unhandled
/// warnings resume automatically with `()` at the top level.
pub const WARNING_EFFECT_ID: EffectId = EffectId(2);

/// Reserved [`EffectId`] for the standard library's `std.par` `Par-Map` effect,
/// distinguishing it from any user-declared `effect Par-Map`.
pub const PAR_MAP_EFFECT_ID: EffectId = EffectId(3);

static NEXT_EFFECT_ID: AtomicU64 = AtomicU64::new(100);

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

    /// Returns `true` if this id belongs to the built-in Condition / Warning
    /// protocol.
    pub fn is_condition(self) -> bool {
        self == CONDITION_EFFECT_ID || self == WARNING_EFFECT_ID
    }
}

/// Marker trait implemented by `#[derive(Effect)]` associating a Rust effect
/// struct with its KikkoScript effect name.
pub trait EffectType: Inject {
    const NAME: &'static str;
}

/// An algebraic effect or Lisp-style condition raised by a suspended [`Fiber`]
/// to an enclosing `handle` block or its host scheduler.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    id: EffectId,
    name: String,
    unmatched_data: Option<Data>,
    /// Active restart names discovered while bubbling outward through live
    /// `restart` scopes (ordered innermost-first).
    restarts: Vec<String>,
}

impl Effect {
    pub fn new(id: EffectId, name: impl Into<String>, data: Data) -> Self {
        Effect {
            id,
            name: name.into(),
            unmatched_data: Some(data),
            restarts: Vec::new(),
        }
    }

    /// Constructs a serious condition (`CONDITION_EFFECT_ID`) that becomes a
    /// runtime `Trace` error if unhandled at top level.
    pub fn condition(data: Data) -> Self {
        Effect::new(CONDITION_EFFECT_ID, "Condition", data)
    }

    /// Constructs a non-fatal advisory warning (`WARNING_EFFECT_ID`) that
    /// auto-resumes with `()` if unhandled at top level.
    pub fn warning(data: Data) -> Self {
        Effect::new(WARNING_EFFECT_ID, "Warning", data)
    }

    pub fn id(&self) -> EffectId {
        self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn is_condition(&self) -> bool {
        self.id.is_condition()
    }

    pub fn is_warning(&self) -> bool {
        self.id == WARNING_EFFECT_ID
    }

    pub fn data(&self) -> Option<&Data> {
        self.unmatched_data.as_ref()
    }

    /// Active restart names currently available on the live stack (innermost
    /// first).
    pub fn restarts(&self) -> &[String] {
        &self.restarts
    }

    /// Appends outer restart names while preserving innermost-first priority.
    pub fn add_restarts(&mut self, names: &[String]) {
        for name in names {
            if !self.restarts.iter().any(|existing| existing == name) {
                self.restarts.push(name.clone());
            }
        }
    }

    /// Consumes this effect and returns its payload `Data` (or `Data::Unit` if
    /// already consumed).
    pub fn into_data(mut self) -> Data {
        self.unmatched_data.take().unwrap_or(Data::Unit)
    }

    /// Attempts to match and deserialize this effect into a typed Rust struct
    /// implementing [`EffectType`] (typically via `#[derive(Effect)]`).
    /// Leaves the underlying payload intact if deserialization fails so
    /// downstream handlers can still inspect the effect.
    pub fn matches<T: EffectType>(&mut self) -> Option<T> {
        if self.name != T::NAME {
            return None;
        }
        let data = self.unmatched_data.as_ref()?.clone();
        match T::deserialize(data) {
            Some(typed) => {
                self.unmatched_data = None;
                Some(typed)
            }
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

    /// Formats a human-readable diagnostic message when this effect or
    /// condition reaches the top level unhandled.
    pub fn format_unhandled(&self) -> String {
        if self.is_condition() {
            let mut msg = match self.data() {
                Some(Data::Tuple(elems)) if elems.len() == 2 => {
                    if let Data::Keyword(tag) = &elems[0] {
                        let inner = &elems[1];
                        match inner {
                            Data::Record(fields) => {
                                if let Some(Data::String(m)) = fields.get("message") {
                                    format!("{} (:{})", m, tag.as_str())
                                } else {
                                    format!(
                                        "Unhandled condition: :{} {}",
                                        tag.as_str(),
                                        inner.format_preview(256)
                                    )
                                }
                            }
                            Data::Map(fields) => {
                                if let Some(Data::String(m)) =
                                    fields.0.get(&Data::keyword("message"))
                                {
                                    format!("{} (:{})", m, tag.as_str())
                                } else {
                                    format!(
                                        "Unhandled condition: :{} {}",
                                        tag.as_str(),
                                        inner.format_preview(256)
                                    )
                                }
                            }
                            Data::Unit => format!("Unhandled condition: :{}", tag.as_str()),
                            _ => format!(
                                "Unhandled condition: :{} {}",
                                tag.as_str(),
                                inner.format_preview(256)
                            ),
                        }
                    } else {
                        format!(
                            "Unhandled condition: {}",
                            self.data().unwrap().format_preview(256)
                        )
                    }
                }
                Some(Data::Label(lbl)) => {
                    let (tag, inner) = lbl.as_ref();
                    if let Data::Record(fields) = inner {
                        if let Some(Data::String(m)) = fields.get("message") {
                            format!("{} ({})", m, tag)
                        } else {
                            format!("Unhandled condition: {} {}", tag, inner.format_preview(256))
                        }
                    } else {
                        format!("Unhandled condition: {} {}", tag, inner.format_preview(256))
                    }
                }
                Some(other) => format!("Unhandled condition: {}", other.format_preview(256)),
                None => "Unhandled condition".to_string(),
            };
            if !self.restarts.is_empty() {
                let names: alloc::vec::Vec<String> =
                    self.restarts.iter().map(|r| format!(":{}", r)).collect();
                msg.push_str(&format!(" (available restarts: {})", names.join(", ")));
            }
            msg
        } else {
            format!("Unhandled effect `{}`", self.name)
        }
    }
}
