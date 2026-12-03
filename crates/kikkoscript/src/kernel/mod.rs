//! Core algebraic effects and reusable host handlers for KikkoScript.

use std::io;

use kikkoscript_derive::Effect;

use crate::common::{data::Data, effect::Effect as RaisedEffect};

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Write(pub Data);

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Show(pub Data);

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Choice {
    pub cond: bool,
    pub then: Data,
    pub other: Data,
}

/// Handles the standard kernel effects (`Write`, `Show`, `Choice`), writing
/// `Write` payloads to `writer`. Returns `None` if `effect` is not one of the
/// standard kernel effects so a host can chain its own custom handlers.
pub fn handle_io(effect: &mut RaisedEffect, writer: &mut dyn io::Write) -> Option<Result<Data, String>> {
    if let Some(Write(data)) = effect.matches::<Write>() {
        return Some(
            write!(writer, "{}", data)
                .map(|()| Data::Unit)
                .map_err(|e| format!("Write effect IO error: {}", e)),
        );
    }

    if let Some(Show(data)) = effect.matches::<Show>() {
        return Some(Ok(Data::String(format!("{}", data))));
    }

    if let Some(Choice { cond, then, other }) = effect.matches::<Choice>() {
        return Some(Ok(if cond { then } else { other }));
    }

    if effect.is_warning() {
        return Some(Ok(Data::Unit));
    }

    None
}
