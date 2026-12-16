#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]

//! Contains data structures and utility functions
//! common to both the `compiler` and `vm`.
//!
//! - Core data structures.
//! - Opcodes and number splicing.
//! - Source code representation and span annotations.

extern crate alloc;

#[doc(hidden)]
pub mod alloc_export {
    pub use alloc::{collections::BTreeMap, string::String, vec};
}

/// Internal proc-macro support module used by `kikkoscript-derive`.
/// Not part of the public SemVer-covered API.
#[doc(hidden)]
pub mod __private {
    pub use alloc::{collections::BTreeMap, string::String, vec::Vec};
    pub use crate::{
        data::Data,
        effect::EffectType,
        inject::{Inject, MAX_INJECT_DEPTH},
        ty::{FieldRow, RowVarId, Ty},
    };
}

pub mod builtins;
pub mod bytecode;
pub mod closure;
pub mod data;
pub mod effect;
pub mod error;
pub mod inject;
pub mod lambda;
pub mod lit;
pub mod module;
pub mod number;
pub mod opcode;
pub mod rat;
pub mod regex;
pub mod sha256;
pub mod source;
pub mod span;
pub mod sync;
pub mod ty;

pub use builtins::{Builtin, BuiltinSpec, BuiltinVisibility};
pub use closure::Closure;
pub use data::{
    Bytes, ContinuationHandle, Data, FloatArray, HostFnHandle, KkStr, LabelBox, ListSlice,
    RecordData, SharedMap, SharedSet, SharedString, SharedTuple, UserDataHandle,
    KKSTR_INLINE_CAP, SMALL_RECORD_LIMIT,
};
pub use effect::{Effect, EffectId, EffectType, CONDITION_EFFECT_ID, WARNING_EFFECT_ID};
pub use error::{
    BytecodeError, InvalidOpcodeError, ModuleLoadError, RegexCompileError, VerifyError,
};
pub use inject::Inject;
pub use module::{Module, PackageEntry};
pub use rat::Rat;
pub use regex::{
    ParseError, ParseErrorKind, ParseNode, RegexFlags, RegexMatch, RegexProgram,
    RegexRuntimeError, TraceEvent, TraceEventKind,
};
pub use source::Source;
pub use span::{MacroOrigin, Span, SpanKey, Spanned};
pub use sync::{lock_unpoisoned, Lock, LockGuard};
pub use ty::{EffectRow, EffectTag, FieldRow, InferredType, RowVarId, Scheme, Ty, TyVarId, VarKind};

#[cfg(feature = "std")]
const _: () = {
    const fn assert_send_sync<T: Send + Sync>() {}
    const fn assert_error<T: core::error::Error + Send + Sync + 'static>() {}

    assert_send_sync::<Data>();
    assert_send_sync::<Closure>();
    assert_send_sync::<lambda::Lambda>();
    assert_send_sync::<Source>();
    assert_send_sync::<Span>();
    assert_send_sync::<SpanKey>();
    assert_send_sync::<Module>();
    assert_send_sync::<Ty>();
    assert_send_sync::<Effect>();
    assert_send_sync::<RegexProgram>();

    assert_error::<BytecodeError>();
    assert_error::<VerifyError>();
    assert_error::<ModuleLoadError>();
    assert_error::<RegexCompileError>();
    assert_error::<InvalidOpcodeError>();
    assert_error::<RegexRuntimeError>();
    assert_error::<ParseError>();
};
