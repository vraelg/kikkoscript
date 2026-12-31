#![forbid(unsafe_code)]
#![cfg_attr(not(feature = "std"), no_std)]

//! Contains data structures and utility functions
//! common to both the `compiler` and `vm`.
//!
//! - Core runtime value and type data structures.
//! - Bytecode opcodes, `.kkb` v2 codec, and verification.
//! - Source code representation, span annotations, and Raku regex/grammar engine.

extern crate alloc;

/// Internal proc-macro support module used by `kikkoscript-derive`.
/// Not part of the public SemVer-covered API.
#[doc(hidden)]
pub mod __private {
    pub use alloc::{collections::BTreeMap, string::String, vec::Vec};
    pub use crate::{
        data::Data,
        effect::EffectType,
        inject::{HostReturn, Inject, MAX_INJECT_DEPTH},
        ty::{FieldRow, RowVarId, Ty},
    };
}

mod builtins;
pub mod bytecode;
mod closure;
pub mod crypto;
mod data;
pub mod effect;
mod error;
mod inject;
pub mod lambda;
mod lit;
mod module;
pub mod opcode;
mod rat;
pub mod regex;
pub mod sha256;
mod source;
mod span;
#[doc(hidden)]
pub mod sync;
mod ty;
pub mod unicode;

pub use builtins::{Builtin, BuiltinSpec, BuiltinVisibility};
pub use closure::{Closure, RecGroup, Upvalue, UpvalueCell};
pub use data::{
    cmp_f64_canonical, drain_drop_stack, Bytes, ContinuationHandle, Data, FloatArray, HostFnHandle,
    KkBytes, KkStr, LabelBox, ListSlice, OpaqueTag, PartialBuiltin, RecordData, RecordIter,
    SecretBytes, SharedMap, SharedSet, SharedString, SharedTuple, UserDataHandle,
    KKSTR_INLINE_CAP, SMALL_RECORD_LIMIT,
};
pub use effect::{Effect, EffectId, EffectType, CONDITION_EFFECT_ID, WARNING_EFFECT_ID};
pub use error::{
    BytecodeError, InvalidOpcodeError, ModuleLoadError, RegexCompileError, VerifyError,
};
pub use inject::{HostReturn, Inject, MAX_INJECT_DEPTH};
pub use lit::{is_valid_keyword, is_valid_keyword_dotted, is_valid_keyword_segment, Lit};
pub use module::{
    Module, PackageEntry, ENTRY_POINT, EXTENSION, LIB_ENTRY_POINT, MOD_ENTRY_POINT,
};
pub use rat::Rat;
pub use regex::{
    flatten_non_overlapping, CompiledGrammar, DfaBranchInspection, DfaFallbackReason,
    DfaFallbackSample, DfaRejectReason, DfaSiteInspectKind, DfaSiteInspection, DfaTableInspection,
    DfaTelemetry, FirstSet, FlatCap, FlatCst, FlatCstNode, FlatScanResult, GrammarInspection,
    GrammarOptions, HighlightSpan, IncrementalHighlighter, LexerState, LineHighlight, ParseError,
    ParseErrorKind, ParseNode, PartialScanResult, RegexFlags, RegexMatch, RegexProgram,
    RegexRuntimeError, RuleId, RuleInspection, SliceContext, SpanNode, TraceEvent, TraceEventKind,
    TransitionTarget, ViewportHighlights, FLAT_ALIAS_NONE, MAX_DFA_TELEMETRY_SAMPLES,
};
pub use source::Source;
pub use span::{FormattedSpan, MacroOrigin, Span, SpanKey, Spanned};
#[doc(hidden)]
pub use sync::{lock_unpoisoned, Lock, LockGuard};
pub use ty::{
    builtin_type_arity, builtin_type_from_name, is_reserved_builtin_type_name, nominal_display_name,
    ty_node_count_capped, EffectRow, EffectTag, EqSigFilter, FieldRow, InferredType,
    RecordConstraint, RowVarId, Scheme, SingletonTy, TraitBound, Ty, TyVarId, VarKind,
    BUILTIN_TYPE_NAMES, NOMINAL_PROVENANCE_SEP,
};

#[cfg(feature = "std")]
const _: () = {
    const fn assert_send_sync<T: Send + Sync>() {}
    const fn assert_error<T: core::error::Error + Send + Sync + 'static>() {}

    assert_send_sync::<Data>();
    assert_send_sync::<LabelBox>();
    assert_send_sync::<OpaqueTag>();
    assert_send_sync::<SecretBytes>();
    assert_send_sync::<Closure>();
    assert_send_sync::<lambda::Lambda>();
    assert_send_sync::<Source>();
    assert_send_sync::<Span>();
    assert_send_sync::<SpanKey>();
    assert_send_sync::<Module>();
    assert_send_sync::<Ty>();
    assert_send_sync::<Effect>();
    assert_send_sync::<RegexProgram>();
    assert_send_sync::<CompiledGrammar>();
    assert_send_sync::<FlatCst>();
    assert_send_sync::<FlatCstNode>();
    assert_send_sync::<FlatCap>();
    assert_send_sync::<GrammarInspection>();
    assert_send_sync::<DfaTelemetry>();
    assert_send_sync::<IncrementalHighlighter>();
    assert_send_sync::<LexerState>();
    assert_send_sync::<HighlightSpan>();

    assert_error::<BytecodeError>();
    assert_error::<VerifyError>();
    assert_error::<ModuleLoadError>();
    assert_error::<RegexCompileError>();
    assert_error::<InvalidOpcodeError>();
    assert_error::<RegexRuntimeError>();
    assert_error::<ParseError>();
};
