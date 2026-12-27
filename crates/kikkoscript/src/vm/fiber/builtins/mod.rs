use crate::{
    common::{
        Builtin, Data,
        effect::Effect,
    },
    vm::trace::Trace,
};

use super::Fiber;

mod bytes;
mod collections;
mod float_array;
mod helpers;
mod json_pred;
mod numeric;
mod regex_grammar;
mod strings;

pub(super) use regex_grammar::{regex_err_to_outcome, GrammarReduceState, GrammarReduceStep};

/// Outcome of invoking a built-in VM primitive: either an immediate value or a
/// recoverable Lisp condition yielded to enclosing `handle` / `restart` frames.
pub(super) enum BuiltinOutcome {
    Value(Data),
    Condition(Effect),
}

impl Fiber {
    /// Executes a built-in VM primitive, returning either a value or a
    /// recoverable condition.
    pub(super) fn call_builtin_tick(
        &mut self,
        builtin: Builtin,
        arg: Data,
    ) -> Result<BuiltinOutcome, Trace> {
        let span = self.current_span();
        match builtin {
            Builtin::RegexCompile
            | Builtin::RegexMatch
            | Builtin::RegexMatchAt
            | Builtin::RegexMatchFrom
            | Builtin::RegexFindAll
            | Builtin::RegexReplace
            | Builtin::GrammarParse
            | Builtin::GrammarParseTree
            | Builtin::GrammarParseResult
            | Builtin::GrammarParseSpans
            | Builtin::GrammarParseOpts
            | Builtin::GrammarParseSpansOpts
            | Builtin::GrammarTrace
            | Builtin::GrammarTraceOpts
            | Builtin::GrammarScanSpans
            | Builtin::GrammarScanSpansOpts => self.call_builtin_regex_grammar(builtin, arg, &span),

            Builtin::BytesEmpty
            | Builtin::BytesFromList
            | Builtin::BytesToList
            | Builtin::BytesFromStr
            | Builtin::BytesToStr
            | Builtin::BytesLen
            | Builtin::BytesGet
            | Builtin::BytesSet
            | Builtin::BytesPush
            | Builtin::BytesSlice
            | Builtin::BytesXor
            | Builtin::BytesCtEq
            | Builtin::BytesToHex
            | Builtin::Sha256Bytes
            | Builtin::Sha256Hex
            | Builtin::HmacSha256
            | Builtin::BytesFromHex
            | Builtin::Base64Encode
            | Builtin::Base64Decode
            | Builtin::BytesReadU32Be
            | Builtin::BytesWriteU32Be
            | Builtin::BytesReadU64Be
            | Builtin::BytesWriteU64Be => self.call_builtin_bytes(builtin, arg, &span),

            Builtin::F64Zeros
            | Builtin::F64FromList
            | Builtin::F64ToList
            | Builtin::F64Len
            | Builtin::F64Get
            | Builtin::F64Set
            | Builtin::F64Push
            | Builtin::F64Slice
            | Builtin::F64Sum
            | Builtin::F64Dot
            | Builtin::F64Add
            | Builtin::F64Scale => self.call_builtin_float_array(builtin, arg, &span),

            Builtin::RatNew
            | Builtin::RatFromInt
            | Builtin::RatNum
            | Builtin::RatDen
            | Builtin::RatToFloat
            | Builtin::U64Div
            | Builtin::U64Rem
            | Builtin::DivEuclid
            | Builtin::RemEuclid
            | Builtin::Floor
            | Builtin::Ceil
            | Builtin::Round
            | Builtin::FloatToInt => self.call_builtin_numeric_tick(builtin, arg, &span),

            Builtin::StrByteSlice => self.call_builtin_str_byte_slice_tick(arg, &span),

            Builtin::MapEmpty
            | Builtin::MapFrom
            | Builtin::MapGet
            | Builtin::MapGetIn
            | Builtin::MapAssoc
            | Builtin::MapAssocIn
            | Builtin::MapDissoc
            | Builtin::MapMerge
            | Builtin::MapDeepMerge
            | Builtin::MapHas
            | Builtin::MapCount
            | Builtin::MapKeys
            | Builtin::MapVals
            | Builtin::MapEntries
            | Builtin::SetEmpty
            | Builtin::SetFrom
            | Builtin::SetConj
            | Builtin::SetDisj
            | Builtin::SetHas
            | Builtin::SetCount
            | Builtin::SetUnion
            | Builtin::SetIntersect
            | Builtin::SetDiff
            | Builtin::SetToList
            | Builtin::RecordKeys
            | Builtin::RecordHas
            | Builtin::RecordToMap
            | Builtin::RecordMerge
            | Builtin::ListGet
            | Builtin::ListSlice
            | Builtin::ListSet
            | Builtin::ListReverse
            | Builtin::ListLen => self
                .call_builtin_collections(builtin, arg, &span)
                .map(BuiltinOutcome::Value),

            Builtin::StrLen
            | Builtin::StrSplit
            | Builtin::StrJoin
            | Builtin::StrTrim
            | Builtin::StrContains
            | Builtin::StrCompare
            | Builtin::StrStartsWith
            | Builtin::StrEndsWith
            | Builtin::StrReplace
            | Builtin::StrUpper
            | Builtin::StrLower
            | Builtin::StrScalars
            | Builtin::StrScalarLen
            | Builtin::StrScalarSlice
            | Builtin::StrGraphemes
            | Builtin::StrSlice
            | Builtin::StrByteSliceOpt
            | Builtin::StrByteLen
            | Builtin::StrGraphemeAt
            | Builtin::StrDisplayWidth
            | Builtin::StrIndexOf
            | Builtin::StrByteIndexOf
            | Builtin::StrByteIndexOfFrom
            | Builtin::StrLastIndexOf
            | Builtin::StrStripPrefix
            | Builtin::StrStripSuffix
            | Builtin::StrSplitOnce
            | Builtin::StrRsplitOnce
            | Builtin::StrTrimStart
            | Builtin::StrTrimEnd
            | Builtin::StrCodepoints
            | Builtin::StrFromCodepoints
            | Builtin::StrFoldCase
            | Builtin::StrNfc
            | Builtin::StrNfd
            | Builtin::StrNfkc
            | Builtin::StrNfkd
            | Builtin::StrIsNfc
            | Builtin::StrCanonEq
            | Builtin::StrCanonCmp
            | Builtin::StrRepeat
            | Builtin::ParseIntRadix
            | Builtin::StrConcat
            | Builtin::Inspect
            | Builtin::PrimToString => self
                .call_builtin_strings(builtin, arg, &span)
                .map(BuiltinOutcome::Value),

            Builtin::Abs
            | Builtin::Min
            | Builtin::Max
            | Builtin::Clamp
            | Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan
            | Builtin::IntToFloat
            | Builtin::ParseInt
            | Builtin::ParseFloat
            | Builtin::ParseRat
            | Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitNot
            | Builtin::BitShl
            | Builtin::BitShr
            | Builtin::U64Add
            | Builtin::U64Sub
            | Builtin::U64Mul
            | Builtin::U64Lt
            | Builtin::U64Le
            | Builtin::U64Shr
            | Builtin::U64Rotl
            | Builtin::U64Rotr
            | Builtin::U64ToString
            | Builtin::IsNan
            | Builtin::IsInf
            | Builtin::IsFinite => self
                .call_builtin_numeric_pure(builtin, arg, &span)
                .map(BuiltinOutcome::Value),

            Builtin::JsonParse
            | Builtin::JsonParseExact
            | Builtin::JsonParseStrict
            | Builtin::JsonParseExactStrict
            | Builtin::JsonStringify
            | Builtin::JsonStringifyPretty
            | Builtin::JsonStringifyStrict
            | Builtin::JsonStringifyPrettyStrict
            | Builtin::IIParse
            | Builtin::IIStringify
            | Builtin::IIStringifyPretty
            | Builtin::IITryStringify
            | Builtin::IITryStringifyPretty
            | Builtin::IIFormat
            | Builtin::IsUnit
            | Builtin::IsInt
            | Builtin::IsFloat
            | Builtin::IsRat
            | Builtin::IsBool
            | Builtin::IsString
            | Builtin::IsList
            | Builtin::IsRecord
            | Builtin::IsMap
            | Builtin::IsSet
            | Builtin::IsBytes
            | Builtin::IsFloatArray
            | Builtin::IsRegex
            | Builtin::IsKeyword
            | Builtin::KeywordName
            | Builtin::KeywordNs
            | Builtin::InvokeRestart
            | Builtin::TryRestart
            | Builtin::SmartMatch => self
                .call_builtin_json_pred(builtin, arg, &span)
                .map(BuiltinOutcome::Value),
            other => Err(Trace::error(
                "Bytecode",
                &alloc::format!("Unsupported builtin `{:?}`", other),
                alloc::vec![span],
            )),
        }
    }
}
