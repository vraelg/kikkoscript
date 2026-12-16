use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{
    any::Any,
    cmp::Ordering,
    fmt::{Debug, Display, Formatter, Result, Write as FmtWrite},
    hash::Hash,
    ops::Deref,
    sync::atomic::{AtomicU64, Ordering as AtomicOrdering},
};

static NEXT_HANDLE_ID: AtomicU64 = AtomicU64::new(1);

use crate::{
    closure::Closure,
    effect::EffectId,
    lambda::Lambda,
    rat::Rat,
    regex::RegexProgram,
    sync::Lock,
};

/// Newtype wrapper for passing [`Data::Bytes`] across Rust's [`Inject`](crate::Inject) boundary
/// without colliding with `Vec<T>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bytes(pub Vec<u8>);

/// Newtype wrapper for passing dense contiguous [`Data::FloatArray`] across Rust's
/// [`Inject`](crate::Inject) boundary without colliding with `Vec<f64>` -> [`Data::List`].
#[derive(Debug, Clone, PartialEq)]
pub struct FloatArray(pub Vec<f64>);

/// Built-in Vaporized pure VM primitives (first-class callable values).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Builtin {
    // Immutable Map primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    MapEmpty,
    MapFrom,
    MapGet,
    MapGetIn,
    MapAssoc,
    MapAssocIn,
    MapDissoc,
    MapMerge,
    MapHas,
    MapCount,
    MapKeys,
    MapVals,
    MapEntries,
    // Immutable Set primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    SetEmpty,
    SetFrom,
    SetConj,
    SetDisj,
    SetHas,
    SetCount,
    SetUnion,
    SetIntersect,
    SetDiff,
    SetToList,
    // Pure UTF-8 String & formatting primitives
    StrLen,
    StrSplit,
    StrJoin,
    StrTrim,
    StrContains,
    StrStartsWith,
    StrEndsWith,
    StrCompare,
    StrReplace,
    StrUpper,
    StrLower,
    StrChars,
    StrBytes,
    StrScalars,
    StrGraphemes,
    StrSlice,
    ToString,
    // Core math, numeric conversion & bitwise primitives
    Abs,
    Min,
    Max,
    Clamp,
    Floor,
    Ceil,
    Round,
    Sqrt,
    Exp,
    Ln,
    Sin,
    Cos,
    Tan,
    IntToFloat,
    FloatToInt,
    ParseInt,
    ParseFloat,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    BitShl,
    BitShr,
    // Record/Map interoperability
    RecordKeys,
    RecordHas,
    RecordToMap,
    // Exact rational arithmetic (`Rat`)
    // Exact 128-bit rational helpers (`Rat`; decimal literals use `0.1`, constructor `rat n d`)
    RatNew,
    RatFromInt,
    RatNum,
    RatDen,
    RatToFloat,
    // Immutable byte buffers (`Bytes`)
    BytesEmpty,
    BytesFromList,
    BytesToList,
    BytesFromStr,
    BytesToStr,
    BytesLen,
    BytesGet,
    BytesSet,
    BytesPush,
    BytesSlice,
    BytesXor,
    BytesToHex,
    BytesFromHex,
    BytesReadU32Be,
    BytesWriteU32Be,
    BytesReadU64Be,
    BytesWriteU64Be,
    // Pure-Rust FIPS 180-4 SHA-256 over raw `Bytes`
    Sha256Bytes,
    Sha256Hex,
    // Dense contiguous f64 arrays (`F64Array`)
    F64Zeros,
    F64FromList,
    F64ToList,
    F64Len,
    F64Get,
    F64Set,
    F64Push,
    F64Slice,
    F64Sum,
    F64Dot,
    F64Add,
    F64Scale,
    // O(N) Vaporized list reversal and O(1) list length
    ListReverse,
    ListLen,
    // RFC 8259 native no_std JSON parser and serializer
    JsonParse,
    JsonParseExact,
    JsonStringify,
    JsonStringifyPretty,
    // Wrapping unsigned 64-bit (`u64`) arithmetic & bit rotation over `Int` bit patterns
    U64Add,
    U64Sub,
    U64Mul,
    U64Div,
    U64Rem,
    U64Lt,
    U64Le,
    U64Shr,
    U64Rotl,
    U64Rotr,
    U64ToString,
    // Raku-style regex & composable grammar builtins
    RegexMatch,
    RegexFindAll,
    RegexReplace,
    GrammarParse,
    GrammarParseTree,
    GrammarParseResult,
    GrammarParseSpans,
    GrammarParseOpts,
    GrammarParseSpansOpts,
    GrammarTrace,
    // O(1) UTF-8-boundary-safe byte-offset string slicing (pairs with `Span-Node`)
    StrByteSlice,
    // Complete UTF-8 / UAX #29 grapheme / UAX #11 display-width / Unicode helpers
    StrByteLen,
    StrGraphemeLen,
    StrGraphemeAt,
    StrGraphemeSlice,
    StrDisplayWidth,
    StrIndexOf,
    StrTrimStart,
    StrTrimEnd,
    StrCodepoints,
    StrFromCodepoints,
    StrFoldCase,
    StrScrubAnsi,
    StrRepeat,
    StrWords,
    IntToHex,
    ParseIntRadix,
    /// Strict single-pass concatenation of a list of UTF-8 strings (`[String] -> String`).
    StrConcat,
    /// Internal target for Raku-inspired typed smartmatch (`lhs ~~ rhs`).
    SmartMatch,
    // Static Leijen Scoped Labels multi-mixin record merge (`{ ..a, ..b, k: v }`)
    RecordMerge,
    // Runtime type predicates (enabling flow-sensitive occurrence typing)
    IsUnit,
    IsInt,
    IsFloat,
    IsRat,
    IsBool,
    IsString,
    IsList,
    IsRecord,
    IsMap,
    IsSet,
    IsBytes,
    IsFloatArray,
    IsRegex,
    IsKeyword,
    /// Returns the local name of a `:keyword` atom as a `String`
    /// (`keyword-name :host` -> `"host"`, `keyword-name :db/host` -> `"host"`).
    KeywordName,
    /// Returns the optional namespace prefix of a `:keyword` atom as `Option String`
    /// (`keyword-ns :db/host` -> `Some "db"`, `keyword-ns :host` -> `None`).
    KeywordNs,
    /// Internal curried helper backing `err.restart :name payload` on
    /// handler capability records (pre-bound with invoker handle).
    InvokeRestart,
    /// Internal curried helper backing `err.try-restart :name payload fallback` on
    /// handler capability records (pre-bound with invoker + restart checker).
    TryRestart,
}

impl Builtin {
    /// Resolves a KikkoScript kebab-case primitive name to its [`Builtin`] ID.
    pub fn from_name(name: &str) -> Option<Builtin> {
        Some(match name {
            "map-empty" => Builtin::MapEmpty,
            "map-from" => Builtin::MapFrom,
            "map-get" => Builtin::MapGet,
            "__map-get-in" => Builtin::MapGetIn,
            "map-assoc" => Builtin::MapAssoc,
            "__map-assoc-in" => Builtin::MapAssocIn,
            "map-dissoc" => Builtin::MapDissoc,
            "map-merge" => Builtin::MapMerge,
            "map-has" => Builtin::MapHas,
            "map-count" => Builtin::MapCount,
            "map-keys" => Builtin::MapKeys,
            "map-vals" => Builtin::MapVals,
            "map-entries" => Builtin::MapEntries,
            "set-empty" => Builtin::SetEmpty,
            "set-from" => Builtin::SetFrom,
            "set-conj" => Builtin::SetConj,
            "set-disj" => Builtin::SetDisj,
            "set-has" => Builtin::SetHas,
            "set-count" => Builtin::SetCount,
            "set-union" => Builtin::SetUnion,
            "set-intersect" => Builtin::SetIntersect,
            "set-diff" => Builtin::SetDiff,
            "set-to-list" => Builtin::SetToList,
            "str-len" => Builtin::StrLen,
            "str-split" => Builtin::StrSplit,
            "str-join" => Builtin::StrJoin,
            "str-trim" => Builtin::StrTrim,
            "str-contains" => Builtin::StrContains,
            "str-starts-with" => Builtin::StrStartsWith,
            "str-ends-with" => Builtin::StrEndsWith,
            "str-compare" => Builtin::StrCompare,
            "str-replace" => Builtin::StrReplace,
            "str-upper" => Builtin::StrUpper,
            "str-lower" => Builtin::StrLower,
            "str-chars" => Builtin::StrChars,
            "str-bytes" => Builtin::StrBytes,
            "str-scalars" => Builtin::StrScalars,
            "str-graphemes" => Builtin::StrGraphemes,
            "str-slice" => Builtin::StrSlice,
            "to-string" => Builtin::ToString,
            "abs" => Builtin::Abs,
            "min" => Builtin::Min,
            "max" => Builtin::Max,
            "clamp" => Builtin::Clamp,
            "floor" => Builtin::Floor,
            "ceil" => Builtin::Ceil,
            "round" => Builtin::Round,
            "sqrt" => Builtin::Sqrt,
            "exp" => Builtin::Exp,
            "ln" => Builtin::Ln,
            "sin" => Builtin::Sin,
            "cos" => Builtin::Cos,
            "tan" => Builtin::Tan,
            "int-to-float" => Builtin::IntToFloat,
            "float-to-int" => Builtin::FloatToInt,
            "parse-int" => Builtin::ParseInt,
            "parse-float" => Builtin::ParseFloat,
            "bit-and" => Builtin::BitAnd,
            "bit-or" => Builtin::BitOr,
            "bit-xor" => Builtin::BitXor,
            "bit-not" => Builtin::BitNot,
            "bit-shl" => Builtin::BitShl,
            "bit-shr" => Builtin::BitShr,
            "record-keys" => Builtin::RecordKeys,
            "record-has" => Builtin::RecordHas,
            "record-to-map" => Builtin::RecordToMap,
            "rat" => Builtin::RatNew,
            "rat-from-int" => Builtin::RatFromInt,
            "rat-num" => Builtin::RatNum,
            "rat-den" => Builtin::RatDen,
            "rat-to-float" => Builtin::RatToFloat,
            "bytes-empty" => Builtin::BytesEmpty,
            "bytes-from-list" => Builtin::BytesFromList,
            "bytes-to-list" => Builtin::BytesToList,
            "bytes-from-str" => Builtin::BytesFromStr,
            "bytes-to-str" => Builtin::BytesToStr,
            "bytes-len" => Builtin::BytesLen,
            "bytes-get" => Builtin::BytesGet,
            "bytes-set" => Builtin::BytesSet,
            "bytes-push" => Builtin::BytesPush,
            "bytes-slice" => Builtin::BytesSlice,
            "bytes-xor" => Builtin::BytesXor,
            "bytes-to-hex" => Builtin::BytesToHex,
            "bytes-from-hex" => Builtin::BytesFromHex,
            "bytes-read-u32-be" => Builtin::BytesReadU32Be,
            "bytes-write-u32-be" => Builtin::BytesWriteU32Be,
            "bytes-read-u64-be" => Builtin::BytesReadU64Be,
            "bytes-write-u64-be" => Builtin::BytesWriteU64Be,
            "sha256-bytes" => Builtin::Sha256Bytes,
            "sha256-hex" => Builtin::Sha256Hex,
            "f64-zeros" => Builtin::F64Zeros,
            "f64-from-list" => Builtin::F64FromList,
            "f64-to-list" => Builtin::F64ToList,
            "f64-len" => Builtin::F64Len,
            "f64-get" => Builtin::F64Get,
            "f64-set" => Builtin::F64Set,
            "f64-push" => Builtin::F64Push,
            "f64-slice" => Builtin::F64Slice,
            "f64-sum" => Builtin::F64Sum,
            "f64-dot" => Builtin::F64Dot,
            "f64-add" => Builtin::F64Add,
            "f64-scale" => Builtin::F64Scale,
            "list-reverse" => Builtin::ListReverse,
            "list-len" => Builtin::ListLen,
            "json-parse" => Builtin::JsonParse,
            "json-parse-exact" => Builtin::JsonParseExact,
            "json-stringify" => Builtin::JsonStringify,
            "json-stringify-pretty" => Builtin::JsonStringifyPretty,
            "u64-add" => Builtin::U64Add,
            "u64-sub" => Builtin::U64Sub,
            "u64-mul" => Builtin::U64Mul,
            "u64-div" => Builtin::U64Div,
            "u64-rem" => Builtin::U64Rem,
            "u64-lt" => Builtin::U64Lt,
            "u64-le" => Builtin::U64Le,
            "u64-shr" => Builtin::U64Shr,
            "u64-rotl" => Builtin::U64Rotl,
            "u64-rotr" => Builtin::U64Rotr,
            "u64-to-string" => Builtin::U64ToString,
            "regex-match" => Builtin::RegexMatch,
            "regex-find-all" => Builtin::RegexFindAll,
            "regex-replace" => Builtin::RegexReplace,
            "grammar-parse" => Builtin::GrammarParse,
            "grammar-parse-tree" => Builtin::GrammarParseTree,
            "grammar-parse-result" => Builtin::GrammarParseResult,
            "grammar-parse-spans" => Builtin::GrammarParseSpans,
            "grammar-parse-opts" => Builtin::GrammarParseOpts,
            "grammar-parse-spans-opts" => Builtin::GrammarParseSpansOpts,
            "grammar-trace" => Builtin::GrammarTrace,
            "str-byte-slice" => Builtin::StrByteSlice,
            "str-byte-len" => Builtin::StrByteLen,
            "str-grapheme-len" => Builtin::StrGraphemeLen,
            "str-grapheme-at" => Builtin::StrGraphemeAt,
            "str-grapheme-slice" => Builtin::StrGraphemeSlice,
            "str-display-width" => Builtin::StrDisplayWidth,
            "str-index-of" => Builtin::StrIndexOf,
            "str-trim-start" => Builtin::StrTrimStart,
            "str-trim-end" => Builtin::StrTrimEnd,
            "str-codepoints" => Builtin::StrCodepoints,
            "str-from-codepoints" => Builtin::StrFromCodepoints,
            "str-fold-case" => Builtin::StrFoldCase,
            "str-scrub-ansi" => Builtin::StrScrubAnsi,
            "str-repeat" => Builtin::StrRepeat,
            "str-words" => Builtin::StrWords,
            "int-to-hex" => Builtin::IntToHex,
            "parse-int-radix" => Builtin::ParseIntRadix,
            "str-concat" => Builtin::StrConcat,
            "record-merge" => Builtin::RecordMerge,
            "is-unit" => Builtin::IsUnit,
            "is-int" => Builtin::IsInt,
            "is-float" => Builtin::IsFloat,
            "is-rat" => Builtin::IsRat,
            "is-bool" => Builtin::IsBool,
            "is-string" => Builtin::IsString,
            "is-list" => Builtin::IsList,
            "is-record" => Builtin::IsRecord,
            "is-map" => Builtin::IsMap,
            "is-set" => Builtin::IsSet,
            "is-bytes" => Builtin::IsBytes,
            "is-f64-array" => Builtin::IsFloatArray,
            "is-regex" => Builtin::IsRegex,
            "is-keyword" => Builtin::IsKeyword,
            "keyword-name" => Builtin::KeywordName,
            "keyword-ns" => Builtin::KeywordNs,
            _ => return None,
        })
    }

    /// Resolves both public and internal VM primitive names during `.kkb`
    /// bytecode decoding (including compiler-lowered `__smart-match`).
    pub fn from_bytecode_name(name: &str) -> Option<Builtin> {
        match name {
            "__smart-match" => Some(Builtin::SmartMatch),
            other => Builtin::from_name(other),
        }
    }

    /// Canonical kebab-case KikkoScript name of this built-in primitive.
    pub fn name(self) -> &'static str {
        match self {
            Builtin::MapEmpty => "map-empty",
            Builtin::MapFrom => "map-from",
            Builtin::MapGet => "map-get",
            Builtin::MapGetIn => "__map-get-in",
            Builtin::MapAssoc => "map-assoc",
            Builtin::MapAssocIn => "__map-assoc-in",
            Builtin::MapDissoc => "map-dissoc",
            Builtin::MapMerge => "map-merge",
            Builtin::MapHas => "map-has",
            Builtin::MapCount => "map-count",
            Builtin::MapKeys => "map-keys",
            Builtin::MapVals => "map-vals",
            Builtin::MapEntries => "map-entries",
            Builtin::SetEmpty => "set-empty",
            Builtin::SetFrom => "set-from",
            Builtin::SetConj => "set-conj",
            Builtin::SetDisj => "set-disj",
            Builtin::SetHas => "set-has",
            Builtin::SetCount => "set-count",
            Builtin::SetUnion => "set-union",
            Builtin::SetIntersect => "set-intersect",
            Builtin::SetDiff => "set-diff",
            Builtin::SetToList => "set-to-list",
            Builtin::StrLen => "str-len",
            Builtin::StrSplit => "str-split",
            Builtin::StrJoin => "str-join",
            Builtin::StrTrim => "str-trim",
            Builtin::StrContains => "str-contains",
            Builtin::StrStartsWith => "str-starts-with",
            Builtin::StrEndsWith => "str-ends-with",
            Builtin::StrCompare => "str-compare",
            Builtin::StrReplace => "str-replace",
            Builtin::StrUpper => "str-upper",
            Builtin::StrLower => "str-lower",
            Builtin::StrChars => "str-chars",
            Builtin::StrBytes => "str-bytes",
            Builtin::StrScalars => "str-scalars",
            Builtin::StrGraphemes => "str-graphemes",
            Builtin::StrSlice => "str-slice",
            Builtin::ToString => "to-string",
            Builtin::Abs => "abs",
            Builtin::Min => "min",
            Builtin::Max => "max",
            Builtin::Clamp => "clamp",
            Builtin::Floor => "floor",
            Builtin::Ceil => "ceil",
            Builtin::Round => "round",
            Builtin::Sqrt => "sqrt",
            Builtin::Exp => "exp",
            Builtin::Ln => "ln",
            Builtin::Sin => "sin",
            Builtin::Cos => "cos",
            Builtin::Tan => "tan",
            Builtin::IntToFloat => "int-to-float",
            Builtin::FloatToInt => "float-to-int",
            Builtin::ParseInt => "parse-int",
            Builtin::ParseFloat => "parse-float",
            Builtin::BitAnd => "bit-and",
            Builtin::BitOr => "bit-or",
            Builtin::BitXor => "bit-xor",
            Builtin::BitNot => "bit-not",
            Builtin::BitShl => "bit-shl",
            Builtin::BitShr => "bit-shr",
            Builtin::RecordKeys => "record-keys",
            Builtin::RecordHas => "record-has",
            Builtin::RecordToMap => "record-to-map",
            Builtin::RatNew => "rat",
            Builtin::RatFromInt => "rat-from-int",
            Builtin::RatNum => "rat-num",
            Builtin::RatDen => "rat-den",
            Builtin::RatToFloat => "rat-to-float",
            Builtin::BytesEmpty => "bytes-empty",
            Builtin::BytesFromList => "bytes-from-list",
            Builtin::BytesToList => "bytes-to-list",
            Builtin::BytesFromStr => "bytes-from-str",
            Builtin::BytesToStr => "bytes-to-str",
            Builtin::BytesLen => "bytes-len",
            Builtin::BytesGet => "bytes-get",
            Builtin::BytesSet => "bytes-set",
            Builtin::BytesPush => "bytes-push",
            Builtin::BytesSlice => "bytes-slice",
            Builtin::BytesXor => "bytes-xor",
            Builtin::BytesToHex => "bytes-to-hex",
            Builtin::BytesFromHex => "bytes-from-hex",
            Builtin::BytesReadU32Be => "bytes-read-u32-be",
            Builtin::BytesWriteU32Be => "bytes-write-u32-be",
            Builtin::BytesReadU64Be => "bytes-read-u64-be",
            Builtin::BytesWriteU64Be => "bytes-write-u64-be",
            Builtin::Sha256Bytes => "sha256-bytes",
            Builtin::Sha256Hex => "sha256-hex",
            Builtin::F64Zeros => "f64-zeros",
            Builtin::F64FromList => "f64-from-list",
            Builtin::F64ToList => "f64-to-list",
            Builtin::F64Len => "f64-len",
            Builtin::F64Get => "f64-get",
            Builtin::F64Set => "f64-set",
            Builtin::F64Push => "f64-push",
            Builtin::F64Slice => "f64-slice",
            Builtin::F64Sum => "f64-sum",
            Builtin::F64Dot => "f64-dot",
            Builtin::F64Add => "f64-add",
            Builtin::F64Scale => "f64-scale",
            Builtin::ListReverse => "list-reverse",
            Builtin::ListLen => "list-len",
            Builtin::JsonParse => "json-parse",
            Builtin::JsonParseExact => "json-parse-exact",
            Builtin::JsonStringify => "json-stringify",
            Builtin::JsonStringifyPretty => "json-stringify-pretty",
            Builtin::U64Add => "u64-add",
            Builtin::U64Sub => "u64-sub",
            Builtin::U64Mul => "u64-mul",
            Builtin::U64Div => "u64-div",
            Builtin::U64Rem => "u64-rem",
            Builtin::U64Lt => "u64-lt",
            Builtin::U64Le => "u64-le",
            Builtin::U64Shr => "u64-shr",
            Builtin::U64Rotl => "u64-rotl",
            Builtin::U64Rotr => "u64-rotr",
            Builtin::U64ToString => "u64-to-string",
            Builtin::RegexMatch => "regex-match",
            Builtin::RegexFindAll => "regex-find-all",
            Builtin::RegexReplace => "regex-replace",
            Builtin::GrammarParse => "grammar-parse",
            Builtin::GrammarParseTree => "grammar-parse-tree",
            Builtin::GrammarParseResult => "grammar-parse-result",
            Builtin::GrammarParseSpans => "grammar-parse-spans",
            Builtin::GrammarParseOpts => "grammar-parse-opts",
            Builtin::GrammarParseSpansOpts => "grammar-parse-spans-opts",
            Builtin::GrammarTrace => "grammar-trace",
            Builtin::StrByteSlice => "str-byte-slice",
            Builtin::StrByteLen => "str-byte-len",
            Builtin::StrGraphemeLen => "str-grapheme-len",
            Builtin::StrGraphemeAt => "str-grapheme-at",
            Builtin::StrGraphemeSlice => "str-grapheme-slice",
            Builtin::StrDisplayWidth => "str-display-width",
            Builtin::StrIndexOf => "str-index-of",
            Builtin::StrTrimStart => "str-trim-start",
            Builtin::StrTrimEnd => "str-trim-end",
            Builtin::StrCodepoints => "str-codepoints",
            Builtin::StrFromCodepoints => "str-from-codepoints",
            Builtin::StrFoldCase => "str-fold-case",
            Builtin::StrScrubAnsi => "str-scrub-ansi",
            Builtin::StrRepeat => "str-repeat",
            Builtin::StrWords => "str-words",
            Builtin::IntToHex => "int-to-hex",
            Builtin::ParseIntRadix => "parse-int-radix",
            Builtin::StrConcat => "str-concat",
            Builtin::SmartMatch => "__smart-match",
            Builtin::RecordMerge => "record-merge",
            Builtin::IsUnit => "is-unit",
            Builtin::IsInt => "is-int",
            Builtin::IsFloat => "is-float",
            Builtin::IsRat => "is-rat",
            Builtin::IsBool => "is-bool",
            Builtin::IsString => "is-string",
            Builtin::IsList => "is-list",
            Builtin::IsRecord => "is-record",
            Builtin::IsMap => "is-map",
            Builtin::IsSet => "is-set",
            Builtin::IsBytes => "is-bytes",
            Builtin::IsFloatArray => "is-f64-array",
            Builtin::IsRegex => "is-regex",
            Builtin::IsKeyword => "is-keyword",
            Builtin::KeywordName => "keyword-name",
            Builtin::KeywordNs => "keyword-ns",
            Builtin::InvokeRestart => "restart",
            Builtin::TryRestart => "try-restart",
        }
    }

    /// Number of curried arguments expected by this [`Builtin`].
    #[inline]
    pub const fn arity(self) -> usize {
        match self {
            // Arity 5 (curried)
            Builtin::TryRestart => 5,

            // Arity 4 (curried)
            Builtin::GrammarParseOpts | Builtin::GrammarParseSpansOpts => 4,

            // Arity 3 (curried data-last)
            Builtin::InvokeRestart
            | Builtin::MapAssoc
            | Builtin::MapAssocIn
            | Builtin::StrReplace
            | Builtin::StrSlice
            | Builtin::StrByteSlice
            | Builtin::StrGraphemeSlice
            | Builtin::Clamp
            | Builtin::BytesSet
            | Builtin::BytesSlice
            | Builtin::F64Set
            | Builtin::F64Slice
            | Builtin::RegexReplace
            | Builtin::GrammarParse
            | Builtin::GrammarParseTree
            | Builtin::GrammarParseResult
            | Builtin::GrammarParseSpans
            | Builtin::GrammarTrace => 3,

            // Arity 2 (curried)
            Builtin::MapGet
            | Builtin::MapGetIn
            | Builtin::MapDissoc
            | Builtin::MapMerge
            | Builtin::MapHas
            | Builtin::RecordMerge
            | Builtin::SetConj
            | Builtin::SetDisj
            | Builtin::SetHas
            | Builtin::SetUnion
            | Builtin::SetIntersect
            | Builtin::SetDiff
            | Builtin::StrSplit
            | Builtin::StrJoin
            | Builtin::StrContains
            | Builtin::StrStartsWith
            | Builtin::StrEndsWith
            | Builtin::StrCompare
            | Builtin::StrGraphemeAt
            | Builtin::StrIndexOf
            | Builtin::StrRepeat
            | Builtin::ParseIntRadix
            | Builtin::Min
            | Builtin::Max
            | Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitShl
            | Builtin::BitShr
            | Builtin::RecordHas
            | Builtin::RatNew
            | Builtin::BytesGet
            | Builtin::BytesPush
            | Builtin::BytesXor
            | Builtin::BytesReadU32Be
            | Builtin::BytesReadU64Be
            | Builtin::F64Get
            | Builtin::F64Push
            | Builtin::F64Dot
            | Builtin::F64Add
            | Builtin::F64Scale
            | Builtin::U64Add
            | Builtin::U64Sub
            | Builtin::U64Mul
            | Builtin::U64Div
            | Builtin::U64Rem
            | Builtin::U64Lt
            | Builtin::U64Le
            | Builtin::U64Shr
            | Builtin::U64Rotl
            | Builtin::U64Rotr
            | Builtin::RegexMatch
            | Builtin::RegexFindAll => 2,

            // Arity 1
            Builtin::MapEmpty
            | Builtin::MapFrom
            | Builtin::MapCount
            | Builtin::MapKeys
            | Builtin::MapVals
            | Builtin::MapEntries
            | Builtin::SetEmpty
            | Builtin::SetFrom
            | Builtin::SetCount
            | Builtin::SetToList
            | Builtin::StrLen
            | Builtin::StrByteLen
            | Builtin::StrGraphemeLen
            | Builtin::StrDisplayWidth
            | Builtin::StrTrim
            | Builtin::StrTrimStart
            | Builtin::StrTrimEnd
            | Builtin::StrUpper
            | Builtin::StrLower
            | Builtin::StrChars
            | Builtin::StrBytes
            | Builtin::StrScalars
            | Builtin::StrGraphemes
            | Builtin::StrCodepoints
            | Builtin::StrFromCodepoints
            | Builtin::StrFoldCase
            | Builtin::StrScrubAnsi
            | Builtin::StrWords
            | Builtin::IntToHex
            | Builtin::SmartMatch
            | Builtin::ToString
            | Builtin::Abs
            | Builtin::Floor
            | Builtin::Ceil
            | Builtin::Round
            | Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan
            | Builtin::IntToFloat
            | Builtin::FloatToInt
            | Builtin::ParseInt
            | Builtin::ParseFloat
            | Builtin::BitNot
            | Builtin::RecordKeys
            | Builtin::RecordToMap
            | Builtin::RatFromInt
            | Builtin::RatNum
            | Builtin::RatDen
            | Builtin::RatToFloat
            | Builtin::BytesEmpty
            | Builtin::BytesFromList
            | Builtin::BytesToList
            | Builtin::BytesFromStr
            | Builtin::BytesToStr
            | Builtin::BytesLen
            | Builtin::BytesToHex
            | Builtin::BytesFromHex
            | Builtin::BytesWriteU32Be
            | Builtin::BytesWriteU64Be
            | Builtin::Sha256Bytes
            | Builtin::Sha256Hex
            | Builtin::F64Zeros
            | Builtin::F64FromList
            | Builtin::F64ToList
            | Builtin::F64Len
            | Builtin::F64Sum
            | Builtin::ListReverse
            | Builtin::ListLen
            | Builtin::StrConcat
            | Builtin::JsonParse
            | Builtin::JsonParseExact
            | Builtin::JsonStringify
            | Builtin::JsonStringifyPretty
            | Builtin::U64ToString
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
            | Builtin::KeywordNs => 1,
        }
    }
}

/// Inner storage for a partially applied curried [`Builtin`] (`map-assoc 'k'`).
#[derive(Clone, Debug)]
pub struct PartialBuiltinInner {
    pub builtin: Builtin,
    pub args: Vec<Data>,
}

/// Compact `Arc`-wrapped partial application of a multi-argument curried
/// [`Builtin`] (occupies 8 bytes inside [`Data`], keeping `Data` at 24 bytes).
#[derive(Clone, Debug)]
pub struct PartialBuiltin(pub Arc<PartialBuiltinInner>);

impl PartialBuiltin {
    pub fn new(builtin: Builtin, args: Vec<Data>) -> Self {
        PartialBuiltin(Arc::new(PartialBuiltinInner { builtin, args }))
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Consumes this [`PartialBuiltin`], moving its argument buffer out in O(1)
    /// without cloning whenever uniquely owned (`cloned == false`).
    pub fn into_parts(mut self) -> (Builtin, Vec<Data>, bool) {
        let builtin = self.0.builtin;
        if Arc::strong_count(&self.0) == 1 {
            let args = core::mem::take(&mut Arc::make_mut(&mut self.0).args);
            (builtin, args, false)
        } else {
            let mut v = Vec::with_capacity(builtin.arity());
            v.extend(self.0.args.iter().cloned());
            (builtin, v, true)
        }
    }
}

impl Drop for PartialBuiltin {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.args.is_empty() {
            let args = core::mem::take(&mut Arc::make_mut(&mut self.0).args);
            drain_drop_stack(args);
        }
    }
}

/// Inner storage for [`ContinuationHandle`], pairing the one-shot slot with a
/// deterministic monotonic ID so `Ord` never depends on ASLR heap addresses.
#[cfg(feature = "std")]
pub struct ContinuationInner {
    id: u64,
    pub slot: Lock<Option<Box<dyn Any + Send>>>,
}

/// Inner storage for [`ContinuationHandle`] in single-threaded `no_std`.
#[cfg(not(feature = "std"))]
pub struct ContinuationInner {
    id: u64,
    pub slot: Lock<Option<Box<dyn Any>>>,
}

/// Opaque handle to a one-shot delimited continuation captured by an
/// in-language `handle` block (downcast inside `Fiber`).
#[derive(Clone)]
pub struct ContinuationHandle(pub Arc<ContinuationInner>);

impl ContinuationHandle {
    #[cfg(feature = "std")]
    pub fn new(value: Box<dyn Any + Send>) -> Self {
        ContinuationHandle(Arc::new(ContinuationInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            slot: Lock::new(Some(value)),
        }))
    }

    #[cfg(not(feature = "std"))]
    pub fn new(value: Box<dyn Any>) -> Self {
        ContinuationHandle(Arc::new(ContinuationInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            slot: Lock::new(Some(value)),
        }))
    }

    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
    }
}

impl Debug for ContinuationHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "ContinuationHandle")
    }
}

impl PartialEq for ContinuationHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for ContinuationHandle {}

impl Ord for ContinuationHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for ContinuationHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Inner storage for [`UserDataHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::UserData`] occupies only 8 bytes inside [`Data`].
pub struct UserDataInner {
    id: u64,
    type_name: &'static str,
    value: Box<dyn Any + Send + Sync>,
}

/// Safe, opaque, `Send + Sync` handle to an arbitrary Rust value (`DBPool`,
/// `Regex`, `HttpClient`, etc.) passed into and returned from KikkoScript
/// scripts without serialization or `unsafe` code.
#[derive(Clone)]
pub struct UserDataHandle(pub Arc<UserDataInner>);

impl UserDataHandle {
    /// Wraps any `Send + Sync + 'static` Rust value into an opaque handle.
    pub fn new<T: Any + Send + Sync + 'static>(value: T) -> Self {
        UserDataHandle(Arc::new(UserDataInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            type_name: core::any::type_name::<T>(),
            value: Box::new(value),
        }))
    }

    /// Returns the deterministic monotonic creation ID of this handle.
    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
    }

    /// Returns the Rust `type_name` recorded when this handle was created.
    pub fn type_name(&self) -> &'static str {
        self.0.type_name
    }

    /// Attempts to borrow the underlying Rust value as `&T`.
    pub fn downcast_ref<T: Any + Send + Sync + 'static>(&self) -> Option<&T> {
        self.0.value.downcast_ref::<T>()
    }
}

impl Debug for UserDataHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "UserData({})", self.0.type_name)
    }
}

impl PartialEq for UserDataHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for UserDataHandle {}

impl Ord for UserDataHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for UserDataHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Inner storage for [`HostFnHandle`], boxed behind a thin `Arc` pointer so
/// [`Data::HostFn`] occupies only 8 bytes inside [`Data`].
pub struct HostFnInner {
    id: u64,
    name: String,
    is_pure: bool,
    func: Box<dyn Fn(Data) -> core::result::Result<Data, String> + Send + Sync>,
}

/// First-class native Rust function callable directly inline from KikkoScript
/// (`Fiber::call`) with zero effect-suspension overhead.
#[derive(Clone)]
pub struct HostFnHandle(pub Arc<HostFnInner>);

impl HostFnHandle {
    /// Wraps a pure deterministic `Send + Sync + 'static` Rust callback into a
    /// callable handle.
    pub fn new<F>(name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            name: name.into(),
            is_pure: true,
            func: Box::new(func),
        }))
    }

    /// Wraps a stateful or non-parallelizable `Send + Sync + 'static` Rust
    /// callback into a callable handle rejected by `std.par` / `Host::par_call`.
    pub fn new_impure<F>(name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        HostFnHandle(Arc::new(HostFnInner {
            id: NEXT_HANDLE_ID.fetch_add(1, AtomicOrdering::Relaxed),
            name: name.into(),
            is_pure: false,
            func: Box::new(func),
        }))
    }

    /// Returns the deterministic monotonic creation ID of this handle.
    #[inline]
    pub fn id(&self) -> u64 {
        self.0.id
    }

    /// Returns whether this native callback is marked pure/parallel-safe.
    #[inline]
    pub fn is_pure(&self) -> bool {
        self.0.is_pure
    }

    /// Returns the diagnostic name of this native host function.
    pub fn name(&self) -> &str {
        &self.0.name
    }

    /// Invokes the underlying native Rust function with `arg`.
    #[inline]
    pub fn invoke(&self, arg: Data) -> core::result::Result<Data, String> {
        (self.0.func)(arg)
    }
}

impl Debug for HostFnHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "HostFn({:?})", self.0.name)
    }
}

impl PartialEq for HostFnHandle {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}

impl Eq for HostFnHandle {}

impl Ord for HostFnHandle {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}

impl PartialOrd for HostFnHandle {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Maximum number of fields stored in a cache-friendly flat sorted array inside
/// [`RecordData::Small`] before automatically promoting to a [`BTreeMap`].
pub const SMALL_RECORD_LIMIT: usize = 8;

/// Copy-on-write storage backing [`Data::Record`].
///
/// Small records (`<= 8` fields, the overwhelming majority of KikkoScript
/// records, config entries, and condition payloads) live in a single flat
/// sorted `Vec<(String, Data)>` with zero B-tree node allocations; wider
/// records promote transparently to a [`BTreeMap`] while preserving identical
/// deterministic ordering and structural equality.
#[derive(Clone)]
pub enum RecordData {
    Small(Vec<(String, Data)>),
    Large(BTreeMap<String, Data>),
}

impl RecordData {
    /// Creates an empty small record.
    pub fn empty() -> Self {
        RecordData::Small(Vec::new())
    }

    /// Builds a [`RecordData`] from a [`BTreeMap`], automatically choosing the
    /// flat small-record representation when `map.len() <= SMALL_RECORD_LIMIT`.
    pub fn from_btree_map(map: BTreeMap<String, Data>) -> Self {
        if map.len() <= SMALL_RECORD_LIMIT {
            RecordData::Small(map.into_iter().collect())
        } else {
            RecordData::Large(map)
        }
    }

    /// Builds a [`RecordData`] directly from `(key, value)` pairs without
    /// allocating an intermediate [`BTreeMap`] when `pairs.len() <= SMALL_RECORD_LIMIT`.
    pub fn from_pairs(pairs: Vec<(String, Data)>) -> Self {
        if pairs.len() <= SMALL_RECORD_LIMIT {
            let mut entries: Vec<(String, Data)> = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                match entries.binary_search_by(|(ek, _)| ek.as_str().cmp(k.as_str())) {
                    Ok(idx) => entries[idx].1 = v,
                    Err(idx) => entries.insert(idx, (k, v)),
                }
            }
            RecordData::Small(entries)
        } else {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert(k, v);
            }
            RecordData::from_btree_map(map)
        }
    }

    /// Returns the number of fields in this record.
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            RecordData::Small(v) => v.len(),
            RecordData::Large(m) => m.len(),
        }
    }

    /// Returns `true` if this record has zero fields.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Looks up a field by key (`O(log n)` binary search on small flat slice).
    #[inline]
    pub fn get(&self, key: &str) -> Option<&Data> {
        match self {
            RecordData::Small(v) => v
                .binary_search_by(|(k, _)| k.as_str().cmp(key))
                .ok()
                .map(|i| &v[i].1),
            RecordData::Large(m) => m.get(key),
        }
    }

    /// Returns whether `key` is present in this record.
    #[inline]
    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    /// Inserts or updates a field in place, promoting to [`RecordData::Large`]
    /// if the record grows past [`SMALL_RECORD_LIMIT`].
    pub fn insert(&mut self, key: String, value: Data) -> Option<Data> {
        match self {
            RecordData::Small(v) => {
                match v.binary_search_by(|(k, _)| k.as_str().cmp(key.as_str())) {
                    Ok(idx) => Some(core::mem::replace(&mut v[idx].1, value)),
                    Err(idx) => {
                        if v.len() < SMALL_RECORD_LIMIT {
                            v.insert(idx, (key, value));
                            None
                        } else {
                            let mut map: BTreeMap<String, Data> =
                                core::mem::take(v).into_iter().collect();
                            let prev = map.insert(key, value);
                            *self = RecordData::Large(map);
                            prev
                        }
                    }
                }
            }
            RecordData::Large(m) => m.insert(key, value),
        }
    }

    /// Returns a sorted iterator over `(&String, &Data)` field entries.
    pub fn iter(&self) -> RecordIter<'_> {
        match self {
            RecordData::Small(v) => RecordIter::Small(v.iter()),
            RecordData::Large(m) => RecordIter::Large(m.iter()),
        }
    }

    /// Returns a sorted iterator over `&String` field names.
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.iter().map(|(k, _)| k)
    }

    /// Returns a new [`RecordData`] containing every field of `self` whose key
    /// is not present in `excluded`. Preserves flat [`RecordData::Small`]
    /// storage whenever the remaining field count fits within
    /// [`SMALL_RECORD_LIMIT`].
    pub fn without_keys(&self, excluded: &[&str]) -> RecordData {
        let mut kept: Vec<(String, Data)> = Vec::with_capacity(self.len());
        for (k, v) in self.iter() {
            if !excluded.iter().any(|ex| *ex == k.as_str()) {
                kept.push((k.clone(), v.clone()));
            }
        }
        if kept.len() <= SMALL_RECORD_LIMIT {
            RecordData::Small(kept)
        } else {
            RecordData::Large(kept.into_iter().collect())
        }
    }

    /// Consumes `self` into a [`BTreeMap<String, Data>`].
    pub fn into_btree_map(mut self) -> BTreeMap<String, Data> {
        match &mut self {
            RecordData::Small(v) => core::mem::take(v).into_iter().collect(),
            RecordData::Large(m) => core::mem::take(m),
        }
    }

    /// Clones `self` into a [`BTreeMap<String, Data>`].
    pub fn to_btree_map(&self) -> BTreeMap<String, Data> {
        match self {
            RecordData::Small(v) => v.iter().cloned().collect(),
            RecordData::Large(m) => m.clone(),
        }
    }
}

/// Deterministic sorted iterator over [`RecordData`] entries.
pub enum RecordIter<'a> {
    Small(core::slice::Iter<'a, (String, Data)>),
    Large(alloc::collections::btree_map::Iter<'a, String, Data>),
}

impl<'a> Iterator for RecordIter<'a> {
    type Item = (&'a String, &'a Data);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            RecordIter::Small(it) => it.next().map(|(k, v)| (k, v)),
            RecordIter::Large(it) => it.next(),
        }
    }
}

impl PartialEq for RecordData {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        self.iter().eq(other.iter())
    }
}

impl Eq for RecordData {}

impl Ord for RecordData {
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl PartialOrd for RecordData {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for RecordData {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl From<BTreeMap<String, Data>> for RecordData {
    fn from(map: BTreeMap<String, Data>) -> Self {
        RecordData::from_btree_map(map)
    }
}

impl Drop for RecordData {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        match self {
            RecordData::Small(v) => {
                if v.is_empty() {
                    return;
                }
                for (_, d) in core::mem::take(v) {
                    stack.push(d);
                }
            }
            RecordData::Large(m) => {
                if m.is_empty() {
                    return;
                }
                for (_, d) in core::mem::take(m) {
                    stack.push(d);
                }
            }
        }
        drain_drop_stack(stack);
    }
}

/// Copy-on-write, O(1)-clonable UTF-8 string (`8` bytes inline, supporting
/// in-place Vaporized `Arc::make_mut` appends when uniquely owned).
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SharedString(pub Arc<String>);

impl SharedString {
    #[inline]
    pub fn new(s: String) -> Self {
        SharedString(Arc::new(s))
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut String {
        Arc::make_mut(&mut self.0)
    }

    #[inline]
    pub fn into_string(self) -> String {
        match Arc::try_unwrap(self.0) {
            Ok(s) => s,
            Err(shared) => (*shared).clone(),
        }
    }
}

impl Deref for SharedString {
    type Target = str;
    #[inline]
    fn deref(&self) -> &str {
        self.0.as_str()
    }
}

impl AsRef<str> for SharedString {
    #[inline]
    fn as_ref(&self) -> &str {
        self.0.as_str()
    }
}

impl From<String> for SharedString {
    #[inline]
    fn from(s: String) -> Self {
        SharedString(Arc::new(s))
    }
}

impl From<&str> for SharedString {
    #[inline]
    fn from(s: &str) -> Self {
        SharedString(Arc::new(s.to_string()))
    }
}

impl From<SharedString> for String {
    #[inline]
    fn from(s: SharedString) -> Self {
        s.into_string()
    }
}

impl PartialEq<str> for SharedString {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for SharedString {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<SharedString> for &str {
    #[inline]
    fn eq(&self, other: &SharedString) -> bool {
        *self == other.as_str()
    }
}

impl PartialEq<String> for SharedString {
    #[inline]
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other.as_str()
    }
}

impl PartialEq<SharedString> for String {
    #[inline]
    fn eq(&self, other: &SharedString) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Display for SharedString {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Display::fmt(self.as_str(), f)
    }
}

impl Debug for SharedString {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.as_str(), f)
    }
}

/// O(1)-sliceable, copy-on-write list view (`16` bytes inline).
///
/// `[head, ..tail]` (`Opcode::UnListSlice`) advances `offset` in O(1) time with
/// zero heap allocation, turning all recursive list traversals from `O(N^2)`
/// into true `O(N)`. Uniquely owned zero-offset lists still mutate in-place via
/// `Arc::make_mut` during Vaporized appends and reversals.
#[derive(Clone)]
pub struct ListSlice {
    data: Arc<Vec<Data>>,
    offset: usize,
}

impl ListSlice {
    #[inline]
    pub fn new(items: Vec<Data>) -> Self {
        ListSlice {
            data: Arc::new(items),
            offset: 0,
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[Data] {
        &self.data[self.offset..]
    }

    #[inline]
    pub fn slice_from(&self, start: usize) -> Self {
        let new_offset = self.offset.saturating_add(start).min(self.data.len());
        ListSlice {
            data: Arc::clone(&self.data),
            offset: new_offset,
        }
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.data)
    }

    /// Raw pointer identity of the underlying `Arc<Vec<Data>>` allocation.
    #[inline]
    pub fn backing_ptr(&self) -> usize {
        Arc::as_ptr(&self.data) as usize
    }

    /// Full backing slice (including prefix elements before `offset`) for exact
    /// cycle-collector reachability accounting.
    #[inline]
    pub fn backing_slice(&self) -> &[Data] {
        self.data.as_slice()
    }

    #[inline]
    pub fn offset(&self) -> usize {
        self.offset
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.data, &other.data) && self.offset == other.offset
    }

    /// Consumes `self` into an owned `Vec<Data>` (zero-copy when uniquely owned
    /// at offset `0`, with zero dummy `Arc` allocation).
    pub fn into_vec(mut self) -> Vec<Data> {
        let off = self.offset;
        if Arc::strong_count(&self.data) == 1 {
            let mut v = core::mem::take(Arc::make_mut(&mut self.data));
            self.offset = 0;
            if off > 0 {
                v.drain(..off);
            }
            v
        } else {
            self.data[off..].to_vec()
        }
    }

    /// Functional-but-in-place list concatenation: reuses `self`'s buffer when
    /// uniquely owned at offset `0` and moves `rhs` elements when uniquely owned.
    pub fn extend_owned(&mut self, rhs: ListSlice) {
        if self.offset == 0 && Arc::strong_count(&self.data) == 1 {
            let target = Arc::make_mut(&mut self.data);
            if rhs.offset == 0 && Arc::strong_count(&rhs.data) == 1 {
                target.extend(rhs.into_vec());
            } else {
                target.extend_from_slice(rhs.as_slice());
            }
        } else {
            let mut out = Vec::with_capacity(self.len().saturating_add(rhs.len()));
            out.extend_from_slice(self.as_slice());
            if rhs.offset == 0 && Arc::strong_count(&rhs.data) == 1 {
                out.extend(rhs.into_vec());
            } else {
                out.extend_from_slice(rhs.as_slice());
            }
            self.data = Arc::new(out);
            self.offset = 0;
        }
    }

    /// Reverses the list in O(N) time (in-place when uniquely owned at offset `0`).
    pub fn reverse_in_place(&mut self) {
        if self.offset == 0 && Arc::strong_count(&self.data) == 1 {
            Arc::make_mut(&mut self.data).reverse();
        } else {
            let mut v = self.as_slice().to_vec();
            v.reverse();
            self.data = Arc::new(v);
            self.offset = 0;
        }
    }
}

impl Deref for ListSlice {
    type Target = [Data];
    #[inline]
    fn deref(&self) -> &[Data] {
        self.as_slice()
    }
}

impl From<Vec<Data>> for ListSlice {
    #[inline]
    fn from(v: Vec<Data>) -> Self {
        ListSlice::new(v)
    }
}

impl core::iter::FromIterator<Data> for ListSlice {
    #[inline]
    fn from_iter<T: IntoIterator<Item = Data>>(iter: T) -> Self {
        ListSlice::new(iter.into_iter().collect())
    }
}

impl PartialEq for ListSlice {
    fn eq(&self, other: &Self) -> bool {
        if self.ptr_eq(other) {
            return true;
        }
        self.as_slice() == other.as_slice()
    }
}

impl Eq for ListSlice {}

impl Ord for ListSlice {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            return Ordering::Equal;
        }
        self.as_slice().cmp(other.as_slice())
    }
}

impl PartialOrd for ListSlice {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for ListSlice {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.as_slice(), f)
    }
}

impl Drop for ListSlice {
    fn drop(&mut self) {
        if Arc::strong_count(&self.data) == 1 && !self.data.is_empty() {
            let elems = core::mem::take(Arc::make_mut(&mut self.data));
            self.offset = 0;
            drain_drop_stack(elems);
        }
    }
}

/// Copy-on-write, O(1)-clonable tuple (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedTuple(pub Arc<Vec<Data>>);

impl SharedTuple {
    #[inline]
    pub fn new(elems: Vec<Data>) -> Self {
        SharedTuple(Arc::new(elems))
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub fn into_vec(mut self) -> Vec<Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Deref for SharedTuple {
    type Target = [Data];
    #[inline]
    fn deref(&self) -> &[Data] {
        self.0.as_slice()
    }
}

impl From<Vec<Data>> for SharedTuple {
    #[inline]
    fn from(v: Vec<Data>) -> Self {
        SharedTuple::new(v)
    }
}

impl core::iter::FromIterator<Data> for SharedTuple {
    #[inline]
    fn from_iter<T: IntoIterator<Item = Data>>(iter: T) -> Self {
        SharedTuple::new(iter.into_iter().collect())
    }
}

impl PartialEq for SharedTuple {
    fn eq(&self, other: &Self) -> bool {
        self.ptr_eq(other) || self.0.as_slice() == other.0.as_slice()
    }
}

impl Eq for SharedTuple {}

impl Ord for SharedTuple {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.ptr_eq(other) {
            return Ordering::Equal;
        }
        self.0.as_slice().cmp(other.0.as_slice())
    }
}

impl PartialOrd for SharedTuple {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Debug for SharedTuple {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(self.0.as_slice(), f)
    }
}

impl Drop for SharedTuple {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.is_empty() {
            let elems = core::mem::take(Arc::make_mut(&mut self.0));
            drain_drop_stack(elems);
        }
    }
}

/// Copy-on-write `Map` handle (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedMap(pub Arc<BTreeMap<Data, Data>>);

impl SharedMap {
    #[inline]
    pub fn new(entries: BTreeMap<Data, Data>) -> Self {
        SharedMap(Arc::new(entries))
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut BTreeMap<Data, Data> {
        Arc::make_mut(&mut self.0)
    }

    pub fn into_btree_map(mut self) -> BTreeMap<Data, Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Deref for SharedMap {
    type Target = BTreeMap<Data, Data>;
    #[inline]
    fn deref(&self) -> &BTreeMap<Data, Data> {
        &self.0
    }
}

impl Debug for SharedMap {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&*self.0, f)
    }
}

impl Drop for SharedMap {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.is_empty() {
            let map = core::mem::take(Arc::make_mut(&mut self.0));
            let mut stack = Vec::with_capacity(map.len() * 2);
            for (k, v) in map {
                stack.push(k);
                stack.push(v);
            }
            drain_drop_stack(stack);
        }
    }
}

/// Copy-on-write `Set` handle (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct SharedSet(pub Arc<BTreeSet<Data>>);

impl SharedSet {
    #[inline]
    pub fn new(items: BTreeSet<Data>) -> Self {
        SharedSet(Arc::new(items))
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.0)
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut BTreeSet<Data> {
        Arc::make_mut(&mut self.0)
    }

    pub fn into_btree_set(mut self) -> BTreeSet<Data> {
        if Arc::strong_count(&self.0) == 1 {
            core::mem::take(Arc::make_mut(&mut self.0))
        } else {
            (*self.0).clone()
        }
    }
}

impl Deref for SharedSet {
    type Target = BTreeSet<Data>;
    #[inline]
    fn deref(&self) -> &BTreeSet<Data> {
        &self.0
    }
}

impl Debug for SharedSet {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&*self.0, f)
    }
}

impl Drop for SharedSet {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) == 1 && !self.0.is_empty() {
            let set = core::mem::take(Arc::make_mut(&mut self.0));
            drain_drop_stack(set.into_iter().collect());
        }
    }
}

/// Boxed nominal label `(tag, payload)` (`8` bytes inline) with iterative `Drop`.
#[derive(Clone)]
pub struct LabelBox {
    inner: Box<(String, Data)>,
}

impl LabelBox {
    #[inline]
    pub fn new(name: String, payload: Data) -> Self {
        LabelBox {
            inner: Box::new((name, payload)),
        }
    }

    pub fn into_parts(mut self) -> (String, Data) {
        let name = core::mem::take(&mut self.inner.0);
        let val = core::mem::replace(&mut self.inner.1, Data::Unit);
        (name, val)
    }
}

impl Deref for LabelBox {
    type Target = (String, Data);
    #[inline]
    fn deref(&self) -> &(String, Data) {
        &self.inner
    }
}

impl AsRef<(String, Data)> for LabelBox {
    #[inline]
    fn as_ref(&self) -> &(String, Data) {
        &self.inner
    }
}

impl Debug for LabelBox {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&*self.inner, f)
    }
}

impl Drop for LabelBox {
    fn drop(&mut self) {
        if !matches!(self.inner.1, Data::Unit) {
            let inner = core::mem::replace(&mut self.inner.1, Data::Unit);
            drain_drop_stack(vec![inner]);
        }
    }
}

/// Iteratively detaches and drops arbitrarily deep nested [`Data`] trees on a
/// heap worklist so destroying deeply nested structures never overflows the
/// native Rust stack.
pub fn drain_drop_stack(mut stack: Vec<Data>) {
    while let Some(mut node) = stack.pop() {
        match &mut node {
            Data::Label(lbl) => {
                if !matches!(lbl.inner.1, Data::Unit) {
                    stack.push(core::mem::replace(&mut lbl.inner.1, Data::Unit));
                }
            }
            Data::Tuple(t) => {
                if Arc::strong_count(&t.0) == 1 && !t.0.is_empty() {
                    stack.extend(core::mem::take(Arc::make_mut(&mut t.0)));
                }
            }
            Data::List(ls) => {
                if Arc::strong_count(&ls.data) == 1 && !ls.data.is_empty() {
                    stack.extend(core::mem::take(Arc::make_mut(&mut ls.data)));
                    ls.offset = 0;
                }
            }
            Data::Record(rec) => {
                if Arc::strong_count(rec) == 1 && !rec.is_empty() {
                    match Arc::make_mut(rec) {
                        RecordData::Small(v) => {
                            for (_, d) in core::mem::take(v) {
                                stack.push(d);
                            }
                        }
                        RecordData::Large(m) => {
                            for (_, d) in core::mem::take(m) {
                                stack.push(d);
                            }
                        }
                    }
                }
            }
            Data::Map(m) => {
                if Arc::strong_count(&m.0) == 1 && !m.0.is_empty() {
                    for (k, v) in core::mem::take(Arc::make_mut(&mut m.0)) {
                        stack.push(k);
                        stack.push(v);
                    }
                }
            }
            Data::Set(s) => {
                if Arc::strong_count(&s.0) == 1 && !s.0.is_empty() {
                    stack.extend(core::mem::take(Arc::make_mut(&mut s.0)));
                }
            }
            Data::PartialBuiltin(pb) => {
                if Arc::strong_count(&pb.0) == 1 && !pb.0.args.is_empty() {
                    stack.extend(core::mem::take(&mut Arc::make_mut(&mut pb.0).args));
                }
            }
            Data::Closure(c) => {
                for up in core::mem::take(&mut c.captures) {
                    if let crate::closure::Upvalue::Strong(cell) = up {
                        if Arc::strong_count(&cell) == 1 {
                            if let Some(inner) = crate::sync::lock_unpoisoned(&cell.slot).take() {
                                stack.push(inner);
                            }
                        }
                    }
                }
                for group in core::mem::take(&mut c.rec_groups) {
                    if Arc::strong_count(&group) == 1 {
                        let mut guard = crate::sync::lock_unpoisoned(&group.slots);
                        for slot in guard.iter_mut() {
                            if let Some(inner) = slot.take() {
                                stack.push(inner);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Built-in KikkoScript datatypes.
///
/// All heap/wide variants are thin `Arc`/`Box` handles (`<= 16` bytes), keeping
/// every `Data` value compact (`<= 24` bytes in 100% `#![forbid(unsafe_code)]`
/// Rust) with O(1) cloning and iterative stack-safe `Eq`, `Ord`, `Display`, and
/// `Drop`.
#[derive(Clone)]
pub enum Data {
    // KikkoScript Data (Atomic)
    /// Float Numbers, represented as double-precision floating points.
    Float(f64),
    /// Signed 64-bit integer.
    Integer(i64),
    /// Exact normalized rational number (`i128 / u128`, boxed to stay compact).
    Rat(Box<Rat>),

    /// A boolean (`True` or `False`).
    Boolean(bool),
    /// Copy-on-write UTF-8 encoded string (O(1) clone).
    String(SharedString),
    /// First-class immutable interned keyword atom (`:host`, `:prod`).
    Keyword(SharedString),
    /// Copy-on-write immutable byte buffer `Bytes`.
    Bytes(Arc<Vec<u8>>),
    /// Copy-on-write dense contiguous `f64` array `F64Array`.
    FloatArray(Arc<Vec<f64>>),
    /// Pre-compiled Raku-style regular expression (`rx{...}`).
    Regex(Arc<RegexProgram>),

    /// Represents a function, i.e. some bytecode without a context.
    Lambda(Arc<Lambda>),

    /// Some bytecode with a context that can be run.
    Closure(Box<Closure>),

    /// First-class built-in pure VM primitive (e.g. `map-assoc`, `set-union`).
    Builtin(Builtin),

    /// Partially applied curried built-in VM primitive (e.g. `map-assoc 'k'`).
    PartialBuiltin(PartialBuiltin),

    /// A first-class algebraic effect handle with a generative nominal
    /// [`EffectId`] that yields to an enclosing `handle` block or host
    /// scheduler when invoked.
    Effect(Box<(EffectId, String)>),

    /// A one-shot delimited continuation bound to `resume` inside a `handle`
    /// arm.
    Continuation(ContinuationHandle),

    /// Callable bound to `invoke-restart` inside a `handle` arm; consumes the
    /// shared one-shot continuation and dispatches to a named live restart.
    RestartInvoker(ContinuationHandle),

    /// Callable bound to `has-restart` inside a `handle` arm; checks whether a
    /// named restart is active on the live stack.
    RestartChecker(Arc<Vec<String>>),

    /// Callable bound to `decline` inside a `handle` arm; forwards the active
    /// effect/condition (preserving its live restarts) to enclosing handlers.
    Decliner(ContinuationHandle),

    /// `Kind` is a bare nominal tag name used by `Label` / `UnLabel` / `TryUnLabel`.
    Kind(SharedString),
    /// A Label is a nominal tag wrapping an inner value (or `Data::Unit` for
    /// zero-argument variants such as `None`).
    Label(LabelBox),

    // Compound Datatypes
    /// The empty tuple `()`.
    Unit,
    /// Copy-on-write non-empty tuple `(a, b)` (O(1) clone).
    Tuple(SharedTuple),
    /// Copy-on-write O(1)-sliceable list `[a, b, c]`.
    List(ListSlice),
    /// A copy-on-write record (nominal `Rec { x = 1, y = 2 }` or module export map).
    Record(Arc<RecordData>),
    /// Copy-on-write immutable associative map `Map k v`.
    Map(SharedMap),
    /// Copy-on-write immutable ordered set `Set a`.
    Set(SharedSet),
    /// Opaque, safe `Send + Sync` Rust host object (`DBPool`, `Regex`, etc.).
    UserData(UserDataHandle),
    /// First-class inline native Rust callback registered by [`Host::with_fn`].
    HostFn(HostFnHandle),
}

const _: () = assert!(core::mem::size_of::<Data>() <= 24);

impl Data {
    /// Convenience constructor for an opaque Rust [`UserDataHandle`].
    pub fn user_data<T: Any + Send + Sync + 'static>(value: T) -> Data {
        Data::UserData(UserDataHandle::new(value))
    }

    /// Attempts to borrow an opaque [`Data::UserData`] payload as `&T`.
    pub fn downcast_user_data<T: Any + Send + Sync + 'static>(&self) -> Option<&T> {
        match self {
            Data::UserData(handle) => handle.downcast_ref::<T>(),
            _ => None,
        }
    }

    /// Convenience constructor for a partially applied curried `Builtin`.
    pub fn partial_builtin(builtin: Builtin, args: Vec<Data>) -> Data {
        Data::PartialBuiltin(PartialBuiltin::new(builtin, args))
    }

    /// Returns a static diagnostic type tag for this value in O(1) without cloning.
    pub fn kind_name(&self) -> &'static str {
        match self {
            Data::Float(_) => "Float",
            Data::Integer(_) => "Int",
            Data::Rat(_) => "Rat",
            Data::Boolean(_) => "Bool",
            Data::String(_) => "String",
            Data::Keyword(_) => "Keyword",
            Data::Bytes(_) => "Bytes",
            Data::FloatArray(_) => "F64Array",
            Data::Regex(_) => "Regex",
            Data::Lambda(_) => "Lambda",
            Data::Closure(_) => "Closure",
            Data::Builtin(_) => "Builtin",
            Data::PartialBuiltin(_) => "PartialBuiltin",
            Data::Effect(_) => "Effect",
            Data::Continuation(_) => "Continuation",
            Data::RestartInvoker(_) => "RestartInvoker",
            Data::RestartChecker(_) => "RestartChecker",
            Data::Decliner(_) => "Decliner",
            Data::Kind(_) => "Kind",
            Data::Label(_) => "Label",
            Data::Unit => "Unit",
            Data::Tuple(_) => "Tuple",
            Data::List(_) => "List",
            Data::Record(_) => "Record",
            Data::Map(_) => "Map",
            Data::Set(_) => "Set",
            Data::UserData(_) => "UserData",
            Data::HostFn(_) => "HostFn",
        }
    }

    /// Convenience constructor for a first-class native Rust [`Data::HostFn`].
    pub fn host_fn<F>(name: impl Into<String>, func: F) -> Data
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        Data::HostFn(HostFnHandle::new(name, func))
    }

    /// Convenience constructor for a stateful/impure native Rust [`Data::HostFn`]
    /// rejected by `std.par` / `Host::par_call`.
    pub fn impure_host_fn<F>(name: impl Into<String>, func: F) -> Data
    where
        F: Fn(Data) -> core::result::Result<Data, String> + Send + Sync + 'static,
    {
        Data::HostFn(HostFnHandle::new_impure(name, func))
    }

    /// Convenience constructor for a nominal `Data::Label`.
    pub fn label(name: impl Into<String>, value: Data) -> Data {
        Data::Label(LabelBox::new(name.into(), value))
    }

    /// Convenience constructor for a first-class `Data::Effect`.
    pub fn effect(id: EffectId, name: impl Into<String>) -> Data {
        Data::Effect(Box::new((id, name.into())))
    }

    /// Convenience constructor for a copy-on-write `Data::String`.
    #[inline]
    pub fn string(s: impl Into<SharedString>) -> Data {
        Data::String(s.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Keyword`.
    #[inline]
    pub fn keyword(k: impl Into<SharedString>) -> Data {
        Data::Keyword(k.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Kind`.
    #[inline]
    pub fn kind(s: impl Into<SharedString>) -> Data {
        Data::Kind(s.into())
    }

    /// Convenience constructor for a copy-on-write `Data::Tuple`.
    pub fn tuple(items: Vec<Data>) -> Data {
        Data::Tuple(SharedTuple::new(items))
    }

    /// Convenience constructor for a copy-on-write O(1)-sliceable `Data::List`.
    pub fn list(items: Vec<Data>) -> Data {
        Data::List(ListSlice::new(items))
    }

    /// Convenience constructor for a copy-on-write `Data::Record`.
    pub fn record(fields: BTreeMap<String, Data>) -> Data {
        Data::Record(Arc::new(RecordData::from_btree_map(fields)))
    }

    /// Convenience constructor for a copy-on-write `Data::Record` directly from
    /// key/value pairs (avoids `BTreeMap` allocation for `<= 8` fields).
    pub fn record_from_pairs(pairs: Vec<(String, Data)>) -> Data {
        Data::Record(Arc::new(RecordData::from_pairs(pairs)))
    }

    /// Convenience constructor for a copy-on-write `Data::Map`.
    pub fn map(entries: BTreeMap<Data, Data>) -> Data {
        Data::Map(SharedMap::new(entries))
    }

    /// Convenience constructor for a copy-on-write `Data::Set`.
    pub fn set(items: BTreeSet<Data>) -> Data {
        Data::Set(SharedSet::new(items))
    }

    /// Convenience constructor for an exact `Data::Rat`.
    pub fn rat(r: Rat) -> Data {
        Data::Rat(Box::new(r))
    }

    /// Convenience constructor for a copy-on-write `Data::Bytes`.
    pub fn bytes(buf: Vec<u8>) -> Data {
        Data::Bytes(Arc::new(buf))
    }

    /// Convenience constructor for a copy-on-write dense `Data::FloatArray`.
    pub fn float_array(vals: Vec<f64>) -> Data {
        Data::FloatArray(Arc::new(vals))
    }

    fn discriminant_rank(&self) -> u8 {
        match self {
            Data::Unit => 0,
            Data::Boolean(_) => 1,
            Data::Integer(_) => 2,
            Data::Float(_) => 3,
            Data::Rat(_) => 4,
            Data::String(_) => 5,
            Data::Keyword(_) => 29,
            Data::Bytes(_) => 6,
            Data::FloatArray(_) => 7,
            Data::Regex(_) => 27,
            Data::Kind(_) => 8,
            Data::Label(_) => 9,
            Data::Tuple(_) => 10,
            Data::List(_) => 11,
            Data::Record(_) => 12,
            Data::Map(_) => 13,
            Data::Set(_) => 14,
            Data::Effect(_) => 15,
            Data::Builtin(_) => 16,
            Data::PartialBuiltin(_) => 28,
            Data::Lambda(_) => 17,
            Data::Closure(_) => 18,
            Data::Continuation(_) => 19,
            Data::RestartInvoker(_) => 20,
            Data::RestartChecker(_) => 21,
            Data::Decliner(_) => 22,
            Data::UserData(_) => 23,
            Data::HostFn(_) => 24,
        }
    }

    /// Iterative, streaming, memory-bounded formatter used by `to-string` so
    /// deeply nested trees or shared `Arc` DAGs never overflow the Rust stack
    /// or allocate gigabytes before hitting a sandbox `memory_budget`.
    pub fn format_bounded(&self, max_bytes: usize) -> core::result::Result<String, ()> {
        let mut out = String::new();
        self.write_iterative(&mut out, Some(max_bytes))?;
        Ok(out)
    }

    /// Formats a bounded human-readable preview (at most `max_bytes` bytes plus
    /// `"..."`) for VM, builtin, and host error diagnostics so hostile DAGs or
    /// huge collections can never DoS error formatting.
    pub fn format_preview(&self, max_bytes: usize) -> String {
        let mut out = String::new();
        match self.write_iterative(&mut out, Some(max_bytes)) {
            Ok(()) => out,
            Err(()) => {
                while out.len() > max_bytes || !out.is_char_boundary(out.len()) {
                    out.pop();
                }
                out.push_str("...");
                out
            }
        }
    }

    fn write_iterative<W: FmtWrite>(
        &self,
        out: &mut W,
        max_bytes: Option<usize>,
    ) -> core::result::Result<(), ()> {
        enum Task<'a> {
            Lit(&'a str),
            Owned(String),
            Val(&'a Data),
        }

        let cap_opt = max_bytes.map(|l| l.saturating_add(2));
        let mut written = 0usize;
        let mut push_str = |s: &str, out: &mut W| -> core::result::Result<(), ()> {
            written = written.saturating_add(s.len());
            if let Some(limit) = max_bytes {
                if written > limit {
                    return Err(());
                }
            }
            out.write_str(s).map_err(|_| ())
        };

        let mut stack = vec![Task::Val(self)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Lit(s) => push_str(s, out)?,
                Task::Owned(s) => push_str(&s, out)?,
                Task::Val(val) => match val {
                    Data::Float(n) => push_str(&format!("{}", n), out)?,
                    Data::Integer(n) => push_str(&format!("{}", n), out)?,
                    Data::Rat(r) => push_str(&format!("{}", r), out)?,
                    Data::Boolean(b) => push_str(if *b { "True" } else { "False" }, out)?,
                    Data::String(s) => push_str(s.as_str(), out)?,
                    Data::Keyword(k) => {
                        push_str(":", out)?;
                        push_str(k.as_str(), out)?;
                    }
                    Data::Bytes(buf) => {
                        let mut tmp = format!("#<bytes {}:", buf.len());
                        for b in buf.iter().take(16) {
                            let _ = write!(tmp, " {:02x}", b);
                        }
                        if buf.len() > 16 {
                            tmp.push_str(" ...");
                        }
                        tmp.push('>');
                        push_str(&tmp, out)?;
                    }
                    Data::FloatArray(vals) => {
                        push_str("f64[", out)?;
                        for (idx, v) in vals.iter().enumerate() {
                            if idx > 0 {
                                push_str(", ", out)?;
                            }
                            push_str(&format!("{}", v), out)?;
                        }
                        push_str("]", out)?;
                    }
                    Data::Regex(rx) => push_str(&format!("{}", rx), out)?,
                    Data::Lambda(_) | Data::Closure(_) => push_str("Function", out)?,
                    Data::Builtin(b) => push_str(&format!("Builtin({})", b.name()), out)?,
                    Data::PartialBuiltin(pb) => {
                        push_str(&format!("Builtin({})", pb.0.builtin.name()), out)?
                    }
                    Data::Effect(eff) => push_str(&format!("Effect({})", eff.1), out)?,
                    Data::Continuation(_) => push_str("Continuation", out)?,
                    Data::RestartInvoker(_) => push_str("RestartInvoker", out)?,
                    Data::RestartChecker(_) => push_str("RestartChecker", out)?,
                    Data::Decliner(_) => push_str("Decliner", out)?,
                    Data::Kind(n) => push_str(n.as_str(), out)?,
                    Data::Label(lbl) => {
                        if matches!(lbl.1, Data::Unit) {
                            push_str(&lbl.0, out)?;
                        } else {
                            stack.push(Task::Val(&lbl.1));
                            stack.push(Task::Lit(" "));
                            stack.push(Task::Lit(&lbl.0));
                        }
                    }
                    Data::Unit => push_str("()", out)?,
                    Data::Tuple(t) => {
                        let cap = cap_opt;
                        let len = cap.map_or(t.len(), |c| t.len().min(c));
                        if cap.is_some_and(|c| t.len() > c) {
                            stack.push(Task::Lit("..."));
                        }
                        stack.push(Task::Lit(")"));
                        for (idx, item) in t.iter().take(len).enumerate().rev() {
                            stack.push(Task::Val(item));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("("));
                    }
                    Data::List(items) => {
                        let cap = cap_opt;
                        let len = cap.map_or(items.len(), |c| items.len().min(c));
                        if cap.is_some_and(|c| items.len() > c) {
                            stack.push(Task::Lit("..."));
                        }
                        stack.push(Task::Lit("]"));
                        for (idx, item) in items.iter().take(len).enumerate().rev() {
                            stack.push(Task::Val(item));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("["));
                    }
                    Data::Record(fields) => {
                        let cap = cap_opt;
                        let entries: Vec<(&String, &Data)> = match cap {
                            Some(c) => fields.iter().take(c).collect(),
                            None => fields.iter().collect(),
                        };
                        stack.push(Task::Lit(" }"));
                        for (idx, (k, v)) in entries.into_iter().enumerate().rev() {
                            stack.push(Task::Val(v));
                            stack.push(Task::Lit(": "));
                            stack.push(Task::Owned(k.clone()));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("{ "));
                    }
                    Data::Map(entries) => {
                        let cap = cap_opt;
                        let items: Vec<(&Data, &Data)> = match cap {
                            Some(c) => entries.iter().take(c).collect(),
                            None => entries.iter().collect(),
                        };
                        stack.push(Task::Lit(" }"));
                        for (idx, (k, v)) in items.into_iter().enumerate().rev() {
                            stack.push(Task::Val(v));
                            stack.push(Task::Lit(": "));
                            stack.push(Task::Val(k));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("{ "));
                    }
                    Data::Set(items) => {
                        let cap = cap_opt;
                        let elems: Vec<&Data> = match cap {
                            Some(c) => items.iter().take(c).collect(),
                            None => items.iter().collect(),
                        };
                        stack.push(Task::Lit(" }"));
                        for (idx, item) in elems.into_iter().enumerate().rev() {
                            stack.push(Task::Val(item));
                            if idx > 0 {
                                stack.push(Task::Lit(", "));
                            }
                        }
                        stack.push(Task::Lit("#{ "));
                    }
                    Data::UserData(u) => push_str(&format!("UserData({})", u.type_name()), out)?,
                    Data::HostFn(hf) => push_str(&format!("HostFn({})", hf.name()), out)?,
                },
            }
        }
        Ok(())
    }

    /// Compares two [`Data`] values iteratively with `Arc::ptr_eq`
    /// short-circuiting and an optional node-visit budget (returns `Err(())`
    /// when a hostile unshared or DAG comparison exceeds `max_nodes`).
    pub fn cmp_bounded(&self, other: &Self, max_nodes: Option<usize>) -> core::result::Result<Ordering, ()> {
        self.cmp_bounded_with_work(other, max_nodes).map(|(ord, _)| ord)
    }

    /// Like [`Data::cmp_bounded`], also returning the total structural work
    /// units consumed (counting node visits plus proportional leaf length for
    /// long strings, byte buffers, and `FloatArray`s) so VM comparison opcodes
    /// can charge proportional step budget.
    pub fn cmp_bounded_with_work(
        &self,
        other: &Self,
        max_work: Option<usize>,
    ) -> core::result::Result<(Ordering, usize), ()> {
        enum CmpTask<'a> {
            Data(&'a Data, &'a Data),
            Str(&'a str, &'a str),
            Usize(usize, usize),
        }

        let mut visits = 0usize;
        let mut work = 0usize;
        let mut seen_pairs: Option<BTreeSet<(u8, usize, usize, usize)>> = None;
        let mut stack = vec![CmpTask::Data(self, other)];

        let mut already_proved_equal =
            |visits: usize, rank: u8, pa: usize, pb: usize, extra: usize| -> bool {
                if visits <= 64 {
                    return false;
                }
                let set = seen_pairs.get_or_insert_with(BTreeSet::new);
                !set.insert((rank, pa, pb, extra))
            };

        while let Some(task) = stack.pop() {
            visits = visits.saturating_add(1);
            work = work.saturating_add(1);
            if let Some(limit) = max_work {
                if work > limit {
                    return Err(());
                }
            }
            match task {
                CmpTask::Str(a, b) => {
                    work = work.saturating_add(a.len().min(b.len()) / 32);
                    if let Some(limit) = max_work {
                        if work > limit {
                            return Err(());
                        }
                    }
                    let ord = a.cmp(b);
                    if ord != Ordering::Equal {
                        return Ok((ord, work));
                    }
                }
                CmpTask::Usize(a, b) => {
                    let ord = a.cmp(&b);
                    if ord != Ordering::Equal {
                        return Ok((ord, work));
                    }
                }
                CmpTask::Data(lhs, rhs) => {
                    if core::ptr::eq(lhs, rhs) {
                        continue;
                    }
                    let rank_cmp = lhs.discriminant_rank().cmp(&rhs.discriminant_rank());
                    if rank_cmp != Ordering::Equal {
                        return Ok((rank_cmp, work));
                    }
                    let leaf_ord = match (lhs, rhs) {
                        (Data::Unit, Data::Unit) => Ordering::Equal,
                        (Data::Boolean(a), Data::Boolean(b)) => a.cmp(b),
                        (Data::Integer(a), Data::Integer(b)) => a.cmp(b),
                        (Data::Float(a), Data::Float(b)) => cmp_f64_canonical(*a, *b),
                        (Data::Rat(a), Data::Rat(b)) => a.cmp(b),
                        (Data::String(a), Data::String(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_str().cmp(b.as_str())
                            }
                        }
                        (Data::Keyword(a), Data::Keyword(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_str().cmp(b.as_str())
                            }
                        }
                        (Data::Bytes(a), Data::Bytes(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 32);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                a.as_slice().cmp(b.as_slice())
                            }
                        }
                        (Data::FloatArray(a), Data::FloatArray(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                work = work.saturating_add(a.len().min(b.len()) / 8);
                                if let Some(limit) = max_work {
                                    if work > limit {
                                        return Err(());
                                    }
                                }
                                let mut ord = Ordering::Equal;
                                for (x, y) in a.iter().zip(b.iter()) {
                                    ord = cmp_f64_canonical(*x, *y);
                                    if ord != Ordering::Equal {
                                        break;
                                    }
                                }
                                if ord == Ordering::Equal {
                                    a.len().cmp(&b.len())
                                } else {
                                    ord
                                }
                            }
                        }
                        (Data::Regex(a), Data::Regex(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                a.source
                                    .cmp(&b.source)
                                    .then_with(|| a.flags.format_adverbs().cmp(&b.flags.format_adverbs()))
                            }
                        }
                        (Data::Kind(a), Data::Kind(b)) => {
                            if a.ptr_eq(b) {
                                Ordering::Equal
                            } else {
                                a.as_str().cmp(b.as_str())
                            }
                        }
                        (Data::Label(a), Data::Label(b)) => {
                            let pa = core::ptr::from_ref(a.as_ref()) as usize;
                            let pb = core::ptr::from_ref(b.as_ref()) as usize;
                            if pa == pb || already_proved_equal(visits, 1, pa, pb, 0) {
                                Ordering::Equal
                            } else {
                                let name_ord = a.0.cmp(&b.0);
                                if name_ord != Ordering::Equal {
                                    name_ord
                                } else {
                                    stack.push(CmpTask::Data(&a.1, &b.1));
                                    Ordering::Equal
                                }
                            }
                        }
                        (Data::Tuple(a), Data::Tuple(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !already_proved_equal(visits, 2, pa, pb, 0) {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                for (x, y) in a.iter().zip(b.iter()).rev() {
                                    stack.push(CmpTask::Data(x, y));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::List(a), Data::List(b)) => {
                            let same_slice_seen = a.len() == b.len()
                                && !a.is_empty()
                                && already_proved_equal(
                                    visits,
                                    3,
                                    a.as_slice().as_ptr() as usize,
                                    b.as_slice().as_ptr() as usize,
                                    a.len(),
                                );
                            if !a.ptr_eq(b) && !same_slice_seen {
                                stack.push(CmpTask::Usize(a.len(), b.len()));
                                for (x, y) in a.iter().zip(b.iter()).rev() {
                                    stack.push(CmpTask::Data(x, y));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Record(a), Data::Record(b)) => {
                            let pa = Arc::as_ptr(a) as usize;
                            let pb = Arc::as_ptr(b) as usize;
                            if !Arc::ptr_eq(a, b) && !already_proved_equal(visits, 4, pa, pb, 0) {
                                let a_entries: Vec<(&String, &Data)> = a.iter().collect();
                                let b_entries: Vec<(&String, &Data)> = b.iter().collect();
                                stack.push(CmpTask::Usize(a_entries.len(), b_entries.len()));
                                for ((ka, va), (kb, vb)) in
                                    a_entries.into_iter().zip(b_entries.into_iter()).rev()
                                {
                                    stack.push(CmpTask::Data(va, vb));
                                    stack.push(CmpTask::Str(ka.as_str(), kb.as_str()));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Map(a), Data::Map(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !already_proved_equal(visits, 5, pa, pb, 0) {
                                let a_entries: Vec<(&Data, &Data)> = a.iter().collect();
                                let b_entries: Vec<(&Data, &Data)> = b.iter().collect();
                                stack.push(CmpTask::Usize(a_entries.len(), b_entries.len()));
                                for ((ka, va), (kb, vb)) in
                                    a_entries.into_iter().zip(b_entries.into_iter()).rev()
                                {
                                    stack.push(CmpTask::Data(va, vb));
                                    stack.push(CmpTask::Data(ka, kb));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Set(a), Data::Set(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if !a.ptr_eq(b) && !already_proved_equal(visits, 6, pa, pb, 0) {
                                let a_elems: Vec<&Data> = a.iter().collect();
                                let b_elems: Vec<&Data> = b.iter().collect();
                                stack.push(CmpTask::Usize(a_elems.len(), b_elems.len()));
                                for (xa, xb) in a_elems.into_iter().zip(b_elems.into_iter()).rev() {
                                    stack.push(CmpTask::Data(xa, xb));
                                }
                            }
                            Ordering::Equal
                        }
                        (Data::Effect(a), Data::Effect(b)) => {
                            a.0 .0.cmp(&b.0 .0).then_with(|| a.1.cmp(&b.1))
                        }
                        (Data::Builtin(a), Data::Builtin(b)) => a.cmp(b),
                        (Data::PartialBuiltin(a), Data::PartialBuiltin(b)) => {
                            let pa = Arc::as_ptr(&a.0) as usize;
                            let pb = Arc::as_ptr(&b.0) as usize;
                            if a.ptr_eq(b) || already_proved_equal(visits, 7, pa, pb, 0) {
                                Ordering::Equal
                            } else {
                                let ord = a.0.builtin.cmp(&b.0.builtin);
                                if ord != Ordering::Equal {
                                    ord
                                } else {
                                    stack.push(CmpTask::Usize(a.0.args.len(), b.0.args.len()));
                                    for (xa, xb) in a.0.args.iter().zip(b.0.args.iter()).rev() {
                                        stack.push(CmpTask::Data(xa, xb));
                                    }
                                    Ordering::Equal
                                }
                            }
                        }
                        (Data::Lambda(a), Data::Lambda(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                a.cmp(b)
                            }
                        }
                        (Data::Closure(a), Data::Closure(b)) => a.cmp(b),
                        (Data::Continuation(a), Data::Continuation(b))
                        | (Data::RestartInvoker(a), Data::RestartInvoker(b))
                        | (Data::Decliner(a), Data::Decliner(b)) => a.cmp(b),
                        (Data::RestartChecker(a), Data::RestartChecker(b)) => {
                            if Arc::ptr_eq(a, b) {
                                Ordering::Equal
                            } else {
                                a.as_slice().cmp(b.as_slice())
                            }
                        }
                        (Data::UserData(a), Data::UserData(b)) => a.cmp(b),
                        (Data::HostFn(a), Data::HostFn(b)) => a.cmp(b),
                        _ => unreachable!("discriminant_rank matched identically"),
                    };
                    if leaf_ord != Ordering::Equal {
                        return Ok((leaf_ord, work));
                    }
                }
            }
        }
        Ok((Ordering::Equal, work))
    }

    /// Returns a stable `(kind_tag, ptr_addr, len)` identity for heap-allocated
    /// container variants so traversals (such as host memory accounting) can
    /// deduplicate shared DAG subgraphs without double-counting or hanging.
    pub fn heap_identity(&self) -> Option<(u8, usize, usize)> {
        match self {
            Data::Label(lbl) => Some((1, core::ptr::from_ref(lbl.as_ref()) as usize, 0)),
            Data::Tuple(t) => Some((2, Arc::as_ptr(&t.0) as usize, t.len())),
            Data::List(ls) => Some((3, ls.as_slice().as_ptr() as usize, ls.len())),
            Data::Record(rec) => Some((4, Arc::as_ptr(rec) as usize, rec.len())),
            Data::Map(m) => Some((5, Arc::as_ptr(&m.0) as usize, m.len())),
            Data::Set(s) => Some((6, Arc::as_ptr(&s.0) as usize, s.len())),
            Data::PartialBuiltin(pb) => Some((7, Arc::as_ptr(&pb.0) as usize, pb.0.args.len())),
            Data::String(s) => Some((8, s.as_str().as_ptr() as usize, s.len())),
            Data::Keyword(k) => Some((11, k.as_str().as_ptr() as usize, k.len())),
            Data::Bytes(b) => Some((9, Arc::as_ptr(b) as usize, b.len())),
            Data::FloatArray(v) => Some((10, Arc::as_ptr(v) as usize, v.len())),
            _ => None,
        }
    }
}

#[inline]
fn cmp_f64_canonical(a: f64, b: f64) -> Ordering {
    if a == 0.0 && b == 0.0 {
        Ordering::Equal
    } else {
        a.total_cmp(&b)
    }
}

impl PartialEq for Data {
    /// Mathematically consistent structural equality agreeing identically with
    /// [`Ord`] (`a == b` iff `a.cmp(b) == Ordering::Equal`), using iterative
    /// traversal with `Arc::ptr_eq` short-circuiting.
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Data {}

impl Ord for Data {
    /// Deterministic, iterative, `Arc::ptr_eq`-short-circuiting total ordering
    /// across all KikkoScript [`Data`] values.
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_bounded(other, None)
            .expect("unbounded cmp cannot exceed limit")
    }
}

impl PartialOrd for Data {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Display for Data {
    /// Iteratively formats KikkoScript [`Data`] without native stack recursion.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        self.write_iterative(f, None).map_err(|_| core::fmt::Error)
    }
}

impl Debug for Data {
    /// Displays KikkoScript Data following Rust conventions with both a depth
    /// cap and a cumulative node budget so shared DAGs cannot trigger OOM.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        fn fmt_depth(
            val: &Data,
            f: &mut Formatter<'_>,
            depth: usize,
            budget: &mut usize,
        ) -> Result {
            if depth > 64 || *budget == 0 {
                return write!(f, "...");
            }
            *budget -= 1;
            match val {
                Data::Float(n) => write!(f, "Float({:?})", n),
                Data::Integer(n) => write!(f, "Integer({:?})", n),
                Data::Rat(r) => write!(f, "Rat({})", r),
                Data::Boolean(b) => write!(f, "Boolean({:?})", b),
                Data::String(s) => write!(f, "String({:?})", s.as_str()),
                Data::Keyword(k) => write!(f, "Keyword(:{})", k.as_str()),
                Data::Bytes(b) => write!(f, "Bytes({:?})", b),
                Data::FloatArray(vals) => write!(f, "FloatArray({:?})", vals),
                Data::Regex(rx) => write!(f, "Regex({})", rx),
                Data::Lambda(_) => write!(f, "Function(...)"),
                Data::Closure(_c) => write!(f, "Closure(...)"),
                Data::Builtin(b) => write!(f, "Builtin({:?})", b),
                Data::PartialBuiltin(pb) => {
                    write!(f, "PartialBuiltin({:?}, [", pb.0.builtin)?;
                    for (i, item) in pb.0.args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::Effect(eff) => write!(f, "Effect({}, {:?})", eff.0 .0, eff.1),
                Data::Continuation(_) => write!(f, "Continuation(...)"),
                Data::RestartInvoker(_) => write!(f, "RestartInvoker(...)"),
                Data::RestartChecker(r) => write!(f, "RestartChecker({:?})", r),
                Data::Decliner(_) => write!(f, "Decliner(...)"),
                Data::Kind(n) => write!(f, "Kind({:?})", n.as_str()),
                Data::Label(lbl) => {
                    write!(f, "Label({:?}, ", lbl.0)?;
                    fmt_depth(&lbl.1, f, depth + 1, budget)?;
                    write!(f, ")")
                }
                Data::Unit => write!(f, "Unit"),
                Data::Tuple(t) => {
                    write!(f, "Tuple([")?;
                    for (i, item) in t.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::List(items) => {
                    write!(f, "List([")?;
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "])")
                }
                Data::Record(fields) => {
                    write!(f, "Record({{")?;
                    for (i, (k, v)) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        write!(f, "{:?}: ", k)?;
                        fmt_depth(v, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                Data::Map(entries) => {
                    write!(f, "Map({{")?;
                    for (i, (k, v)) in entries.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(k, f, depth + 1, budget)?;
                        write!(f, ": ")?;
                        fmt_depth(v, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                Data::Set(items) => {
                    write!(f, "Set({{")?;
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        if *budget == 0 {
                            write!(f, "...")?;
                            break;
                        }
                        fmt_depth(item, f, depth + 1, budget)?;
                    }
                    write!(f, "}})")
                }
                Data::UserData(u) => write!(f, "{:?}", u),
                Data::HostFn(hf) => write!(f, "{:?}", hf),
            }
        }
        let mut budget = 4096usize;
        fmt_depth(self, f, 0, &mut budget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_data_and_small_record_promotion() {
        assert!(core::mem::size_of::<Data>() <= 24);

        let mut rec = RecordData::from_pairs(vec![
            ("b".into(), Data::Integer(2)),
            ("a".into(), Data::Integer(1)),
        ]);
        assert!(matches!(rec, RecordData::Small(_)));
        assert_eq!(rec.get("a"), Some(&Data::Integer(1)));
        assert_eq!(rec.get("b"), Some(&Data::Integer(2)));

        // Growing past SMALL_RECORD_LIMIT promotes cleanly to Large while
        // preserving exact structural equality and sorted iteration order.
        let mut expected = BTreeMap::new();
        expected.insert("a".into(), Data::Integer(1));
        expected.insert("b".into(), Data::Integer(2));
        for i in 0..10 {
            let k = format!("k{:02}", i);
            rec.insert(k.clone(), Data::Integer(i));
            expected.insert(k, Data::Integer(i));
        }
        assert!(matches!(rec, RecordData::Large(_)));
        assert_eq!(rec.len(), 12);
        let keys: Vec<String> = rec.keys().cloned().collect();
        let expected_keys: Vec<String> = expected.keys().cloned().collect();
        assert_eq!(keys, expected_keys);
        assert_eq!(rec, RecordData::Large(expected));
    }

    #[test]
    fn iterative_drop_eq_ord_and_dag_short_circuit() {
        // 1. 40-level shared DAG compares in O(1) via Arc::ptr_eq (no 2^40 hang)
        let mut dag = Data::Integer(1);
        for _ in 0..45 {
            dag = Data::tuple(vec![dag.clone(), dag]);
        }
        assert_eq!(dag, dag.clone());
        assert_eq!(dag.cmp(&dag.clone()), Ordering::Equal);
        // Bounded formatter halts cleanly well before 2^45 expansion.
        assert!(dag.format_bounded(1024).is_err());
        let preview = dag.format_preview(128);
        assert!(preview.len() <= 131 && preview.ends_with("..."));

        // 2. 40,000-deep nested Label + List drops & compares without stack overflow.
        let mut deep_a = Data::Integer(7);
        let mut deep_b = Data::Integer(7);
        for _ in 0..20_000 {
            deep_a = Data::label("Wrap", Data::list(vec![deep_a]));
            deep_b = Data::label("Wrap", Data::list(vec![deep_b]));
        }
        assert_eq!(deep_a, deep_b);
        drop(deep_a);
        drop(deep_b);

        // 3. NaN & Closure Eq/Ord mathematical consistency
        let nan_a = Data::Float(f64::NAN);
        let nan_b = Data::Float(f64::NAN);
        assert_eq!(nan_a, nan_b);
        assert_eq!(nan_a.cmp(&nan_b), Ordering::Equal);
    }
}
