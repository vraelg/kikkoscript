//! Single declarative registry for all built-in Vaporized VM primitives.
//!
//! Every built-in primitive's enum variant, canonical kebab-case name, curried
//! arity, and visibility tier is declared once in [`define_builtins!`], keeping
//! compiler resolution, `.kkb` bytecode serialization, VM dispatch, and LSP
//! completions strictly synchronized.

/// Visibility tier of a built-in VM primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinVisibility {
    /// Ordinary public built-in primitive callable from user KikkoScript code
    /// and surfaced in `kk lsp` / `inspect` completions.
    Public,
    /// Compiler-accessible internal helper resolved by name during lowering
    /// (such as `__map-get-in` / `__map-assoc-in`), omitted from public LSP
    /// completion lists.
    CompilerInternal,
    /// Compiler-lowered internal primitive accepted during `.kkb` bytecode
    /// decoding (`__smart-match`), not directly resolvable by source identifier.
    BytecodeInternal,
    /// Runtime-only VM helper constructed inside capability records (`restart` /
    /// `try-restart`), never resolvable by name or bytecode string.
    VmInternal,
}

/// Static metadata entry for a built-in primitive in [`Builtin::ALL`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinSpec {
    pub builtin: Builtin,
    pub name: &'static str,
    pub arity: usize,
    pub visibility: BuiltinVisibility,
}

macro_rules! define_builtins {
    (
        $(
            $(#[$meta:meta])*
            $variant:ident => ($name:literal, $arity:literal, $vis:ident)
        ),* $(,)?
    ) => {
        /// Built-in Vaporized pure VM primitives (first-class callable values).
        #[non_exhaustive]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Builtin {
            $(
                $(#[$meta])*
                $variant,
            )*
        }

        impl Builtin {
            /// Exhaustive table of every built-in primitive and its metadata.
            pub const ALL: &'static [BuiltinSpec] = &[
                $(
                    BuiltinSpec {
                        builtin: Builtin::$variant,
                        name: $name,
                        arity: $arity,
                        visibility: BuiltinVisibility::$vis,
                    },
                )*
            ];

            /// Resolves a KikkoScript kebab-case primitive name to its [`Builtin`] ID.
            pub fn from_name(name: &str) -> Option<Builtin> {
                match name {
                    $(
                        $name if matches!(
                            BuiltinVisibility::$vis,
                            BuiltinVisibility::Public | BuiltinVisibility::CompilerInternal
                        ) => Some(Builtin::$variant),
                    )*
                    _ => None,
                }
            }

            /// Resolves both public and compiler-lowered internal VM primitive names
            /// during `.kkb` bytecode decoding (including `__smart-match` and
            /// `__prim-to-string`, which appear inside self-contained prelude-bundled
            /// `.kkb` artifacts; `CompilerInternal` is a source-level scoping guard in
            /// `hoist.rs`, and all internal formatters remain strictly memory-bounded).
            pub fn from_bytecode_name(name: &str) -> Option<Builtin> {
                match name {
                    // Backward-compatibility alias for older `.kkb` v2 artifacts
                    // compiled before `bytes-from-hex` became strict by default.
                    "bytes-from-hex-strict" => Some(Builtin::BytesFromHex),
                    $(
                        $name if matches!(
                            BuiltinVisibility::$vis,
                            BuiltinVisibility::Public
                                | BuiltinVisibility::CompilerInternal
                                | BuiltinVisibility::BytecodeInternal
                        ) => Some(Builtin::$variant),
                    )*
                    _ => None,
                }
            }

            /// Canonical kebab-case KikkoScript name of this built-in primitive.
            #[inline]
            pub const fn name(self) -> &'static str {
                match self {
                    $(Builtin::$variant => $name,)*
                }
            }

            /// Number of curried arguments expected by this [`Builtin`].
            #[inline]
            pub const fn arity(self) -> usize {
                match self {
                    $(Builtin::$variant => $arity,)*
                }
            }

            /// Visibility tier of this [`Builtin`].
            #[inline]
            pub const fn visibility(self) -> BuiltinVisibility {
                match self {
                    $(Builtin::$variant => BuiltinVisibility::$vis,)*
                }
            }

            /// Iterates over every user-facing public built-in primitive.
            pub fn public_specs() -> impl Iterator<Item = &'static BuiltinSpec> {
                Self::ALL
                    .iter()
                    .filter(|s| s.visibility == BuiltinVisibility::Public)
            }
        }
    };
}

define_builtins! {
    // Immutable Map primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    MapEmpty => ("map-empty", 1, Public),
    MapFrom => ("map-from", 1, Public),
    MapGet => ("map-get", 2, Public),
    MapGetIn => ("__map-get-in", 2, CompilerInternal),
    MapAssoc => ("map-assoc", 3, Public),
    MapAssocIn => ("__map-assoc-in", 3, CompilerInternal),
    MapDissoc => ("map-dissoc", 2, Public),
    MapMerge => ("map-merge", 2, Public),
    MapDeepMerge => ("__map-deep-merge", 2, CompilerInternal),
    MapHas => ("map-has", 2, Public),
    MapCount => ("map-count", 1, Public),
    MapKeys => ("map-keys", 1, Public),
    MapVals => ("map-vals", 1, Public),
    MapEntries => ("map-entries", 1, Public),
    // Immutable Set primitives (Copy-on-Write / Vaporized in-place via `Arc::make_mut`)
    SetEmpty => ("set-empty", 1, Public),
    SetFrom => ("set-from", 1, Public),
    SetConj => ("set-conj", 2, Public),
    SetDisj => ("set-disj", 2, Public),
    SetHas => ("set-has", 2, Public),
    SetCount => ("set-count", 1, Public),
    SetUnion => ("set-union", 2, Public),
    SetIntersect => ("set-intersect", 2, Public),
    SetDiff => ("set-diff", 2, Public),
    SetToList => ("set-to-list", 1, Public),
    // Pure UTF-8 String & formatting primitives
    StrLen => ("str-len", 1, Public),
    StrSplit => ("str-split", 2, Public),
    StrJoin => ("str-join", 2, Public),
    StrTrim => ("str-trim", 1, Public),
    StrContains => ("str-contains", 2, Public),
    StrStartsWith => ("str-starts-with", 2, Public),
    StrEndsWith => ("str-ends-with", 2, Public),
    StrCompare => ("str-compare", 2, Public),
    StrReplace => ("str-replace", 3, Public),
    StrUpper => ("str-upper", 1, Public),
    StrLower => ("str-lower", 1, Public),
    StrScalars => ("str-scalars", 1, Public),
    StrScalarLen => ("str-scalar-len", 1, Public),
    StrScalarSlice => ("str-scalar-slice", 3, Public),
    StrGraphemes => ("str-graphemes", 1, Public),
    StrSlice => ("str-slice", 3, Public),
    Inspect => ("inspect", 1, Public),
    PrimToString => ("__prim-to-string", 1, CompilerInternal),
    PrimEq => ("__prim-eq", 2, CompilerInternal),
    // Core math, numeric conversion & bitwise primitives
    Abs => ("abs", 1, Public),
    Min => ("min", 2, Public),
    Max => ("max", 2, Public),
    Clamp => ("clamp", 3, Public),
    Floor => ("floor", 1, Public),
    Ceil => ("ceil", 1, Public),
    Round => ("round", 1, Public),
    Sqrt => ("sqrt", 1, Public),
    Exp => ("exp", 1, Public),
    Ln => ("ln", 1, Public),
    Sin => ("sin", 1, Public),
    Cos => ("cos", 1, Public),
    Tan => ("tan", 1, Public),
    IntToFloat => ("int-to-float", 1, Public),
    FloatToInt => ("float-to-int", 1, Public),
    ParseInt => ("parse-int", 1, Public),
    ParseFloat => ("parse-float", 1, Public),
    ParseRat => ("parse-rat", 1, Public),
    BitAnd => ("bit-and", 2, Public),
    BitOr => ("bit-or", 2, Public),
    BitXor => ("bit-xor", 2, Public),
    BitNot => ("bit-not", 1, Public),
    BitShl => ("bit-shl", 2, Public),
    BitShr => ("bit-shr", 2, Public),
    // Record/Map interoperability
    RecordKeys => ("record-keys", 1, Public),
    RecordHas => ("record-has", 2, Public),
    RecordToMap => ("record-to-map", 1, Public),
    // Exact 128-bit rational helpers (`Rat`; decimal literals use `0.1`, constructor `rat n d`)
    RatNew => ("rat", 2, Public),
    RatFromInt => ("rat-from-int", 1, Public),
    RatNum => ("rat-num", 1, Public),
    RatDen => ("rat-den", 1, Public),
    RatToFloat => ("rat-to-float", 1, Public),
    // Immutable byte buffers (`Bytes`)
    BytesEmpty => ("bytes-empty", 1, Public),
    BytesFromList => ("bytes-from-list", 1, Public),
    BytesToList => ("bytes-to-list", 1, Public),
    BytesFromStr => ("bytes-from-str", 1, Public),
    BytesToStr => ("bytes-to-str", 1, Public),
    BytesLen => ("bytes-len", 1, Public),
    BytesGet => ("bytes-get", 2, Public),
    BytesSet => ("bytes-set", 3, Public),
    BytesPush => ("bytes-push", 2, Public),
    BytesSlice => ("bytes-slice", 3, Public),
    BytesXor => ("bytes-xor", 2, Public),
    BytesCtEq => ("bytes-ct-eq", 2, Public),
    BytesToHex => ("bytes-to-hex", 1, Public),
    BytesFromHex => ("bytes-from-hex", 1, Public),
    Base64Encode => ("base64-encode", 1, Public),
    Base64Decode => ("base64-decode", 1, Public),
    BytesReadU32Be => ("bytes-read-u32-be", 2, Public),
    BytesWriteU32Be => ("bytes-write-u32-be", 1, Public),
    BytesReadU64Be => ("bytes-read-u64-be", 2, Public),
    BytesWriteU64Be => ("bytes-write-u64-be", 1, Public),
    // Pure-Rust FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256 over raw `Bytes`
    Sha256Bytes => ("sha256-bytes", 1, Public),
    Sha256Hex => ("sha256-hex", 1, Public),
    HmacSha256 => ("hmac-sha256", 2, Public),
    // Dense contiguous f64 arrays (`F64Array`)
    F64Zeros => ("f64-zeros", 1, Public),
    F64FromList => ("f64-from-list", 1, Public),
    F64ToList => ("f64-to-list", 1, Public),
    F64Len => ("f64-len", 1, Public),
    F64Get => ("f64-get", 2, Public),
    F64Set => ("f64-set", 3, Public),
    F64Push => ("f64-push", 2, Public),
    F64Slice => ("f64-slice", 3, Public),
    F64Sum => ("f64-sum", 1, Public),
    F64Dot => ("f64-dot", 2, Public),
    F64Add => ("f64-add", 2, Public),
    F64Scale => ("f64-scale", 2, Public),
    // O(N) Vaporized list reversal and O(1) list length
    ListReverse => ("list-reverse", 1, Public),
    ListLen => ("list-len", 1, Public),
    // RFC 8259 native no_std JSON parser and serializer
    JsonParse => ("json-parse", 1, Public),
    JsonParseExact => ("json-parse-exact", 1, Public),
    JsonParseStrict => ("json-parse-strict", 1, Public),
    JsonParseExactStrict => ("json-parse-exact-strict", 1, Public),
    JsonStringify => ("json-stringify", 1, Public),
    JsonStringifyPretty => ("json-stringify-pretty", 1, Public),
    // Inert `.ii` native no_std parser, serializer, and comment-preserving formatter
    IIParse => ("ii-parse", 1, Public),
    IIStringify => ("ii-stringify", 1, Public),
    IIStringifyPretty => ("ii-stringify-pretty", 1, Public),
    IITryStringify => ("ii-try-stringify", 1, Public),
    IITryStringifyPretty => ("ii-try-stringify-pretty", 1, Public),
    IIFormat => ("ii-format", 1, Public),
    // Wrapping unsigned 64-bit (`u64`) arithmetic & bit rotation over `Int` bit patterns
    U64Add => ("u64-add", 2, Public),
    U64Sub => ("u64-sub", 2, Public),
    U64Mul => ("u64-mul", 2, Public),
    U64Div => ("u64-div", 2, Public),
    U64Rem => ("u64-rem", 2, Public),
    U64Lt => ("u64-lt", 2, Public),
    U64Le => ("u64-le", 2, Public),
    U64Shr => ("u64-shr", 2, Public),
    U64Rotl => ("u64-rotl", 2, Public),
    U64Rotr => ("u64-rotr", 2, Public),
    U64ToString => ("u64-to-string", 1, Public),
    // Raku-style regex & composable grammar builtins
    RegexCompile => ("regex-compile", 1, Public),
    RegexMatch => ("regex-match", 2, Public),
    RegexMatchAt => ("regex-match-at", 3, Public),
    RegexMatchFrom => ("regex-match-from", 3, Public),
    RegexFindAll => ("regex-find-all", 2, Public),
    RegexReplace => ("regex-replace", 3, Public),
    GrammarParse => ("grammar-parse", 3, Public),
    GrammarParseTree => ("grammar-parse-tree", 3, Public),
    GrammarParseResult => ("grammar-parse-result", 3, Public),
    GrammarParseSpans => ("grammar-parse-spans", 3, Public),
    GrammarParseOpts => ("grammar-parse-opts", 4, Public),
    GrammarParseSpansOpts => ("grammar-parse-spans-opts", 4, Public),
    GrammarTrace => ("grammar-trace", 3, Public),
    /// Internal flat-CST grammar reducer (`grammar start_rule reducers schema_plan input`).
    GrammarReduceFlat => ("__grammar-reduce-flat", 5, CompilerInternal),
    // O(1) UTF-8-boundary-safe byte-offset string slicing (pairs with `Span-Node`)
    StrByteSlice => ("str-byte-slice", 3, BytecodeInternal),
    /// Pure total UTF-8-boundary-safe byte-offset string slice (`Int -> Int -> String -> Option String`).
    StrByteSliceOpt => ("str-byte-slice-opt", 3, Public),
    // Complete UTF-8 / UAX #29 grapheme / UAX #11 display-width / Unicode helpers
    StrByteLen => ("str-byte-len", 1, Public),
    StrGraphemeAt => ("str-grapheme-at", 2, Public),
    StrDisplayWidth => ("str-display-width", 1, Public),
    StrIndexOf => ("str-index-of", 2, Public),
    StrTrimStart => ("str-trim-start", 1, Public),
    StrTrimEnd => ("str-trim-end", 1, Public),
    StrCodepoints => ("str-codepoints", 1, Public),
    StrFromCodepoints => ("str-from-codepoints", 1, Public),
    StrFoldCase => ("str-fold-case", 1, Public),
    StrNfc => ("str-nfc", 1, Public),
    StrNfd => ("str-nfd", 1, Public),
    StrNfkc => ("str-nfkc", 1, Public),
    StrNfkd => ("str-nfkd", 1, Public),
    StrIsNfc => ("str-is-nfc", 1, Public),
    StrCanonEq => ("str-canon-eq", 2, Public),
    StrCanonCmp => ("str-canon-cmp", 2, Public),
    StrRepeat => ("str-repeat", 2, Public),
    ParseIntRadix => ("parse-int-radix", 2, Public),
    /// Strict single-pass concatenation of a list of UTF-8 strings (`[String] -> String`).
    StrConcat => ("str-concat", 1, Public),
    /// Internal target for typed smartmatch (`lhs ~~ rhs`).
    SmartMatch => ("__smart-match", 1, BytecodeInternal),
    /// Internal target for Euclidean remainder operator (`lhs mod rhs`).
    ModEuclid => ("__mod-euclid", 1, BytecodeInternal),
    // Static Leijen Scoped Labels multi-mixin record merge (`{ ..a, ..b, k: v }`)
    RecordMerge => ("record-merge", 2, Public),
    // Runtime type predicates (enabling flow-sensitive occurrence typing)
    IsUnit => ("is-unit", 1, Public),
    IsInt => ("is-int", 1, Public),
    IsFloat => ("is-float", 1, Public),
    IsRat => ("is-rat", 1, Public),
    IsBool => ("is-bool", 1, Public),
    IsString => ("is-string", 1, Public),
    IsList => ("is-list", 1, Public),
    IsRecord => ("is-record", 1, Public),
    IsMap => ("is-map", 1, Public),
    IsSet => ("is-set", 1, Public),
    IsBytes => ("is-bytes", 1, Public),
    IsFloatArray => ("is-f64-array", 1, Public),
    IsRegex => ("is-regex", 1, Public),
    IsKeyword => ("is-keyword", 1, Public),
    /// Euclidean integer quotient (`div-euclid a b`, raising `:std/zero-div` on `b == 0`).
    DivEuclid => ("div-euclid", 2, Public),
    /// Euclidean integer remainder (`rem-euclid a b`, always in `0..|b|`, raising `:std/zero-div` on `b == 0`).
    RemEuclid => ("rem-euclid", 2, Public),
    /// Returns `true` if a `Float` is `NaN`.
    IsNan => ("is-nan", 1, Public),
    /// Returns `true` if a `Float` is `+Inf` or `-Inf`.
    IsInf => ("is-inf", 1, Public),
    /// Returns `true` if a `Float` is finite (neither `NaN` nor infinite).
    IsFinite => ("is-finite", 1, Public),
    /// O(1) indexed list lookup (`list-get index list -> Option a`, returning `None` out of bounds).
    ListGet => ("list-get", 2, Public),
    /// O(1) dual-ended list slice (`list-slice start end list -> List[a]`, clamped with retention compaction).
    ListSlice => ("list-slice", 3, Public),
    /// Functional-but-in-place indexed list update (`list-set index val list -> Option[List[a]]`, returning `None` out of bounds).
    ListSet => ("list-set", 3, Public),
    /// Returns the local name of a `:keyword` atom as a `String`
    /// (`keyword-name :host` -> `"host"`, `keyword-name :db/host` -> `"host"`).
    KeywordName => ("keyword-name", 1, Public),
    /// Returns the optional namespace prefix of a `:keyword` atom as `Option String`
    /// (`keyword-ns :db/host` -> `Some "db"`, `keyword-ns :host` -> `None`).
    KeywordNs => ("keyword-ns", 1, Public),
    /// Constructs a validated `:keyword` atom from an optional namespace and local name
    /// (`Option[String] -> String -> Result[Keyword, String]`).
    KeywordFrom => ("keyword-from", 2, Public),
    /// Qualifies a keyword under a bare or dotted keyword prefix
    /// (`Keyword -> Keyword -> Result[Keyword, String]`).
    KeywordQualify => ("keyword-qualify", 2, Public),
    /// Internal curried helper backing `err.restart :name payload` on
    /// handler capability records (pre-bound with invoker handle).
    InvokeRestart => ("restart", 3, VmInternal),
    /// Internal curried helper backing `err.try-restart :name payload fallback` on
    /// handler capability records (pre-bound with invoker + restart checker).
    TryRestart => ("try-restart", 5, VmInternal),
    /// Bounded tracing grammar parser (`opts grammar start-rule input`).
    GrammarTraceOpts => ("grammar-trace-opts", 4, Public),
    /// Internal bounded flat-CST grammar reducer (`opts grammar start-rule reducers schema-plan input`).
    GrammarReduceFlatOpts => ("__grammar-reduce-flat-opts", 6, CompilerInternal),
    /// Strict RFC 8259 JSON serializer (`Json -> Result[String, String]`) rejecting non-finite floats.
    JsonStringifyStrict => ("json-stringify-strict", 1, Public),
    /// Strict 2-space indented RFC 8259 JSON serializer (`Json -> Result[String, String]`) rejecting non-finite floats.
    JsonStringifyPrettyStrict => ("json-stringify-pretty-strict", 1, Public),
    /// Flat resynchronizing grammar token scanner (`grammar token-rule input -> Result[List[Scan-Span], Parse-Error]`).
    GrammarScanSpans => ("grammar-scan-spans", 3, Public),
    /// Bounded flat resynchronizing grammar token scanner (`opts grammar token-rule input -> Result[List[Scan-Span], Parse-Error]`).
    GrammarScanSpansOpts => ("grammar-scan-spans-opts", 4, Public),
    /// First UTF-8 byte offset of `needle` inside `hay` (`String -> String -> Option[Int]`).
    StrByteIndexOf => ("str-byte-index-of", 2, Public),
    /// First UTF-8 byte offset of `needle` inside `hay` starting at byte `offset` (`String -> Int -> String -> Option[Int]`).
    StrByteIndexOfFrom => ("str-byte-index-of-from", 3, Public),
    /// Last UAX #29 grapheme-aligned index of `needle` inside `hay` (`String -> String -> Option[Int]`).
    StrLastIndexOf => ("str-last-index-of", 2, Public),
    /// Strips leading `prefix` from a string, returning the original string unchanged when absent (`String -> String -> String`).
    StrStripPrefix => ("str-strip-prefix", 2, Public),
    /// Strips trailing `suffix` from a string, returning the original string unchanged when absent (`String -> String -> String`).
    StrStripSuffix => ("str-strip-suffix", 2, Public),
    /// Splits a string on the first occurrence of `delim` (`String -> String -> Option[(String, String)]`).
    StrSplitOnce => ("str-split-once", 2, Public),
    /// Splits a string on the last occurrence of `delim` (`String -> String -> Option[(String, String)]`).
    StrRsplitOnce => ("str-rsplit-once", 2, Public),
    // Zeroize-on-drop `Secret-Bytes` primitives
    /// Wraps immutable `Bytes` into a zeroize-on-drop `Secret-Bytes` (`Bytes -> Secret-Bytes`).
    SecretFromBytes => ("secret-from-bytes", 1, Public),
    /// Encodes a UTF-8 `String` into a zeroize-on-drop `Secret-Bytes` (`String -> Secret-Bytes`).
    SecretFromStr => ("secret-from-str", 1, Public),
    /// Explicitly copies `Secret-Bytes` into plain `Bytes` (`Secret-Bytes -> Bytes`).
    SecretExpose => ("secret-expose", 1, Public),
    /// Returns the byte length of `Secret-Bytes` (`Secret-Bytes -> Int`).
    SecretLen => ("secret-len", 1, Public),
    /// Constant-time equality over two `Secret-Bytes` buffers (`Secret-Bytes -> Secret-Bytes -> Bool`).
    SecretCtEq => ("secret-ct-eq", 2, Public),
    /// Runtime type predicate for `Secret-Bytes` (`a -> Bool`).
    IsSecretBytes => ("is-secret-bytes", 1, Public),
    // Compiler-lowered lexical opaque sealing helpers (never callable from user source)
    /// Allocates a fresh runtime opaque module-instance scope ID (`Unit -> Int`).
    OpaqueScopeNew => ("__opaque-scope-new", 1, CompilerInternal),
    /// Stamps a newly constructed nominal record with opaque provenance (`String -> Int -> a -> a`).
    SealOpaqueRecord => ("__seal-opaque-record", 3, CompilerInternal),
    /// Stamps a newly constructed nominal ADT label with opaque provenance (`String -> Int -> a -> a`).
    SealOpaqueLabel => ("__seal-opaque-label", 3, CompilerInternal),
    /// Scoped `inspect` revealing opaque values whose scope ID is active (`List[Int] -> a -> String`).
    InspectScoped => ("__inspect-scoped", 2, CompilerInternal),
    // Complete symmetric little-endian and big-endian `Bytes` integer & IEEE 754 codecs
    /// Reads big-endian unsigned 16-bit integer at byte `offset` (`Int -> Bytes -> Option[Int]`).
    BytesReadU16Be => ("bytes-read-u16-be", 2, Public),
    /// Encodes `0..=65535` as 2 big-endian bytes (`Int -> Bytes / <Condition>`).
    BytesWriteU16Be => ("bytes-write-u16-be", 1, Public),
    /// Reads little-endian unsigned 16-bit integer at byte `offset` (`Int -> Bytes -> Option[Int]`).
    BytesReadU16Le => ("bytes-read-u16-le", 2, Public),
    /// Encodes `0..=65535` as 2 little-endian bytes (`Int -> Bytes / <Condition>`).
    BytesWriteU16Le => ("bytes-write-u16-le", 1, Public),
    /// Reads little-endian unsigned 32-bit integer at byte `offset` (`Int -> Bytes -> Option[Int]`).
    BytesReadU32Le => ("bytes-read-u32-le", 2, Public),
    /// Encodes `0..=4294967295` as 4 little-endian bytes (`Int -> Bytes / <Condition>`).
    BytesWriteU32Le => ("bytes-write-u32-le", 1, Public),
    /// Reads little-endian 64-bit integer bits at byte `offset` (`Int -> Bytes -> Option[Int]`).
    BytesReadU64Le => ("bytes-read-u64-le", 2, Public),
    /// Encodes 64-bit integer bit pattern as 8 little-endian bytes (`Int -> Bytes`).
    BytesWriteU64Le => ("bytes-write-u64-le", 1, Public),
    /// Reads big-endian IEEE 754 binary32 float at byte `offset` (`Int -> Bytes -> Option[Float]`).
    BytesReadF32Be => ("bytes-read-f32-be", 2, Public),
    /// Encodes a `Float` as 4 big-endian IEEE 754 binary32 bytes (`Float -> Bytes`).
    BytesWriteF32Be => ("bytes-write-f32-be", 1, Public),
    /// Reads little-endian IEEE 754 binary32 float at byte `offset` (`Int -> Bytes -> Option[Float]`).
    BytesReadF32Le => ("bytes-read-f32-le", 2, Public),
    /// Encodes a `Float` as 4 little-endian IEEE 754 binary32 bytes (`Float -> Bytes`).
    BytesWriteF32Le => ("bytes-write-f32-le", 1, Public),
    /// Reads big-endian IEEE 754 binary64 float at byte `offset` (`Int -> Bytes -> Option[Float]`).
    BytesReadF64Be => ("bytes-read-f64-be", 2, Public),
    /// Encodes a `Float` as 8 big-endian IEEE 754 binary64 bytes (`Float -> Bytes`).
    BytesWriteF64Be => ("bytes-write-f64-be", 1, Public),
    /// Reads little-endian IEEE 754 binary64 float at byte `offset` (`Int -> Bytes -> Option[Float]`).
    BytesReadF64Le => ("bytes-read-f64-le", 2, Public),
    /// Encodes a `Float` as 8 little-endian IEEE 754 binary64 bytes (`Float -> Bytes`).
    BytesWriteF64Le => ("bytes-write-f64-le", 1, Public),
    // Budget-metered raw byte-slice search primitives
    /// First byte offset of `needle` inside `hay` (`Bytes -> Bytes -> Option[Int]`).
    BytesIndexOf => ("bytes-index-of", 2, Public),
    /// First byte offset of `needle` inside `hay` at or after `from` (`Bytes -> Int -> Bytes -> Option[Int]`).
    BytesIndexOfFrom => ("bytes-index-of-from", 3, Public),
    /// Last byte offset of `needle` inside `hay` (`Bytes -> Bytes -> Option[Int]`).
    BytesLastIndexOf => ("bytes-last-index-of", 2, Public),
    /// Last byte offset of `needle` inside `hay` starting at or before `from` (`Bytes -> Int -> Bytes -> Option[Int]`).
    BytesLastIndexOfFrom => ("bytes-last-index-of-from", 3, Public),
    /// First byte offset of single byte `b` (`0..=255`) inside `hay` (`Int -> Bytes -> Option[Int]`); returns `None` outside `0..=255`.
    BytesIndexOfByte => ("bytes-index-of-byte", 2, Public),
    /// Last byte offset of single byte `b` (`0..=255`) inside `hay` (`Int -> Bytes -> Option[Int]`); returns `None` outside `0..=255`.
    BytesLastIndexOfByte => ("bytes-last-index-of-byte", 2, Public),
    // Remaining symmetric `str-*index-of*` primitives (completing the 8-function matrix)
    /// First UAX #29 grapheme-aligned index of `needle` inside `hay` at or after `from` (`String -> Int -> String -> Option[Int]`).
    StrIndexOfFrom => ("str-index-of-from", 3, Public),
    /// Last UAX #29 grapheme-aligned index of `needle` inside `hay` starting at or before `from` (`String -> Int -> String -> Option[Int]`).
    StrLastIndexOfFrom => ("str-last-index-of-from", 3, Public),
    /// Last UTF-8 byte offset of `needle` inside `hay` (`String -> String -> Option[Int]`).
    StrByteLastIndexOf => ("str-byte-last-index-of", 2, Public),
    /// Last UTF-8 byte offset of `needle` inside `hay` starting at or before UTF-8 byte `offset` (`String -> Int -> String -> Option[Int]`).
    StrByteLastIndexOfFrom => ("str-byte-last-index-of-from", 3, Public),
    // Pure zero-dependency cryptographic primitives (SHA-512, HMAC-SHA512, BLAKE2b, BLAKE3, Ed25519)
    /// FIPS 180-4 SHA-512 digest (`Bytes -> Bytes`, 64 bytes).
    Sha512Bytes => ("sha512-bytes", 1, Public),
    /// FIPS 180-4 SHA-512 lowercase hex digest (`Bytes -> String`, 128 hex chars).
    Sha512Hex => ("sha512-hex", 1, Public),
    /// RFC 2104 HMAC-SHA512 (`Bytes -> Bytes -> Bytes`, key -> data -> 64-byte MAC).
    HmacSha512 => ("hmac-sha512", 2, Public),
    /// RFC 7693 unkeyed BLAKE2b (`Int -> Bytes -> Result[Bytes, String]`, out-len in 1..=64).
    Blake2bBytes => ("blake2b-bytes", 2, Public),
    /// RFC 7693 unkeyed BLAKE2b lowercase hex (`Int -> Bytes -> Result[String, String]`, out-len in 1..=64).
    Blake2bHex => ("blake2b-hex", 2, Public),
    /// RFC 7693 keyed BLAKE2b (`Int -> Bytes -> Bytes -> Result[Bytes, String]`, out-len in 1..=64, key in 0..=64).
    Blake2bKeyed => ("blake2b-keyed", 3, Public),
    /// Official BLAKE3 32-byte digest (`Bytes -> Bytes`).
    Blake3Bytes => ("blake3-bytes", 1, Public),
    /// Official BLAKE3 64-char lowercase hex digest (`Bytes -> String`).
    Blake3Hex => ("blake3-hex", 1, Public),
    /// Official BLAKE3 keyed 32-byte MAC (`Bytes -> Bytes -> Result[Bytes, String]`, requires 32-byte key).
    Blake3Keyed => ("blake3-keyed", 2, Public),
    /// Official BLAKE3 key derivation (`String -> Bytes -> Bytes`, context -> key-material -> 32-byte derived key).
    Blake3DeriveKey => ("blake3-derive-key", 2, Public),
    /// Strict RFC 8032 Ed25519 signature verification (`Bytes -> Bytes -> Bytes -> Bool`, pubkey-32 -> sig-64 -> msg -> Bool).
    Ed25519Verify => ("ed25519-verify", 3, Public),
    // Zeroize-on-drop `Secret-Bytes` keyed MAC and KDF primitives
    /// RFC 2104 HMAC-SHA256 with a zeroize-on-drop `Secret-Bytes` key (`Secret-Bytes -> Bytes -> Bytes`).
    HmacSha256Secret => ("hmac-sha256-secret", 2, Public),
    /// RFC 2104 HMAC-SHA512 with a zeroize-on-drop `Secret-Bytes` key (`Secret-Bytes -> Bytes -> Bytes`).
    HmacSha512Secret => ("hmac-sha512-secret", 2, Public),
    /// RFC 7693 keyed BLAKE2b with a zeroize-on-drop `Secret-Bytes` key (`Int -> Secret-Bytes -> Bytes -> Result[Bytes, String]`).
    Blake2bKeyedSecret => ("blake2b-keyed-secret", 3, Public),
    /// Official BLAKE3 keyed 32-byte MAC with a zeroize-on-drop `Secret-Bytes` key (`Secret-Bytes -> Bytes -> Result[Bytes, String]`).
    Blake3KeyedSecret => ("blake3-keyed-secret", 2, Public),
    /// Official BLAKE3 key derivation from zeroize-on-drop `Secret-Bytes` (`String -> Secret-Bytes -> Result[Secret-Bytes, String]`).
    Blake3DeriveKeySecret => ("blake3-derive-key-secret", 2, Public),
}

#[cfg(test)]
mod tests {
    use super::{Builtin, BuiltinVisibility};

    #[test]
    fn grammar_reduce_flat_builtin_metadata_and_lookup() {
        assert_eq!(Builtin::GrammarReduceFlat.name(), "__grammar-reduce-flat");
        assert_eq!(Builtin::GrammarReduceFlat.arity(), 5);
        assert_eq!(
            Builtin::GrammarReduceFlat.visibility(),
            BuiltinVisibility::CompilerInternal
        );
        assert_eq!(
            Builtin::from_name("__grammar-reduce-flat"),
            Some(Builtin::GrammarReduceFlat)
        );
        assert_eq!(
            Builtin::from_bytecode_name("__grammar-reduce-flat"),
            Some(Builtin::GrammarReduceFlat)
        );

        assert_eq!(
            Builtin::GrammarReduceFlatOpts.name(),
            "__grammar-reduce-flat-opts"
        );
        assert_eq!(Builtin::GrammarReduceFlatOpts.arity(), 6);
        assert_eq!(
            Builtin::GrammarReduceFlatOpts.visibility(),
            BuiltinVisibility::CompilerInternal
        );
        assert_eq!(
            Builtin::from_name("__grammar-reduce-flat-opts"),
            Some(Builtin::GrammarReduceFlatOpts)
        );
        assert_eq!(
            Builtin::from_bytecode_name("__grammar-reduce-flat-opts"),
            Some(Builtin::GrammarReduceFlatOpts)
        );

        assert_eq!(Builtin::GrammarTraceOpts.name(), "grammar-trace-opts");
        assert_eq!(Builtin::GrammarTraceOpts.arity(), 4);
        assert_eq!(
            Builtin::GrammarTraceOpts.visibility(),
            BuiltinVisibility::Public
        );
        assert_eq!(
            Builtin::from_name("grammar-trace-opts"),
            Some(Builtin::GrammarTraceOpts)
        );
        assert_eq!(
            Builtin::from_bytecode_name("grammar-trace-opts"),
            Some(Builtin::GrammarTraceOpts)
        );

        assert_eq!(
            Builtin::GrammarScanSpansOpts.name(),
            "grammar-scan-spans-opts"
        );
        assert_eq!(Builtin::GrammarScanSpansOpts.arity(), 4);
        assert_eq!(
            Builtin::GrammarScanSpansOpts.visibility(),
            BuiltinVisibility::Public
        );
        assert_eq!(
            Builtin::from_name("grammar-scan-spans-opts"),
            Some(Builtin::GrammarScanSpansOpts)
        );
        assert_eq!(
            Builtin::from_bytecode_name("grammar-scan-spans-opts"),
            Some(Builtin::GrammarScanSpansOpts)
        );
    }

    #[test]
    fn retired_bytes_from_hex_strict_decodes_in_bytecode_only() {
        assert_eq!(Builtin::from_name("bytes-from-hex-strict"), None);
        assert_eq!(
            Builtin::from_bytecode_name("bytes-from-hex-strict"),
            Some(Builtin::BytesFromHex)
        );
    }

    #[test]
    fn json_stringify_pretty_strict_builtin_metadata_and_lookup() {
        assert_eq!(
            Builtin::JsonStringifyPrettyStrict.name(),
            "json-stringify-pretty-strict"
        );
        assert_eq!(Builtin::JsonStringifyPrettyStrict.arity(), 1);
        assert_eq!(
            Builtin::JsonStringifyPrettyStrict.visibility(),
            BuiltinVisibility::Public
        );
        assert_eq!(
            Builtin::from_name("json-stringify-pretty-strict"),
            Some(Builtin::JsonStringifyPrettyStrict)
        );
        assert_eq!(
            Builtin::from_bytecode_name("json-stringify-pretty-strict"),
            Some(Builtin::JsonStringifyPrettyStrict)
        );
    }
}
