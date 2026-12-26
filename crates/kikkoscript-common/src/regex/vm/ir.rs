use alloc::{boxed::Box, collections::BTreeMap, format, string::String, vec::Vec};
use core::fmt::Write as _;

use super::ltm_dfa::LtmDfa;
use crate::{
    regex::{
        ast::{Anchor, BuiltinClass, CharAtom, CharSet, CompositeCharClass, QuantMode, RegexFlags},
        compiled::FirstSet,
        types::{DfaRejectReason, DfaSiteInspectKind, RuleId},
        unicode::FoldedChars,
    },
    unicode::norm::canon_decomp_1,
};

/// Compact 32-bit bytecode program counter (32-bit target portable).
pub type Pc = u32;

/// Packed flag bits on `Op::CallRule` / `Op::CallBuiltinSubrule`.
pub const CALL_FLAG_SILENT: u8 = 1 << 0;
pub const CALL_FLAG_ZERO_WIDTH: u8 = 1 << 1;
pub const CALL_FLAG_NEGATED: u8 = 1 << 2;

/// High-bit marker set on `name_id` in `Op::NamedCapBegin`, `Op::NamedCapEnd`,
/// and `VmScratch::cap_trail` when a bare built-in class (`<digit>`, `<ident>`,
/// ...) is bracketed solely to satisfy a `$<builtin>` named backreference.
/// Entries bearing this bit satisfy `Op::NamedBackref` lookups while remaining
/// invisible in user-facing `RegexMatch.captures`, `FlatCst.caps`, `SpanNode`,
/// `TraceEvent.captures`, and `FlatCstNode.alias_id`.
pub const IMPLICIT_BUILTIN_CAP_BIT: u32 = 1u32 << 31;

/// Returns `true` if `name_id` tags an implicit bare-builtin backreference capture.
#[inline]
pub const fn is_implicit_builtin_cap(name_id: u32) -> bool {
    (name_id & IMPLICIT_BUILTIN_CAP_BIT) != 0
}

/// Strips [`IMPLICIT_BUILTIN_CAP_BIT`] to recover the interned string pool ID.
#[inline]
pub const fn cap_name_id(name_id: u32) -> u32 {
    name_id & !IMPLICIT_BUILTIN_CAP_BIT
}

/// Returns a 128-bit mask with bits `lo..=hi` set (requires `lo <= hi <= 127`).
#[inline]
pub const fn bit_range_u128(lo: u8, hi: u8) -> u128 {
    (u128::MAX >> (127 - hi)) & (u128::MAX << lo)
}

/// Spreads ASCII letter bits across both uppercase (`'A'..='Z'`) and lowercase (`'a'..='z'`).
#[inline]
pub const fn fold_ascii_case_mask(m: u128) -> u128 {
    const UPPER: u128 = bit_range_u128(b'A', b'Z');
    const LOWER: u128 = bit_range_u128(b'a', b'z');
    m | ((m & UPPER) << 32) | ((m & LOWER) >> 32)
}

const fn build_builtin_ascii_masks() -> [u128; 17] {
    let (upper, lower, digit) = (bit_range_u128(b'A', b'Z'), bit_range_u128(b'a', b'z'), bit_range_u128(b'0', b'9'));
    let (alpha, hspace) = (upper | lower, (1u128 << b' ') | (1u128 << b'\t'));
    let (alnum, vspace) = (alpha | digit, (1u128 << b'\n') | (1u128 << b'\r') | (1u128 << 0x0B) | (1u128 << 0x0C));
    let mut t = [0u128; 17];
    t[BuiltinClass::Alpha as usize] = alpha;
    t[BuiltinClass::Digit as usize] = digit;
    t[BuiltinClass::Alnum as usize] = alnum;
    t[BuiltinClass::XDigit as usize] = digit | bit_range_u128(b'A', b'F') | bit_range_u128(b'a', b'f');
    t[BuiltinClass::Space as usize] = hspace | vspace;
    t[BuiltinClass::HSpace as usize] = hspace;
    t[BuiltinClass::VSpace as usize] = vspace;
    t[BuiltinClass::Blank as usize] = hspace;
    t[BuiltinClass::Upper as usize] = upper;
    t[BuiltinClass::Lower as usize] = lower;
    t[BuiltinClass::Word as usize] = alnum | (1u128 << b'_');
    t[BuiltinClass::Print as usize] = bit_range_u128(0x20, 0x7E);
    t[BuiltinClass::Graph as usize] = bit_range_u128(0x21, 0x7E);
    t[BuiltinClass::Punct as usize] = bit_range_u128(0x21, 0x2F) | bit_range_u128(0x3A, 0x40) | bit_range_u128(0x5B, 0x60) | bit_range_u128(0x7B, 0x7E);
    t[BuiltinClass::Cntrl as usize] = bit_range_u128(0x00, 0x1F) | (1u128 << 0x7F);
    t
}

/// Precomputed 128-bit ASCII bitmasks for all 17 [`BuiltinClass`] variants (case-sensitive).
pub const BUILTIN_ASCII_MASK: [u128; 17] = build_builtin_ascii_masks();

/// Returns the 128-bit ASCII membership mask for `cls`, honoring `:i` on `Upper`/`Lower`.
#[inline]
pub const fn builtin_ascii_mask(cls: BuiltinClass, ignore_case: bool) -> u128 {
    let eff = if ignore_case && matches!(cls, BuiltinClass::Upper | BuiltinClass::Lower) { BuiltinClass::Alpha } else { cls };
    BUILTIN_ASCII_MASK[eff as usize]
}

/// Computes `(cs_ascii, ci_ascii, cs_uni, ci_uni)` 128-bit ASCII bitmasks in a single pass.
pub fn compute_charset_ascii_masks(set: &CharSet) -> (u128, u128, u128, u128) {
    let (mut raw_ascii, mut raw_uni, mut raw_ci_uni) = (0u128, 0u128, 0u128);
    for &c in &set.chars {
        if c.is_ascii() {
            let bit = 1u128 << (c as u8);
            raw_ascii |= bit;
            raw_uni |= bit;
        } else {
            let c_nfc = canon_decomp_1(c).unwrap_or(c);
            if c_nfc.is_ascii() {
                raw_uni |= 1u128 << (c_nfc as u8);
            } else if let Some(f) = FoldedChars::of(c_nfc).as_single() {
                if f.is_ascii() { raw_ci_uni |= 1u128 << (f as u8); }
            }
        }
    }
    for &(lo, hi) in &set.ranges {
        if lo <= hi && (lo as u32) < 128 {
            raw_ascii |= bit_range_u128(lo as u8, (hi as u32).min(127) as u8);
        }
        let (lo_nfc, hi_nfc) = (canon_decomp_1(lo).unwrap_or(lo), canon_decomp_1(hi).unwrap_or(hi));
        if lo_nfc <= hi_nfc && (lo_nfc as u32) < 128 {
            raw_uni |= bit_range_u128(lo_nfc as u8, (hi_nfc as u32).min(127) as u8);
        }
    }
    let (ci_ascii, ci_uni) = (fold_ascii_case_mask(raw_ascii), fold_ascii_case_mask(raw_uni | raw_ci_uni));
    if set.negated { (!raw_ascii, !ci_ascii, !raw_uni, !ci_uni) } else { (raw_ascii, ci_ascii, raw_uni, ci_uni) }
}

/// Computes `(cs_ascii, ci_ascii, cs_uni, ci_uni)` 128-bit ASCII bitmasks for a composite class.
pub fn compute_composite_ascii_masks(class: &CompositeCharClass) -> (u128, u128, u128, u128) {
    let (mut cs_a, mut ci_a, mut cs_u, mut ci_u) = (0u128, 0u128, 0u128, 0u128);
    for (is_add, atom) in &class.terms {
        let (ma, mia, mu, miu) = match atom {
            CharAtom::Builtin(cls) => {
                let (cs, ci) = (builtin_ascii_mask(*cls, false), builtin_ascii_mask(*cls, true));
                (cs, ci, cs, ci)
            }
            CharAtom::Set(set) => compute_charset_ascii_masks(set),
        };
        if *is_add { cs_a |= ma; ci_a |= mia; cs_u |= mu; ci_u |= miu; }
        else { cs_a &= !ma; ci_a &= !mia; cs_u &= !mu; ci_u &= !miu; }
    }
    if class.negated { (!cs_a, !ci_a, !cs_u, !ci_u) } else { (cs_a, ci_a, cs_u, ci_u) }
}

/// Pure single-unit atomic body eligible for fused zero-frame repetition loops.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepeatAtom {
    LitAsciiByte(u8), AnyChar, NotNewline,
    CharBuiltin(BuiltinClass), NegBuiltin(BuiltinClass),
    Class(u32), CompositeClass(u32),
}

impl RepeatAtom {
    #[inline]
    pub const fn to_op(self) -> Op {
        match self {
            RepeatAtom::LitAsciiByte(b) => Op::LitAsciiByte(b),
            RepeatAtom::AnyChar => Op::AnyChar,
            RepeatAtom::NotNewline => Op::NotNewline,
            RepeatAtom::CharBuiltin(c) => Op::CharBuiltin(c),
            RepeatAtom::NegBuiltin(c) => Op::NegBuiltin(c),
            RepeatAtom::Class(id) => Op::Class(id),
            RepeatAtom::CompositeClass(id) => Op::CompositeClass(id),
        }
    }

    #[inline]
    pub fn ascii_mask(self, module: &BytecodeModule, flags: RegexFlags) -> u128 {
        match self {
            RepeatAtom::LitAsciiByte(b) => if flags.ignore_case {
                (1u128 << b.to_ascii_lowercase()) | (1u128 << b.to_ascii_uppercase())
            } else {
                1u128 << b
            },
            RepeatAtom::AnyChar => u128::MAX,
            RepeatAtom::NotNewline => !BUILTIN_ASCII_MASK[BuiltinClass::VSpace as usize],
            RepeatAtom::CharBuiltin(c) => builtin_ascii_mask(c, flags.ignore_case),
            RepeatAtom::NegBuiltin(c) => !builtin_ascii_mask(c, flags.ignore_case),
            RepeatAtom::Class(id) => module.char_sets[id as usize].masks.for_flags(flags),
            RepeatAtom::CompositeClass(id) => module.composite_classes[id as usize].masks.for_flags(flags),
        }
    }
}

/// Flat, `Copy`, compact bytecode instruction set covering all 33 `RxNode` variants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Return, Lit(u32), LitAsciiByte(u8), AnyChar, LogicalNewline, NotNewline,
    Anchor(Anchor), CharBuiltin(BuiltinClass), NegBuiltin(BuiltinClass),
    BuiltinOrRule { class: BuiltinClass, override_rid: Option<RuleId> },
    SigSpace { ws_rid: Option<RuleId> },
    Class(u32), CompositeClass(u32), MatchParam(u16), Backref(u16), NamedBackref(u32),
    ParamEq { index: u16, rhs_is_param: bool, positive: bool, rhs: u32 },
    Commit, CommitRule, BareCommit, BareCommitRule, CaptureStart, CaptureEnd,
    PushFlags { flags: RegexFlags, end_pc: Pc }, PopFlags,
    PosCapBegin { slot: u16, end_pc: Pc }, PosCapEnd(u16),
    NamedCapBegin { name_id: u32, end_pc: Pc }, NamedCapEnd(u32),
    LtmGroupBegin { end_pc: Pc }, LtmGroupEnd,
    AltOrdered { table_id: u32, join: Pc }, AltLongest { table_id: u32, join: Pc },
    AltBranchEnd { join: Pc }, ProtoDispatch { join: Pc },
    ConjOrdered(u32), ConjLongest(u32), Goal(u32),
    RepeatRatchetAtom(u32), QuantRatchet(u32), QuantSimple(u32), QuantCompound(u32),
    Lookahead { positive: bool, has_named_br: bool, body_pc: Pc, join_pc: Pc }, Lookbehind(u32),
    CallRule { rid: RuleId, flags: u8, args_start: u32, args_len: u16 },
    CallBuiltinSubrule { class: BuiltinClass, name_id: u32, flags: u8 },
    CallMissingRule(u32),
}

const _: () = assert!(core::mem::size_of::<Op>() <= 16);

/// 128-entry ASCII O(1) bitmask dispatcher for alternations/proto dispatches (`<= 64` entries).
#[derive(Debug, Clone)]
pub struct Dispatch64 { pub ascii: [u64; 128], pub non_ascii: u64, pub nullable: u64 }

impl Dispatch64 {
    pub fn from_first_sets(sets: &[FirstSet]) -> Self {
        let (mut ascii, mut non_ascii, mut nullable) = ([0u64; 128], 0u64, 0u64);
        for (i, fs) in sets.iter().enumerate() {
            let bit = 1u64 << i;
            if fs.nullable {
                nullable |= bit;
                non_ascii |= bit;
                for slot in &mut ascii { *slot |= bit; }
            } else {
                if fs.matches_non_ascii { non_ascii |= bit; }
                let mut m = fs.ascii_mask;
                while m != 0 {
                    ascii[m.trailing_zeros() as usize] |= bit;
                    m &= m - 1;
                }
            }
        }
        Dispatch64 { ascii, non_ascii, nullable }
    }

    #[inline]
    pub fn survivors_mask(&self, bytes: &[u8], pos: usize) -> u64 {
        let Some(&b) = bytes.get(pos) else { return self.nullable };
        if b < 128 {
            let mut mask = self.ascii[b as usize];
            if bytes.get(pos + 1).is_some_and(|&nb| nb >= 128 || (b == b'\r' && nb == b'\n')) {
                mask |= self.non_ascii;
            }
            mask
        } else {
            self.non_ascii
        }
    }
}

#[derive(Debug, Clone)]
pub struct AltTable {
    pub branches: Vec<Pc>, pub first_sets: Vec<FirstSet>, pub dispatch: Option<Box<Dispatch64>>,
    pub has_cut: bool, pub dfa_id: Option<u32>,
}

#[derive(Debug, Clone)]
pub struct ConjTable { pub branches: Vec<Pc>, pub pure_span_preds: Vec<bool>, pub fallback_driver_idx: u32, pub join_pc: Pc }

#[derive(Debug, Clone, Copy)]
pub struct QuantSpec {
    pub body_pc: Pc, pub sep_pc: Option<Pc>, pub join_pc: Pc, pub min: usize, pub max: Option<usize>,
    pub mode: QuantMode, pub trailing_sep: bool, pub body_is_fixed_lit: bool, pub fast_atom: Option<RepeatAtom>,
}

#[derive(Debug, Clone)]
pub enum GoalSeqItem { RawLit(u32), Param(u16), Backref(u16), NamedBackref(u32), Other(GoalDescSpec) }

#[derive(Debug, Clone)]
pub enum GoalDescSpec {
    Static(u32), Param(u16), Backref(u16), NamedBackref(u32), Seq(Vec<GoalSeqItem>),
    OpenFallback { atom_desc: Option<u32>, fallback: Box<GoalDescSpec> },
}

#[derive(Debug, Clone)]
pub struct GoalMeta {
    pub open_pc: Pc, pub inner_pc: Pc, pub goal_pc: Pc, pub join_pc: Pc,
    pub sigspace: bool, pub open_desc: GoalDescSpec, pub goal_desc: GoalDescSpec,
}

#[derive(Debug, Clone, Copy)]
pub struct LookbehindMeta { pub positive: bool, pub body_pc: Pc, pub join_pc: Pc, pub lit_fast_id: Option<u32>, pub max_br: Option<u16>, pub has_named_br: bool }

#[derive(Debug, Clone, Copy)]
pub struct AsciiMask4 { pub cs_ascii: u128, pub ci_ascii: u128, pub cs_uni: u128, pub ci_uni: u128 }

impl AsciiMask4 {
    #[inline]
    pub const fn from_tuple((cs_ascii, ci_ascii, cs_uni, ci_uni): (u128, u128, u128, u128)) -> Self {
        AsciiMask4 { cs_ascii, ci_ascii, cs_uni, ci_uni }
    }

    #[inline]
    pub const fn for_flags(self, flags: RegexFlags) -> u128 {
        match (flags.ignore_case, flags.ascii) {
            (false, true) => self.cs_ascii,
            (true, true) => self.ci_ascii,
            (false, false) => self.cs_uni,
            (true, false) => self.ci_uni,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CompiledCharSet { pub masks: AsciiMask4, pub set: CharSet }

impl CompiledCharSet {
    pub fn from_char_set(set: CharSet) -> Self {
        CompiledCharSet { masks: AsciiMask4::from_tuple(compute_charset_ascii_masks(&set)), set }
    }
}

#[derive(Debug, Clone)]
pub struct CompiledCompositeClass { pub masks: AsciiMask4, pub class: CompositeCharClass }

impl CompiledCompositeClass {
    pub fn from_composite(class: CompositeCharClass) -> Self {
        CompiledCompositeClass { masks: AsciiMask4::from_tuple(compute_composite_ascii_masks(&class)), class }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmRuleArg { Lit(u32), Param(u16) }

#[derive(Debug, Clone)]
pub struct RuleMeta {
    pub name_id: u32, pub source_id: u32, pub entry_pc: Pc, pub end_pc: Pc, pub flags: RegexFlags,
    pub has_backrefs: bool, pub has_named_backrefs: bool, pub first_set: FirstSet, pub proto_start: u32, pub proto_len: u32,
    pub proto_dispatch: Option<Box<Dispatch64>>, pub proto_dfa_id: Option<u32>,
    pub is_direct_proto_rule: bool,
}

/// Per-site LTM-DFA compilation inspection record retained on [`BytecodeModule`].
#[derive(Debug, Clone)]
pub struct DfaSiteRecord {
    pub owner_rule_id: RuleId,
    pub site_kind: DfaSiteInspectKind,
    pub branch_count: usize,
    pub dfa_id: Option<u32>,
    pub reject_reason: Option<DfaRejectReason>,
    pub site_pc: Pc,
}

/// Immutable, flat arena bytecode representation of a compiled grammar or standalone regex.
#[derive(Debug, Clone)]
pub struct BytecodeModule {
    pub ops: Vec<Op>, pub literals: String, pub lit_spans: Vec<(u32, u32)>, pub strings: Vec<String>,
    pub str_index: BTreeMap<String, u32>,
    pub char_sets: Vec<CompiledCharSet>, pub composite_classes: Vec<CompiledCompositeClass>,
    pub rule_args: Vec<VmRuleArg>, pub alt_tables: Vec<AltTable>, pub conj_tables: Vec<ConjTable>,
    pub quants: Vec<QuantSpec>, pub goal_meta: Vec<GoalMeta>, pub lookbehinds: Vec<LookbehindMeta>,
    pub rules: Vec<RuleMeta>, pub name_to_id: BTreeMap<String, RuleId>, pub proto_pool: Vec<RuleId>,
    pub ltm_dfas: Vec<LtmDfa>, pub dfa_sites: Vec<DfaSiteRecord>, pub dfa_enabled: bool,
    pub dfa_budget_rejected: bool,
    pub ws_rule: Option<RuleId>, pub use_first_sets: bool, pub return_pc: Pc,
}

fn charset_extra_heap_bytes(cs: &CharSet) -> usize {
    cs.chars
        .len()
        .saturating_mul(core::mem::size_of::<char>())
        .saturating_add(
            cs.ranges
                .len()
                .saturating_mul(core::mem::size_of::<(char, char)>()),
        )
}

fn goal_desc_extra_heap_bytes(root: &GoalDescSpec) -> usize {
    let mut total = 0usize;
    let mut stack: Vec<&GoalDescSpec> = Vec::new();
    stack.push(root);
    while let Some(spec) = stack.pop() {
        match spec {
            GoalDescSpec::Seq(items) => {
                total = total.saturating_add(
                    items
                        .len()
                        .saturating_mul(core::mem::size_of::<GoalSeqItem>()),
                );
                for item in items {
                    if let GoalSeqItem::Other(inner) = item {
                        stack.push(inner);
                    }
                }
            }
            GoalDescSpec::OpenFallback { fallback, .. } => {
                total = total.saturating_add(core::mem::size_of::<GoalDescSpec>());
                stack.push(fallback);
            }
            GoalDescSpec::Static(_)
            | GoalDescSpec::Param(_)
            | GoalDescSpec::Backref(_)
            | GoalDescSpec::NamedBackref(_) => {}
        }
    }
    total
}

impl BytecodeModule {
    #[inline] pub fn lit(&self, id: u32) -> &str { let (s, l) = self.lit_spans[id as usize]; &self.literals[s as usize..s as usize + l as usize] }
    #[inline] pub fn str_at(&self, id: u32) -> &str { self.strings[id as usize].as_str() }
    #[inline] pub fn get_str(&self, id: u32) -> Option<&str> { self.strings.get(id as usize).map(String::as_str) }
    #[inline] pub fn str_id(&self, s: &str) -> Option<u32> { self.str_index.get(s).copied() }
    #[inline] pub fn string_count(&self) -> usize { self.strings.len() }
    #[inline] pub fn rule(&self, id: RuleId) -> &RuleMeta { &self.rules[id.0 as usize] }
    #[inline] pub fn get_rule(&self, id: RuleId) -> Option<&RuleMeta> { self.rules.get(id.0 as usize) }
    #[inline] pub fn rule_id(&self, name: &str) -> Option<RuleId> { self.name_to_id.get(name).copied() }
    #[inline] pub fn proto_candidates(&self, id: RuleId) -> &[RuleId] { let r = self.rule(id); &self.proto_pool[r.proto_start as usize..r.proto_start as usize + r.proto_len as usize] }
    #[inline] pub fn rule_args_slice(&self, start: u32, len: u16) -> &[VmRuleArg] { &self.rule_args[start as usize..start as usize + len as usize] }

    /// Returns the estimated retained heap footprint (in bytes) of this compiled
    /// bytecode module, including interned strings, `str_index`, rule metadata,
    /// and LTM-DFA tables.
    pub fn heap_bytes(&self) -> usize {
        use core::mem::size_of;

        let mut total = self.ops.len().saturating_mul(size_of::<Op>());
        total = total
            .saturating_add(self.literals.len())
            .saturating_add(self.lit_spans.len().saturating_mul(size_of::<(u32, u32)>()));
        total = total.saturating_add(self.strings.len().saturating_mul(size_of::<String>()));
        for s in &self.strings {
            total = total.saturating_add(s.len());
        }
        let str_idx_overhead = size_of::<(String, u32)>().saturating_add(24);
        for k in self.str_index.keys() {
            total = total
                .saturating_add(k.len())
                .saturating_add(str_idx_overhead);
        }
        for cs in &self.char_sets {
            total = total
                .saturating_add(size_of::<CompiledCharSet>())
                .saturating_add(charset_extra_heap_bytes(&cs.set));
        }
        for cc in &self.composite_classes {
            let extra = cc.class.terms.iter().fold(
                cc.class
                    .terms
                    .len()
                    .saturating_mul(size_of::<(bool, CharAtom)>()),
                |acc, (_, atom)| match atom {
                    CharAtom::Set(set) => acc.saturating_add(charset_extra_heap_bytes(set)),
                    CharAtom::Builtin(_) => acc,
                },
            );
            total = total
                .saturating_add(size_of::<CompiledCompositeClass>())
                .saturating_add(extra);
        }
        total = total.saturating_add(self.rule_args.len().saturating_mul(size_of::<VmRuleArg>()));
        for tbl in &self.alt_tables {
            total = total
                .saturating_add(size_of::<AltTable>())
                .saturating_add(tbl.branches.len().saturating_mul(size_of::<Pc>()))
                .saturating_add(tbl.first_sets.len().saturating_mul(size_of::<FirstSet>()))
                .saturating_add(if tbl.dispatch.is_some() {
                    size_of::<Dispatch64>()
                } else {
                    0
                });
        }
        for tbl in &self.conj_tables {
            total = total
                .saturating_add(size_of::<ConjTable>())
                .saturating_add(tbl.branches.len().saturating_mul(size_of::<Pc>()))
                .saturating_add(tbl.pure_span_preds.len());
        }
        total = total.saturating_add(self.quants.len().saturating_mul(size_of::<QuantSpec>()));
        for gm in &self.goal_meta {
            total = total
                .saturating_add(size_of::<GoalMeta>())
                .saturating_add(goal_desc_extra_heap_bytes(&gm.open_desc))
                .saturating_add(goal_desc_extra_heap_bytes(&gm.goal_desc));
        }
        total = total
            .saturating_add(self.lookbehinds.len().saturating_mul(size_of::<LookbehindMeta>()));
        total = total.saturating_add(self.rules.len().saturating_mul(size_of::<RuleMeta>()));
        for rm in &self.rules {
            if rm.proto_dispatch.is_some() {
                total = total.saturating_add(size_of::<Dispatch64>());
            }
        }
        let name_map_overhead = size_of::<(String, RuleId)>().saturating_add(24);
        for k in self.name_to_id.keys() {
            total = total
                .saturating_add(k.len())
                .saturating_add(name_map_overhead);
        }
        total = total.saturating_add(self.proto_pool.len().saturating_mul(size_of::<RuleId>()));
        for dfa in &self.ltm_dfas {
            total = total.saturating_add(dfa.heap_bytes());
        }
        for site in &self.dfa_sites {
            let extra = match &site.reject_reason {
                Some(DfaRejectReason::ParameterizedCandidate { rule }) => rule.len(),
                _ => 0,
            };
            total = total
                .saturating_add(size_of::<DfaSiteRecord>())
                .saturating_add(extra);
        }
        total
    }

    /// Formats a human-readable disassembly of rule `rid` from its `entry_pc`
    /// through `end_pc`, resolving literal, string, rule, class, table, and
    /// LTM-DFA operands.
    pub fn disassemble_rule(&self, rid: RuleId) -> Option<String> {
        let rm = self.get_rule(rid)?;
        let start = rm.entry_pc as usize;
        let end = (rm.end_pc as usize).min(self.ops.len());
        if start > end {
            return None;
        }
        let rule_name = self.str_at(rm.name_id);
        let adv = rm.flags.format_adverbs();
        let adv_disp = if adv.is_empty() { "default" } else { adv.as_str() };
        let mut out = format!(
            "rule <{}> (id={}, flags={}, pc={}..{}):\n",
            rule_name, rid.0, adv_disp, start, end
        );
        for pc in start..end {
            let op = self.ops[pc];
            let _ = write!(out, "  @{:04}  ", pc);
            match op {
                Op::Return => { let _ = writeln!(out, "RETURN"); }
                Op::Lit(id) => { let _ = writeln!(out, "LIT {:?}", self.lit(id)); }
                Op::LitAsciiByte(b) => { let _ = writeln!(out, "LIT_ASCII {:?}", b as char); }
                Op::AnyChar => { let _ = writeln!(out, "ANY_CHAR"); }
                Op::LogicalNewline => { let _ = writeln!(out, "LOGICAL_NEWLINE"); }
                Op::NotNewline => { let _ = writeln!(out, "NOT_NEWLINE"); }
                Op::Anchor(a) => { let _ = writeln!(out, "ANCHOR {:?}", a); }
                Op::CharBuiltin(c) => { let _ = writeln!(out, "CHAR_BUILTIN {:?}", c); }
                Op::NegBuiltin(c) => { let _ = writeln!(out, "NEG_BUILTIN {:?}", c); }
                Op::BuiltinOrRule { class, override_rid } => {
                    match override_rid {
                        Some(orid) => {
                            let _ = writeln!(
                                out,
                                "BUILTIN_OR_RULE {:?} override=<{}>",
                                class,
                                self.str_at(self.rule(orid).name_id)
                            );
                        }
                        None => { let _ = writeln!(out, "BUILTIN_OR_RULE {:?}", class); }
                    }
                }
                Op::SigSpace { ws_rid } => {
                    match ws_rid {
                        Some(wrid) => {
                            let _ = writeln!(
                                out,
                                "SIG_SPACE ws=<{}>",
                                self.str_at(self.rule(wrid).name_id)
                            );
                        }
                        None => { let _ = writeln!(out, "SIG_SPACE ws=default"); }
                    }
                }
                Op::Class(id) => {
                    let cs = &self.char_sets[id as usize].set;
                    let _ = writeln!(
                        out,
                        "CLASS #{} (negated={}, chars={}, ranges={})",
                        id,
                        cs.negated,
                        cs.chars.len(),
                        cs.ranges.len()
                    );
                }
                Op::CompositeClass(id) => {
                    let cc = &self.composite_classes[id as usize].class;
                    let _ = writeln!(
                        out,
                        "COMPOSITE_CLASS #{} (negated={}, terms={})",
                        id,
                        cc.negated,
                        cc.terms.len()
                    );
                }
                Op::MatchParam(i) => { let _ = writeln!(out, "MATCH_PARAM ${}", i); }
                Op::Backref(i) => { let _ = writeln!(out, "BACKREF ${}", i); }
                Op::NamedBackref(id) => { let _ = writeln!(out, "NAMED_BACKREF $<{}>", self.str_at(id)); }
                Op::ParamEq { index, rhs_is_param, positive, rhs } => {
                    let cmp = if positive { "eq" } else { "ne" };
                    if rhs_is_param {
                        let _ = writeln!(out, "PARAM_EQ ${} {} ${}", index, cmp, rhs);
                    } else {
                        let _ = writeln!(out, "PARAM_EQ ${} {} {:?}", index, cmp, self.lit(rhs));
                    }
                }
                Op::Commit => { let _ = writeln!(out, "COMMIT ::"); }
                Op::CommitRule => { let _ = writeln!(out, "COMMIT_RULE :::"); }
                Op::BareCommit => { let _ = writeln!(out, "BARE_COMMIT ::"); }
                Op::BareCommitRule => { let _ = writeln!(out, "BARE_COMMIT_RULE :::"); }
                Op::CaptureStart => { let _ = writeln!(out, "CAPTURE_START"); }
                Op::CaptureEnd => { let _ = writeln!(out, "CAPTURE_END"); }
                Op::PushFlags { flags, end_pc } => {
                    let f = flags.format_adverbs();
                    let _ = writeln!(out, "PUSH_FLAGS {} end=@{}", if f.is_empty() { "default" } else { f.as_str() }, end_pc);
                }
                Op::PopFlags => { let _ = writeln!(out, "POP_FLAGS"); }
                Op::PosCapBegin { slot, end_pc } => { let _ = writeln!(out, "POS_CAP_BEGIN ${} end=@{}", slot, end_pc); }
                Op::PosCapEnd(slot) => { let _ = writeln!(out, "POS_CAP_END ${}", slot); }
                Op::NamedCapBegin { name_id, end_pc } => {
                    let suffix = if is_implicit_builtin_cap(name_id) {
                        " (implicit)"
                    } else {
                        ""
                    };
                    let _ = writeln!(
                        out,
                        "NAMED_CAP_BEGIN $<{}>{} end=@{}",
                        self.str_at(cap_name_id(name_id)),
                        suffix,
                        end_pc
                    );
                }
                Op::NamedCapEnd(name_id) => {
                    let suffix = if is_implicit_builtin_cap(name_id) {
                        " (implicit)"
                    } else {
                        ""
                    };
                    let _ = writeln!(
                        out,
                        "NAMED_CAP_END $<{}>{}",
                        self.str_at(cap_name_id(name_id)),
                        suffix
                    );
                }
                Op::LtmGroupBegin { end_pc } => { let _ = writeln!(out, "LTM_GROUP_BEGIN end=@{}", end_pc); }
                Op::LtmGroupEnd => { let _ = writeln!(out, "LTM_GROUP_END"); }
                Op::AltOrdered { table_id, join } => {
                    let tbl = &self.alt_tables[table_id as usize];
                    let _ = writeln!(
                        out,
                        "ALT_ORDERED table={} branches={:?} join=@{}",
                        table_id, tbl.branches, join
                    );
                }
                Op::AltLongest { table_id, join } => {
                    let tbl = &self.alt_tables[table_id as usize];
                    let _ = writeln!(
                        out,
                        "ALT_LONGEST table={} branches={:?} dfa={:?} join=@{}",
                        table_id, tbl.branches, tbl.dfa_id, join
                    );
                }
                Op::AltBranchEnd { join } => { let _ = writeln!(out, "ALT_BRANCH_END -> @{}", join); }
                Op::ProtoDispatch { join } => {
                    let _ = writeln!(
                        out,
                        "PROTO_DISPATCH cands={} dfa={:?} join=@{}",
                        rm.proto_len, rm.proto_dfa_id, join
                    );
                }
                Op::ConjOrdered(id) => {
                    let tbl = &self.conj_tables[id as usize];
                    let _ = writeln!(
                        out,
                        "CONJ_ORDERED table={} branches={:?} join=@{}",
                        id, tbl.branches, tbl.join_pc
                    );
                }
                Op::ConjLongest(id) => {
                    let tbl = &self.conj_tables[id as usize];
                    let _ = writeln!(
                        out,
                        "CONJ_LONGEST table={} branches={:?} driver={} join=@{}",
                        id, tbl.branches, tbl.fallback_driver_idx, tbl.join_pc
                    );
                }
                Op::Goal(id) => {
                    let g = &self.goal_meta[id as usize];
                    let _ = writeln!(
                        out,
                        "GOAL #{} open=@{} inner=@{} goal=@{} join=@{} sigspace={}",
                        id, g.open_pc, g.inner_pc, g.goal_pc, g.join_pc, g.sigspace
                    );
                }
                Op::RepeatRatchetAtom(qid) => {
                    let q = self.quants[qid as usize];
                    let _ = writeln!(
                        out,
                        "REPEAT_RATCHET_ATOM #{} min={} max={:?} atom={:?} join=@{}",
                        qid, q.min, q.max, q.fast_atom, q.join_pc
                    );
                }
                Op::QuantRatchet(qid) => {
                    let q = self.quants[qid as usize];
                    let _ = writeln!(
                        out,
                        "QUANT_RATCHET #{} min={} max={:?} body=@{} sep={:?} join=@{}",
                        qid, q.min, q.max, q.body_pc, q.sep_pc, q.join_pc
                    );
                }
                Op::QuantSimple(qid) => {
                    let q = self.quants[qid as usize];
                    let _ = writeln!(
                        out,
                        "QUANT_SIMPLE #{} mode={:?} min={} max={:?} body=@{} sep={:?} fast={:?} join=@{}",
                        qid, q.mode, q.min, q.max, q.body_pc, q.sep_pc, q.fast_atom, q.join_pc
                    );
                }
                Op::QuantCompound(qid) => {
                    let q = self.quants[qid as usize];
                    let _ = writeln!(
                        out,
                        "QUANT_COMPOUND #{} mode={:?} min={} max={:?} body=@{} sep={:?} join=@{}",
                        qid, q.mode, q.min, q.max, q.body_pc, q.sep_pc, q.join_pc
                    );
                }
                Op::Lookahead { positive, has_named_br, body_pc, join_pc } => {
                    let _ = writeln!(
                        out,
                        "LOOKAHEAD pos={} named_br={} body=@{} join=@{}",
                        positive, has_named_br, body_pc, join_pc
                    );
                }
                Op::Lookbehind(id) => {
                    let lb = self.lookbehinds[id as usize];
                    let _ = writeln!(
                        out,
                        "LOOKBEHIND #{} pos={} body=@{} join=@{}",
                        id, lb.positive, lb.body_pc, lb.join_pc
                    );
                }
                Op::CallRule { rid: target_rid, flags, args_start, args_len } => {
                    let tname = self.str_at(self.rule(target_rid).name_id);
                    let args = self.rule_args_slice(args_start, args_len);
                    let _ = write!(out, "CALL_RULE <{}> flags=0x{:02x}", tname, flags);
                    if !args.is_empty() {
                        let _ = write!(out, " args=[");
                        for (i, a) in args.iter().enumerate() {
                            if i > 0 { let _ = write!(out, ", "); }
                            match a {
                                VmRuleArg::Lit(lid) => { let _ = write!(out, "{:?}", self.lit(*lid)); }
                                VmRuleArg::Param(p) => { let _ = write!(out, "${}", p); }
                            }
                        }
                        let _ = write!(out, "]");
                    }
                    let _ = writeln!(out);
                }
                Op::CallBuiltinSubrule { class, name_id, flags } => {
                    let _ = writeln!(
                        out,
                        "CALL_BUILTIN_SUBRULE <{}> ({:?}) flags=0x{:02x}",
                        self.str_at(name_id),
                        class,
                        flags
                    );
                }
                Op::CallMissingRule(name_id) => {
                    let _ = writeln!(out, "CALL_MISSING_RULE <{}>", self.str_at(name_id));
                }
            }
        }
        Some(out)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PosEntry { pub scope_id: u32, pub slot: u16, pub start: usize, pub end: usize }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchSignal { Matched(usize), Fail, CutAlt, CutRule, RatchetAbort }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LtmScore {
    pub decl_len: usize, pub lit_prefix: usize, pub still_lit: bool,
    pub terminated: bool, pub cut_alt: bool, pub cut_rule: bool, pub ambiguous: bool,
}

impl Default for LtmScore {
    #[inline] fn default() -> Self { Self::zero() }
}

impl LtmScore {
    pub const fn zero() -> Self {
        LtmScore { decl_len: 0, lit_prefix: 0, still_lit: true, terminated: false, cut_alt: false, cut_rule: false, ambiguous: false }
    }
    #[inline] pub const fn has_cut(self) -> bool { self.cut_alt || self.cut_rule }
    #[inline] pub const fn stops_seq(self) -> bool { self.terminated || self.ambiguous }
    #[inline] pub const fn key(self) -> (usize, usize) { (self.decl_len, self.lit_prefix) }
}

#[derive(Debug, Clone)]
pub struct GoalFail { pub offset: usize, pub rule: String, pub goal_desc: String, pub open_desc: String, pub open_offset: usize }
