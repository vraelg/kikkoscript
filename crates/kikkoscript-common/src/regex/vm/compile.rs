use alloc::{boxed::Box, collections::BTreeMap, format, string::{String, ToString}, sync::Arc, vec::Vec};

use super::{
    atoms::tick_budget,
    ir::{
        AltTable, BytecodeModule, CompiledCharSet, CompiledCompositeClass, ConjTable, Dispatch64,
        DfaSiteRecord, GoalDescSpec, GoalMeta, GoalSeqItem, LookbehindMeta, Op, Pc, QuantSpec,
        RepeatAtom, RuleMeta, VmRuleArg, CALL_FLAG_NEGATED, CALL_FLAG_SILENT,
        CALL_FLAG_ZERO_WIDTH, IMPLICIT_BUILTIN_CAP_BIT,
    },
    ltm_dfa::{
        compile_dfa_site, DfaCompileCache, DfaSiteKind, LtmDfa, MAX_DFA_BRANCHES, MAX_DFA_BYTES,
    },
};
use crate::regex::{
    ast::{
        builtin_class_name, describe_expected_atom, max_backref_index_budgeted,
        node_has_named_backref_budgeted, sanitize_display_snippet, BuiltinClass, CharAtom,
        QuantMode, RegexFlags, RegexProgram, RuleArg, RxNode,
    },
    compiled::{CompiledRule, FirstSet},
    types::{DfaRejectReason, DfaSiteInspectKind, RegexRuntimeError, RuleId},
};

type FastQuantSubKey = (u8, u32, usize, Option<usize>, u8, bool, bool);
type AltDfaSite<'a> = (u32, RuleId, RegexFlags, &'a [RxNode], Pc);

struct Compiler<'a> {
    module: BytecodeModule,
    str_dedup: BTreeMap<String, u32>,
    lit_dedup: BTreeMap<String, u32>,
    fast_quant_sub_dedup: BTreeMap<FastQuantSubKey, (Pc, Pc)>,
    alt_first_sets: Option<&'a BTreeMap<(RuleId, usize), Vec<FirstSet>>>,
    alt_dfa_sites: Vec<AltDfaSite<'a>>,
    proto_site_pcs: BTreeMap<RuleId, Pc>,
    cur_rule_builtin_br_mask: u32,
    cur_rule_has_backrefs: bool,
    cur_rule_has_named_backrefs: bool,
    step_budget: &'a mut usize,
    tick_stride: usize,
    ticks: usize,
    alloc_budget: Option<usize>,
    alloc_used: usize,
}

#[inline] fn to_u32(v: usize) -> Result<u32, RegexRuntimeError> { u32::try_from(v).map_err(|_| RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize)) }
#[inline] fn to_u16(v: usize) -> Result<u16, RegexRuntimeError> { u16::try_from(v).map_err(|_| RegexRuntimeError::OutputLimitExceeded(u16::MAX as usize)) }

fn name_map_bytes(map: &BTreeMap<String, RuleId>) -> usize {
    let overhead = core::mem::size_of::<(String, RuleId)>().saturating_add(24);
    map.keys().fold(0usize, |acc, k| acc.saturating_add(k.len()).saturating_add(overhead))
}

fn charset_extra_bytes(cs: &crate::regex::ast::CharSet) -> usize {
    cs.chars.len().saturating_mul(core::mem::size_of::<char>())
        .saturating_add(cs.ranges.len().saturating_mul(core::mem::size_of::<(char, char)>()))
}

impl<'a> Compiler<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        name_to_id: BTreeMap<String, RuleId>, map_bytes: usize, ws_rule: Option<RuleId>,
        alt_first_sets: Option<&'a BTreeMap<(RuleId, usize), Vec<FirstSet>>>,
        use_first_sets: bool, step_budget: &'a mut usize, tick_stride: usize, alloc_budget: Option<usize>,
    ) -> Result<Self, RegexRuntimeError> {
        if let Some(cap) = alloc_budget {
            if map_bytes > cap { return Err(RegexRuntimeError::OutputLimitExceeded(cap)); }
        }
        Ok(Compiler {
            module: BytecodeModule {
                ops: Vec::new(), literals: String::new(), lit_spans: Vec::new(), strings: Vec::new(),
                str_index: BTreeMap::new(),
                char_sets: Vec::new(), composite_classes: Vec::new(), rule_args: Vec::new(),
                alt_tables: Vec::new(), conj_tables: Vec::new(), quants: Vec::new(),
                goal_meta: Vec::new(), lookbehinds: Vec::new(), rules: Vec::new(),
                name_to_id, proto_pool: Vec::new(), ltm_dfas: Vec::new(), dfa_sites: Vec::new(),
                dfa_enabled: use_first_sets,
                dfa_budget_rejected: false,
                ws_rule, use_first_sets, return_pc: 0,
            },
            str_dedup: BTreeMap::new(), lit_dedup: BTreeMap::new(), fast_quant_sub_dedup: BTreeMap::new(), alt_first_sets,
            alt_dfa_sites: Vec::new(), proto_site_pcs: BTreeMap::new(), cur_rule_builtin_br_mask: 0,
            cur_rule_has_backrefs: false, cur_rule_has_named_backrefs: false,
            step_budget, tick_stride: tick_stride.max(1), ticks: 0, alloc_budget, alloc_used: map_bytes,
        })
    }

    #[inline]
    fn tick(&mut self) -> Result<(), RegexRuntimeError> {
        let n = self.ticks;
        self.ticks = self.ticks.wrapping_add(1);
        if n % self.tick_stride == 0 { tick_budget(self.step_budget)?; }
        Ok(())
    }

    #[inline]
    fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> {
        let next = self.alloc_used.saturating_add(bytes);
        if let Some(cap) = self.alloc_budget {
            if next > cap { return Err(RegexRuntimeError::OutputLimitExceeded(cap)); }
        }
        self.alloc_used = next;
        Ok(())
    }

    fn finish(mut self) -> Result<(BytecodeModule, usize), RegexRuntimeError> {
        self.module.return_pc = if self.module.ops.last() == Some(&Op::Return) {
            to_u32(self.module.ops.len() - 1)?
        } else {
            self.emit(Op::Return)?
        };
        self.module.str_index = self.str_dedup;
        let retained_bytes = self.module.heap_bytes();
        Ok((self.module, retained_bytes))
    }

    fn cur_pc(&self) -> Result<Pc, RegexRuntimeError> { to_u32(self.module.ops.len()) }

    fn emit(&mut self, op: Op) -> Result<Pc, RegexRuntimeError> {
        self.charge_alloc(core::mem::size_of::<Op>())?;
        let pc = self.cur_pc()?;
        self.module.ops.push(op);
        Ok(pc)
    }

    #[inline]
    fn builtin_needs_named_cap(&self, cls: BuiltinClass) -> bool {
        cls != BuiltinClass::Ws
            && (self.cur_rule_builtin_br_mask & (1u32 << (cls as u32))) != 0
            && !self.module.name_to_id.contains_key(builtin_class_name(cls))
    }

    fn stateless_fast_quant_key(&self, node: &RxNode) -> Option<FastQuantSubKey> {
        let RxNode::Quant { body, min, max, mode, sep: None, trailing_sep, body_backtracks, .. } = node else {
            return None;
        };
        if !(*mode == QuantMode::Ratchet || (*mode == QuantMode::Greedy && !*body_backtracks)) {
            return None;
        }
        let (tag, val) = match body.as_ref() {
            RxNode::Literal(s) if s.len() == 1 && s.as_bytes()[0] < 0x80 => (0u8, s.as_bytes()[0] as u32),
            RxNode::AnyChar => (1, 0),
            RxNode::NotNewline => (2, 0),
            RxNode::CharBuiltin(c) if c.is_single_char() => (3, *c as u32),
            RxNode::Builtin(c)
                if c.is_single_char()
                    && !self.module.name_to_id.contains_key(builtin_class_name(*c))
                    && !self.builtin_needs_named_cap(*c) =>
            {
                (3, *c as u32)
            }
            RxNode::NegBuiltin(c) if c.is_single_char() => (4, *c as u32),
            _ => return None,
        };
        let body_is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_)) && *max == Some(*min);
        Some((tag, val, *min, *max, *mode as u8, *trailing_sep, body_is_fixed_lit))
    }

    fn compile_sub_ret_span(&mut self, owner_rid: RuleId, node: &'a RxNode, cur_flags: RegexFlags) -> Result<(Pc, Pc, bool), RegexRuntimeError> {
        if let Some(key) = self.stateless_fast_quant_key(node) {
            if let Some(&(pc, end_pc)) = self.fast_quant_sub_dedup.get(&key) {
                self.tick()?;
                return Ok((pc, end_pc, false));
            }
            let start = self.cur_pc()?;
            let has_cut = self.compile_node(owner_rid, node, cur_flags, false, true)?;
            self.emit(Op::Return)?;
            let end_pc = self.cur_pc()?;
            self.charge_alloc(core::mem::size_of::<(FastQuantSubKey, (Pc, Pc))>().saturating_add(24))?;
            self.fast_quant_sub_dedup.insert(key, (start, end_pc));
            return Ok((start, end_pc, has_cut));
        }
        let start = self.cur_pc()?;
        let has_cut = self.compile_node(owner_rid, node, cur_flags, false, true)?;
        self.emit(Op::Return)?;
        let end_pc = self.cur_pc()?;
        Ok((start, end_pc, has_cut))
    }

    fn compile_sub_ret(&mut self, owner_rid: RuleId, node: &'a RxNode, cur_flags: RegexFlags) -> Result<(Pc, bool), RegexRuntimeError> {
        let (start, _, has_cut) = self.compile_sub_ret_span(owner_rid, node, cur_flags)?;
        Ok((start, has_cut))
    }

    fn intern_str(&mut self, s: &str) -> Result<u32, RegexRuntimeError> {
        if let Some(&id) = self.str_dedup.get(s) { return Ok(id); }
        let id = to_u32(self.module.strings.len())?;
        if (id & IMPLICIT_BUILTIN_CAP_BIT) != 0 {
            return Err(RegexRuntimeError::OutputLimitExceeded(
                IMPLICIT_BUILTIN_CAP_BIT as usize,
            ));
        }
        self.charge_alloc(
            s.len()
                .saturating_mul(2)
                .saturating_add(core::mem::size_of::<String>())
                .saturating_add(core::mem::size_of::<(String, u32)>())
                .saturating_add(24),
        )?;
        let owned = s.to_string();
        self.module.strings.push(owned.clone());
        self.str_dedup.insert(owned, id);
        Ok(id)
    }

    fn intern_lit(&mut self, s: &str) -> Result<u32, RegexRuntimeError> {
        if let Some(&id) = self.lit_dedup.get(s) { return Ok(id); }
        let (start, len, id) = (to_u32(self.module.literals.len())?, to_u32(s.len())?, to_u32(self.module.lit_spans.len())?);
        self.charge_alloc(s.len().saturating_mul(2).saturating_add(core::mem::size_of::<(u32, u32)>()).saturating_add(core::mem::size_of::<String>()).saturating_add(24))?;
        self.module.literals.push_str(s);
        self.module.lit_spans.push((start, len));
        self.lit_dedup.insert(s.to_string(), id);
        Ok(id)
    }

    fn push_char_set(&mut self, cs: &crate::regex::ast::CharSet) -> Result<u32, RegexRuntimeError> {
        let id = to_u32(self.module.char_sets.len())?;
        self.charge_alloc(core::mem::size_of::<CompiledCharSet>().saturating_add(charset_extra_bytes(cs)))?;
        self.module.char_sets.push(CompiledCharSet::from_char_set(cs.clone()));
        Ok(id)
    }

    fn push_composite_class(&mut self, cc: &crate::regex::ast::CompositeCharClass) -> Result<u32, RegexRuntimeError> {
        let id = to_u32(self.module.composite_classes.len())?;
        let extra = cc.terms.iter().fold(cc.terms.len().saturating_mul(core::mem::size_of::<(bool, CharAtom)>()), |acc, (_, atom)| {
            match atom { CharAtom::Set(set) => acc.saturating_add(charset_extra_bytes(set)), _ => acc }
        });
        self.charge_alloc(core::mem::size_of::<CompiledCompositeClass>().saturating_add(extra))?;
        self.module.composite_classes.push(CompiledCompositeClass::from_composite(cc.clone()));
        Ok(id)
    }

    fn try_lower_repeat_atom(&mut self, body: &RxNode) -> Result<Option<RepeatAtom>, RegexRuntimeError> {
        Ok(match body {
            RxNode::Literal(s) if s.len() == 1 && s.as_bytes()[0] < 0x80 => Some(RepeatAtom::LitAsciiByte(s.as_bytes()[0])),
            RxNode::AnyChar => Some(RepeatAtom::AnyChar),
            RxNode::NotNewline => Some(RepeatAtom::NotNewline),
            RxNode::CharBuiltin(c) if c.is_single_char() => Some(RepeatAtom::CharBuiltin(*c)),
            RxNode::Builtin(c)
                if c.is_single_char()
                    && !self.module.name_to_id.contains_key(builtin_class_name(*c))
                    && !self.builtin_needs_named_cap(*c) =>
            {
                Some(RepeatAtom::CharBuiltin(*c))
            }
            RxNode::NegBuiltin(c) if c.is_single_char() => Some(RepeatAtom::NegBuiltin(*c)),
            RxNode::Class(cs) => Some(RepeatAtom::Class(self.push_char_set(cs)?)),
            RxNode::CompositeClass(cc) => Some(RepeatAtom::CompositeClass(self.push_composite_class(cc)?)),
            _ => None,
        })
    }

    fn lower_goal_desc(&mut self, node: &RxNode, is_open: bool) -> Result<GoalDescSpec, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => {
                self.lower_goal_desc(inner, is_open)
            }
            RxNode::ParamRef(i) => Ok(GoalDescSpec::Param(to_u16(*i)?)),
            RxNode::Backref(i) => Ok(GoalDescSpec::Backref(to_u16(*i)?)),
            RxNode::NamedBackref(name) => Ok(GoalDescSpec::NamedBackref(self.intern_str(name)?)),
            RxNode::Literal(s) => Ok(GoalDescSpec::Static(self.intern_str(&format!("'{}'", sanitize_display_snippet(s)))?)),
            other if is_open => {
                let atom_desc = match describe_expected_atom(other) { Some(d) => Some(self.intern_str(&d)?), None => None };
                self.charge_alloc(core::mem::size_of::<GoalDescSpec>())?;
                Ok(GoalDescSpec::OpenFallback { atom_desc, fallback: Box::new(self.lower_goal_desc(other, false)?) })
            }
            RxNode::Seq(xs) => {
                self.charge_alloc(xs.len().saturating_mul(core::mem::size_of::<GoalSeqItem>()))?;
                let mut items = Vec::new();
                for x in xs {
                    self.tick()?;
                    match x {
                        RxNode::SigSpace => {}
                        RxNode::Literal(s) => items.push(GoalSeqItem::RawLit(self.intern_str(s)?)),
                        RxNode::ParamRef(i) => items.push(GoalSeqItem::Param(to_u16(*i)?)),
                        RxNode::Backref(i) => items.push(GoalSeqItem::Backref(to_u16(*i)?)),
                        RxNode::NamedBackref(name) => items.push(GoalSeqItem::NamedBackref(self.intern_str(name)?)),
                        other => items.push(GoalSeqItem::Other(self.lower_goal_desc(other, false)?)),
                    }
                }
                Ok(GoalDescSpec::Seq(items))
            }
            other => Ok(GoalDescSpec::Static(self.intern_str(&describe_expected_atom(other).unwrap_or_else(|| "closing goal".to_string()))?)),
        }
    }

    fn compile_alt(&mut self, owner_rid: RuleId, branches: &'a [RxNode], cur_flags: RegexFlags, longest: bool) -> Result<bool, RegexRuntimeError> {
        let table_id = to_u32(self.module.alt_tables.len())?;
        let first_sets_slice: &[FirstSet] = if self.module.use_first_sets {
            self.alt_first_sets
                .and_then(|m| m.get(&(owner_rid, branches.as_ptr() as usize)))
                .filter(|v| v.len() == branches.len())
                .map(Vec::as_slice)
                .unwrap_or(&[])
        } else {
            &[]
        };
        let has_dispatch = !first_sets_slice.is_empty() && first_sets_slice.len() <= 64;
        self.charge_alloc(
            core::mem::size_of::<AltTable>()
                .saturating_add(branches.len().saturating_mul(core::mem::size_of::<Pc>()).saturating_mul(2))
                .saturating_add(first_sets_slice.len().saturating_mul(core::mem::size_of::<FirstSet>()))
                .saturating_add(if has_dispatch { core::mem::size_of::<Dispatch64>() } else { 0 }),
        )?;
        let dispatch = has_dispatch.then(|| Box::new(Dispatch64::from_first_sets(first_sets_slice)));
        let first_sets = first_sets_slice.to_vec();
        self.module.alt_tables.push(AltTable { branches: Vec::new(), first_sets, dispatch, has_cut: false, dfa_id: None });
        let make_op = |join: Pc| if longest { Op::AltLongest { table_id, join } } else { Op::AltOrdered { table_id, join } };
        let alt_pc = self.emit(make_op(0))?;
        if longest && self.alt_first_sets.is_some() {
            self.charge_alloc(core::mem::size_of::<AltDfaSite<'a>>())?;
            self.alt_dfa_sites.push((table_id, owner_rid, cur_flags, branches, alt_pc));
        }
        let (mut branch_pcs, mut end_pcs) = (Vec::with_capacity(branches.len()), Vec::with_capacity(branches.len()));
        let mut has_cut = false;
        for b in branches {
            branch_pcs.push(self.cur_pc()?);
            has_cut |= self.compile_node(owner_rid, b, cur_flags, false, true)?;
            end_pcs.push(self.emit(Op::AltBranchEnd { join: 0 })?);
        }
        let join_pc = self.cur_pc()?;
        self.module.ops[alt_pc as usize] = make_op(join_pc);
        for e_pc in end_pcs { self.module.ops[e_pc as usize] = Op::AltBranchEnd { join: join_pc }; }
        let tbl = &mut self.module.alt_tables[table_id as usize];
        tbl.branches = branch_pcs;
        tbl.has_cut = has_cut;
        Ok(has_cut)
    }

    fn compile_conj(&mut self, owner_rid: RuleId, branches: &'a [RxNode], cur_flags: RegexFlags, pure_span_preds: &[bool], fallback_driver_idx: usize, longest: bool) -> Result<bool, RegexRuntimeError> {
        let (conj_id, fb) = (to_u32(self.module.conj_tables.len())?, to_u32(fallback_driver_idx)?);
        self.charge_alloc(
            core::mem::size_of::<ConjTable>()
                .saturating_add(branches.len().saturating_mul(core::mem::size_of::<Pc>()))
                .saturating_add(pure_span_preds.len()),
        )?;
        self.module.conj_tables.push(ConjTable {
            branches: Vec::new(), pure_span_preds: pure_span_preds.to_vec(), fallback_driver_idx: fb, join_pc: 0,
        });
        self.emit(if longest { Op::ConjLongest(conj_id) } else { Op::ConjOrdered(conj_id) })?;
        let mut branch_pcs = Vec::with_capacity(branches.len());
        let mut has_cut = false;
        for b in branches {
            let (b_pc, b_cut) = self.compile_sub_ret(owner_rid, b, cur_flags)?;
            branch_pcs.push(b_pc);
            has_cut |= b_cut;
        }
        let join_pc = self.cur_pc()?;
        let tbl = &mut self.module.conj_tables[conj_id as usize];
        tbl.branches = branch_pcs;
        tbl.join_pc = join_pc;
        Ok(has_cut)
    }

    fn compile_node(&mut self, owner_rid: RuleId, node: &'a RxNode, cur_flags: RegexFlags, in_seq: bool, is_seq_tail: bool) -> Result<bool, RegexRuntimeError> {
        self.tick()?;
        let mut has_cut = false;
        match node {
            RxNode::Empty => {}
            RxNode::Literal(s) if s.is_empty() => {}
            RxNode::Literal(s) if s.len() == 1 && s.as_bytes()[0] < 0x80 => { self.emit(Op::LitAsciiByte(s.as_bytes()[0]))?; }
            RxNode::Literal(s) => { let lid = self.intern_lit(s)?; self.emit(Op::Lit(lid))?; }
            RxNode::AnyChar => { self.emit(Op::AnyChar)?; }
            RxNode::LogicalNewline => { self.emit(Op::LogicalNewline)?; }
            RxNode::NotNewline => { self.emit(Op::NotNewline)?; }
            RxNode::Anchor(a) => { self.emit(Op::Anchor(*a))?; }
            RxNode::CharBuiltin(c) => { self.emit(Op::CharBuiltin(*c))?; }
            RxNode::NegBuiltin(c) => { self.emit(Op::NegBuiltin(*c))?; }
            RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => { self.emit(Op::SigSpace { ws_rid: self.module.ws_rule })?; }
            RxNode::Builtin(cls) => {
                let override_rid = self.module.name_to_id.get(builtin_class_name(*cls)).copied();
                if override_rid.is_none() && self.builtin_needs_named_cap(*cls) {
                    let name_id =
                        self.intern_str(builtin_class_name(*cls))? | IMPLICIT_BUILTIN_CAP_BIT;
                    let open_pc = self.emit(Op::NamedCapBegin { name_id, end_pc: 0 })?;
                    self.emit(Op::BuiltinOrRule { class: *cls, override_rid: None })?;
                    let end_pc = self.emit(Op::NamedCapEnd(name_id))?;
                    self.module.ops[open_pc as usize] = Op::NamedCapBegin { name_id, end_pc };
                } else {
                    self.emit(Op::BuiltinOrRule { class: *cls, override_rid })?;
                }
            }
            RxNode::Class(cs) => { let id = self.push_char_set(cs)?; self.emit(Op::Class(id))?; }
            RxNode::CompositeClass(cc) => { let id = self.push_composite_class(cc)?; self.emit(Op::CompositeClass(id))?; }
            RxNode::ParamRef(i) => { self.emit(Op::MatchParam(to_u16(*i)?))?; }
            RxNode::Backref(i) => { self.emit(Op::Backref(to_u16(*i)?))?; }
            RxNode::NamedBackref(name) => { let id = self.intern_str(name)?; self.emit(Op::NamedBackref(id))?; }
            RxNode::ParamEq { index, rhs, positive } => {
                let (rhs_is_param, rhs_val) = match rhs {
                    RuleArg::Lit(s) => (false, self.intern_lit(s)?),
                    RuleArg::Param(i) => (true, to_u32(*i)?),
                };
                self.emit(Op::ParamEq { index: to_u16(*index)?, rhs_is_param, positive: *positive, rhs: rhs_val })?;
            }
            RxNode::Commit => { self.emit(if in_seq { Op::Commit } else { Op::BareCommit })?; has_cut = true; }
            RxNode::CommitRule => { self.emit(if in_seq { Op::CommitRule } else { Op::BareCommitRule })?; has_cut = true; }
            RxNode::CaptureStart => { self.emit(Op::CaptureStart)?; }
            RxNode::CaptureEnd => { self.emit(Op::CaptureEnd)?; }
            RxNode::WithFlags { flags, body } => {
                let open_pc = self.emit(Op::PushFlags { flags: *flags, end_pc: 0 })?;
                has_cut = self.compile_node(owner_rid, body, *flags, in_seq, true)?;
                let end_pc = self.emit(Op::PopFlags)?;
                self.module.ops[open_pc as usize] = Op::PushFlags { flags: *flags, end_pc };
            }
            RxNode::PosCapture(slot, inner) => {
                let open_pc = self.emit(Op::PosCapBegin { slot: *slot, end_pc: 0 })?;
                has_cut = self.compile_node(owner_rid, inner, cur_flags, false, true)?;
                let end_pc = self.emit(Op::PosCapEnd(*slot))?;
                self.module.ops[open_pc as usize] = Op::PosCapBegin { slot: *slot, end_pc };
            }
            RxNode::NamedCapture(name, inner) => {
                let name_id = self.intern_str(name)?;
                let open_pc = self.emit(Op::NamedCapBegin { name_id, end_pc: 0 })?;
                has_cut = self.compile_node(owner_rid, inner, cur_flags, false, true)?;
                let end_pc = self.emit(Op::NamedCapEnd(name_id))?;
                self.module.ops[open_pc as usize] = Op::NamedCapBegin { name_id, end_pc };
            }
            RxNode::ProtoDispatch => {
                let pc = self.cur_pc()?;
                let join = pc.checked_add(2).ok_or(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
                if self.alt_first_sets.is_some() && !self.proto_site_pcs.contains_key(&owner_rid) {
                    self.charge_alloc(core::mem::size_of::<(RuleId, Pc)>().saturating_add(24))?;
                    self.proto_site_pcs.insert(owner_rid, pc);
                }
                self.emit(Op::ProtoDispatch { join })?;
                self.emit(Op::AltBranchEnd { join })?;
            }
            RxNode::Seq(items) => {
                let wrap = in_seq && !is_seq_tail;
                let open_pc = if wrap { Some(self.emit(Op::LtmGroupBegin { end_pc: 0 })?) } else { None };
                let last = items.len().saturating_sub(1);
                for (i, item) in items.iter().enumerate() { has_cut |= self.compile_node(owner_rid, item, cur_flags, true, i == last)?; }
                if let Some(opc) = open_pc {
                    let end_pc = self.emit(Op::LtmGroupEnd)?;
                    self.module.ops[opc as usize] = Op::LtmGroupBegin { end_pc };
                }
            }
            RxNode::AltOrdered(bs) => has_cut = self.compile_alt(owner_rid, bs, cur_flags, false)?,
            RxNode::AltLongest(bs) => has_cut = self.compile_alt(owner_rid, bs, cur_flags, true)?,
            RxNode::ConjOrdered { branches, pure_span_preds } => has_cut = self.compile_conj(owner_rid, branches, cur_flags, pure_span_preds, 0, false)?,
            RxNode::ConjLongest { branches, pure_span_preds, fallback_driver_idx } => has_cut = self.compile_conj(owner_rid, branches, cur_flags, pure_span_preds, *fallback_driver_idx, true)?,
            RxNode::Goal { open, goal, inner, sigspace, .. } => {
                let goal_id = to_u32(self.module.goal_meta.len())?;
                self.charge_alloc(core::mem::size_of::<GoalMeta>())?;
                let (open_desc, goal_desc) = (self.lower_goal_desc(open, true)?, self.lower_goal_desc(goal, false)?);
                self.module.goal_meta.push(GoalMeta { open_pc: 0, inner_pc: 0, goal_pc: 0, join_pc: 0, sigspace: *sigspace, open_desc, goal_desc });
                self.emit(Op::Goal(goal_id))?;
                let (open_pc, open_cut) = self.compile_sub_ret(owner_rid, open, cur_flags)?;
                let (inner_pc, inner_cut) = self.compile_sub_ret(owner_rid, inner, cur_flags)?;
                let (goal_pc, goal_cut) = self.compile_sub_ret(owner_rid, goal, cur_flags)?;
                has_cut = open_cut || inner_cut || goal_cut;
                let join_pc = self.cur_pc()?;
                let meta = &mut self.module.goal_meta[goal_id as usize];
                (meta.open_pc, meta.inner_pc, meta.goal_pc, meta.join_pc) = (open_pc, inner_pc, goal_pc, join_pc);
            }
            RxNode::Quant { body, min, max, mode, sep, trailing_sep, body_backtracks, sep_backtracks } => {
                let qid = to_u32(self.module.quants.len())?;
                self.charge_alloc(core::mem::size_of::<QuantSpec>())?;
                let body_is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_)) && sep.is_none() && *max == Some(*min);
                let fast_eligible = sep.is_none() && (*mode == QuantMode::Ratchet || (*mode == QuantMode::Greedy && !*body_backtracks));
                if let Some(atom) = if fast_eligible { self.try_lower_repeat_atom(body)? } else { None } {
                    let op_pc = self.cur_pc()?;
                    let join_pc = op_pc.checked_add(1).ok_or(RegexRuntimeError::OutputLimitExceeded(u32::MAX as usize))?;
                    self.module.quants.push(QuantSpec {
                        body_pc: op_pc, sep_pc: None, join_pc, min: *min, max: *max, mode: *mode,
                        trailing_sep: *trailing_sep, body_is_fixed_lit, fast_atom: Some(atom),
                    });
                    self.emit(if *mode == QuantMode::Ratchet { Op::RepeatRatchetAtom(qid) } else { Op::QuantSimple(qid) })?;
                    return Ok(false);
                }
                self.module.quants.push(QuantSpec {
                    body_pc: 0, sep_pc: None, join_pc: 0, min: *min, max: *max, mode: *mode,
                    trailing_sep: *trailing_sep, body_is_fixed_lit, fast_atom: None,
                });
                let q_op = if *mode == QuantMode::Ratchet { Op::QuantRatchet(qid) }
                    else if !*body_backtracks && !*sep_backtracks { Op::QuantSimple(qid) }
                    else { Op::QuantCompound(qid) };
                self.emit(q_op)?;
                let (body_pc, body_cut) = self.compile_sub_ret(owner_rid, body, cur_flags)?;
                let (sep_pc, sep_cut) = match sep.as_deref() {
                    Some(s) => { let (pc, cut) = self.compile_sub_ret(owner_rid, s, cur_flags)?; (Some(pc), cut) }
                    None => (None, false),
                };
                has_cut = body_cut || sep_cut;
                let join_pc = self.cur_pc()?;
                let qspec = &mut self.module.quants[qid as usize];
                (qspec.body_pc, qspec.sep_pc, qspec.join_pc) = (body_pc, sep_pc, join_pc);
            }
            RxNode::Lookahead { positive, body } => {
                let has_named_br = if self.cur_rule_has_named_backrefs {
                    node_has_named_backref_budgeted(body, &mut || self.tick())?
                } else {
                    false
                };
                let la_pc = self.emit(Op::Lookahead { positive: *positive, has_named_br, body_pc: 0, join_pc: 0 })?;
                let (body_pc, _) = self.compile_sub_ret(owner_rid, body, cur_flags)?;
                let join_pc = self.cur_pc()?;
                self.module.ops[la_pc as usize] = Op::Lookahead { positive: *positive, has_named_br, body_pc, join_pc };
            }
            RxNode::Lookbehind { positive, body } => {
                let lb_id = to_u32(self.module.lookbehinds.len())?;
                self.charge_alloc(core::mem::size_of::<LookbehindMeta>())?;
                let lit_fast_id = match body.as_ref() { RxNode::Literal(s) => Some(self.intern_lit(s)?), _ => None };
                let max_br = if self.cur_rule_has_backrefs {
                    max_backref_index_budgeted(body, &mut || self.tick())?
                        .map(|m| m.min(u16::MAX as usize) as u16)
                } else {
                    None
                };
                let has_named_br = if self.cur_rule_has_named_backrefs {
                    node_has_named_backref_budgeted(body, &mut || self.tick())?
                } else {
                    false
                };
                self.module.lookbehinds.push(LookbehindMeta { positive: *positive, body_pc: 0, join_pc: 0, lit_fast_id, max_br, has_named_br });
                self.emit(Op::Lookbehind(lb_id))?;
                let (body_pc, _) = self.compile_sub_ret(owner_rid, body, cur_flags)?;
                let join_pc = self.cur_pc()?;
                let meta = &mut self.module.lookbehinds[lb_id as usize];
                (meta.body_pc, meta.join_pc) = (body_pc, join_pc);
            }
            RxNode::Subrule { name, silent, zero_width, negated, args } => {
                let flags = (u8::from(*silent) * CALL_FLAG_SILENT)
                    | (u8::from(*zero_width) * CALL_FLAG_ZERO_WIDTH)
                    | (u8::from(*negated) * CALL_FLAG_NEGATED);
                if let Some(rid) = self.module.name_to_id.get(name.as_str()).copied() {
                    let (args_start, args_len) = (to_u32(self.module.rule_args.len())?, to_u16(args.len())?);
                    self.charge_alloc(args.len().saturating_mul(core::mem::size_of::<VmRuleArg>()))?;
                    for arg in args {
                        let a = match arg {
                            RuleArg::Lit(s) => VmRuleArg::Lit(self.intern_lit(s)?),
                            RuleArg::Param(i) => VmRuleArg::Param(to_u16(*i)?),
                        };
                        self.module.rule_args.push(a);
                    }
                    self.emit(Op::CallRule { rid, flags, args_start, args_len })?;
                } else {
                    let name_id = self.intern_str(name)?;
                    let op = match (args.is_empty(), BuiltinClass::from_name(name.as_str())) {
                        (true, Some(class)) => Op::CallBuiltinSubrule { class, name_id, flags },
                        _ => {
                            // Disable FirstSet pruning and LTM-DFAs whenever any rule references
                            // an undefined subrule so CompiledGrammar preserves exact
                            // MissingRule parity with uncompiled execution.
                            self.module.use_first_sets = false;
                            self.module.dfa_enabled = false;
                            Op::CallMissingRule(name_id)
                        }
                    };
                    self.emit(op)?;
                }
            }
        }
        Ok(has_cut)
    }

    fn rem_alloc(&self) -> Option<usize> {
        self.alloc_budget.map(|cap| cap.saturating_sub(self.alloc_used))
    }

    fn try_register_dfa(
        &mut self,
        dfa_res: Result<LtmDfa, DfaRejectReason>,
        dfa_bytes_used: &mut usize,
    ) -> Result<Result<u32, DfaRejectReason>, RegexRuntimeError> {
        let dfa = match dfa_res {
            Ok(d) => d,
            Err(reason) => return Ok(Err(reason)),
        };
        let bytes = dfa.heap_bytes();
        let next_total = dfa_bytes_used.saturating_add(bytes);
        if next_total > MAX_DFA_BYTES {
            return Ok(Err(DfaRejectReason::DfaByteBudget {
                needed: next_total,
                limit: MAX_DFA_BYTES,
            }));
        }
        if self.charge_alloc(bytes).is_err() {
            return Ok(Err(DfaRejectReason::DfaByteBudget {
                needed: bytes,
                limit: self.rem_alloc().unwrap_or(0),
            }));
        }
        let dfa_id = to_u32(self.module.ltm_dfas.len())?;
        *dfa_bytes_used = next_total;
        self.module.ltm_dfas.push(dfa);
        Ok(Ok(dfa_id))
    }

    fn record_dfa_site(&mut self, rec: DfaSiteRecord) {
        if matches!(rec.reject_reason, Some(DfaRejectReason::DfaByteBudget { .. })) {
            self.module.dfa_budget_rejected = true;
        }
        let extra = match &rec.reject_reason {
            Some(DfaRejectReason::ParameterizedCandidate { rule }) => rule.len(),
            _ => 0,
        };
        let cost = core::mem::size_of::<DfaSiteRecord>().saturating_add(extra);
        if self.charge_alloc(cost).is_ok() {
            self.module.dfa_sites.push(rec);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_rule(
        &mut self, rid: RuleId, name: &str, prog: &'a RegexProgram, include_source: bool, first_set: FirstSet,
        proto_start: u32, proto_len: u32, proto_dispatch: Option<Box<Dispatch64>>,
    ) -> Result<(), RegexRuntimeError> {
        let source = if include_source { prog.source.as_str() } else { "" };
        let (name_id, source_id) = (self.intern_str(name)?, self.intern_str(source)?);
        let prev_mask = self.cur_rule_builtin_br_mask;
        let prev_has_br = self.cur_rule_has_backrefs;
        let prev_has_named_br = self.cur_rule_has_named_backrefs;
        self.cur_rule_builtin_br_mask = prog.builtin_br_mask;
        self.cur_rule_has_backrefs = prog.has_backrefs;
        self.cur_rule_has_named_backrefs = prog.has_named_backrefs;
        let compiled_res = self.compile_sub_ret_span(rid, &prog.root, prog.flags);
        self.cur_rule_builtin_br_mask = prev_mask;
        self.cur_rule_has_backrefs = prev_has_br;
        self.cur_rule_has_named_backrefs = prev_has_named_br;
        let (entry_pc, end_pc, _) = compiled_res?;
        self.module.rules.push(RuleMeta {
            name_id, source_id, entry_pc, end_pc, flags: prog.flags, has_backrefs: prog.has_backrefs,
            has_named_backrefs: prog.has_named_backrefs,
            first_set, proto_start, proto_len, proto_dispatch, proto_dfa_id: None,
            is_direct_proto_rule: false,
        });
        Ok(())
    }
}

/// Lowers a pre-analyzed `CompiledGrammar` into a flat [`BytecodeModule`],
/// returning `(module, estimated_heap_bytes)`.
pub fn compile_compiled_grammar_bounded(
    rules: &[CompiledRule], name_to_id: &BTreeMap<String, RuleId>, ws_rule: Option<RuleId>,
    alt_first_sets: &BTreeMap<(RuleId, usize), Vec<FirstSet>>, use_first_sets: bool,
    step_budget: &mut usize, alloc_budget: Option<usize>,
) -> Result<(BytecodeModule, usize), RegexRuntimeError> {
    let map_bytes = name_map_bytes(name_to_id);
    if let Some(cap) = alloc_budget {
        if map_bytes > cap { return Err(RegexRuntimeError::OutputLimitExceeded(cap)); }
    }
    let mut compiler = Compiler::new(name_to_id.clone(), map_bytes, ws_rule, Some(alt_first_sets), use_first_sets, step_budget, 1, alloc_budget)?;
    compiler.charge_alloc(rules.len().saturating_mul(core::mem::size_of::<RuleMeta>()))?;
    compiler.module.rules.reserve(rules.len());
    for rule in rules {
        compiler.tick()?;
        let (proto_start, proto_len) = (to_u32(compiler.module.proto_pool.len())?, to_u32(rule.proto_candidates.len())?);
        compiler.charge_alloc(rule.proto_candidates.len().saturating_mul(core::mem::size_of::<RuleId>()))?;
        compiler.module.proto_pool.extend_from_slice(&rule.proto_candidates);
        let proto_dispatch = if compiler.module.use_first_sets && !rule.proto_candidates.is_empty() && rule.proto_candidates.len() <= 64 {
            compiler.charge_alloc(core::mem::size_of::<Dispatch64>())?;
            let mut csets = [FirstSet::empty(); 64];
            for (dst, &cid) in csets.iter_mut().zip(&rule.proto_candidates) {
                *dst = rules[cid.0 as usize].first_set;
            }
            Some(Box::new(Dispatch64::from_first_sets(&csets[..rule.proto_candidates.len()])))
        } else {
            None
        };
        compiler.emit_rule(rule.id, &rule.name, &rule.program, true, rule.first_set, proto_start, proto_len, proto_dispatch)?;
    }

    let alt_sites = core::mem::take(&mut compiler.alt_dfa_sites);
    if compiler.module.use_first_sets {
        let mut dfa_bytes_used = 0usize;
        let mut dfa_cache =
            DfaCompileCache::new(rules.len(), &compiler.module.name_to_id, compiler.rem_alloc());
        // 1. Compile LTM-DFAs for every `ProtoDispatch` rule (`<*>`).
        for rule in rules {
            let has_proto_op = compiler.proto_site_pcs.contains_key(&rule.id);
            let branch_count = rule.proto_candidates.len();
            if branch_count < 2 && !has_proto_op {
                continue;
            }
            let site_pc = compiler
                .proto_site_pcs
                .get(&rule.id)
                .copied()
                .unwrap_or(compiler.module.rules[rule.id.0 as usize].entry_pc);
            if !(2..=MAX_DFA_BRANCHES).contains(&branch_count) {
                compiler.record_dfa_site(DfaSiteRecord {
                    owner_rule_id: rule.id,
                    site_kind: DfaSiteInspectKind::ProtoDispatch,
                    branch_count,
                    dfa_id: None,
                    reject_reason: Some(DfaRejectReason::BranchCountOutOfRange {
                        count: branch_count,
                    }),
                    site_pc,
                });
                continue;
            }
            let rem_alloc = compiler.rem_alloc().map(|r| r.saturating_sub(dfa_cache.bytes_used()));
            let dfa_res = compile_dfa_site(
                rules,
                &compiler.module.name_to_id,
                DfaSiteKind::Proto(&rule.proto_candidates),
                dfa_bytes_used,
                rem_alloc,
                compiler.step_budget,
                16,
                &mut dfa_cache,
            )?;
            match compiler.try_register_dfa(dfa_res, &mut dfa_bytes_used)? {
                Ok(dfa_id) => {
                    let rm = &mut compiler.module.rules[rule.id.0 as usize];
                    rm.proto_dfa_id = Some(dfa_id);
                    rm.is_direct_proto_rule = matches!(rule.program.root, RxNode::ProtoDispatch)
                        && rule.program.flags.ratchet
                        && rule.program.params.is_empty();
                    compiler.record_dfa_site(DfaSiteRecord {
                        owner_rule_id: rule.id,
                        site_kind: DfaSiteInspectKind::ProtoDispatch,
                        branch_count,
                        dfa_id: Some(dfa_id),
                        reject_reason: None,
                        site_pc,
                    });
                }
                Err(reason) => {
                    compiler.record_dfa_site(DfaSiteRecord {
                        owner_rule_id: rule.id,
                        site_kind: DfaSiteInspectKind::ProtoDispatch,
                        branch_count,
                        dfa_id: None,
                        reject_reason: Some(reason),
                        site_pc,
                    });
                }
            }
        }
        // 2. Compile LTM-DFAs for every `AltLongest` (`|`) table.
        for (table_id, owner_rid, active_flags, branches, site_pc) in alt_sites {
            let branch_count = branches.len();
            if compiler.module.alt_tables[table_id as usize].has_cut {
                compiler.record_dfa_site(DfaSiteRecord {
                    owner_rule_id: owner_rid,
                    site_kind: DfaSiteInspectKind::AltLongest,
                    branch_count,
                    dfa_id: None,
                    reject_reason: Some(DfaRejectReason::HasCut),
                    site_pc,
                });
                continue;
            }
            if !(2..=MAX_DFA_BRANCHES).contains(&branch_count) {
                compiler.record_dfa_site(DfaSiteRecord {
                    owner_rule_id: owner_rid,
                    site_kind: DfaSiteInspectKind::AltLongest,
                    branch_count,
                    dfa_id: None,
                    reject_reason: Some(DfaRejectReason::BranchCountOutOfRange {
                        count: branch_count,
                    }),
                    site_pc,
                });
                continue;
            }
            let rem_alloc = compiler.rem_alloc().map(|r| r.saturating_sub(dfa_cache.bytes_used()));
            let dfa_res = compile_dfa_site(
                rules,
                &compiler.module.name_to_id,
                DfaSiteKind::Alt { owner_rid, active_flags, branches },
                dfa_bytes_used,
                rem_alloc,
                compiler.step_budget,
                16,
                &mut dfa_cache,
            )?;
            match compiler.try_register_dfa(dfa_res, &mut dfa_bytes_used)? {
                Ok(dfa_id) => {
                    compiler.module.alt_tables[table_id as usize].dfa_id = Some(dfa_id);
                    compiler.record_dfa_site(DfaSiteRecord {
                        owner_rule_id: owner_rid,
                        site_kind: DfaSiteInspectKind::AltLongest,
                        branch_count,
                        dfa_id: Some(dfa_id),
                        reject_reason: None,
                        site_pc,
                    });
                }
                Err(reason) => {
                    compiler.record_dfa_site(DfaSiteRecord {
                        owner_rule_id: owner_rid,
                        site_kind: DfaSiteInspectKind::AltLongest,
                        branch_count,
                        dfa_id: None,
                        reject_reason: Some(reason),
                        site_pc,
                    });
                }
            }
        }
    } else {
        for rule in rules {
            let has_proto_op = compiler.proto_site_pcs.contains_key(&rule.id);
            let branch_count = rule.proto_candidates.len();
            if branch_count < 2 && !has_proto_op {
                continue;
            }
            let site_pc = compiler
                .proto_site_pcs
                .get(&rule.id)
                .copied()
                .unwrap_or(compiler.module.rules[rule.id.0 as usize].entry_pc);
            compiler.record_dfa_site(DfaSiteRecord {
                owner_rule_id: rule.id,
                site_kind: DfaSiteInspectKind::ProtoDispatch,
                branch_count,
                dfa_id: None,
                reject_reason: Some(DfaRejectReason::FirstSetUnavailable),
                site_pc,
            });
        }
        for (_, owner_rid, _, branches, site_pc) in alt_sites {
            compiler.record_dfa_site(DfaSiteRecord {
                owner_rule_id: owner_rid,
                site_kind: DfaSiteInspectKind::AltLongest,
                branch_count: branches.len(),
                dfa_id: None,
                reject_reason: Some(DfaRejectReason::FirstSetUnavailable),
                site_pc,
            });
        }
    }

    compiler.finish()
}

/// Lowers an arbitrary grammar map into a flat [`BytecodeModule`] without `FirstSet` pruning.
pub fn compile_grammar_map_bounded(
    grammar: &BTreeMap<String, Arc<RegexProgram>>, step_budget: &mut usize, max_alloc_bytes: usize,
) -> Result<BytecodeModule, RegexRuntimeError> {
    let rules_bytes = grammar.len().saturating_mul(core::mem::size_of::<RuleMeta>());
    let ordered_bytes = grammar.len().saturating_mul(core::mem::size_of::<(&String, &Arc<RegexProgram>)>());
    let mut map_est = 0usize;
    for (idx, k) in grammar.keys().enumerate() {
        if idx & 15 == 0 { tick_budget(step_budget)?; }
        map_est = map_est
            .saturating_add(k.len())
            .saturating_add(core::mem::size_of::<(String, RuleId)>())
            .saturating_add(24);
    }
    if rules_bytes.saturating_add(ordered_bytes).saturating_add(map_est) > max_alloc_bytes {
        return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
    }
    let (mut name_to_id, mut ordered) = (BTreeMap::new(), Vec::with_capacity(grammar.len()));
    for (idx, (name, prog)) in grammar.iter().enumerate() {
        if idx & 15 == 0 { tick_budget(step_budget)?; }
        name_to_id.insert(name.clone(), RuleId(to_u32(idx)?));
        ordered.push((name, prog));
    }
    let ws_rule = name_to_id.get("ws").copied();
    let mut compiler = Compiler::new(name_to_id, map_est, ws_rule, None, false, step_budget, 16, Some(max_alloc_bytes))?;
    compiler.charge_alloc(rules_bytes)?;
    compiler.module.rules.reserve(ordered.len());
    for (i, &(name, prog)) in ordered.iter().enumerate() {
        compiler.tick()?;
        let proto_start = to_u32(compiler.module.proto_pool.len())?;
        let prefix = format!("{}:sym<", name);
        let start = ordered.partition_point(|(n, _)| n.as_str() < prefix.as_str());
        for (j, (cname, _)) in ordered[start..].iter().enumerate() {
            compiler.tick()?;
            if !cname.starts_with(&prefix) { break; }
            if cname.ends_with('>') {
                compiler.charge_alloc(core::mem::size_of::<RuleId>())?;
                compiler.module.proto_pool.push(RuleId(to_u32(start + j)?));
            }
        }
        let proto_len = to_u32(compiler.module.proto_pool.len() - proto_start as usize)?;
        compiler.emit_rule(RuleId(to_u32(i)?), name, prog, true, FirstSet::any_nullable(), proto_start, proto_len, None)?;
    }
    Ok(compiler.finish()?.0)
}

#[cfg(test)]
pub fn compile_grammar_map(grammar: &BTreeMap<String, Arc<RegexProgram>>, step_budget: &mut usize) -> Result<BytecodeModule, RegexRuntimeError> {
    compile_grammar_map_bounded(grammar, step_budget, usize::MAX)
}

/// Lowers a standalone [`RegexProgram`] into a 1-rule [`BytecodeModule`],
/// returning `(module, estimated_heap_bytes)` while bounding heap allocations
/// during bytecode compilation by `alloc_budget`.
pub fn compile_single_program_bounded_with_size(
    prog: &RegexProgram, rule_name: &str, step_budget: &mut usize, alloc_budget: Option<usize>,
) -> Result<(BytecodeModule, usize), RegexRuntimeError> {
    let map_est = rule_name
        .len()
        .saturating_add(core::mem::size_of::<(String, RuleId)>())
        .saturating_add(24);
    let init_bytes = map_est.saturating_add(core::mem::size_of::<RuleMeta>());
    if let Some(cap) = alloc_budget {
        if init_bytes > cap { return Err(RegexRuntimeError::OutputLimitExceeded(cap)); }
    }
    let mut name_to_id = BTreeMap::new();
    name_to_id.insert(rule_name.to_string(), RuleId(0));
    let mut compiler = Compiler::new(name_to_id, map_est, None, None, false, step_budget, 16, alloc_budget)?;
    compiler.charge_alloc(core::mem::size_of::<RuleMeta>())?;
    compiler.emit_rule(RuleId(0), rule_name, prog, false, FirstSet::any_nullable(), 0, 0, None)?;
    compiler.finish()
}

/// Lowers a standalone [`RegexProgram`] into a 1-rule [`BytecodeModule`],
/// bounding heap allocations during bytecode compilation by `alloc_budget`.
pub fn compile_single_program_bounded(
    prog: &RegexProgram, rule_name: &str, step_budget: &mut usize, alloc_budget: Option<usize>,
) -> Result<BytecodeModule, RegexRuntimeError> {
    Ok(compile_single_program_bounded_with_size(prog, rule_name, step_budget, alloc_budget)?.0)
}

#[cfg(test)]
pub fn compile_single_program(prog: &RegexProgram, rule_name: &str, step_budget: &mut usize) -> Result<BytecodeModule, RegexRuntimeError> {
    compile_single_program_bounded(prog, rule_name, step_budget, None)
}
