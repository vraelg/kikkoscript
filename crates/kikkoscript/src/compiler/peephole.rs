//! Symbolic bytecode buffer, Vaporization-safe peephole superinstruction pass,
//! and two-pass fixed-width little-endian emitter.
//!
//! All control-flow targets are represented as symbolic [`LabelId`]s until final
//! lowering, guaranteeing:
//! 1. The peephole pass NEVER fuses instructions across a jump landing site.
//! 2. `Opcode::Load` vs `Opcode::Move` remain strictly distinct (`LoadAddCon` vs
//!    `MoveAddCon`), preserving Vaporization FBIP CoW unique ownership.
//! 3. All `u32` jump targets and `spans` offsets are resolved exactly in two
//!    linear passes with zero backpatching drift.

use crate::{
    common::{lambda::Lambda, opcode::Opcode, Span, Data},
    compat::*,
    compiler::syntax::Syntax,
};

/// Whether a list-pattern length check matches an exact length or a prefix with spread.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum ListLenMatch {
    Exact,
    AtLeast,
}

impl ListLenMatch {
    #[inline]
    pub(super) const fn is_exact(self) -> bool {
        matches!(self, ListLenMatch::Exact)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct LabelId(pub u32);

#[derive(Debug, Clone)]
pub(super) enum IrOp {
    Label(LabelId),

    Con(u16),
    Del,
    Copy,
    Capture(u16),
    Save(u16),
    SaveCap(u16),
    Load(u16),
    Move(u16),
    LoadCap(u16),
    TakeCap(u16),
    Call,
    TailCall(u16),
    CallSelf,
    TailCallSelf(u16),
    CallN(u8),
    TailCallN(u8, u16),
    CallSelfN(u8),
    TailCallSelfN(u8, u16),
    Return(u16),
    Closure(u16),
    Handler,
    Effect,
    Tuple(u16),
    List(u16),
    Record(u16),
    RecordUpdate(u16),
    UnData,
    UnLabel,
    UnTuple(u16),
    UnList(u16),
    UnListSlice(u16),
    Field,
    FieldAt(u16, u16),
    UnRecord,
    Add,
    Sub,
    Concat,
    SeqConcat,
    Neg,
    Mul,
    Div,
    Rem,
    Pow,
    Equal,
    NotEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    Jump(LabelId),
    JumpIfFalse(LabelId),
    TryUnData(LabelId),
    TryUnLabel(LabelId),
    TryTupleLen(u16, LabelId),
    TryListLen(u16, ListLenMatch, LabelId),
    TryRecordField(LabelId),
    MatchFail,
    LoadSelf,
    InitRecGroup(Vec<u16>),
    Raise,
    Warn,
    Restart,
    IsCondition,
    IsRecord,
    Defer,
    EnterDeferScope,
    ExitDeferScope,
    #[allow(dead_code)]
    Noop,

    // Vaporization-safe superinstructions
    LoadAdd(u16, u16),
    LoadSub(u16, u16),
    MoveAdd(u16, u16),
    MoveSub(u16, u16),
    LoadAddCon(u16, u16),
    LoadSubCon(u16, u16),
    MoveAddCon(u16, u16),
    MoveSubCon(u16, u16),
    LoadJumpIfFalse(u16, LabelId),
    LoadConEqJump(u16, u16, LabelId),
    LoadConLtJump(u16, u16, LabelId),
    LoadConLeJump(u16, u16, LabelId),
    LoadConGtJump(u16, u16, LabelId),
    LoadConGeJump(u16, u16, LabelId),
    LoadField(u16, u16),
    LoadFieldAt(u16, u16, u16),
    TakeField(u16, u16),
    TakeFieldAt(u16, u16, u16),
}

impl IrOp {
    #[inline]
    fn byte_len(&self) -> usize {
        match self {
            IrOp::Label(_) => 0,
            IrOp::Del
            | IrOp::Copy
            | IrOp::Call
            | IrOp::CallSelf
            | IrOp::Handler
            | IrOp::Effect
            | IrOp::UnData
            | IrOp::UnLabel
            | IrOp::Field
            | IrOp::UnRecord
            | IrOp::Add
            | IrOp::Sub
            | IrOp::Concat
            | IrOp::SeqConcat
            | IrOp::Neg
            | IrOp::Mul
            | IrOp::Div
            | IrOp::Rem
            | IrOp::Pow
            | IrOp::Equal
            | IrOp::NotEqual
            | IrOp::Less
            | IrOp::Greater
            | IrOp::LessEqual
            | IrOp::GreaterEqual
            | IrOp::MatchFail
            | IrOp::LoadSelf
            | IrOp::Raise
            | IrOp::Warn
            | IrOp::Restart
            | IrOp::IsCondition
            | IrOp::IsRecord
            | IrOp::Defer
            | IrOp::EnterDeferScope
            | IrOp::ExitDeferScope
            | IrOp::Noop => 1,
            IrOp::CallN(_) | IrOp::CallSelfN(_) => 2,
            IrOp::Con(_)
            | IrOp::Capture(_)
            | IrOp::Save(_)
            | IrOp::SaveCap(_)
            | IrOp::Load(_)
            | IrOp::Move(_)
            | IrOp::LoadCap(_)
            | IrOp::TakeCap(_)
            | IrOp::Tuple(_)
            | IrOp::List(_)
            | IrOp::Record(_)
            | IrOp::RecordUpdate(_)
            | IrOp::UnTuple(_)
            | IrOp::UnList(_)
            | IrOp::UnListSlice(_)
            | IrOp::Return(_)
            | IrOp::TailCall(_)
            | IrOp::TailCallSelf(_)
            | IrOp::Closure(_) => 3,
            IrOp::TailCallN(_, _) | IrOp::TailCallSelfN(_, _) => 4,
            IrOp::Jump(_)
            | IrOp::JumpIfFalse(_)
            | IrOp::TryUnData(_)
            | IrOp::TryUnLabel(_)
            | IrOp::TryRecordField(_)
            | IrOp::FieldAt(_, _)
            | IrOp::LoadAdd(_, _)
            | IrOp::LoadSub(_, _)
            | IrOp::MoveAdd(_, _)
            | IrOp::MoveSub(_, _)
            | IrOp::LoadAddCon(_, _)
            | IrOp::LoadSubCon(_, _)
            | IrOp::MoveAddCon(_, _)
            | IrOp::MoveSubCon(_, _)
            | IrOp::LoadField(_, _)
            | IrOp::TakeField(_, _) => 5,
            IrOp::TryTupleLen(_, _)
            | IrOp::LoadJumpIfFalse(_, _)
            | IrOp::LoadFieldAt(_, _, _)
            | IrOp::TakeFieldAt(_, _, _) => 7,
            IrOp::TryListLen(_, _, _) => 8,
            IrOp::LoadConEqJump(_, _, _)
            | IrOp::LoadConLtJump(_, _, _)
            | IrOp::LoadConLeJump(_, _, _)
            | IrOp::LoadConGtJump(_, _, _)
            | IrOp::LoadConGeJump(_, _, _) => 9,
            IrOp::InitRecGroup(locals) => 3 + locals.len() * 2,
        }
    }
}

#[derive(Debug, Clone)]
struct IrInstr {
    op: IrOp,
    span: Option<Span>,
}

/// Symbolic bytecode builder for a single [`Lambda`].
#[derive(Debug, Default)]
pub(super) struct CodeBuf {
    ops: Vec<IrInstr>,
    pending_span: Option<Span>,
    next_label: u32,
}

impl CodeBuf {
    pub(super) fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub(super) fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.next_label);
        self.next_label += 1;
        id
    }

    #[inline]
    pub(super) fn mark_span(&mut self, span: &Span) {
        self.pending_span = Some(span.clone());
    }

    #[inline]
    pub(super) fn push(&mut self, op: IrOp) {
        let span = self.pending_span.take();
        self.ops.push(IrInstr { op, span });
    }

    #[inline]
    pub(super) fn bind_label(&mut self, label: LabelId) {
        // Labels never consume `pending_span` so the next real instruction
        // inherits the source span cleanly.
        self.ops.push(IrInstr {
            op: IrOp::Label(label),
            span: None,
        });
    }

    /// Runs a single linear Vaporization-safe peephole pass over `self.ops`,
    /// fusing hot local/constant arithmetic, comparison+branch, and field
    /// access sequences into superinstructions without ever crossing a
    /// [`IrOp::Label`] jump target.
    pub(super) fn optimize(&mut self, constants: &[Data]) {
        let src = core::mem::take(&mut self.ops);
        let len = src.len();
        let mut out = Vec::with_capacity(len);
        let mut i = 0usize;

        while i < len {
            // 4-instruction fused compare-and-branch window:
            //   Load(l); Con(c); {Equal|Less|LessEqual|Greater|GreaterEqual}; JumpIfFalse(t)
            if i + 3 < len {
                if let (IrOp::Load(l), IrOp::Con(c), IrOp::JumpIfFalse(t)) =
                    (&src[i].op, &src[i + 1].op, &src[i + 3].op)
                {
                    let fused = match &src[i + 2].op {
                        IrOp::Equal => Some(IrOp::LoadConEqJump(*l, *c, *t)),
                        IrOp::Less => Some(IrOp::LoadConLtJump(*l, *c, *t)),
                        IrOp::LessEqual => Some(IrOp::LoadConLeJump(*l, *c, *t)),
                        IrOp::Greater => Some(IrOp::LoadConGtJump(*l, *c, *t)),
                        IrOp::GreaterEqual => Some(IrOp::LoadConGeJump(*l, *c, *t)),
                        _ => None,
                    };
                    if let Some(op) = fused {
                        let span = src[i + 2]
                            .span
                            .clone()
                            .or_else(|| src[i + 3].span.clone())
                            .or_else(|| src[i].span.clone());
                        out.push(IrInstr { op, span });
                        i += 4;
                        continue;
                    }
                }
            }

            // 3-instruction fused arithmetic / field window:
            if i + 2 < len {
                let fused = match (&src[i].op, &src[i + 1].op, &src[i + 2].op) {
                    (IrOp::Load(a), IrOp::Load(b), IrOp::Add) => Some(IrOp::LoadAdd(*a, *b)),
                    (IrOp::Load(a), IrOp::Load(b), IrOp::Sub) => Some(IrOp::LoadSub(*a, *b)),
                    (IrOp::Move(a), IrOp::Move(b), IrOp::Add) => Some(IrOp::MoveAdd(*a, *b)),
                    (IrOp::Move(a), IrOp::Move(b), IrOp::Sub) => Some(IrOp::MoveSub(*a, *b)),
                    (IrOp::Load(l), IrOp::Con(c), IrOp::Add) => Some(IrOp::LoadAddCon(*l, *c)),
                    (IrOp::Load(l), IrOp::Con(c), IrOp::Sub) => Some(IrOp::LoadSubCon(*l, *c)),
                    (IrOp::Move(l), IrOp::Con(c), IrOp::Add) => Some(IrOp::MoveAddCon(*l, *c)),
                    (IrOp::Move(l), IrOp::Con(c), IrOp::Sub) => Some(IrOp::MoveSubCon(*l, *c)),
                    (IrOp::Load(l), IrOp::Con(key_con), IrOp::Field)
                        if matches!(constants.get(*key_con as usize), Some(Data::String(_))) =>
                    {
                        Some(IrOp::LoadField(*l, *key_con))
                    }
                    _ => None,
                };
                if let Some(op) = fused {
                    let span = src[i + 2]
                        .span
                        .clone()
                        .or_else(|| src[i + 1].span.clone())
                        .or_else(|| src[i].span.clone());
                    out.push(IrInstr { op, span });
                    i += 3;
                    continue;
                }
            }

            // 2-instruction fused branch / guarded field window:
            if i + 1 < len {
                let fused = match (&src[i].op, &src[i + 1].op) {
                    (IrOp::Load(l), IrOp::JumpIfFalse(t)) => Some(IrOp::LoadJumpIfFalse(*l, *t)),
                    (IrOp::Load(l), IrOp::FieldAt(slot, key_con)) => {
                        Some(IrOp::LoadFieldAt(*l, *slot, *key_con))
                    }
                    _ => None,
                };
                if let Some(op) = fused {
                    let span = src[i + 1].span.clone().or_else(|| src[i].span.clone());
                    out.push(IrInstr { op, span });
                    i += 2;
                    continue;
                }
            }

            out.push(src[i].clone());
            i += 1;
        }

        self.ops = out;
    }

    /// Lowers the symbolic instruction stream into fixed-width little-endian
    /// bytecode and monotonically sorted source spans on `lambda`.
    pub(super) fn lower_into(self, lambda: &mut Lambda) -> Result<(), Syntax> {
        let mut label_offsets: Vec<u32> = vec![0; self.next_label as usize];
        let mut pc = 0usize;
        for instr in &self.ops {
            if let IrOp::Label(id) = instr.op {
                label_offsets[id.0 as usize] = u32::try_from(pc).map_err(|_| {
                    Syntax::error_no_note("Compiled bytecode chunk exceeds 4 GiB limit")
                })?;
            } else {
                pc = pc.checked_add(instr.op.byte_len()).ok_or_else(|| {
                    Syntax::error_no_note("Compiled bytecode chunk size overflow")
                })?;
            }
        }
        if pc > u32::MAX as usize {
            return Err(Syntax::error_no_note(
                "Compiled bytecode chunk exceeds 4 GiB limit",
            ));
        }

        lambda.code.reserve(pc);
        for instr in self.ops {
            if let IrOp::Label(_) = instr.op {
                continue;
            }
            if let Some(sp) = instr.span {
                let cur_offset = lambda.code.len();
                let replace_same_offset = lambda
                    .spans
                    .last()
                    .is_some_and(|(prev_off, _)| *prev_off == cur_offset);
                if replace_same_offset {
                    lambda.spans.last_mut().unwrap().1 = sp;
                } else {
                    lambda.spans.push((cur_offset, sp));
                }
            }
            match instr.op {
                IrOp::Label(_) => unreachable!(),
                IrOp::Con(c) => {
                    lambda.emit(Opcode::Con);
                    lambda.emit_u16(c);
                }
                IrOp::Del => lambda.emit(Opcode::Del),
                IrOp::Copy => lambda.emit(Opcode::Copy),
                IrOp::Capture(l) => {
                    lambda.emit(Opcode::Capture);
                    lambda.emit_u16(l);
                }
                IrOp::Save(l) => {
                    lambda.emit(Opcode::Save);
                    lambda.emit_u16(l);
                }
                IrOp::SaveCap(c) => {
                    lambda.emit(Opcode::SaveCap);
                    lambda.emit_u16(c);
                }
                IrOp::Load(l) => {
                    lambda.emit(Opcode::Load);
                    lambda.emit_u16(l);
                }
                IrOp::Move(l) => {
                    lambda.emit(Opcode::Move);
                    lambda.emit_u16(l);
                }
                IrOp::LoadCap(c) => {
                    lambda.emit(Opcode::LoadCap);
                    lambda.emit_u16(c);
                }
                IrOp::TakeCap(c) => {
                    lambda.emit(Opcode::TakeCap);
                    lambda.emit_u16(c);
                }
                IrOp::Call => lambda.emit(Opcode::Call),
                IrOp::TailCall(locals) => {
                    lambda.emit(Opcode::TailCall);
                    lambda.emit_u16(locals);
                }
                IrOp::CallSelf => lambda.emit(Opcode::CallSelf),
                IrOp::TailCallSelf(locals) => {
                    lambda.emit(Opcode::TailCallSelf);
                    lambda.emit_u16(locals);
                }
                IrOp::CallN(argc) => {
                    lambda.emit(Opcode::CallN);
                    lambda.emit_u8(argc);
                }
                IrOp::TailCallN(argc, locals) => {
                    lambda.emit(Opcode::TailCallN);
                    lambda.emit_u8(argc);
                    lambda.emit_u16(locals);
                }
                IrOp::CallSelfN(argc) => {
                    lambda.emit(Opcode::CallSelfN);
                    lambda.emit_u8(argc);
                }
                IrOp::TailCallSelfN(argc, locals) => {
                    lambda.emit(Opcode::TailCallSelfN);
                    lambda.emit_u8(argc);
                    lambda.emit_u16(locals);
                }
                IrOp::Return(locals) => {
                    lambda.emit(Opcode::Return);
                    lambda.emit_u16(locals);
                }
                IrOp::Closure(c) => {
                    lambda.emit(Opcode::Closure);
                    lambda.emit_u16(c);
                }
                IrOp::Handler => lambda.emit(Opcode::Handler),
                IrOp::Effect => lambda.emit(Opcode::Effect),
                IrOp::Tuple(n) => {
                    lambda.emit(Opcode::Tuple);
                    lambda.emit_u16(n);
                }
                IrOp::List(n) => {
                    lambda.emit(Opcode::List);
                    lambda.emit_u16(n);
                }
                IrOp::Record(n) => {
                    lambda.emit(Opcode::Record);
                    lambda.emit_u16(n);
                }
                IrOp::RecordUpdate(n) => {
                    lambda.emit(Opcode::RecordUpdate);
                    lambda.emit_u16(n);
                }
                IrOp::UnData => lambda.emit(Opcode::UnData),
                IrOp::UnLabel => lambda.emit(Opcode::UnLabel),
                IrOp::UnTuple(i) => {
                    lambda.emit(Opcode::UnTuple);
                    lambda.emit_u16(i);
                }
                IrOp::UnList(i) => {
                    lambda.emit(Opcode::UnList);
                    lambda.emit_u16(i);
                }
                IrOp::UnListSlice(i) => {
                    lambda.emit(Opcode::UnListSlice);
                    lambda.emit_u16(i);
                }
                IrOp::Field => lambda.emit(Opcode::Field),
                IrOp::FieldAt(slot, key_con) => {
                    lambda.emit(Opcode::FieldAt);
                    lambda.emit_u16(slot);
                    lambda.emit_u16(key_con);
                }
                IrOp::UnRecord => lambda.emit(Opcode::UnRecord),
                IrOp::Add => lambda.emit(Opcode::Add),
                IrOp::Sub => lambda.emit(Opcode::Sub),
                IrOp::Concat => lambda.emit(Opcode::Concat),
                IrOp::SeqConcat => lambda.emit(Opcode::SeqConcat),
                IrOp::Neg => lambda.emit(Opcode::Neg),
                IrOp::Mul => lambda.emit(Opcode::Mul),
                IrOp::Div => lambda.emit(Opcode::Div),
                IrOp::Rem => lambda.emit(Opcode::Rem),
                IrOp::Pow => lambda.emit(Opcode::Pow),
                IrOp::Equal => lambda.emit(Opcode::Equal),
                IrOp::NotEqual => lambda.emit(Opcode::NotEqual),
                IrOp::Less => lambda.emit(Opcode::Less),
                IrOp::Greater => lambda.emit(Opcode::Greater),
                IrOp::LessEqual => lambda.emit(Opcode::LessEqual),
                IrOp::GreaterEqual => lambda.emit(Opcode::GreaterEqual),
                IrOp::Jump(lbl) => {
                    lambda.emit(Opcode::Jump);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::JumpIfFalse(lbl) => {
                    lambda.emit(Opcode::JumpIfFalse);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::TryUnData(lbl) => {
                    lambda.emit(Opcode::TryUnData);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::TryUnLabel(lbl) => {
                    lambda.emit(Opcode::TryUnLabel);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::TryTupleLen(len, lbl) => {
                    lambda.emit(Opcode::TryTupleLen);
                    lambda.emit_u16(len);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::TryListLen(len, mode, lbl) => {
                    lambda.emit(Opcode::TryListLen);
                    lambda.emit_u16(len);
                    lambda.emit_u8(u8::from(mode.is_exact()));
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::TryRecordField(lbl) => {
                    lambda.emit(Opcode::TryRecordField);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::MatchFail => lambda.emit(Opcode::MatchFail),
                IrOp::LoadSelf => lambda.emit(Opcode::LoadSelf),
                IrOp::InitRecGroup(locals) => {
                    lambda.emit(Opcode::InitRecGroup);
                    lambda.emit_u16(locals.len() as u16);
                    for l in locals {
                        lambda.emit_u16(l);
                    }
                }
                IrOp::Raise => lambda.emit(Opcode::Raise),
                IrOp::Warn => lambda.emit(Opcode::Warn),
                IrOp::Restart => lambda.emit(Opcode::Restart),
                IrOp::IsCondition => lambda.emit(Opcode::IsCondition),
                IrOp::IsRecord => lambda.emit(Opcode::IsRecord),
                IrOp::Defer => lambda.emit(Opcode::Defer),
                IrOp::EnterDeferScope => lambda.emit(Opcode::EnterDeferScope),
                IrOp::ExitDeferScope => lambda.emit(Opcode::ExitDeferScope),
                IrOp::Noop => lambda.emit(Opcode::Noop),
                IrOp::LoadAdd(a, b) => {
                    lambda.emit(Opcode::LoadAdd);
                    lambda.emit_u16(a);
                    lambda.emit_u16(b);
                }
                IrOp::LoadSub(a, b) => {
                    lambda.emit(Opcode::LoadSub);
                    lambda.emit_u16(a);
                    lambda.emit_u16(b);
                }
                IrOp::MoveAdd(a, b) => {
                    lambda.emit(Opcode::MoveAdd);
                    lambda.emit_u16(a);
                    lambda.emit_u16(b);
                }
                IrOp::MoveSub(a, b) => {
                    lambda.emit(Opcode::MoveSub);
                    lambda.emit_u16(a);
                    lambda.emit_u16(b);
                }
                IrOp::LoadAddCon(l, c) => {
                    lambda.emit(Opcode::LoadAddCon);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                }
                IrOp::LoadSubCon(l, c) => {
                    lambda.emit(Opcode::LoadSubCon);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                }
                IrOp::MoveAddCon(l, c) => {
                    lambda.emit(Opcode::MoveAddCon);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                }
                IrOp::MoveSubCon(l, c) => {
                    lambda.emit(Opcode::MoveSubCon);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                }
                IrOp::LoadJumpIfFalse(l, lbl) => {
                    lambda.emit(Opcode::LoadJumpIfFalse);
                    lambda.emit_u16(l);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadConEqJump(l, c, lbl) => {
                    lambda.emit(Opcode::LoadConEqJump);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadConLtJump(l, c, lbl) => {
                    lambda.emit(Opcode::LoadConLtJump);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadConLeJump(l, c, lbl) => {
                    lambda.emit(Opcode::LoadConLeJump);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadConGtJump(l, c, lbl) => {
                    lambda.emit(Opcode::LoadConGtJump);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadConGeJump(l, c, lbl) => {
                    lambda.emit(Opcode::LoadConGeJump);
                    lambda.emit_u16(l);
                    lambda.emit_u16(c);
                    lambda.emit_u32(label_offsets[lbl.0 as usize]);
                }
                IrOp::LoadField(l, k) => {
                    lambda.emit(Opcode::LoadField);
                    lambda.emit_u16(l);
                    lambda.emit_u16(k);
                }
                IrOp::LoadFieldAt(l, s, k) => {
                    lambda.emit(Opcode::LoadFieldAt);
                    lambda.emit_u16(l);
                    lambda.emit_u16(s);
                    lambda.emit_u16(k);
                }
                IrOp::TakeField(l, k) => {
                    lambda.emit(Opcode::TakeField);
                    lambda.emit_u16(l);
                    lambda.emit_u16(k);
                }
                IrOp::TakeFieldAt(l, s, k) => {
                    lambda.emit(Opcode::TakeFieldAt);
                    lambda.emit_u16(l);
                    lambda.emit_u16(s);
                    lambda.emit_u16(k);
                }
            }
        }
        debug_assert_eq!(lambda.code.len(), pc);
        Ok(())
    }
}
