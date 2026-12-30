use alloc::{
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::fmt;

use crate::{
    data::Data,
    error::{BytecodeError, VerifyError},
    opcode::Opcode,
    span::Span,
};

type FrameVerifyResult = (usize, Vec<Arc<Lambda>>, Vec<Arc<Lambda>>);

/// Maximum number of local slots, constants, captures, or collection elements
/// addressable by 16-bit fixed-width bytecode operands (`u16::MAX`).
pub const MAX_LAMBDA_DECLS: usize = u16::MAX as usize;

/// Represents a variable visible in the current scope.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Captured {
    /// The index on the stack if the variable is local to the current scope.
    Local(usize),
    /// The index of the upvalue in the enclosing scope.
    Nonlocal(usize),
}

/// Budget error returned by [`Lambda::mutated_locals_budgeted_with_mem`] and
/// [`Lambda::mutated_captures_budgeted_with_mem`] before exceeding configured
/// step or transient byte caps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutScanBudgetErr {
    StepBudget,
    MemoryBudget,
}

#[inline]
fn debit_scan_bytes(rem_bytes: &mut usize, bytes: usize) -> Result<(), MutScanBudgetErr> {
    if bytes > *rem_bytes {
        *rem_bytes = 0;
        return Err(MutScanBudgetErr::MemoryBudget);
    }
    *rem_bytes -= bytes;
    Ok(())
}

/// Represents a single interpretable chunk of bytecode,
/// think a function.
#[derive(Debug, Clone)]
pub struct Lambda {
    /// Number of variables declared in this scope.
    pub decls: usize,
    /// Calling arity: `0` for root script chunks, `1..=255` for callable lambdas.
    pub arity: u16,
    /// Fixed-width little-endian bytecode stream.
    pub code: Vec<u8>,
    /// Each usize indexes the bytecode op that begins each line.
    pub spans: Vec<(usize, Span)>,
    /// Constant pool indexed by `u16` operands.
    pub constants: Vec<Data>,
    /// List of positions of locals in the scope where this lambda is defined,
    /// indexes must be guaranteed to be data on the heap.
    pub captures: Vec<Captured>,
}

impl PartialEq for Lambda {
    fn eq(&self, other: &Self) -> bool {
        self.decls == other.decls
            && self.arity == other.arity
            && self.code == other.code
            && self.captures == other.captures
            && self.constants == other.constants
    }
}

impl Eq for Lambda {}

impl Ord for Lambda {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.decls
            .cmp(&other.decls)
            .then_with(|| self.arity.cmp(&other.arity))
            .then_with(|| self.code.cmp(&other.code))
            .then_with(|| self.captures.cmp(&other.captures))
            .then_with(|| self.constants.cmp(&other.constants))
    }
}

impl PartialOrd for Lambda {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Lambda {
    /// Creates a new empty root `Lambda` (`arity = 0`) to be filled.
    pub fn empty() -> Lambda {
        Lambda {
            decls: 0,
            arity: 0,
            code: vec![],
            spans: vec![],
            constants: vec![],
            captures: vec![],
        }
    }

    /// Creates a new empty callable `Lambda` with the given calling `arity`
    /// (`1..=255`).
    pub fn with_arity(arity: u16) -> Lambda {
        Lambda {
            decls: 0,
            arity,
            code: vec![],
            spans: vec![],
            constants: vec![],
            captures: vec![],
        }
    }

    /// Safely reads a `u8` operand at byte `offset`.
    #[inline]
    pub fn read_u8_at(&self, offset: usize) -> Option<u8> {
        self.code.get(offset).copied()
    }

    /// Safely reads a little-endian `u16` operand at byte `offset`.
    #[inline]
    pub fn read_u16_at(&self, offset: usize) -> Option<u16> {
        let end = offset.checked_add(2)?;
        let s = self.code.get(offset..end)?;
        Some(u16::from_le_bytes([s[0], s[1]]))
    }

    /// Safely reads a little-endian `u32` operand at byte `offset`.
    #[inline]
    pub fn read_u32_at(&self, offset: usize) -> Option<u32> {
        let end = offset.checked_add(4)?;
        let s = self.code.get(offset..end)?;
        Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    /// Single-source instruction decoder: decodes the opcode at `pc` and
    /// computes `next_pc` in O(1) time, returning `None` if `pc` is out of
    /// bounds, the opcode byte is invalid, or the instruction's fixed/variable
    /// operand bytes extend past `self.code.len()`.
    #[inline]
    pub fn decode_instr_at(&self, pc: usize) -> Option<(Opcode, usize)> {
        let byte = *self.code.get(pc)?;
        let opcode = Opcode::from_byte_safe(byte)?;
        if let Some(op_bytes) = opcode.fixed_operand_bytes() {
            let next_pc = pc.checked_add(1)?.checked_add(op_bytes)?;
            if next_pc > self.code.len() {
                return None;
            }
            Some((opcode, next_pc))
        } else {
            // Sole variable-length opcode: InitRecGroup(count: u16, locals: [u16; count]).
            let count = self.read_u16_at(pc.checked_add(1)?)? as usize;
            let payload = count.checked_mul(2)?;
            let next_pc = pc.checked_add(3)?.checked_add(payload)?;
            if next_pc > self.code.len() {
                return None;
            }
            Some((opcode, next_pc))
        }
    }

    /// Statically verifies bytecode safety by decoding every instruction,
    /// validating all operand bounds, jump-target alignment, closure capture
    /// indices against the enclosing frame, and running a full control-flow
    /// graph (CFG) stack-height analysis recursively across all nested
    /// `Data::Lambda` constants.
    ///
    /// Returns `Ok(max_stack_height)` when valid, or `Err(reason)` describing
    /// Verifies a root bytecode chunk (entry stack height 0, plus all nested
    /// child lambdas) including VM-internal load-time superinstructions,
    /// returning the maximum operand stack height or an error describing
    /// the exact bytecode or stack-height invariant violation.
    pub fn verify_detailed(&self) -> Result<usize, VerifyError> {
        self.verify_graph(true, None, true).map_err(VerifyError::new)
    }

    /// Verifies a root bytecode chunk strictly against the **normative portable
    /// Core `.kkb` ISA**, rejecting any interpreter-internal peephole
    /// superinstruction (`Opcode::is_vm_superinstruction`) anywhere in the
    /// lambda graph.
    pub fn verify_portable_core(&self) -> Result<usize, VerifyError> {
        self.verify_graph(true, None, false)
            .map_err(VerifyError::new)
    }

    /// Like [`Lambda::verify_detailed`], skipping descent into any zero-capture
    /// callable child [`Arc<Lambda>`] whose raw pointer is already present in
    /// `known_verified` (used by the module linker to avoid re-verifying
    /// pre-verified cached stdlib/prelude module graphs on every link).
    pub fn verify_detailed_skipping(
        &self,
        known_verified: &alloc::collections::BTreeSet<usize>,
    ) -> Result<usize, VerifyError> {
        self.verify_graph(true, Some(known_verified), true)
            .map_err(VerifyError::new)
    }

    /// Verifies a standalone callable [`Closure`](crate::closure::Closure)'s
    /// bytecode (entry stack height `self.arity`, matching captured upvalue
    /// count `captures_len`, plus all nested child lambdas).
    pub fn verify_callable_detailed(&self, captures_len: usize) -> Result<usize, VerifyError> {
        if self.captures.len() != captures_len {
            return Err(VerifyError::new(alloc::format!(
                "closure expects {} capture(s), but runtime closure holds {}",
                self.captures.len(),
                captures_len
            )));
        }
        self.verify_graph(false, None, true)
            .map_err(VerifyError::new)
    }

    /// Like [`Lambda::verify_callable_detailed`], skipping descent into any
    /// zero-capture callable child [`Arc<Lambda>`] present in `known_verified`.
    pub fn verify_callable_detailed_skipping(
        &self,
        captures_len: usize,
        known_verified: &alloc::collections::BTreeSet<usize>,
    ) -> Result<usize, VerifyError> {
        if self.captures.len() != captures_len {
            return Err(VerifyError::new(alloc::format!(
                "closure expects {} capture(s), but runtime closure holds {}",
                self.captures.len(),
                captures_len
            )));
        }
        self.verify_graph(false, Some(known_verified), true)
            .map_err(VerifyError::new)
    }

    /// Verifies a standalone callable [`Closure`](crate::closure::Closure)'s
    /// bytecode together with its runtime `partial_args` count.
    pub fn verify_closure_detailed(
        &self,
        captures_len: usize,
        partial_args_len: usize,
    ) -> Result<usize, VerifyError> {
        if self.arity == 0 || partial_args_len >= self.arity as usize {
            return Err(VerifyError::new(alloc::format!(
                "closure holds {} partial arg(s), which must be strictly less than arity {}",
                partial_args_len, self.arity
            )));
        }
        self.verify_callable_detailed(captures_len)
    }

    fn verify_graph(
        &self,
        root_is_script: bool,
        known_verified: Option<&alloc::collections::BTreeSet<usize>>,
        allow_vm_superinstructions: bool,
    ) -> Result<usize, String> {
        use alloc::collections::BTreeSet;
        type ParentShape = Option<(usize, usize)>;
        type WorkItem = (Arc<Lambda>, bool, ParentShape);
        type SeenKey = (usize, bool, ParentShape);
        let mut worklist: Vec<WorkItem> = Vec::new();
        let mut seen: BTreeSet<SeenKey> = BTreeSet::new();

        let (root_max, root_closure_kids, root_standalone_kids) =
            self.verify_single_frame(root_is_script, None, allow_vm_superinstructions)?;
        seen.insert((core::ptr::from_ref(self) as usize, root_is_script, None));
        let root_parent = Some((self.decls, self.captures.len()));
        for child in root_closure_kids {
            worklist.push((child, false, root_parent));
        }
        for child in root_standalone_kids {
            worklist.push((child, false, None));
        }

        while let Some((frame, is_root, parent)) = worklist.pop() {
            let ptr = Arc::as_ptr(&frame) as usize;
            if let Some(known) = known_verified {
                if !is_root && frame.captures.is_empty() && known.contains(&ptr) {
                    continue;
                }
            }
            let key = (ptr, is_root, parent);
            if !seen.insert(key) {
                continue;
            }
            let (_, closure_kids, standalone_kids) =
                frame.verify_single_frame(is_root, parent, allow_vm_superinstructions)?;
            let next_parent = Some((frame.decls, frame.captures.len()));
            for child in closure_kids {
                worklist.push((child, false, next_parent));
            }
            for child in standalone_kids {
                worklist.push((child, false, None));
            }
        }
        Ok(root_max)
    }

    /// Boolean convenience wrapper around [`Lambda::verify_detailed`].
    pub fn verify(&self) -> bool {
        self.verify_detailed().is_ok()
    }

    fn verify_single_frame(
        &self,
        is_root: bool,
        parent: Option<(usize, usize)>,
        allow_vm_superinstructions: bool,
    ) -> Result<FrameVerifyResult, String> {
        use alloc::collections::BTreeSet;

        if self.code.len() >= u32::MAX as usize {
            return Err(alloc::format!(
                "lambda bytecode length {} exceeds maximum verifier limit",
                self.code.len()
            ));
        }
        if self.decls > MAX_LAMBDA_DECLS {
            return Err(alloc::format!(
                "lambda declares {} local slots, exceeding maximum {}",
                self.decls, MAX_LAMBDA_DECLS
            ));
        }
        if self.constants.len() > MAX_LAMBDA_DECLS {
            return Err(alloc::format!(
                "lambda declares {} constants, exceeding maximum {}",
                self.constants.len(),
                MAX_LAMBDA_DECLS
            ));
        }
        if self.captures.len() > MAX_LAMBDA_DECLS {
            return Err(alloc::format!(
                "lambda declares {} captures, exceeding maximum {}",
                self.captures.len(),
                MAX_LAMBDA_DECLS
            ));
        }
        if is_root {
            if self.arity != 0 {
                return Err(alloc::format!(
                    "root lambda must have arity 0, found {}",
                    self.arity
                ));
            }
        } else if self.arity == 0 || self.arity > 255 {
            return Err(alloc::format!(
                "callable lambda must have arity in 1..=255, found {}",
                self.arity
            ));
        }

        // Validate every capture against the enclosing lambda frame when nested.
        if let Some((parent_decls, parent_caps)) = parent {
            for (c_idx, cap) in self.captures.iter().enumerate() {
                match *cap {
                    Captured::Local(local_idx) => {
                        if local_idx >= parent_decls {
                            return Err(alloc::format!(
                                "closure capture {} references local {} out of parent decls {}",
                                c_idx, local_idx, parent_decls
                            ));
                        }
                    }
                    Captured::Nonlocal(up_idx) => {
                        if up_idx >= parent_caps {
                            return Err(alloc::format!(
                                "closure capture {} references nonlocal {} out of parent captures {}",
                                c_idx, up_idx, parent_caps
                            ));
                        }
                    }
                }
            }
        } else if is_root && !self.captures.is_empty() {
            return Err(alloc::format!(
                "root lambda cannot declare {} capture(s)",
                self.captures.len()
            ));
        }

        // Pass 1: Decode every instruction via the single-source decoder,
        // verify operand bounds, record valid instruction boundaries in a flat
        // pc-indexed table, and collect CFG edges.
        #[derive(Clone, Copy)]
        struct DecodedOp {
            pc: usize,
            opcode: Opcode,
            next_pc: usize,
            op1: usize,
            op2: usize,
            jump_target: Option<usize>,
        }

        const INVALID_INSTR: u32 = u32::MAX;
        let code_len = self.code.len();
        let mut pc_to_instr: Vec<u32> = alloc::vec![INVALID_INSTR; code_len + 1];
        let mut instrs: Vec<DecodedOp> = Vec::with_capacity((code_len / 2).max(4));
        let mut jump_targets: Vec<(usize, usize)> = Vec::new();
        let mut closure_children: Vec<usize> = Vec::new();

        let check_local = |slot: usize, opcode: Opcode, op_pc: usize| -> Result<(), String> {
            if slot >= self.decls {
                Err(alloc::format!(
                    "local operand {} out of bounds (decls {}) for {:?} at pc {}",
                    slot, self.decls, opcode, op_pc
                ))
            } else {
                Ok(())
            }
        };
        let check_const = |idx: usize, opcode: Opcode, op_pc: usize| -> Result<(), String> {
            if idx >= self.constants.len() {
                Err(alloc::format!(
                    "constant operand {} out of bounds (len {}) for {:?} at pc {}",
                    idx,
                    self.constants.len(),
                    opcode,
                    op_pc
                ))
            } else {
                Ok(())
            }
        };
        let check_str_const = |idx: usize, opcode: Opcode, op_pc: usize| -> Result<(), String> {
            if !matches!(self.constants.get(idx), Some(Data::String(_))) {
                Err(alloc::format!(
                    "{:?} key constant {} at pc {} does not point to Data::String",
                    opcode, idx, op_pc
                ))
            } else {
                Ok(())
            }
        };
        let check_target = |target: usize, opcode: Opcode, op_pc: usize| -> Result<(), String> {
            if target > self.code.len() {
                Err(alloc::format!(
                    "out-of-bounds jump target {} for {:?} at pc {}",
                    target, opcode, op_pc
                ))
            } else {
                Ok(())
            }
        };

        let read_u8 = |offset: usize, opcode: Opcode, op_pc: usize| -> Result<u8, String> {
            self.read_u8_at(offset).ok_or_else(|| {
                alloc::format!("truncated u8 operand for {:?} at pc {}", opcode, op_pc)
            })
        };
        let read_u16 = |offset: usize, opcode: Opcode, op_pc: usize| -> Result<usize, String> {
            self.read_u16_at(offset).map(usize::from).ok_or_else(|| {
                alloc::format!("truncated u16 operand for {:?} at pc {}", opcode, op_pc)
            })
        };
        let read_u32 = |offset: usize, opcode: Opcode, op_pc: usize| -> Result<usize, String> {
            self.read_u32_at(offset)
                .map(|v| v as usize)
                .ok_or_else(|| {
                    alloc::format!("truncated u32 operand for {:?} at pc {}", opcode, op_pc)
                })
        };

        let mut index = 0usize;
        while index < code_len {
            let op_pc = index;
            let instr_idx = instrs.len() as u32;
            pc_to_instr[op_pc] = instr_idx;
            let Some((opcode, next_pc)) = self.decode_instr_at(op_pc) else {
                return Err(alloc::format!(
                    "invalid or truncated instruction (byte {}) at pc {}",
                    self.code[op_pc], op_pc
                ));
            };
            if !allow_vm_superinstructions && opcode.is_vm_superinstruction() {
                return Err(alloc::format!(
                    "VM-internal superinstruction {:?} at pc {} is forbidden in portable .kkb core ISA",
                    opcode, op_pc
                ));
            }

            let mut op1 = 0usize;
            let mut op2 = 0usize;
            let mut jump_target = None;

            match opcode {
                // 0-byte operands
                Opcode::NotInit
                | Opcode::Del
                | Opcode::Copy
                | Opcode::Call
                | Opcode::CallSelf
                | Opcode::Handler
                | Opcode::Effect
                | Opcode::UnData
                | Opcode::UnLabel
                | Opcode::Field
                | Opcode::UnRecord
                | Opcode::Add
                | Opcode::Sub
                | Opcode::Neg
                | Opcode::Concat
                | Opcode::SeqConcat
                | Opcode::Mul
                | Opcode::Div
                | Opcode::Rem
                | Opcode::Pow
                | Opcode::Equal
                | Opcode::NotEqual
                | Opcode::Less
                | Opcode::Greater
                | Opcode::LessEqual
                | Opcode::GreaterEqual
                | Opcode::MatchFail
                | Opcode::LoadSelf
                | Opcode::Raise
                | Opcode::Warn
                | Opcode::Restart
                | Opcode::IsCondition
                | Opcode::Defer
                | Opcode::EnterDeferScope
                | Opcode::ExitDeferScope
                | Opcode::IsRecord
                | Opcode::Noop => {}

                // 1-byte u8 argc
                Opcode::CallN | Opcode::CallSelfN => {
                    let argc = read_u8(op_pc + 1, opcode, op_pc)? as usize;
                    if argc == 0 {
                        return Err(alloc::format!(
                            "{:?} argc must be >= 1 at pc {}",
                            opcode, op_pc
                        ));
                    }
                    op1 = argc;
                }

                // 2-byte u16 LE operand
                Opcode::Con => {
                    let c = read_u16(op_pc + 1, opcode, op_pc)?;
                    check_const(c, opcode, op_pc)?;
                    if let Some(Data::Lambda(child)) = self.constants.get(c) {
                        if !child.captures.is_empty() {
                            return Err(alloc::format!(
                                "Con operand {} at pc {} references a Data::Lambda with {} captures",
                                c,
                                op_pc,
                                child.captures.len()
                            ));
                        }
                        closure_children.push(c);
                    }
                    op1 = c;
                }
                Opcode::Closure => {
                    let c = read_u16(op_pc + 1, opcode, op_pc)?;
                    if !matches!(self.constants.get(c), Some(Data::Lambda(_))) {
                        return Err(alloc::format!(
                            "Closure operand {} at pc {} does not point to Data::Lambda",
                            c, op_pc
                        ));
                    }
                    closure_children.push(c);
                    op1 = c;
                }
                Opcode::Capture | Opcode::Save | Opcode::Load | Opcode::Move => {
                    let slot = read_u16(op_pc + 1, opcode, op_pc)?;
                    check_local(slot, opcode, op_pc)?;
                    op1 = slot;
                }
                Opcode::SaveCap | Opcode::LoadCap | Opcode::TakeCap => {
                    let cap = read_u16(op_pc + 1, opcode, op_pc)?;
                    if cap >= self.captures.len() {
                        return Err(alloc::format!(
                            "capture operand {} out of bounds (len {}) for {:?} at pc {}",
                            cap,
                            self.captures.len(),
                            opcode,
                            op_pc
                        ));
                    }
                    op1 = cap;
                }
                Opcode::Return | Opcode::TailCall | Opcode::TailCallSelf => {
                    let locals = read_u16(op_pc + 1, opcode, op_pc)?;
                    op1 = locals;
                }
                Opcode::Tuple
                | Opcode::List
                | Opcode::Record
                | Opcode::RecordUpdate
                | Opcode::UnTuple
                | Opcode::UnList
                | Opcode::UnListSlice => {
                    op1 = read_u16(op_pc + 1, opcode, op_pc)?;
                }

                // 3-byte (argc: u8, locals: u16)
                Opcode::TailCallN | Opcode::TailCallSelfN => {
                    let argc = read_u8(op_pc + 1, opcode, op_pc)? as usize;
                    if argc == 0 {
                        return Err(alloc::format!(
                            "{:?} argc must be >= 1 at pc {}",
                            opcode, op_pc
                        ));
                    }
                    let locals = read_u16(op_pc + 2, opcode, op_pc)?;
                    op1 = argc;
                    op2 = locals;
                }

                // 4-byte u32 jump target
                Opcode::Jump
                | Opcode::JumpIfFalse
                | Opcode::TryUnData
                | Opcode::TryUnLabel
                | Opcode::TryRecordField => {
                    let target = read_u32(op_pc + 1, opcode, op_pc)?;
                    check_target(target, opcode, op_pc)?;
                    jump_targets.push((op_pc, target));
                    jump_target = Some(target);
                }

                // 4-byte (u16, u16)
                Opcode::FieldAt => {
                    let slot = read_u16(op_pc + 1, opcode, op_pc)?;
                    let key_con = read_u16(op_pc + 3, opcode, op_pc)?;
                    check_str_const(key_con, opcode, op_pc)?;
                    op1 = slot;
                    op2 = key_con;
                }
                Opcode::LoadAdd | Opcode::LoadSub | Opcode::MoveAdd | Opcode::MoveSub => {
                    let a = read_u16(op_pc + 1, opcode, op_pc)?;
                    let b = read_u16(op_pc + 3, opcode, op_pc)?;
                    check_local(a, opcode, op_pc)?;
                    check_local(b, opcode, op_pc)?;
                    op1 = a;
                    op2 = b;
                }
                Opcode::LoadAddCon
                | Opcode::LoadSubCon
                | Opcode::MoveAddCon
                | Opcode::MoveSubCon => {
                    let local = read_u16(op_pc + 1, opcode, op_pc)?;
                    let con = read_u16(op_pc + 3, opcode, op_pc)?;
                    check_local(local, opcode, op_pc)?;
                    check_const(con, opcode, op_pc)?;
                    op1 = local;
                    op2 = con;
                }
                Opcode::LoadField | Opcode::TakeField => {
                    let local = read_u16(op_pc + 1, opcode, op_pc)?;
                    let key_con = read_u16(op_pc + 3, opcode, op_pc)?;
                    check_local(local, opcode, op_pc)?;
                    check_str_const(key_con, opcode, op_pc)?;
                    op1 = local;
                    op2 = key_con;
                }

                // 6-byte operands
                Opcode::TryTupleLen => {
                    let target = read_u32(op_pc + 3, opcode, op_pc)?;
                    check_target(target, opcode, op_pc)?;
                    jump_targets.push((op_pc, target));
                    jump_target = Some(target);
                }
                Opcode::LoadJumpIfFalse => {
                    let local = read_u16(op_pc + 1, opcode, op_pc)?;
                    let target = read_u32(op_pc + 3, opcode, op_pc)?;
                    check_local(local, opcode, op_pc)?;
                    check_target(target, opcode, op_pc)?;
                    jump_targets.push((op_pc, target));
                    op1 = local;
                    jump_target = Some(target);
                }
                Opcode::LoadFieldAt | Opcode::TakeFieldAt => {
                    let local = read_u16(op_pc + 1, opcode, op_pc)?;
                    let slot = read_u16(op_pc + 3, opcode, op_pc)?;
                    let key_con = read_u16(op_pc + 5, opcode, op_pc)?;
                    check_local(local, opcode, op_pc)?;
                    check_str_const(key_con, opcode, op_pc)?;
                    op1 = local;
                    op2 = slot;
                }

                // 7-byte operands
                Opcode::TryListLen => {
                    let exact = read_u8(op_pc + 3, opcode, op_pc)?;
                    if exact > 1 {
                        return Err(alloc::format!(
                            "invalid TryListLen exact flag {} at pc {}",
                            exact, op_pc
                        ));
                    }
                    let target = read_u32(op_pc + 4, opcode, op_pc)?;
                    check_target(target, opcode, op_pc)?;
                    jump_targets.push((op_pc, target));
                    jump_target = Some(target);
                }

                // 8-byte operands
                Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => {
                    let local = read_u16(op_pc + 1, opcode, op_pc)?;
                    let con = read_u16(op_pc + 3, opcode, op_pc)?;
                    let target = read_u32(op_pc + 5, opcode, op_pc)?;
                    check_local(local, opcode, op_pc)?;
                    check_const(con, opcode, op_pc)?;
                    check_target(target, opcode, op_pc)?;
                    jump_targets.push((op_pc, target));
                    op1 = local;
                    op2 = con;
                    jump_target = Some(target);
                }

                // Variable-length InitRecGroup(count: u16, locals: [u16; count])
                Opcode::InitRecGroup => {
                    let count = read_u16(op_pc + 1, opcode, op_pc)?;
                    for i in 0..count {
                        let slot = read_u16(op_pc + 3 + i * 2, opcode, op_pc)?;
                        if slot >= self.decls {
                            return Err(alloc::format!(
                                "out-of-bounds InitRecGroup slot {} at pc {}",
                                slot, op_pc
                            ));
                        }
                    }
                    op1 = count;
                }
            }

            instrs.push(DecodedOp {
                pc: op_pc,
                opcode,
                next_pc,
                op1,
                op2,
                jump_target,
            });
            index = next_pc;
        }

        // Every jump target must land on a real instruction boundary (or EOF for root).
        for (src_pc, target) in jump_targets {
            if target != code_len && pc_to_instr[target] == INVALID_INSTR {
                return Err(alloc::format!(
                    "jump at pc {} targets mid-instruction offset {}",
                    src_pc, target
                ));
            }
        }

        // Pass 2: Abstract-interpreting CFG stack-height & defer-scope verification
        // using flat instruction-indexed arrays (O(1) lookup, zero tree allocations).
        const UNVISITED: usize = usize::MAX;
        let mut heights: Vec<(usize, usize)> = alloc::vec![(UNVISITED, 0); instrs.len()];
        let mut worklist: Vec<usize> = Vec::new();
        let entry_height = if is_root { 0 } else { self.arity as usize };
        let mut max_height = entry_height;

        if instrs.is_empty() {
            if !is_root {
                return Err(String::from("callable lambda cannot have empty bytecode"));
            }
        } else {
            heights[0] = (entry_height, 0);
            worklist.push(0);
        }

        let push_edge = |target: usize,
                             next_h: usize,
                             next_d: usize,
                             heights: &mut [(usize, usize)],
                             worklist: &mut Vec<usize>,
                             max_h: &mut usize|
         -> Result<(), String> {
            if next_h > *max_h {
                *max_h = next_h;
            }
            if target == code_len {
                if !is_root {
                    return Err(alloc::format!(
                        "callable lambda falls off EOF without Opcode::Return (stack height {})",
                        next_h
                    ));
                }
                if next_h != 1 {
                    return Err(alloc::format!(
                        "root lambda reaches EOF with stack height {} (expected 1)",
                        next_h
                    ));
                }
                if next_d != 0 {
                    return Err(alloc::format!(
                        "root lambda reaches EOF with {} unclosed defer scope(s)",
                        next_d
                    ));
                }
                return Ok(());
            }
            let target_idx = pc_to_instr[target];
            if target_idx == INVALID_INSTR {
                return Err(alloc::format!(
                    "missing decoded instruction at pc {}",
                    target
                ));
            }
            let idx = target_idx as usize;
            let (prev_h, prev_d) = heights[idx];
            if prev_h == UNVISITED {
                heights[idx] = (next_h, next_d);
                worklist.push(idx);
                Ok(())
            } else if prev_h != next_h {
                Err(alloc::format!(
                    "stack height mismatch at pc {}: incoming {} vs recorded {}",
                    target, next_h, prev_h
                ))
            } else if prev_d != next_d {
                Err(alloc::format!(
                    "defer scope depth mismatch at pc {}: incoming {} vs recorded {}",
                    target, next_d, prev_d
                ))
            } else {
                Ok(())
            }
        };

        while let Some(idx) = worklist.pop() {
            let (h, d) = heights[idx];
            let op = instrs[idx];
            let pc = op.pc;

            let underflow = |need: usize| {
                Err(alloc::format!(
                    "stack underflow at pc {} ({:?}): height {} < required {}",
                    pc, op.opcode, h, need
                ))
            };

            match op.opcode {
                Opcode::NotInit => {
                    return Err(alloc::format!(
                        "Opcode::NotInit is reserved for internal frame initialization and not permitted in bytecode at pc {}",
                        pc
                    ));
                }
                Opcode::LoadSelf => {
                    if is_root || self.arity == 0 {
                        return Err(alloc::format!(
                            "bytecode verifier: LoadSelf is not permitted in root lambda (arity 0) at pc {}",
                            pc
                        ));
                    }
                    push_edge(op.next_pc, h + 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // +1 (requires 0)
                Opcode::Con
                | Opcode::Load
                | Opcode::Move
                | Opcode::LoadCap
                | Opcode::TakeCap
                | Opcode::Closure
                | Opcode::LoadAdd
                | Opcode::LoadSub
                | Opcode::MoveAdd
                | Opcode::MoveSub
                | Opcode::LoadAddCon
                | Opcode::LoadSubCon
                | Opcode::MoveAddCon
                | Opcode::MoveSubCon
                | Opcode::LoadField
                | Opcode::TakeField
                | Opcode::LoadFieldAt
                | Opcode::TakeFieldAt => {
                    push_edge(op.next_pc, h + 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // +1 (requires 1 peek)
                Opcode::Copy | Opcode::UnTuple | Opcode::UnList | Opcode::UnListSlice => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h + 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 0)
                Opcode::Capture | Opcode::InitRecGroup | Opcode::Noop => {
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::EnterDeferScope => {
                    if d >= 1024 {
                        return Err(alloc::format!(
                            "defer scope nesting exceeds limit (1024) at pc {}",
                            pc
                        ));
                    }
                    push_edge(op.next_pc, h, d + 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::ExitDeferScope => {
                    if h < 1 {
                        return underflow(1);
                    }
                    if d == 0 {
                        return Err(alloc::format!(
                            "ExitDeferScope without matching EnterDeferScope at pc {}",
                            pc
                        ));
                    }
                    push_edge(op.next_pc, h, d - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 1: pops 1, pushes 1)
                Opcode::Effect
                | Opcode::Neg
                | Opcode::IsCondition
                | Opcode::IsRecord
                | Opcode::Raise
                | Opcode::Warn
                | Opcode::MatchFail
                | Opcode::FieldAt => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 2: record + key -> record + val)
                Opcode::UnRecord => {
                    if h < 2 {
                        return underflow(2);
                    }
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -1 (requires 1: pops 1, pushes 0)
                Opcode::Del | Opcode::Save | Opcode::SaveCap | Opcode::Defer => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -1 (requires 2: pops 2, pushes 1)
                Opcode::Call
                | Opcode::Handler
                | Opcode::UnLabel
                | Opcode::Field
                | Opcode::Add
                | Opcode::Sub
                | Opcode::Concat
                | Opcode::SeqConcat
                | Opcode::Mul
                | Opcode::Div
                | Opcode::Rem
                | Opcode::Pow
                | Opcode::Equal
                | Opcode::NotEqual
                | Opcode::Less
                | Opcode::Greater
                | Opcode::LessEqual
                | Opcode::GreaterEqual => {
                    if h < 2 {
                        return underflow(2);
                    }
                    push_edge(op.next_pc, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -2 (requires 2: pops 2, pushes 0)
                Opcode::UnData => {
                    if h < 2 {
                        return underflow(2);
                    }
                    push_edge(op.next_pc, h - 2, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -2 (requires 3: body_thunk, names, dispatch -> result)
                Opcode::Restart => {
                    if h < 3 {
                        return underflow(3);
                    }
                    push_edge(op.next_pc, h - 2, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // Variable-arity constructors
                Opcode::Tuple | Opcode::List => {
                    let n = op.op1;
                    if h < n {
                        return underflow(n);
                    }
                    push_edge(
                        op.next_pc,
                        h - n + 1,
                        d,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                Opcode::Record => {
                    let Some(need) = op.op1.checked_mul(2) else {
                        return Err(alloc::format!("Record arity overflow at pc {}", pc));
                    };
                    if h < need {
                        return underflow(need);
                    }
                    push_edge(
                        op.next_pc,
                        h - need + 1,
                        d,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                Opcode::RecordUpdate => {
                    let Some(pairs) = op.op1.checked_mul(2) else {
                        return Err(alloc::format!("RecordUpdate arity overflow at pc {}", pc));
                    };
                    let Some(need) = pairs.checked_add(1) else {
                        return Err(alloc::format!("RecordUpdate arity overflow at pc {}", pc));
                    };
                    if h < need {
                        return underflow(need);
                    }
                    push_edge(
                        op.next_pc,
                        h - pairs,
                        d,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                // Multi-arg non-tail call
                Opcode::CallN => {
                    let n = op.op1;
                    if h < n + 1 {
                        return underflow(n + 1);
                    }
                    push_edge(op.next_pc, h - n, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                // Control-flow branches
                Opcode::Jump => {
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for Jump at pc {}", pc)
                    })?;
                    push_edge(target, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::JumpIfFalse => {
                    if h < 1 {
                        return underflow(1);
                    }
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for JumpIfFalse at pc {}", pc)
                    })?;
                    push_edge(op.next_pc, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::LoadJumpIfFalse
                | Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => {
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for {:?} at pc {}", op.opcode, pc)
                    })?;
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryUnData => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for TryUnData at pc {}", pc)
                    })?;
                    push_edge(op.next_pc, h - 2, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 2, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryUnLabel => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for TryUnLabel at pc {}", pc)
                    })?;
                    push_edge(op.next_pc, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 2, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryTupleLen | Opcode::TryListLen => {
                    if h < 1 {
                        return underflow(1);
                    }
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for {:?} at pc {}", op.opcode, pc)
                    })?;
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryRecordField => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.ok_or_else(|| {
                        alloc::format!("missing jump target for TryRecordField at pc {}", pc)
                    })?;
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::Return => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::Return is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if op.op1 != self.decls {
                        return Err(alloc::format!(
                            "Return at pc {} discards {} locals but frame declares {}",
                            pc, op.op1, self.decls
                        ));
                    }
                    if h != 1 {
                        return Err(alloc::format!(
                            "Return at pc {} has stack height {} (expected 1)",
                            pc, h
                        ));
                    }
                    if d != 0 {
                        return Err(alloc::format!(
                            "Return at pc {} has {} unclosed defer scope(s)",
                            pc, d
                        ));
                    }
                }
                Opcode::TailCall => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::TailCall is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if op.op1 != self.decls {
                        return Err(alloc::format!(
                            "TailCall at pc {} discards {} locals but frame declares {}",
                            pc, op.op1, self.decls
                        ));
                    }
                    if h != 2 {
                        return Err(alloc::format!(
                            "TailCall at pc {} has stack height {} (expected 2)",
                            pc, h
                        ));
                    }
                    if d != 0 {
                        return Err(alloc::format!(
                            "TailCall at pc {} has {} unclosed defer scope(s)",
                            pc, d
                        ));
                    }
                    push_edge(op.next_pc, 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TailCallN => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::TailCallN is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if op.op2 != self.decls {
                        return Err(alloc::format!(
                            "TailCallN at pc {} discards {} locals but frame declares {}",
                            pc, op.op2, self.decls
                        ));
                    }
                    let need = op.op1 + 1;
                    if h != need {
                        return Err(alloc::format!(
                            "TailCallN({}) at pc {} has stack height {} (expected {})",
                            op.op1, pc, h, need
                        ));
                    }
                    if d != 0 {
                        return Err(alloc::format!(
                            "TailCallN at pc {} has {} unclosed defer scope(s)",
                            pc, d
                        ));
                    }
                    push_edge(op.next_pc, 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::CallSelf => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::CallSelf is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if self.arity != 1 {
                        return Err(alloc::format!(
                            "Opcode::CallSelf at pc {} requires arity 1, found {}",
                            pc, self.arity
                        ));
                    }
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TailCallSelf => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::TailCallSelf is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if self.arity != 1 {
                        return Err(alloc::format!(
                            "Opcode::TailCallSelf at pc {} requires arity 1, found {}",
                            pc, self.arity
                        ));
                    }
                    if op.op1 != self.decls {
                        return Err(alloc::format!(
                            "TailCallSelf at pc {} discards {} locals but frame declares {}",
                            pc, op.op1, self.decls
                        ));
                    }
                    if h != 1 {
                        return Err(alloc::format!(
                            "TailCallSelf at pc {} has stack height {} (expected 1)",
                            pc, h
                        ));
                    }
                    if d != 0 {
                        return Err(alloc::format!(
                            "TailCallSelf at pc {} has {} unclosed defer scope(s)",
                            pc, d
                        ));
                    }
                    push_edge(op.next_pc, 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::CallSelfN => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::CallSelfN is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    let n = op.op1;
                    if n != self.arity as usize {
                        return Err(alloc::format!(
                            "Opcode::CallSelfN({}) at pc {} does not match lambda arity {}",
                            n, pc, self.arity
                        ));
                    }
                    if h < n {
                        return underflow(n);
                    }
                    push_edge(
                        op.next_pc,
                        h - n + 1,
                        d,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                Opcode::TailCallSelfN => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::TailCallSelfN is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    let n = op.op1;
                    if n != self.arity as usize {
                        return Err(alloc::format!(
                            "Opcode::TailCallSelfN({}) at pc {} does not match lambda arity {}",
                            n, pc, self.arity
                        ));
                    }
                    if op.op2 != self.decls {
                        return Err(alloc::format!(
                            "TailCallSelfN at pc {} discards {} locals but frame declares {}",
                            pc, op.op2, self.decls
                        ));
                    }
                    if h != n {
                        return Err(alloc::format!(
                            "TailCallSelfN({}) at pc {} has stack height {} (expected {})",
                            n, pc, h, n
                        ));
                    }
                    if d != 0 {
                        return Err(alloc::format!(
                            "TailCallSelfN at pc {} has {} unclosed defer scope(s)",
                            pc, d
                        ));
                    }
                    push_edge(op.next_pc, 1, d, &mut heights, &mut worklist, &mut max_height)?;
                }
            }
        }

        // Pass 3: Collect every child Lambda (direct `Closure` children AND
        // recursively any `Data::Lambda` / `Data::Closure` embedded inside
        // compound constants or captured cells) for iterative verification.
        let mut verified_consts: Vec<bool> = alloc::vec![false; self.constants.len()];
        let mut closure_lambdas: Vec<Arc<Lambda>> = Vec::new();
        let mut standalone_lambdas: Vec<Arc<Lambda>> = Vec::new();
        for c_idx in closure_children {
            if !verified_consts[c_idx] {
                verified_consts[c_idx] = true;
                if let Some(Data::Lambda(inner)) = self.constants.get(c_idx) {
                    closure_lambdas.push(Arc::clone(inner));
                }
            }
        }
        let mut scan_stack: Vec<Data> = Vec::new();
        for (c_idx, constant) in self.constants.iter().enumerate() {
            if verified_consts[c_idx] {
                continue;
            }
            match constant {
                // Fast-path inline check for reserved EffectIds without pushing to `scan_stack`.
                Data::Effect(eff) => {
                    let id = eff.0;
                    let name = eff.1.as_str();
                    if id.raw() < 100 {
                        let valid_reserved = (id == crate::effect::CONDITION_EFFECT_ID
                            && name == "Condition")
                            || (id == crate::effect::WARNING_EFFECT_ID && name == "Warning")
                            || crate::effect::builtin_std_effect_id(name) == Some(id);
                        if !valid_reserved {
                            return Err(alloc::format!(
                                "invalid reserved EffectId {} for effect `{}` in constant pool",
                                id.raw(),
                                name
                            ));
                        }
                    }
                }
                // Compound / callable constants require deep recursive scanning.
                Data::Lambda(_)
                | Data::Closure(_)
                | Data::List(_)
                | Data::Tuple(_)
                | Data::Record(_)
                | Data::Map(_)
                | Data::Set(_)
                | Data::Label(_)
                | Data::PartialBuiltin(_)
                | Data::HostFn(_) => {
                    scan_stack.push(constant.clone());
                }
                // Pure primitive/leaf constants cannot contain nested lambdas or closures.
                _ => {}
            }
        }
        let mut seen_nodes: BTreeSet<(u8, usize, usize)> = BTreeSet::new();
        let mut seen_cells: BTreeSet<u64> = BTreeSet::new();
        let mut seen_groups: BTreeSet<u64> = BTreeSet::new();
        let mut scan_visits = 0usize;
        const MAX_CONST_SCAN_VISITS: usize = 250_000;
        while let Some(item) = scan_stack.pop() {
            if let Some(id) = item.heap_identity() {
                if !seen_nodes.insert(id) {
                    continue;
                }
            }
            scan_visits += 1;
            if scan_visits > MAX_CONST_SCAN_VISITS {
                return Err(String::from(
                    "bytecode constant graph exceeded verification node budget",
                ));
            }
            match item {
                Data::Lambda(inner) => {
                    if !inner.captures.is_empty() {
                        return Err(alloc::format!(
                            "nested constant Data::Lambda has {} unbound capture(s)",
                            inner.captures.len()
                        ));
                    }
                    standalone_lambdas.push(inner);
                }
                Data::Closure(c) => {
                    if c.lambda.captures.len() != c.captures.len() {
                        return Err(alloc::format!(
                            "embedded Data::Closure expects {} capture(s), found {}",
                            c.lambda.captures.len(),
                            c.captures.len()
                        ));
                    }
                    if c.lambda.arity == 0 || c.partial_args.len() >= c.lambda.arity as usize {
                        return Err(alloc::format!(
                            "embedded Data::Closure holds {} partial arg(s) for arity {}",
                            c.partial_args.len(),
                            c.lambda.arity
                        ));
                    }
                    standalone_lambdas.push(Arc::clone(&c.lambda));
                    scan_stack.extend(c.partial_args.iter().cloned());
                    for up in &c.captures {
                        match up {
                            crate::closure::Upvalue::Strong(cell) => {
                                if seen_cells.insert(cell.id()) {
                                    if let Some(v) = crate::sync::lock_unpoisoned(&cell.slot).clone()
                                    {
                                        scan_stack.push(v);
                                    }
                                }
                            }
                            crate::closure::Upvalue::WeakGroup { group, .. } => {
                                if let Some(strong) = group.upgrade() {
                                    if seen_groups.insert(strong.id()) {
                                        let vals: Vec<Data> =
                                            crate::sync::lock_unpoisoned(&strong.slots)
                                                .iter()
                                                .filter_map(|o| o.clone())
                                                .collect();
                                        scan_stack.extend(vals);
                                    }
                                }
                            }
                        }
                    }
                    for grp in &c.rec_groups {
                        if seen_groups.insert(grp.id()) {
                            let vals: Vec<Data> = crate::sync::lock_unpoisoned(&grp.slots)
                                .iter()
                                .filter_map(|o| o.clone())
                                .collect();
                            scan_stack.extend(vals);
                        }
                    }
                }
                Data::List(xs) => scan_stack.extend(xs.iter().cloned()),
                Data::Tuple(xs) => scan_stack.extend(xs.iter().cloned()),
                Data::Record(rec) => scan_stack.extend(rec.iter().map(|(_, v)| v.clone())),
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        scan_stack.push(k.clone());
                        scan_stack.push(v.clone());
                    }
                }
                Data::Set(s) => scan_stack.extend(s.iter().cloned()),
                Data::Label(lbl) => scan_stack.push(lbl.1.clone()),
                Data::PartialBuiltin(pb) => {
                    let arity = pb.0.builtin.arity();
                    if pb.0.args.is_empty() || pb.0.args.len() >= arity {
                        return Err(alloc::format!(
                            "embedded Data::PartialBuiltin `{:?}` has {} arg(s) for arity {}",
                            pb.0.builtin,
                            pb.0.args.len(),
                            arity
                        ));
                    }
                    scan_stack.extend(pb.0.args.iter().cloned());
                }
                Data::HostFn(hf) => {
                    scan_stack.extend(hf.captured_args().iter().cloned());
                }
                Data::Effect(eff) => {
                    let id = eff.0;
                    let name = eff.1.as_str();
                    if id.raw() < 100 {
                        let valid_reserved = (id == crate::effect::CONDITION_EFFECT_ID
                            && name == "Condition")
                            || (id == crate::effect::WARNING_EFFECT_ID && name == "Warning")
                            || crate::effect::builtin_std_effect_id(name) == Some(id);
                        if !valid_reserved {
                            return Err(alloc::format!(
                                "invalid reserved EffectId {} for effect `{}` in constant pool",
                                id.raw(),
                                name
                            ));
                        }
                    }
                }
                _ => {}
            }
        }

        Ok((max_height, closure_lambdas, standalone_lambdas))
    }

    /// Returns `true` if this `Lambda` or any nested constant (including
    /// closure captures, recursive closure groups, and curried `HostFn`
    /// captured arguments) contains a reserved built-in `std.*` `Data::Effect`
    /// (`EffectId < 100`, excluding core `Condition` / `Warning`), failing
    /// closed (`true`) if the constant graph exceeds the scan node budget.
    pub fn contains_builtin_std_effect(&self) -> bool {
        const MAX_SCAN_NODES: usize = 1_000_000;
        enum Work<'a> {
            Borrowed(&'a Data),
            Owned(Data),
        }
        let mut stack: Vec<Work<'_>> = self.constants.iter().map(Work::Borrowed).collect();
        let mut seen_nodes: alloc::collections::BTreeSet<(u8, usize, usize)> =
            alloc::collections::BTreeSet::new();
        let mut seen_lambdas: alloc::collections::BTreeSet<usize> =
            alloc::collections::BTreeSet::new();
        seen_lambdas.insert(core::ptr::from_ref(self) as usize);
        let mut seen_cells: alloc::collections::BTreeSet<u64> =
            alloc::collections::BTreeSet::new();
        let mut seen_groups: alloc::collections::BTreeSet<u64> =
            alloc::collections::BTreeSet::new();
        let mut scanned = 0usize;
        while let Some(item) = stack.pop() {
            let d: &Data = match &item {
                Work::Borrowed(d) => d,
                Work::Owned(d) => d,
            };
            if let Some(id) = d.value_identity() {
                if !seen_nodes.insert(id) {
                    continue;
                }
            }
            scanned += 1;
            if scanned > MAX_SCAN_NODES {
                return true;
            }
            match d {
                Data::Effect(eff) => {
                    let id = eff.0;
                    if id.raw() < 100
                        && id != crate::effect::CONDITION_EFFECT_ID
                        && id != crate::effect::WARNING_EFFECT_ID
                    {
                        return true;
                    }
                }
                Data::Lambda(inner) => {
                    if seen_lambdas.insert(Arc::as_ptr(inner) as usize) {
                        for c in &inner.constants {
                            stack.push(Work::Owned(c.clone()));
                        }
                    }
                }
                Data::Closure(c) => {
                    if seen_lambdas.insert(Arc::as_ptr(&c.lambda) as usize) {
                        for con in &c.lambda.constants {
                            stack.push(Work::Owned(con.clone()));
                        }
                    }
                    for arg in &c.partial_args {
                        stack.push(Work::Owned(arg.clone()));
                    }
                    for up in &c.captures {
                        match up {
                            crate::Upvalue::Strong(cell) => {
                                if seen_cells.insert(cell.id()) {
                                    if let Some(v) = crate::sync::lock_unpoisoned(&cell.slot).clone()
                                    {
                                        stack.push(Work::Owned(v));
                                    }
                                }
                            }
                            crate::Upvalue::WeakGroup { group, .. } => {
                                if let Some(strong) = group.upgrade() {
                                    if seen_groups.insert(strong.id()) {
                                        let vals: Vec<Data> =
                                            crate::sync::lock_unpoisoned(&strong.slots)
                                                .iter()
                                                .filter_map(|o| o.clone())
                                                .collect();
                                        for v in vals {
                                            stack.push(Work::Owned(v));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for grp in &c.rec_groups {
                        if seen_groups.insert(grp.id()) {
                            let vals: Vec<Data> = crate::sync::lock_unpoisoned(&grp.slots)
                                .iter()
                                .filter_map(|o| o.clone())
                                .collect();
                            for v in vals {
                                stack.push(Work::Owned(v));
                            }
                        }
                    }
                }
                Data::Tuple(xs) => {
                    for x in xs.iter() {
                        stack.push(Work::Owned(x.clone()));
                    }
                }
                Data::List(xs) => {
                    for x in xs.iter() {
                        stack.push(Work::Owned(x.clone()));
                    }
                }
                Data::Record(rec) => {
                    for (_, v) in rec.iter() {
                        stack.push(Work::Owned(v.clone()));
                    }
                }
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        stack.push(Work::Owned(k.clone()));
                        stack.push(Work::Owned(v.clone()));
                    }
                }
                Data::Set(s) => {
                    for x in s.iter() {
                        stack.push(Work::Owned(x.clone()));
                    }
                }
                Data::Label(lbl) => stack.push(Work::Owned(lbl.1.clone())),
                Data::PartialBuiltin(pb) => {
                    for arg in &pb.0.args {
                        stack.push(Work::Owned(arg.clone()));
                    }
                }
                Data::HostFn(hf) => {
                    for arg in hf.captured_args() {
                        stack.push(Work::Owned(arg.clone()));
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Recursively counts occurrences of `target` opcode across this `Lambda`
    /// and all nested `Data::Lambda` constants.
    pub fn count_opcode(&self, target: Opcode) -> usize {
        let mut count = 0usize;
        let mut index = 0usize;
        while index < self.code.len() {
            let Some((opcode, next_pc)) = self.decode_instr_at(index) else {
                break;
            };
            if opcode == target {
                count += 1;
            }
            index = next_pc;
        }
        for constant in &self.constants {
            if let Data::Lambda(inner) = constant {
                count += inner.count_opcode(target);
            }
        }
        count
    }

    /// Emits an opcode as a byte.
    pub fn emit(&mut self, op: Opcode) {
        self.code.push(op as u8)
    }

    /// Emits a `u8` operand.
    pub fn emit_u8(&mut self, v: u8) {
        self.code.push(v);
    }

    /// Emits a little-endian `u16` operand.
    pub fn emit_u16(&mut self, v: u16) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    /// Emits a little-endian `u32` operand.
    pub fn emit_u32(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    /// Emits a placeholder 4-byte jump target and returns its patch offset.
    pub fn emit_jump(&mut self, op: Opcode) -> usize {
        self.emit(op);
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        patch_offset
    }

    /// Emits `TryTupleLen <expected_len: u16> <fail_target: u32>` and returns
    /// the patch offset of `<fail_target>`.
    pub fn emit_try_tuple_len(&mut self, expected_len: usize) -> Result<usize, BytecodeError> {
        let len = u16::try_from(expected_len).map_err(|_| {
            BytecodeError::new(alloc::format!(
                "tuple pattern length {} exceeds maximum u16 ({})",
                expected_len,
                u16::MAX
            ))
        })?;
        self.emit(Opcode::TryTupleLen);
        self.emit_u16(len);
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        Ok(patch_offset)
    }

    /// Emits `TryListLen <expected_len: u16> <exact: u8> <fail_target: u32>`
    /// and returns the patch offset of `<fail_target>`.
    pub fn emit_try_list_len(
        &mut self,
        expected_len: usize,
        exact: bool,
    ) -> Result<usize, BytecodeError> {
        let len = u16::try_from(expected_len).map_err(|_| {
            BytecodeError::new(alloc::format!(
                "list pattern length {} exceeds maximum u16 ({})",
                expected_len,
                u16::MAX
            ))
        })?;
        self.emit(Opcode::TryListLen);
        self.emit_u16(len);
        self.code.push(u8::from(exact));
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        Ok(patch_offset)
    }

    /// Patches a 4-byte jump target at `patch_offset` to the current bytecode length.
    pub fn patch_jump(&mut self, patch_offset: usize) -> Result<(), BytecodeError> {
        let target = u32::try_from(self.code.len()).map_err(|_| {
            BytecodeError::new(alloc::format!(
                "bytecode length {} exceeds maximum u32 ({})",
                self.code.len(),
                u32::MAX
            ))
        })?;
        let Some(slot) = patch_offset
            .checked_add(4)
            .and_then(|end| self.code.get_mut(patch_offset..end))
        else {
            return Err(BytecodeError::new(alloc::format!(
                "jump patch offset {} out of bounds for bytecode length {}",
                patch_offset,
                self.code.len()
            )));
        };
        slot.copy_from_slice(&target.to_le_bytes());
        Ok(())
    }

    /// Emits a series of bytes.
    pub fn emit_bytes(&mut self, bytes: &mut Vec<u8>) {
        self.code.append(bytes)
    }

    /// Emits a span, should be called before an opcode is emitted.
    /// This function ties opcodes to spans in source.
    /// See index_span as well.
    pub fn emit_span(&mut self, span: &Span) {
        self.spans.push((self.code.len(), span.clone()))
    }

    /// Removes the last emitted byte.
    pub fn demit(&mut self) {
        self.code.pop();
    }

    /// Given some data, this function adds it to the constants table,
    /// and returns the data's index.
    pub fn index_data(&mut self, data: Data) -> usize {
        match self.constants.iter().position(|d| d == &data) {
            Some(d) => d,
            None => {
                self.constants.push(data);
                self.constants.len() - 1
            }
        }
    }

    /// Look up the nearest span at or before the index of a specific bytecode
    /// op in O(log N) time via binary search (`self.spans` is monotonically
    /// sorted by bytecode offset). Falls back gracefully to the first span or
    /// an empty span so callers never panic on synthetic or offset-0 lambdas.
    pub fn index_span(&self, index: usize) -> Span {
        let pos = self.spans.partition_point(|(i, _)| *i <= index);
        let best = if pos > 0 {
            self.spans.get(pos - 1).map(|(_, s)| s)
        } else {
            self.spans.first().map(|(_, s)| s)
        };
        best.cloned()
            .unwrap_or_else(|| Span::point(&crate::source::Source::source(""), 0))
    }

    /// Decodes the bytecode jump target of any control-flow jump instruction at
    /// `pc`, returning `None` for non-jump opcodes or truncated operands.
    #[inline]
    fn decode_jump_target(&self, opcode: Opcode, pc: usize) -> Option<usize> {
        let raw = match opcode {
            Opcode::Jump
            | Opcode::JumpIfFalse
            | Opcode::TryUnData
            | Opcode::TryUnLabel
            | Opcode::TryRecordField => self.read_u32_at(pc + 1)?,
            Opcode::TryTupleLen | Opcode::LoadJumpIfFalse => self.read_u32_at(pc + 3)?,
            Opcode::TryListLen => self.read_u32_at(pc + 4)?,
            Opcode::LoadConEqJump
            | Opcode::LoadConLtJump
            | Opcode::LoadConLeJump
            | Opcode::LoadConGtJump
            | Opcode::LoadConGeJump => self.read_u32_at(pc + 5)?,
            _ => return None,
        };
        Some(raw as usize)
    }

    #[inline]
    fn is_unconditional_terminator(opcode: Opcode) -> bool {
        matches!(
            opcode,
            Opcode::Jump
                | Opcode::Return
                | Opcode::MatchFail
                | Opcode::TailCall
                | Opcode::TailCallSelf
                | Opcode::TailCallN
                | Opcode::TailCallSelfN
        )
    }

    /// Returns a boolean mask of length `self.decls` where entry `i` is `true`
    /// iff local slot `i` can be mutated more than once in `self.code` (via
    /// reachable repeated `Opcode::Save` or `Opcode::Save` inside a backward-jump
    /// loop region) OR is captured by a child lambda/closure constant in
    /// `self.constants` (recursively via `Captured::Nonlocal`) that mutates it
    /// via `Opcode::SaveCap` or `Opcode::TakeCap`. Fails closed (`true`) on
    /// invalid bytecode or excessive complexity.
    pub fn mutated_locals(&self) -> Vec<bool> {
        let mut scan_ops = 0usize;
        self.mutated_locals_budgeted(&mut scan_ops, usize::MAX)
            .unwrap_or_else(|| vec![true; self.decls.min(MAX_LAMBDA_DECLS)])
    }

    /// Budgeted, cycle-safe, pre-charged variant of [`Lambda::mutated_locals`].
    /// Returns `None` immediately if `scan_ops` would exceed `max_scan_ops` or
    /// if `self.decls > MAX_LAMBDA_DECLS`.
    pub fn mutated_locals_budgeted(
        &self,
        scan_ops: &mut usize,
        max_scan_ops: usize,
    ) -> Option<Vec<bool>> {
        self.mutated_locals_budgeted_with_mem(scan_ops, max_scan_ops, None)
            .ok()
    }

    /// Step- and transient-memory-budgeted variant of [`Lambda::mutated_locals`].
    /// Pre-charges every transient buffer (`mutated`, `save_counts`, `multi_locals`,
    /// `instrs`, `written_in`, constant traversal worklists, and child cache
    /// entries) against `max_bytes` before allocating.
    pub fn mutated_locals_budgeted_with_mem(
        &self,
        scan_ops: &mut usize,
        max_scan_ops: usize,
        max_bytes: Option<usize>,
    ) -> Result<Vec<bool>, MutScanBudgetErr> {
        if self.decls == 0 {
            *scan_ops = scan_ops.saturating_add(1);
            if *scan_ops > max_scan_ops {
                return Err(MutScanBudgetErr::StepBudget);
            }
            return Ok(Vec::new());
        }
        if self.decls > MAX_LAMBDA_DECLS {
            return Err(MutScanBudgetErr::StepBudget);
        }
        let base_cost = (self.decls / 8)
            .saturating_add(self.code.len() / 8)
            .max(1);
        *scan_ops = scan_ops.saturating_add(base_cost);
        if *scan_ops > max_scan_ops {
            return Err(MutScanBudgetErr::StepBudget);
        }

        let mut rem_bytes = max_bytes.unwrap_or(usize::MAX);
        debit_scan_bytes(&mut rem_bytes, self.decls.saturating_mul(2))?;

        let mut mutated = vec![false; self.decls];
        let mut save_counts = vec![0u8; self.decls];
        let mut min_back_target: Option<usize> = None;
        let mut any_multi_save = false;
        let mut instr_count = 0usize;

        let mut index = 0usize;
        while index < self.code.len() {
            let Some((opcode, next_pc)) = self.decode_instr_at(index) else {
                mutated.fill(true);
                return Ok(mutated);
            };
            instr_count = instr_count.saturating_add(1);
            if opcode == Opcode::Save {
                let Some(local_idx) = self.read_u16_at(index + 1) else {
                    mutated.fill(true);
                    return Ok(mutated);
                };
                let Some(cnt) = save_counts.get_mut(local_idx as usize) else {
                    mutated.fill(true);
                    return Ok(mutated);
                };
                *cnt = cnt.saturating_add(1);
                if *cnt >= 2 {
                    any_multi_save = true;
                }
            } else if let Some(target) = self.decode_jump_target(opcode, index) {
                if target <= index {
                    min_back_target = Some(min_back_target.map_or(target, |cur| cur.min(target)));
                }
            }
            index = next_pc;
        }

        if let Some(back_start) = min_back_target {
            for (idx, &cnt) in save_counts.iter().enumerate() {
                if cnt >= 2 {
                    mutated[idx] = true;
                }
            }
            let loop_scan_cost = (self.code.len() / 8).max(1);
            *scan_ops = scan_ops.saturating_add(loop_scan_cost);
            if *scan_ops > max_scan_ops {
                return Err(MutScanBudgetErr::StepBudget);
            }
            let mut pc = 0usize;
            while pc < self.code.len() {
                let Some((opcode, next_pc)) = self.decode_instr_at(pc) else {
                    mutated.fill(true);
                    return Ok(mutated);
                };
                if opcode == Opcode::Save && pc >= back_start {
                    let Some(local_idx) = self.read_u16_at(pc + 1) else {
                        mutated.fill(true);
                        return Ok(mutated);
                    };
                    if let Some(slot) = mutated.get_mut(local_idx as usize) {
                        *slot = true;
                    } else {
                        mutated.fill(true);
                        return Ok(mutated);
                    }
                }
                pc = next_pc;
            }
        } else if any_multi_save {
            // Acyclic forward-only CFG: distinguish true reassignments
            // (`mut x = 0; ...; x := 1`, where a second `Save` is reachable
            // from an earlier `Save`) from mutually exclusive pattern branches
            // (such as or-pattern alternatives `| Ok v | Err v -> ...`).
            let decode_cost = (self.code.len() / 4).max(1);
            *scan_ops = scan_ops.saturating_add(decode_cost);
            if *scan_ops > max_scan_ops {
                return Err(MutScanBudgetErr::StepBudget);
            }
            let multi_count = save_counts.iter().filter(|&&c| c >= 2).count();
            debit_scan_bytes(
                &mut rem_bytes,
                multi_count.saturating_mul(core::mem::size_of::<usize>()),
            )?;
            let mut multi_locals: Vec<usize> = Vec::with_capacity(multi_count);
            for (i, &c) in save_counts.iter().enumerate() {
                if c >= 2 {
                    multi_locals.push(i);
                }
            }
            let instr_entry_bytes =
                core::mem::size_of::<(usize, Opcode, Option<u16>, Option<usize>)>();
            debit_scan_bytes(&mut rem_bytes, instr_count.saturating_mul(instr_entry_bytes))?;
            let mut instrs: Vec<(usize, Opcode, Option<u16>, Option<usize>)> =
                Vec::with_capacity(instr_count);
            let mut pc = 0usize;
            while pc < self.code.len() {
                let Some((opcode, next_pc)) = self.decode_instr_at(pc) else {
                    mutated.fill(true);
                    return Ok(mutated);
                };
                let save_local = if opcode == Opcode::Save {
                    self.read_u16_at(pc + 1)
                } else {
                    None
                };
                let jump_target = self.decode_jump_target(opcode, pc);
                instrs.push((pc, opcode, save_local, jump_target));
                pc = next_pc;
            }
            debit_scan_bytes(
                &mut rem_bytes,
                instrs.len().saturating_mul(core::mem::size_of::<u64>()),
            )?;
            let mut written_in = vec![0u64; instrs.len()];
            for chunk in multi_locals.chunks(64) {
                let chunk_cost = (instrs.len() / 4).max(1);
                *scan_ops = scan_ops.saturating_add(chunk_cost);
                if *scan_ops > max_scan_ops {
                    return Err(MutScanBudgetErr::StepBudget);
                }
                written_in.fill(0);
                for i in 0..instrs.len() {
                    let mut state = written_in[i];
                    let (_, op, save_local, jump_target) = instrs[i];
                    if let Some(local_idx) = save_local {
                        if let Ok(bit) = chunk.binary_search(&(local_idx as usize)) {
                            let mask = 1u64 << bit;
                            if (state & mask) != 0 {
                                mutated[local_idx as usize] = true;
                            }
                            state |= mask;
                        }
                    }
                    if state != 0 {
                        if !Self::is_unconditional_terminator(op) && i + 1 < instrs.len() {
                            written_in[i + 1] |= state;
                        }
                        if let Some(target_pc) = jump_target {
                            if target_pc < self.code.len() {
                                match instrs.binary_search_by_key(&target_pc, |t| t.0) {
                                    Ok(target_idx) => {
                                        written_in[target_idx] |= state;
                                    }
                                    Err(_) => {
                                        mutated.fill(true);
                                        return Ok(mutated);
                                    }
                                }
                            } else if target_pc > self.code.len() {
                                mutated.fill(true);
                                return Ok(mutated);
                            }
                        }
                    }
                }
            }
        }

        const MAX_CONST_VISITS: usize = 65_536;
        const MAX_CONST_STACK: usize = 65_536;

        let mut cache = alloc::collections::BTreeMap::new();
        let mut applied_children: alloc::collections::BTreeSet<usize> =
            alloc::collections::BTreeSet::new();
        let mut seen_consts: alloc::collections::BTreeSet<(u8, usize, usize)> =
            alloc::collections::BTreeSet::new();
        let mut const_stack: Vec<&Data> = Vec::new();
        macro_rules! push_const {
            ($item:expr) => {{
                *scan_ops = scan_ops.saturating_add(1);
                if *scan_ops > max_scan_ops {
                    return Err(MutScanBudgetErr::StepBudget);
                }
                if const_stack.len() >= MAX_CONST_STACK {
                    mutated.fill(true);
                    return Ok(mutated);
                }
                debit_scan_bytes(&mut rem_bytes, core::mem::size_of::<&Data>())?;
                const_stack.push($item);
            }};
        }
        for c in &self.constants {
            push_const!(c);
        }
        let mut const_visits = 0usize;
        while let Some(constant) = const_stack.pop() {
            const_visits += 1;
            *scan_ops = scan_ops.saturating_add(1);
            if *scan_ops > max_scan_ops {
                return Err(MutScanBudgetErr::StepBudget);
            }
            if const_visits > MAX_CONST_VISITS {
                mutated.fill(true);
                return Ok(mutated);
            }
            if let Some(id) = constant.heap_identity() {
                if !seen_consts.contains(&id) {
                    debit_scan_bytes(
                        &mut rem_bytes,
                        core::mem::size_of::<(u8, usize, usize)>().saturating_add(16),
                    )?;
                    seen_consts.insert(id);
                } else {
                    continue;
                }
            }
            match constant {
                Data::Lambda(child) => {
                    let ptr = Arc::as_ptr(child) as usize;
                    if !applied_children.contains(&ptr) {
                        debit_scan_bytes(
                            &mut rem_bytes,
                            core::mem::size_of::<usize>().saturating_add(16),
                        )?;
                        applied_children.insert(ptr);
                        let cap_cost = (child.captures.len() / 8).max(1);
                        *scan_ops = scan_ops.saturating_add(cap_cost);
                        if *scan_ops > max_scan_ops {
                            return Err(MutScanBudgetErr::StepBudget);
                        }
                        let mask_ref = if let Some(cached) = cache.get(&ptr) {
                            cached
                        } else {
                            let res = child.mutated_captures_bounded_budgeted_with_mem(
                                1,
                                scan_ops,
                                max_scan_ops,
                                &mut rem_bytes,
                                &mut cache,
                            )?;
                            if cache.len() < 65_536 {
                                debit_scan_bytes(
                                    &mut rem_bytes,
                                    res.len()
                                        .saturating_add(core::mem::size_of::<(usize, Vec<bool>)>())
                                        .saturating_add(32),
                                )?;
                                cache.entry(ptr).or_insert(res)
                            } else {
                                for (child_idx, &is_mut) in res.iter().enumerate() {
                                    if is_mut {
                                        if let Some(Captured::Local(local_idx)) =
                                            child.captures.get(child_idx)
                                        {
                                            if let Some(slot) = mutated.get_mut(*local_idx) {
                                                *slot = true;
                                            } else {
                                                mutated.fill(true);
                                                return Ok(mutated);
                                            }
                                        }
                                    }
                                }
                                continue;
                            }
                        };
                        for (child_idx, &is_mut) in mask_ref.iter().enumerate() {
                            if is_mut {
                                if let Some(Captured::Local(local_idx)) =
                                    child.captures.get(child_idx)
                                {
                                    if let Some(slot) = mutated.get_mut(*local_idx) {
                                        *slot = true;
                                    } else {
                                        mutated.fill(true);
                                        return Ok(mutated);
                                    }
                                }
                            }
                        }
                    }
                }
                Data::Closure(c) => {
                    let ptr = Arc::as_ptr(&c.lambda) as usize;
                    if !applied_children.contains(&ptr) {
                        debit_scan_bytes(
                            &mut rem_bytes,
                            core::mem::size_of::<usize>().saturating_add(16),
                        )?;
                        applied_children.insert(ptr);
                        let cap_cost = (c.lambda.captures.len() / 8).max(1);
                        *scan_ops = scan_ops.saturating_add(cap_cost);
                        if *scan_ops > max_scan_ops {
                            return Err(MutScanBudgetErr::StepBudget);
                        }
                        let mask_ref = if let Some(cached) = cache.get(&ptr) {
                            cached
                        } else {
                            let res = c.lambda.mutated_captures_bounded_budgeted_with_mem(
                                1,
                                scan_ops,
                                max_scan_ops,
                                &mut rem_bytes,
                                &mut cache,
                            )?;
                            if cache.len() < 65_536 {
                                debit_scan_bytes(
                                    &mut rem_bytes,
                                    res.len()
                                        .saturating_add(core::mem::size_of::<(usize, Vec<bool>)>())
                                        .saturating_add(32),
                                )?;
                                cache.entry(ptr).or_insert(res)
                            } else {
                                for (child_idx, &is_mut) in res.iter().enumerate() {
                                    if is_mut {
                                        if let Some(Captured::Local(local_idx)) =
                                            c.lambda.captures.get(child_idx)
                                        {
                                            if let Some(slot) = mutated.get_mut(*local_idx) {
                                                *slot = true;
                                            } else {
                                                mutated.fill(true);
                                                return Ok(mutated);
                                            }
                                        }
                                    }
                                }
                                for arg in &c.partial_args {
                                    push_const!(arg);
                                }
                                continue;
                            }
                        };
                        for (child_idx, &is_mut) in mask_ref.iter().enumerate() {
                            if is_mut {
                                if let Some(Captured::Local(local_idx)) =
                                    c.lambda.captures.get(child_idx)
                                {
                                    if let Some(slot) = mutated.get_mut(*local_idx) {
                                        *slot = true;
                                    } else {
                                        mutated.fill(true);
                                        return Ok(mutated);
                                    }
                                }
                            }
                        }
                    }
                    for arg in &c.partial_args {
                        push_const!(arg);
                    }
                }
                Data::List(xs) => {
                    for x in xs.iter() {
                        push_const!(x);
                    }
                }
                Data::Tuple(xs) => {
                    for x in xs.iter() {
                        push_const!(x);
                    }
                }
                Data::Record(rec) => {
                    for (_, v) in rec.iter() {
                        push_const!(v);
                    }
                }
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        push_const!(k);
                        push_const!(v);
                    }
                }
                Data::Set(s) => {
                    for x in s.iter() {
                        push_const!(x);
                    }
                }
                Data::Label(lbl) => {
                    push_const!(&lbl.1);
                }
                Data::PartialBuiltin(pb) => {
                    for arg in &pb.0.args {
                        push_const!(arg);
                    }
                }
                Data::HostFn(hf) => {
                    for arg in hf.captured_args() {
                        push_const!(arg);
                    }
                }
                _ => {}
            }
        }

        Ok(mutated)
    }

    /// Returns a boolean mask of length `self.captures.len()` where entry `i`
    /// is `true` iff this lambda or any nested child lambda in `self.constants`
    /// mutates capture `i` via `Opcode::SaveCap` or `Opcode::TakeCap`
    /// (transitively through `Captured::Nonlocal`). Fails closed (`true`) on
    /// invalid bytecode or excessive nesting depth.
    pub fn mutated_captures(&self) -> Vec<bool> {
        let mut scan_ops = 0usize;
        self.mutated_captures_budgeted(&mut scan_ops, usize::MAX)
            .unwrap_or_else(|| vec![true; self.captures.len()])
    }

    /// Budgeted variant of [`Lambda::mutated_captures`] charging bytecode
    /// length (`(code.len() / 8).max(1)`) and constant-pool traversal against
    /// `scan_ops` up to `max_scan_ops`, deduplicating repeated nested
    /// `Arc<Lambda>` pointers. Returns `None` immediately if the budget
    /// would be exceeded.
    pub fn mutated_captures_budgeted(
        &self,
        scan_ops: &mut usize,
        max_scan_ops: usize,
    ) -> Option<Vec<bool>> {
        self.mutated_captures_budgeted_with_mem(scan_ops, max_scan_ops, None)
            .ok()
    }

    /// Step- and transient-memory-budgeted variant of [`Lambda::mutated_captures`].
    /// Pre-charges every transient buffer (`marked`, constant traversal worklists,
    /// and child cache entries) against `max_bytes` before allocating.
    pub fn mutated_captures_budgeted_with_mem(
        &self,
        scan_ops: &mut usize,
        max_scan_ops: usize,
        max_bytes: Option<usize>,
    ) -> Result<Vec<bool>, MutScanBudgetErr> {
        let mut rem_bytes = max_bytes.unwrap_or(usize::MAX);
        let mut cache = alloc::collections::BTreeMap::new();
        self.mutated_captures_bounded_budgeted_with_mem(
            0,
            scan_ops,
            max_scan_ops,
            &mut rem_bytes,
            &mut cache,
        )
    }

    fn mutated_captures_bounded_budgeted_with_mem(
        &self,
        depth: usize,
        scan_ops: &mut usize,
        max_scan_ops: usize,
        rem_bytes: &mut usize,
        cache: &mut alloc::collections::BTreeMap<usize, Vec<bool>>,
    ) -> Result<Vec<bool>, MutScanBudgetErr> {
        if depth > 64 {
            debit_scan_bytes(rem_bytes, self.captures.len())?;
            return Ok(vec![true; self.captures.len()]);
        }
        let base_cost = (self.code.len() / 8)
            .saturating_add(self.captures.len() / 8)
            .max(1);
        *scan_ops = scan_ops.saturating_add(base_cost);
        if *scan_ops > max_scan_ops {
            return Err(MutScanBudgetErr::StepBudget);
        }
        debit_scan_bytes(rem_bytes, self.captures.len())?;
        let mut marked = vec![false; self.captures.len()];
        let mut index = 0usize;
        while index < self.code.len() {
            let Some((opcode, next_pc)) = self.decode_instr_at(index) else {
                marked.fill(true);
                return Ok(marked);
            };
            if opcode == Opcode::SaveCap || opcode == Opcode::TakeCap {
                let Some(cap_idx) = self.read_u16_at(index + 1) else {
                    marked.fill(true);
                    return Ok(marked);
                };
                if let Some(slot) = marked.get_mut(cap_idx as usize) {
                    *slot = true;
                } else {
                    marked.fill(true);
                    return Ok(marked);
                }
            }
            index = next_pc;
        }
        const MAX_CONST_VISITS: usize = 65_536;
        const MAX_CONST_STACK: usize = 65_536;

        let mut applied_children: alloc::collections::BTreeSet<usize> =
            alloc::collections::BTreeSet::new();
        let mut seen_consts: alloc::collections::BTreeSet<(u8, usize, usize)> =
            alloc::collections::BTreeSet::new();
        let mut const_stack: Vec<&Data> = Vec::new();
        macro_rules! push_const {
            ($item:expr) => {{
                *scan_ops = scan_ops.saturating_add(1);
                if *scan_ops > max_scan_ops {
                    return Err(MutScanBudgetErr::StepBudget);
                }
                if const_stack.len() >= MAX_CONST_STACK {
                    marked.fill(true);
                    return Ok(marked);
                }
                debit_scan_bytes(rem_bytes, core::mem::size_of::<&Data>())?;
                const_stack.push($item);
            }};
        }
        for c in &self.constants {
            push_const!(c);
        }
        let mut const_visits = 0usize;
        while let Some(constant) = const_stack.pop() {
            const_visits += 1;
            *scan_ops = scan_ops.saturating_add(1);
            if *scan_ops > max_scan_ops {
                return Err(MutScanBudgetErr::StepBudget);
            }
            if const_visits > MAX_CONST_VISITS {
                marked.fill(true);
                return Ok(marked);
            }
            if let Some(id) = constant.heap_identity() {
                if !seen_consts.contains(&id) {
                    debit_scan_bytes(
                        rem_bytes,
                        core::mem::size_of::<(u8, usize, usize)>().saturating_add(16),
                    )?;
                    seen_consts.insert(id);
                } else {
                    continue;
                }
            }
            match constant {
                Data::Lambda(child) => {
                    let ptr = Arc::as_ptr(child) as usize;
                    if !applied_children.contains(&ptr) {
                        debit_scan_bytes(
                            rem_bytes,
                            core::mem::size_of::<usize>().saturating_add(16),
                        )?;
                        applied_children.insert(ptr);
                        let cap_cost = (child.captures.len() / 8).max(1);
                        *scan_ops = scan_ops.saturating_add(cap_cost);
                        if *scan_ops > max_scan_ops {
                            return Err(MutScanBudgetErr::StepBudget);
                        }
                        if let Some(cached) = cache.get(&ptr) {
                            for (child_idx, &is_hit) in cached.iter().enumerate() {
                                if is_hit {
                                    if let Some(Captured::Nonlocal(parent_idx)) =
                                        child.captures.get(child_idx)
                                    {
                                        if let Some(slot) = marked.get_mut(*parent_idx) {
                                            *slot = true;
                                        } else {
                                            marked.fill(true);
                                            return Ok(marked);
                                        }
                                    }
                                }
                            }
                        } else {
                            let res = child.mutated_captures_bounded_budgeted_with_mem(
                                depth + 1,
                                scan_ops,
                                max_scan_ops,
                                rem_bytes,
                                cache,
                            )?;
                            for (child_idx, &is_hit) in res.iter().enumerate() {
                                if is_hit {
                                    if let Some(Captured::Nonlocal(parent_idx)) =
                                        child.captures.get(child_idx)
                                    {
                                        if let Some(slot) = marked.get_mut(*parent_idx) {
                                            *slot = true;
                                        } else {
                                            marked.fill(true);
                                            return Ok(marked);
                                        }
                                    }
                                }
                            }
                            if cache.len() < 65_536 {
                                debit_scan_bytes(
                                    rem_bytes,
                                    res.len()
                                        .saturating_add(core::mem::size_of::<(usize, Vec<bool>)>())
                                        .saturating_add(32),
                                )?;
                                cache.insert(ptr, res);
                            }
                        }
                    }
                }
                Data::Closure(c) => {
                    let ptr = Arc::as_ptr(&c.lambda) as usize;
                    if !applied_children.contains(&ptr) {
                        debit_scan_bytes(
                            rem_bytes,
                            core::mem::size_of::<usize>().saturating_add(16),
                        )?;
                        applied_children.insert(ptr);
                        let cap_cost = (c.lambda.captures.len() / 8).max(1);
                        *scan_ops = scan_ops.saturating_add(cap_cost);
                        if *scan_ops > max_scan_ops {
                            return Err(MutScanBudgetErr::StepBudget);
                        }
                        if let Some(cached) = cache.get(&ptr) {
                            for (child_idx, &is_hit) in cached.iter().enumerate() {
                                if is_hit {
                                    if let Some(Captured::Nonlocal(parent_idx)) =
                                        c.lambda.captures.get(child_idx)
                                    {
                                        if let Some(slot) = marked.get_mut(*parent_idx) {
                                            *slot = true;
                                        } else {
                                            marked.fill(true);
                                            return Ok(marked);
                                        }
                                    }
                                }
                            }
                        } else {
                            let res = c.lambda.mutated_captures_bounded_budgeted_with_mem(
                                depth + 1,
                                scan_ops,
                                max_scan_ops,
                                rem_bytes,
                                cache,
                            )?;
                            for (child_idx, &is_hit) in res.iter().enumerate() {
                                if is_hit {
                                    if let Some(Captured::Nonlocal(parent_idx)) =
                                        c.lambda.captures.get(child_idx)
                                    {
                                        if let Some(slot) = marked.get_mut(*parent_idx) {
                                            *slot = true;
                                        } else {
                                            marked.fill(true);
                                            return Ok(marked);
                                        }
                                    }
                                }
                            }
                            if cache.len() < 65_536 {
                                debit_scan_bytes(
                                    rem_bytes,
                                    res.len()
                                        .saturating_add(core::mem::size_of::<(usize, Vec<bool>)>())
                                        .saturating_add(32),
                                )?;
                                cache.insert(ptr, res);
                            }
                        }
                    }
                    for arg in &c.partial_args {
                        push_const!(arg);
                    }
                }
                Data::List(xs) => {
                    for x in xs.iter() {
                        push_const!(x);
                    }
                }
                Data::Tuple(xs) => {
                    for x in xs.iter() {
                        push_const!(x);
                    }
                }
                Data::Record(rec) => {
                    for (_, v) in rec.iter() {
                        push_const!(v);
                    }
                }
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        push_const!(k);
                        push_const!(v);
                    }
                }
                Data::Set(s) => {
                    for x in s.iter() {
                        push_const!(x);
                    }
                }
                Data::Label(lbl) => {
                    push_const!(&lbl.1);
                }
                Data::PartialBuiltin(pb) => {
                    for arg in &pb.0.args {
                        push_const!(arg);
                    }
                }
                Data::HostFn(hf) => {
                    for arg in hf.captured_args() {
                        push_const!(arg);
                    }
                }
                _ => {}
            }
        }
        Ok(marked)
    }

    /// Returns `true` if this frame's bytecode contains any VM-internal peephole
    /// superinstruction (`Opcode::is_vm_superinstruction`).
    pub fn has_vm_superinstructions(&self) -> bool {
        let mut pc = 0usize;
        while pc < self.code.len() {
            let Some((op, next_pc)) = self.decode_instr_at(pc) else {
                break;
            };
            if op.is_vm_superinstruction() {
                return true;
            }
            pc = next_pc;
        }
        false
    }

    /// Expands all 16 interpreter-internal peephole superinstructions in this
    /// frame back into the normative portable Core `.kkb` ISA, remapping every
    /// `u32` jump target and `(offset, Span)` entry cleanly in two linear passes.
    pub fn defuse_frame_superinstructions(&self) -> Result<Lambda, String> {
        let code_len = self.code.len();
        let mut decoded: Vec<(usize, Opcode, usize)> = Vec::with_capacity((code_len / 2).max(4));
        let mut old_to_new: Vec<u32> = alloc::vec![u32::MAX; code_len + 1];
        let mut new_pc = 0usize;

        let mut pc = 0usize;
        while pc < code_len {
            let Some((op, next_pc)) = self.decode_instr_at(pc) else {
                return Err(alloc::format!(
                    "Cannot defuse invalid or truncated instruction at pc {}",
                    pc
                ));
            };
            old_to_new[pc] = u32::try_from(new_pc)
                .map_err(|_| "Defused bytecode offset exceeds u32::MAX".to_string())?;
            let expanded_len = match op {
                Opcode::LoadAdd
                | Opcode::LoadSub
                | Opcode::MoveAdd
                | Opcode::MoveSub
                | Opcode::LoadAddCon
                | Opcode::LoadSubCon
                | Opcode::MoveAddCon
                | Opcode::MoveSubCon
                | Opcode::LoadField => 7,
                Opcode::LoadJumpIfFalse | Opcode::LoadFieldAt => 8,
                Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => 12,
                _ => next_pc - pc,
            };
            new_pc = new_pc
                .checked_add(expanded_len)
                .ok_or_else(|| "Defused bytecode size overflow".to_string())?;
            decoded.push((pc, op, next_pc));
            pc = next_pc;
        }
        old_to_new[code_len] = u32::try_from(new_pc)
            .map_err(|_| "Defused bytecode offset exceeds u32::MAX".to_string())?;

        let remap = |old_target: u32| -> u32 {
            old_to_new
                .get(old_target as usize)
                .copied()
                .filter(|&v| v != u32::MAX)
                .unwrap_or(old_target)
        };

        let mut out_code = Vec::with_capacity(new_pc);
        let push_u16 = |buf: &mut Vec<u8>, v: u16| buf.extend_from_slice(&v.to_le_bytes());
        let push_u32 = |buf: &mut Vec<u8>, v: u32| buf.extend_from_slice(&v.to_le_bytes());

        for (op_pc, op, next_pc) in decoded {
            match op {
                Opcode::LoadAdd | Opcode::LoadSub => {
                    let a = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let b = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, a);
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, b);
                    out_code.push(if op == Opcode::LoadAdd {
                        Opcode::Add as u8
                    } else {
                        Opcode::Sub as u8
                    });
                }
                Opcode::MoveAdd | Opcode::MoveSub => {
                    let a = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let b = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    out_code.push(Opcode::Move as u8);
                    push_u16(&mut out_code, a);
                    out_code.push(Opcode::Move as u8);
                    push_u16(&mut out_code, b);
                    out_code.push(if op == Opcode::MoveAdd {
                        Opcode::Add as u8
                    } else {
                        Opcode::Sub as u8
                    });
                }
                Opcode::LoadAddCon | Opcode::LoadSubCon => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let c = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::Con as u8);
                    push_u16(&mut out_code, c);
                    out_code.push(if op == Opcode::LoadAddCon {
                        Opcode::Add as u8
                    } else {
                        Opcode::Sub as u8
                    });
                }
                Opcode::MoveAddCon | Opcode::MoveSubCon => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let c = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    out_code.push(Opcode::Move as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::Con as u8);
                    push_u16(&mut out_code, c);
                    out_code.push(if op == Opcode::MoveAddCon {
                        Opcode::Add as u8
                    } else {
                        Opcode::Sub as u8
                    });
                }
                Opcode::LoadJumpIfFalse => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let target = remap(self.read_u32_at(op_pc + 3).unwrap_or(0));
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::JumpIfFalse as u8);
                    push_u32(&mut out_code, target);
                }
                Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let c = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    let target = remap(self.read_u32_at(op_pc + 5).unwrap_or(0));
                    let cmp_op = match op {
                        Opcode::LoadConEqJump => Opcode::Equal,
                        Opcode::LoadConLtJump => Opcode::Less,
                        Opcode::LoadConLeJump => Opcode::LessEqual,
                        Opcode::LoadConGtJump => Opcode::Greater,
                        Opcode::LoadConGeJump => Opcode::GreaterEqual,
                        _ => unreachable!(),
                    };
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::Con as u8);
                    push_u16(&mut out_code, c);
                    out_code.push(cmp_op as u8);
                    out_code.push(Opcode::JumpIfFalse as u8);
                    push_u32(&mut out_code, target);
                }
                Opcode::LoadField => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let k = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::Con as u8);
                    push_u16(&mut out_code, k);
                    out_code.push(Opcode::Field as u8);
                }
                Opcode::LoadFieldAt => {
                    let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let slot = self.read_u16_at(op_pc + 3).unwrap_or(0);
                    let k = self.read_u16_at(op_pc + 5).unwrap_or(0);
                    out_code.push(Opcode::Load as u8);
                    push_u16(&mut out_code, l);
                    out_code.push(Opcode::FieldAt as u8);
                    push_u16(&mut out_code, slot);
                    push_u16(&mut out_code, k);
                }
                Opcode::Jump
                | Opcode::JumpIfFalse
                | Opcode::TryUnData
                | Opcode::TryUnLabel
                | Opcode::TryRecordField => {
                    let target = remap(self.read_u32_at(op_pc + 1).unwrap_or(0));
                    out_code.push(op as u8);
                    push_u32(&mut out_code, target);
                }
                Opcode::TryTupleLen => {
                    let len = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let target = remap(self.read_u32_at(op_pc + 3).unwrap_or(0));
                    out_code.push(Opcode::TryTupleLen as u8);
                    push_u16(&mut out_code, len);
                    push_u32(&mut out_code, target);
                }
                Opcode::TryListLen => {
                    let len = self.read_u16_at(op_pc + 1).unwrap_or(0);
                    let exact = self.code.get(op_pc + 3).copied().unwrap_or(0);
                    let target = remap(self.read_u32_at(op_pc + 4).unwrap_or(0));
                    out_code.push(Opcode::TryListLen as u8);
                    push_u16(&mut out_code, len);
                    out_code.push(exact);
                    push_u32(&mut out_code, target);
                }
                _ => out_code.extend_from_slice(&self.code[op_pc..next_pc]),
            }
        }

        let mut out_spans: Vec<(usize, Span)> = Vec::with_capacity(self.spans.len());
        for (old_off, sp) in &self.spans {
            let new_off = old_to_new
                .get(*old_off)
                .copied()
                .filter(|&v| v != u32::MAX)
                .map(|v| v as usize)
                .unwrap_or(*old_off);
            if let Some((prev_off, prev_sp)) = out_spans.last_mut() {
                if *prev_off == new_off {
                    *prev_sp = sp.clone();
                    continue;
                }
            }
            out_spans.push((new_off, sp.clone()));
        }

        Ok(Lambda {
            decls: self.decls,
            arity: self.arity,
            code: out_code,
            spans: out_spans,
            constants: self.constants.clone(),
            captures: self.captures.clone(),
        })
    }

    /// Runs load-time Vaporization-safe peephole superinstruction fusion over
    /// this verified [`Lambda`] and all nested constant lambdas, without ever
    /// fusing across a jump target.
    pub fn fuse_superinstructions(&mut self) {
        self.fuse_superinstructions_depth(0);
    }

    fn fuse_superinstructions_depth(&mut self, depth: usize) {
        if depth > 64 {
            return;
        }
        for c in &mut self.constants {
            fuse_data_lambdas(c, depth + 1);
        }
        self.fuse_frame_superinstructions();
    }

    fn fuse_frame_superinstructions(&mut self) {
        let code_len = self.code.len();
        if code_len < 5 {
            return;
        }
        let mut ops: Vec<(usize, Opcode, usize)> = Vec::with_capacity((code_len / 2).max(4));
        let mut is_jump_target: Vec<bool> = alloc::vec![false; code_len + 1];

        let mut pc = 0usize;
        while pc < code_len {
            let Some((op, next_pc)) = self.decode_instr_at(pc) else {
                return;
            };
            let target_opt = match op {
                Opcode::Jump
                | Opcode::JumpIfFalse
                | Opcode::TryUnData
                | Opcode::TryUnLabel
                | Opcode::TryRecordField => self.read_u32_at(pc + 1),
                Opcode::TryTupleLen | Opcode::LoadJumpIfFalse => self.read_u32_at(pc + 3),
                Opcode::TryListLen => self.read_u32_at(pc + 4),
                Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => self.read_u32_at(pc + 5),
                _ => None,
            };
            if let Some(t) = target_opt {
                if (t as usize) <= code_len {
                    is_jump_target[t as usize] = true;
                }
            }
            ops.push((pc, op, next_pc));
            pc = next_pc;
        }

        enum FusedItem {
            Raw(usize, Opcode, usize),
            Fused2(Opcode, u16, u16),
            FusedJump(Opcode, u16, u32),
            FusedCmpJump(Opcode, u16, u16, u32),
            FusedFieldAt(u16, u16, u16),
        }

        let n = ops.len();
        let mut items: Vec<(usize, usize, FusedItem)> = Vec::with_capacity(n);
        let mut old_to_new: Vec<u32> = alloc::vec![u32::MAX; code_len + 1];
        let mut fused_any = false;
        let mut new_pc = 0usize;
        let mut i = 0usize;

        while i < n {
            let (pc0, op0, next0) = ops[i];

            // 4-instruction compare-and-branch window
            if i + 3 < n
                && !is_jump_target[ops[i + 1].0]
                && !is_jump_target[ops[i + 2].0]
                && !is_jump_target[ops[i + 3].0]
                && op0 == Opcode::Load
                && ops[i + 1].1 == Opcode::Con
                && ops[i + 3].1 == Opcode::JumpIfFalse
            {
                let cmp_fused = match ops[i + 2].1 {
                    Opcode::Equal => Some(Opcode::LoadConEqJump),
                    Opcode::Less => Some(Opcode::LoadConLtJump),
                    Opcode::LessEqual => Some(Opcode::LoadConLeJump),
                    Opcode::Greater => Some(Opcode::LoadConGtJump),
                    Opcode::GreaterEqual => Some(Opcode::LoadConGeJump),
                    _ => None,
                };
                if let Some(fop) = cmp_fused {
                    let l = self.read_u16_at(pc0 + 1).unwrap_or(0);
                    let c = self.read_u16_at(ops[i + 1].0 + 1).unwrap_or(0);
                    let t = self.read_u32_at(ops[i + 3].0 + 1).unwrap_or(0);
                    let end_pc = ops[i + 3].2;
                    for &(old_p, _, _) in &ops[i..i + 4] {
                        old_to_new[old_p] = new_pc as u32;
                    }
                    items.push((pc0, end_pc, FusedItem::FusedCmpJump(fop, l, c, t)));
                    new_pc += 9;
                    fused_any = true;
                    i += 4;
                    continue;
                }
            }

            // 3-instruction arithmetic / field window
            if i + 2 < n && !is_jump_target[ops[i + 1].0] && !is_jump_target[ops[i + 2].0] {
                let op1 = ops[i + 1].1;
                let op2 = ops[i + 2].1;
                let fop = match (op0, op1, op2) {
                    (Opcode::Load, Opcode::Load, Opcode::Add) => Some(Opcode::LoadAdd),
                    (Opcode::Load, Opcode::Load, Opcode::Sub) => Some(Opcode::LoadSub),
                    (Opcode::Move, Opcode::Move, Opcode::Add) => Some(Opcode::MoveAdd),
                    (Opcode::Move, Opcode::Move, Opcode::Sub) => Some(Opcode::MoveSub),
                    (Opcode::Load, Opcode::Con, Opcode::Add) => Some(Opcode::LoadAddCon),
                    (Opcode::Load, Opcode::Con, Opcode::Sub) => Some(Opcode::LoadSubCon),
                    (Opcode::Move, Opcode::Con, Opcode::Add) => Some(Opcode::MoveAddCon),
                    (Opcode::Move, Opcode::Con, Opcode::Sub) => Some(Opcode::MoveSubCon),
                    (Opcode::Load, Opcode::Con, Opcode::Field) => {
                        let k = self.read_u16_at(ops[i + 1].0 + 1).unwrap_or(u16::MAX);
                        if matches!(self.constants.get(k as usize), Some(Data::String(_))) {
                            Some(Opcode::LoadField)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(fop) = fop {
                    let a = self.read_u16_at(pc0 + 1).unwrap_or(0);
                    let b = self.read_u16_at(ops[i + 1].0 + 1).unwrap_or(0);
                    let end_pc = ops[i + 2].2;
                    for &(old_p, _, _) in &ops[i..i + 3] {
                        old_to_new[old_p] = new_pc as u32;
                    }
                    items.push((pc0, end_pc, FusedItem::Fused2(fop, a, b)));
                    new_pc += 5;
                    fused_any = true;
                    i += 3;
                    continue;
                }
            }

            // 2-instruction branch / guarded field window
            if i + 1 < n && !is_jump_target[ops[i + 1].0] && op0 == Opcode::Load {
                match ops[i + 1].1 {
                    Opcode::JumpIfFalse => {
                        let l = self.read_u16_at(pc0 + 1).unwrap_or(0);
                        let t = self.read_u32_at(ops[i + 1].0 + 1).unwrap_or(0);
                        let end_pc = ops[i + 1].2;
                        old_to_new[pc0] = new_pc as u32;
                        old_to_new[ops[i + 1].0] = new_pc as u32;
                        items.push((pc0, end_pc, FusedItem::FusedJump(Opcode::LoadJumpIfFalse, l, t)));
                        new_pc += 7;
                        fused_any = true;
                        i += 2;
                        continue;
                    }
                    Opcode::FieldAt => {
                        let l = self.read_u16_at(pc0 + 1).unwrap_or(0);
                        let slot = self.read_u16_at(ops[i + 1].0 + 1).unwrap_or(0);
                        let k = self.read_u16_at(ops[i + 1].0 + 3).unwrap_or(0);
                        let end_pc = ops[i + 1].2;
                        old_to_new[pc0] = new_pc as u32;
                        old_to_new[ops[i + 1].0] = new_pc as u32;
                        items.push((pc0, end_pc, FusedItem::FusedFieldAt(l, slot, k)));
                        new_pc += 7;
                        fused_any = true;
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }

            old_to_new[pc0] = new_pc as u32;
            items.push((pc0, next0, FusedItem::Raw(pc0, op0, next0)));
            new_pc += next0 - pc0;
            i += 1;
        }

        if !fused_any {
            return;
        }
        old_to_new[code_len] = new_pc as u32;

        let remap = |old_target: u32| -> u32 {
            old_to_new
                .get(old_target as usize)
                .copied()
                .filter(|&v| v != u32::MAX)
                .unwrap_or(old_target)
        };

        let mut out_code = Vec::with_capacity(new_pc);
        let push_u16 = |buf: &mut Vec<u8>, v: u16| buf.extend_from_slice(&v.to_le_bytes());
        let push_u32 = |buf: &mut Vec<u8>, v: u32| buf.extend_from_slice(&v.to_le_bytes());

        for (_, _, item) in items {
            match item {
                FusedItem::Fused2(fop, a, b) => {
                    out_code.push(fop as u8);
                    push_u16(&mut out_code, a);
                    push_u16(&mut out_code, b);
                }
                FusedItem::FusedJump(fop, l, t) => {
                    out_code.push(fop as u8);
                    push_u16(&mut out_code, l);
                    push_u32(&mut out_code, remap(t));
                }
                FusedItem::FusedCmpJump(fop, l, c, t) => {
                    out_code.push(fop as u8);
                    push_u16(&mut out_code, l);
                    push_u16(&mut out_code, c);
                    push_u32(&mut out_code, remap(t));
                }
                FusedItem::FusedFieldAt(l, slot, k) => {
                    out_code.push(Opcode::LoadFieldAt as u8);
                    push_u16(&mut out_code, l);
                    push_u16(&mut out_code, slot);
                    push_u16(&mut out_code, k);
                }
                FusedItem::Raw(op_pc, op, next_pc) => match op {
                    Opcode::Jump
                    | Opcode::JumpIfFalse
                    | Opcode::TryUnData
                    | Opcode::TryUnLabel
                    | Opcode::TryRecordField => {
                        let t = remap(self.read_u32_at(op_pc + 1).unwrap_or(0));
                        out_code.push(op as u8);
                        push_u32(&mut out_code, t);
                    }
                    Opcode::TryTupleLen | Opcode::LoadJumpIfFalse => {
                        let a = self.read_u16_at(op_pc + 1).unwrap_or(0);
                        let t = remap(self.read_u32_at(op_pc + 3).unwrap_or(0));
                        out_code.push(op as u8);
                        push_u16(&mut out_code, a);
                        push_u32(&mut out_code, t);
                    }
                    Opcode::TryListLen => {
                        let len = self.read_u16_at(op_pc + 1).unwrap_or(0);
                        let exact = self.code.get(op_pc + 3).copied().unwrap_or(0);
                        let t = remap(self.read_u32_at(op_pc + 4).unwrap_or(0));
                        out_code.push(Opcode::TryListLen as u8);
                        push_u16(&mut out_code, len);
                        out_code.push(exact);
                        push_u32(&mut out_code, t);
                    }
                    Opcode::LoadConEqJump
                    | Opcode::LoadConLtJump
                    | Opcode::LoadConLeJump
                    | Opcode::LoadConGtJump
                    | Opcode::LoadConGeJump => {
                        let l = self.read_u16_at(op_pc + 1).unwrap_or(0);
                        let c = self.read_u16_at(op_pc + 3).unwrap_or(0);
                        let t = remap(self.read_u32_at(op_pc + 5).unwrap_or(0));
                        out_code.push(op as u8);
                        push_u16(&mut out_code, l);
                        push_u16(&mut out_code, c);
                        push_u32(&mut out_code, t);
                    }
                    _ => out_code.extend_from_slice(&self.code[op_pc..next_pc]),
                },
            }
        }

        let mut out_spans: Vec<(usize, Span)> = Vec::with_capacity(self.spans.len());
        for (old_off, sp) in core::mem::take(&mut self.spans) {
            let new_off = old_to_new
                .get(old_off)
                .copied()
                .filter(|&v| v != u32::MAX)
                .map(|v| v as usize)
                .unwrap_or(old_off);
            if let Some((prev_off, prev_sp)) = out_spans.last_mut() {
                if *prev_off == new_off {
                    *prev_sp = sp;
                    continue;
                }
            }
            out_spans.push((new_off, sp));
        }

        self.code = out_code;
        self.spans = out_spans;
    }
}

fn fuse_data_lambdas(data: &mut Data, depth: usize) {
    if depth > 64 {
        return;
    }
    match data {
        Data::Lambda(arc) => {
            Arc::make_mut(arc).fuse_superinstructions_depth(depth);
        }
        Data::List(slice) if slice.iter().any(data_contains_lambda) => {
            let mut v: Vec<Data> = slice.iter().cloned().collect();
            for item in &mut v {
                fuse_data_lambdas(item, depth + 1);
            }
            *data = Data::list(v);
        }
        Data::Tuple(tup) if tup.iter().any(data_contains_lambda) => {
            let mut v: Vec<Data> = tup.iter().cloned().collect();
            for item in &mut v {
                fuse_data_lambdas(item, depth + 1);
            }
            *data = Data::tuple(v);
        }
        Data::Record(rec) if rec.iter().any(|(_, v)| data_contains_lambda(v)) => {
            let mut map = alloc::collections::BTreeMap::new();
            for (k, v) in rec.iter() {
                let mut nv = v.clone();
                fuse_data_lambdas(&mut nv, depth + 1);
                map.insert(k.to_string(), nv);
            }
            *data = Data::record(map);
        }
        Data::Label(lbl) if data_contains_lambda(&lbl.1) => {
            let mut inner = lbl.1.clone();
            fuse_data_lambdas(&mut inner, depth + 1);
            *data = Data::label(lbl.0.clone(), inner);
        }
        Data::Map(m)
            if m.iter()
                .any(|(k, v)| data_contains_lambda(k) || data_contains_lambda(v)) =>
        {
            let mut nm = alloc::collections::BTreeMap::new();
            for (k, v) in m.iter() {
                let mut nk = k.clone();
                let mut nv = v.clone();
                fuse_data_lambdas(&mut nk, depth + 1);
                fuse_data_lambdas(&mut nv, depth + 1);
                nm.insert(nk, nv);
            }
            *data = Data::map(nm);
        }
        Data::Set(s) if s.iter().any(data_contains_lambda) => {
            let mut ns = alloc::collections::BTreeSet::new();
            for k in s.iter() {
                let mut nk = k.clone();
                fuse_data_lambdas(&mut nk, depth + 1);
                ns.insert(nk);
            }
            *data = Data::set(ns);
        }
        Data::PartialBuiltin(pb) if pb.0.args.iter().any(data_contains_lambda) => {
            let mut args = pb.0.args.clone();
            for a in &mut args {
                fuse_data_lambdas(a, depth + 1);
            }
            *data = Data::partial_builtin(pb.0.builtin, args);
        }
        Data::HostFn(hf) if hf.captured_args().iter().any(data_contains_lambda) => {
            let mut args = hf.captured_args().to_vec();
            for a in &mut args {
                fuse_data_lambdas(a, depth + 1);
            }
            if args.as_slice() != hf.captured_args() {
                if let Some(updated) = hf.with_captured_args(args) {
                    *hf = updated;
                }
            }
        }
        _ => {}
    }
}

fn data_contains_lambda(data: &Data) -> bool {
    let mut stack = alloc::vec![data];
    let mut steps = 0usize;
    while let Some(d) = stack.pop() {
        steps += 1;
        if steps > 4096 {
            return true;
        }
        match d {
            Data::Lambda(_) => return true,
            Data::List(s) => stack.extend(s.iter()),
            Data::Tuple(t) => stack.extend(t.iter()),
            Data::Record(r) => {
                for (_, v) in r.iter() {
                    stack.push(v);
                }
            }
            Data::Label(l) => stack.push(&l.1),
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    stack.push(k);
                    stack.push(v);
                }
            }
            Data::Set(s) => stack.extend(s.iter()),
            Data::PartialBuiltin(pb) => stack.extend(pb.0.args.iter()),
            Data::HostFn(hf) => stack.extend(hf.captured_args().iter()),
            _ => {}
        }
    }
    false
}

impl fmt::Display for Lambda {
    /// Dump a human-readable breakdown of a `Lambda`'s bytecode.
    /// Including constants, captures, arity, and variables declared.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Dumping Constants:")?;
        for constant in self.constants.iter() {
            writeln!(f, "{:?}", constant)?;
        }

        writeln!(f, "Dumping Captures:")?;
        for capture in self.captures.iter() {
            writeln!(f, "{:?}", capture)?;
        }

        writeln!(f, "Dumping Arity: {}", self.arity)?;
        writeln!(f, "Dumping Variables: {:?}", self.decls)?;

        writeln!(f, "Dumping Bytecode:")?;
        writeln!(f, "Inst\tArgs")?;

        let mut index = 0usize;

        while index < self.code.len() {
            let Some((opcode, next_pc)) = self.decode_instr_at(index) else {
                writeln!(f, "Invalid Opcode or truncated operand at index {}", index)?;
                break;
            };

            write!(f, "{:?}\t", opcode)?;

            match opcode {
                Opcode::NotInit
                | Opcode::Del
                | Opcode::Copy
                | Opcode::Call
                | Opcode::CallSelf
                | Opcode::Handler
                | Opcode::Effect
                | Opcode::UnData
                | Opcode::UnLabel
                | Opcode::Field
                | Opcode::UnRecord
                | Opcode::Add
                | Opcode::Sub
                | Opcode::Neg
                | Opcode::Concat
                | Opcode::SeqConcat
                | Opcode::Mul
                | Opcode::Div
                | Opcode::Rem
                | Opcode::Pow
                | Opcode::Equal
                | Opcode::NotEqual
                | Opcode::Less
                | Opcode::Greater
                | Opcode::LessEqual
                | Opcode::GreaterEqual
                | Opcode::MatchFail
                | Opcode::LoadSelf
                | Opcode::Raise
                | Opcode::Warn
                | Opcode::Restart
                | Opcode::IsCondition
                | Opcode::Defer
                | Opcode::EnterDeferScope
                | Opcode::ExitDeferScope
                | Opcode::IsRecord
                | Opcode::Noop => writeln!(f)?,

                Opcode::CallN | Opcode::CallSelfN => {
                    let Some(argc) = self.read_u8_at(index + 1) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}", argc)?;
                }

                Opcode::Con
                | Opcode::Closure
                | Opcode::Capture
                | Opcode::Save
                | Opcode::SaveCap
                | Opcode::Load
                | Opcode::Move
                | Opcode::LoadCap
                | Opcode::TakeCap
                | Opcode::Tuple
                | Opcode::List
                | Opcode::Record
                | Opcode::RecordUpdate
                | Opcode::UnTuple
                | Opcode::UnList
                | Opcode::UnListSlice
                | Opcode::Return
                | Opcode::TailCall
                | Opcode::TailCallSelf => {
                    let Some(v) = self.read_u16_at(index + 1) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}", v)?;
                }

                Opcode::TailCallN | Opcode::TailCallSelfN => {
                    let (Some(argc), Some(locals)) =
                        (self.read_u8_at(index + 1), self.read_u16_at(index + 2))
                    else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}", argc, locals)?;
                }

                Opcode::Jump
                | Opcode::JumpIfFalse
                | Opcode::TryUnData
                | Opcode::TryUnLabel
                | Opcode::TryRecordField => {
                    let Some(target) = self.read_u32_at(index + 1) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}", target)?;
                }

                Opcode::FieldAt
                | Opcode::LoadAdd
                | Opcode::LoadSub
                | Opcode::MoveAdd
                | Opcode::MoveSub
                | Opcode::LoadAddCon
                | Opcode::LoadSubCon
                | Opcode::MoveAddCon
                | Opcode::MoveSubCon
                | Opcode::LoadField
                | Opcode::TakeField => {
                    let (Some(a), Some(b)) =
                        (self.read_u16_at(index + 1), self.read_u16_at(index + 3))
                    else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}", a, b)?;
                }

                Opcode::TryTupleLen | Opcode::LoadJumpIfFalse => {
                    let (Some(a), Some(target)) =
                        (self.read_u16_at(index + 1), self.read_u32_at(index + 3))
                    else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}", a, target)?;
                }

                Opcode::LoadFieldAt | Opcode::TakeFieldAt => {
                    let (Some(local), Some(slot), Some(key_con)) = (
                        self.read_u16_at(index + 1),
                        self.read_u16_at(index + 3),
                        self.read_u16_at(index + 5),
                    ) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}\t{}", local, slot, key_con)?;
                }

                Opcode::TryListLen => {
                    let (Some(len), Some(exact), Some(target)) = (
                        self.read_u16_at(index + 1),
                        self.read_u8_at(index + 3),
                        self.read_u32_at(index + 4),
                    ) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}\t{}", len, exact, target)?;
                }

                Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump => {
                    let (Some(local), Some(con), Some(target)) = (
                        self.read_u16_at(index + 1),
                        self.read_u16_at(index + 3),
                        self.read_u32_at(index + 5),
                    ) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    writeln!(f, "{}\t{}\t{}", local, con, target)?;
                }

                Opcode::InitRecGroup => {
                    let Some(count) = self.read_u16_at(index + 1).map(usize::from) else {
                        writeln!(f, "<truncated>")?;
                        break;
                    };
                    let mut slots = Vec::with_capacity(count);
                    let mut truncated = false;
                    for i in 0..count {
                        let Some(slot) = self.read_u16_at(index + 3 + i * 2) else {
                            truncated = true;
                            break;
                        };
                        slots.push(slot.to_string());
                    }
                    if truncated {
                        writeln!(f, "<truncated>")?;
                        break;
                    }
                    writeln!(f, "{}\t[{}]", count, slots.join(", "))?;
                }
            }

            index = next_pc;
        }

        fmt::Result::Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_rejects_crafted_init_rec_group_truncated_operands_bad_closure_and_mid_instr_jumps() {
        // 1. Crafted InitRecGroup claiming huge count must fail cleanly (no OOM panic).
        let mut l = Lambda::empty();
        l.decls = 1;
        l.emit(Opcode::InitRecGroup);
        l.emit_u16(50_000);
        assert!(!l.verify(), "huge InitRecGroup count must fail verification");

        // 2. Truncated u16 operand at EOF must fail verification.
        let mut l2 = Lambda::empty();
        l2.constants.push(Data::Integer(1));
        l2.emit(Opcode::Con);
        // No operand bytes at all:
        assert!(!l2.verify(), "missing u16 operand at EOF must fail");
        l2.emit_u8(0x00); // only 1 byte of 2-byte u16 operand
        assert!(!l2.verify(), "truncated u16 operand must fail");

        // 3. Opcode::Closure referencing a non-Lambda constant must fail.
        let mut l3 = Lambda::empty();
        l3.constants.push(Data::Integer(42));
        l3.emit(Opcode::Closure);
        l3.emit_u16(0);
        assert!(!l3.verify(), "Closure pointing at Int constant must fail");

        // 4. Jump landing in the middle of a multi-byte Jump instruction must fail.
        let mut l4 = Lambda::empty();
        l4.emit(Opcode::Jump);
        l4.emit_u32(2); // offset 2 is mid-instruction of Jump at 0..5
        assert!(!l4.verify(), "mid-instruction jump target must fail");

        // 5. Stack underflow at entry must fail CFG verification.
        let mut l5 = Lambda::empty();
        l5.emit(Opcode::Add);
        assert!(
            l5.verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack underflow"),
            "Add on empty stack must fail with stack underflow"
        );

        // 6. Branch stack-height mismatch at merge point must fail CFG verification.
        let mut l6 = Lambda::empty();
        l6.constants.push(Data::Boolean(true));
        l6.constants.push(Data::Integer(1));
        l6.emit(Opcode::Con);
        l6.emit_u16(0); // h = 1
        let j_else = l6.emit_jump(Opcode::JumpIfFalse); // both arms h = 0
        // then branch pushes 2 values (h = 2)
        l6.emit(Opcode::Con);
        l6.emit_u16(1);
        l6.emit(Opcode::Con);
        l6.emit_u16(1);
        let j_end = l6.emit_jump(Opcode::Jump);
        // else branch pushes 1 value (h = 1)
        l6.patch_jump(j_else).unwrap();
        l6.emit(Opcode::Con);
        l6.emit_u16(1);
        l6.patch_jump(j_end).unwrap(); // merge mismatch: 2 vs 1
        l6.emit(Opcode::Noop);
        assert!(
            l6.verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "branch height mismatch must fail CFG verifier"
        );

        // 7. Root lambda reaching EOF with wrong height (2 instead of 1) must fail.
        let mut l7 = Lambda::empty();
        l7.constants.push(Data::Integer(1));
        l7.emit(Opcode::Con);
        l7.emit_u16(0);
        l7.emit(Opcode::Con);
        l7.emit_u16(0);
        assert!(
            l7.verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height 2"),
            "root lambda leaving 2 values on stack must fail"
        );

        // 8. Opcode::Return inside root lambda must fail.
        let mut l8 = Lambda::empty();
        l8.constants.push(Data::Unit);
        l8.emit(Opcode::Con);
        l8.emit_u16(0);
        l8.emit(Opcode::Return);
        l8.emit_u16(0);
        assert!(
            l8.verify_detailed()
                .unwrap_err()
                .message()
                .contains("root lambda"),
            "Return inside root lambda must fail"
        );

        // 9. Child closure with out-of-bounds Captured::Local or falling off EOF must fail.
        let mut bad_cap_child = Lambda::with_arity(1);
        bad_cap_child.captures.push(Captured::Local(5));
        bad_cap_child.emit(Opcode::Return);
        bad_cap_child.emit_u16(0);
        let mut l9 = Lambda::empty();
        l9.decls = 1;
        l9.constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_cap_child)));
        l9.emit(Opcode::Closure);
        l9.emit_u16(0);
        assert!(
            l9.verify_detailed()
                .unwrap_err()
                .message()
                .contains("out of parent decls"),
            "out-of-bounds closure capture must fail"
        );

        let mut eof_child = Lambda::with_arity(1);
        eof_child.emit(Opcode::Noop); // falls off EOF without Return
        let mut l10 = Lambda::empty();
        l10.constants
            .push(Data::Lambda(alloc::sync::Arc::new(eof_child)));
        l10.emit(Opcode::Closure);
        l10.emit_u16(0);
        assert!(
            l10.verify_detailed()
                .unwrap_err()
                .message()
                .contains("falls off EOF"),
            "callable lambda falling off EOF without Return must fail"
        );

        // 10. Child closure with Return discarding wrong local count must fail.
        let mut bad_ret_child = Lambda::with_arity(1);
        bad_ret_child.decls = 2;
        bad_ret_child.emit(Opcode::Return);
        bad_ret_child.emit_u16(1); // mismatch: 1 != 2
        let mut l11 = Lambda::empty();
        l11.constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_ret_child)));
        l11.emit(Opcode::Closure);
        l11.emit_u16(0);
        assert!(
            l11.verify_detailed()
                .unwrap_err()
                .message()
                .contains("discards 1 locals"),
            "Return discarding wrong local count must fail"
        );

        // 11. FieldAt / LoadFieldAt referencing a non-String constant must fail.
        let mut l12 = Lambda::empty();
        l12.constants.push(Data::Integer(99));
        l12.emit(Opcode::Con);
        l12.emit_u16(0);
        l12.emit(Opcode::FieldAt);
        l12.emit_u16(0);
        l12.emit_u16(0);
        assert!(
            l12.verify_detailed()
                .unwrap_err()
                .message()
                .contains("does not point to Data::String"),
            "FieldAt with Int key constant must fail"
        );

        // 12. CallSelfN with mismatched arity must fail, while matching arity passes.
        let mut bad_self_n = Lambda::with_arity(2);
        bad_self_n.emit(Opcode::CallSelfN);
        bad_self_n.emit_u8(1); // mismatch: lambda arity is 2
        bad_self_n.emit(Opcode::Return);
        bad_self_n.emit_u16(0);
        assert!(
            bad_self_n
                .verify_callable_detailed(0)
                .unwrap_err()
                .message()
                .contains("does not match lambda arity 2")
        );

        let mut ok_self_n = Lambda::with_arity(2);
        ok_self_n.emit(Opcode::TailCallSelfN);
        ok_self_n.emit_u8(2);
        ok_self_n.emit_u16(0);
        ok_self_n.emit(Opcode::Return);
        ok_self_n.emit_u16(0);
        assert!(ok_self_n.verify_callable_detailed(0).is_ok());
    }

    #[test]
    fn verify_exhaustive_merge_point_stack_heights_underflow_and_nested_captures() {
        // --- Part A: Merge-point stack-height equality across branch, match, and loop edges ---

        // A1. Backward loop edge leaking 1 value per iteration must fail at merge pc 0.
        let mut loop_leak = Lambda::empty();
        loop_leak.constants.push(Data::Integer(1));
        loop_leak.emit(Opcode::Con);
        loop_leak.emit_u16(0); // pc 0: h=0 -> h=1
        loop_leak.emit(Opcode::Jump);
        loop_leak.emit_u32(0); // back-edge to pc 0 with h=1 != 0
        assert!(
            loop_leak
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "backward loop leaking stack slot must fail merge check"
        );

        // A2. Valid balanced backward loop (height 0 -> push -> pop -> Jump 0) with exit passes.
        let mut loop_ok = Lambda::empty();
        loop_ok.constants.push(Data::Boolean(false));
        loop_ok.constants.push(Data::Integer(42));
        let loop_head = loop_ok.code.len();
        loop_ok.emit(Opcode::Con);
        loop_ok.emit_u16(0); // h = 1
        let j_exit = loop_ok.emit_jump(Opcode::JumpIfFalse); // both arms h = 0
        loop_ok.emit(Opcode::Jump);
        loop_ok.emit_u32(loop_head as u32); // back-edge h = 0 == 0
        loop_ok.patch_jump(j_exit).unwrap();
        loop_ok.emit(Opcode::Con);
        loop_ok.emit_u16(1); // exit h = 1
        assert!(loop_ok.verify_detailed().is_ok());

        // A3. TryUnLabel match-vs-fail diamond with wrong fail-path height must fail.
        let mut bad_try_label = Lambda::empty();
        bad_try_label.constants.push(Data::label("Some", Data::Integer(1)));
        bad_try_label.constants.push(Data::string("Some"));
        bad_try_label.emit(Opcode::Con);
        bad_try_label.emit_u16(0); // h = 1
        bad_try_label.emit(Opcode::Con);
        bad_try_label.emit_u16(1); // h = 2
        let j_fail = bad_try_label.emit_jump(Opcode::TryUnLabel);
        // match path: h = 1; jump to merge
        let j_merge = bad_try_label.emit_jump(Opcode::Jump);
        // fail path: h = 0; forget to push a replacement -> merge sees 0 vs 1
        bad_try_label.patch_jump(j_fail).unwrap();
        bad_try_label.patch_jump(j_merge).unwrap();
        bad_try_label.emit(Opcode::Con);
        bad_try_label.emit_u16(0);
        assert!(
            bad_try_label
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "TryUnLabel branch height mismatch must fail"
        );

        // A4. TryTupleLen, TryListLen, and TryRecordField branch mismatches must fail.
        let mut bad_tuple_len = Lambda::empty();
        bad_tuple_len.constants.push(Data::Unit);
        bad_tuple_len.emit(Opcode::Con);
        bad_tuple_len.emit_u16(0); // h = 1
        let patch_tl = bad_tuple_len.emit_try_tuple_len(2).unwrap();
        // fallthrough h = 1, fail target h = 0 -> landing at same instruction mismatches
        bad_tuple_len.patch_jump(patch_tl).unwrap();
        bad_tuple_len.emit(Opcode::Noop);
        assert!(
            bad_tuple_len
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "TryTupleLen fallthrough vs fail merge mismatch must fail"
        );

        let mut bad_list_len = Lambda::empty();
        bad_list_len.constants.push(Data::Unit);
        bad_list_len.emit(Opcode::Con);
        bad_list_len.emit_u16(0); // h = 1
        let patch_ll = bad_list_len.emit_try_list_len(1, true).unwrap();
        bad_list_len.patch_jump(patch_ll).unwrap();
        bad_list_len.emit(Opcode::Noop);
        assert!(
            bad_list_len
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "TryListLen fallthrough vs fail merge mismatch must fail"
        );

        let mut bad_rec_field = Lambda::empty();
        bad_rec_field.constants.push(Data::Unit);
        bad_rec_field.constants.push(Data::string("x"));
        bad_rec_field.emit(Opcode::Con);
        bad_rec_field.emit_u16(0); // h = 1
        bad_rec_field.emit(Opcode::Con);
        bad_rec_field.emit_u16(1); // h = 2
        let j_rf = bad_rec_field.emit_jump(Opcode::TryRecordField); // match h = 2, fail h = 1
        bad_rec_field.patch_jump(j_rf).unwrap();
        bad_rec_field.emit(Opcode::Del); // merge sees 2 vs 1
        assert!(
            bad_rec_field
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("stack height mismatch"),
            "TryRecordField fallthrough vs fail merge mismatch must fail"
        );

        // --- Part B: Stack underflow across every distinct arity class ---
        let underflow_cases: Vec<(&str, Lambda)> = vec![
            ("Copy at h=0", {
                let mut l = Lambda::empty();
                l.emit(Opcode::Copy);
                l
            }),
            ("Del at h=0", {
                let mut l = Lambda::empty();
                l.emit(Opcode::Del);
                l
            }),
            ("JumpIfFalse at h=0", {
                let mut l = Lambda::empty();
                let j = l.emit_jump(Opcode::JumpIfFalse);
                l.patch_jump(j).unwrap();
                l
            }),
            ("UnTuple at h=0", {
                let mut l = Lambda::empty();
                l.emit(Opcode::UnTuple);
                l.emit_u16(0);
                l
            }),
            ("Call at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Call);
                l
            }),
            ("CallN(2) at h=2 (needs 3)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::CallN);
                l.emit_u8(2);
                l
            }),
            ("UnRecord at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::UnRecord);
                l
            }),
            ("Restart at h=2 (needs 3)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Restart);
                l
            }),
            ("Tuple(3) at h=2", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                l.emit(Opcode::Tuple);
                l.emit_u16(3);
                l
            }),
            ("Record(2) at h=3 (needs 4)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                for _ in 0..3 {
                    l.emit(Opcode::Con);
                    l.emit_u16(0);
                }
                l.emit(Opcode::Record);
                l.emit_u16(2);
                l
            }),
            ("RecordUpdate(1) at h=2 (needs 3)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                for _ in 0..2 {
                    l.emit(Opcode::Con);
                    l.emit_u16(0);
                }
                l.emit(Opcode::RecordUpdate);
                l.emit_u16(1);
                l
            }),
            ("TryUnData at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.emit_u16(0);
                let j = l.emit_jump(Opcode::TryUnData);
                l.patch_jump(j).unwrap();
                l
            }),
            ("Return at h=0 in callable after Del", {
                let mut child = Lambda::with_arity(1);
                child.emit(Opcode::Del); // entry h=1 -> h=0
                child.emit(Opcode::Return);
                child.emit_u16(0);
                let mut root = Lambda::empty();
                root.constants.push(Data::Lambda(alloc::sync::Arc::new(child)));
                root.emit(Opcode::Closure);
                root.emit_u16(0);
                root
            }),
        ];
        for (label, lam) in underflow_cases {
            let err = lam
                .verify_detailed()
                .expect_err(&alloc::format!("{} must fail verification", label));
            assert!(
                err.message().contains("stack underflow") || err.message().contains("stack height 0"),
                "case `{}` returned unexpected error: {}",
                label,
                err
            );
        }

        // --- Part C: Child & grandchild closure capture bounds ---

        // C1. Child capturing Nonlocal(0) when root has 0 captures must fail.
        let mut bad_nonlocal = Lambda::with_arity(1);
        bad_nonlocal.captures.push(Captured::Nonlocal(0));
        bad_nonlocal.emit(Opcode::Return);
        bad_nonlocal.emit_u16(0);
        let mut root_c1 = Lambda::empty();
        root_c1.decls = 1;
        root_c1
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_nonlocal)));
        root_c1.emit(Opcode::Closure);
        root_c1.emit_u16(0);
        assert!(
            root_c1
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("out of parent captures"),
            "Captured::Nonlocal(0) against 0-capture root must fail"
        );

        // C2. 3-level nested grandchild closure with out-of-bounds Nonlocal(1) against 1-capture child.
        let mut bad_grandchild = Lambda::with_arity(1);
        bad_grandchild.captures.push(Captured::Nonlocal(1)); // child only has 1 capture (idx 0)
        bad_grandchild.emit(Opcode::Return);
        bad_grandchild.emit_u16(0);

        let mut mid_child = Lambda::with_arity(1);
        mid_child.decls = 1;
        mid_child.captures.push(Captured::Local(0)); // valid against root.decls = 1
        mid_child
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_grandchild)));
        mid_child.emit(Opcode::Del); // drop arg
        mid_child.emit(Opcode::Closure);
        mid_child.emit_u16(0);
        mid_child.emit(Opcode::Return);
        mid_child.emit_u16(1);

        let mut root_c2 = Lambda::empty();
        root_c2.decls = 1;
        root_c2
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(mid_child)));
        root_c2.emit(Opcode::Closure);
        root_c2.emit_u16(0);
        assert!(
            root_c2
                .verify_detailed()
                .unwrap_err()
                .message()
                .contains("out of parent captures"),
            "grandchild Nonlocal(1) out of child captures(1) must fail"
        );

        // C3. Valid 3-level nested closure (root -> child -> grandchild) passes cleanly.
        let mut ok_grandchild = Lambda::with_arity(1);
        ok_grandchild.captures.push(Captured::Nonlocal(0));
        ok_grandchild.captures.push(Captured::Local(0));
        ok_grandchild.emit(Opcode::Del);
        ok_grandchild.emit(Opcode::LoadCap);
        ok_grandchild.emit_u16(0);
        ok_grandchild.emit(Opcode::Return);
        ok_grandchild.emit_u16(0);

        let mut ok_child = Lambda::with_arity(1);
        ok_child.decls = 1;
        ok_child.captures.push(Captured::Local(0));
        ok_child
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(ok_grandchild)));
        ok_child.emit(Opcode::Del);
        ok_child.emit(Opcode::Closure);
        ok_child.emit_u16(0);
        ok_child.emit(Opcode::Return);
        ok_child.emit_u16(1);

        let mut root_c3 = Lambda::empty();
        root_c3.decls = 1;
        root_c3
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(ok_child)));
        root_c3.emit(Opcode::Closure);
        root_c3.emit_u16(0);
        assert!(root_c3.verify_detailed().is_ok());

        // C4. LoadCap out of lambda's own captures bounds must fail.
        let mut bad_loadcap = Lambda::with_arity(1);
        bad_loadcap.captures.push(Captured::Local(0));
        bad_loadcap.emit(Opcode::Del);
        bad_loadcap.emit(Opcode::LoadCap);
        bad_loadcap.emit_u16(1); // only 1 capture (idx 0)
        bad_loadcap.emit(Opcode::Return);
        bad_loadcap.emit_u16(0);
        let mut root_c4 = Lambda::empty();
        root_c4.decls = 1;
        root_c4
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_loadcap)));
        root_c4.emit(Opcode::Closure);
        root_c4.emit_u16(0);
        assert!(
            !root_c4.verify(),
            "LoadCap referencing capture idx >= captures.len() must fail"
        );
    }

    #[test]
    fn r4_m1_mutated_captures_budgeted_dedups_children_and_bounds_const_stack() {
        use alloc::sync::Arc;

        // 1. Child with 4,096 captures repeated 4,096 times in parent.constants:
        //    per-frame `applied_children` skips repeated child pointers in O(1)
        //    and avoids O(N * K) cache-hit cloning/iteration.
        let mut child = Lambda::with_arity(1);
        child.captures = (0..4_096).map(Captured::Nonlocal).collect();
        child.emit(Opcode::SaveCap);
        child.emit_u16(4_095);
        child.emit(Opcode::Return);
        child.emit_u16(0);
        let child_arc = Arc::new(child);

        let mut parent = Lambda::with_arity(1);
        parent.captures = (0..4_096).map(Captured::Local).collect();
        parent.constants = alloc::vec![Data::Lambda(child_arc.clone()); 4_096];
        parent.emit(Opcode::Return);
        parent.emit_u16(0);

        let mut scan_ops = 0usize;
        let res = parent
            .mutated_captures_budgeted(&mut scan_ops, 50_000)
            .expect("R4-M1: repeated child Arc<Lambda> must finish within linear budget");
        assert_eq!(res.len(), 4_096);
        assert!(res[4_095]);
        assert!(!res[0]);
        assert!(
            scan_ops < 20_000,
            "R4-M1: expected linear scan_ops, got {}",
            scan_ops
        );

        // Tight budget must fail with `None` before scanning all 4,096 constants.
        let mut tight_ops = 0usize;
        assert!(parent.mutated_captures_budgeted(&mut tight_ops, 100).is_none());

        // 2. Shared compound DAG (depth 20 binary list DAG = 2^20 logical paths)
        //    must deduplicate via `Data::heap_identity()` in O(depth).
        let mut dag = Data::list(alloc::vec![Data::Lambda(child_arc.clone())]);
        for _ in 0..20 {
            dag = Data::list(alloc::vec![dag.clone(), dag]);
        }
        let mut dag_parent = Lambda::with_arity(1);
        dag_parent.captures = (0..4_096).map(Captured::Local).collect();
        dag_parent.constants.push(dag);
        dag_parent.emit(Opcode::Return);
        dag_parent.emit_u16(0);

        let mut dag_ops = 0usize;
        let dag_res = dag_parent
            .mutated_captures_budgeted(&mut dag_ops, 20_000)
            .expect("R4-M1: shared compound DAG must deduplicate via heap_identity");
        assert!(dag_res[4_095]);
        assert!(
            dag_ops < 2_000,
            "R4-M1: expected O(depth) scan_ops on shared DAG, got {}",
            dag_ops
        );

        // 3. Oversized constant pool (> 65_536) must fail closed under unbounded
        //    budget and return `None` promptly under tight budget.
        let mut huge_consts = Lambda::with_arity(1);
        huge_consts.captures = alloc::vec![Captured::Local(0)];
        huge_consts.constants = alloc::vec![Data::Integer(1); 70_000];
        huge_consts.emit(Opcode::Return);
        huge_consts.emit_u16(0);

        let mut tight_huge = 0usize;
        assert!(huge_consts.mutated_captures_budgeted(&mut tight_huge, 50).is_none());
        let mut unbounded_huge = 0usize;
        let fail_closed = huge_consts
            .mutated_captures_budgeted(&mut unbounded_huge, usize::MAX)
            .expect("R4-M1: unbounded scan hitting MAX_CONST_STACK must fail closed");
        assert_eq!(fail_closed, alloc::vec![true]);
    }

    #[test]
    fn host_fn_constant_walkers_verify_std_effects_mutated_captures_and_fusion() {
        use crate::{
            closure::{Closure, Upvalue, UpvalueCell},
            data::HostFnHandle,
            effect::{EffectId, CONDITION_EFFECT_ID, EXEC_SHELL_EFFECT_ID},
        };
        use alloc::{boxed::Box, string::ToString, sync::Arc};

        let base_hf = HostFnHandle::new_curried("hold", 2, true, |args| Ok(args[0].clone()));

        // 1a. `verify_detailed` rejects a curried `Data::HostFn` wrapping a malformed `Data::Lambda`
        //     (both unbound capture and stack underflow).
        let mut bad_unbound = Lambda::with_arity(1);
        bad_unbound.captures.push(Captured::Local(0));
        bad_unbound.emit(Opcode::Return);
        bad_unbound.emit_u16(0);
        let hf_unbound = base_hf
            .invoke(Data::Lambda(Arc::new(bad_unbound)))
            .expect("partial apply malformed lambda");

        let mut root_unbound = Lambda::empty();
        root_unbound.constants.push(hf_unbound);
        root_unbound.emit(Opcode::Con);
        root_unbound.emit_u16(0);
        let err_unbound = root_unbound
            .verify_detailed()
            .expect_err("HostFn wrapping lambda with unbound capture must fail verification");
        assert!(
            err_unbound.message().contains("unbound capture"),
            "unexpected error: {}",
            err_unbound
        );

        let mut bad_underflow = Lambda::with_arity(1);
        bad_underflow.emit(Opcode::Add);
        bad_underflow.emit(Opcode::Return);
        bad_underflow.emit_u16(0);
        let hf_underflow = base_hf
            .invoke(Data::Lambda(Arc::new(bad_underflow)))
            .expect("partial apply underflow lambda");

        let mut root_underflow = Lambda::empty();
        root_underflow.constants.push(hf_underflow);
        root_underflow.emit(Opcode::Con);
        root_underflow.emit_u16(0);
        let err_underflow = root_underflow
            .verify_detailed()
            .expect_err("HostFn wrapping underflowing lambda must fail verification");
        assert!(
            err_underflow.message().contains("stack underflow"),
            "unexpected error: {}",
            err_underflow
        );

        // 1b. `verify_detailed` rejects a curried `Data::HostFn` wrapping a forged reserved EffectId < 100.
        let forged_eff = Data::Effect(Box::new((
            EffectId::from_raw_unchecked(42),
            "Forged-Reserved".to_string(),
        )));
        let hf_forged = base_hf
            .invoke(forged_eff)
            .expect("partial apply forged reserved effect");
        let mut root_forged = Lambda::empty();
        root_forged.constants.push(hf_forged);
        root_forged.emit(Opcode::Con);
        root_forged.emit_u16(0);
        let err_forged = root_forged
            .verify_detailed()
            .expect_err("HostFn wrapping forged reserved EffectId < 100 must fail verification");
        assert!(
            err_forged.message().contains("invalid reserved EffectId"),
            "unexpected error: {}",
            err_forged
        );

        // 1c. Clean curried `Data::HostFn` wrapping a valid zero-capture `Data::Lambda` passes verification.
        let mut ok_lam = Lambda::with_arity(1);
        ok_lam.emit(Opcode::Return);
        ok_lam.emit_u16(0);
        let hf_clean = base_hf
            .invoke(Data::Lambda(Arc::new(ok_lam)))
            .expect("partial apply valid lambda");
        let mut root_clean = Lambda::empty();
        root_clean.constants.push(hf_clean.clone());
        root_clean.emit(Opcode::Con);
        root_clean.emit_u16(0);
        assert!(root_clean.verify_detailed().is_ok());

        // 2a. `contains_builtin_std_effect` detects reserved std.* EffectId hidden in a curried HostFn constant.
        let std_eff = Data::Effect(Box::new((
            EXEC_SHELL_EFFECT_ID,
            "Exec-Shell".to_string(),
        )));
        let hf_std = base_hf
            .invoke(std_eff)
            .expect("partial apply Exec-Shell effect");
        let mut lam_std = Lambda::empty();
        lam_std.constants.push(hf_std.clone());
        lam_std.emit(Opcode::Con);
        lam_std.emit_u16(0);
        assert!(lam_std.verify_detailed().is_ok());
        assert!(lam_std.contains_builtin_std_effect());

        // 2b. `contains_builtin_std_effect` detects reserved std.* EffectId inside a constant Closure capture cell
        //     wrapped in a curried HostFn.
        let cap_cell = UpvalueCell::new(Some(hf_std));
        let mut cap_inner = Lambda::with_arity(1);
        cap_inner.captures.push(Captured::Local(0));
        cap_inner.emit(Opcode::Return);
        cap_inner.emit_u16(0);
        let mut const_closure = Closure::wrap(Arc::new(cap_inner));
        const_closure.captures.push(Upvalue::Strong(cap_cell));
        let mut lam_cap_std = Lambda::empty();
        lam_cap_std
            .constants
            .push(Data::Closure(Box::new(const_closure)));
        lam_cap_std.emit(Opcode::Con);
        lam_cap_std.emit_u16(0);
        assert!(lam_cap_std.contains_builtin_std_effect());

        // 2c. Clean HostFn (Condition effect) returns false, and DAG + cyclic capture cells terminate cleanly.
        let hf_cond = base_hf
            .invoke(Data::Effect(Box::new((
                CONDITION_EFFECT_ID,
                "Condition".to_string(),
            ))))
            .expect("partial apply Condition effect");
        let mut lam_cond = Lambda::empty();
        lam_cond.constants.push(hf_cond);
        assert!(!lam_cond.contains_builtin_std_effect());

        let base_pair = HostFnHandle::new_curried("pair", 3, true, |args| Ok(args[0].clone()));
        let mut dag_hf = base_hf
            .invoke(Data::Integer(1))
            .expect("partial apply leaf int");
        for _ in 0..24 {
            dag_hf = base_pair
                .invoke_many(alloc::vec![dag_hf.clone(), dag_hf])
                .expect("build binary HostFn DAG");
        }
        let mut lam_dag = Lambda::empty();
        lam_dag.constants.push(dag_hf);
        assert!(!lam_dag.contains_builtin_std_effect());

        // Cyclic capture cell -> Closure -> HostFn -> Closure must terminate cleanly without looping.
        let cycle_cell = UpvalueCell::new(None);
        let mut cyc_lam = Lambda::with_arity(1);
        cyc_lam.captures.push(Captured::Local(0));
        cyc_lam.emit(Opcode::Return);
        cyc_lam.emit_u16(0);
        let mut cyc_closure = Closure::wrap(Arc::new(cyc_lam));
        cyc_closure
            .captures
            .push(Upvalue::Strong(Arc::clone(&cycle_cell)));
        let cyc_hf = base_hf
            .invoke(Data::Closure(Box::new(cyc_closure.clone())))
            .expect("partial apply cyclic closure");
        *crate::sync::lock_unpoisoned(&cycle_cell.slot) = Some(cyc_hf.clone());
        let mut lam_cyc = Lambda::empty();
        lam_cyc.constants.push(cyc_hf);
        assert!(!lam_cyc.contains_builtin_std_effect());
        // Break cycle before drop.
        *crate::sync::lock_unpoisoned(&cycle_cell.slot) = None;

        // 3. `mutated_captures_bounded_budgeted` detects a capture-mutating `Data::Lambda` inside a curried HostFn.
        let mut mut_child = Lambda::with_arity(1);
        mut_child.captures.push(Captured::Nonlocal(0));
        mut_child.emit(Opcode::SaveCap);
        mut_child.emit_u16(0);
        mut_child.emit(Opcode::Return);
        mut_child.emit_u16(0);
        let mut_child_arc = Arc::new(mut_child);

        let hf_mut = base_hf
            .invoke(Data::Lambda(Arc::clone(&mut_child_arc)))
            .expect("partial apply capture-mutating lambda");
        let mut parent_mut = Lambda::with_arity(1);
        parent_mut.captures.push(Captured::Local(0));
        parent_mut.constants.push(hf_mut);
        parent_mut.emit(Opcode::Return);
        parent_mut.emit_u16(0);

        let mut scan_ops = 0usize;
        let mutated = parent_mut
            .mutated_captures_budgeted(&mut scan_ops, 10_000)
            .expect("budgeted scan through HostFn must succeed");
        assert_eq!(mutated, alloc::vec![true]);

        // Shared HostFn DAG deduplicates in linear scan_ops.
        let mut mut_dag = base_hf
            .invoke(Data::Lambda(mut_child_arc))
            .expect("partial apply mutating lambda");
        for _ in 0..20 {
            mut_dag = base_pair
                .invoke_many(alloc::vec![mut_dag.clone(), mut_dag])
                .expect("build HostFn DAG");
        }
        let mut parent_dag = Lambda::with_arity(1);
        parent_dag.captures.push(Captured::Local(0));
        parent_dag.constants.push(mut_dag);
        parent_dag.emit(Opcode::Return);
        parent_dag.emit_u16(0);
        let mut dag_ops = 0usize;
        let dag_mut = parent_dag
            .mutated_captures_budgeted(&mut dag_ops, 10_000)
            .expect("shared HostFn DAG must deduplicate via heap_identity");
        assert_eq!(dag_mut, alloc::vec![true]);
        assert!(dag_ops < 1_000, "expected O(depth) scan_ops, got {}", dag_ops);

        // 4. `fuse_superinstructions` fuses a `Data::Lambda` inside a curried HostFn and preserves
        //    the original handle id when no nested lambda changes.
        let mut fusable = Lambda::with_arity(1);
        fusable.decls = 2;
        fusable.emit(Opcode::Del);
        fusable.emit(Opcode::Load);
        fusable.emit_u16(0);
        fusable.emit(Opcode::Load);
        fusable.emit_u16(1);
        fusable.emit(Opcode::Add);
        fusable.emit(Opcode::Return);
        fusable.emit_u16(2);
        assert!(!fusable.has_vm_superinstructions());

        let hf_fusable = base_hf
            .invoke(Data::Lambda(Arc::new(fusable)))
            .expect("partial apply fusable lambda");
        let mut root_fuse = Lambda::empty();
        root_fuse.constants.push(hf_fusable);
        root_fuse.emit(Opcode::Con);
        root_fuse.emit_u16(0);
        root_fuse.fuse_superinstructions();

        let fused_id = match &root_fuse.constants[0] {
            Data::HostFn(hf) => {
                match hf.captured_args().first() {
                    Some(Data::Lambda(l)) => {
                        assert!(
                            l.has_vm_superinstructions(),
                            "nested lambda inside curried HostFn must be fused"
                        );
                    }
                    other => panic!("expected fused Data::Lambda, got {:?}", other),
                }
                hf.id()
            }
            other => panic!("expected Data::HostFn, got {:?}", other),
        };
        // Running fusion again when nothing changes must keep the same HostFnHandle id.
        root_fuse.fuse_superinstructions();
        let second_id = match &root_fuse.constants[0] {
            Data::HostFn(hf) => hf.id(),
            other => panic!("expected Data::HostFn, got {:?}", other),
        };
        assert_eq!(fused_id, second_id);
    }

    #[test]
    fn high3b_mutated_locals_and_mutated_captures_budgeted() {
        // 1. Single Save outside loops is immutable; two reachable Saves mark local mutable.
        let mut single = Lambda::empty();
        single.decls = 2;
        single.constants.push(Data::Integer(1));
        single.emit(Opcode::Con);
        single.emit_u16(0);
        single.emit(Opcode::Save);
        single.emit_u16(0);
        single.emit(Opcode::Con);
        single.emit_u16(0);
        single.emit(Opcode::Save);
        single.emit_u16(1);
        single.emit(Opcode::Con);
        single.emit_u16(0);
        single.emit(Opcode::Save);
        single.emit_u16(1);
        assert_eq!(single.mutated_locals(), alloc::vec![false, true]);

        // 2. Mutually exclusive branch Saves (as emitted for Or-patterns) do not falsely
        //    mark an immutable local mutable.
        let mut disjoint = Lambda::empty();
        disjoint.decls = 1;
        disjoint.constants.push(Data::Boolean(true));
        disjoint.constants.push(Data::Integer(1));
        disjoint.emit(Opcode::Con);
        disjoint.emit_u16(0);
        let j_else = disjoint.emit_jump(Opcode::JumpIfFalse);
        disjoint.emit(Opcode::Con);
        disjoint.emit_u16(1);
        disjoint.emit(Opcode::Save);
        disjoint.emit_u16(0);
        let j_end = disjoint.emit_jump(Opcode::Jump);
        disjoint.patch_jump(j_else).unwrap();
        disjoint.emit(Opcode::Con);
        disjoint.emit_u16(1);
        disjoint.emit(Opcode::Save);
        disjoint.emit_u16(0);
        disjoint.patch_jump(j_end).unwrap();
        assert_eq!(disjoint.mutated_locals(), alloc::vec![false]);

        // 3. Single Save inside a backward-jump loop region marks the local mutable,
        //    while a Save strictly before the loop head remains immutable.
        let mut looped = Lambda::empty();
        looped.decls = 2;
        looped.constants.push(Data::Integer(0));
        looped.constants.push(Data::Boolean(false));
        looped.emit(Opcode::Con);
        looped.emit_u16(0);
        looped.emit(Opcode::Save);
        looped.emit_u16(0);
        let loop_head = looped.code.len();
        looped.emit(Opcode::Con);
        looped.emit_u16(0);
        looped.emit(Opcode::Save);
        looped.emit_u16(1);
        looped.emit(Opcode::Con);
        looped.emit_u16(1);
        let j_exit = looped.emit_jump(Opcode::JumpIfFalse);
        looped.emit(Opcode::Jump);
        looped.emit_u32(loop_head as u32);
        looped.patch_jump(j_exit).unwrap();
        assert_eq!(looped.mutated_locals(), alloc::vec![false, true]);

        // 4. Child closure mutating a local via nested Nonlocal SaveCap/TakeCap taints
        //    the defining frame's local slot; read-only LoadCap does not.
        let mut inner_mut = Lambda::with_arity(1);
        inner_mut.captures.push(Captured::Nonlocal(0));
        inner_mut.constants.push(Data::Integer(9));
        inner_mut.emit(Opcode::Con);
        inner_mut.emit_u16(0);
        inner_mut.emit(Opcode::SaveCap);
        inner_mut.emit_u16(0);
        inner_mut.emit(Opcode::Return);
        inner_mut.emit_u16(0);
        assert_eq!(inner_mut.mutated_captures(), alloc::vec![true]);

        let mut mid_mut = Lambda::with_arity(1);
        mid_mut.captures.push(Captured::Local(1));
        mid_mut.constants.push(Data::Lambda(Arc::new(inner_mut)));
        mid_mut.emit(Opcode::Return);
        mid_mut.emit_u16(0);

        let mut inner_read = Lambda::with_arity(1);
        inner_read.captures.push(Captured::Local(0));
        inner_read.emit(Opcode::LoadCap);
        inner_read.emit_u16(0);
        inner_read.emit(Opcode::Return);
        inner_read.emit_u16(0);
        assert_eq!(inner_read.mutated_captures(), alloc::vec![false]);

        let mut outer = Lambda::empty();
        outer.decls = 2;
        outer.constants.push(Data::Lambda(Arc::new(inner_read)));
        outer.constants.push(Data::Lambda(Arc::new(mid_mut)));
        outer.emit(Opcode::Con);
        outer.emit_u16(0);
        assert_eq!(outer.mutated_locals(), alloc::vec![false, true]);

        // 5. Tight budget returns None before allocating large local arrays.
        let mut huge_decls = Lambda::empty();
        huge_decls.decls = 16_000;
        let mut ops = 0usize;
        assert!(huge_decls.mutated_locals_budgeted(&mut ops, 10).is_none());
    }

    #[test]
    fn wave13a2_r1_transient_byte_budget_oob_nonlocal_fail_closed_and_arity_saves() {
        // R1-A-M2: Tight transient byte budget rejects before allocating `mutated` /
        // `save_counts` / `instrs` / `written_in` or `marked`.
        let mut big = Lambda::empty();
        big.decls = 4096;
        big.constants.push(Data::Integer(1));
        // Emit two reachable Saves on slot 0 to exercise acyclic CFG buffers too.
        big.emit(Opcode::Con);
        big.emit_u16(0);
        big.emit(Opcode::Save);
        big.emit_u16(0);
        big.emit(Opcode::Con);
        big.emit_u16(0);
        big.emit(Opcode::Save);
        big.emit_u16(0);
        let mut ops = 0usize;
        assert_eq!(
            big.mutated_locals_budgeted_with_mem(&mut ops, 100_000, Some(128)),
            Err(MutScanBudgetErr::MemoryBudget)
        );
        // Tight enough to allow `mutated` + `save_counts` (8192 bytes) + `multi_locals`
        // (8 bytes) but reject `instrs` / `written_in`.
        let mut ops2 = 0usize;
        assert_eq!(
            big.mutated_locals_budgeted_with_mem(&mut ops2, 100_000, Some(8208)),
            Err(MutScanBudgetErr::MemoryBudget)
        );
        let mut ops3 = 0usize;
        let ok = big
            .mutated_locals_budgeted_with_mem(&mut ops3, 100_000, Some(64 * 1024))
            .expect("roomy transient byte budget must succeed");
        assert!(ok[0]);
        assert!(!ok[1]);

        let mut big_caps = Lambda::with_arity(1);
        for i in 0..1024 {
            big_caps.captures.push(Captured::Local(i));
        }
        let mut cap_ops = 0usize;
        assert_eq!(
            big_caps.mutated_captures_budgeted_with_mem(&mut cap_ops, 100_000, Some(64)),
            Err(MutScanBudgetErr::MemoryBudget)
        );

        // R1-B-L1 / R1-A-L1: Out-of-bounds `Captured::Nonlocal` in child `Data::Lambda`
        // and `Data::Closure` (both cache-miss and cache-hit paths) must fail closed
        // across the entire parent capture mask.
        let mut bad_child = Lambda::with_arity(1);
        bad_child.captures.push(Captured::Nonlocal(99));
        bad_child.constants.push(Data::Integer(1));
        bad_child.emit(Opcode::Con);
        bad_child.emit_u16(0);
        bad_child.emit(Opcode::SaveCap);
        bad_child.emit_u16(0);
        bad_child.emit(Opcode::Return);
        bad_child.emit_u16(0);
        let bad_arc = Arc::new(bad_child);

        // 1) Cache-miss `Data::Lambda` with OOB Nonlocal.
        let mut p_lam_miss = Lambda::with_arity(1);
        p_lam_miss.captures = alloc::vec![Captured::Local(0), Captured::Local(1)];
        p_lam_miss.constants.push(Data::Lambda(Arc::clone(&bad_arc)));
        assert_eq!(p_lam_miss.mutated_captures(), alloc::vec![true, true]);

        // 2) Cache-miss `Data::Closure` with OOB Nonlocal.
        let mut p_clo_miss = Lambda::with_arity(1);
        p_clo_miss.captures = alloc::vec![Captured::Local(0), Captured::Local(1)];
        p_clo_miss
            .constants
            .push(Data::Closure(alloc::boxed::Box::new(
                crate::closure::Closure::wrap(Arc::clone(&bad_arc)),
            )));
        assert_eq!(p_clo_miss.mutated_captures(), alloc::vec![true, true]);

        // 3) Cache-hit `Data::Lambda` and `Data::Closure`: a pre-cached helper child
        //    has valid `Nonlocal(0)` in sibling `mid_ok`, then `parent_hit` has fewer
        //    captures (`len == 1`) while `bad_child` is populated in cache by an
        //    earlier sibling with `len >= 100`.
        let mut mid_wide = Lambda::with_arity(1);
        for i in 0..100 {
            mid_wide.captures.push(Captured::Nonlocal(i));
        }
        mid_wide.constants.push(Data::Lambda(Arc::clone(&bad_arc)));
        let mid_wide_arc = Arc::new(mid_wide);

        // First constant (`mid_wide`) populates `cache[bad_arc] = [true]`, then
        // second constant (`bad_arc` directly as Lambda) hits `cache[bad_arc]`
        // against a 2-capture parent.
        let mut p_lam_hit = Lambda::with_arity(1);
        p_lam_hit.captures = alloc::vec![Captured::Local(0), Captured::Local(1)];
        // `const_stack` pops LIFO, so push `bad_arc` first and a wrapper that
        // populates `cache[bad_arc]` without failing `p_lam_hit` second.
        let mut benign_seeder = Lambda::with_arity(1);
        benign_seeder.captures.push(Captured::Local(0));
        let mut safe_wrap = Lambda::with_arity(1);
        for _ in 0..100 {
            safe_wrap.captures.push(Captured::Local(0));
        }
        safe_wrap.constants.push(Data::Lambda(Arc::clone(&bad_arc)));
        p_lam_hit.constants.push(Data::Lambda(Arc::clone(&bad_arc)));
        p_lam_hit.constants.push(Data::Lambda(Arc::new(safe_wrap)));
        assert_eq!(p_lam_hit.mutated_captures(), alloc::vec![true, true]);

        let mut safe_wrap_clo = Lambda::with_arity(1);
        for _ in 0..100 {
            safe_wrap_clo.captures.push(Captured::Local(0));
        }
        safe_wrap_clo
            .constants
            .push(Data::Lambda(Arc::clone(&bad_arc)));
        let mut p_clo_hit = Lambda::with_arity(1);
        p_clo_hit.captures = alloc::vec![Captured::Local(0), Captured::Local(1)];
        p_clo_hit
            .constants
            .push(Data::Closure(alloc::boxed::Box::new(
                crate::closure::Closure::wrap(Arc::clone(&bad_arc)),
            )));
        p_clo_hit
            .constants
            .push(Data::Lambda(Arc::new(safe_wrap_clo)));
        assert_eq!(p_clo_hit.mutated_captures(), alloc::vec![true, true]);
        let _ = (mid_wide_arc, benign_seeder);

        // R1-A-M1 VM contract verification: in KikkoScript's VM, `declare(decls)`
        // initializes all local slots to `Slot::NotInit` and arguments arrive on the
        // operand stack, so a single prologue `Save 0` on an `arity = 1` lambda
        // binds slot 0 once (immutable), whereas a second reachable `Save 0`
        // (overwriting slot 0) marks slot 0 mutable.
        let mut param_once = Lambda::with_arity(1);
        param_once.decls = 1;
        param_once.emit(Opcode::Save);
        param_once.emit_u16(0);
        param_once.emit(Opcode::Load);
        param_once.emit_u16(0);
        param_once.emit(Opcode::Return);
        param_once.emit_u16(1);
        assert_eq!(param_once.mutated_locals(), alloc::vec![false]);

        let mut param_overwritten = Lambda::with_arity(1);
        param_overwritten.decls = 1;
        param_overwritten.constants.push(Data::Integer(99));
        param_overwritten.emit(Opcode::Save);
        param_overwritten.emit_u16(0);
        param_overwritten.emit(Opcode::Con);
        param_overwritten.emit_u16(0);
        param_overwritten.emit(Opcode::Save);
        param_overwritten.emit_u16(0);
        param_overwritten.emit(Opcode::Load);
        param_overwritten.emit_u16(0);
        param_overwritten.emit(Opcode::Return);
        param_overwritten.emit_u16(1);
        assert_eq!(param_overwritten.mutated_locals(), alloc::vec![true]);
    }
}
