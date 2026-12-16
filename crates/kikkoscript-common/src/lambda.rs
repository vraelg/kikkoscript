use alloc::{
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::fmt;

use crate::{data::Data, number::build_number_safe, opcode::Opcode, span::Span};

/// Represents a variable visible in the current scope.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Captured {
    /// The index on the stack if the variable is local to the current scope.
    Local(usize),
    /// The index of the upvalue in the enclosing scope.
    Nonlocal(usize),
}

/// Represents a single interpretable chunk of bytecode,
/// think a function.
#[derive(Debug, Clone)]
pub struct Lambda {
    /// Number of variables declared in this scope.
    pub decls: usize,
    /// Each byte is an opcode or a number-stream.
    pub code: Vec<u8>,
    /// Each usize indexes the bytecode op that begins each line.
    pub spans: Vec<(usize, Span)>,
    /// Number-stream indexed, used to load constants.
    pub constants: Vec<Data>,
    /// List of positions of locals in the scope where this lambda is defined,
    /// indexes must be guaranteed to be data on the heap.
    pub captures: Vec<Captured>,
}

impl PartialEq for Lambda {
    fn eq(&self, other: &Self) -> bool {
        self.decls == other.decls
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
    /// Creates a new empty `Lambda` to be filled.
    pub fn empty() -> Lambda {
        Lambda {
            decls: 0,
            code: vec![],
            spans: vec![],
            constants: vec![],
            captures: vec![],
            // ffi:       vec![],
        }
    }

    /// Constructs a number of bytecode arguments,
    /// ensuring each is a complete terminated varint within a specific bound.
    /// If any bounds are violated or bytes are truncated, we return `None`.
    pub fn args_safe(&self, index: usize, within: &[usize]) -> Option<(Vec<usize>, usize)> {
        let mut offset = 0;
        let mut numbers = Vec::with_capacity(within.len());

        for bound in within.iter() {
            let slice = self.code.get(index + offset..)?;
            let (arg, consumed) = build_number_safe(slice)?;
            if arg >= *bound {
                return None;
            }
            numbers.push(arg);
            offset += consumed;
        }

        Some((numbers, offset))
    }

    pub fn bounds(&self, opcode: Opcode) -> Vec<usize> {
        match opcode {
            Opcode::Con => vec![self.constants.len()],
            Opcode::NotInit => vec![],
            Opcode::Del => vec![],
            Opcode::Copy => vec![],
            Opcode::Capture => vec![self.decls],
            Opcode::Save => vec![self.decls],
            Opcode::SaveCap => vec![self.captures.len()],
            Opcode::Load => vec![self.decls],
            Opcode::Move => vec![self.decls],
            Opcode::LoadCap => vec![self.captures.len()],
            Opcode::Call => vec![],
            Opcode::TailCall => vec![self.decls + 1],
            Opcode::CallSelf => vec![],
            Opcode::TailCallSelf => vec![self.decls + 1],
            Opcode::Return => vec![self.decls + 1],
            Opcode::Closure => vec![self.constants.len()],
            Opcode::Handler => vec![],
            Opcode::Effect => vec![],
            Opcode::Tuple => vec![usize::MAX], // TODO: stricter bounds
            Opcode::List => vec![usize::MAX],
            Opcode::Record => vec![usize::MAX],
            Opcode::RecordUpdate => vec![usize::MAX],
            Opcode::UnData => vec![],
            Opcode::UnLabel => vec![],
            Opcode::UnTuple => vec![usize::MAX], // TODO: stricter bounds
            Opcode::UnList => vec![usize::MAX],
            Opcode::UnListSlice => vec![usize::MAX],
            Opcode::Field => vec![],
            Opcode::UnRecord => vec![],
            Opcode::Jump
            | Opcode::JumpIfFalse
            | Opcode::TryUnData
            | Opcode::TryUnLabel
            | Opcode::TryTupleLen
            | Opcode::TryListLen
            | Opcode::TryRecordField
            | Opcode::MatchFail => vec![],
            Opcode::Add
            | Opcode::Sub
            | Opcode::Neg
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
            | Opcode::LoadSelf
            | Opcode::InitRecGroup
            | Opcode::Raise
            | Opcode::Warn
            | Opcode::Restart
            | Opcode::IsCondition
            | Opcode::Defer
            | Opcode::Noop => vec![],
        }
    }

    /// Statically verifies bytecode safety by decoding every instruction,
    /// validating all operand bounds, jump-target alignment, closure capture
    /// indices against the enclosing frame, and running a full control-flow
    /// graph (CFG) stack-height analysis recursively across all nested
    /// `Data::Lambda` constants.
    ///
    /// Returns `Ok(max_stack_height)` when valid, or `Err(reason)` describing
    /// the exact bytecode or stack-height invariant violation.
    pub fn verify_detailed(&self) -> Result<usize, String> {
        self.verify_graph(true)
    }

    /// Verifies a standalone callable [`Closure`](crate::closure::Closure)'s
    /// bytecode (entry stack height 1 for its argument, matching captured
    /// upvalue count `captures_len`, plus all nested child lambdas).
    pub fn verify_callable_detailed(&self, captures_len: usize) -> Result<usize, String> {
        if self.captures.len() != captures_len {
            return Err(alloc::format!(
                "closure expects {} capture(s), but runtime closure holds {}",
                self.captures.len(),
                captures_len
            ));
        }
        self.verify_graph(false)
    }

    fn verify_graph(&self, root_is_script: bool) -> Result<usize, String> {
        use alloc::collections::BTreeSet;
        let mut worklist: Vec<(Arc<Lambda>, bool, Option<(usize, usize)>)> = Vec::new();
        let mut seen: BTreeSet<(usize, bool, Option<(usize, usize)>)> = BTreeSet::new();

        let (root_max, root_closure_kids, root_standalone_kids) =
            self.verify_single_frame(root_is_script, None)?;
        seen.insert((core::ptr::from_ref(self) as usize, root_is_script, None));
        let root_parent = Some((self.decls, self.captures.len()));
        for child in root_closure_kids {
            worklist.push((child, false, root_parent));
        }
        for child in root_standalone_kids {
            worklist.push((child, false, None));
        }

        while let Some((frame, is_root, parent)) = worklist.pop() {
            let key = (Arc::as_ptr(&frame) as usize, is_root, parent);
            if !seen.insert(key) {
                continue;
            }
            let (_, closure_kids, standalone_kids) = frame.verify_single_frame(is_root, parent)?;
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
    ) -> Result<(usize, Vec<Arc<Lambda>>, Vec<Arc<Lambda>>), String> {
        use alloc::collections::{BTreeMap, BTreeSet};

        const MAX_LAMBDA_DECLS: usize = 65_536;
        if self.decls > MAX_LAMBDA_DECLS {
            return Err(alloc::format!(
                "lambda declares {} local slots, exceeding maximum {}",
                self.decls, MAX_LAMBDA_DECLS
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

        // Pass 1: Decode every instruction, verify operand bounds, record valid
        // instruction boundaries, and collect CFG edges.
        #[derive(Clone, Copy)]
        struct DecodedOp {
            opcode: Opcode,
            next_pc: usize,
            operand: usize,
            jump_target: Option<usize>,
        }

        let mut decoded: BTreeMap<usize, DecodedOp> = BTreeMap::new();
        let mut valid_offsets: BTreeSet<usize> = BTreeSet::new();
        let mut jump_targets: Vec<(usize, usize)> = Vec::new();
        let mut closure_children: Vec<usize> = Vec::new();

        let mut index = 0usize;
        while index < self.code.len() {
            let op_pc = index;
            valid_offsets.insert(op_pc);
            let opcode = Opcode::from_byte_safe(self.code[index]).ok_or_else(|| {
                alloc::format!("invalid opcode byte {} at pc {}", self.code[index], op_pc)
            })?;
            index += 1;

            if matches!(
                opcode,
                Opcode::Jump
                    | Opcode::JumpIfFalse
                    | Opcode::TryUnData
                    | Opcode::TryUnLabel
                    | Opcode::TryRecordField
            ) {
                if index + 4 > self.code.len() {
                    return Err(alloc::format!(
                        "truncated 4-byte jump target for {:?} at pc {}",
                        opcode, op_pc
                    ));
                }
                let target = u32::from_le_bytes([
                    self.code[index],
                    self.code[index + 1],
                    self.code[index + 2],
                    self.code[index + 3],
                ]) as usize;
                if target > self.code.len() {
                    return Err(alloc::format!(
                        "out-of-bounds jump target {} for {:?} at pc {}",
                        target, opcode, op_pc
                    ));
                }
                jump_targets.push((op_pc, target));
                index += 4;
                decoded.insert(
                    op_pc,
                    DecodedOp {
                        opcode,
                        next_pc: index,
                        operand: 0,
                        jump_target: Some(target),
                    },
                );
                continue;
            }
            if opcode == Opcode::TryTupleLen {
                if index + 8 > self.code.len() {
                    return Err(alloc::format!(
                        "truncated TryTupleLen operands at pc {}",
                        op_pc
                    ));
                }
                let target = u32::from_le_bytes([
                    self.code[index + 4],
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                ]) as usize;
                if target > self.code.len() {
                    return Err(alloc::format!(
                        "out-of-bounds TryTupleLen target {} at pc {}",
                        target, op_pc
                    ));
                }
                jump_targets.push((op_pc, target));
                index += 8;
                decoded.insert(
                    op_pc,
                    DecodedOp {
                        opcode,
                        next_pc: index,
                        operand: 0,
                        jump_target: Some(target),
                    },
                );
                continue;
            }
            if opcode == Opcode::TryListLen {
                if index + 9 > self.code.len() {
                    return Err(alloc::format!(
                        "truncated TryListLen operands at pc {}",
                        op_pc
                    ));
                }
                let target = u32::from_le_bytes([
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                    self.code[index + 8],
                ]) as usize;
                if target > self.code.len() {
                    return Err(alloc::format!(
                        "out-of-bounds TryListLen target {} at pc {}",
                        target, op_pc
                    ));
                }
                jump_targets.push((op_pc, target));
                index += 9;
                decoded.insert(
                    op_pc,
                    DecodedOp {
                        opcode,
                        next_pc: index,
                        operand: 0,
                        jump_target: Some(target),
                    },
                );
                continue;
            }
            if opcode == Opcode::InitRecGroup {
                let Some((count_args, consumed)) = self.args_safe(index, &[usize::MAX]) else {
                    return Err(alloc::format!(
                        "invalid InitRecGroup count varint at pc {}",
                        op_pc
                    ));
                };
                index += consumed;
                let count = count_args[0];
                // Each slot requires at least 1 byte; validate in-place with zero OOM allocation.
                if count > self.code.len().saturating_sub(index) {
                    return Err(alloc::format!(
                        "InitRecGroup count {} exceeds remaining code at pc {}",
                        count, op_pc
                    ));
                }
                for _ in 0..count {
                    let Some((_slot, c)) = self.args_safe(index, &[self.decls]) else {
                        return Err(alloc::format!(
                            "out-of-bounds InitRecGroup slot at pc {}",
                            op_pc
                        ));
                    };
                    index += c;
                }
                decoded.insert(
                    op_pc,
                    DecodedOp {
                        opcode,
                        next_pc: index,
                        operand: count,
                        jump_target: None,
                    },
                );
                continue;
            }

            let bounds = self.bounds(opcode);
            let Some((args, consumed)) = self.args_safe(index, &bounds) else {
                return Err(alloc::format!(
                    "out-of-bounds or truncated operand for {:?} at pc {}",
                    opcode, op_pc
                ));
            };
            let operand = args.first().copied().unwrap_or(0);
            if opcode == Opcode::Closure {
                if !matches!(self.constants.get(operand), Some(Data::Lambda(_))) {
                    return Err(alloc::format!(
                        "Closure operand {} at pc {} does not point to Data::Lambda",
                        operand, op_pc
                    ));
                }
                closure_children.push(operand);
            } else if opcode == Opcode::Con {
                if let Some(Data::Lambda(child)) = self.constants.get(operand) {
                    if !child.captures.is_empty() {
                        return Err(alloc::format!(
                            "Con operand {} at pc {} references a Data::Lambda with {} captures",
                            operand,
                            op_pc,
                            child.captures.len()
                        ));
                    }
                    closure_children.push(operand);
                }
            }
            index += consumed;
            decoded.insert(
                op_pc,
                DecodedOp {
                    opcode,
                    next_pc: index,
                    operand,
                    jump_target: None,
                },
            );
        }

        // Every jump target must land on a real instruction boundary (or EOF for root).
        valid_offsets.insert(self.code.len());
        for (src_pc, target) in jump_targets {
            if !valid_offsets.contains(&target) {
                return Err(alloc::format!(
                    "jump at pc {} targets mid-instruction offset {}",
                    src_pc, target
                ));
            }
        }

        // Pass 2: Abstract-interpreting CFG stack-height verification.
        let mut heights: BTreeMap<usize, usize> = BTreeMap::new();
        let mut worklist: Vec<usize> = Vec::new();
        let entry_height = if is_root { 0 } else { 1 };
        let mut max_height = entry_height;

        if self.code.is_empty() {
            if !is_root {
                return Err(String::from("callable lambda cannot have empty bytecode"));
            }
        } else {
            heights.insert(0, entry_height);
            worklist.push(0);
        }

        let push_edge = |target: usize,
                             next_h: usize,
                             heights: &mut BTreeMap<usize, usize>,
                             worklist: &mut Vec<usize>,
                             max_h: &mut usize|
         -> Result<(), String> {
            if next_h > *max_h {
                *max_h = next_h;
            }
            if target == self.code.len() {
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
                return Ok(());
            }
            match heights.get(&target) {
                Some(&prev) if prev != next_h => Err(alloc::format!(
                    "stack height mismatch at pc {}: incoming {} vs recorded {}",
                    target, next_h, prev
                )),
                Some(_) => Ok(()),
                None => {
                    heights.insert(target, next_h);
                    worklist.push(target);
                    Ok(())
                }
            }
        };

        while let Some(pc) = worklist.pop() {
            let h = heights[&pc];
            let Some(&op) = decoded.get(&pc) else {
                return Err(alloc::format!("missing decoded instruction at pc {}", pc));
            };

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
                // +1 (requires 0)
                Opcode::Con
                | Opcode::Load
                | Opcode::Move
                | Opcode::LoadCap
                | Opcode::LoadSelf
                | Opcode::Closure => {
                    push_edge(op.next_pc, h + 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                // +1 (requires 1 peek)
                Opcode::Copy | Opcode::UnTuple | Opcode::UnList | Opcode::UnListSlice => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h + 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 0)
                Opcode::Capture | Opcode::InitRecGroup | Opcode::Noop => {
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 1: pops 1, pushes 1)
                Opcode::Effect
                | Opcode::Neg
                | Opcode::IsCondition
                | Opcode::Raise
                | Opcode::Warn
                | Opcode::MatchFail => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                }
                // 0 (requires 2: record + key -> record + val)
                Opcode::UnRecord => {
                    if h < 2 {
                        return underflow(2);
                    }
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -1 (requires 1: pops 1, pushes 0)
                Opcode::Del | Opcode::Save | Opcode::SaveCap | Opcode::Defer => {
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -1 (requires 2: pops 2, pushes 1)
                Opcode::Call
                | Opcode::Handler
                | Opcode::UnLabel
                | Opcode::Field
                | Opcode::Add
                | Opcode::Sub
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
                    push_edge(op.next_pc, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -2 (requires 2: pops 2, pushes 0)
                Opcode::UnData => {
                    if h < 2 {
                        return underflow(2);
                    }
                    push_edge(op.next_pc, h - 2, &mut heights, &mut worklist, &mut max_height)?;
                }
                // -2 (requires 3: body_thunk, names, dispatch -> result)
                Opcode::Restart => {
                    if h < 3 {
                        return underflow(3);
                    }
                    push_edge(op.next_pc, h - 2, &mut heights, &mut worklist, &mut max_height)?;
                }
                // Variable-arity constructors
                Opcode::Tuple | Opcode::List => {
                    let n = op.operand;
                    if h < n {
                        return underflow(n);
                    }
                    push_edge(
                        op.next_pc,
                        h - n + 1,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                Opcode::Record => {
                    let Some(need) = op.operand.checked_mul(2) else {
                        return Err(alloc::format!("Record arity overflow at pc {}", pc));
                    };
                    if h < need {
                        return underflow(need);
                    }
                    push_edge(
                        op.next_pc,
                        h - need + 1,
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                Opcode::RecordUpdate => {
                    let Some(pairs) = op.operand.checked_mul(2) else {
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
                        &mut heights,
                        &mut worklist,
                        &mut max_height,
                    )?;
                }
                // Control-flow branches
                Opcode::Jump => {
                    let target = op.jump_target.unwrap();
                    push_edge(target, h, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::JumpIfFalse => {
                    if h < 1 {
                        return underflow(1);
                    }
                    let target = op.jump_target.unwrap();
                    push_edge(op.next_pc, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryUnData => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.unwrap();
                    push_edge(op.next_pc, h - 2, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 2, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryUnLabel => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.unwrap();
                    push_edge(op.next_pc, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 2, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryTupleLen | Opcode::TryListLen => {
                    if h < 1 {
                        return underflow(1);
                    }
                    let target = op.jump_target.unwrap();
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TryRecordField => {
                    if h < 2 {
                        return underflow(2);
                    }
                    let target = op.jump_target.unwrap();
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                    push_edge(target, h - 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::Return => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::Return is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if op.operand != self.decls {
                        return Err(alloc::format!(
                            "Return at pc {} discards {} locals but frame declares {}",
                            pc, op.operand, self.decls
                        ));
                    }
                    if h != 1 {
                        return Err(alloc::format!(
                            "Return at pc {} has stack height {} (expected 1)",
                            pc, h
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
                    if op.operand != self.decls {
                        return Err(alloc::format!(
                            "TailCall at pc {} discards {} locals but frame declares {}",
                            pc, op.operand, self.decls
                        ));
                    }
                    if h != 2 {
                        return Err(alloc::format!(
                            "TailCall at pc {} has stack height {} (expected 2)",
                            pc, h
                        ));
                    }
                    push_edge(op.next_pc, 1, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::CallSelf => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::CallSelf is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if h < 1 {
                        return underflow(1);
                    }
                    push_edge(op.next_pc, h, &mut heights, &mut worklist, &mut max_height)?;
                }
                Opcode::TailCallSelf => {
                    if is_root {
                        return Err(alloc::format!(
                            "Opcode::TailCallSelf is not permitted in root lambda at pc {}",
                            pc
                        ));
                    }
                    if op.operand != self.decls {
                        return Err(alloc::format!(
                            "TailCallSelf at pc {} discards {} locals but frame declares {}",
                            pc, op.operand, self.decls
                        ));
                    }
                    if h != 1 {
                        return Err(alloc::format!(
                            "TailCallSelf at pc {} has stack height {} (expected 1)",
                            pc, h
                        ));
                    }
                    push_edge(op.next_pc, 1, &mut heights, &mut worklist, &mut max_height)?;
                }
            }
        }

        // Pass 3: Collect every child Lambda (direct `Closure` children AND
        // recursively any `Data::Lambda` / `Data::Closure` embedded inside
        // compound constants or captured cells) for iterative verification.
        let mut verified_consts: BTreeSet<usize> = BTreeSet::new();
        let mut closure_lambdas: Vec<Arc<Lambda>> = Vec::new();
        let mut standalone_lambdas: Vec<Arc<Lambda>> = Vec::new();
        for c_idx in closure_children {
            if verified_consts.insert(c_idx) {
                if let Some(Data::Lambda(inner)) = self.constants.get(c_idx) {
                    closure_lambdas.push(Arc::clone(inner));
                }
            }
        }
        let mut scan_stack: Vec<Data> = Vec::new();
        for (c_idx, constant) in self.constants.iter().enumerate() {
            if !verified_consts.contains(&c_idx) {
                scan_stack.push(constant.clone());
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
                    standalone_lambdas.push(Arc::clone(&c.lambda));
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
                Data::PartialBuiltin(pb) => scan_stack.extend(pb.0.args.iter().cloned()),
                _ => {}
            }
        }

        Ok((max_height, closure_lambdas, standalone_lambdas))
    }

    /// Recursively counts occurrences of `target` opcode across this `Lambda`
    /// and all nested `Data::Lambda` constants.
    pub fn count_opcode(&self, target: Opcode) -> usize {
        let mut count = 0usize;
        let mut index = 0usize;
        while index < self.code.len() {
            let Some(opcode) = Opcode::from_byte_safe(self.code[index]) else {
                break;
            };
            if opcode == target {
                count += 1;
            }
            index += 1;
            if matches!(
                opcode,
                Opcode::Jump
                    | Opcode::JumpIfFalse
                    | Opcode::TryUnData
                    | Opcode::TryUnLabel
                    | Opcode::TryRecordField
            ) {
                index += 4;
                continue;
            }
            if opcode == Opcode::TryTupleLen {
                index += 8;
                continue;
            }
            if opcode == Opcode::TryListLen {
                index += 9;
                continue;
            }
            if opcode == Opcode::InitRecGroup {
                if let Some((count_args, consumed)) = self.args_safe(index, &[usize::MAX]) {
                    index += consumed;
                    let count = count_args[0];
                    if count > self.code.len().saturating_sub(index) {
                        break;
                    }
                    let mut ok = true;
                    for _ in 0..count {
                        if let Some((_, c)) = self.args_safe(index, &[self.decls]) {
                            index += c;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                } else {
                    break;
                }
                continue;
            }
            let bounds = self.bounds(opcode);
            if let Some((_, consumed)) = self.args_safe(index, &bounds) {
                index += consumed;
            } else {
                break;
            }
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

    /// Emits a placeholder 4-byte jump target and returns its patch offset.
    pub fn emit_jump(&mut self, op: Opcode) -> usize {
        self.emit(op);
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        patch_offset
    }

    /// Emits `TryTupleLen <expected_len: u32> <fail_target: u32>` and returns
    /// the patch offset of `<fail_target>`.
    pub fn emit_try_tuple_len(&mut self, expected_len: usize) -> usize {
        self.emit(Opcode::TryTupleLen);
        let len = u32::try_from(expected_len).expect("tuple pattern length exceeds u32");
        self.code.extend_from_slice(&len.to_le_bytes());
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        patch_offset
    }

    /// Emits `TryListLen <expected_len: u32> <exact: u8> <fail_target: u32>`
    /// and returns the patch offset of `<fail_target>`.
    pub fn emit_try_list_len(&mut self, expected_len: usize, exact: bool) -> usize {
        self.emit(Opcode::TryListLen);
        let len = u32::try_from(expected_len).expect("list pattern length exceeds u32");
        self.code.extend_from_slice(&len.to_le_bytes());
        self.code.push(u8::from(exact));
        let patch_offset = self.code.len();
        self.code.extend_from_slice(&0u32.to_le_bytes());
        patch_offset
    }

    /// Patches a 4-byte jump target at `patch_offset` to the current bytecode length.
    pub fn patch_jump(&mut self, patch_offset: usize) {
        let target = u32::try_from(self.code.len()).expect("bytecode length exceeds u32");
        self.code[patch_offset..patch_offset + 4].copy_from_slice(&target.to_le_bytes());
    }

    /// Emits a series of bytes.
    pub fn emit_bytes(&mut self, bytes: &mut Vec<u8>) {
        self.code.append(bytes)
    }

    /// Emits a span, should be called before an opcode is emmited.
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
    /// The constants table is push only, so constants are identified by their
    /// index. The resulting usize can be split up into a number byte
    /// stream, and be inserted into the bytecode.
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

    /// Returns a boolean mask of length `self.captures.len()` where entry `i`
    /// is `true` iff this lambda or any nested child lambda in `self.constants`
    /// mutates capture `i` via `Opcode::SaveCap` (transitively through
    /// `Captured::Nonlocal`). Fails closed (`true`) on invalid bytecode or
    /// excessive nesting depth.
    pub fn mutated_captures(&self) -> Vec<bool> {
        self.mutated_captures_bounded(0)
    }

    fn mutated_captures_bounded(&self, depth: usize) -> Vec<bool> {
        if depth > 64 {
            return vec![true; self.captures.len()];
        }
        let mut mutated = vec![false; self.captures.len()];
        let mut index = 0usize;
        while index < self.code.len() {
            let Some(opcode) = Opcode::from_byte_safe(self.code[index]) else {
                return vec![true; self.captures.len()];
            };
            index += 1;
            if matches!(
                opcode,
                Opcode::Jump
                    | Opcode::JumpIfFalse
                    | Opcode::TryUnData
                    | Opcode::TryUnLabel
                    | Opcode::TryRecordField
            ) {
                if index + 4 > self.code.len() {
                    return vec![true; self.captures.len()];
                }
                index += 4;
                continue;
            }
            if opcode == Opcode::TryTupleLen {
                if index + 8 > self.code.len() {
                    return vec![true; self.captures.len()];
                }
                index += 8;
                continue;
            }
            if opcode == Opcode::TryListLen {
                if index + 9 > self.code.len() {
                    return vec![true; self.captures.len()];
                }
                index += 9;
                continue;
            }
            if opcode == Opcode::InitRecGroup {
                let Some((count_args, consumed)) = self.args_safe(index, &[usize::MAX]) else {
                    return vec![true; self.captures.len()];
                };
                index += consumed;
                let count = count_args[0];
                if count > self.code.len().saturating_sub(index) {
                    return vec![true; self.captures.len()];
                }
                for _ in 0..count {
                    let Some((_, c)) = self.args_safe(index, &[self.decls]) else {
                        return vec![true; self.captures.len()];
                    };
                    index += c;
                }
                continue;
            }
            let bounds = self.bounds(opcode);
            let Some((args, consumed)) = self.args_safe(index, &bounds) else {
                return vec![true; self.captures.len()];
            };
            if opcode == Opcode::SaveCap {
                if let Some(&cap_idx) = args.first() {
                    if let Some(slot) = mutated.get_mut(cap_idx) {
                        *slot = true;
                    }
                }
            }
            index += consumed;
        }
        let mut const_stack: Vec<&Data> = self.constants.iter().collect();
        let mut const_visits = 0usize;
        while let Some(constant) = const_stack.pop() {
            const_visits += 1;
            if const_visits > 65_536 {
                return vec![true; self.captures.len()];
            }
            match constant {
                Data::Lambda(child) => {
                    let child_mut = child.mutated_captures_bounded(depth + 1);
                    for (child_idx, is_mut) in child_mut.into_iter().enumerate() {
                        if is_mut {
                            if let Some(Captured::Nonlocal(parent_idx)) =
                                child.captures.get(child_idx)
                            {
                                if let Some(slot) = mutated.get_mut(*parent_idx) {
                                    *slot = true;
                                }
                            }
                        }
                    }
                }
                Data::Closure(c) => {
                    let child_mut = c.lambda.mutated_captures_bounded(depth + 1);
                    for (child_idx, is_mut) in child_mut.into_iter().enumerate() {
                        if is_mut {
                            if let Some(Captured::Nonlocal(parent_idx)) =
                                c.lambda.captures.get(child_idx)
                            {
                                if let Some(slot) = mutated.get_mut(*parent_idx) {
                                    *slot = true;
                                }
                            }
                        }
                    }
                }
                Data::List(xs) => const_stack.extend(xs.iter()),
                Data::Tuple(xs) => const_stack.extend(xs.iter()),
                Data::Record(rec) => const_stack.extend(rec.iter().map(|(_, v)| v)),
                Data::Map(m) => {
                    for (k, v) in m.iter() {
                        const_stack.push(k);
                        const_stack.push(v);
                    }
                }
                Data::Set(s) => const_stack.extend(s.iter()),
                Data::Label(lbl) => const_stack.push(&lbl.1),
                Data::PartialBuiltin(pb) => const_stack.extend(pb.0.args.iter()),
                _ => {}
            }
        }
        mutated
    }
}

impl fmt::Display for Lambda {
    /// Dump a human-readable breakdown of a `Lambda`'s bytecode.
    /// Including constants, captures, and variables declared.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Dumping Constants:")?;
        for constant in self.constants.iter() {
            writeln!(f, "{:?}", constant)?;
        }

        writeln!(f, "Dumping Captures:")?;
        for capture in self.captures.iter() {
            writeln!(f, "{:?}", capture)?;
        }

        writeln!(f, "Dumping Variables: {:?}", self.decls)?;

        writeln!(f, "Dumping Bytecode:")?;
        writeln!(f, "Inst\tArgs")?;

        let mut index = 0;

        while index < self.code.len() {
            // safely decode an opcode
            let opcode = match Opcode::from_byte_safe(self.code[index]) {
                Some(o) => o,
                None => {
                    writeln!(f, "Invalid Opcode at index {}", index)?;
                    break;
                }
            };

            write!(f, "{:?}\t", opcode)?;

            index += 1;
            if matches!(
                opcode,
                Opcode::Jump
                    | Opcode::JumpIfFalse
                    | Opcode::TryUnData
                    | Opcode::TryUnLabel
                    | Opcode::TryRecordField
            ) {
                if index + 4 > self.code.len() {
                    writeln!(f, "\nInvalid Jump target at index {}", index)?;
                    break;
                }
                let target = u32::from_le_bytes([
                    self.code[index],
                    self.code[index + 1],
                    self.code[index + 2],
                    self.code[index + 3],
                ]);
                index += 4;
                writeln!(f, "{}", target)?;
                continue;
            }
            if opcode == Opcode::TryTupleLen {
                if index + 8 > self.code.len() {
                    writeln!(f, "\nInvalid TryTupleLen operand at index {}", index)?;
                    break;
                }
                let len = u32::from_le_bytes([
                    self.code[index],
                    self.code[index + 1],
                    self.code[index + 2],
                    self.code[index + 3],
                ]);
                let target = u32::from_le_bytes([
                    self.code[index + 4],
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                ]);
                index += 8;
                writeln!(f, "{}\t{}", len, target)?;
                continue;
            }
            if opcode == Opcode::TryListLen {
                if index + 9 > self.code.len() {
                    writeln!(f, "\nInvalid TryListLen operand at index {}", index)?;
                    break;
                }
                let len = u32::from_le_bytes([
                    self.code[index],
                    self.code[index + 1],
                    self.code[index + 2],
                    self.code[index + 3],
                ]);
                let exact = self.code[index + 4];
                let target = u32::from_le_bytes([
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                    self.code[index + 8],
                ]);
                index += 9;
                writeln!(f, "{}\t{}\t{}", len, exact, target)?;
                continue;
            }
            if opcode == Opcode::InitRecGroup {
                let (count_args, consumed) = match self.args_safe(index, &[usize::MAX]) {
                    Some(v) => v,
                    None => {
                        writeln!(f, "\nInvalid InitRecGroup count at index {}", index)?;
                        break;
                    }
                };
                index += consumed;
                let count = count_args[0];
                if count > self.code.len().saturating_sub(index) {
                    writeln!(f, "\nInvalid InitRecGroup count {} at index {}", count, index)?;
                    break;
                }
                let mut slots = Vec::with_capacity(count);
                let mut ok = true;
                for _ in 0..count {
                    match self.args_safe(index, &[self.decls]) {
                        Some((s, c)) => {
                            slots.push(s[0]);
                            index += c;
                        }
                        None => {
                            writeln!(f, "\nInvalid InitRecGroup slots at index {}", index)?;
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    break;
                }
                writeln!(
                    f,
                    "{}\t[{}]",
                    count,
                    slots
                        .iter()
                        .map(|n| n.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )?;
                continue;
            }
            let bounds = self.bounds(opcode);
            let args_result = self.args_safe(index, &bounds);

            let (args, consumed) = match args_result {
                Some((a, c)) => (a, c),
                None => {
                    writeln!(f, "\nInvalid Opcode argument at index {}", index)?;
                    break;
                }
            };

            index += consumed;
            writeln!(
                f,
                "{}",
                args.iter()
                    .map(|n| n.to_string())
                    .collect::<Vec<String>>()
                    .join("\t")
            )?;
        }

        return fmt::Result::Ok(());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::number::split_number;

    #[test]
    fn verify_rejects_crafted_init_rec_group_truncated_varints_bad_closure_and_mid_instr_jumps() {
        // 1. Crafted InitRecGroup claiming huge count must fail cleanly (no OOM panic).
        let mut l = Lambda::empty();
        l.decls = 1;
        l.emit(Opcode::InitRecGroup);
        l.code.extend(split_number(10_000_000));
        assert!(!l.verify(), "huge InitRecGroup count must fail verification");

        // 2. Truncated / unterminated varint at EOF must fail verification.
        let mut l2 = Lambda::empty();
        l2.constants.push(Data::Integer(1));
        l2.emit(Opcode::Con);
        // No varint operand bytes at all:
        assert!(!l2.verify(), "missing varint at EOF must fail");
        l2.code.push(0x01); // continue bit clear -> unterminated varint
        assert!(!l2.verify(), "unterminated varint must fail");

        // 3. Opcode::Closure referencing a non-Lambda constant must fail.
        let mut l3 = Lambda::empty();
        l3.constants.push(Data::Integer(42));
        l3.emit(Opcode::Closure);
        l3.code.extend(split_number(0));
        assert!(!l3.verify(), "Closure pointing at Int constant must fail");

        // 4. Jump landing in the middle of a multi-byte Jump instruction must fail.
        let mut l4 = Lambda::empty();
        l4.emit(Opcode::Jump);
        l4.code.extend(&2u32.to_le_bytes()); // offset 2 is mid-instruction of Jump at 0..5
        assert!(!l4.verify(), "mid-instruction jump target must fail");

        // 5. Stack underflow at entry must fail CFG verification.
        let mut l5 = Lambda::empty();
        l5.emit(Opcode::Add);
        assert!(
            l5.verify_detailed()
                .unwrap_err()
                .contains("stack underflow"),
            "Add on empty stack must fail with stack underflow"
        );

        // 6. Branch stack-height mismatch at merge point must fail CFG verification.
        let mut l6 = Lambda::empty();
        l6.constants.push(Data::Boolean(true));
        l6.constants.push(Data::Integer(1));
        l6.emit(Opcode::Con);
        l6.code.extend(split_number(0)); // h = 1
        let j_else = l6.emit_jump(Opcode::JumpIfFalse); // both arms h = 0
        // then branch pushes 2 values (h = 2)
        l6.emit(Opcode::Con);
        l6.code.extend(split_number(1));
        l6.emit(Opcode::Con);
        l6.code.extend(split_number(1));
        let j_end = l6.emit_jump(Opcode::Jump);
        // else branch pushes 1 value (h = 1)
        l6.patch_jump(j_else);
        l6.emit(Opcode::Con);
        l6.code.extend(split_number(1));
        l6.patch_jump(j_end); // merge mismatch: 2 vs 1
        l6.emit(Opcode::Noop);
        assert!(
            l6.verify_detailed()
                .unwrap_err()
                .contains("stack height mismatch"),
            "branch height mismatch must fail CFG verifier"
        );

        // 7. Root lambda reaching EOF with wrong height (2 instead of 1) must fail.
        let mut l7 = Lambda::empty();
        l7.constants.push(Data::Integer(1));
        l7.emit(Opcode::Con);
        l7.code.extend(split_number(0));
        l7.emit(Opcode::Con);
        l7.code.extend(split_number(0));
        assert!(
            l7.verify_detailed()
                .unwrap_err()
                .contains("stack height 2"),
            "root lambda leaving 2 values on stack must fail"
        );

        // 8. Opcode::Return inside root lambda must fail.
        let mut l8 = Lambda::empty();
        l8.constants.push(Data::Unit);
        l8.emit(Opcode::Con);
        l8.code.extend(split_number(0));
        l8.emit(Opcode::Return);
        l8.code.extend(split_number(0));
        assert!(
            l8.verify_detailed().unwrap_err().contains("root lambda"),
            "Return inside root lambda must fail"
        );

        // 9. Child closure with out-of-bounds Captured::Local or falling off EOF must fail.
        let mut bad_cap_child = Lambda::empty();
        bad_cap_child.captures.push(Captured::Local(5));
        bad_cap_child.emit(Opcode::Return);
        bad_cap_child.code.extend(split_number(0));
        let mut l9 = Lambda::empty();
        l9.decls = 1;
        l9.constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_cap_child)));
        l9.emit(Opcode::Closure);
        l9.code.extend(split_number(0));
        assert!(
            l9.verify_detailed()
                .unwrap_err()
                .contains("out of parent decls"),
            "out-of-bounds closure capture must fail"
        );

        let mut eof_child = Lambda::empty();
        eof_child.emit(Opcode::Noop); // falls off EOF without Return
        let mut l10 = Lambda::empty();
        l10.constants
            .push(Data::Lambda(alloc::sync::Arc::new(eof_child)));
        l10.emit(Opcode::Closure);
        l10.code.extend(split_number(0));
        assert!(
            l10.verify_detailed().unwrap_err().contains("falls off EOF"),
            "callable lambda falling off EOF without Return must fail"
        );

        // 10. Child closure with Return discarding wrong local count must fail.
        let mut bad_ret_child = Lambda::empty();
        bad_ret_child.decls = 2;
        bad_ret_child.emit(Opcode::Return);
        bad_ret_child.code.extend(split_number(1)); // mismatch: 1 != 2
        let mut l11 = Lambda::empty();
        l11.constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_ret_child)));
        l11.emit(Opcode::Closure);
        l11.code.extend(split_number(0));
        assert!(
            l11.verify_detailed()
                .unwrap_err()
                .contains("discards 1 locals"),
            "Return discarding wrong local count must fail"
        );
    }

    #[test]
    fn verify_exhaustive_merge_point_stack_heights_underflow_and_nested_captures() {
        // --- Part A: Merge-point stack-height equality across branch, match, and loop edges ---

        // A1. Backward loop edge leaking 1 value per iteration must fail at merge pc 0.
        let mut loop_leak = Lambda::empty();
        loop_leak.constants.push(Data::Integer(1));
        loop_leak.emit(Opcode::Con);
        loop_leak.code.extend(split_number(0)); // pc 0: h=0 -> h=1
        loop_leak.emit(Opcode::Jump);
        loop_leak.code.extend(&0u32.to_le_bytes()); // back-edge to pc 0 with h=1 != 0
        assert!(
            loop_leak
                .verify_detailed()
                .unwrap_err()
                .contains("stack height mismatch"),
            "backward loop leaking stack slot must fail merge check"
        );

        // A2. Valid balanced backward loop (height 0 -> push -> pop -> Jump 0) with exit passes.
        let mut loop_ok = Lambda::empty();
        loop_ok.constants.push(Data::Boolean(false));
        loop_ok.constants.push(Data::Integer(42));
        let loop_head = loop_ok.code.len();
        loop_ok.emit(Opcode::Con);
        loop_ok.code.extend(split_number(0)); // h = 1
        let j_exit = loop_ok.emit_jump(Opcode::JumpIfFalse); // both arms h = 0
        loop_ok.emit(Opcode::Jump);
        loop_ok.code.extend(&(loop_head as u32).to_le_bytes()); // back-edge h = 0 == 0
        loop_ok.patch_jump(j_exit);
        loop_ok.emit(Opcode::Con);
        loop_ok.code.extend(split_number(1)); // exit h = 1
        assert!(loop_ok.verify_detailed().is_ok());

        // A3. TryUnLabel match-vs-fail diamond with wrong fail-path height must fail.
        let mut bad_try_label = Lambda::empty();
        bad_try_label.constants.push(Data::label("Some", Data::Integer(1)));
        bad_try_label.constants.push(Data::string("Some"));
        bad_try_label.emit(Opcode::Con);
        bad_try_label.code.extend(split_number(0)); // h = 1
        bad_try_label.emit(Opcode::Con);
        bad_try_label.code.extend(split_number(1)); // h = 2
        let j_fail = bad_try_label.emit_jump(Opcode::TryUnLabel);
        // match path: h = 1; jump to merge
        let j_merge = bad_try_label.emit_jump(Opcode::Jump);
        // fail path: h = 0; forget to push a replacement -> merge sees 0 vs 1
        bad_try_label.patch_jump(j_fail);
        bad_try_label.patch_jump(j_merge);
        bad_try_label.emit(Opcode::Con);
        bad_try_label.code.extend(split_number(0)); // h=0 path reaches EOF at 1, so j_merge triggers merge mismatch
        assert!(
            bad_try_label
                .verify_detailed()
                .unwrap_err()
                .contains("stack height mismatch"),
            "TryUnLabel branch height mismatch must fail"
        );

        // A4. TryTupleLen, TryListLen, and TryRecordField branch mismatches must fail.
        let mut bad_tuple_len = Lambda::empty();
        bad_tuple_len.constants.push(Data::Unit);
        bad_tuple_len.emit(Opcode::Con);
        bad_tuple_len.code.extend(split_number(0)); // h = 1
        bad_tuple_len.emit(Opcode::TryTupleLen);
        bad_tuple_len.code.extend(&2u32.to_le_bytes());
        let patch_tl = bad_tuple_len.code.len();
        bad_tuple_len.code.extend(&0u32.to_le_bytes());
        // fallthrough h = 1, fail target h = 0 -> landing at same instruction mismatches
        let target_pc = bad_tuple_len.code.len() as u32;
        bad_tuple_len.code[patch_tl..patch_tl + 4].copy_from_slice(&target_pc.to_le_bytes());
        bad_tuple_len.emit(Opcode::Noop);
        assert!(
            bad_tuple_len
                .verify_detailed()
                .unwrap_err()
                .contains("stack height mismatch"),
            "TryTupleLen fallthrough vs fail merge mismatch must fail"
        );

        let mut bad_list_len = Lambda::empty();
        bad_list_len.constants.push(Data::Unit);
        bad_list_len.emit(Opcode::Con);
        bad_list_len.code.extend(split_number(0)); // h = 1
        bad_list_len.emit(Opcode::TryListLen);
        bad_list_len.code.extend(&1u32.to_le_bytes());
        bad_list_len.code.push(1u8); // exact
        let patch_ll = bad_list_len.code.len();
        bad_list_len.code.extend(&0u32.to_le_bytes());
        let target_ll = bad_list_len.code.len() as u32;
        bad_list_len.code[patch_ll..patch_ll + 4].copy_from_slice(&target_ll.to_le_bytes());
        bad_list_len.emit(Opcode::Noop);
        assert!(
            bad_list_len
                .verify_detailed()
                .unwrap_err()
                .contains("stack height mismatch"),
            "TryListLen fallthrough vs fail merge mismatch must fail"
        );

        let mut bad_rec_field = Lambda::empty();
        bad_rec_field.constants.push(Data::Unit);
        bad_rec_field.constants.push(Data::string("x"));
        bad_rec_field.emit(Opcode::Con);
        bad_rec_field.code.extend(split_number(0)); // h = 1
        bad_rec_field.emit(Opcode::Con);
        bad_rec_field.code.extend(split_number(1)); // h = 2
        let j_rf = bad_rec_field.emit_jump(Opcode::TryRecordField); // match h = 2, fail h = 1
        bad_rec_field.patch_jump(j_rf);
        bad_rec_field.emit(Opcode::Del); // merge sees 2 vs 1
        assert!(
            bad_rec_field
                .verify_detailed()
                .unwrap_err()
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
                l.patch_jump(j);
                l
            }),
            ("UnTuple at h=0", {
                let mut l = Lambda::empty();
                l.emit(Opcode::UnTuple);
                l.code.extend(split_number(0));
                l
            }),
            ("Call at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::Call);
                l
            }),
            ("UnRecord at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::UnRecord);
                l
            }),
            ("Restart at h=2 (needs 3)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::Restart);
                l
            }),
            ("Tuple(3) at h=2", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                l.emit(Opcode::Tuple);
                l.code.extend(split_number(3));
                l
            }),
            ("Record(2) at h=3 (needs 4)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                for _ in 0..3 {
                    l.emit(Opcode::Con);
                    l.code.extend(split_number(0));
                }
                l.emit(Opcode::Record);
                l.code.extend(split_number(2));
                l
            }),
            ("RecordUpdate(1) at h=2 (needs 3)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Integer(1));
                for _ in 0..2 {
                    l.emit(Opcode::Con);
                    l.code.extend(split_number(0));
                }
                l.emit(Opcode::RecordUpdate);
                l.code.extend(split_number(1));
                l
            }),
            ("TryUnData at h=1 (needs 2)", {
                let mut l = Lambda::empty();
                l.constants.push(Data::Unit);
                l.emit(Opcode::Con);
                l.code.extend(split_number(0));
                let j = l.emit_jump(Opcode::TryUnData);
                l.patch_jump(j);
                l
            }),
            ("Return at h=0 in callable after Del", {
                let mut child = Lambda::empty();
                child.emit(Opcode::Del); // entry h=1 -> h=0
                child.emit(Opcode::Return);
                child.code.extend(split_number(0));
                let mut root = Lambda::empty();
                root.constants.push(Data::Lambda(alloc::sync::Arc::new(child)));
                root.emit(Opcode::Closure);
                root.code.extend(split_number(0));
                root
            }),
        ];
        for (label, lam) in underflow_cases {
            let err = lam
                .verify_detailed()
                .expect_err(&alloc::format!("{} must fail verification", label));
            assert!(
                err.contains("stack underflow") || err.contains("stack height 0"),
                "case `{}` returned unexpected error: {}",
                label,
                err
            );
        }

        // --- Part C: Child & grandchild closure capture bounds ---

        // C1. Child capturing Nonlocal(0) when root has 0 captures must fail.
        let mut bad_nonlocal = Lambda::empty();
        bad_nonlocal.captures.push(Captured::Nonlocal(0));
        bad_nonlocal.emit(Opcode::Return);
        bad_nonlocal.code.extend(split_number(0));
        let mut root_c1 = Lambda::empty();
        root_c1.decls = 1;
        root_c1
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_nonlocal)));
        root_c1.emit(Opcode::Closure);
        root_c1.code.extend(split_number(0));
        assert!(
            root_c1
                .verify_detailed()
                .unwrap_err()
                .contains("out of parent captures"),
            "Captured::Nonlocal(0) against 0-capture root must fail"
        );

        // C2. 3-level nested grandchild closure with out-of-bounds Nonlocal(1) against 1-capture child.
        let mut bad_grandchild = Lambda::empty();
        bad_grandchild.captures.push(Captured::Nonlocal(1)); // child only has 1 capture (idx 0)
        bad_grandchild.emit(Opcode::Return);
        bad_grandchild.code.extend(split_number(0));

        let mut mid_child = Lambda::empty();
        mid_child.decls = 1;
        mid_child.captures.push(Captured::Local(0)); // valid against root.decls = 1
        mid_child
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_grandchild)));
        mid_child.emit(Opcode::Del); // drop arg
        mid_child.emit(Opcode::Closure);
        mid_child.code.extend(split_number(0));
        mid_child.emit(Opcode::Return);
        mid_child.code.extend(split_number(1));

        let mut root_c2 = Lambda::empty();
        root_c2.decls = 1;
        root_c2
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(mid_child)));
        root_c2.emit(Opcode::Closure);
        root_c2.code.extend(split_number(0));
        assert!(
            root_c2
                .verify_detailed()
                .unwrap_err()
                .contains("out of parent captures"),
            "grandchild Nonlocal(1) out of child captures(1) must fail"
        );

        // C3. Valid 3-level nested closure (root -> child -> grandchild) passes cleanly.
        let mut ok_grandchild = Lambda::empty();
        ok_grandchild.captures.push(Captured::Nonlocal(0));
        ok_grandchild.captures.push(Captured::Local(0));
        ok_grandchild.emit(Opcode::Del);
        ok_grandchild.emit(Opcode::LoadCap);
        ok_grandchild.code.extend(split_number(0));
        ok_grandchild.emit(Opcode::Return);
        ok_grandchild.code.extend(split_number(0));

        let mut ok_child = Lambda::empty();
        ok_child.decls = 1;
        ok_child.captures.push(Captured::Local(0));
        ok_child
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(ok_grandchild)));
        ok_child.emit(Opcode::Del);
        ok_child.emit(Opcode::Closure);
        ok_child.code.extend(split_number(0));
        ok_child.emit(Opcode::Return);
        ok_child.code.extend(split_number(1));

        let mut root_c3 = Lambda::empty();
        root_c3.decls = 1;
        root_c3
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(ok_child)));
        root_c3.emit(Opcode::Closure);
        root_c3.code.extend(split_number(0));
        assert!(root_c3.verify_detailed().is_ok());

        // C4. LoadCap out of lambda's own captures bounds must fail.
        let mut bad_loadcap = Lambda::empty();
        bad_loadcap.captures.push(Captured::Local(0));
        bad_loadcap.emit(Opcode::Del);
        bad_loadcap.emit(Opcode::LoadCap);
        bad_loadcap.code.extend(split_number(1)); // only 1 capture (idx 0)
        bad_loadcap.emit(Opcode::Return);
        bad_loadcap.code.extend(split_number(0));
        let mut root_c4 = Lambda::empty();
        root_c4.decls = 1;
        root_c4
            .constants
            .push(Data::Lambda(alloc::sync::Arc::new(bad_loadcap)));
        root_c4.emit(Opcode::Closure);
        root_c4.code.extend(split_number(0));
        assert!(
            !root_c4.verify(),
            "LoadCap referencing capture idx >= captures.len() must fail"
        );
    }
}
