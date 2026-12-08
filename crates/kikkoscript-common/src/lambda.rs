use alloc::{
    string::{String, ToString},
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
            Opcode::Return => vec![self.decls + 1],
            Opcode::Closure => vec![self.constants.len()],
            Opcode::Handler => vec![],
            Opcode::Effect => vec![],
            Opcode::Label => vec![],
            Opcode::Tuple => vec![usize::MAX], // TODO: stricter bounds
            Opcode::List => vec![usize::MAX],
            Opcode::Record => vec![usize::MAX],
            Opcode::RecordUpdate => vec![usize::MAX],
            Opcode::ExtendProtocol => vec![usize::MAX],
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
            | Opcode::Protocol
            | Opcode::ProtocolMethod
            | Opcode::Noop => vec![],
        }
    }

    /// Statically verifies bytecode safety by ensuring every opcode, jump
    /// target (landing on a real instruction boundary), closure constant type,
    /// and operand argument is within bounds (recursively across nested
    /// constant lambdas). Returns `false` if the bytecode is invalid.
    pub fn verify(&self) -> bool {
        use alloc::collections::BTreeSet;

        let mut index = 0;
        let mut valid_offsets: BTreeSet<usize> = BTreeSet::new();
        let mut jump_targets: Vec<usize> = Vec::new();

        while index < self.code.len() {
            valid_offsets.insert(index);
            // safely decode an opcode
            let opcode = match Opcode::from_byte_safe(self.code[index]) {
                Some(o) => o,
                None => {
                    return false;
                }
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
                    return false;
                }
                let target = u32::from_le_bytes([
                    self.code[index],
                    self.code[index + 1],
                    self.code[index + 2],
                    self.code[index + 3],
                ]) as usize;
                if target > self.code.len() {
                    return false;
                }
                jump_targets.push(target);
                index += 4;
                continue;
            }
            if opcode == Opcode::TryTupleLen {
                if index + 8 > self.code.len() {
                    return false;
                }
                let target = u32::from_le_bytes([
                    self.code[index + 4],
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                ]) as usize;
                if target > self.code.len() {
                    return false;
                }
                jump_targets.push(target);
                index += 8;
                continue;
            }
            if opcode == Opcode::TryListLen {
                if index + 9 > self.code.len() {
                    return false;
                }
                let target = u32::from_le_bytes([
                    self.code[index + 5],
                    self.code[index + 6],
                    self.code[index + 7],
                    self.code[index + 8],
                ]) as usize;
                if target > self.code.len() {
                    return false;
                }
                jump_targets.push(target);
                index += 9;
                continue;
            }
            if opcode == Opcode::InitRecGroup {
                let Some((count_args, consumed)) = self.args_safe(index, &[usize::MAX]) else {
                    return false;
                };
                index += consumed;
                let count = count_args[0];
                // Each slot requires at least 1 byte; validate in-place with zero OOM allocation.
                if count > self.code.len().saturating_sub(index) {
                    return false;
                }
                for _ in 0..count {
                    let Some((_slot, c)) = self.args_safe(index, &[self.decls]) else {
                        return false;
                    };
                    index += c;
                }
                continue;
            }
            let bounds = self.bounds(opcode);
            let args_result = self.args_safe(index, &bounds);

            let (args, consumed) = match args_result {
                Some(v) => v,
                None => {
                    return false;
                }
            };
            if opcode == Opcode::Closure
                && !matches!(self.constants.get(args[0]), Some(Data::Lambda(_)))
            {
                return false;
            }
            index += consumed;
        }

        valid_offsets.insert(self.code.len());
        for target in jump_targets {
            if !valid_offsets.contains(&target) {
                return false;
            }
        }

        for constant in &self.constants {
            if let Data::Lambda(inner) = constant {
                if !inner.verify() {
                    return false;
                }
            }
        }

        true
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
    /// op. Falls back gracefully to the first span or an empty span so callers
    /// never panic on synthetic or offset-0 lambdas.
    pub fn index_span(&self, index: usize) -> Span {
        let mut best = None;

        for (i, span) in self.spans.iter() {
            if *i > index {
                break;
            }
            best = Some(span);
        }

        best.or_else(|| self.spans.first().map(|(_, s)| s))
            .cloned()
            .unwrap_or_else(|| Span::point(&crate::source::Source::source(""), 0))
    }

    // /// Adds a ffi function to the ffi table,
    // /// without checking for duplicates.
    // /// The `Compiler` ensures that functions are valid
    // /// and not duplicated during codegen.
    // pub fn add_ffi(&mut self, function: FFIFunction) -> usize {
    //     self.ffi.push(function);
    //     self.ffi.len() - 1
    // }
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
    }
}
