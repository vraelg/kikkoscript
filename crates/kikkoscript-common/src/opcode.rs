/// This enum represents a single bytecode opcode.
/// Under the hood, it's just a byte.
/// This allows non-opcode bytes to be inserted in bytecode streams.
#[repr(u8)]
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Opcode {
    /// Load a constant.
    Con = 0,
    /// Load uninitialized Data.
    NotInit = 1,
    /// Delete a value off the stack.
    Del = 2,
    /// Copies topmost value on the stack.
    Copy = 3,
    /// Moves a variable onto the heap.
    Capture = 4,
    /// Save a value into a local variable.
    Save = 5,
    /// Save a value to a captured variable.
    SaveCap = 6,
    /// Push a copy of a local variable onto the stack.
    Load = 7,
    /// Load a copy of a captured variable.
    LoadCap = 8,
    /// Call a function.
    Call = 9,
    /// Return from a function.
    Return = 10,
    /// Creates a closure over the current local environment.
    Closure = 11,
    /// Installs an effect handler.
    Handler = 12,
    /// Raises an algebraic effect.
    Effect = 13,
    /// Constructs a tuple.
    Tuple = 14,
    /// Constructs a record.
    Record = 15,
    /// Destructures atomic data by asserting it matches exactly.
    UnData = 16,
    /// Destructures a label.
    UnLabel = 17,
    /// Destructures a tuple.
    UnTuple = 18,
    /// Add two numeric values on the stack (`Int`, `Float`, or `Rat`).
    Add = 19,
    /// Subtract two numbers on the stack.
    Sub = 20,
    /// Negate a number.
    Neg = 21,
    /// Multiply two numbers on the stack.
    Mul = 22,
    /// Divide two numbers, raising `Zero-Div` condition on zero divisor.
    Div = 23,
    /// Take the truncating remainder of two numbers, raising `:std/zero-div` on zero divisor.
    Rem = 24,
    /// Raise a number to a power.
    Pow = 25,
    /// Test equality between two values.
    Equal = 26,
    /// Test inequality between two values.
    NotEqual = 27,
    /// Compare two numbers (`<`).
    Less = 28,
    /// Compare two numbers (`>`).
    Greater = 29,
    /// Compare two numbers (`<=`).
    LessEqual = 30,
    /// Compare two numbers (`>=`).
    GreaterEqual = 31,
    /// Unconditionally jump to a 4-byte little-endian bytecode offset.
    Jump = 32,
    /// Pop a boolean and jump to a 4-byte little-endian bytecode offset if `false`.
    JumpIfFalse = 33,
    /// Fallibly match top-of-stack against expected literal; jump to 4-byte offset on mismatch.
    TryUnData = 34,
    /// Fallibly unwrap a `Data::Label` matching `Data::Kind`; push inner or jump to 4-byte offset.
    TryUnLabel = 35,
    /// Fallibly check top-of-stack is a `Data::Tuple` of exact 4-byte length; pop & jump to 4-byte offset on mismatch.
    TryTupleLen = 36,
    /// Pop unmatched scrutinee and raise a non-exhaustive match condition.
    MatchFail = 37,
    /// Constructs a list from N values on the stack.
    List = 38,
    /// Pushes element `index` of a list (leaving the list on the stack).
    UnList = 39,
    /// Pushes `list[start..]` as an O(1) list slice (leaving the original list on the stack).
    UnListSlice = 40,
    /// Fallibly check top-of-stack is a `Data::List` matching `(len: u32, exact: u8)`; pop & jump on mismatch.
    TryListLen = 41,
    /// Pops field name string and record, pushes field value.
    Field = 42,
    /// Pops field name string, reads field from record on top of stack (leaving record on stack).
    UnRecord = 43,
    /// Fallibly checks top-of-stack is a `Data::Record` containing the field named on top; pushes field or jumps.
    TryRecordField = 44,
    /// Pushes a clone of the currently executing closure (cycle-free direct self-recursion).
    LoadSelf = 45,
    /// Initializes a cycle-free [`RecGroup`] across `count` local slots:
    /// `InitRecGroup <count> <local_0> ... <local_{count-1}>`.
    InitRecGroup = 46,
    /// Pops a condition value and signals a fatal condition (`CONDITION_EFFECT_ID`).
    Raise = 47,
    /// Pops a warning value and signals an advisory warning (`WARNING_EFFECT_ID`).
    Warn = 48,
    /// Pops restart dispatch closure, restart names list, and body thunk,
    /// installing a live `restart` scope around the body.
    Restart = 49,
    /// Pops a value and pushes `true` if it is a Condition or Warning effect.
    IsCondition = 50,
    /// Moves a local variable onto the stack (clearing the dead slot so
    /// uniquely owned CoW collections stay `Arc::strong_count == 1`).
    Move = 51,
    /// Functional record update `{ ..base, k1: v1, ... }`: pops base record and
    /// `count` `(key, value)` pairs, mutating in-place via `Arc::make_mut` when
    /// uniquely owned.
    RecordUpdate = 52,
    /// Pops a zero-arg cleanup closure and registers it to run LIFO when the
    /// current frame exits (normal return, runtime error, or aborted
    /// continuation / restart drop).
    Defer = 53,
    /// Static tail-position call (`TailCall <locals>`): reuses the active frame
    /// directly without bytecode lookahead when no `defer` or prompt is anchored
    /// on the current frame.
    TailCall = 54,
    /// Direct non-tail self-recursive call (`CallSelf`): calls `self.closure`
    /// with top-of-stack argument without allocating a `Box<Closure>` via `LoadSelf`.
    CallSelf = 55,
    /// Direct tail-position self-recursive call (`TailCallSelf <locals: u16>`):
    /// reuses the active frame and `self.closure` in place with zero cloning or
    /// frame allocation when no `defer` or prompt is anchored on the current frame.
    TailCallSelf = 56,
    /// Guarded static record field lookup (`FieldAt <slot: u16> <key_con: u16>`):
    /// pops a record, checks `Small[slot].0 == constants[key_con]` in O(1), and
    /// falls back transparently to `rec.get(key)` on slot mismatch or `Large`.
    FieldAt = 57,
    /// Multi-argument call (`CallN <argc: u8>`): pops callee and `argc` arguments
    /// (`arg_0` immediately below callee), dispatching saturated, partial, or
    /// over-applied calls directly without intermediate closure allocations.
    CallN = 58,
    /// Static tail-position multi-argument call (`TailCallN <argc: u8> <locals: u16>`).
    TailCallN = 59,
    /// Direct non-tail multi-argument self-recursive call (`CallSelfN <argc: u8>`).
    CallSelfN = 60,
    /// Direct tail-position multi-argument self-recursive call
    /// (`TailCallSelfN <argc: u8> <locals: u16>`).
    TailCallSelfN = 61,
    /// Superinstruction: `Load a; Load b; Add` (`<a: u16> <b: u16>`).
    LoadAdd = 62,
    /// Superinstruction: `Load a; Load b; Sub` (`<a: u16> <b: u16>`).
    LoadSub = 63,
    /// Superinstruction: `Load local; Con con; Add` (`<local: u16> <con: u16>`).
    LoadAddCon = 64,
    /// Superinstruction: `Load local; Con con; Sub` (`<local: u16> <con: u16>`).
    LoadSubCon = 65,
    /// Superinstruction: `Move local; Con con; Add` (`<local: u16> <con: u16>`),
    /// preserving Vaporization FBIP copy-on-write unique ownership.
    MoveAddCon = 66,
    /// Superinstruction: `Move local; Con con; Sub` (`<local: u16> <con: u16>`).
    MoveSubCon = 67,
    /// Superinstruction: `Load local; JumpIfFalse target` (`<local: u16> <target: u32>`).
    LoadJumpIfFalse = 68,
    /// Superinstruction: `Load local; Con con; Equal; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    LoadConEqJump = 69,
    /// Superinstruction: `Load local; Con con; Less; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    LoadConLtJump = 70,
    /// Superinstruction: `Load local; Con con; LessEqual; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    LoadConLeJump = 71,
    /// Superinstruction: `Load local; Con con; Greater; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    LoadConGtJump = 72,
    /// Superinstruction: `Load local; Con con; GreaterEqual; JumpIfFalse target`
    /// (`<local: u16> <con: u16> <target: u32>`).
    LoadConGeJump = 73,
    /// Superinstruction: `Load local; Con key_con; Field` (`<local: u16> <key_con: u16>`).
    LoadField = 74,
    /// Superinstruction: `Load local; FieldAt(slot, key_con)`
    /// (`<local: u16> <slot: u16> <key_con: u16>`).
    LoadFieldAt = 75,
    /// Concatenate two `String` values on the stack (`~`), using FBIP CoW in-place
    /// `push_str` when the left operand is uniquely owned.
    Concat = 76,
    /// Concatenate two `[a]` lists or two `Bytes` buffers (`++`), using FBIP CoW
    /// in-place append when the left operand is uniquely owned.
    SeqConcat = 77,
    /// Superinstruction: `Move a; Move b; Add` (`<a: u16> <b: u16>`).
    MoveAdd = 78,
    /// Superinstruction: `Move a; Move b; Sub` (`<a: u16> <b: u16>`).
    MoveSub = 79,
    /// Vaporized field move for dead-local record updates (`TakeField <local: u16> <key_con: u16>`):
    /// moves field out in-place (replacing with `Data::Unit`) when the record is
    /// uniquely owned (`Arc::strong_count == 1`), falling back to cloning when aliased.
    TakeField = 80,
    /// Guarded O(1) vaporized field move (`TakeFieldAt <local: u16> <slot: u16> <key_con: u16>`).
    TakeFieldAt = 81,
    /// Marks entry into a lexical `do ... end` block that registers `defer` cleanups.
    EnterDeferScope = 82,
    /// Exits the innermost lexical `defer` block in the active frame, running
    /// all `defer` thunks registered since the matching `EnterDeferScope` in LIFO
    /// order while preserving the block's result value on top of the stack.
    ExitDeferScope = 83,
    /// Pops top-of-stack and pushes `true` if it is a `Data::Record`, else `false`.
    IsRecord = 84,
    /// Vaporized capture move for pure in-place `mut` upvalue updates (`TakeCap <cap: u16>`):
    /// moves the captured value out of a `Strong` upvalue cell (replacing with `Data::Unit`)
    /// so uniquely owned collections stay `Arc::strong_count == 1` across `:=` mutations.
    TakeCap = 85,
    /// Does nothing. Must always be last.
    Noop = 86,
}

impl TryFrom<u8> for Opcode {
    type Error = crate::error::InvalidOpcodeError;

    #[inline]
    fn try_from(byte: u8) -> Result<Self, Self::Error> {
        Opcode::from_byte_safe(byte).ok_or(crate::error::InvalidOpcodeError(byte))
    }
}

impl Opcode {
    /// Returns `true` if this opcode is an interpreter-internal peephole
    /// superinstruction synthesized at load/compile time rather than part of
    /// the normative portable Core `.kkb` wire ISA.
    ///
    /// Note that `Opcode::Move`, `Opcode::TakeField`, `Opcode::TakeFieldAt`,
    /// and `Opcode::TakeCap` are semantic Vaporization FBIP ownership opcodes
    /// and belong to the portable Core ISA.
    #[inline]
    pub const fn is_vm_superinstruction(self) -> bool {
        matches!(
            self,
            Opcode::LoadAdd
                | Opcode::LoadSub
                | Opcode::MoveAdd
                | Opcode::MoveSub
                | Opcode::LoadAddCon
                | Opcode::LoadSubCon
                | Opcode::MoveAddCon
                | Opcode::MoveSubCon
                | Opcode::LoadJumpIfFalse
                | Opcode::LoadConEqJump
                | Opcode::LoadConLtJump
                | Opcode::LoadConLeJump
                | Opcode::LoadConGtJump
                | Opcode::LoadConGeJump
                | Opcode::LoadField
                | Opcode::LoadFieldAt
        )
    }

    /// Convert a raw byte to an opcode safely, returning `None` if out of range.
    #[inline]
    pub fn from_byte_safe(byte: u8) -> Option<Opcode> {
        Some(match byte {
            0 => Opcode::Con,
            1 => Opcode::NotInit,
            2 => Opcode::Del,
            3 => Opcode::Copy,
            4 => Opcode::Capture,
            5 => Opcode::Save,
            6 => Opcode::SaveCap,
            7 => Opcode::Load,
            8 => Opcode::LoadCap,
            9 => Opcode::Call,
            10 => Opcode::Return,
            11 => Opcode::Closure,
            12 => Opcode::Handler,
            13 => Opcode::Effect,
            14 => Opcode::Tuple,
            15 => Opcode::Record,
            16 => Opcode::UnData,
            17 => Opcode::UnLabel,
            18 => Opcode::UnTuple,
            19 => Opcode::Add,
            20 => Opcode::Sub,
            21 => Opcode::Neg,
            22 => Opcode::Mul,
            23 => Opcode::Div,
            24 => Opcode::Rem,
            25 => Opcode::Pow,
            26 => Opcode::Equal,
            27 => Opcode::NotEqual,
            28 => Opcode::Less,
            29 => Opcode::Greater,
            30 => Opcode::LessEqual,
            31 => Opcode::GreaterEqual,
            32 => Opcode::Jump,
            33 => Opcode::JumpIfFalse,
            34 => Opcode::TryUnData,
            35 => Opcode::TryUnLabel,
            36 => Opcode::TryTupleLen,
            37 => Opcode::MatchFail,
            38 => Opcode::List,
            39 => Opcode::UnList,
            40 => Opcode::UnListSlice,
            41 => Opcode::TryListLen,
            42 => Opcode::Field,
            43 => Opcode::UnRecord,
            44 => Opcode::TryRecordField,
            45 => Opcode::LoadSelf,
            46 => Opcode::InitRecGroup,
            47 => Opcode::Raise,
            48 => Opcode::Warn,
            49 => Opcode::Restart,
            50 => Opcode::IsCondition,
            51 => Opcode::Move,
            52 => Opcode::RecordUpdate,
            53 => Opcode::Defer,
            54 => Opcode::TailCall,
            55 => Opcode::CallSelf,
            56 => Opcode::TailCallSelf,
            57 => Opcode::FieldAt,
            58 => Opcode::CallN,
            59 => Opcode::TailCallN,
            60 => Opcode::CallSelfN,
            61 => Opcode::TailCallSelfN,
            62 => Opcode::LoadAdd,
            63 => Opcode::LoadSub,
            64 => Opcode::LoadAddCon,
            65 => Opcode::LoadSubCon,
            66 => Opcode::MoveAddCon,
            67 => Opcode::MoveSubCon,
            68 => Opcode::LoadJumpIfFalse,
            69 => Opcode::LoadConEqJump,
            70 => Opcode::LoadConLtJump,
            71 => Opcode::LoadConLeJump,
            72 => Opcode::LoadConGtJump,
            73 => Opcode::LoadConGeJump,
            74 => Opcode::LoadField,
            75 => Opcode::LoadFieldAt,
            76 => Opcode::Concat,
            77 => Opcode::SeqConcat,
            78 => Opcode::MoveAdd,
            79 => Opcode::MoveSub,
            80 => Opcode::TakeField,
            81 => Opcode::TakeFieldAt,
            82 => Opcode::EnterDeferScope,
            83 => Opcode::ExitDeferScope,
            84 => Opcode::IsRecord,
            85 => Opcode::TakeCap,
            86 => Opcode::Noop,
            _ => return None,
        })
    }

    /// Returns the fixed byte width of this opcode's little-endian operands
    /// (excluding the 1-byte opcode itself), or `None` for the sole
    /// variable-length opcode ([`Opcode::InitRecGroup`]).
    #[inline]
    pub const fn fixed_operand_bytes(self) -> Option<usize> {
        match self {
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
            | Opcode::Noop => Some(0),

            Opcode::CallN | Opcode::CallSelfN => Some(1),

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
            | Opcode::TailCallSelf => Some(2),

            Opcode::TailCallN | Opcode::TailCallSelfN => Some(3),

            Opcode::Jump
            | Opcode::JumpIfFalse
            | Opcode::TryUnData
            | Opcode::TryUnLabel
            | Opcode::TryRecordField
            | Opcode::FieldAt
            | Opcode::LoadAdd
            | Opcode::LoadSub
            | Opcode::MoveAdd
            | Opcode::MoveSub
            | Opcode::LoadAddCon
            | Opcode::LoadSubCon
            | Opcode::MoveAddCon
            | Opcode::MoveSubCon
            | Opcode::LoadField
            | Opcode::TakeField => Some(4),

            Opcode::TryTupleLen
            | Opcode::LoadJumpIfFalse
            | Opcode::LoadFieldAt
            | Opcode::TakeFieldAt => Some(6),

            Opcode::TryListLen => Some(7),

            Opcode::LoadConEqJump
            | Opcode::LoadConLtJump
            | Opcode::LoadConLeJump
            | Opcode::LoadConGtJump
            | Opcode::LoadConGeJump => Some(8),

            Opcode::InitRecGroup => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn safe() {
        assert_eq!(None, Opcode::from_byte_safe((Opcode::Noop as u8) + 1));
        assert_eq!(
            Some(Opcode::Noop),
            Opcode::from_byte_safe(Opcode::Noop as u8)
        );
        for b in 0..=(Opcode::Noop as u8) {
            let op = Opcode::from_byte_safe(b).expect("every discriminant up to Noop is valid");
            assert_eq!(op as u8, b);
            if op == Opcode::InitRecGroup {
                assert_eq!(op.fixed_operand_bytes(), None);
            } else {
                assert!(op.fixed_operand_bytes().is_some());
            }
        }
    }
}
