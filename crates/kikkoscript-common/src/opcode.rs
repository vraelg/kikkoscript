/// This enum represents a single bytecode opcode.
/// Under the hood, it's just a byte.
/// This allows non-opcode bytes to be inserted in bytecode streams.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    /// Add two values on the stack (`Int`, `Float`, `Rat`, `String`, `Bytes`, or `List`).
    Add = 19,
    /// Subtract two numbers on the stack.
    Sub = 20,
    /// Negate a number.
    Neg = 21,
    /// Multiply two numbers on the stack.
    Mul = 22,
    /// Divide two numbers, raising `Zero-Div` condition on zero divisor.
    Div = 23,
    /// Take the Euclidean remainder of two numbers, raising `Zero-Div` on zero divisor.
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
    /// Pop a boolean and jump to a 4-byte little-endian bytecode offset if `False`.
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
    /// Pops a value and pushes `True` if it is a Condition or Warning effect.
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
    /// Direct tail-position self-recursive call (`TailCallSelf <locals>`):
    /// reuses the active frame and `self.closure` in place with zero cloning or
    /// frame allocation when no `defer` or prompt is anchored on the current frame.
    TailCallSelf = 56,
    /// Pops `right` and `left`, coerces both to UTF-8 strings with memory
    /// budgeting, and pushes their concatenation (`left ~ right`).
    StrConcat = 57,
    /// Does nothing. Must always be last.
    Noop = 58,
}

impl Opcode {
    /// Convert a raw byte to an opcode.
    /// Panics if the byte does not correspond to a valid opcode.
    #[inline]
    pub fn from_byte(byte: u8) -> Opcode {
        Opcode::from_byte_safe(byte)
            .unwrap_or_else(|| panic!("invalid opcode byte: {}", byte))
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
            57 => Opcode::StrConcat,
            58 => Opcode::Noop,
            _ => return None,
        })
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
    }
}
