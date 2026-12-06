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
    /// Constructs a label.
    Label = 14,
    /// Constructs a tuple.
    Tuple = 15,
    /// Constructs a record.
    Record = 16,
    /// Destructures atomic data by asserting it matches exactly.
    UnData = 17,
    /// Destructures a label.
    UnLabel = 18,
    /// Destructures a tuple.
    UnTuple = 19,
    /// Add two values on the stack (`Int`, `Float`, `Rat`, `String`, `Bytes`, or `List`).
    Add = 20,
    /// Subtract two numbers on the stack.
    Sub = 21,
    /// Negate a number.
    Neg = 22,
    /// Multiply two numbers on the stack.
    Mul = 23,
    /// Divide two numbers, raising `Zero-Div` condition on zero divisor.
    Div = 24,
    /// Take the Euclidean remainder of two numbers, raising `Zero-Div` on zero divisor.
    Rem = 25,
    /// Raise a number to a power.
    Pow = 26,
    /// Test equality between two values.
    Equal = 27,
    /// Test inequality between two values.
    NotEqual = 28,
    /// Compare two numbers (`<`).
    Less = 29,
    /// Compare two numbers (`>`).
    Greater = 30,
    /// Compare two numbers (`<=`).
    LessEqual = 31,
    /// Compare two numbers (`>=`).
    GreaterEqual = 32,
    /// Unconditionally jump to a 4-byte little-endian bytecode offset.
    Jump = 33,
    /// Pop a boolean and jump to a 4-byte little-endian bytecode offset if `False`.
    JumpIfFalse = 34,
    /// Fallibly match top-of-stack against expected literal; jump to 4-byte offset on mismatch.
    TryUnData = 35,
    /// Fallibly unwrap a `Data::Label` matching `Data::Kind`; push inner or jump to 4-byte offset.
    TryUnLabel = 36,
    /// Fallibly check top-of-stack is a `Data::Tuple` of exact 4-byte length; pop & jump to 4-byte offset on mismatch.
    TryTupleLen = 37,
    /// Pop unmatched scrutinee and raise a non-exhaustive match condition.
    MatchFail = 38,
    /// Constructs a list from N values on the stack.
    List = 39,
    /// Pushes element `index` of a list (leaving the list on the stack).
    UnList = 40,
    /// Pushes `list[start..]` as an O(1) list slice (leaving the original list on the stack).
    UnListSlice = 41,
    /// Fallibly check top-of-stack is a `Data::List` matching `(len: u32, exact: u8)`; pop & jump on mismatch.
    TryListLen = 42,
    /// Pops field name string and record, pushes field value.
    Field = 43,
    /// Pops field name string, reads field from record on top of stack (leaving record on stack).
    UnRecord = 44,
    /// Fallibly checks top-of-stack is a `Data::Record` containing the field named on top; pushes field or jumps.
    TryRecordField = 45,
    /// Pushes a clone of the currently executing closure (cycle-free direct self-recursion).
    LoadSelf = 46,
    /// Initializes a cycle-free [`RecGroup`] across `count` local slots:
    /// `InitRecGroup <count> <local_0> ... <local_{count-1}>`.
    InitRecGroup = 47,
    /// Pops a condition value and signals a fatal condition (`CONDITION_EFFECT_ID`).
    Raise = 48,
    /// Pops a warning value and signals an advisory warning (`WARNING_EFFECT_ID`).
    Warn = 49,
    /// Pops restart dispatch closure, restart names list, and body thunk,
    /// installing a live `restart` scope around the body.
    Restart = 50,
    /// Pops a value and pushes `True` if it is a Condition or Warning effect.
    IsCondition = 51,
    /// Moves a local variable onto the stack (clearing the dead slot so
    /// uniquely owned CoW collections stay `Arc::strong_count == 1`).
    Move = 52,
    /// Functional record update `{ ..base, k1: v1, ... }`: pops base record and
    /// `count` `(key, value)` pairs, mutating in-place via `Arc::make_mut` when
    /// uniquely owned.
    RecordUpdate = 53,
    /// Pops a zero-arg cleanup closure and registers it to run LIFO when the
    /// current frame exits (normal return, runtime error, or aborted
    /// continuation / restart drop).
    Defer = 54,
    /// Pops a protocol name string and pushes a fresh generative `Data::Protocol`.
    Protocol = 55,
    /// Pops a method name string and a `Data::Protocol`, pushing a callable `Data::ProtocolMethod`.
    ProtocolMethod = 56,
    /// Registers `count` `(method_name, closure)` implementations on a protocol
    /// for a list of target dispatch tags, pushing `Data::Unit`.
    ExtendProtocol = 57,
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
            14 => Opcode::Label,
            15 => Opcode::Tuple,
            16 => Opcode::Record,
            17 => Opcode::UnData,
            18 => Opcode::UnLabel,
            19 => Opcode::UnTuple,
            20 => Opcode::Add,
            21 => Opcode::Sub,
            22 => Opcode::Neg,
            23 => Opcode::Mul,
            24 => Opcode::Div,
            25 => Opcode::Rem,
            26 => Opcode::Pow,
            27 => Opcode::Equal,
            28 => Opcode::NotEqual,
            29 => Opcode::Less,
            30 => Opcode::Greater,
            31 => Opcode::LessEqual,
            32 => Opcode::GreaterEqual,
            33 => Opcode::Jump,
            34 => Opcode::JumpIfFalse,
            35 => Opcode::TryUnData,
            36 => Opcode::TryUnLabel,
            37 => Opcode::TryTupleLen,
            38 => Opcode::MatchFail,
            39 => Opcode::List,
            40 => Opcode::UnList,
            41 => Opcode::UnListSlice,
            42 => Opcode::TryListLen,
            43 => Opcode::Field,
            44 => Opcode::UnRecord,
            45 => Opcode::TryRecordField,
            46 => Opcode::LoadSelf,
            47 => Opcode::InitRecGroup,
            48 => Opcode::Raise,
            49 => Opcode::Warn,
            50 => Opcode::Restart,
            51 => Opcode::IsCondition,
            52 => Opcode::Move,
            53 => Opcode::RecordUpdate,
            54 => Opcode::Defer,
            55 => Opcode::Protocol,
            56 => Opcode::ProtocolMethod,
            57 => Opcode::ExtendProtocol,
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
