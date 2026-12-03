/// This enum represents a single opcode.
/// Under the hood, it's just a byte.
/// This allows non opcode bytes to be inserted in bytecode streams.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Opcode {
    /// Load a constant.
    Con = 0,
    /// Load uninitialized Data.
    NotInit = 1,
    /// Delete a value off the stack.
    Del = 2,
    /// Calls out to a Rust function via FFI
    FFICall = 3,
    /// Copies topmost value on the stack.
    Copy = 4,
    /// Moves a variable onto the heap.
    Capture = 5,
    /// Save a constant into a variable.
    Save = 6,
    /// Save a value to a captured variable.
    SaveCap = 7,
    /// Push a copy of a variable onto the stack.
    Load = 8,
    /// Load a copy of a captured variable.
    LoadCap = 9,
    /// Call a function.
    Call = 10,
    /// Return from a function.
    Return = 11,
    /// Creates a closure over the current local environment.
    Closure = 12,
    /// Prints a value.
    Print = 13,
    /// Installs an effect handler.
    Handler = 14,
    /// Raises an algebraic effect.
    Effect = 15,
    /// Constructs a label.
    Label = 16,
    /// Constructs a tuple.
    Tuple = 17,
    /// Constructs a record.
    Record = 18,
    /// Destructures atomic data by asserting it matches exactly.
    UnData = 19,
    // TODO: make unlabel take the label index as an arg.
    /// Destructures a label.
    UnLabel = 20,
    /// Destructures a tuple.
    UnTuple = 21,
    /// Add two numbers on the stack.
    Add = 22,
    /// Subtract two numbers on the stack.
    Sub = 23,
    /// Negate a number.
    Neg = 24,
    /// Multiple two numbers on the stack.
    Mul = 25,
    /// Divide two numbers, raising ZeroDiv side effect
    Div = 26,
    /// Take the remainder of two numbers, raising ZeroDiv side effect
    Rem = 27,
    /// Take a number to a power.
    Pow = 28,
    /// Test equality between two values.
    Equal = 29,
    /// Test inequality between two values.
    NotEqual = 30,
    /// Compare two numbers (`<`).
    Less = 31,
    /// Compare two numbers (`>`).
    Greater = 32,
    /// Compare two numbers (`<=`).
    LessEqual = 33,
    /// Compare two numbers (`>=`).
    GreaterEqual = 34,
    /// Unconditionally jump to a 4-byte little-endian bytecode offset.
    Jump = 35,
    /// Pop a boolean and jump to a 4-byte little-endian bytecode offset if `False`.
    JumpIfFalse = 36,
    /// Fallibly match top-of-stack against expected literal; jump to 4-byte offset on mismatch.
    TryUnData = 37,
    /// Fallibly unwrap a `Data::Label` matching `Data::Kind`; push inner or jump to 4-byte offset.
    TryUnLabel = 38,
    /// Fallibly check top-of-stack is a `Data::Tuple` of exact 4-byte length; pop & jump to 4-byte offset on mismatch.
    TryTupleLen = 39,
    /// Pop unmatched scrutinee and raise a non-exhaustive match runtime `Trace`.
    MatchFail = 40,
    /// Constructs a list from N values on the stack.
    List = 41,
    /// Pushes element `index` of a list (leaving the list on the stack).
    UnList = 42,
    /// Pushes `list[start..]` as a new list (leaving the original list on the stack).
    UnListSlice = 43,
    /// Fallibly check top-of-stack is a `Data::List` matching `(len: u32, exact: u8)`; pop & jump on mismatch.
    TryListLen = 44,
    /// Pops field name string and record, pushes field value.
    Field = 45,
    /// Pops field name string, reads field from record on top of stack (leaving record on stack).
    UnRecord = 46,
    /// Fallibly checks top-of-stack is a `Data::Record` containing the field named on top; pushes field or jumps.
    TryRecordField = 47,
    /// Pushes a clone of the currently executing closure (cycle-free direct self-recursion).
    LoadSelf = 48,
    /// Initializes a cycle-free [`RecGroup`] across `count` local slots:
    /// `InitRecGroup <count> <local_0> ... <local_{count-1}>`.
    InitRecGroup = 49,
    /// Pops a condition value and signals a fatal condition (`CONDITION_EFFECT_ID`).
    Raise = 50,
    /// Pops a warning value and signals an advisory warning (`WARNING_EFFECT_ID`).
    Warn = 51,
    /// Pops restart dispatch closure, restart names list, and body thunk,
    /// installing a live `restart` scope around the body.
    Restart = 52,
    /// Pops a value and pushes `True` if it is a Condition or Warning effect.
    IsCondition = 53,
    /// Moves a local variable onto the stack (clearing the dead slot so
    /// uniquely owned CoW collections stay `Arc::strong_count == 1`).
    Move = 54,
    /// Functional record update `{ ..base, k1: v1, ... }`: pops base record and
    /// `count` `(key, value)` pairs, mutating in-place via `Arc::make_mut` when
    /// uniquely owned.
    RecordUpdate = 55,
    /// Pops a zero-arg cleanup closure and registers it to run LIFO when the
    /// current frame exits (normal return, runtime error, or aborted
    /// continuation / restart drop).
    Defer = 56,
    /// Pops a protocol name string and pushes a fresh generative `Data::Protocol`.
    Protocol = 57,
    /// Pops a method name string and a `Data::Protocol`, pushing a callable `Data::ProtocolMethod`.
    ProtocolMethod = 58,
    /// Registers `count` `(method_name, closure)` implementations on a protocol
    /// for a list of target dispatch tags, pushing `Data::Unit`.
    ExtendProtocol = 59,
    /// Does nothing. Must always be last.
    Noop = 60,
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
            3 => Opcode::FFICall,
            4 => Opcode::Copy,
            5 => Opcode::Capture,
            6 => Opcode::Save,
            7 => Opcode::SaveCap,
            8 => Opcode::Load,
            9 => Opcode::LoadCap,
            10 => Opcode::Call,
            11 => Opcode::Return,
            12 => Opcode::Closure,
            13 => Opcode::Print,
            14 => Opcode::Handler,
            15 => Opcode::Effect,
            16 => Opcode::Label,
            17 => Opcode::Tuple,
            18 => Opcode::Record,
            19 => Opcode::UnData,
            20 => Opcode::UnLabel,
            21 => Opcode::UnTuple,
            22 => Opcode::Add,
            23 => Opcode::Sub,
            24 => Opcode::Neg,
            25 => Opcode::Mul,
            26 => Opcode::Div,
            27 => Opcode::Rem,
            28 => Opcode::Pow,
            29 => Opcode::Equal,
            30 => Opcode::NotEqual,
            31 => Opcode::Less,
            32 => Opcode::Greater,
            33 => Opcode::LessEqual,
            34 => Opcode::GreaterEqual,
            35 => Opcode::Jump,
            36 => Opcode::JumpIfFalse,
            37 => Opcode::TryUnData,
            38 => Opcode::TryUnLabel,
            39 => Opcode::TryTupleLen,
            40 => Opcode::MatchFail,
            41 => Opcode::List,
            42 => Opcode::UnList,
            43 => Opcode::UnListSlice,
            44 => Opcode::TryListLen,
            45 => Opcode::Field,
            46 => Opcode::UnRecord,
            47 => Opcode::TryRecordField,
            48 => Opcode::LoadSelf,
            49 => Opcode::InitRecGroup,
            50 => Opcode::Raise,
            51 => Opcode::Warn,
            52 => Opcode::Restart,
            53 => Opcode::IsCondition,
            54 => Opcode::Move,
            55 => Opcode::RecordUpdate,
            56 => Opcode::Defer,
            57 => Opcode::Protocol,
            58 => Opcode::ProtocolMethod,
            59 => Opcode::ExtendProtocol,
            60 => Opcode::Noop,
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
