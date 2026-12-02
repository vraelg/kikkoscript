use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TySymbol(usize);

/// Built-in KikkoScript datatypes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    // KikkoScript Data (Atomic)
    Natural,
    Integer,
    Float,
    // Boolean, // TODO: should be just standard library enum?
    String,

    // Function
    // <arg> -> <body> / <ty>
    Function {
        arg: TySymbol,
        body: TySymbol,
        effect: TySymbol,
    },
    // TODO: fibers still good idea?
    Fiber {
        takes: TySymbol,
        yields: TySymbol,
    },

    // Compound
    Tuple(Vec<TySymbol>),
    List(TySymbol),
    // TODO: hashmap?
    Record(Vec<TySymbol>), // TODO: names for records and enums
    Enum(Vec<TySymbol>),
}

pub struct TyPool {
    #[allow(dead_code)] // Planned for Milestone 4 Hindley-Milner type inference
    tys: HashMap<TySymbol, Ty>,
}
