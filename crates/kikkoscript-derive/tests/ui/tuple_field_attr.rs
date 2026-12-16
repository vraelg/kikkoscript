use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = ::kikkoscript_common)]
pub struct TupleFieldAttr(#[inject(rename = "x")] pub i64);
