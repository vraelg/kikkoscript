use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = ::kikkoscript_common)]
pub union BadUnion {
    pub a: i64,
    pub b: f64,
}
