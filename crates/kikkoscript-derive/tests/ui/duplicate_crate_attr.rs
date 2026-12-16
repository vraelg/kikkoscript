use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = ::kikkoscript_common, crate = ::kikkoscript_common)]
pub struct DuplicateCrate {
    pub x: i64,
}
