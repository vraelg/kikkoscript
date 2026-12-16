use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = ::kikkoscript_common)]
pub struct UnknownFieldAttr {
    #[inject(bogus = "x")]
    pub x: i64,
}
