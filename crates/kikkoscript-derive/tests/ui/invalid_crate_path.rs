use kikkoscript_derive::Inject;

#[derive(Inject)]
#[inject(crate = "123::bad")]
pub struct InvalidCratePath {
    pub x: i64,
}
