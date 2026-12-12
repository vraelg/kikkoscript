#![no_main]
#![forbid(unsafe_code)]

use std::sync::Arc;

use kikkoscript::{
    common::{closure::Closure, data::Data, lambda::Lambda},
    vm::fiber::Fiber,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 4_096 {
        return;
    }
    let decls = (data[0] as usize) % 16;
    let code = data[1..].to_vec();

    let mut lambda = Lambda::empty();
    lambda.decls = decls;
    lambda.code = code;
    lambda.constants = vec![
        Data::Unit,
        Data::Boolean(true),
        Data::Boolean(false),
        Data::Integer(0),
        Data::Integer(1),
        Data::Integer(-1),
        Data::Float(1.5),
        Data::string("x"),
        Data::kind("Tag"),
        Data::list(vec![Data::Integer(1), Data::Integer(2)]),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
    ];

    if lambda.verify_detailed().is_ok() {
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(lambda)))
            .with_max_frames(64)
            .with_step_budget(10_000)
            .with_memory_budget(256 * 1024);
        let _ = fiber.eval();
    }
});
