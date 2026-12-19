#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands to an `unsafe extern "C"` entry point,
// so `#![forbid(unsafe_code)]` cannot be placed on the fuzz harness binary itself
// (the `kikkoscript` and `kikkoscript-common` crates remain strictly `#![forbid(unsafe_code)]`).

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use kikkoscript::Fiber;
use kikkoscript_common::{
    bytecode::{decode_lambda, encode_lambda},
    lambda::Lambda,
    regex::{RegexFlags, RegexProgram},
    Closure, Data, Rat,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 4_096 {
        return;
    }
    let decls = (data[0] as usize) % 16;
    let code = data[1..].to_vec();

    let mut sample_map = BTreeMap::new();
    sample_map.insert(Data::keyword("k"), Data::Integer(1));
    let mut sample_set = BTreeSet::new();
    sample_set.insert(Data::keyword("k"));
    let mut sample_rec = BTreeMap::new();
    sample_rec.insert("x".to_string(), Data::Integer(1));
    let sample_rx = RegexProgram::compile("<digit>+", RegexFlags::default()).unwrap();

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
        Data::rat(Rat::new(3, 4).unwrap()),
        Data::string("x"),
        Data::keyword("tag"),
        Data::kind("Tag"),
        Data::bytes(vec![1, 2, 3]),
        Data::float_array(vec![1.0, 2.0]),
        Data::Regex(Arc::new(sample_rx)),
        Data::list(vec![Data::Integer(1), Data::Integer(2)]),
        Data::tuple(vec![Data::Integer(1), Data::Integer(2)]),
        Data::map(sample_map),
        Data::set(sample_set),
        Data::record(sample_rec),
    ];

    if lambda.verify_detailed().is_ok() {
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(lambda.clone())))
            .with_max_frames(64)
            .with_step_budget(10_000)
            .with_memory_budget(256 * 1024);
        let _ = fiber.eval();

        if let Ok(encoded) = encode_lambda(&lambda) {
            let decoded =
                decode_lambda(&encoded).expect("verified encoded lambda must decode cleanly");
            assert!(decoded.verify_detailed().is_ok());
            let mut fiber2 = Fiber::init(Closure::wrap(decoded))
                .with_max_frames(64)
                .with_step_budget(10_000)
                .with_memory_budget(256 * 1024);
            let _ = fiber2.eval();
        }
    }
});
