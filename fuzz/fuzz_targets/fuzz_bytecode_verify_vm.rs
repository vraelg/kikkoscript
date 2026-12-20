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
    lambda::{Captured, Lambda},
    opcode::Opcode,
    regex::{RegexFlags, RegexProgram},
    Closure, Data, KkBytes, Rat,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 4_096 {
        return;
    }
    let header = data[0];
    let decls = (header & 0x0F) as usize;
    let include_cap_child = (header & 0x10) != 0;
    let code = data[1..].to_vec();

    // Exercise KkBytes zero-copy slicing, retention compaction, and CoW mutation invariants.
    let bytes_orig = KkBytes::new(data.to_vec());
    let lo = (header as usize) % (data.len() + 1);
    let hi = lo + ((data[1] as usize) % (data.len() - lo + 1));
    let (mut bytes_slice, _alloc) = bytes_orig.slice_with_alloc(lo, hi);
    assert_eq!(bytes_slice.as_slice(), &data[lo..hi]);
    if !bytes_slice.is_empty() {
        let first_before = bytes_orig.as_slice()[lo];
        bytes_slice.make_mut()[0] ^= 0x5A;
        assert_eq!(
            bytes_orig.as_slice()[lo], first_before,
            "KkBytes CoW mutation must not alias original buffer"
        );
    }

    let mut sample_map = BTreeMap::new();
    sample_map.insert(Data::keyword("k"), Data::Integer(1));
    let mut sample_set = BTreeSet::new();
    sample_set.insert(Data::keyword("k"));
    let mut sample_rec = BTreeMap::new();
    sample_rec.insert("x".to_string(), Data::Integer(1));
    let sample_rx = RegexProgram::compile("<digit>+", RegexFlags::default()).unwrap();
    let sample_sym_param_rx = RegexProgram::compile_full(
        "<sym> $delim",
        RegexFlags {
            ignore_case: true,
            ratchet: true,
            sigspace: false,
            ascii: false,
        },
        Some("kw"),
        &["delim".to_string()],
    )
    .unwrap();
    let (sliced_bytes, _) = KkBytes::new(vec![0, 1, 2, 3, 4, 5, 6, 7]).slice_with_alloc(2, 6);

    // Zero-capture callable thunk (arity 1, returns Unit) usable by Defer / Call.
    let mut zero_cap_thunk = Lambda::with_arity(1);
    zero_cap_thunk.constants.push(Data::Unit);
    zero_cap_thunk.emit(Opcode::Del);
    zero_cap_thunk.emit(Opcode::Con);
    zero_cap_thunk.emit_u16(0);
    zero_cap_thunk.emit(Opcode::Return);
    zero_cap_thunk.emit_u16(0);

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
        Data::string("e\u{0301}\r\n"),
        Data::Bytes(sliced_bytes),
        Data::Regex(Arc::new(sample_sym_param_rx)),
        Data::Lambda(Arc::new(zero_cap_thunk)),
    ];

    if include_cap_child {
        // Callable child capturing parent local 0 and exercising TakeCap + SaveCap.
        let mut takecap_child = Lambda::with_arity(1);
        takecap_child.captures.push(Captured::Local(0));
        takecap_child.emit(Opcode::Del);
        takecap_child.emit(Opcode::TakeCap);
        takecap_child.emit_u16(0);
        takecap_child.emit(Opcode::Copy);
        takecap_child.emit(Opcode::SaveCap);
        takecap_child.emit_u16(0);
        takecap_child.emit(Opcode::Return);
        takecap_child.emit_u16(0);
        lambda.constants.push(Data::Lambda(Arc::new(takecap_child)));
    }

    if lambda.verify_detailed().is_ok() {
        // Portable Core ISA contract: verify_portable_core agrees exactly with !has_vm_superinstructions.
        assert_eq!(
            lambda.verify_portable_core().is_ok(),
            !lambda.has_vm_superinstructions(),
            "verify_portable_core must accept iff lambda has zero VM superinstructions"
        );

        // Load-time superinstruction fusion must preserve verifier validity.
        let mut fused = lambda.clone();
        fused.fuse_superinstructions();
        assert!(
            fused.verify_detailed().is_ok(),
            "fuse_superinstructions produced bytecode that failed verify_detailed"
        );

        let mut fiber = Fiber::init(Closure::wrap(Arc::new(lambda.clone())))
            .with_max_frames(64)
            .with_step_budget(10_000)
            .with_memory_budget(256 * 1024);
        let _ = fiber.eval();

        let mut fiber_fused = Fiber::init(Closure::wrap(Arc::new(fused)))
            .with_max_frames(64)
            .with_step_budget(10_000)
            .with_memory_budget(256 * 1024);
        let _ = fiber_fused.eval();

        if let Ok(encoded) = encode_lambda(&lambda) {
            let decoded =
                decode_lambda(&encoded).expect("verified encoded lambda must decode cleanly");
            assert!(decoded.verify_detailed().is_ok());
            let reencoded = encode_lambda(&decoded)
                .expect("decoded lambda must re-encode cleanly to portable Core .kkb");
            assert_eq!(
                encoded, reencoded,
                "portable Core .kkb round-trip must be byte-for-byte deterministic"
            );
            let mut fiber2 = Fiber::init(Closure::wrap(decoded))
                .with_max_frames(64)
                .with_step_budget(10_000)
                .with_memory_budget(256 * 1024);
            let _ = fiber2.eval();
        }
    }
});
