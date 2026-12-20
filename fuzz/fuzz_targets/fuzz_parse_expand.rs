#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{compile_source, parse_syntax, typecheck_source, Source};
use kikkoscript_common::bytecode::{decode_lambda, encode_lambda};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let source = Source::source(src);
        if parse_syntax(source.clone()).is_ok() {
            let _ = typecheck_source(source.clone());
            if let Ok(lambda) = compile_source(source) {
                assert!(
                    lambda.verify_detailed().is_ok(),
                    "compiler emitted bytecode that failed verify_detailed"
                );
                if let Ok(encoded) = encode_lambda(&lambda) {
                    let decoded = decode_lambda(&encoded)
                        .expect("compiled portable Core .kkb must decode cleanly");
                    assert!(
                        decoded.verify_detailed().is_ok(),
                        "decoded compiled lambda failed verify_detailed after load-time fusion"
                    );
                }
            }
        }
    }
});
