#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{compile_with_prelude, host::Host, typecheck_with_prelude, Source};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let source = Source::source(src);
        if typecheck_with_prelude(source.clone()).is_ok() {
            if let Ok(closure) = compile_with_prelude(source.clone()) {
                assert!(
                    closure.lambda.verify_detailed().is_ok(),
                    "prelude compiler emitted bytecode that failed verify_detailed"
                );
            }
        }
        let mut host_no_macros = Host::sandbox(20_000)
            .with_memory_budget(2 * 1024 * 1024)
            .with_macros(false);
        let _ = host_no_macros.eval_source(source.clone());

        let mut host_with_macros = Host::sandbox(20_000)
            .with_memory_budget(2 * 1024 * 1024)
            .with_macros(true);
        let _ = host_with_macros.eval_source(source);
    }
});
