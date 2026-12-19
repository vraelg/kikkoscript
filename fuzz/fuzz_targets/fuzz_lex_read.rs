#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{check_lex, check_read, format_token_stream, Source};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 16_384 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let source = Source::source(src);
        let lex_res = check_lex(source.clone());
        let read_res = check_read(source.clone());
        if read_res.is_ok() {
            assert!(
                lex_res.is_ok(),
                "check_read succeeded where check_lex failed"
            );
            assert!(
                format_token_stream(source).is_ok(),
                "format_token_stream failed after check_lex succeeded"
            );
        }
    }
});
