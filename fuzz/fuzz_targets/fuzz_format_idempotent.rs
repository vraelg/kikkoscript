#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use libfuzzer_sys::fuzz_target;
use kikkoscript::format_source;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        if let Ok(formatted) = format_source(src) {
            let second = format_source(&formatted)
                .expect("formatter output must always remain valid to format again");
            assert_eq!(formatted, second, "format_source must be strictly idempotent");
        }
    }
});
