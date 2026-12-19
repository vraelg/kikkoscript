#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{format_source, parse_syntax, Source};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let orig_parses = parse_syntax(Source::source(src)).is_ok();
        match format_source(src) {
            Ok(formatted) => {
                let second = format_source(&formatted)
                    .expect("formatter output must always remain valid to format again");
                assert_eq!(formatted, second, "format_source must be strictly idempotent");
                if orig_parses {
                    assert!(
                        parse_syntax(Source::source(&formatted)).is_ok(),
                        "format_source broke valid syntax:\n--- orig ---\n{}\n--- fmt ---\n{}",
                        src,
                        formatted
                    );
                }
            }
            Err(err) => {
                if orig_parses {
                    panic!(
                        "format_source rejected syntactically valid program: {}\n--- orig ---\n{}",
                        err, src
                    );
                }
            }
        }
    }
});
