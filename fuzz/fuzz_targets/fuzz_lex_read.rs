#![no_main]
#![forbid(unsafe_code)]

use libfuzzer_sys::fuzz_target;
use kikkoscript::{compiler, Source};

fuzz_target!(|data: &[u8]| {
    if data.len() > 16_384 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let source = Source::source(src);
        if let Ok(tokens) = compiler::lex(source) {
            let _ = compiler::Reader::read(tokens);
        }
    }
});
