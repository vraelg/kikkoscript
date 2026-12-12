#![no_main]
#![forbid(unsafe_code)]

use libfuzzer_sys::fuzz_target;
use kikkoscript::{host::Host, Source};

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let mut host = Host::sandbox(20_000)
            .with_memory_budget(2 * 1024 * 1024)
            .with_macros(false);
        let _ = host.eval_source(Source::source(src));
    }
});
