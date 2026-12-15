#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript_common::regex::{parse_grammar, RegexFlags, RegexProgram};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 4_096 {
        return;
    }
    let Ok(s) = core::str::from_utf8(data) else {
        return;
    };
    let (pat, rest) = match s.split_once('\0') {
        Some(pair) => pair,
        None => (s, "abc 123 foo_bar"),
    };
    let (text, rep) = match rest.split_once('\0') {
        Some(pair) => pair,
        None => (rest, "$0"),
    };

    if let Ok(rx) = RegexProgram::compile(pat, RegexFlags::default()) {
        let mut budget = 20_000usize;
        let _ = rx.find_first(text, &mut budget);
        let mut budget2 = 20_000usize;
        let _ = rx.find_all(text, &mut budget2);
        let mut budget3 = 20_000usize;
        let _ = rx.replace_all_bounded(text, rep, &mut budget3, 64 * 1024);

        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(rx));
        let mut budget4 = 20_000usize;
        let _ = parse_grammar(&g, "top", text, &mut budget4, true);
    }
});
