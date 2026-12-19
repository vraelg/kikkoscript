#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use std::{collections::BTreeMap, sync::Arc};

use kikkoscript_common::regex::{
    check_grammar_left_recursion_budgeted, parse_grammar, RegexFlags, RegexProgram,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 4_096 {
        return;
    }
    let flag_bits = data[0];
    let flags = RegexFlags {
        ignore_case: (flag_bits & 1) != 0,
        ratchet: (flag_bits & 2) != 0,
        sigspace: (flag_bits & 4) != 0,
        ascii: (flag_bits & 8) != 0,
    };
    let Ok(s) = core::str::from_utf8(&data[1..]) else {
        return;
    };
    let parts: Vec<&str> = s.split('\0').collect();
    let (top_pat, sub_pat, text, rep) = match parts.as_slice() {
        [p] => (*p, "<alpha>+", "abc 123 (foo_bar)", "$0"),
        [p, t] => (*p, "<alpha>+", *t, "$0"),
        [p, t, r] => (*p, "<alpha>+", *t, *r),
        [p, sub, t, r, ..] => (*p, *sub, *t, *r),
        [] => return,
    };

    if let Ok(rx) = RegexProgram::compile(top_pat, flags) {
        let mut b1 = 20_000usize;
        let _ = rx.find_first(text, &mut b1);
        let mut b2 = 20_000usize;
        let _ = rx.find_all(text, &mut b2);
        let mut b3 = 20_000usize;
        let _ = rx.replace_all_bounded(text, rep, &mut b3, 64 * 1024);

        let mut g = BTreeMap::new();
        g.insert("top".to_string(), Arc::new(rx));
        if let Ok(sub_rx) = RegexProgram::compile(sub_pat, flags) {
            g.insert("sub".to_string(), Arc::new(sub_rx));
        }

        let mut lr_budget = 20_000usize;
        let _ = check_grammar_left_recursion_budgeted(&g, &mut lr_budget);

        let mut b4 = 20_000usize;
        let traced = parse_grammar(&g, "top", text, &mut b4, true);
        let mut b5 = 20_000usize;
        let untraced = parse_grammar(&g, "top", text, &mut b5, false);
        match (traced, untraced) {
            (Ok((Some(t_node), _)), Ok((Some(u_node), _))) => {
                assert_eq!(t_node.text, u_node.text, "traced vs untraced grammar match text");
                assert_eq!(t_node.start, u_node.start, "traced vs untraced grammar start");
                assert_eq!(t_node.end, u_node.end, "traced vs untraced grammar end");
                assert_eq!(
                    t_node.captures, u_node.captures,
                    "traced vs untraced grammar captures"
                );
            }
            (Ok((None, _)), Ok((None, _))) => {}
            (Err(_), Err(_)) => {}
            (Err(kikkoscript_common::regex::RegexRuntimeError::OutputLimitExceeded { .. }), Ok(_))
            | (Err(kikkoscript_common::regex::RegexRuntimeError::StepBudgetExceeded), Ok(_)) => {}
            (t, u) => panic!("traced vs untraced grammar diverged: {:?} vs {:?}", t, u),
        }
    }
});
