#![no_main]
// Differential Oracle 3: Wave 4 `.ii` Inert Data Format Round-Trip,
// Canonicalization, Budget-Cap, and `IIValue <-> Data` Equivalence.
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{
    ii::{self, IIValue, ParseOptions},
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    let Ok(s) = core::str::from_utf8(data) else {
        return;
    };

    // Exercise tight depth/memory/step caps for panic/OOM freedom.
    let tight = ParseOptions {
        max_depth: 12,
        max_bytes: 32 * 1024,
        max_steps: 20_000,
        tags: None,
    };
    let _ = ii::parse_with_options(s, &tight);

    match ii::parse(s) {
        Ok(val) => {
            let compact = ii::stringify(&val);
            let pretty = ii::stringify_pretty(&val);
            assert_eq!(
                ii::try_stringify(&val).expect("parsed IIValue must pass try_stringify"),
                compact
            );
            assert_eq!(
                ii::try_stringify_pretty(&val)
                    .expect("parsed IIValue must pass try_stringify_pretty"),
                pretty
            );
            let reparsed_compact = ii::parse(&compact)
                .expect("stringify output of parsed IIValue must always parse");
            let reparsed_pretty = ii::parse(&pretty)
                .expect("stringify_pretty output of parsed IIValue must always parse");
            assert_eq!(reparsed_compact, val, "stringify round-trip mismatch");
            assert_eq!(reparsed_pretty, val, "stringify_pretty round-trip mismatch");
            assert_eq!(
                ii::stringify(&reparsed_compact),
                compact,
                "ii::stringify must be canonical"
            );

            let fmt1 = ii::format(s).expect("valid ii document must format");
            let fmt2 = ii::format(&fmt1).expect("formatted ii document must reformat");
            assert_eq!(fmt1, fmt2, "ii::format must be strictly idempotent");
            let reparsed_fmt = ii::parse(&fmt1).expect("formatted ii document must parse");
            assert_eq!(reparsed_fmt, val, "ii::format changed parsed IIValue semantics");

            let runtime_data = val.to_ii_data();
            let roundtripped = IIValue::from_ii_data(&runtime_data)
                .expect("IIValue::to_ii_data -> from_ii_data must round-trip");
            assert_eq!(roundtripped, val, "IIValue <-> Data round-trip mismatch");
        }
        Err(_) => {
            assert!(
                ii::format(s).is_err(),
                "ii::format accepted document rejected by ii::parse: {:?}",
                s
            );
        }
    }
});
