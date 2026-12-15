#![no_main]
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library itself remains strictly `#![forbid(unsafe_code)]`.

use libfuzzer_sys::fuzz_target;
use kikkoscript::{
    compiler::{Desugarer, Expander, Hoister, Lexer, Parser, Reader},
    Source,
};

fuzz_target!(|data: &[u8]| {
    if data.len() > 8_192 {
        return;
    }
    if let Ok(src) = core::str::from_utf8(data) {
        let source = Source::source(src);
        if let Ok(tokens) = Lexer::lex(source) {
            if let Ok(tree) = Reader::read(tokens) {
                if let Ok(expanded) = Expander::expand(tree) {
                    if let Ok((ast, symbols)) = Parser::parse(expanded) {
                        if let Ok(cst) = Desugarer::desugar(ast) {
                            let _ = Hoister::hoist(cst, symbols);
                        }
                    }
                }
            }
        }
    }
});
