#![no_main]
// Differential Oracle 4: Malformed LSP JSON-RPC Streams & Untrusted `.kkb` v2 Bytecode.
// Note: `libfuzzer_sys::fuzz_target!` expands an `unsafe extern "C"` FFI entry point;
// the `kikkoscript` library crates remain strictly `#![forbid(unsafe_code)]`.

use kikkoscript::{Closure, Fiber, HostBytecode};
use kikkoscript_cli::{decode_lsp_messages, run_lsp_stream_in_memory};
use kikkoscript_common::{
    bytecode::{
        decode_host_bytecode, decode_host_bytecode_untrusted, encode_host_bytecode, BYTECODE_MAGIC,
        BYTECODE_VERSION,
    },
    sha256::Sha256,
};
use libfuzzer_sys::fuzz_target;

fn fuzz_lsp(payload: &[u8]) {
    let input_mentions_mh = payload.windows(3).any(|w| w == b"#mh");

    // Pass 1: raw framing bytes (headers, Content-Length, truncated frames, non-UTF8).
    if let Ok((_, out)) = run_lsp_stream_in_memory(payload) {
        if !out.is_empty() {
            decode_lsp_messages(&out)
                .expect("LSP server emitted invalid framed JSON-RPC output");
            if !input_mentions_mh {
                assert!(
                    !out.windows(3).any(|w| w == b"#mh"),
                    "LSP server leaked private #mh macro helper slot"
                );
            }
        }
    }

    // Pass 2: wrap payload in a valid Content-Length frame so fuzzing hits
    // JSON parsing and LSP method dispatch immediately.
    let mut framed = Vec::with_capacity(payload.len() + 48);
    let header = format!("Content-Length: {}\r\n\r\n", payload.len());
    framed.extend_from_slice(header.as_bytes());
    framed.extend_from_slice(payload);
    if let Ok((_, out)) = run_lsp_stream_in_memory(&framed) {
        if !out.is_empty() {
            decode_lsp_messages(&out)
                .expect("LSP server emitted invalid framed JSON-RPC output");
            if !input_mentions_mh {
                assert!(
                    !out.windows(3).any(|w| w == b"#mh"),
                    "LSP server leaked private #mh macro helper slot in framed pass"
                );
            }
        }
    }
}

fn verify_and_run_decoded(lam: std::sync::Arc<kikkoscript_common::lambda::Lambda>, globals: &[String]) {
    assert!(
        lam.verify_detailed().is_ok(),
        "decoded .kkb v2 lambda failed verify_detailed"
    );
    let reencoded = encode_host_bytecode(&lam, globals)
        .expect("verified decoded lambda must re-encode");
    let (redecoded, reglobals) = decode_host_bytecode(&reencoded)
        .expect("re-encoded .kkb v2 buffer must decode cleanly");
    assert_eq!(reglobals.as_slice(), globals);
    assert!(redecoded.verify_detailed().is_ok());
    assert_eq!(
        redecoded.code, lam.code,
        "load-time superinstruction fusion must be deterministic across .kkb round-trip"
    );
    if !lam.contains_builtin_std_effect() {
        let (untrusted_redec, untrusted_globals) = decode_host_bytecode_untrusted(&reencoded)
            .expect("non-std re-encoded .kkb v2 must pass untrusted decoder");
        assert_eq!(untrusted_globals.as_slice(), globals);
        assert!(untrusted_redec.verify_detailed().is_ok());
    }

    if globals.is_empty() {
        let mut fiber = Fiber::init(Closure::wrap(lam))
            .with_max_frames(64)
            .with_step_budget(10_000)
            .with_memory_budget(256 * 1024);
        let _ = fiber.eval();
    }
}

fn fuzz_kkb(payload: &[u8]) {
    // Pass 1: raw untrusted bytes directly (exercises header + SHA-256 checks).
    if let Ok((lam, globals)) = decode_host_bytecode_untrusted(payload) {
        assert!(
            !lam.contains_builtin_std_effect(),
            "decode_host_bytecode_untrusted accepted forged built-in std effect"
        );
        verify_and_run_decoded(lam, &globals);
    }
    let _ = decode_host_bytecode(payload);
    let _ = HostBytecode::from_bytes(payload);

    // Pass 2: wrap arbitrary payload bytes in a validly framed & SHA-256-signed
    // `.kkb` v2 container so the fuzzer punches straight past SHA-256 into the
    // structural decoder, constant pool, EffectId checks, regex codec, and verifier.
    let mut signed = Vec::with_capacity(16 + payload.len() + 32);
    signed.extend_from_slice(&BYTECODE_MAGIC);
    signed.extend_from_slice(&BYTECODE_VERSION.to_be_bytes());
    signed.extend_from_slice(&0u32.to_be_bytes());
    signed.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    signed.extend_from_slice(payload);
    let digest = Sha256::digest_bytes(&signed);
    signed.extend_from_slice(&digest);

    if let Ok((lam, globals)) = decode_host_bytecode_untrusted(&signed) {
        assert!(
            !lam.contains_builtin_std_effect(),
            "decode_host_bytecode_untrusted accepted forged built-in std effect in signed payload"
        );
        verify_and_run_decoded(lam, &globals);
    }
    if let Ok((lam, globals)) = decode_host_bytecode(&signed) {
        verify_and_run_decoded(lam, &globals);
    }
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 16_384 {
        return;
    }
    let mode = data[0];
    let payload = &data[1..];
    if (mode & 1) == 0 {
        fuzz_lsp(payload);
    } else {
        fuzz_kkb(payload);
    }
});
