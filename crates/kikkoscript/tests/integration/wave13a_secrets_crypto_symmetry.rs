//! Wave 13A Pass 1 integration tests covering all 5 deliverables:
//! 1. Zeroize-on-drop `Secret-Bytes` runtime type, builtins, formatting, and `.kkb` v2 refusal.
//! 2. VM `inspect` lexical opaque sealing (`#<Opaque TypeName>` outside defining module).
//! 3. Symmetric `Bytes` LE/BE codecs (`u16`/`u32`/`u64`/`f32`/`f64`) and `bytes-*index-of*`.
//! 4. Complete 8-function `str-*index-of*` matrix and DWIM `str-strip-prefix`/`str-strip-suffix`.
//! 5. Pure `#![no_std]` zero-dependency crypto builtins and lazy `std.crypto`.

use kikkoscript::{
    common::{
        bytecode::encode_lambda,
        lambda::Lambda,
        opcode::Opcode,
    },
    typecheck_with_prelude, Data, Effect, Host, HostBytecode, ResumeSignal, SandboxConfig,
    SecretBytes, Session, Source,
};

fn run_checked(src: &str) -> Data {
    Host::new()
        .eval_str(src)
        .unwrap_or_else(|e| panic!("expected script to succeed, got error: {}", e))
}

#[test]
fn deliverable1_secret_bytes_end_to_end_and_no_leak() {
    let script = r##"
record Holder = { key :: Secret-Bytes, ok :: Bool }
s1 = secret-from-str "sk_live_super_secret_token_987654321"
s2 = secret-from-bytes (bytes-from-str "sk_live_super_secret_token_987654321")
s3 = secret-from-str "sk_live_super_secret_token_987654322"
s-short = secret-from-str "short"
s-empty = secret-from-bytes (bytes-empty ())

basic-ok =
    is-secret-bytes s1
    and not (is-secret-bytes (bytes-from-str "plain"))
    and not (is-secret-bytes "plain")
    and secret-len s1 == 36
    and secret-len s-empty == 0
    and secret-ct-eq s1 s2
    and not (secret-ct-eq s1 s3)
    and not (secret-ct-eq s1 s-short)
    and map-get s2 (map-assoc s1 99 (map-empty ())) == Some 99
    and set-has s2 (set-conj s1 (set-empty ()))
    and not (set-has s3 (set-conj s1 (set-empty ())))
    and bytes-to-str (secret-expose s1) == Ok "sk_live_super_secret_token_987654321"
    and bytes-len (secret-expose s-empty) == 0

no-leak-ok =
    to-string s1 == "#<secret-bytes>"
    and to-string s-empty == "#<secret-bytes>"
    and "token=${s1}" == "token=#<secret-bytes>"
    and inspect s1 == "#<secret-bytes>"
    and inspect s-empty == "#<secret-bytes>"
    and inspect [s1, s-short] == "[#<secret-bytes>, #<secret-bytes>]"
    and inspect (s1, 42) == "(#<secret-bytes>, 42)"
    and inspect (Holder { key = s1, ok = true }) == "{ key = #<secret-bytes>, ok = true }"
    and inspect { :key s1 } == "{ :key #<secret-bytes> }"
    and inspect (Some s1) == "Some #<secret-bytes>"
    and to-string [s1] == "[#<secret-bytes>]"
    and to-string (Some s1) == "Some #<secret-bytes>"

(basic-ok, no-leak-ok)
"##;
    let res = run_checked(script);
    assert_eq!(
        res,
        Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
    );

    // `==` and `!=` on `Secret-Bytes` are statically rejected (must use `secret-ct-eq`).
    for (label, bad_expr) in [
        (
            "Secret-Bytes ==",
            "s1 = secret-from-str \"abc\"\ns2 = secret-from-str \"abc\"\ns1 == s2",
        ),
        (
            "Secret-Bytes !=",
            "s1 = secret-from-str \"abc\"\ns2 = secret-from-str \"def\"\ns1 != s2",
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_expr))
            .expect_err("Secret-Bytes equality operators must be rejected statically");
        let rendered = format!("{err}");
        assert!(
            rendered.contains("Eq") && rendered.contains("secret-ct-eq"),
            "{label}: expected Eq error with secret-ct-eq hint, got: {rendered}"
        );
    }

    // Host Inject round-trip for SecretBytes.
    let secret_in = SecretBytes::from_slice(b"host-api-key-material");
    let mut host = Host::new().with_value("api-key", secret_in.clone());
    let round_tripped: SecretBytes = host
        .eval_str_as("api-key")
        .expect("SecretBytes Inject round-trip must succeed");
    assert!(round_tripped.ct_eq(&secret_in));
    let exposed: Data = host
        .eval_str("bytes-to-str (secret-expose api-key)")
        .expect("secret-expose on host-injected SecretBytes");
    assert_eq!(
        exposed,
        Data::label("Ok", Data::string("host-api-key-material"))
    );

    // Passing Secret-Bytes to runtime-checked error previews must never expose bytes.
    let err_preview = Data::SecretBytes(secret_in).format_preview(256);
    assert_eq!(err_preview, "#<secret-bytes>");

    // `.kkb` v2 refuses to serialize `Data::SecretBytes` constants.
    let mut lam = Lambda::empty();
    lam.constants
        .push(Data::secret_bytes(b"cannot-persist".to_vec()));
    lam.code = vec![Opcode::Con as u8, 0, 0];
    let enc_err = encode_lambda(&lam).expect_err(".kkb v2 must refuse Secret-Bytes");
    assert!(enc_err.message().contains("Secret-Bytes"));

    // Memory budget and step budget enforcement on Secret-Bytes builtins.
    let mut tight_mem = Host::new().with_sandbox_config(SandboxConfig {
        memory_budget: Some(128),
        ..SandboxConfig::default()
    });
    let mem_err = tight_mem
        .eval_str(r#"secret-from-str (str-repeat 1000 "a")"#)
        .expect_err("secret-from-str must respect memory budget");
    assert!(
        mem_err.to_string().contains("memory") || mem_err.to_string().contains("Resource"),
        "unexpected error: {}",
        mem_err
    );

    let big_sec = SecretBytes::new(vec![0xAB; 100_000]);
    let mut tight_steps = Host::new()
        .with_sandbox_config(SandboxConfig {
            step_budget: Some(500),
            ..SandboxConfig::default()
        })
        .with_value("a", big_sec.clone())
        .with_value("b", big_sec);
    let step_err = tight_steps
        .eval_str("secret-ct-eq a b")
        .expect_err("secret-ct-eq must respect step budget");
    assert!(
        step_err.to_string().contains("step") || step_err.to_string().contains("Budget"),
        "unexpected error: {}",
        step_err
    );
}

#[test]
fn deliverable2_vm_inspect_opaque_sealing_full_matrix() {
    let script = r##"
auth = module do
    @pub { Token, make-token, bump-token, inspect-inside, inspect-all-inside }
    opaque record Token = { raw :: String, id :: Int }
    make-token = raw -> Token { raw = raw, id = 7 }
    bump-token = t -> Token { ..t, id = t.id + 1 }
    inspect-inside = t -> inspect t
    inspect-all-inside = xs -> map inspect xs
end

validated = module do
    @pub { Positive, make-pos, show-pos }
    opaque record Positive = { n :: Int } where p -> p.n > 0
    make-pos = n -> Positive { n = n }
    show-pos = p -> inspect p
end

vault = module do
    @pub { Secret-Box, mk-empty, mk-wrap, mk-pair, mk-many, show-box }
    opaque type Secret-Box =
        | Empty
        | Wrap String
        | Pair { k :: String, v :: Int }
    mk-empty = () -> Empty
    mk-wrap = s -> Wrap s
    mk-pair = (k, v) -> Pair { k = k, v = v }
    mk-many = xs -> map Wrap xs
    show-box = b -> inspect b
end

nested = module do
    @pub { Outer, mk-outer, outer-inspect-both, sub }
    opaque record Outer = { o :: Int }
    mk-outer = n -> Outer { o = n }
    sub = module do
        @pub { Inner, mk-inner, sub-inspect-both }
        opaque record Inner = { i :: String }
        mk-inner = s -> Inner { i = s }
        sub-inspect-both = (o, i) -> (inspect o, inspect i)
    end
    outer-inspect-both = (o, i) -> (inspect o, inspect i)
end

shadowed = module do
    @pub { Tag, mk-opaque, inner }
    opaque record Tag = { secret :: String }
    mk-opaque = s -> Tag { secret = s }
    inner = module do
        @pub { Tag, mk-plain }
        record Tag = { plain :: String }
        mk-plain = s -> Tag { plain = s }
    end
end

;; Generative module factory: two distinct instances of the same opaque record
;; must NOT pierce each other's sealing.
make-factory = () -> module do
    @pub { Key, mk, peek }
    opaque record Key = { v :: Int }
    mk = n -> Key { v = n }
    peek = x -> inspect x
end
f1 = make-factory ()
f2 = make-factory ()
k1 = f1.mk 111
k2 = f2.mk 222

tok = auth.make-token "sk-live"
tok2 = auth.bump-token tok
pos = validated.make-pos 42
b-empty = vault.mk-empty ()
b-wrap = vault.mk-wrap "hidden"
b-pair = vault.mk-pair ("k", 99)
b-many = vault.mk-many ["x", "y"]
o-val = nested.mk-outer 10
i-val = nested.sub.mk-inner "deep"
op-tag = shadowed.mk-opaque "top-secret"
pl-tag = shadowed.inner.mk-plain "visible"

record-ok =
    auth.inspect-inside tok == "{ id = 7, raw = \"sk-live\" }"
    and auth.inspect-all-inside [tok, tok2] == [
        "{ id = 7, raw = \"sk-live\" }",
        "{ id = 8, raw = \"sk-live\" }",
    ]
    and inspect tok == "#<Opaque Token>"
    and inspect tok2 == "#<Opaque Token>"
    and inspect [tok] == "[#<Opaque Token>]"
    and inspect { :wrapped tok } == "{ :wrapped #<Opaque Token> }"
    and inspect (Some tok) == "Some #<Opaque Token>"

contract-record-ok =
    validated.show-pos pos == "{ n = 42 }"
    and inspect pos == "#<Opaque Positive>"

adt-ok =
    vault.show-box b-empty == "Empty"
    and vault.show-box b-wrap == "Wrap \"hidden\""
    and vault.show-box b-pair == "Pair { k = \"k\", v = 99 }"
    and inspect b-empty == "#<Opaque Secret-Box>"
    and inspect b-wrap == "#<Opaque Secret-Box>"
    and inspect b-pair == "#<Opaque Secret-Box>"
    and inspect b-many == "[#<Opaque Secret-Box>, #<Opaque Secret-Box>]"

nested-ok =
    nested.sub.sub-inspect-both (o-val, i-val) == ("{ o = 10 }", "{ i = \"deep\" }")
    and nested.outer-inspect-both (o-val, i-val) == ("{ o = 10 }", "#<Opaque Inner>")
    and inspect (o-val, i-val) == "(#<Opaque Outer>, #<Opaque Inner>)"

shadow-and-gen-ok =
    inspect op-tag == "#<Opaque Tag>"
    and inspect pl-tag == "{ plain = \"visible\" }"
    and f1.peek k1 == "{ v = 111 }"
    and f2.peek k2 == "{ v = 222 }"
    and f1.peek k2 == "#<Opaque Key>"
    and f2.peek k1 == "#<Opaque Key>"
    and inspect k1 == "#<Opaque Key>"

(record-ok, contract-record-ok, adt-ok, nested-ok, shadow-and-gen-ok)
"##;
    let res = run_checked(script);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // CompilerInternal opaque helpers are rejected in user source code.
    for forbidden in [
        "__opaque-scope-new ()",
        "__seal-opaque-record \"T\" 1 {}",
        "__seal-opaque-label \"T\" 1 None",
        "__inspect-scoped [] 1",
    ] {
        Host::new()
            .eval_str(forbidden)
            .expect_err("CompilerInternal opaque helper must be rejected in user source");
    }

    // `.kkb` v2 round-trip preserves opaque sealing identically.
    let kkb_src = r#"
m = module do
    @pub { Secret, mk, peek }
    opaque record Secret = { pin :: Int }
    mk = n -> Secret { pin = n }
    peek = s -> inspect s
end
s = m.mk 1234
(m.peek s, inspect s)
"#;
    let mut host = Host::new();
    let compiled = host
        .compile_bytecode(Source::named(kkb_src, "<opaque-kkb-test>"))
        .expect("compile opaque script to .kkb v2");
    let raw_kkb = compiled.to_bytes().expect("serialize .kkb v2");
    let decoded = HostBytecode::from_bytes(&raw_kkb).expect("decode .kkb v2");
    let kkb_out = host
        .run_bytecode(decoded)
        .expect("run decoded .kkb v2 with opaque sealing");
    assert_eq!(
        kkb_out,
        Data::tuple(vec![
            Data::string("{ pin = 1234 }"),
            Data::string("#<Opaque Secret>"),
        ])
    );

    // Host-level `format_preview` on a returned opaque value seals its internals.
    let raw_opaque = run_checked(
        r#"
m = module do
    @pub { Vault, mk }
    opaque record Vault = { pin :: Int }
    mk = n -> Vault { pin = n }
end
m.mk 9999
"#,
    );
    assert_eq!(raw_opaque.format_preview(256), "#<Opaque Vault>");
    assert_eq!(raw_opaque.format_inspect_preview(256), "#<Opaque Vault>");

    // EffectTrace replay (`freeze_replay_data`) preserves opaque sealing even when
    // the opaque record wraps a closure with strong upvalues.
    #[derive(Effect)]
    #[effect(name = "Echo-Opaque")]
    struct EchoOpaque(Data);

    let replay_src = r#"
effect Echo-Opaque
m = module do
    @pub { Handle, mk }
    opaque record Handle = { f :: Int -> Int, tag :: String }
    mk = offset -> do
        mut n = offset
        Handle { f = x -> x + n, tag = "secret-tag" }
    end
end
h = m.mk 5
echoed = Echo-Opaque h
inspect echoed
"#;
    let mut replay_host = Host::new()
        .on_effect_signal::<EchoOpaque, _>(|EchoOpaque(d), _| Ok(ResumeSignal::Value(d)));
    let (val, trace) = replay_host
        .eval_str_recorded(replay_src)
        .expect("record effects with opaque record");
    assert_eq!(val, Data::string("#<Opaque Handle>"));
    let replayed = Host::new()
        .replay_str(replay_src, &trace)
        .expect("replay effects with opaque record");
    assert_eq!(replayed, Data::string("#<Opaque Handle>"));
}

#[test]
fn deliverable3_symmetric_bytes_le_be_codecs_and_index_of() {
    let script = r#"
;; 1. Exact endianness byte patterns and round-trips for u16/u32/u64/f32/f64.
u16-ok =
    bytes-to-hex (bytes-write-u16-be 0x1234) == "1234"
    and bytes-to-hex (bytes-write-u16-le 0x1234) == "3412"
    and bytes-read-u16-be 0 (bytes-write-u16-be 0x1234) == Some 0x1234
    and bytes-read-u16-le 0 (bytes-write-u16-le 0x1234) == Some 0x1234
    and bytes-read-u16-be 0 (bytes-write-u16-be 65535) == Some 65535
    and bytes-read-u16-le 0 (bytes-write-u16-le 0) == Some 0
    and bytes-read-u16-be 1 (bytes-write-u16-be 0x1234) == None
    and bytes-read-u16-le -1 (bytes-write-u16-le 0x1234) == None

u32-ok =
    bytes-to-hex (bytes-write-u32-be 0x01020304) == "01020304"
    and bytes-to-hex (bytes-write-u32-le 0x01020304) == "04030201"
    and bytes-read-u32-le 0 (bytes-write-u32-le 0xDEADBEEF) == Some 0xDEADBEEF
    and bytes-read-u32-le 1 (bytes-write-u32-le 0x01020304) == None
    and bytes-read-u32-le -1 (bytes-write-u32-le 0x01020304) == None

u64-ok =
    bytes-to-hex (bytes-write-u64-be 0x0102030405060708) == "0102030405060708"
    and bytes-to-hex (bytes-write-u64-le 0x0102030405060708) == "0807060504030201"
    and bytes-read-u64-le 0 (bytes-write-u64-le -1) == Some -1
    and bytes-read-u64-be 0 (bytes-write-u64-be -42) == Some -42
    and bytes-read-u64-le 1 (bytes-write-u64-le 7) == None

f32-ok =
    bytes-to-hex (bytes-write-f32-be 1.5) == "3fc00000"
    and bytes-to-hex (bytes-write-f32-le 1.5) == "0000c03f"
    and bytes-read-f32-be 0 (bytes-write-f32-be 1.5) == Some 1.5
    and bytes-read-f32-le 0 (bytes-write-f32-le -3.25) == Some -3.25
    and bytes-read-f32-be 2 (bytes-write-f32-be 1.5) == None
    and bytes-read-f32-le -1 (bytes-write-f32-le 1.5) == None

f64-ok =
    bytes-to-hex (bytes-write-f64-be 1.5) == "3ff8000000000000"
    and bytes-to-hex (bytes-write-f64-le 1.5) == "000000000000f83f"
    and bytes-read-f64-be 0 (bytes-write-f64-be 3.141592653589793) == Some 3.141592653589793
    and bytes-read-f64-le 0 (bytes-write-f64-le -0.125) == Some -0.125
    and bytes-read-f64-be 4 (bytes-write-f64-be 1.5) == None
    and bytes-read-f64-le -1 (bytes-write-f64-le 1.5) == None

;; 2. Out-of-range u16/u32 write signals `:std/invalid-range`.
caught-u16-hi = handle do
    _ = bytes-write-u16-be 65536
    false
end with do
    | raise (:std/invalid-range, _) -> true
    | raise _ -> false
end
caught-u16-lo = handle do
    _ = bytes-write-u16-le -1
    false
end with do
    | raise (:std/invalid-range, _) -> true
    | raise _ -> false
end
caught-u32-le-hi = handle do
    _ = bytes-write-u32-le 4294967296
    false
end with do
    | raise (:std/invalid-range, _) -> true
    | raise _ -> false
end
range-ok = caught-u16-hi and caught-u16-lo and caught-u32-le-hi

;; 3. All 4 bytes-*index-of* search builtins (including overlapping & bounds).
hay = bytes-from-str "ababa-aba"
empty = bytes-empty ()
aba = bytes-from-str "aba"
single = bytes-from-str "a"
missing = bytes-from-str "xyz"

search-ok =
    bytes-index-of aba hay == Some 0
    and bytes-index-of single hay == Some 0
    and bytes-index-of missing hay == None
    and bytes-index-of empty hay == Some 0
    and bytes-index-of empty empty == Some 0
    and bytes-index-of-from aba 0 hay == Some 0
    and bytes-index-of-from aba 1 hay == Some 2
    and bytes-index-of-from aba 3 hay == Some 6
    and bytes-index-of-from aba 7 hay == None
    and bytes-index-of-from aba -1 hay == None
    and bytes-index-of-from empty 9 hay == Some 9
    and bytes-index-of-from empty 10 hay == None
    and bytes-last-index-of aba hay == Some 6
    and bytes-last-index-of single hay == Some 8
    and bytes-last-index-of missing hay == None
    and bytes-last-index-of empty hay == Some 9
    and bytes-last-index-of empty empty == Some 0
    and bytes-last-index-of-from aba 9 hay == Some 6
    and bytes-last-index-of-from aba 6 hay == Some 6
    and bytes-last-index-of-from aba 5 hay == Some 2
    and bytes-last-index-of-from aba 2 hay == Some 2
    and bytes-last-index-of-from aba 1 hay == Some 0
    and bytes-last-index-of-from aba 0 hay == Some 0
    and bytes-last-index-of-from aba 10 hay == None
    and bytes-last-index-of-from aba -1 hay == None
    and bytes-last-index-of-from empty 4 hay == Some 4
    and bytes-last-index-of-from empty 10 hay == None

(u16-ok, u32-ok, u64-ok, f32-ok, f64-ok, range-ok, search-ok)
"#;
    let res = run_checked(script);
    assert_eq!(
        res,
        Data::tuple(vec![Data::Boolean(true); 7])
    );

    // Step budget enforcement on byte search.
    let mut tight = Host::new()
        .with_sandbox_config(SandboxConfig {
            step_budget: Some(300),
            ..SandboxConfig::default()
        })
        .with_value("h", kikkoscript::Bytes(vec![b'a'; 100_000]));
    let err = tight
        .eval_str(r#"bytes-last-index-of (bytes-from-str "ba") h"#)
        .expect_err("bytes-last-index-of must enforce step budget");
    assert!(
        err.to_string().contains("step") || err.to_string().contains("Budget"),
        "unexpected error: {}",
        err
    );
}

#[test]
fn deliverable4_str_index_of_matrix_and_dwim_strip() {
    let script = r#"
;; 1. Complete 8-function str-*index-of* matrix (grapheme & byte layers).
ascii-ok =
    str-index-of "ab" "ababab" == Some 0
    and str-index-of-from "ab" 1 "ababab" == Some 2
    and str-index-of-from "ab" 4 "ababab" == Some 4
    and str-index-of-from "ab" 5 "ababab" == None
    and str-index-of-from "ab" -1 "ababab" == None
    and str-index-of-from "" 6 "ababab" == Some 6
    and str-index-of-from "" 7 "ababab" == None
    and str-last-index-of "ab" "ababab" == Some 4
    and str-last-index-of-from "ab" 6 "ababab" == Some 4
    and str-last-index-of-from "ab" 4 "ababab" == Some 4
    and str-last-index-of-from "ab" 3 "ababab" == Some 2
    and str-last-index-of-from "ab" 1 "ababab" == Some 0
    and str-last-index-of-from "ab" 0 "ababab" == Some 0
    and str-last-index-of-from "ab" 7 "ababab" == None
    and str-last-index-of-from "ab" -1 "ababab" == None
    and str-last-index-of-from "" 3 "ababab" == Some 3
    and str-last-index-of-from "" 7 "ababab" == None

;; Grapheme boundary alignment with combining marks, CRLF, ZWJ emoji, and flags.
;; "e\u{0301}x👨‍👩‍👧‍👦🇺🇸e\u{0301}" has 5 graphemes:
;;   0 = "e\u{0301}", 1 = "x", 2 = "👨‍👩‍👧‍👦", 3 = "🇺🇸", 4 = "e\u{0301}"
uni = "e\u{0301}x👨‍👩‍👧‍👦🇺🇸e\u{0301}"
grapheme-ok =
    str-len uni == 5
    and str-index-of "e" uni == None
    and str-index-of "e\u{0301}" uni == Some 0
    and str-index-of-from "e\u{0301}" 1 uni == Some 4
    and str-index-of-from "e\u{0301}" 4 uni == Some 4
    and str-index-of-from "e\u{0301}" 5 uni == None
    and str-index-of-from "" 5 uni == Some 5
    and str-index-of-from "" 6 uni == None
    and str-last-index-of "e\u{0301}" uni == Some 4
    and str-last-index-of-from "e\u{0301}" 5 uni == Some 4
    and str-last-index-of-from "e\u{0301}" 4 uni == Some 4
    and str-last-index-of-from "e\u{0301}" 3 uni == Some 0
    and str-last-index-of-from "e\u{0301}" 0 uni == Some 0
    and str-last-index-of-from "e\u{0301}" 6 uni == None
    and str-last-index-of-from "" 5 uni == Some 5
    and str-last-index-of-from "" 6 uni == None
    and str-index-of-from "\r" 0 "\r\n\r" == Some 1
    and str-last-index-of-from "\r\n" 1 "\r\n\r\n" == Some 1
    and str-last-index-of-from "\r\n" 0 "\r\n\r\n" == Some 0

;; Byte-offset layer: mid-codepoint offsets return None; window end never panics
;; even when `from + needle.len()` falls mid-UTF-8-codepoint (e.g. "a🦀a" at offset 1 with "a").
;; "a🦀a": byte 0='a', bytes 1..5='🦀', byte 5='a', len=6.
crab = "a🦀a"
byte-ok =
    str-byte-index-of "a" crab == Some 0
    and str-byte-index-of-from "a" 1 crab == Some 5
    and str-byte-index-of-from "a" 2 crab == None
    and str-byte-last-index-of "a" crab == Some 5
    and str-byte-last-index-of "🦀" crab == Some 1
    and str-byte-last-index-of "" crab == Some 6
    and str-byte-last-index-of-from "a" 6 crab == Some 5
    and str-byte-last-index-of-from "a" 5 crab == Some 5
    and str-byte-last-index-of-from "a" 1 crab == Some 0
    and str-byte-last-index-of-from "a" 0 crab == Some 0
    and str-byte-last-index-of-from "a" 2 crab == None
    and str-byte-last-index-of-from "a" -1 crab == None
    and str-byte-last-index-of-from "a" 7 crab == None
    and str-byte-last-index-of-from "" 1 crab == Some 1
    and str-byte-last-index-of-from "" 2 crab == None
    and str-byte-last-index-of-from "🦀" 1 crab == Some 1

;; 2. DWIM str-strip-prefix / str-strip-suffix (`String -> String -> String`),
;; plus std.fmt.int-to-hex-padded, while str-split-once / str-rsplit-once stay Option.
dwim-ok =
    str-strip-prefix "sha256-" "sha256-abc" == "abc"
    and str-strip-prefix "sha256-" "md5-abc" == "md5-abc"
    and str-strip-prefix "" "abc" == "abc"
    and str-strip-prefix "abc" "abc" == ""
    and str-strip-prefix "e\u{0301}" "e\u{0301}ok" == "ok"
    and str-strip-suffix ".kk" "app.kk" == "app"
    and str-strip-suffix ".rs" "app.kk" == "app.kk"
    and str-strip-suffix "" "abc" == "abc"
    and str-strip-suffix "abc" "abc" == ""
    and str-strip-suffix "🇺🇸" "hi🇺🇸" == "hi"
    and std.fmt.int-to-hex-padded 4 255 == "00ff"
    and std.fmt.int-to-hex-padded 4 -15 == "-000f"
    and std.fmt.int-to-hex-padded 4 0 == "0000"
    and str-split-once "=" "k=v=extra" == Some ("k", "v=extra")
    and str-split-once "=" "plain" == None
    and str-rsplit-once "/" "a/b/c.kk" == Some ("a/b", "c.kk")
    and str-rsplit-once "/" "plain.kk" == None

(ascii-ok, grapheme-ok, byte-ok, dwim-ok)
"#;
    let res = run_checked(script);
    assert_eq!(
        res,
        Data::tuple(vec![Data::Boolean(true); 4])
    );
}

#[test]
fn deliverable4_str_index_of_from_step_budget_rejects_huge_scans() {
    let big_str = "a".repeat(100_000);
    for expr in [
        r#"str-index-of-from "b" 10 big"#,
        r#"str-last-index-of-from "b" 50000 big"#,
        r#"str-byte-last-index-of "b" big"#,
        r#"str-byte-last-index-of-from "b" 50000 big"#,
    ] {
        let mut tight = Host::new()
            .with_sandbox_config(SandboxConfig {
                step_budget: Some(300),
                ..SandboxConfig::default()
            })
            .with_value("big", big_str.clone());
        let err = tight
            .eval_str(expr)
            .expect_err("search over 100KB string must exceed 300-step budget");
        assert!(
            err.to_string().contains("step") || err.to_string().contains("Budget"),
            "unexpected error for {}: {}",
            expr,
            err
        );
    }
}

#[test]
fn deliverable5_std_crypto_and_pure_crypto_builtins() {
    let script = r#"
empty = bytes-empty ()
abc = bytes-from-str "abc"

;; 1. SHA-256 & SHA-512 & HMAC-SHA256 & HMAC-SHA512
sha-ok =
    std.crypto.sha256-hex abc == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    and bytes-len (std.crypto.sha256 abc) == 32
    and std.crypto.sha512-hex empty == "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
    and std.crypto.sha512-hex abc == "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
    and bytes-len (std.crypto.sha512 abc) == 64
    and bytes-to-hex (std.crypto.hmac-sha256 (bytes-from-str "Jefe") (bytes-from-str "what do ya want for nothing?")) == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
    and bytes-to-hex (std.crypto.hmac-sha512 (bytes-from-str "Jefe") (bytes-from-str "what do ya want for nothing?")) == "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea2505549758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"

;; 2. RFC 7693 BLAKE2b (unkeyed 64B, unkeyed 32B, keyed, invalid parameters -> Err)
blake2b-ok =
    std.crypto.blake2b-hex 64 abc == Ok "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
    and std.crypto.blake2b-hex 32 empty == Ok "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8"
    and map-ok bytes-len (std.crypto.blake2b 16 abc) == Ok 16
    and map-ok bytes-to-hex (std.crypto.blake2b-keyed 32 (bytes-from-str "secret-key") abc) == Ok (match blake2b-keyed 32 (bytes-from-str "secret-key") abc do | Ok b -> bytes-to-hex b | Err _ -> "" end)
    and is-err (std.crypto.blake2b 0 abc)
    and is-err (std.crypto.blake2b 65 abc)
    and is-err (std.crypto.blake2b-hex 0 abc)
    and is-err (std.crypto.blake2b-keyed 32 (bytes-from-str (str-repeat 65 "k")) abc)

;; 3. Official BLAKE3 (empty, short, multi-chunk 3072B, keyed, derive-key, bad key)
seq-bytes = n -> do
    go = (i, acc) -> if i == n do bytes-from-list acc else go (i + 1, [..acc, i mod 251]) end
    go (0, [])
end
key-32 = bytes-from-str "whats the Elvish word for friend"
b3-multi = seq-bytes 3072
blake3-ok =
    std.crypto.blake3-hex empty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    and bytes-len (std.crypto.blake3 abc) == 32
    and std.crypto.blake3-hex b3-multi == "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"
    and map-ok bytes-to-hex (std.crypto.blake3-keyed key-32 empty) == Ok "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26"
    and is-err (std.crypto.blake3-keyed (bytes-from-str "too-short") empty)
    and bytes-to-hex (std.crypto.blake3-derive-key "BLAKE3 2019-12-27 16:29:52 test vectors context" empty) == "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"

;; 4. Strict RFC 8032 Ed25519 verification (TV1, TV2, TV3 + negative rejections)
must-hex = h -> match bytes-from-hex h do | Ok b -> b | Err _ -> bytes-empty () end
pk1 = must-hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
sig1 = must-hex "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
pk2 = must-hex "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
sig2 = must-hex "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
msg2 = must-hex "72"
pk3 = must-hex "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"
sig3 = must-hex "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"
msg3 = must-hex "af82"

;; Non-canonical S == L (order of base point) and small-order identity public key
bad-sig-s-ge-l = must-hex "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010"
small-order-pk = must-hex "0100000000000000000000000000000000000000000000000000000000000000"
ed25519-ok =
    std.crypto.ed25519-verify pk1 sig1 empty
    and std.crypto.ed25519-verify pk2 sig2 msg2
    and std.crypto.ed25519-verify pk3 sig3 msg3
    and not (std.crypto.ed25519-verify pk1 sig1 msg2)
    and not (std.crypto.ed25519-verify pk2 sig1 empty)
    and not (std.crypto.ed25519-verify pk1 bad-sig-s-ge-l empty)
    and not (std.crypto.ed25519-verify small-order-pk sig1 empty)
    and not (std.crypto.ed25519-verify empty sig1 empty)
    and not (std.crypto.ed25519-verify pk1 empty empty)

;; 5. Constant-time & Secret-Bytes helpers re-exported by std.crypto
sec-a = std.crypto.secret-from-str "pepper"
sec-b = std.crypto.secret-from-bytes (bytes-from-str "pepper")
helpers-ok =
    std.crypto.ct-eq abc abc
    and not (std.crypto.ct-eq abc empty)
    and std.crypto.secret-ct-eq sec-a sec-b
    and std.crypto.secret-len sec-a == 6
    and bytes-to-str (std.crypto.secret-expose sec-a) == Ok "pepper"

(sha-ok, blake2b-ok, blake3-ok, ed25519-ok, helpers-ok)
"#;
    let res = run_checked(script);
    assert_eq!(res, Data::tuple(vec![Data::Boolean(true); 5]));

    // Lazy loading in REPL `Session`: `std.crypto` loads on demand cleanly.
    let mut sess = Session::new();
    let v1 = sess
        .eval_str("x = 1 + 2\nx")
        .expect("prompt 1 without std.crypto");
    assert_eq!(v1, Data::Integer(3));
    let v2 = sess
        .eval_str(r#"std.crypto.blake3-hex (bytes-from-str "")"#)
        .expect("prompt 2 lazily loads std.crypto");
    assert_eq!(
        v2,
        Data::string("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
    );
    let v3 = sess
        .eval_str(r#"std.crypto.sha512-hex (bytes-from-str "")"#)
        .expect("prompt 3 reuses loaded std.crypto");
    assert_eq!(
        v3,
        Data::string("cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e")
    );

    // Step budget enforcement on crypto builtins.
    let big_buf = kikkoscript::Bytes(vec![0x42; 50_000]);
    for expr in [
        "sha512-bytes buf",
        "blake3-bytes buf",
        "blake2b-bytes 32 buf",
        "ed25519-verify (bytes-empty ()) (bytes-empty ()) buf",
    ] {
        let mut tight = Host::new()
            .with_sandbox_config(SandboxConfig {
                step_budget: Some(150),
                ..SandboxConfig::default()
            })
            .with_value("buf", big_buf.clone());
        let err = tight
            .eval_str(expr)
            .expect_err("crypto builtin must enforce VM step budget");
        assert!(
            err.to_string().contains("step") || err.to_string().contains("Budget"),
            "unexpected error for {}: {}",
            expr,
            err
        );
    }
}

#[test]
fn wave13a_reflector_opaque_nested_blocks_contract_shadowing_determinism_and_budgets() {
    // 1. MUST-FIX #7a: opaque declarations inside nested `do` blocks, `if`/`else`
    //    branches, `match` arms, `handle` arms, and `restart` arms are sealed outside
    //    their declaring block and transparent inside.
    let nested_script = r##"
from-block = do
    opaque record Blk-Sec = { pin :: Int }
    v = Blk-Sec { pin = 111 }
    (inspect v, v)
end

from-if-then = flag -> if flag do
    opaque record If-Sec = { tag :: String }
    v = If-Sec { tag = "yes" }
    (inspect v, Some v)
else
    ("none", None)
end

from-if-else = flag -> if flag do
    ("none", None)
else
    opaque type Else-Box =
        | Else-Wrap Int
    v = Else-Wrap 222
    (inspect v, Some v)
end

from-match = opt -> match opt do
    | Some n -> do
        opaque type Match-Box =
            | Match-Wrap Int
        v = Match-Wrap n
        (inspect v, Some v)
    end
    | None -> ("none", None)
end

effect Ask-Sec
from-handle = () -> handle do
    Ask-Sec ()
end with do
    | Ask-Sec _ -> do
        opaque record Handle-Sec = { k :: String }
        v = Handle-Sec { k = "handled" }
        (inspect v, v)
    end
end

from-restart = () -> handle do
    restart do
        raise :std/test-err "boom"
    end with do
        | :recover n -> do
            opaque record Restart-Sec = { n :: Int }
            v = Restart-Sec { n = if is-int n do n else 0 end }
            (inspect v, v)
        end
    end
end with k do
    | raise (:std/test-err, _) -> k.restart :recover 77
end

(blk-in, blk-val) = from-block
(if-t-in, if-t-val) = from-if-then true
(if-f-in, if-f-val) = from-if-else false
(m-in, m-val) = from-match (Some 333)
(h-in, h-val) = from-handle ()
(r-in, r-val) = from-restart ()

ok-block = blk-in == "{ pin = 111 }" and inspect blk-val == "#<Opaque Blk-Sec>"
ok-if =
    if-t-in == "{ tag = \"yes\" }"
    and inspect if-t-val == "Some #<Opaque If-Sec>"
    and if-f-in == "Else-Wrap 222"
    and inspect if-f-val == "Some #<Opaque Else-Box>"
ok-match = m-in == "Match-Wrap 333" and inspect m-val == "Some #<Opaque Match-Box>"
ok-handle = h-in == "{ k = \"handled\" }" and inspect h-val == "#<Opaque Handle-Sec>"
ok-restart = r-in == "{ n = 77 }" and inspect r-val == "#<Opaque Restart-Sec>"

(ok-block, ok-if, ok-match, ok-handle, ok-restart)
"##;
    let res = run_checked(nested_script);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
            Data::Boolean(true),
        ])
    );

    // 2. MUST-FIX #7b: non-opaque contracted record shadows outer opaque record of same name.
    let shadow_contract_script = r#"
outer = module do
    @pub { Tag, mk-opaque, inner, mk-block-plain }
    opaque record Tag = { secret :: String }
    mk-opaque = s -> Tag { secret = s }
    inner = module do
        @pub { Tag, mk-plain }
        record Tag = { plain :: String } where t -> str-len t.plain > 0
        mk-plain = s -> Tag { plain = s }
    end
    mk-block-plain = s -> do
        record Tag = { plain :: String } where t -> str-len t.plain > 0
        Tag { plain = s }
    end
end
op = outer.mk-opaque "hidden"
pl1 = outer.inner.mk-plain "visible"
pl2 = outer.mk-block-plain "also-visible"
(inspect op, inspect pl1, inspect pl2)
"#;
    let shadow_res = run_checked(shadow_contract_script);
    assert_eq!(
        shadow_res,
        Data::tuple(vec![
            Data::string("#<Opaque Tag>"),
            Data::string("{ plain = \"visible\" }"),
            Data::string("{ plain = \"also-visible\" }"),
        ])
    );

    // 3. MUST-FIX #6: `.kkb` bytecode emitted for multi-scope opaque sealing is 100% deterministic.
    let det_src = r#"
effect Ping
m = module do
    @pub { A, B, run }
    opaque record A = { a :: Int }
    opaque record B = { b :: Int }
    sub = module do
        @pub { C, f }
        opaque record C = { c :: Int }
        f = x -> handle do
            Ping x
        end with k do
            | Ping n -> k.resume (inspect (A { a = n }, B { b = n }, C { c = n }))
        end
    end
    run = n -> sub.f n
end
m.run 1
"#;
    let bytes_a = Host::new()
        .compile_bytecode(Source::named(det_src, "<det-opaque>"))
        .expect("compile deterministic opaque bytecode 1")
        .to_bytes()
        .expect("encode deterministic opaque bytecode 1");
    let bytes_b = Host::new()
        .compile_bytecode(Source::named(det_src, "<det-opaque>"))
        .expect("compile deterministic opaque bytecode 2")
        .to_bytes()
        .expect("encode deterministic opaque bytecode 2");
    assert_eq!(
        bytes_a, bytes_b,
        "multi-scope opaque sealing bytecode must be byte-for-byte deterministic"
    );

    // 4. MUST-FIX #4: step-budget cap applies to `inspect`, `to-string`, and scoped `inspect`.
    let big_list: Vec<i64> = (0..5_000).collect();
    for expr in [
        "inspect big",
        "to-string big",
        "m = module do\n    @pub { show }\n    opaque record S = { x :: Int }\n    show = v -> inspect v\nend\nm.show big",
    ] {
        let mut tight_steps = Host::new()
            .with_sandbox_config(SandboxConfig {
                step_budget: Some(250),
                memory_budget: Some(64 * 1024 * 1024),
                ..SandboxConfig::default()
            })
            .with_value("big", big_list.clone());
        let err = tight_steps
            .eval_str(expr)
            .expect_err("formatting large value under tight step budget must fail");
        assert!(
            err.to_string().contains("Budget") || err.to_string().contains("step"),
            "expected step budget error for `{}`, got: {}",
            expr,
            err
        );
    }

    // Tight memory budget enforced on opaque record sealing (including shared record cloning).
    let mut tight_seal = Host::new().with_sandbox_config(SandboxConfig {
        memory_budget: Some(512),
        ..SandboxConfig::default()
    });
    let seal_err = tight_seal
        .eval_str(
            r#"
m = module do
    @pub { mk }
    opaque record Wide = {
        a :: Int, b :: Int, c :: Int, d :: Int,
        e :: Int, f :: Int, g :: Int, h :: Int,
        i :: Int, j :: Int, k :: Int, l :: Int,
    }
    mk = () -> do
        w0 = Wide { a = 1, b = 2, c = 3, d = 4, e = 5, f = 6, g = 7, h = 8, i = 9, j = 10, k = 11, l = 12 }
        w1 = Wide { ..w0, a = 99 }
        (w0, w1)
    end
end
m.mk ()
"#,
        )
        .expect_err("opaque record sealing must respect tight memory budget");
    assert!(
        seal_err.to_string().contains("memory") || seal_err.to_string().contains("Resource"),
        "unexpected error: {}",
        seal_err
    );
}

#[test]
fn ed25519_verify_enforces_realistic_step_budget_before_curve_math() {
    // [A-M1] `ed25519-verify` charges 262_144 work units (4_096 steps) before curve math,
    // so a tight step_budget of 1_000 must halt cleanly with step-budget exhaustion.
    let mut tight = Host::new().with_sandbox_config(SandboxConfig {
        step_budget: Some(1_000),
        memory_budget: Some(16 * 1024 * 1024),
        ..SandboxConfig::default()
    });
    let err = tight
        .eval_str(
            r#"
pk = unwrap (bytes-from-hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
sig = unwrap (bytes-from-hex "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
ed25519-verify pk sig (bytes-empty ())
"#,
        )
        .expect_err("ed25519-verify under 1_000 step budget must fail with step-budget exhaustion");
    assert!(
        err.to_string().contains("Budget") || err.to_string().contains("step"),
        "expected step budget exhaustion error, got: {}",
        err
    );
}

#[test]
fn imported_public_record_and_adt_shadow_outer_opaque_decl_without_over_sealing() {
    // [A-L1] An inner submodule importing a public record or ADT (named, mixed, wildcard,
    // aliased, or from a separately compiled sibling module) whose name or constructor
    // collides with an outer `opaque` declaration must NOT over-seal the public value.
    let inline_script = r#"
pub-mod = module do
    @pub { Tag, Pub-Box, helper }
    record Tag = { plain :: String }
    type Pub-Box = | Box-Val String
    helper = 1
end

alias-mod = module do
    @pub { Alt-Rec }
    record Alt-Rec = { label :: String }
end

outer = module do
    @pub { Tag, Secret-Box, mk-opaque-rec, mk-opaque-adt, inner-named, inner-mixed, inner-wild, inner-alias }
    opaque record Tag = { secret :: String }
    opaque type Secret-Box = | Box-Val String
    mk-opaque-rec = s -> Tag { secret = s }
    mk-opaque-adt = s -> Box-Val s

    inner-named = module do
        use pub-mod.{ Tag, Pub-Box }
        @pub { mk-rec, mk-adt }
        mk-rec = s -> Tag { plain = s }
        mk-adt = s -> Box-Val s
    end

    inner-mixed = module do
        use pub-mod.{ Tag, Pub-Box, helper }
        @pub { mk-rec, mk-adt }
        mk-rec = s -> do
            _ = helper
            Tag { plain = s }
        end
        mk-adt = s -> Box-Val s
    end

    inner-wild = module do
        use pub-mod.{..}
        @pub { mk-rec, mk-adt }
        mk-rec = s -> Tag { plain = s }
        mk-adt = s -> Box-Val s
    end

    inner-alias = module do
        use alias-mod.{ Alt-Rec as Tag }
        @pub { mk-rec }
        mk-rec = s -> Tag { label = s }
    end
end

(
    inspect (outer.mk-opaque-rec "sec"),
    inspect (outer.mk-opaque-adt "sec"),
    inspect (outer.inner-named.mk-rec "open1"),
    inspect (outer.inner-named.mk-adt "open2"),
    inspect (outer.inner-mixed.mk-rec "open3"),
    inspect (outer.inner-mixed.mk-adt "open4"),
    inspect (outer.inner-wild.mk-rec "open5"),
    inspect (outer.inner-wild.mk-adt "open6"),
    inspect (outer.inner-alias.mk-rec "open7"),
)
"#;
    let res = run_checked(inline_script);
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::string("#<Opaque Tag>"),
            Data::string("#<Opaque Secret-Box>"),
            Data::string("{ plain = \"open1\" }"),
            Data::string("Box-Val \"open2\""),
            Data::string("{ plain = \"open3\" }"),
            Data::string("Box-Val \"open4\""),
            Data::string("{ plain = \"open5\" }"),
            Data::string("Box-Val \"open6\""),
            Data::string("{ label = \"open7\" }"),
        ])
    );

    // Separately compiled sibling file module exporting a public record and ADT
    // imported inside an inner submodule of a module declaring outer opaque types.
    let pub_sibling = kikkoscript::Module::from_parts(
        Source::named(
            r#"
@pub { Tag, Pub-Box }
record Tag = { plain :: String }
type Pub-Box = | Box-Val String
"#,
            "pub_sib.kk",
        ),
        Vec::new(),
    );
    let root_mod = kikkoscript::Module::from_parts(
        Source::named(
            r#"
use pub_sib
outer = module do
    @pub { Tag, Secret-Box, mk-opaque-rec, mk-opaque-adt, inner }
    opaque record Tag = { secret :: String }
    opaque type Secret-Box = | Box-Val String
    mk-opaque-rec = s -> Tag { secret = s }
    mk-opaque-adt = s -> Box-Val s
    inner = module do
        use pub_sib.{ Tag, Pub-Box }
        @pub { mk-rec, mk-adt }
        mk-rec = s -> Tag { plain = s }
        mk-adt = s -> Box-Val s
    end
end
(
    inspect (outer.mk-opaque-rec "s1"),
    inspect (outer.mk-opaque-adt "s2"),
    inspect (outer.inner.mk-rec "p1"),
    inspect (outer.inner.mk-adt "p2"),
)
"#,
            "main.kk",
        ),
        vec![pub_sibling],
    );
    let mod_res = Host::new()
        .eval_module(&root_mod)
        .expect("separate module import shadowing outer opaque decl must succeed");
    assert_eq!(
        mod_res,
        Data::tuple(vec![
            Data::string("#<Opaque Tag>"),
            Data::string("#<Opaque Secret-Box>"),
            Data::string("{ plain = \"p1\" }"),
            Data::string("Box-Val \"p2\""),
        ])
    );
}

#[test]
fn effect_trace_redacts_captured_continuation_and_decliner_handles() {
    // [A-L2] An effect payload carrying a continuation handle (`k.resume` / `k.decline`)
    // or a closure capturing a continuation must be redacted in EffectTrace.
    #[derive(Effect)]
    #[effect(name = "Spy")]
    struct Spy(Data);

    let mut host = Host::new().on_effect_signal::<Spy, _>(|Spy(_), _| Ok(ResumeSignal::Value(Data::Integer(42))));
    let (val, trace) = host
        .eval_str_recorded(
            r#"
effect Inner
effect Spy
handle do
    Inner ()
end with k do
    | Inner () -> do
        _ = Spy (k.resume, k.decline, () -> k.resume 0)
        k.resume 99
    end
end
"#,
        )
        .expect("recording effect carrying continuation handles must succeed");
    assert_eq!(val, Data::Integer(99));
    assert_eq!(trace.events.len(), 1);
    let ev = &trace.events[0];
    assert_eq!(ev.name, "Spy");
    assert!(ev.redacted, "Spy event carrying continuation handles must be marked redacted");
    assert_eq!(
        ev.payload,
        Data::tuple(vec![
            Data::string("<redacted>"),
            Data::string("<redacted>"),
            Data::string("<redacted>"),
        ])
    );
}

#[test]
fn sealed_opaque_adt_import_and_pub_use_reexport_and_same_block_shadowing() {
    // 1. [R2-M1] Importing a sealed `opaque type Ext = | Secret String` from another
    //    inline module MUST NOT unseal the importing module's own `opaque type My-Vault = | Secret String`.
    let inline_sealed_import = r#"
ext-mod = module do
    @pub { Ext, mk-ext }
    opaque type Ext = | Secret String
    mk-ext = s -> Secret s
end

my-mod = module do
    use ext-mod.{ Ext }
    @pub { My-Vault, mk-vault, pass-ext }
    opaque type My-Vault = | Secret String
    mk-vault = s -> Secret s
    pass-ext :: Ext -> Ext
    pass-ext = x -> x
end

(inspect (my-mod.mk-vault "my-secret"), inspect (my-mod.pass-ext (ext-mod.mk-ext "ext-secret")))
"#;
    assert_eq!(
        run_checked(inline_sealed_import),
        Data::tuple(vec![
            Data::string("#<Opaque My-Vault>"),
            Data::string("#<Opaque Ext>"),
        ])
    );

    // Also verify when `ext_sib` is a separately compiled sibling file module.
    let ext_sib = kikkoscript::Module::from_parts(
        Source::named(
            r#"
@pub { Ext, mk-ext }
opaque type Ext = | Secret String
mk-ext = s -> Secret s
"#,
            "ext_sib.kk",
        ),
        Vec::new(),
    );
    let root_sealed = kikkoscript::Module::from_parts(
        Source::named(
            r#"
use ext_sib
my-mod = module do
    use ext_sib.{ Ext }
    @pub { My-Vault, mk-vault, pass-ext }
    opaque type My-Vault = | Secret String
    mk-vault = s -> Secret s
    pass-ext :: Ext -> Ext
    pass-ext = x -> x
end
(inspect (my-mod.mk-vault "my-secret"), inspect (my-mod.pass-ext (ext_sib.mk-ext "ext-secret")))
"#,
            "main.kk",
        ),
        vec![ext_sib],
    );
    assert_eq!(
        Host::new()
            .eval_module(&root_sealed)
            .expect("separately compiled sealed opaque ADT import must succeed"),
        Data::tuple(vec![
            Data::string("#<Opaque My-Vault>"),
            Data::string("#<Opaque Ext>"),
        ])
    );

    // 2. [B-L2] Inline `@pub use` re-export of a public ADT (`mod a` -> `mod b` -> inner block,
    //    including aliased re-export) properly shadows an outer opaque constructor without over-sealing.
    let reexport_script = r#"
mod-a = module do
    @pub { Pub-Box }
    type Pub-Box = | Box-Val String
end

mod-b = module do
    @pub use mod-a.{ Pub-Box }
    @pub use mod-a.{ Pub-Box as Re-Box }
end

outer = module do
    @pub { Secret-Box, mk-opaque, mk-via-reexport, mk-via-alias }
    opaque type Secret-Box = | Box-Val String
    mk-opaque = s -> Box-Val s
    mk-via-reexport = s -> do
        use mod-b.{ Pub-Box }
        Box-Val s
    end
    mk-via-alias = s -> do
        use mod-b.{ Re-Box }
        Box-Val s
    end
end

(
    inspect (outer.mk-opaque "sec"),
    inspect (outer.mk-via-reexport "open-re"),
    inspect (outer.mk-via-alias "open-alias"),
)
"#;
    assert_eq!(
        run_checked(reexport_script),
        Data::tuple(vec![
            Data::string("#<Opaque Secret-Box>"),
            Data::string("Box-Val \"open-re\""),
            Data::string("Box-Val \"open-alias\""),
        ])
    );

    // 3. [R2-M2] Sequential same-block shadowing in BOTH directions AND aliased `use`:
    //    (a) `opaque record Token` -> `mk-sec` -> later `record Token` -> `mk-pub`
    //    (b) `opaque record Token` -> `mk-sec` -> later `use other.{ Token }` -> `mk-pub`
    //    (c) non-opaque `record Token` -> `mk-pub` -> later `opaque record Token` -> `mk-sec`
    //    (d) `use other.{ Token as Other-Token }` never unseals local `opaque record Token`,
    //        while `use other.{ Other as Token }` shadows `Token` from that point onward.
    let same_block_script = r#"
other = module do
    @pub { Token, Other }
    record Token = { public :: Int }
    record Other = { tag :: String }
end

dir-a = module do
    @pub { mk-sec, mk-pub }
    opaque record Token = { secret :: String }
    mk-sec = s -> Token { secret = s }
    record Token = { public :: Int }
    mk-pub = n -> Token { public = n }
end

dir-b = module do
    @pub { mk-sec, mk-pub }
    opaque record Token = { secret :: String }
    mk-sec = s -> Token { secret = s }
    use other.{ Token }
    mk-pub = n -> Token { public = n }
end

dir-c = module do
    @pub { mk-pub, mk-sec }
    record Token = { public :: Int }
    mk-pub = n -> Token { public = n }
    opaque record Token = { secret :: String }
    mk-sec = s -> Token { secret = s }
end

dir-d = module do
    @pub { mk-sec, mk-other, mk-shadowed }
    opaque record Token = { secret :: String }
    use other.{ Token as Other-Token }
    mk-sec = s -> Token { secret = s }
    mk-other = n -> Other-Token { public = n }
    use other.{ Other as Token }
    mk-shadowed = t -> Token { tag = t }
end

dir-e-adt = module do
    @pub { mk-sec-1, mk-pub-1, mk-pub-2, mk-sec-2 }
    opaque type Vault-A = | Cell String
    mk-sec-1 = s -> Cell s
    type Open-A = | Cell Int
    mk-pub-1 = n -> Cell n
    type Open-B = | Boxed Int
    mk-pub-2 = n -> Boxed n
    opaque type Vault-B = | Boxed String
    mk-sec-2 = s -> Boxed s
end

(
    inspect (dir-a.mk-sec "s1"),
    inspect (dir-a.mk-pub 1),
    inspect (dir-b.mk-sec "s2"),
    inspect (dir-b.mk-pub 2),
    inspect (dir-c.mk-pub 3),
    inspect (dir-c.mk-sec "s3"),
    inspect (dir-d.mk-sec "s4"),
    inspect (dir-d.mk-other 4),
    inspect (dir-d.mk-shadowed "open-tag"),
    inspect (dir-e-adt.mk-sec-1 "s5"),
    inspect (dir-e-adt.mk-pub-1 5),
    inspect (dir-e-adt.mk-pub-2 6),
    inspect (dir-e-adt.mk-sec-2 "s6"),
)
"#;
    assert_eq!(
        run_checked(same_block_script),
        Data::tuple(vec![
            Data::string("#<Opaque Token>"),
            Data::string("{ public = 1 }"),
            Data::string("#<Opaque Token>"),
            Data::string("{ public = 2 }"),
            Data::string("{ public = 3 }"),
            Data::string("#<Opaque Token>"),
            Data::string("#<Opaque Token>"),
            Data::string("{ public = 4 }"),
            Data::string("{ tag = \"open-tag\" }"),
            Data::string("#<Opaque Vault-A>"),
            Data::string("Cell 5"),
            Data::string("Boxed 6"),
            Data::string("#<Opaque Vault-B>"),
        ])
    );
}

#[test]
fn non_adt_trait_effect_imports_and_duplicate_same_name_type_decls_match_unifier() {
    // [R3-M1] Importing a non-ADT record, type alias, sealed opaque type, trait, or
    // effect alias MUST NOT unseal a local `opaque type` constructor or `opaque record`.
    let inline_non_adt_and_trait = r#"
other = module do
    @pub { Box, Box-Alias, Sealed-Box, Some-Trait, Eff-Alias, Ping }
    record Box = { plain :: Int }
    type Box-Alias = Int
    opaque type Sealed-Box = | Hidden String
    trait Some-Trait[a] = do
        tag-of :: a -> String
    end
    effect Ping
    effect Eff-Alias = (Ping)
end

guarded-ctor = module do
    @pub { Secret, mk-rec-import, mk-alias-import, mk-sealed-import }
    opaque type Secret = | Box String
    mk-rec-import = s -> do
        use other.{ Box }
        Box s
    end
    mk-alias-import = s -> do
        use other.{ Box-Alias as Box }
        Box s
    end
    mk-sealed-import = s -> do
        use other.{ Sealed-Box as Box }
        Box s
    end
end

guarded-rec = module do
    @pub { Secret, mk-trait-import, mk-eff-import }
    opaque record Secret = { token :: String }
    mk-trait-import = s -> do
        use other.{ Some-Trait as Secret }
        Secret { token = s }
    end
    mk-eff-import = s -> do
        use other.{ Eff-Alias as Secret }
        Secret { token = s }
    end
end

(
    inspect (guarded-ctor.mk-rec-import "sec-1"),
    inspect (guarded-ctor.mk-alias-import "sec-2"),
    inspect (guarded-ctor.mk-sealed-import "sec-3"),
    inspect (guarded-rec.mk-trait-import "sec-4"),
    inspect (guarded-rec.mk-eff-import "sec-5"),
)
"#;
    assert_eq!(
        run_checked(inline_non_adt_and_trait),
        Data::tuple(vec![
            Data::string("#<Opaque Secret>"),
            Data::string("#<Opaque Secret>"),
            Data::string("#<Opaque Secret>"),
            Data::string("#<Opaque Secret>"),
            Data::string("#<Opaque Secret>"),
        ])
    );

    // Separately compiled sibling module exporting only a trait and non-ADT record
    // must likewise never unseal local opaque types or records.
    let trait_sib = kikkoscript::Module::from_parts(
        Source::named(
            r#"
@pub { Box, Some-Trait }
record Box = { plain :: Int }
trait Some-Trait[a] = do
    tag-of :: a -> String
end
"#,
            "trait_sib.kk",
        ),
        Vec::new(),
    );
    let root_trait_import = kikkoscript::Module::from_parts(
        Source::named(
            r#"
use trait_sib
m = module do
    @pub { Secret-Adt, Secret-Rec, mk-adt, mk-rec }
    opaque type Secret-Adt = | Box String
    opaque record Secret-Rec = { token :: String }
    mk-adt = s -> do
        use trait_sib.{ Box }
        Box s
    end
    mk-rec = s -> do
        use trait_sib.{ Some-Trait as Secret-Rec }
        Secret-Rec { token = s }
    end
end
(inspect (m.mk-adt "s1"), inspect (m.mk-rec "s2"))
"#,
            "main.kk",
        ),
        vec![trait_sib],
    );
    assert_eq!(
        Host::new()
            .eval_module(&root_trait_import)
            .expect("separate module non-ADT and trait imports must keep local opaques sealed"),
        Data::tuple(vec![
            Data::string("#<Opaque Secret-Adt>"),
            Data::string("#<Opaque Secret-Rec>"),
        ])
    );

    // [R3-M2] Duplicate same-name `TypeDecl`s in one block: only the FIRST declaration
    // for a given type name is pre-seeded at block entry (matching `Unifier` Pass 1b),
    // while later same-name declarations take effect sequentially when reached.
    let dup_type_decl_script = r#"
outer-opaque = module do
    @pub { Secret, leak-attempt }
    opaque type Secret = | Box String
    leak-attempt = () -> do
        s = Box "top-secret"
        type Helper = | Dummy Int
        type Helper = | Box Int
        after = Box 7
        (s, after)
    end
end

outer-public = module do
    @pub { Pub, public-preserve }
    type Pub = | Box String
    public-preserve = () -> do
        p = Box "public"
        type Helper = | Dummy Int
        opaque type Helper = | Box Int
        after = Box 9
        (p, after)
    end
end

(s, after-pub) = outer-opaque.leak-attempt ()
(p, after-sec) = outer-public.public-preserve ()
(inspect s, inspect after-pub, inspect p, inspect after-sec)
"#;
    assert_eq!(
        run_checked(dup_type_decl_script),
        Data::tuple(vec![
            Data::string("#<Opaque Secret>"),
            Data::string("Box 7"),
            Data::string("Box \"public\""),
            Data::string("#<Opaque Helper>"),
        ])
    );
}

#[test]
fn first_class_opaque_constructor_preserves_tag_in_par_map_and_host_call_fn() {
    // [B3-M1] `std.par.map Seal xs` on an `opaque type Vault = | Seal String`
    // must preserve the `OpaqueTag` across both inline (1-item) and multi-worker paths.
    let par_map_script = r#"
use std.par as par
vault-mod = module do
    @pub { Vault, mk-one, mk-many, peek-inside }
    opaque type Vault = | Seal String
    mk-one = xs -> par.map Seal xs
    mk-many = xs -> par.map Seal xs
    peek-inside = v -> inspect v
end
one = vault-mod.mk-one ["s0"]
many = vault-mod.mk-many ["s1", "s2", "s3", "s4"]
(
    inspect one,
    inspect many,
    match one do
        | [x] -> vault-mod.peek-inside x
        | _ -> "unexpected"
    end,
)
"#;
    let mut par_host = Host::new().with_par().with_max_parallel_threads(4);
    let par_res = par_host
        .eval_str(par_map_script)
        .expect("par-map with first-class opaque constructor must succeed");
    assert_eq!(
        par_res,
        Data::tuple(vec![
            Data::string("[#<Opaque Vault>]"),
            Data::string("[#<Opaque Vault>, #<Opaque Vault>, #<Opaque Vault>, #<Opaque Vault>]"),
            Data::string("Seal \"s0\""),
        ])
    );

    // [B3-M1] `Host::call_fn` invoking an exported first-class opaque constructor
    // `mk-vault = Seal` must preserve the `OpaqueTag`.
    let mut host = Host::new();
    let exports = host
        .eval_str(
            r#"
vault-mod = module do
    @pub { Vault, mk-vault, peek-inside }
    opaque type Vault = | Seal String
    mk-vault = Seal
    peek-inside = v -> inspect v
end
vault-mod
"#,
        )
        .expect("module exporting first-class opaque constructor must evaluate");
    let ctor = match &exports {
        Data::Record(rec) => rec
            .get("mk-vault")
            .cloned()
            .expect("mk-vault export must exist"),
        other => panic!("expected module record, got: {:?}", other),
    };
    let peek_inside = match &exports {
        Data::Record(rec) => rec
            .get("peek-inside")
            .cloned()
            .expect("peek-inside export must exist"),
        other => panic!("expected module record, got: {:?}", other),
    };
    let sealed = host
        .call_fn(&ctor, Data::string("host-secret"))
        .expect("Host::call_fn on exported opaque constructor must succeed");
    assert_eq!(
        sealed
            .format_inspect_bounded(256)
            .expect("format_inspect_bounded must succeed"),
        "#<Opaque Vault>",
        "Host::call_fn on opaque Label constructor must preserve OpaqueTag"
    );
    let inside_view = host
        .call_fn(&peek_inside, sealed)
        .expect("defining module inspect must remain transparent for Host::call_fn sealed value");
    assert_eq!(inside_view, Data::string("Seal \"host-secret\""));
}

#[test]
fn wave13a1_high01_opaque_sealing_eq_ord_reflection_serialization_and_is_record() {
    // 1. `set-from` ordering oracle blocked, `is-record` returns false on sealed records,
    //    and exported `impl Eq` works cleanly while preserving sealed opaque encapsulation.
    let oracle_script = r#"
record Plain-Rec = { pin :: Int }

m = module do
    @pub { Vault, mk-rec }
    opaque record Vault = { pin :: Int }
    mk-rec = n -> Vault { pin = n }
end
use m.{ Vault }

m-eq = module do
    @pub { Eq-Vault, mk-rec }
    opaque record Eq-Vault = { pin :: Int }
    mk-rec = n -> Eq-Vault { pin = n }
    impl Eq for Eq-Vault do
        eq = a b -> a.pin == b.pin
    end
end
use m-eq.{ Eq-Vault, mk-rec as mk-eq-rec }

v-low = m.mk-rec 1
v-high = m.mk-rec 999999
plain-rec = Plain-Rec { pin = 1 }

;; Ordering oracle via `set-from` with union-widened elements: unsealed records
;; always sort strictly before sealed opaque records regardless of hidden field values.
p-zero :: Vault | Plain-Rec
p-zero = Plain-Rec { pin = 0 }
p-million :: Vault | Plain-Rec
p-million = Plain-Rec { pin = 1000000 }
s-low :: Vault | Plain-Rec
s-low = v-low
s-high :: Vault | Plain-Rec
s-high = v-high

set-low = set-to-list (set-from [p-zero, s-low, p-million])
set-high = set-to-list (set-from [p-zero, s-high, p-million])
ord-oracle-blocked =
    match (set-low, set-high) do
        | ([a0, a1, a2], [b0, b1, b2]) ->
            is-record a0 and is-record a1 and (not (is-record a2))
            and is-record b0 and is-record b1 and (not (is-record b2))
        | _ -> false
    end

;; `is-record` returns false for sealed opaque records and true for plain records.
is-rec-sealed-false = not (is-record v-low)
is-rec-plain-true = is-record plain-rec

;; Exported `impl Eq` on an opaque record enables controlled equality cleanly.
exported-eq-ok = (mk-eq-rec 7 == mk-eq-rec 7) and (mk-eq-rec 7 != mk-eq-rec 8)

(ord-oracle-blocked, is-rec-sealed-false, is-rec-plain-true, exported-eq-ok)
"#;
    assert_eq!(
        run_checked(oracle_script),
        Data::tuple(vec![Data::Boolean(true); 4])
    );

    // 1b. Sealed opaque record/ADT without exported `impl Eq` and `Vault | Plain-Rec`
    //     unions are statically rejected by `==` / `!=`.
    for (label, bad_src) in [
        (
            "sealed opaque record without impl Eq",
            r#"
m = module do
    @pub { Vault, mk-rec }
    opaque record Vault = { pin :: Int }
    mk-rec = n -> Vault { pin = n }
end
m.mk-rec 1 == m.mk-rec 1
"#,
        ),
        (
            "sealed opaque ADT without impl Eq",
            r#"
m = module do
    @pub { Secret-Tag, mk-tag }
    opaque type Secret-Tag = | Wrap String
    mk-tag = s -> Wrap s
end
m.mk-tag "a" == m.mk-tag "a"
"#,
        ),
        (
            "union widening Vault | Plain-Rec without impl Eq",
            r#"
record Plain-Rec = { pin :: Int }
m = module do
    @pub { Vault, mk-rec }
    opaque record Vault = { pin :: Int }
    mk-rec = n -> Vault { pin = n }
end
use m.{ Vault }
u1 :: Vault | Plain-Rec
u1 = m.mk-rec 1
u2 :: Vault | Plain-Rec
u2 = Plain-Rec { pin = 1 }
u1 != u2
"#,
        ),
    ] {
        let err = typecheck_with_prelude(Source::source(bad_src))
            .expect_err("sealed opaque without impl Eq must be rejected statically");
        let rendered = format!("{err}");
        assert!(
            rendered.contains("Eq"),
            "{label}: expected Eq error, got: {rendered}"
        );
    }

    // 1c. Runtime `Data` equality / `cmp_bounded_with_work` still enforces `OpaqueTag`
    //     scope isolation as defense-in-depth (verified both via `set-count` in KikkoScript
    //     and directly on returned `Data` values in Rust).
    let runtime_scope_script = r#"
record Plain-Rec = { pin :: Int }
make-vault-mod = () -> module do
    @pub { Gen-Vault, Gen-Tag, mk-rec, mk-tag }
    opaque record Gen-Vault = { pin :: Int }
    opaque type Gen-Tag = | Gen-Wrap String
    mk-rec = n -> Gen-Vault { pin = n }
    mk-tag = s -> Gen-Wrap s
end
m1 = make-vault-mod ()
m2 = make-vault-mod ()
(
    m1.mk-rec 1,
    m1.mk-rec 1,
    m2.mk-rec 1,
    Plain-Rec { pin = 1 },
    m1.mk-tag "s",
    m1.mk-tag "s",
    m2.mk-tag "s",
)
"#;
    let runtime_res = run_checked(runtime_scope_script);
    let Data::Tuple(vals) = runtime_res else {
        panic!("expected tuple from runtime_scope_script, got {:?}", runtime_res);
    };
    assert_eq!(vals.len(), 7);
    assert_eq!(vals[0], vals[1], "same generative opaque record scope must compare equal");
    assert_ne!(vals[0], vals[2], "distinct generative opaque record scopes must not compare equal");
    assert_ne!(vals[0], vals[3], "opaque record must not compare equal to plain record");
    assert_eq!(vals[4], vals[5], "same generative opaque ADT scope must compare equal");
    assert_ne!(vals[4], vals[6], "distinct generative opaque ADT scopes must not compare equal");

    // 2. Runtime `record-keys`, `record-has`, `record-to-map`, `record-merge`
    //    (both base and overlay) MUST fail closed at runtime on opaque records under `with_typecheck(false)`.
    for (label, expr) in [
        ("record-keys", "record-keys v"),
        ("record-has", "record-has \"pin\" v"),
        ("record-to-map", "record-to-map v"),
        ("record-merge-base", "rm (Extra { extra = 1 }) v"),
        ("record-merge-overlay", "rm v (Extra { extra = 1 })"),
    ] {
        let src = format!(
            r#"
record Extra = {{ extra :: Int }}
m = module do
    @pub {{ Vault, mk }}
    opaque record Vault = {{ pin :: Int }}
    mk = n -> Vault {{ pin = n }}
end
v = m.mk (7000 + 777)
{expr}
"#,
            expr = expr
        );
        let err = Host::new()
            .with_typecheck(false)
            .with_value("rm", Data::Builtin(kikkoscript::common::Builtin::RecordMerge))
            .eval_str(&src)
            .expect_err(&format!("{} must fail closed on opaque record", label));
        let msg = err.to_string();
        assert!(
            msg.contains("opaque"),
            "{} must fail with runtime opaque guard, got: {}",
            label,
            msg
        );
        assert!(
            !msg.contains("7777"),
            "{} error must never leak hidden field values: {}",
            label,
            msg
        );
    }

    // 3. `json-stringify` and `ii-stringify` MUST reject opaque labels at runtime even when
    //    their constructor names mimic `Json-Str` or `II-Str`.
    let mut ser_host = Host::new();
    let opaque_json_lbl = ser_host
        .eval_str(
            r#"
m = module do
    @pub { Trap, mk }
    opaque type Trap = | Json-Str String
    mk = s -> Json-Str s
end
m.mk ("leaked-" ~ "json-secret")
"#,
        )
        .expect("construct opaque Json-Str label");
    let json_opaque_err = ser_host
        .call_fn(
            &Data::Builtin(kikkoscript::common::Builtin::JsonStringify),
            opaque_json_lbl,
        )
        .expect_err("json-stringify must reject opaque label mimicking Json-Str");
    let json_err_msg = json_opaque_err.to_string();
    assert!(
        json_err_msg.contains("opaque"),
        "json-stringify must hit runtime opaque guard, got: {}",
        json_err_msg
    );
    assert!(
        !json_err_msg.contains("leaked-json-secret"),
        "json-stringify error must not leak payload: {}",
        json_err_msg
    );

    let opaque_ii_lbl = ser_host
        .eval_str(
            r#"
m = module do
    @pub { Trap, mk }
    opaque type Trap = | II-Str String
    mk = s -> II-Str s
end
m.mk ("leaked-" ~ "ii-secret")
"#,
        )
        .expect("construct opaque II-Str label");
    let ii_opaque_err = ser_host
        .call_fn(
            &Data::Builtin(kikkoscript::common::Builtin::IIStringify),
            opaque_ii_lbl,
        )
        .expect_err("ii-stringify must reject opaque label mimicking II-Str");
    let ii_err_msg = ii_opaque_err.to_string();
    assert!(
        ii_err_msg.contains("opaque"),
        "ii-stringify must hit runtime opaque guard, got: {}",
        ii_err_msg
    );
    assert!(
        !ii_err_msg.contains("leaked-ii-secret"),
        "ii-stringify error must not leak payload: {}",
        ii_err_msg
    );

    // 4. Replay comparison distinguishes opaque vs unsealed records and labels.
    #[derive(Effect)]
    #[effect(name = "Sink-Val")]
    struct SinkVal(Data);

    let record_src = r#"
effect Sink-Val
m = module do
    @pub { Vault, mk }
    opaque record Vault = { pin :: Int }
    mk = n -> Vault { pin = n }
end
Sink-Val (m.mk 123)
"#;
    let forge_replay_src = r#"
effect Sink-Val
record Plain = { pin :: Int }
Sink-Val (Plain { pin = 123 })
"#;
    let mut rec_host = Host::new()
        .with_typecheck(false)
        .on_effect_signal::<SinkVal, _>(|SinkVal(_), _| Ok(ResumeSignal::Value(Data::Integer(1))));
    let (_, trace) = rec_host
        .eval_str_recorded(record_src)
        .expect("record opaque Sink-Val");
    let replay_mismatch = Host::new()
        .with_typecheck(false)
        .replay_str(forge_replay_src, &trace);
    assert!(
        replay_mismatch.is_err(),
        "replaying an unsealed record against a recorded opaque record must fail"
    );
}

#[test]
fn wave13a1_high02_and_high03_secret_sinks_crypto_metering_and_trace_redaction() {
    use std::io::Read;
    use std::net::TcpListener;
    use std::time::{SystemTime, UNIX_EPOCH};

    // 1. `Host::with_posix_read_password_secret` and
    //    `Host::with_posix_read_password_secret_max_bytes` register ONLY
    //    `Read-Password-Secret`, leaving legacy plaintext `Read-Password` disabled.
    let mut secret_pw_host = Host::sandbox(200_000).with_posix_read_password_secret();
    let legacy_err = secret_pw_host
        .eval_str(
            r#"
use std.io.{ read-password }
read-password "Legacy: "
"#,
        )
        .expect_err("with_posix_read_password_secret must leave legacy Read-Password disabled");
    assert!(
        legacy_err.to_string().contains("Read-Password"),
        "expected unhandled Read-Password error, got: {}",
        legacy_err
    );
    // Verify `Read-Password-Secret` IS handled without blocking even when the
    // test runner attaches a PTY to stdin (oversized prompt fails closed before reading).
    let mut secret_pw_capped = Host::sandbox(200_000).with_posix_read_password_secret_max_bytes(64);
    let handled_err: Result<Option<kikkoscript::SecretBytes>, String> = secret_pw_capped
        .eval_str_as(
            r#"
use std.io.{ read-password-secret }
read-password-secret (str-repeat 70000 "p")
"#,
        )
        .expect("Read-Password-Secret handler must be registered and return typed Err");
    let err_text = handled_err.expect_err("oversized or non-TTY prompt must return Err");
    assert!(
        err_text.contains("Read-Password-Secret"),
        "expected Read-Password-Secret handler error, got: {}",
        err_text
    );
    if !std::io::IsTerminal::is_terminal(&std::io::stdin()) {
        let non_tty: Result<Option<kikkoscript::SecretBytes>, String> = secret_pw_host
            .eval_str_as(
                r#"
use std.io.{ read-password-secret }
read-password-secret "Token: "
"#,
            )
            .expect("non-TTY Read-Password-Secret must return typed Err");
        assert!(
            non_tty
                .expect_err("non-TTY stdin must fail closed")
                .contains("interactive terminal (TTY)")
        );
    }

    // 2. `std.crypto` `*-secret` keyed MAC and KDF builtins match plain outputs,
    //    preserve `Secret-Bytes` on derivation, and reject invalid parameters.
    let crypto_secret_script = r##"
use std.crypto.{
    hmac-sha256, hmac-sha256-secret,
    hmac-sha512, hmac-sha512-secret,
    blake2b-keyed, blake2b-keyed-secret,
    blake3-keyed, blake3-keyed-secret,
    blake3-derive-key, blake3-derive-key-secret,
    secret-from-bytes, secret-from-str, secret-expose,
}

k-raw = bytes-from-str "0123456789abcdef0123456789abcdef"
k-sec = secret-from-bytes k-raw
msg = bytes-from-str "wave-13a-1-message"

h256-ok = hmac-sha256-secret k-sec msg == hmac-sha256 k-raw msg
h512-ok = hmac-sha512-secret k-sec msg == hmac-sha512 k-raw msg
b2b-ok = blake2b-keyed-secret 32 k-sec msg == blake2b-keyed 32 k-raw msg
b2b-bad-len = is-err (blake2b-keyed-secret 0 k-sec msg)
b2b-bad-key = is-err (blake2b-keyed-secret 32 (secret-from-str (str-repeat 65 "k")) msg)
b3-ok = blake3-keyed-secret k-sec msg == blake3-keyed k-raw msg
b3-bad-key = is-err (blake3-keyed-secret (secret-from-str "short") msg)

dk-res = blake3-derive-key-secret "kikko 2026-12-29 wave13a1" k-sec
dk-ok = match dk-res do
    | Ok dk ->
        is-secret-bytes dk
        and inspect dk == "#<secret-bytes>"
        and secret-expose dk == blake3-derive-key "kikko 2026-12-29 wave13a1" k-raw
    | Err _ -> false
end
dk-empty-ctx-err = is-err (blake3-derive-key-secret "" k-sec)

(h256-ok, h512-ok, b2b-ok, b2b-bad-len, b2b-bad-key, b3-ok, b3-bad-key, dk-ok, dk-empty-ctx-err)
"##;
    assert_eq!(
        run_checked(crypto_secret_script),
        Data::tuple(vec![Data::Boolean(true); 9])
    );

    // 3. `sha256-bytes` / `sha256-hex` step-budget symmetry (no double-division by 64):
    //    hashing 64 KiB takes ~1024 steps, exceeding a 400-step budget cleanly.
    let sha256_budget_err = Host::sandbox(400)
        .eval_str(
            r#"
buf = bytes-from-str (str-repeat 16384 "abcd")
sha256-hex buf
"#,
        )
        .expect_err("64 KiB sha256-hex must exhaust 400-step budget without double-division");
    assert!(
        sha256_budget_err.to_string().contains("Budget")
            || sha256_budget_err.to_string().contains("step budget"),
        "expected step budget error, got: {}",
        sha256_budget_err
    );

    // 4. `Dir-Write-Data` (`dir-write-secret`, `dir-write-secret-opts`) + automatic `EffectTrace` redaction.
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir_root = std::env::temp_dir().join(format!(
        "kk_w13a1_secret_sinks_{}_{}",
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&dir_root).unwrap();

    let dir_script = r#"
use std.os.{
    dir-cap, dir-lstat, dir-read-bytes,
    default-secret-write-opts, dir-write-secret, dir-write-secret-opts,
}
w = unwrap (dir-cap "w")
sec = secret-from-str "top-secret-key-material-98765"
ok-sync = is-ok (dir-write-secret w "sync.key" sec)
st-sync = unwrap (dir-lstat w "sync.key")
ok-opts = is-ok (dir-write-secret-opts (Write-Opts { ..default-secret-write-opts, mode = Some 0o400, sync = false }) w "ro.key" sec)
st-opts = unwrap (dir-lstat w "ro.key")
bad-group = is-err (dir-write-secret-opts (Write-Opts { mode = Some 0o640, sync = true }) w "bad1.key" sec)
bad-world = is-err (dir-write-secret-opts (Write-Opts { mode = Some 0o644, sync = true }) w "bad2.key" sec)
bad-raw = is-err (Dir-Write-Bytes (Dir-Write-Req { dir = w, path = "bad3.key", data = Write-Secret sec, mode = Some 0o644 }))
raw-bytes = unwrap (dir-read-bytes w "sync.key")
(ok-sync, st-sync.mode == 0o600, ok-opts, st-opts.mode == 0o400, bad-group, bad-world, bad-raw, raw-bytes == bytes-from-str "top-secret-key-material-98765")
"#;
    let mut dir_host = Host::sandbox(500_000).with_rw_dir("w", &dir_root);
    let (dir_val, dir_trace) = dir_host
        .eval_str_recorded(dir_script)
        .expect("dir-write-secret script must succeed");
    assert_eq!(dir_val, Data::tuple(vec![Data::Boolean(true); 8]));
    assert!(
        dir_trace
            .events
            .iter()
            .any(|e| (e.name == "Dir-Write-Bytes-Sync" || e.name == "Dir-Write-Bytes") && e.redacted),
        "Dir-Write-Bytes[-Sync] with Write-Secret must be marked redacted in EffectTrace"
    );
    let dir_trace_dbg = format!("{:?}", dir_trace.events);
    assert!(
        !dir_trace_dbg.contains("top-secret-key-material-98765"),
        "EffectTrace must never retain secret bytes written via Write-Secret"
    );
    let _ = std::fs::remove_dir_all(&dir_root);

    // 5. `Proc-Stdin` (`Stdin-Secret`) + automatic `EffectTrace` redaction.
    if let Some(cat_bin) = ["/bin/cat", "/usr/bin/cat"]
        .into_iter()
        .find(|p| std::path::Path::new(p).is_file())
        .map(String::from)
        .or_else(|| kikkoscript::host::os_which("cat"))
    {
        let proc_script = r#"
use std.os.{ exec-proc, default-proc }
sec = secret-from-str "super-secret-stdin-payload"
res = unwrap (exec-proc (Proc-Req { ..default-proc, argv = [cat-bin], stdin = Stdin-Secret sec }))
res.exit-code == 0 and res.stdout == bytes-from-str "super-secret-stdin-payload"
"#;
        let mut proc_host = Host::sandbox(500_000)
            .with_exec_allowlist([cat_bin.as_str()])
            .with_value("cat-bin", cat_bin);
        let (proc_val, proc_trace) = proc_host
            .eval_str_recorded(proc_script)
            .expect("exec-proc with Stdin-Secret must succeed");
        assert_eq!(proc_val, Data::Boolean(true));
        assert!(
            proc_trace
                .events
                .iter()
                .any(|e| e.name == "Exec-Proc" && e.redacted),
            "Exec-Proc with Stdin-Secret must be redacted in EffectTrace"
        );
        let proc_trace_dbg = format!("{:?}", proc_trace.events);
        assert!(
            !proc_trace_dbg.contains("super-secret-stdin-payload"),
            "EffectTrace must never retain secret stdin payload"
        );
    }

    // 6. `Tcp-Write-Data` (`tcp-write-secret`) + automatic `EffectTrace` redaction.
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback listener");
    let port = listener.local_addr().unwrap().port();
    let server = std::thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept tcp-write-secret client");
        let mut buf = Vec::new();
        let _ = sock.read_to_end(&mut buf);
        buf
    });
    let tcp_script = format!(
        r#"
use std.net.{{ tcp-open, tcp-write-secret, tcp-close }}
conn = unwrap (tcp-open "127.0.0.1" {port})
defer do tcp-close conn end
sec = secret-from-str "tcp-secret-auth-token-42"
n = unwrap (tcp-write-secret conn sec)
n == 24
"#,
        port = port
    );
    let mut tcp_host = Host::sandbox(500_000).with_tcp_allowlist(["127.0.0.1"]);
    let (tcp_val, tcp_trace) = tcp_host
        .eval_str_recorded(&tcp_script)
        .expect("tcp-write-secret script must succeed");
    assert_eq!(tcp_val, Data::Boolean(true));
    let received = server.join().expect("server thread must join");
    assert_eq!(received, b"tcp-secret-auth-token-42");
    assert!(
        tcp_trace
            .events
            .iter()
            .any(|e| e.name == "Tcp-Write" && e.redacted),
        "Tcp-Write with Tcp-Secret must be redacted in EffectTrace"
    );
    let tcp_trace_dbg = format!("{:?}", tcp_trace.events);
    assert!(
        !tcp_trace_dbg.contains("tcp-secret-auth-token-42"),
        "EffectTrace must never retain secret bytes written via Tcp-Secret"
    );
}

#[test]
fn ii_stringify_rejects_opaque_ii_str_inside_inst_and_uuid_tags_without_oracle() {
    use kikkoscript::common::OpaqueTag;

    let opaque_inst_valid = Data::label(
        "II-Tag",
        Data::tuple(vec![
            Data::string("inst"),
            Data::label_opaque(
                "II-Str",
                Data::string("2026-12-29T12:34:56Z"),
                OpaqueTag::new("Sealed-Ts", 1),
            ),
        ]),
    );
    let opaque_inst_invalid = Data::label(
        "II-Tag",
        Data::tuple(vec![
            Data::string("inst"),
            Data::label_opaque(
                "II-Str",
                Data::string("not-a-valid-timestamp"),
                OpaqueTag::new("Sealed-Ts", 1),
            ),
        ]),
    );

    let err_inst_valid = Host::new()
        .with_value("v", opaque_inst_valid)
        .eval_str("ii-stringify v")
        .expect_err("opaque II-Str inside II-Tag inst with valid timestamp must be rejected")
        .to_string();
    let err_inst_invalid = Host::new()
        .with_value("v", opaque_inst_invalid)
        .eval_str("ii-stringify v")
        .expect_err("opaque II-Str inside II-Tag inst with invalid timestamp must be rejected")
        .to_string();
    assert_eq!(
        err_inst_valid, err_inst_invalid,
        "II-Tag inst must produce identical errors for valid and invalid opaque II-Str"
    );
    assert!(
        !err_inst_valid.contains("2026-12-29") && !err_inst_valid.contains("not-a-valid"),
        "error message must never leak opaque payload: {}",
        err_inst_valid
    );

    let opaque_uuid_valid = Data::label(
        "II-Tag",
        Data::tuple(vec![
            Data::string("uuid"),
            Data::label_opaque(
                "II-Str",
                Data::string("550e8400-e29b-41d4-a716-446655440000"),
                OpaqueTag::new("Sealed-Uuid", 2),
            ),
        ]),
    );
    let opaque_uuid_invalid = Data::label(
        "II-Tag",
        Data::tuple(vec![
            Data::string("uuid"),
            Data::label_opaque(
                "II-Str",
                Data::string("not-a-valid-uuid"),
                OpaqueTag::new("Sealed-Uuid", 2),
            ),
        ]),
    );

    let err_uuid_valid = Host::new()
        .with_value("v", opaque_uuid_valid)
        .eval_str("ii-stringify v")
        .expect_err("opaque II-Str inside II-Tag uuid with valid UUID must be rejected")
        .to_string();
    let err_uuid_invalid = Host::new()
        .with_value("v", opaque_uuid_invalid)
        .eval_str("ii-stringify v")
        .expect_err("opaque II-Str inside II-Tag uuid with invalid UUID must be rejected")
        .to_string();
    assert_eq!(
        err_uuid_valid, err_uuid_invalid,
        "II-Tag uuid must produce identical errors for valid and invalid opaque II-Str"
    );
    assert!(
        !err_uuid_valid.contains("550e8400") && !err_uuid_valid.contains("not-a-valid"),
        "error message must never leak opaque payload: {}",
        err_uuid_valid
    );
}
