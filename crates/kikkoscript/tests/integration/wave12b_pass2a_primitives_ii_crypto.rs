//! Wave 12B Pass 2A integration tests covering:
//! - `KK-P2-04`: `hmac-sha256` (RFC 4231), constant-time `bytes-ct-eq`, and
//!   streaming `std.os.dir-sha256-hex`
//! - `KK-P1-08`: RFC 4648 `base64-encode` / `base64-decode`, capability
//!   attenuation (`dir-open-sub`, `dir-downgrade-ro`), extended `Fs-Stat`
//!   (`nlink`, `dev`, `ino`, `mtime-ms`), `dir-readlink`, `dir-stat`,
//!   `dir-walk`, and `std.io.read-password`
//! - `KK-P2-01`: `std.ii.{ from-json, to-json, try-stringify, try-stringify-pretty }`
//!   and `.ii` `"""..."""` heredoc raw control-byte rejection

#[cfg(unix)]
use std::fs;
use std::io::Cursor;

use kikkoscript::{Host, HostError};

#[cfg(unix)]
use crate::test_helpers::unique_temp_dir;

#[test]
fn base64_encode_decode_rfc4648_sri_strictness_and_budgets() {
    let src = r#"
;; RFC 4648 Section 10 test vectors
v0 = base64-encode (bytes-from-str "") == ""
v1 = base64-encode (bytes-from-str "f") == "Zg=="
v2 = base64-encode (bytes-from-str "fo") == "Zm8="
v3 = base64-encode (bytes-from-str "foo") == "Zm9v"
v4 = base64-encode (bytes-from-str "foob") == "Zm9vYg=="
v5 = base64-encode (bytes-from-str "fooba") == "Zm9vYmE="
v6 = base64-encode (bytes-from-str "foobar") == "Zm9vYmFy"

dec-ok = s expected -> match base64-decode s do
    | Ok b -> bytes-ct-eq b (bytes-from-str expected)
    | Err _ -> false
end

d0 = dec-ok "" ""
d1 = dec-ok "Zg==" "f"
d2 = dec-ok "Zm8=" "fo"
d3 = dec-ok "Zm9v" "foo"
d4 = dec-ok "Zm9vYg==" "foob"
d5 = dec-ok "Zm9vYmE=" "fooba"
d6 = dec-ok "Zm9vYmFy" "foobar"

;; Full 0..=255 binary round-trip
all-bytes = bytes-from-list (range 0 256)
bin-rt = match base64-decode (base64-encode all-bytes) do
    | Ok decoded -> bytes-ct-eq decoded all-bytes
    | Err _ -> false
end

;; Nix SRI sha256-<base64> digest validation pattern
digest = sha256-bytes (bytes-from-str "nix-nar-payload")
sri-b64 = base64-encode digest
sri-ok = str-byte-len sri-b64 == 44 and str-ends-with "=" sri-b64 and match base64-decode sri-b64 do
    | Ok raw -> bytes-ct-eq raw digest
    | Err _ -> false
end

;; Strict RFC 4648 rejections: bad length, bad chars, mid-string pad, non-canonical trailing bits
bad-cases = [
    "A",
    "AB",
    "ABC",
    "Zm9vY",
    "Zm-v",
    "Zm_v",
    "Zm 9",
    "Zm9\n",
    "Zg==Zg==",
    "Zm8=Zg==",
    "A===",
    "====",
    "=AAA",
    "A=AA",
    "AB==",
    "Zh==",
    "Zm9=",
]
all-rejected = all (s -> is-err (base64-decode s)) bad-cases

[v0 and v1 and v2 and v3 and v4 and v5 and v6, d0 and d1 and d2 and d3 and d4 and d5 and d6, bin-rt, sri-ok, all-rejected]
"#;
    let res: Vec<bool> = Host::new()
        .eval_str_as(src)
        .expect("base64 RFC 4648 and strictness checks must succeed");
    assert_eq!(res, vec![true, true, true, true, true]);

    // Memory budget pre-charging rejects oversized encode and decode before allocation.
    let encode_oom = Host::new()
        .with_memory_budget(4096)
        .eval_str(r#"base64-encode (bytes-from-str (str-repeat 2000 "a"))"#);
    assert!(
        matches!(encode_oom, Err(HostError::Runtime(_))),
        "oversized base64-encode must trip memory budget: {:?}",
        encode_oom
    );

    let decode_oom = Host::new()
        .with_memory_budget(8192)
        .eval_str(r#"base64-decode (str-repeat 1500 "AAAA")"#);
    assert!(
        matches!(decode_oom, Err(HostError::Runtime(_))),
        "oversized base64-decode must trip memory budget: {:?}",
        decode_oom
    );
}

#[test]
fn crypto_bytes_ct_eq_and_hmac_sha256_rfc4231() {
    let src = r#"
;; bytes-ct-eq edge cases + curried partial application
eq-hello = bytes-ct-eq (bytes-from-str "hello")
c1 = eq-hello (bytes-from-str "hello")
c2 = not (eq-hello (bytes-from-str "hellp"))
c3 = not (eq-hello (bytes-from-str "jello"))
c4 = not (eq-hello (bytes-from-str "hell"))
c5 = bytes-ct-eq (bytes-empty ()) (bytes-empty ())
c6 = not (bytes-ct-eq (bytes-empty ()) (bytes-from-list [0]))

;; RFC 4231 HMAC-SHA256 test vectors
repeat-byte = b n -> bytes-from-list (map (_ -> b) (range 0 n))

tc1 = bytes-to-hex (hmac-sha256 (repeat-byte 11 20) (bytes-from-str "Hi There"))
    == "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
tc2 = (bytes-from-str "what do ya want for nothing?" |> hmac-sha256 (bytes-from-str "Jefe") |> bytes-to-hex)
    == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
tc3 = bytes-to-hex (hmac-sha256 (repeat-byte 170 20) (repeat-byte 221 50))
    == "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
tc4 = bytes-to-hex (hmac-sha256 (bytes-from-list (range 1 26)) (repeat-byte 205 50))
    == "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
tc6 = bytes-to-hex (hmac-sha256 (repeat-byte 170 131) (bytes-from-str "Test Using Larger Than Block-Size Key - Hash Key First"))
    == "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
tc7 = bytes-to-hex (hmac-sha256 (repeat-byte 170 131) (bytes-from-str "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."))
    == "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"

;; Verify MAC using constant-time equality
mac1 = hmac-sha256 (bytes-from-str "k") (bytes-from-str "m")
mac2 = hmac-sha256 (bytes-from-str "k") (bytes-from-str "m")
mac3 = hmac-sha256 (bytes-from-str "k") (bytes-from-str "n")
ct-mac = bytes-ct-eq mac1 mac2 and not (bytes-ct-eq mac1 mac3)

(c1 and c2 and c3 and c4 and c5 and c6, tc1 and tc2 and tc3 and tc4 and tc6 and tc7, ct-mac)
"#;
    let res: (bool, bool, bool) = Host::new()
        .eval_str_as(src)
        .expect("bytes-ct-eq and hmac-sha256 must pass RFC 4231");
    assert_eq!(res, (true, true, true));

    // Tight step budget halts large HMAC computation cleanly.
    let step_err = Host::new()
        .with_step_budget(50)
        .eval_str(r#"hmac-sha256 (bytes-from-str "k") (bytes-from-str (str-repeat 20000 "x"))"#);
    assert!(
        matches!(step_err, Err(HostError::Runtime(_))),
        "step budget must trigger on large hmac-sha256: {:?}",
        step_err
    );
}

#[cfg(unix)]
#[test]
fn dir_cap_attenuation_extended_stat_readlink_walk_and_streaming_sha256() {
    use std::os::unix::fs::symlink;

    let root = unique_temp_dir("pass2a_dir_ops");
    let outside = unique_temp_dir("pass2a_dir_outside");
    fs::create_dir_all(root.join("stage/nested")).unwrap();
    fs::write(root.join("stage/hello.txt"), b"hello-kikko").unwrap();
    fs::write(root.join("stage/nested/item.txt"), b"nested-val").unwrap();
    fs::hard_link(root.join("stage/hello.txt"), root.join("stage/hello-hl.txt")).unwrap();
    fs::write(outside.join("secret.txt"), b"outside-secret").unwrap();
    symlink(outside.join("secret.txt"), root.join("escape.txt")).unwrap();
    symlink(&outside, root.join("escape_dir")).unwrap();

    // Create a 150 KiB binary file exceeding the 2 KiB capability read limit.
    let large_payload: Vec<u8> = (0..150_000usize).map(|i| (i.wrapping_mul(31) & 0xff) as u8).collect();
    fs::write(root.join("large.bin"), &large_payload).unwrap();
    let expected_large_sha = kikkoscript::common::sha256::Sha256::digest_hex(&large_payload);

    let src = r#"
use std.os.{
    dir-cap, dir-open-sub, dir-downgrade-ro, dir-path,
    dir-read-file, dir-read-bytes, dir-write-file,
    dir-lstat, dir-stat, dir-symlink, dir-readlink,
    dir-walk, dir-sha256-hex,
}

root-cap = ok-unwrap (dir-cap "work")

;; 1. Extended Fs-Stat fields (nlink, dev, ino, mtime-ms) via dir-lstat
st-ok = match (dir-lstat root-cap "stage/hello.txt", dir-lstat root-cap "stage/hello-hl.txt") do
    | (Ok s1, Ok s2) ->
        s1.kind == Fs-File
            and s1.nlink == 2
            and s2.nlink == 2
            and s1.dev == s2.dev
            and s1.ino == s2.ino
            and s1.ino != 0
            and s1.mtime-ms > 0
    | _ -> false
end

;; 2. dir-symlink + dir-readlink + jailed symlink-following dir-stat
sym-ok = is-ok (dir-symlink root-cap "stage/hello.txt" "local-link.txt")
readlink-ok = match dir-readlink root-cap "local-link.txt" do
    | Ok target -> target == "stage/hello.txt"
    | Err _ -> false
end
readlink-nonlink-err = is-err (dir-readlink root-cap "stage/hello.txt")

lstat-is-sym = match dir-lstat root-cap "local-link.txt" do
    | Ok s -> s.kind == Fs-Symlink
    | Err _ -> false
end
stat-follows-in-jail = match dir-stat root-cap "local-link.txt" do
    | Ok s -> s.kind == Fs-File and s.size == 11
    | Err _ -> false
end
stat-blocks-escapes =
    is-err (dir-stat root-cap "escape.txt")
        and is-err (dir-stat root-cap "escape_dir/secret.txt")
        and is-err (dir-stat root-cap "../pass2a_dir_outside/secret.txt")
        and is-err (dir-stat root-cap "/etc/hosts")

;; 3. Capability attenuation: dir-open-sub + dir-downgrade-ro
sub-cap = ok-unwrap (dir-open-sub root-cap "stage")
open-sub-blocks =
    is-err (dir-open-sub root-cap "")
        and is-err (dir-open-sub root-cap ".")
        and is-err (dir-open-sub root-cap "..")
        and is-err (dir-open-sub root-cap "stage/hello.txt")
        and is-err (dir-open-sub root-cap "escape_dir")

sub-rw-ok =
    is-ok (dir-write-file sub-cap "written.txt" "ok")
        and match dir-read-file sub-cap "written.txt" do
            | Ok s -> s == "ok"
            | Err _ -> false
        end
        and is-err (dir-read-file sub-cap "../large.bin")

ro-cap = ok-unwrap (dir-downgrade-ro sub-cap)
ro-ok =
    is-err (dir-write-file ro-cap "blocked.txt" "nope")
        and match dir-read-file ro-cap "hello.txt" do
            | Ok s -> s == "hello-kikko"
            | Err _ -> false
        end
        and is-ok (dir-downgrade-ro ro-cap)
        and match dir-open-sub ro-cap "nested" do
            | Ok nested-ro ->
                is-err (dir-write-file nested-ro "blocked2.txt" "nope")
                    and match dir-read-file nested-ro "item.txt" do
                        | Ok s -> s == "nested-val"
                        | Err _ -> false
                    end
            | Err _ -> false
        end

;; 4. dir-walk relative to start dir and root, sorted, never following dir symlinks
walk-sub-ok = match dir-walk root-cap "stage" do
    | Ok entries -> entries == ["hello-hl.txt", "hello.txt", "nested", "nested/item.txt", "written.txt"]
    | Err _ -> false
end
walk-root-ok = match dir-walk root-cap "" do
    | Ok entries ->
        any (p -> p == "stage/nested/item.txt") entries
            and any (p -> p == "escape_dir") entries
            and not (any (p -> str-contains "secret.txt" p) entries)
    | Err _ -> false
end

;; 5. Streaming dir-sha256-hex works above cap.max_read_bytes (2 KiB) and rejects symlinks
read-capped = is-err (dir-read-bytes root-cap "large.bin")
sha-hex = match dir-sha256-hex root-cap "large.bin" do
    | Ok h -> h
    | Err e -> e
end
sha-rejects-sym = is-err (dir-sha256-hex root-cap "local-link.txt") and is-err (dir-sha256-hex root-cap "stage")

(
    [
        st-ok,
        sym-ok and readlink-ok and readlink-nonlink-err,
        lstat-is-sym and stat-follows-in-jail and stat-blocks-escapes,
        open-sub-blocks and sub-rw-ok and ro-ok,
        walk-sub-ok and walk-root-ok,
        read-capped and sha-rejects-sym,
    ],
    sha-hex,
)
"#;

    let (checks, sha_hex): (Vec<bool>, String) = Host::new()
        .with_strict_effects(true)
        .with_rw_dir_max_bytes("work", &root, 2048, 2048)
        .eval_str_as(src)
        .expect("dir-cap pass 2a operations must typecheck and run under strict effects");

    assert_eq!(checks.len(), 6);
    assert!(checks[0], "extended Fs-Stat check failed");
    assert!(checks[1], "dir-symlink / dir-readlink check failed");
    assert!(checks[2], "dir-stat jailed symlink-following check failed");
    assert!(checks[3], "dir-open-sub / dir-downgrade-ro check failed");
    assert!(checks[4], "dir-walk check failed");
    assert!(checks[5], "dir-sha256-hex cap/symlink guard check failed");
    assert_eq!(sha_hex, expected_large_sha);

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&outside);
}

#[cfg(unix)]
#[test]
fn dir_stat_iterative_in_jail_symlink_resolution_blocks_bounce_oracles_and_cycles() {
    use std::os::unix::fs::symlink;

    let root = unique_temp_dir("pass2a_dir_stat_sym");
    let outside = unique_temp_dir("pass2a_dir_stat_outside");
    let canonical_root = fs::canonicalize(&root).unwrap();
    let jail_basename = canonical_root
        .file_name()
        .expect("temp jail dir must have basename")
        .to_string_lossy()
        .into_owned();

    fs::create_dir_all(root.join("stage/nested")).unwrap();
    fs::write(root.join("stage/hello.txt"), b"hello-kikko").unwrap();
    fs::write(outside.join("secret.txt"), b"outside-secret").unwrap();

    // 1. Valid in-jail relative symlinks (1-hop, 2-hop chain, in-jail `..`, intermediate dir).
    symlink("stage/hello.txt", root.join("rel_one.txt")).unwrap();
    symlink("rel_one.txt", root.join("rel_two.txt")).unwrap();
    symlink("../hello.txt", root.join("stage/nested/up_link.txt")).unwrap();
    symlink("stage", root.join("stage_link")).unwrap();
    symlink("stage/hello.txt/", root.join("file_slash.txt")).unwrap();

    // 2. Escape-and-return symlinks (absolute target into jail, relative `../<jail>/...` from root and subdir).
    symlink(
        canonical_root.join("stage/hello.txt"),
        root.join("abs_bounce.txt"),
    )
    .unwrap();
    symlink(
        format!("../{}/stage/hello.txt", jail_basename),
        root.join("rel_bounce.txt"),
    )
    .unwrap();
    symlink(
        format!("../../{}/stage/hello.txt", jail_basename),
        root.join("stage/sub_bounce.txt"),
    )
    .unwrap();
    symlink(
        format!("../{}/stage", jail_basename),
        root.join("dir_bounce"),
    )
    .unwrap();

    // 3. Out-of-jail existence oracle pairs (missing vs existing, relative vs absolute).
    symlink(
        "../../../nonexistent_kikko_oracle_target",
        root.join("oracle_rel_missing"),
    )
    .unwrap();
    symlink("../../../etc/passwd", root.join("oracle_rel_existing")).unwrap();
    symlink(
        "/nonexistent_kikko_oracle_target",
        root.join("oracle_abs_missing"),
    )
    .unwrap();
    symlink(outside.join("secret.txt"), root.join("oracle_abs_existing")).unwrap();

    // 4. Symlink cycles (2-node cycle and self-loop).
    symlink("cyc_b", root.join("cyc_a")).unwrap();
    symlink("cyc_a", root.join("cyc_b")).unwrap();
    symlink("self_loop", root.join("self_loop")).unwrap();

    let src = r#"
use std.os.{ dir-cap, dir-stat }

cap = ok-unwrap (dir-cap "work")
base = ok-unwrap (dir-stat cap "stage/hello.txt")

same-target = p -> match dir-stat cap p do
    | Ok s -> s.kind == Fs-File and s.size == 11 and s.ino == base.ino and s.dev == base.dev
    | Err _ -> false
end

err-msg = p -> match dir-stat cap p do
    | Ok _ -> "UNEXPECTED_OK"
    | Err m -> m
end

root-ok = match (dir-stat cap "", dir-stat cap ".") do
    | (Ok s1, Ok s2) -> s1.kind == Fs-Dir and s2.kind == Fs-Dir and s1.ino == s2.ino
    | _ -> false
end

in-jail-ok =
    same-target "rel_one.txt"
        and same-target "rel_two.txt"
        and same-target "stage/nested/up_link.txt"
        and same-target "stage_link/hello.txt"

slash-rejected = is-err (dir-stat cap "file_slash.txt") and is-err (dir-stat cap "rel_one.txt/child")

(
    [root-ok, in-jail-ok, slash-rejected],
    [
        err-msg "abs_bounce.txt",
        err-msg "rel_bounce.txt",
        err-msg "stage/sub_bounce.txt",
        err-msg "dir_bounce/hello.txt",
        err-msg "oracle_rel_missing",
        err-msg "oracle_rel_existing",
        err-msg "oracle_abs_missing",
        err-msg "oracle_abs_existing",
    ],
    (err-msg "cyc_a", err-msg "self_loop"),
)
"#;

    let (checks, escape_msgs, (cyc_msg, self_msg)): (Vec<bool>, Vec<String>, (String, String)) =
        Host::new()
            .with_strict_effects(true)
            .with_ro_dir("work", &root)
            .eval_str_as(src)
            .expect("dir-stat iterative symlink hardening script must execute");

    assert_eq!(checks, vec![true, true, true]);
    assert_eq!(escape_msgs.len(), 8);
    let expected_escape = "Access denied: path escapes sandbox root";
    for (idx, msg) in escape_msgs.iter().enumerate() {
        assert_eq!(
            msg, expected_escape,
            "escape/oracle case {} must return uniform jail-escape error, got: {}",
            idx, msg
        );
    }
    assert!(
        cyc_msg.contains("too many symlink levels"),
        "2-node cycle must fail at symlink hop cap, got: {}",
        cyc_msg
    );
    assert!(
        self_msg.contains("too many symlink levels"),
        "self-loop must fail at symlink hop cap, got: {}",
        self_msg
    );

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&outside);
}

#[test]
fn std_io_read_password_custom_buffer_and_non_tty_behavior() {
    // 1. Custom `Host::with_read_password` handler (works under `with_strict_effects(true)`).
    let src = r#"
use std.io.{ read-password }
(
    read-password "Vault passphrase: ",
    read-password "EOF prompt: ",
    read-password "Fail prompt: ",
)
"#;
    let res: (Result<Option<String>, String>, Result<Option<String>, String>, Result<Option<String>, String>) =
        Host::new()
            .with_strict_effects(true)
            .with_read_password(|prompt| match prompt {
                "Vault passphrase: " => Ok(Some(String::from("correct-horse"))),
                "EOF prompt: " => Ok(None),
                other => Err(format!("rejected prompt: {}", other)),
            })
            .eval_str_as(src)
            .expect("custom with_read_password must succeed");
    assert_eq!(
        res,
        (
            Ok(Some(String::from("correct-horse"))),
            Ok(None),
            Err(String::from("rejected prompt: Fail prompt: ")),
        )
    );

    // 2. `Host::with_stdin` stays strictly scoped to the provided `BufRead` and
    //    never implicitly wires OS TTY `Read-Password`, while explicit
    //    `with_read_password` stays intact across subsequent `with_stdin`.
    let mut scoped_cur = Cursor::new(b"plain-line\n".to_vec());
    let sandbox_pw_err = Host::sandbox(100_000)
        .with_stdin(&mut scoped_cur)
        .eval_str(r#"std.io.read-password "pw: ""#)
        .expect_err("Host::with_stdin must not implicitly register OS Read-Password");
    assert!(
        matches!(sandbox_pw_err, HostError::Runtime(_)),
        "expected unhandled effect error from sandbox with_stdin, got: {:?}",
        sandbox_pw_err
    );
    let mut scoped_cur_strict = Cursor::new(b"plain-line\n".to_vec());
    let strict_pw_err = Host::new()
        .with_strict_effects(true)
        .with_stdin(&mut scoped_cur_strict)
        .eval_str(r#"std.io.read-password "pw: ""#)
        .expect_err("strict Host::with_stdin must reject unhandled Read-Password");
    assert!(
        matches!(strict_pw_err, HostError::Syntax(_))
            && strict_pw_err.to_string().contains("Read-Password"),
        "expected static effect error from strict with_stdin, got: {:?}",
        strict_pw_err
    );

    let mut stdin_cur = Cursor::new(b"plain-line\n".to_vec());
    let combined: (Option<String>, Result<Option<String>, String>) = Host::new()
        .with_strict_effects(true)
        .with_read_password(|_| Ok(Some(String::from("custom-pw"))))
        .with_stdin(&mut stdin_cur)
        .eval_str_as(
            r#"
use std.io.{ read-line, read-password }
(read-line (), read-password "pw: ")
"#,
        )
        .expect("custom read-password must survive subsequent with_stdin");
    assert_eq!(
        combined,
        (Some(String::from("plain-line")), Ok(Some(String::from("custom-pw"))))
    );

    // 3. Pure `std.io.with-io-buffer` handles `read-password` with zero host caps.
    let buf_res: ((Result<Option<String>, String>, Result<Option<String>, String>), String, String) =
        Host::new()
            .with_strict_effects(true)
            .eval_str_as(
                r#"
use std.io.{ read-password, with-io-buffer }
with-io-buffer ["secret-pass"] (-> (read-password "Pass 1: ", read-password "Pass 2: "))
"#,
            )
            .expect("pure with-io-buffer must handle read-password");
    assert_eq!(
        buf_res,
        (
            (Ok(Some(String::from("secret-pass"))), Ok(None)),
            String::new(),
            String::from("Pass 1: Pass 2: "),
        )
    );

    // 4. Standalone `Read-Password` auto-loads `std.io` via `prelude.rs::tokens_std_needs`.
    let autoloaded: Result<Option<String>, String> = Host::new()
        .eval_str_as(
            r#"
do
    on-effect k do
        | Read-Password p -> k.resume (Ok (Some ("got:" ~ p)))
    end
    Read-Password "p: "
end
"#,
        )
        .expect("Read-Password effect must auto-load std.io");
    assert_eq!(autoloaded, Ok(Some(String::from("got:p: "))));

    // 5. POSIX handler fails closed when stdin is not attached to a TTY.
    if !std::io::IsTerminal::is_terminal(&std::io::stdin()) {
        let non_tty: Result<Option<String>, String> = Host::new()
            .with_strict_effects(true)
            .with_posix_read_password()
            .eval_str_as(r#"std.io.read-password "Pass: ""#)
            .expect("non-TTY Read-Password returns typed Err without aborting");
        let err_msg = non_tty.expect_err("non-TTY stdin must fail closed");
        assert!(
            err_msg.contains("interactive terminal (TTY)"),
            "unexpected non-TTY error: {}",
            err_msg
        );
    }
}

#[test]
fn std_ii_json_bridge_try_stringify_and_heredoc_control_rejection() {
    // 1. Transitive `std.ii -> std.json` loading (without referencing `std.json` directly)
    //    and lossless round-trip of JSON values through `from-json` / `to-json`.
    let bridge_src = r##"
use std.ii.{ from-json, to-json, parse, try-stringify, try-stringify-pretty }

j = Json-Obj {
    "null" Json-Null,
    "flag" Json-Bool true,
    "off" Json-Bool false,
    "count" Json-Int 42,
    "ratio" Json-Num 1.5,
    "text" Json-Str "kikko\n\"ok\"",
    "arr" Json-Arr [Json-Int 1, Json-Null, Json-Obj { "nested" Json-Str "v" }],
}

ii-val = from-json j
rt-ok = match to-json ii-val do
    | Ok j2 -> j2 == j
    | Err _ -> false
end

;; Round-trip `from-json` -> `try-stringify` -> `parse` -> `to-json`
str-rt-ok = match try-stringify ii-val do
    | Ok s -> match parse s do
        | Ok parsed -> match to-json parsed do
            | Ok j3 -> j3 == j
            | Err _ -> false
        end
        | Err _ -> false
    end
    | Err _ -> false
end

pretty-ok = match try-stringify-pretty ii-val do
    | Ok s -> str-contains "\n" s
    | Err _ -> false
end

;; Non-JSON II variants and invalid floats/map keys return descriptive Err
nan-ii = ok-unwrap (parse "#float \"NaN\"")
pos-inf-ii = ok-unwrap (parse "#float \"inf\"")
neg-inf-ii = ok-unwrap (parse "#float \"-inf\"")
bad-to-json = [
    II-Unit,
    II-Rat (rat 1 3),
    II-Keyword :db/host,
    II-Set #{ II-Int 1 },
    II-Record ("Host", { "name" II-Str "box" }),
    II-Some (II-Int 7),
    II-Tag ("custom", II-Str "x"),
    II-Map { (II-Keyword :k) (II-Int 1) },
    II-Map { (II-Int 1) (II-Str "v") },
    nan-ii,
    pos-inf-ii,
    neg-inf-ii,
]
all-to-json-err = all (v -> is-err (to-json v)) bad-to-json

;; try-stringify / try-stringify-pretty return Err cleanly on bad identifiers/tags
bad-ii-values = [
    II-Record ("bad name", {}),
    II-Record ("Valid", { "bad field" II-Int 1 }),
    II-Tag ("123bad", II-Unit),
    II-Tag ("rat", II-Str "1/2"),
    II-Tag ("float", II-Str "1.0"),
    II-Tag ("inst", II-Str "not-a-timestamp"),
    II-Tag ("uuid", II-Str "not-a-uuid"),
]
all-try-stringify-err = all (v -> is-err (try-stringify v) and is-err (try-stringify-pretty v)) bad-ii-values

[rt-ok, str-rt-ok, pretty-ok, all-to-json-err, all-try-stringify-err]
"##;
    let res: Vec<bool> = Host::new()
        .eval_str_as(bridge_src)
        .expect("std.ii JSON bridge and try-stringify must succeed");
    assert_eq!(res, vec![true, true, true, true, true]);

    // 2. Full `std.json.parse-exact-strict` -> `std.ii.from-json` -> `to-json` -> `std.json.stringify`
    let nix_lock_src = r#"
use std.json.{ parse-exact-strict, stringify }
use std.ii.{ from-json, to-json }

raw = "{\"nodes\":{\"nixpkgs\":{\"locked\":{\"rev\":\"abc123\",\"narHash\":\"sha256-AAAA\"}},\"root\":{\"inputs\":{\"nixpkgs\":\"nixpkgs\"}}},\"version\":7}"
match parse-exact-strict raw do
    | Ok j -> match to-json (from-json j) do
        | Ok j2 -> j2 == j and str-contains "\"version\":7" (stringify j2)
        | Err _ -> false
    end
    | Err _ -> false
end
"#;
    let lock_ok: bool = Host::new()
        .eval_str_as(nix_lock_src)
        .expect("flake.lock JSON -> II -> JSON pipeline must succeed");
    assert!(lock_ok);

    // 3. `ii-try-stringify` still aborts fatally on memory budget exhaustion.
    let mem_err = Host::new()
        .with_memory_budget(4096)
        .eval_str(r#"std.ii.try-stringify (II-Str (str-repeat 3000 "a"))"#);
    assert!(
        matches!(mem_err, Err(HostError::Runtime(_))),
        "memory limit must stay fatal in try-stringify: {:?}",
        mem_err
    );

    // 4. `.ii` `"""..."""` heredocs reject raw NUL and < 0x20 control bytes via std.ii.parse.
    let heredoc_err: Result<String, String> = Host::new()
        .eval_str_as(
            r#"
match std.ii.parse ("\"\"\"\nhello" ~ (unwrap (str-from-codepoints [0])) ~ "world\n\"\"\"") do
    | Ok _ -> Ok "unexpected"
    | Err msg -> Err msg
end
"#,
        )
        .expect("heredoc NUL parse must return Err cleanly");
    let msg = heredoc_err.expect_err("raw NUL in heredoc must be rejected");
    assert!(
        msg.contains("Unescaped control character"),
        "unexpected heredoc error: {}",
        msg
    );
}

#[test]
fn ii_try_stringify_bills_failing_traversal_steps_and_truncates_huge_invalid_names() {
    // 1. Repeated `try-stringify` / `try-stringify-pretty` over a large valid prefix
    //    followed by a failing tag must debit full traversal steps and exhaust a
    //    tight step budget instead of bypassing it quadratically.
    for fn_name in ["try-stringify", "try-stringify-pretty"] {
        let src = format!(
            r#"
use std.ii.{{ {fn_name} }}
big = II-List [
    II-Str (str-repeat 4000 "a"),
    II-Str (str-repeat 4000 "b"),
    II-Tag ("123bad", II-Unit),
]
go = n -> match n do
    | 0 -> 0
    | _ -> do
        _ = {fn_name} big
        go (n - 1)
    end
end
go 200
"#
        );
        let err = Host::new()
            .with_step_budget(10_000)
            .eval_str(&src)
            .expect_err("failing ii-try-stringify loop must exhaust step budget");
        let rendered = err.to_string();
        assert!(
            matches!(err, HostError::Runtime(_)) && rendered.contains("budget"),
            "expected step budget error for {}, got: {}",
            fn_name,
            rendered
        );
    }

    // 2. Huge invalid tag, record, and field names are truncated to <= 128-byte
    //    previews in error messages (preventing unbilled multi-MB error strings)
    //    and pre-charged against step budget before identifier validation.
    let preview_src = r#"
use std.ii.{ try-stringify }
huge-bad-tag = str-repeat 4000 "a" ~ " "
huge-bad-rec = "Bad" ~ str-repeat 4000 "x" ~ " "
huge-bad-field = "bad" ~ str-repeat 4000 "y" ~ " "

tag-msg = match try-stringify (II-Tag (huge-bad-tag, II-Unit)) do
    | Err m -> m
    | Ok _ -> ""
end
rec-msg = match try-stringify (II-Record (huge-bad-rec, {})) do
    | Err m -> m
    | Ok _ -> ""
end
field-msg = match try-stringify (II-Record ("OkRec", { huge-bad-field (II-Int 1) })) do
    | Err m -> m
    | Ok _ -> ""
end
(tag-msg, rec-msg, field-msg)
"#;
    let (tag_msg, rec_msg, field_msg): (String, String, String) = Host::new()
        .eval_str_as(preview_src)
        .expect("try-stringify huge invalid names must return truncated Err");
    for (label, m) in [
        ("tag", &tag_msg),
        ("record", &rec_msg),
        ("field", &field_msg),
    ] {
        assert!(
            m.len() <= 200 && m.contains("..."),
            "{} error message must be truncated to bounded preview, got len={} msg={}",
            label,
            m.len(),
            m
        );
    }

    // Rust `ii::try_stringify` also bounds invalid tag/record/field/keyword previews.
    let huge = format!("{} ", "a".repeat(10_000));
    let rust_tag_err = kikkoscript::ii::try_stringify(&kikkoscript::ii::IIValue::Tag(
        huge.clone(),
        Box::new(kikkoscript::ii::IIValue::Unit),
    ))
    .expect_err("huge invalid IIValue::Tag must fail");
    assert!(
        rust_tag_err.to_string().len() <= 200 && rust_tag_err.to_string().contains("..."),
        "Rust try_stringify tag error was not truncated: {}",
        rust_tag_err
    );
    let rust_rec_err = kikkoscript::ii::try_stringify(&kikkoscript::ii::IIValue::Record {
        name: format!("Bad{}", huge),
        fields: Default::default(),
    })
    .expect_err("huge invalid IIValue::Record must fail");
    assert!(
        rust_rec_err.to_string().len() <= 200 && rust_rec_err.to_string().contains("..."),
        "Rust try_stringify record error was not truncated: {}",
        rust_rec_err
    );

    // Pre-validation step charging rejects huge invalid tag names before scanning under tight budget.
    let huge_budget_err = Host::new()
        .with_step_budget(500)
        .eval_str(
            r#"
bad = str-repeat 40000 "a" ~ " "
std.ii.try-stringify (II-Tag (bad, II-Unit))
"#,
        )
        .expect_err("huge invalid tag must exhaust tight step budget");
    assert!(
        matches!(huge_budget_err, HostError::Runtime(_)),
        "expected step budget error, got: {:?}",
        huge_budget_err
    );
}
