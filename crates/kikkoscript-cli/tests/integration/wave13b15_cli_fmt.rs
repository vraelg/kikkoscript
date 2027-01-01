//! CLI integration tests for Wave 13B.1.5 `kk fmt` configuration via `Umibudo.toml` `[fmt]`.

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "kk_wave13b15_fmt_{}_{}_{}",
        label,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn kk() -> Command {
    Command::new(env!("CARGO_BIN_EXE_kk"))
}

#[test]
fn cli_kk_fmt_reads_manifest_multi_recite_name_option() {
    let dir = temp_dir("recite");
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        dir.join("Umibudo.toml"),
        "[package]\nname = \"fmt-recite-demo\"\nversion = \"0.1.0\"\n\n[fmt]\nmulti-recite-name = true\n",
    )
    .unwrap();

    let main_kk = src_dir.join("main.kk");
    let omitted = "\
tier-port :: multi
    | :http
    | :dev -> 8080
    | :prod -> 443
";
    let recited = "\
tier-port :: multi
tier-port | :http
    | :dev -> 8080
tier-port | :prod -> 443
";
    fs::write(&main_kk, omitted).unwrap();

    // `kk fmt --check` must fail when file uses omitted-name layout under `multi-recite-name = true`.
    let check_before = kk()
        .args(["fmt", "--check"])
        .arg(&main_kk)
        .output()
        .expect("run kk fmt --check before");
    assert!(
        !check_before.status.success(),
        "expected kk fmt --check to fail on omitted-name layout when multi-recite-name = true"
    );

    // `kk fmt` rewrites the file into recited-name layout.
    let fmt_write = kk()
        .arg("fmt")
        .arg(&dir)
        .output()
        .expect("run kk fmt write");
    assert!(
        fmt_write.status.success(),
        "kk fmt failed: {}",
        String::from_utf8_lossy(&fmt_write.stderr)
    );
    assert_eq!(fs::read_to_string(&main_kk).unwrap(), recited);

    // `kk fmt --check` now passes cleanly.
    let check_after = kk()
        .args(["fmt", "--check"])
        .arg(&dir)
        .output()
        .expect("run kk fmt --check after");
    assert!(
        check_after.status.success(),
        "kk fmt --check failed after write: {}",
        String::from_utf8_lossy(&check_after.stderr)
    );

    // Switching back to `multi-recite-name = false` converts recited back to omitted-name.
    fs::write(
        dir.join("Umibudo.toml"),
        "[package]\nname = \"fmt-recite-demo\"\nversion = \"0.1.0\"\n\n[fmt]\nmulti-recite-name = false\n",
    )
    .unwrap();
    let check_false_before = kk()
        .args(["fmt", "--check"])
        .arg(&main_kk)
        .output()
        .expect("run kk fmt --check under false");
    assert!(!check_false_before.status.success());

    let fmt_back = kk()
        .arg("fmt")
        .arg(&main_kk)
        .output()
        .expect("run kk fmt back to omitted");
    assert!(fmt_back.status.success());
    assert_eq!(fs::read_to_string(&main_kk).unwrap(), omitted);

    let _ = fs::remove_dir_all(&dir);
}
