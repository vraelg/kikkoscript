use std::{io::IsTerminal, sync::OnceLock};

static COLOR_ENABLED_CACHE: OnceLock<bool> = OnceLock::new();
static STDOUT_COLOR_ENABLED_CACHE: OnceLock<bool> = OnceLock::new();

fn detect_color_enabled() -> bool {
    if !cfg!(feature = "color") {
        return false;
    }
    if std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty()) {
        return false;
    }
    if std::env::var("CLICOLOR").ok().as_deref() == Some("0") {
        return false;
    }
    if std::env::var("CLICOLOR_FORCE")
        .ok()
        .is_some_and(|v| !v.is_empty() && v != "0")
    {
        return true;
    }
    if std::env::var("TERM").ok().as_deref() == Some("dumb") {
        return false;
    }
    std::io::stderr().is_terminal() || std::io::stdout().is_terminal()
}

/// Returns `true` when ANSI color styling should be emitted to stderr/stdout.
/// Respects the additive `color` Cargo feature (enabled by default), the
/// standard `NO_COLOR` environment variable (<https://no-color.org/>),
/// `CLICOLOR=0`, `TERM=dumb`, and TTY detection (overridable via
/// `CLICOLOR_FORCE=1`). Result is cached once per process.
pub fn color_enabled() -> bool {
    *COLOR_ENABLED_CACHE.get_or_init(detect_color_enabled)
}

fn detect_stdout_color_enabled() -> bool {
    if !color_enabled() {
        return false;
    }
    std::io::stdout().is_terminal()
        || std::env::var("CLICOLOR_FORCE")
            .ok()
            .is_some_and(|v| !v.is_empty() && v != "0")
}

/// Returns `true` when ANSI color styling should be emitted to stdout (such as
/// `kk repl` output and `kk doc` terminal previews). Respects `NO_COLOR`,
/// `CLICOLOR=0`, `TERM=dumb`, the `color` feature, and requires stdout to be a
/// terminal unless overridden via `CLICOLOR_FORCE=1`. Result is cached once per
/// process.
pub fn stdout_color_enabled() -> bool {
    *STDOUT_COLOR_ENABLED_CACHE.get_or_init(detect_stdout_color_enabled)
}

/// Wraps `text` with an ANSI SGR sequence (`\x1b[<code>m...\x1b[0m`) when
/// color output is active; returns `text` verbatim otherwise.
pub fn style(code: &str, text: &str) -> String {
    if color_enabled() && !text.is_empty() {
        format!("\x1b[{}m{}\x1b[0m", code, text)
    } else {
        text.to_string()
    }
}

pub fn green(text: &str) -> String {
    style("32", text)
}

pub fn green_bold(text: &str) -> String {
    style("1;32", text)
}

pub fn yellow_bold(text: &str) -> String {
    style("1;33", text)
}

pub fn yellow_underline_bold(text: &str) -> String {
    style("1;4;33", text)
}

pub fn red(text: &str) -> String {
    style("31", text)
}

pub fn red_bold(text: &str) -> String {
    style("1;31", text)
}

pub fn red_underline_bold(text: &str) -> String {
    style("1;4;31", text)
}

pub fn cyan(text: &str) -> String {
    style("36", text)
}

pub fn cyan_bold(text: &str) -> String {
    style("1;36", text)
}

pub fn cyan_underline_bold(text: &str) -> String {
    style("1;4;36", text)
}

pub fn magenta_bold(text: &str) -> String {
    style("1;35", text)
}

pub fn magenta_underline_bold(text: &str) -> String {
    style("1;4;35", text)
}

pub fn dimmed(text: &str) -> String {
    style("2", text)
}

pub enum Kind {
    Success,
    Warn,
    Fatal,
}

pub struct Status(pub Kind, pub &'static str);

impl Status {
    pub fn warn() -> Status {
        Status(Kind::Warn, "Warning")
    }
    pub fn fatal() -> Status {
        Status(Kind::Fatal, "Fatal")
    }

    fn tag(&self) -> String {
        match self.0 {
            Kind::Success => green_bold(self.1),
            Kind::Warn => yellow_bold(self.1),
            Kind::Fatal => red_bold(self.1),
        }
    }

    fn multiline(&self, lines: Vec<&str>) {
        eprint!("\n{} ", self.tag());
        for line in lines {
            eprintln!("{}", line);
        }
        eprintln!()
    }

    pub fn log(&self, message: &str) {
        let lines = message.lines().collect::<Vec<&str>>();

        if lines.len() > 1 {
            self.multiline(lines);
        } else {
            let pad = 12usize.saturating_sub(self.1.len());
            eprintln!("{}{} {}", " ".repeat(pad), self.tag(), message);
        }
    }
}
