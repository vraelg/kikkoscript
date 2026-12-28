use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::sync::atomic::{AtomicU64, Ordering};

use crate::{data::Data, inject::Inject};

/// Reserved [`EffectId`] for serious/fatal conditions raised by `raise` or
/// recoverable VM errors (`Zero-Div`, `Missing-Field`, `Match-Fail`).
pub const CONDITION_EFFECT_ID: EffectId = EffectId(1);

/// Reserved [`EffectId`] for advisory warnings raised by `warn`. Unhandled
/// warnings resume automatically with `()` at the top level.
pub const WARNING_EFFECT_ID: EffectId = EffectId(2);

/// Reserved [`EffectId`] for the standard library's `std.par` `Par-Map` effect,
/// distinguishing it from any user-declared `effect Par-Map`.
pub const PAR_MAP_EFFECT_ID: EffectId = EffectId(3);

/// Reserved [`EffectId`]s for authenticated `std.os` and `std.net` built-in
/// effects (only minted by [`Source::is_builtin_std`](crate::source::Source::is_builtin_std)).
pub const EXEC_PROC_EFFECT_ID: EffectId = EffectId(4);
pub const EXEC_SHELL_EFFECT_ID: EffectId = EffectId(5);
pub const EXEC_EFFECT_ID: EffectId = EffectId(6);
pub const READ_FILE_EFFECT_ID: EffectId = EffectId(7);
pub const READ_BYTES_EFFECT_ID: EffectId = EffectId(8);
pub const FS_LSTAT_EFFECT_ID: EffectId = EffectId(9);
pub const CSPRNG_BYTES_EFFECT_ID: EffectId = EffectId(10);
pub const OS_UID_EFFECT_ID: EffectId = EffectId(11);
pub const OS_UMASK_EFFECT_ID: EffectId = EffectId(12);
pub const FS_MKTEMP_DIR_EFFECT_ID: EffectId = EffectId(13);
pub const DIR_READ_FILE_EFFECT_ID: EffectId = EffectId(14);
pub const DIR_READ_BYTES_EFFECT_ID: EffectId = EffectId(15);
pub const DIR_WRITE_BYTES_EFFECT_ID: EffectId = EffectId(16);
pub const DIR_LSTAT_EFFECT_ID: EffectId = EffectId(17);
pub const DIR_LIST_EFFECT_ID: EffectId = EffectId(18);
pub const DIR_MKDIR_EFFECT_ID: EffectId = EffectId(19);
pub const DIR_CHMOD_EFFECT_ID: EffectId = EffectId(20);
pub const DIR_REMOVE_EFFECT_ID: EffectId = EffectId(21);
pub const TCP_OPEN_EFFECT_ID: EffectId = EffectId(22);
pub const TCP_WRITE_EFFECT_ID: EffectId = EffectId(23);
pub const TCP_TRY_READ_EFFECT_ID: EffectId = EffectId(24);
pub const TCP_CLOSE_EFFECT_ID: EffectId = EffectId(25);
pub const OS_ARGS_EFFECT_ID: EffectId = EffectId(26);
pub const CLOCK_SLEEP_EFFECT_ID: EffectId = EffectId(27);
pub const OS_PID_EFFECT_ID: EffectId = EffectId(28);
pub const OS_CWD_EFFECT_ID: EffectId = EffectId(29);
pub const OS_WHICH_EFFECT_ID: EffectId = EffectId(30);
pub const EXEC_INTERACTIVE_EFFECT_ID: EffectId = EffectId(31);
pub const DIR_PATH_QUERY_EFFECT_ID: EffectId = EffectId(32);
pub const DIR_MKDIR_ALL_EFFECT_ID: EffectId = EffectId(33);
pub const DIR_REMOVE_ALL_EFFECT_ID: EffectId = EffectId(34);
pub const DIR_SYMLINK_EFFECT_ID: EffectId = EffectId(35);
pub const DIR_READLINK_EFFECT_ID: EffectId = EffectId(36);
pub const DIR_RENAME_EFFECT_ID: EffectId = EffectId(37);
pub const WRITE_ERR_EFFECT_ID: EffectId = EffectId(38);
pub const FLUSH_EFFECT_ID: EffectId = EffectId(39);
pub const READ_LINE_EFFECT_ID: EffectId = EffectId(40);
pub const READ_STDIN_EFFECT_ID: EffectId = EffectId(41);
pub const READ_STDIN_BYTES_EFFECT_ID: EffectId = EffectId(42);
pub const IS_TTY_EFFECT_ID: EffectId = EffectId(43);
pub const EXIT_EFFECT_ID: EffectId = EffectId(44);
pub const TERM_ENTER_RAW_EFFECT_ID: EffectId = EffectId(45);
pub const TERM_EXIT_RAW_EFFECT_ID: EffectId = EffectId(46);
pub const TERM_ENTER_ALT_EFFECT_ID: EffectId = EffectId(47);
pub const TERM_EXIT_ALT_EFFECT_ID: EffectId = EffectId(48);
pub const TERM_HIDE_CURSOR_EFFECT_ID: EffectId = EffectId(49);
pub const TERM_SHOW_CURSOR_EFFECT_ID: EffectId = EffectId(50);
pub const TERM_SIZE_EFFECT_ID: EffectId = EffectId(51);
pub const TERM_WRITE_EFFECT_ID: EffectId = EffectId(52);
pub const TERM_READ_EVENT_EFFECT_ID: EffectId = EffectId(53);
pub const READ_ENV_EFFECT_ID: EffectId = EffectId(54);
pub const CLOCK_NOW_EFFECT_ID: EffectId = EffectId(55);
pub const CLOCK_MONOTONIC_EFFECT_ID: EffectId = EffectId(56);
pub const DIR_LOOKUP_EFFECT_ID: EffectId = EffectId(57);
pub const DIR_CAPS_EFFECT_ID: EffectId = EffectId(58);
pub const DIR_WRITE_BYTES_SYNC_EFFECT_ID: EffectId = EffectId(59);
pub const DIR_OPEN_SUB_EFFECT_ID: EffectId = EffectId(60);
pub const DIR_DOWNGRADE_RO_EFFECT_ID: EffectId = EffectId(61);
pub const DIR_STAT_EFFECT_ID: EffectId = EffectId(62);
/// Reserved slot (`63`) for `.kkb` v2 compatibility; `std.os.dir-walk`
/// delegates to `Dir-Walk-Entries` (`68`).
pub const DIR_WALK_EFFECT_ID: EffectId = EffectId(63);
pub const READ_PASSWORD_EFFECT_ID: EffectId = EffectId(64);
pub const DIR_SHA256_HEX_EFFECT_ID: EffectId = EffectId(65);
pub const EXEC_PROC_BATCH_EFFECT_ID: EffectId = EffectId(66);
pub const DIR_REMOVE_TEMP_EFFECT_ID: EffectId = EffectId(67);
pub const DIR_WALK_ENTRIES_EFFECT_ID: EffectId = EffectId(68);
pub const READ_ALL_ENV_EFFECT_ID: EffectId = EffectId(69);
pub const DIR_SHA256_BYTES_EFFECT_ID: EffectId = EffectId(70);
pub const EXEC_PROC_BATCH_OPTS_EFFECT_ID: EffectId = EffectId(71);
pub const READ_PASSWORD_SECRET_EFFECT_ID: EffectId = EffectId(72);

/// Maps a built-in `std.*` effect declaration name to its reserved [`EffectId`].
/// Callers must only apply this to declarations originating from an authenticated
/// [`Source::is_builtin_std`](crate::source::Source::is_builtin_std) source.
pub fn builtin_std_effect_id(name: &str) -> Option<EffectId> {
    Some(match name {
        "Par-Map" => PAR_MAP_EFFECT_ID,
        "Exec-Proc" => EXEC_PROC_EFFECT_ID,
        "Exec-Shell" => EXEC_SHELL_EFFECT_ID,
        "Exec" => EXEC_EFFECT_ID,
        "Read-File" => READ_FILE_EFFECT_ID,
        "Read-Bytes" => READ_BYTES_EFFECT_ID,
        "Fs-Lstat" => FS_LSTAT_EFFECT_ID,
        "Csprng-Bytes" => CSPRNG_BYTES_EFFECT_ID,
        "Os-Uid" => OS_UID_EFFECT_ID,
        "Os-Umask" => OS_UMASK_EFFECT_ID,
        "Fs-Mktemp-Dir" => FS_MKTEMP_DIR_EFFECT_ID,
        "Dir-Read-File" => DIR_READ_FILE_EFFECT_ID,
        "Dir-Read-Bytes" => DIR_READ_BYTES_EFFECT_ID,
        "Dir-Write-Bytes" => DIR_WRITE_BYTES_EFFECT_ID,
        "Dir-Lstat" => DIR_LSTAT_EFFECT_ID,
        "Dir-List" => DIR_LIST_EFFECT_ID,
        "Dir-Mkdir" => DIR_MKDIR_EFFECT_ID,
        "Dir-Chmod" => DIR_CHMOD_EFFECT_ID,
        "Dir-Remove" => DIR_REMOVE_EFFECT_ID,
        "Tcp-Open" => TCP_OPEN_EFFECT_ID,
        "Tcp-Write" => TCP_WRITE_EFFECT_ID,
        "Tcp-Try-Read" => TCP_TRY_READ_EFFECT_ID,
        "Tcp-Close" => TCP_CLOSE_EFFECT_ID,
        "Os-Args" => OS_ARGS_EFFECT_ID,
        "Clock-Sleep" => CLOCK_SLEEP_EFFECT_ID,
        "Os-Pid" => OS_PID_EFFECT_ID,
        "Os-Cwd" => OS_CWD_EFFECT_ID,
        "Os-Which" => OS_WHICH_EFFECT_ID,
        "Exec-Interactive" => EXEC_INTERACTIVE_EFFECT_ID,
        "Dir-Path-Query" => DIR_PATH_QUERY_EFFECT_ID,
        "Dir-Mkdir-All" => DIR_MKDIR_ALL_EFFECT_ID,
        "Dir-Remove-All" => DIR_REMOVE_ALL_EFFECT_ID,
        "Dir-Symlink" => DIR_SYMLINK_EFFECT_ID,
        "Dir-Readlink" => DIR_READLINK_EFFECT_ID,
        "Dir-Rename" => DIR_RENAME_EFFECT_ID,
        "Write-Err" => WRITE_ERR_EFFECT_ID,
        "Flush" => FLUSH_EFFECT_ID,
        "Read-Line" => READ_LINE_EFFECT_ID,
        "Read-Stdin" => READ_STDIN_EFFECT_ID,
        "Read-Stdin-Bytes" => READ_STDIN_BYTES_EFFECT_ID,
        "Is-Tty" => IS_TTY_EFFECT_ID,
        "Exit" => EXIT_EFFECT_ID,
        "Term-Enter-Raw" => TERM_ENTER_RAW_EFFECT_ID,
        "Term-Exit-Raw" => TERM_EXIT_RAW_EFFECT_ID,
        "Term-Enter-Alt" => TERM_ENTER_ALT_EFFECT_ID,
        "Term-Exit-Alt" => TERM_EXIT_ALT_EFFECT_ID,
        "Term-Hide-Cursor" => TERM_HIDE_CURSOR_EFFECT_ID,
        "Term-Show-Cursor" => TERM_SHOW_CURSOR_EFFECT_ID,
        "Term-Size" => TERM_SIZE_EFFECT_ID,
        "Term-Write" => TERM_WRITE_EFFECT_ID,
        "Term-Read-Event" => TERM_READ_EVENT_EFFECT_ID,
        "Read-Env" => READ_ENV_EFFECT_ID,
        "Clock-Now" => CLOCK_NOW_EFFECT_ID,
        "Clock-Monotonic" => CLOCK_MONOTONIC_EFFECT_ID,
        "Dir-Lookup" => DIR_LOOKUP_EFFECT_ID,
        "Dir-Caps" => DIR_CAPS_EFFECT_ID,
        "Dir-Write-Bytes-Sync" => DIR_WRITE_BYTES_SYNC_EFFECT_ID,
        "Dir-Open-Sub" => DIR_OPEN_SUB_EFFECT_ID,
        "Dir-Downgrade-Ro" => DIR_DOWNGRADE_RO_EFFECT_ID,
        "Dir-Stat" => DIR_STAT_EFFECT_ID,
        // Reserved slot (63) for `.kkb` v2 compatibility; `std.os.dir-walk`
        // delegates to `Dir-Walk-Entries` (68).
        "Dir-Walk" => DIR_WALK_EFFECT_ID,
        "Read-Password" => READ_PASSWORD_EFFECT_ID,
        "Dir-Sha256-Hex" => DIR_SHA256_HEX_EFFECT_ID,
        "Exec-Proc-Batch" => EXEC_PROC_BATCH_EFFECT_ID,
        "Dir-Remove-Temp" => DIR_REMOVE_TEMP_EFFECT_ID,
        "Dir-Walk-Entries" => DIR_WALK_ENTRIES_EFFECT_ID,
        "Read-All-Env" | "Read-Environ" => READ_ALL_ENV_EFFECT_ID,
        "Dir-Sha256-Bytes" => DIR_SHA256_BYTES_EFFECT_ID,
        "Exec-Proc-Batch-Opts" => EXEC_PROC_BATCH_OPTS_EFFECT_ID,
        "Read-Password-Secret" => READ_PASSWORD_SECRET_EFFECT_ID,
        _ => return None,
    })
}

static NEXT_EFFECT_ID: AtomicU64 = AtomicU64::new(100);

/// Generative nominal identity allocated whenever an `effect Name` declaration
/// executes at runtime.
///
/// Two unrelated `effect Read` declarations in different modules (or different
/// instantiations of a parameterized module) receive distinct `EffectId`s and
/// never collide when matched by an in-language `handle` block.
///
/// Reserved built-in IDs (`< 100`) are constructed strictly via the named
/// constants in this module; external callers cannot forge reserved capability
/// IDs through raw integer construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectId(u64);

impl EffectId {
    /// Allocates a globally unique monotonic [`EffectId`].
    pub fn fresh() -> EffectId {
        EffectId(NEXT_EFFECT_ID.fetch_add(1, Ordering::Relaxed))
    }

    /// Returns the raw numeric discriminant of this [`EffectId`].
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// Constructs a user-range [`EffectId`] (`>= 100`), returning `None` if
    /// `raw` falls inside the reserved built-in range (`< 100`).
    #[inline]
    pub const fn from_user_raw(raw: u64) -> Option<EffectId> {
        if raw >= 100 {
            Some(EffectId(raw))
        } else {
            None
        }
    }

    /// Internal constructor used strictly by bytecode decoding after reserved-ID
    /// authentication against [`builtin_std_effect_id`].
    #[inline]
    pub(crate) const fn from_raw_unchecked(raw: u64) -> EffectId {
        EffectId(raw)
    }

    /// Returns `true` if this id belongs to the built-in Condition / Warning
    /// protocol.
    #[inline]
    pub const fn is_condition(self) -> bool {
        self.0 == CONDITION_EFFECT_ID.0 || self.0 == WARNING_EFFECT_ID.0
    }
}

/// Marker trait implemented by `#[derive(Effect)]` associating a Rust effect
/// struct with its KikkoScript effect name.
pub trait EffectType: Inject {
    const NAME: &'static str;
}

/// An algebraic effect or Lisp-style condition raised by a suspended [`Fiber`]
/// to an enclosing `handle` block or its host scheduler.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    id: EffectId,
    name: String,
    unmatched_data: Option<Data>,
    /// Active restart names discovered while bubbling outward through live
    /// `restart` scopes (ordered innermost-first).
    restarts: Vec<String>,
}

impl Effect {
    pub fn new(id: EffectId, name: impl Into<String>, data: Data) -> Self {
        Effect {
            id,
            name: name.into(),
            unmatched_data: Some(data),
            restarts: Vec::new(),
        }
    }

    /// Constructs a serious condition (`CONDITION_EFFECT_ID`) that becomes a
    /// runtime `Trace` error if unhandled at top level.
    pub fn condition(data: Data) -> Self {
        Effect::new(CONDITION_EFFECT_ID, "Condition", data)
    }

    /// Constructs a non-fatal advisory warning (`WARNING_EFFECT_ID`) that
    /// auto-resumes with `()` if unhandled at top level.
    pub fn warning(data: Data) -> Self {
        Effect::new(WARNING_EFFECT_ID, "Warning", data)
    }

    pub fn id(&self) -> EffectId {
        self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn is_condition(&self) -> bool {
        self.id.is_condition()
    }

    /// Returns `true` strictly for serious conditions (`CONDITION_EFFECT_ID`),
    /// excluding advisory warnings (`WARNING_EFFECT_ID`).
    pub fn is_serious_condition(&self) -> bool {
        self.id == CONDITION_EFFECT_ID
    }

    pub fn is_warning(&self) -> bool {
        self.id == WARNING_EFFECT_ID
    }

    pub fn data(&self) -> Option<&Data> {
        self.unmatched_data.as_ref()
    }

    /// Active restart names currently available on the live stack (innermost
    /// first).
    pub fn restarts(&self) -> &[String] {
        &self.restarts
    }

    /// Returns `true` if a live `restart` scope on the suspended stack offers
    /// a recovery arm named `name` (omitting the leading `:`).
    pub fn has_restart(&self, name: &str) -> bool {
        self.restarts.iter().any(|r| r == name)
    }

    /// If this effect is a `Condition` or `Warning` carrying a canonical
    /// `(:ns/tag, payload)` 2-tuple (the shape produced by `raise :ns/tag ...`,
    /// `warn :ns/tag ...`, and `ResumeSignal::raise_condition`), returns
    /// `(tag, payload)` with `tag` omitting the leading `:`. Returns `None`
    /// for non-condition effects, bare keywords without a payload tuple, or
    /// untagged condition values.
    pub fn condition_tag_and_payload(&self) -> Option<(&str, &Data)> {
        if !self.is_condition() {
            return None;
        }
        match self.data()? {
            Data::Tuple(elems) if elems.len() == 2 => {
                if let Data::Keyword(tag) = &elems[0] {
                    Some((tag.as_str(), &elems[1]))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Returns the condition/warning keyword tag (without leading `:`) for
    /// either a canonical `(:ns/tag, payload)` 2-tuple or a bare `:ns/tag`
    /// keyword.
    pub fn condition_tag(&self) -> Option<&str> {
        if !self.is_condition() {
            return None;
        }
        match self.data()? {
            Data::Tuple(elems) if elems.len() == 2 => match &elems[0] {
                Data::Keyword(tag) => Some(tag.as_str()),
                _ => None,
            },
            Data::Keyword(tag) => Some(tag.as_str()),
            _ => None,
        }
    }

    /// Matches a condition or warning tagged with `expected_tag` (omitting the
    /// leading `:`) and deserializes its payload via [`Inject`] (treating bare
    /// `:ns/tag` keywords as `Data::Unit`), leaving the effect's underlying
    /// payload untouched if the tag does not match or deserialization fails.
    pub fn condition_payload_as<T: Inject>(&self, expected_tag: &str) -> Option<T> {
        if !self.is_condition() {
            return None;
        }
        match self.data()? {
            Data::Tuple(elems) if elems.len() == 2 => {
                if let Data::Keyword(tag) = &elems[0] {
                    if tag.as_str() == expected_tag {
                        T::deserialize(elems[1].clone())
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Data::Keyword(tag) if tag.as_str() == expected_tag => T::deserialize(Data::Unit),
            _ => None,
        }
    }

    /// Appends outer restart names while preserving innermost-first priority.
    pub fn add_restarts(&mut self, names: &[String]) {
        for name in names {
            if !self.restarts.iter().any(|existing| existing == name) {
                self.restarts.push(name.clone());
            }
        }
    }

    /// Consumes this effect and returns its payload `Data` (or `Data::Unit` if
    /// already consumed).
    pub fn into_data(mut self) -> Data {
        self.unmatched_data.take().unwrap_or(Data::Unit)
    }

    /// Attempts to match and deserialize this effect into a typed Rust struct
    /// implementing [`EffectType`] (typically via `#[derive(Effect)]`).
    /// Leaves the underlying payload intact if deserialization fails so
    /// downstream handlers can still inspect the effect.
    pub fn matches<T: EffectType>(&mut self) -> Option<T> {
        if self.name != T::NAME {
            return None;
        }
        let data = self.unmatched_data.as_ref()?.clone();
        match T::deserialize(data) {
            Some(typed) => {
                self.unmatched_data = None;
                Some(typed)
            }
            None => None,
        }
    }

    /// Like [`Effect::matches`], additionally requiring that the raised effect
    /// carries the exact authenticated built-in [`EffectId`] `expected_id`.
    /// Prevents user-declared effects with colliding names from triggering
    /// privileged standard-library host capabilities.
    pub fn matches_builtin<T: EffectType>(&mut self, expected_id: EffectId) -> Option<T> {
        if self.id != expected_id || self.name != T::NAME {
            return None;
        }
        self.matches::<T>()
    }

    /// Matches this effect by name without deserializing its payload.
    pub fn matches_raw(&mut self, name: &str) -> Option<Data> {
        if self.name == name {
            self.unmatched_data.take()
        } else {
            None
        }
    }

    /// Formats a human-readable diagnostic message when this effect or
    /// condition reaches the top level unhandled.
    pub fn format_unhandled(&self) -> String {
        if self.is_condition() {
            let mut msg = match self.data() {
                Some(val @ Data::Tuple(elems)) if elems.len() == 2 => {
                    if let Data::Keyword(tag) = &elems[0] {
                        let inner = &elems[1];
                        match inner {
                            Data::Record(fields) => {
                                if let Some(Data::String(m)) = fields.get("message") {
                                    format!("{} (:{})", m, tag.as_str())
                                } else {
                                    format!(
                                        "Unhandled condition: :{} {}",
                                        tag.as_str(),
                                        inner.format_preview(256)
                                    )
                                }
                            }
                            Data::Map(fields) => {
                                if let Some(Data::String(m)) =
                                    fields.0.get(&Data::keyword("message"))
                                {
                                    format!("{} (:{})", m, tag.as_str())
                                } else {
                                    format!(
                                        "Unhandled condition: :{} {}",
                                        tag.as_str(),
                                        inner.format_preview(256)
                                    )
                                }
                            }
                            Data::Unit => format!("Unhandled condition: :{}", tag.as_str()),
                            _ => format!(
                                "Unhandled condition: :{} {}",
                                tag.as_str(),
                                inner.format_preview(256)
                            ),
                        }
                    } else {
                        format!("Unhandled condition: {}", val.format_preview(256))
                    }
                }
                Some(Data::Label(lbl)) => {
                    let (tag, inner) = lbl.as_ref();
                    if let Data::Record(fields) = inner {
                        if let Some(Data::String(m)) = fields.get("message") {
                            format!("{} ({})", m, tag)
                        } else {
                            format!("Unhandled condition: {} {}", tag, inner.format_preview(256))
                        }
                    } else {
                        format!("Unhandled condition: {} {}", tag, inner.format_preview(256))
                    }
                }
                Some(other) => format!("Unhandled condition: {}", other.format_preview(256)),
                None => "Unhandled condition".to_string(),
            };
            if !self.restarts.is_empty() {
                let names: alloc::vec::Vec<String> =
                    self.restarts.iter().map(|r| format!(":{}", r)).collect();
                msg.push_str(&format!(" (available restarts: {})", names.join(", ")));
            }
            msg
        } else {
            format!("Unhandled effect `{}`", self.name)
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec};

    use super::*;

    #[test]
    fn condition_helpers_match_tagged_tuples_and_bare_keywords() {
        let mut cond = Effect::condition(Data::tuple(vec![
            Data::keyword("vault/not-found"),
            Data::string("db-pass"),
        ]));
        cond.add_restarts(&[String::from("use-value"), String::from("retry")]);

        assert!(cond.is_condition());
        assert!(cond.is_serious_condition());
        assert!(!cond.is_warning());
        assert!(cond.has_restart("use-value"));
        assert!(cond.has_restart("retry"));
        assert!(!cond.has_restart("abort"));
        assert_eq!(cond.condition_tag(), Some("vault/not-found"));
        assert_eq!(
            cond.condition_tag_and_payload(),
            Some(("vault/not-found", &Data::string("db-pass")))
        );
        assert_eq!(
            cond.condition_payload_as::<String>("vault/not-found"),
            Some(String::from("db-pass"))
        );
        assert_eq!(cond.condition_payload_as::<i64>("vault/not-found"), None);
        assert_eq!(cond.condition_payload_as::<String>("vault/other"), None);

        let bare = Effect::warning(Data::keyword("tap/value"));
        assert!(bare.is_condition());
        assert!(!bare.is_serious_condition());
        assert!(bare.is_warning());
        assert_eq!(bare.condition_tag(), Some("tap/value"));
        assert_eq!(bare.condition_tag_and_payload(), None);
        assert_eq!(bare.condition_payload_as::<()>("tap/value"), Some(()));

        let regular = Effect::new(
            EffectId::fresh(),
            "Custom-Effect",
            Data::tuple(vec![Data::keyword("fake/tag"), Data::Integer(1)]),
        );
        assert!(!regular.is_condition());
        assert!(!regular.is_serious_condition());
        assert_eq!(regular.condition_tag_and_payload(), None);
        assert_eq!(regular.condition_tag(), None);
        assert_eq!(regular.condition_payload_as::<i64>("fake/tag"), None);
    }
}
