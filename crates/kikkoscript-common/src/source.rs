use alloc::{
    string::{String, ToString},
    sync::Arc,
};
#[cfg(feature = "std")]
use std::{fs::File, io::Read, path::Path};

/// Private provenance tag distinguishing trusted built-in standard-library
/// sources compiled into KikkoScript from caller-supplied user sources.
///
/// Prevents untrusted callers from forging reserved built-in effect identities
/// (such as `PAR_MAP_EFFECT_ID` or `std.os` effects) by passing synthetic names
/// like `"<std.par>"` to [`Source::named`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SourceOrigin {
    User,
    BuiltinStd,
}

/// `Source` represents some literal source code.
/// Whether a repl session, a file on disk, or some library
/// code. It's essentially a string with a path, the path
/// serving as the source's name. Source files without a
/// path point to `./source`, though this behaviour might
/// change in the future.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub contents: String,
    path: String,
    origin: SourceOrigin,
}

impl Source {
    /// Creates a new `Source` given both an `&str` and a
    /// `Path`. Note that this function does not
    /// check that the contents of the file
    /// match the source.
    /// `Source::path` or `Source::source` should be used
    /// instead.
    #[cfg(feature = "std")]
    pub fn new(source: &str, path: &Path) -> Arc<Source> {
        Arc::new(Source {
            contents: source.to_string(),
            path: path.to_string_lossy().into_owned(),
            origin: SourceOrigin::User,
        })
    }

    /// Creates a new `Source` with a logical name (works in both `std` and
    /// `no_std + alloc` environments). Always tagged as user provenance.
    pub fn named(source: &str, name: &str) -> Arc<Source> {
        Arc::new(Source {
            contents: source.to_string(),
            path: name.to_string(),
            origin: SourceOrigin::User,
        })
    }

    /// Internal constructor for built-in KikkoScript prelude and `std.*`
    /// modules bundled into the compiler crate.
    #[doc(hidden)]
    pub fn builtin_std(source: &str, name: &str) -> Arc<Source> {
        Arc::new(Source {
            contents: source.to_string(),
            path: name.to_string(),
            origin: SourceOrigin::BuiltinStd,
        })
    }

    /// Returns `true` iff this [`Source`] was created as an authenticated
    /// built-in KikkoScript standard-library source (never by spoofing a path
    /// string through [`Source::named`] or [`Source::new`]).
    #[inline]
    pub fn is_builtin_std(&self) -> bool {
        self.origin == SourceOrigin::BuiltinStd
    }

    /// Returns this source's path/name as a borrowed `&str` uniformly across
    /// both `std` and `no_std` builds.
    #[inline]
    pub fn path_str(&self) -> &str {
        &self.path
    }

    /// Returns this source's path as a [`Path`] (additive `std` helper).
    #[cfg(feature = "std")]
    #[inline]
    pub fn as_path(&self) -> &Path {
        Path::new(&self.path)
    }

    /// Returns a human-readable display string for this source's path/name.
    pub fn path_display(&self) -> String {
        self.path.clone()
    }

    /// Build a `Source` from a path.
    /// Reads the file directly into `Source::contents` with zero extra copy.
    #[cfg(feature = "std")]
    pub fn path(path: &Path) -> std::io::Result<Arc<Source>> {
        let mut contents = String::new();
        let mut file = File::open(path)?;
        file.read_to_string(&mut contents)?;

        Ok(Arc::new(Source {
            contents,
            path: path.to_string_lossy().into_owned(),
            origin: SourceOrigin::User,
        }))
    }

    /// Build an empty `Source` containing just a string.
    /// Note that this source will point towards `./source`.
    #[allow(clippy::self_named_constructors)]
    pub fn source(source: &str) -> Arc<Source> {
        Source::named(source, "./source")
    }
}
