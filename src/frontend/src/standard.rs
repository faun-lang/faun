//! The standard library, built into the compiler so that it is one file
//! wherever it is put.
//!
//! Its modules are named under a root of their own, `<faun>`, which no
//! module read from disk shares: every other path the loader holds is
//! canonical, so absolute. Setting `FAUN_LIBRARY` to a directory reads the
//! standard library from there instead, to work on it without rebuilding.
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

/// Each built-in module's text, by its path under the root.
static FILES: &[(&str, &str)] = include!(concat!(env!("OUT_DIR"), "/standard.rs"));

/// The root built-in modules are named under.
const BUILT_IN: &str = "<faun>";

/// The standard library's root module: built in, or `FAUN_LIBRARY`'s where set.
pub(crate) fn root_module() -> &'static Path {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    ROOT.get_or_init(|| {
        std::env::var_os("FAUN_LIBRARY")
            .map_or_else(|| PathBuf::from(BUILT_IN), PathBuf::from)
            .join("faun.fn")
    })
}

/// The built-in library's root module, whatever `FAUN_LIBRARY` says.
pub(crate) fn built_in_root() -> PathBuf {
    Path::new(BUILT_IN).join("faun.fn")
}

/// The name of each target the built-in library has a host for.
pub(crate) fn targets() -> impl Iterator<Item = &'static str> {
    FILES
        .iter()
        .filter_map(|(name, _)| name.strip_prefix("targets/")?.strip_suffix("/host.fn"))
}

/// The host of `target` in the library whose root module is `root`.
pub(crate) fn host(root: &Path, target: &str) -> PathBuf {
    root.with_file_name(format!("targets/{target}/host.fn"))
}

/// The text of the built-in module at `path`, where it names one.
pub(crate) fn built_in(path: &Path) -> Option<&'static str> {
    let relative = path.strip_prefix(BUILT_IN).ok()?;
    // Comparing whole paths takes them apart, so look at how they end first.
    let last = relative.file_name()?.to_str()?;
    FILES
        .iter()
        .find(|(name, _)| name.ends_with(last) && Path::new(name) == relative)
        .map(|(_, text)| *text)
}

/// `path` from `directory`. A built-in module has no file system to say what
/// `..` names, so that is worked out here.
pub(crate) fn join(directory: &Path, path: &str) -> PathBuf {
    let joined = directory.join(path);
    if !joined.starts_with(BUILT_IN) {
        return joined;
    }
    let mut resolved = PathBuf::new();
    for part in joined.components() {
        match part {
            Component::ParentDir => {
                resolved.pop();
            }
            part => resolved.push(part),
        }
    }
    resolved
}

/// The text of the built-in module a diagnostic shows as `name`: its path
/// under `faun` rather than the root.
#[must_use]
pub fn built_in_shown(name: &Path) -> Option<&'static str> {
    built_in(&Path::new(BUILT_IN).join(name.strip_prefix("faun").ok()?))
}

/// Whether `path` names a built-in module or a file on disk.
pub(crate) fn is_module(path: &Path) -> bool {
    built_in(path).is_some() || path.is_file()
}
