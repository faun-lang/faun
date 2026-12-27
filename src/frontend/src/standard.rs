//! The standard library, which is built into the compiler so that the compiler
//! is a single file.
//!
//! The paths of the built-in modules start with `<faun>`. A module read from
//! disk can't have such a path, because the loader makes the other paths
//! canonical, and so absolute. If `FAUN_LIBRARY` is set to a directory, the
//! standard library is read from there. That makes it possible to change the
//! library without rebuilding the compiler.
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

/// Each built-in module's text, by its path under the root.
static FILES: &[(&str, &str)] = include!(concat!(env!("OUT_DIR"), "/standard.rs"));

/// The first part of every built-in module's path.
const BUILT_IN: &str = "<faun>";

/// Returns the standard library's root module. It is built in unless
/// `FAUN_LIBRARY` is set.
pub(crate) fn root_module() -> &'static Path {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    ROOT.get_or_init(|| {
        std::env::var_os("FAUN_LIBRARY")
            .map_or_else(|| PathBuf::from(BUILT_IN), PathBuf::from)
            .join("faun.fn")
    })
}

/// Returns the root module of the built-in library, even if `FAUN_LIBRARY` is
/// set.
pub(crate) fn built_in_root() -> PathBuf {
    Path::new(BUILT_IN).join("faun.fn")
}

/// Returns the name of each target that the built-in library has a host for.
pub(crate) fn targets() -> impl Iterator<Item = &'static str> {
    FILES
        .iter()
        .filter_map(|(name, _)| name.strip_prefix("targets/")?.strip_suffix("/host.fn"))
}

/// Returns the path of the host for `target`, in the library whose root module
/// is `root`.
pub(crate) fn host(root: &Path, target: &str) -> PathBuf {
    root.with_file_name(format!("targets/{target}/host.fn"))
}

/// Returns the text of the built-in module at `path`, if there is one.
pub(crate) fn built_in(path: &Path) -> Option<&'static str> {
    let relative = path.strip_prefix(BUILT_IN).ok()?;
    // The build script sorts by path, including the common library root.
    let index = FILES
        .binary_search_by(|(name, _)| Path::new(name).cmp(relative))
        .ok()?;
    Some(FILES[index].1)
}

/// Joins `path` to `directory`. A built-in path isn't in the file system, so
/// each `..` in it is resolved here.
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

/// Returns the text of the built-in module that a diagnostic shows as `name`.
/// The shown name starts with `faun` in place of the root `<faun>`.
#[must_use]
pub fn built_in_shown(name: &Path) -> Option<&'static str> {
    built_in(&Path::new(BUILT_IN).join(name.strip_prefix("faun").ok()?))
}

/// Returns whether `path` names a built-in module or a file on disk.
pub(crate) fn is_module(path: &Path) -> bool {
    built_in(path).is_some() || path.is_file()
}
