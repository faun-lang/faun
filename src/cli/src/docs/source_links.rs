//! Links a definition to its source online, in the package's directory at its
//! release tag.
//!
//! The user can give the address. Otherwise it's derived for a repository on
//! GitHub, from the environment of GitHub Actions, or from the git remote and a
//! tag on the checked-out commit. If no address is known, the site has no such
//! links.

use std::env;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use super::definitions::Lines;

#[derive(Debug)]
pub(crate) struct SourceLinks {
    /// The package's directory on disk. Links use paths relative to it.
    root: PathBuf,
    /// The package's directory online, without a final `/`.
    url: String,
}

impl SourceLinks {
    pub(crate) fn given(root: &Path, url: &str) -> Self {
        Self {
            root: canonical(root),
            url: url.trim_end_matches('/').to_owned(),
        }
    }

    /// Finds the package's directory in its GitHub repository, at the tag that
    /// is checked out.
    pub(crate) fn derived(root: &Path) -> Option<Self> {
        let top = git(root, &["rev-parse", "--show-toplevel"])?;
        let repository = repository(root)?;
        let tag = tag(root)?;
        let within = relative(&canonical(root), &canonical(Path::new(&top)))?;
        let url = format!("{repository}/blob/{tag}/{within}");
        Some(Self::given(root, &url))
    }

    /// Returns the address of `lines` in `file`, if the file is in the package.
    pub(crate) fn link(&self, file: &Path, lines: Lines) -> Option<String> {
        let path = relative(&canonical(file), &self.root)?;
        let Lines { first, last } = lines;
        Some(format!("{}/{path}#L{first}-L{last}", self.url))
    }
}

/// Returns the directory of a package's root module. If there is a root module
/// for each target, returns the nearest directory that contains them all.
pub(crate) fn directory_of<'a>(mut roots: impl Iterator<Item = &'a Path>) -> PathBuf {
    let parent = |root: &'a Path| {
        root.parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    };
    let first = roots.next().map_or_else(|| Path::new("."), parent);
    roots.fold(first.to_owned(), |directory, root| {
        let parent = canonical(parent(root));
        let above = canonical(&directory);
        let above = above.ancestors().find(|above| parent.starts_with(above));
        above.map_or(directory, Path::to_owned)
    })
}

/// Returns the absolute path, or `path` itself if it doesn't exist.
fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

/// Returns `path` relative to `base`, with `/` between its parts, or `None` if
/// it's outside.
fn relative(path: &Path, base: &Path) -> Option<String> {
    let below = path.strip_prefix(base).ok()?;
    let parts: Option<Vec<&str>> = below
        .components()
        .map(|component| match component {
            Component::Normal(part) => part.to_str(),
            _ => None,
        })
        .collect();
    Some(parts?.join("/"))
}

fn repository(root: &Path) -> Option<String> {
    if let (Ok(server), Ok(name)) = (env::var("GITHUB_SERVER_URL"), env::var("GITHUB_REPOSITORY")) {
        return Some(format!("{server}/{name}"));
    }
    github_url(&git(root, &["remote", "get-url", "origin"])?)
}

fn tag(root: &Path) -> Option<String> {
    if env::var("GITHUB_REF_TYPE").is_ok_and(|kind| kind == "tag") {
        return env::var("GITHUB_REF_NAME").ok();
    }
    git(root, &["describe", "--tags", "--exact-match", "HEAD"])
}

/// Returns the web address of a GitHub remote, which may be an HTTPS or an SSH
/// address.
fn github_url(remote: &str) -> Option<String> {
    let path = remote
        .strip_prefix("https://github.com/")
        .or_else(|| remote.strip_prefix("git@github.com:"))
        .or_else(|| remote.strip_prefix("ssh://git@github.com/"))?;
    let path = path.trim_end_matches('/');
    Some(format!(
        "https://github.com/{}",
        path.strip_suffix(".git").unwrap_or(path)
    ))
}

fn git(directory: &Path, arguments: &[&str]) -> Option<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(directory)
        .args(arguments)
        .output()
        .ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    output.status.success().then(|| text.trim().to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_github_remotes() {
        for remote in [
            "https://github.com/faun-lang/base64.git",
            "https://github.com/faun-lang/base64",
            "git@github.com:faun-lang/base64.git",
            "ssh://git@github.com/faun-lang/base64.git",
        ] {
            assert_eq!(
                github_url(remote).as_deref(),
                Some("https://github.com/faun-lang/base64"),
                "{remote}"
            );
        }
        assert_eq!(github_url("https://gitlab.com/someone/base64.git"), None);
    }

    #[test]
    fn links_lines_of_modules_in_the_package() {
        let sources = SourceLinks::given(
            Path::new("/work/src"),
            "https://example.com/blob/v1.0.0/src/",
        );
        let lines = Lines { first: 4, last: 6 };
        assert_eq!(
            sources
                .link(Path::new("/work/src/codec/table.fn"), lines)
                .as_deref(),
            Some("https://example.com/blob/v1.0.0/src/codec/table.fn#L4-L6")
        );
        assert_eq!(sources.link(Path::new("/elsewhere/table.fn"), lines), None);
    }
}
