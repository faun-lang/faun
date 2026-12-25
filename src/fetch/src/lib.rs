//! Downloads the packages that a program names by URL into the user's cache.
//!
//! A bundle is downloaded once and checked against the hash in its URL. It's
//! unpacked into a staging directory, which is then renamed into place. A
//! directory named by a hash therefore always contains a whole package.
//!
//! The compiler itself reads packages from disk and never uses the network.

use std::fmt::Display;
use std::fs;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::time::{Duration, SystemTime};

use faun_diagnostics::Diagnostic;
use faun_diagnostics::commands::{
    self, BundleError, DownloadError, cannot_download, unusable_bundle,
};
use faun_frontend::packages::{self, Fetch, PackageUrl, Packages};

const BUNDLE_LIMIT: u64 = 10 << 20;

/// The limit on the unpacked size of all the bundles that one command fetches.
const TOTAL_LIMIT: u64 = 100 << 20;

const REDIRECTS: usize = 3;

/// A staging directory older than this was probably left by a process that was
/// killed, so it's deleted.
const STALE: Duration = Duration::from_hours(24);

#[derive(Debug)]
pub struct Fetcher {
    root: PathBuf,
    agent: ureq::Agent,
    unpacked: u64,
}

/// The folder this user's packages are downloaded to.
///
/// # Errors
/// Reports that the environment names no folder for a cache.
pub fn cache_directory() -> Result<PathBuf, Diagnostic> {
    let directory = |name: &str| {
        std::env::var_os(name)
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
    };
    let user_cache = || {
        if cfg!(windows) {
            return directory("LOCALAPPDATA").map(|data| data.join("faun"));
        }
        directory("XDG_CACHE_HOME")
            .or_else(|| directory("HOME").map(|home| home.join(".cache")))
            .map(|cache| cache.join("faun"))
    };
    directory("FAUN_CACHE")
        .or_else(user_cache)
        .ok_or_else(commands::no_cache_directory)
}

/// The packages that are already downloaded. This never downloads anything.
///
/// An editor uses it, because the user may not trust the folder they opened,
/// and because the editor asks again at each edit.
#[derive(Debug)]
pub struct Downloaded {
    root: PathBuf,
}

impl Downloaded {
    /// The packages under `root`, a [`cache_directory`].
    #[must_use]
    pub const fn under(root: PathBuf) -> Self {
        Self { root }
    }
}

impl Fetch for Downloaded {
    fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic> {
        downloaded(&self.root, url).ok_or_else(|| commands::not_downloaded(&url.written))
    }
}

/// Returns the directory for the package at `url` in the cache at `root`.
fn cached(root: &Path, url: &PackageUrl) -> PathBuf {
    root.join("packages").join(url.hash_text())
}

fn downloaded(root: &Path, url: &PackageUrl) -> Option<PathBuf> {
    let directory = cached(root, url);
    directory.join("main.fn").is_file().then_some(directory)
}

impl Fetcher {
    /// # Errors
    /// Reports that the environment names no folder for a cache.
    pub fn new() -> Result<Self, Diagnostic> {
        let root = cache_directory()?;
        let agent = ureq::Agent::config_builder()
            .max_redirects(0)
            .http_status_as_error(false)
            .build()
            .into();
        Ok(Self {
            root,
            agent,
            unpacked: 0,
        })
    }

    /// Fetches the packages that the package at `source` depends on.
    ///
    /// # Errors
    /// Reports a package that cannot be read, downloaded or unpacked.
    pub fn resolve(&mut self, source: &Path) -> Result<Packages, Diagnostic> {
        packages::resolve(source, self)
    }

    fn download(&self, url: &str) -> Result<Vec<u8>, Diagnostic> {
        let mut at = url.to_owned();
        for _ in 0..=REDIRECTS {
            let failed = |error: DownloadError| cannot_download(&at, &error);
            let broken = |error: &dyn Display| failed(DownloadError::Request(error.to_string()));
            let response = self.agent.get(&at).call().map_err(|error| broken(&error))?;
            let status = response.status();
            if status.is_redirection() {
                let location = response
                    .headers()
                    .get("location")
                    .and_then(|value| value.to_str().ok())
                    .ok_or_else(|| failed(DownloadError::RedirectWithoutLocation))?;
                let next = resolve_redirect(&at, location);
                if !is_allowed_redirect(&next) {
                    return Err(failed(DownloadError::InsecureRedirect { to: next }));
                }
                at = next;
                continue;
            }
            if !status.is_success() {
                return Err(failed(DownloadError::Status(status.to_string())));
            }
            let mut bytes = Vec::new();
            response
                .into_body()
                .into_reader()
                .take(BUNDLE_LIMIT + 1)
                .read_to_end(&mut bytes)
                .map_err(|error| broken(&error))?;
            if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > BUNDLE_LIMIT {
                return Err(failed(DownloadError::TooLarge));
            }
            return Ok(bytes);
        }
        Err(cannot_download(
            url,
            &DownloadError::Redirects { limit: REDIRECTS },
        ))
    }

    fn unpack(&mut self, bundle: &[u8], into: &Path, url: &str) -> Result<(), Diagnostic> {
        let staging_root = self.root.join("staging");
        clear_stale(&staging_root);
        let nanoseconds = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |since| since.as_nanos());
        let staging = staging_root.join(format!("{}-{nanoseconds}", std::process::id()));
        let reject = |error: BundleError| unusable_bundle(url, &error);
        fs::create_dir_all(&staging).map_err(|error| reject(BundleError::Unpacking(error)))?;
        let total = match extract(bundle, &staging) {
            Ok(total) => total,
            Err(error) => {
                let _ = fs::remove_dir_all(&staging);
                return Err(reject(error));
            }
        };
        self.unpacked += total;
        if self.unpacked > TOTAL_LIMIT {
            let _ = fs::remove_dir_all(&staging);
            return Err(commands::packages_too_large());
        }
        set_read_only(&staging);
        if let Some(parent) = into.parent() {
            fs::create_dir_all(parent).map_err(|error| reject(BundleError::Unpacking(error)))?;
        }
        if fs::rename(&staging, into).is_err() {
            // Another process may have put the same package in place first.
            let _ = fs::remove_dir_all(&staging);
            if !into.join("main.fn").is_file() {
                return Err(reject(BundleError::Unmovable));
            }
        }
        Ok(())
    }
}

fn extract(bundle: &[u8], staging: &Path) -> Result<u64, BundleError> {
    let failed = BundleError::Unpacking;
    let decoder = zstd::Decoder::new(bundle).map_err(failed)?;
    let mut archive = tar::Archive::new(decoder.take(BUNDLE_LIMIT + 1));
    let mut total = 0u64;
    for entry in archive.entries().map_err(failed)? {
        let mut entry = entry.map_err(failed)?;
        let path = entry.path().map_err(failed)?.into_owned();
        if path
            .components()
            .any(|part| !matches!(part, Component::Normal(_) | Component::CurDir))
        {
            return Err(BundleError::OutsideRoot { path });
        }
        let target = staging.join(&path);
        match entry.header().entry_type() {
            tar::EntryType::Directory => fs::create_dir_all(&target).map_err(failed)?,
            tar::EntryType::Regular => {
                if let Some(parent) = target.parent() {
                    fs::create_dir_all(parent).map_err(failed)?;
                }
                let mut text = Vec::new();
                entry.read_to_end(&mut text).map_err(failed)?;
                total += u64::try_from(text.len()).unwrap_or(u64::MAX);
                fs::write(&target, text).map_err(failed)?;
            }
            _ => return Err(BundleError::NeitherFileNorDirectory { path }),
        }
    }
    if total > BUNDLE_LIMIT {
        return Err(BundleError::TooLarge);
    }
    if !staging.join("main.fn").is_file() {
        return Err(BundleError::NoRootModule);
    }
    Ok(total)
}

impl Fetch for Fetcher {
    fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic> {
        if let Some(directory) = downloaded(&self.root, url) {
            return Ok(directory);
        }
        let bytes = self.download(&url.written)?;
        let hash = blake3::hash(&bytes);
        if hash.as_bytes() != &url.hash {
            let found = packages::base58(hash.as_bytes());
            return Err(unusable_bundle(
                &url.written,
                &BundleError::WrongHash { found },
            ));
        }
        let directory = cached(&self.root, url);
        self.unpack(&bytes, &directory, &url.written)?;
        Ok(directory)
    }
}

/// Returns whether a redirect may lead to `url`. The rule is the same as for a
/// dependency's URL: `https`, or `http` on this machine.
fn is_allowed_redirect(url: &str) -> bool {
    url.strip_prefix("http://").map_or_else(
        || url.starts_with("https://"),
        |rest| {
            let host = rest.split(['/', ':']).next().unwrap_or_default();
            matches!(host, "localhost" | "127.0.0.1" | "[::1]")
        },
    )
}

fn resolve_redirect(from: &str, location: &str) -> String {
    if location.contains("://") {
        return location.to_owned();
    }
    let after_scheme = from.find("://").map_or(0, |at| at + 3);
    let origin_end = from[after_scheme..]
        .find('/')
        .map_or(from.len(), |at| after_scheme + at);
    if location.starts_with('/') {
        format!("{}{location}", &from[..origin_end])
    } else {
        let directory = from
            .rfind('/')
            .filter(|&at| at >= origin_end)
            .unwrap_or(origin_end);
        format!("{}/{location}", &from[..directory])
    }
}

fn set_read_only(directory: &Path) {
    let Ok(entries) = fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            set_read_only(&path);
        } else if let Ok(metadata) = fs::metadata(&path) {
            let mut permissions = metadata.permissions();
            permissions.set_readonly(true);
            let _ = fs::set_permissions(&path, permissions);
        }
    }
}

fn clear_stale(staging: &Path) {
    let Ok(entries) = fs::read_dir(staging) else {
        return;
    };
    for entry in entries.flatten() {
        let is_stale = entry
            .metadata()
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| modified.elapsed().ok())
            .is_some_and(|age| age > STALE);
        if is_stale {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_relative_redirect() {
        let from = "https://example.com/a/b/x.tar.zst";
        assert_eq!(
            resolve_redirect(from, "https://cdn.example.com/y"),
            "https://cdn.example.com/y"
        );
        assert_eq!(resolve_redirect(from, "/y"), "https://example.com/y");
        assert_eq!(resolve_redirect(from, "y"), "https://example.com/a/b/y");
        assert!(is_allowed_redirect("http://localhost:8000/y"));
        assert!(!is_allowed_redirect("http://example.com/y"));
        assert!(is_allowed_redirect("https://example.com/y"));
    }

    #[test]
    fn finds_only_what_is_downloaded() {
        let root = std::env::temp_dir().join(format!("faun-fetch-{}", std::process::id()));
        let hash = packages::base58(blake3::hash(b"shapes").as_bytes());
        let url = format!("https://example.com/shapes/1.0.0/{hash}.tar.zst");
        let url = PackageUrl::parse(&url).unwrap();
        let mut packages = Downloaded::under(root.clone());
        let error = packages.fetch(&url).unwrap_err();
        assert!(error.message.ends_with("is not downloaded"), "{error}");

        let directory = root.join("packages").join(hash);
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("main.fn"), "package {}\n").unwrap();
        assert_eq!(packages.fetch(&url).unwrap(), directory);
        fs::remove_dir_all(root).unwrap();
    }
}
