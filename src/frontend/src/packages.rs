//! Resolves the URL dependencies of a package to bundles.
//!
//! The last part of a bundle's URL is a BLAKE3 hash in base58 with the suffix
//! `.tar.zst`. The rest may contain one version, as in
//! `https://example.com/pcg/1.2.0/<hash>.tar.zst`. The URL without its version
//! and hash identifies the package. A URL without a version identifies only its
//! own bundle.
//!
//! Versions are compatible if they have the same major version or, before
//! `1.0.0`, the same minor version. A dependency uses the highest compatible
//! version that any package names. That version can have other dependencies, so
//! the search is repeated until the choices stay the same. The root package
//! always uses the versions it names, and it is an error if a dependency needs
//! a higher one.
//!
//! [`resolve`] gets unpacked bundles through [`Fetch`].

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;
use std::path::{Path, PathBuf};

use crate::ast::Module;
use crate::diagnostic::{Diagnostic, Location, Message};
use crate::modules::{decoded, header_fields, module_base, package_header};
use crate::{ParseError, Source};

use faun_diagnostics::modules::cannot_read;
use faun_diagnostics::packages::{PackageError, UrlError};

/// The alphabet of Bitcoin, which leaves out characters that are easily
/// confused, such as `0` and `O`.
const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/// Encode bytes in base58, writing each leading zero byte as `1`.
///
/// # Panics
/// Never panics, because a remainder of 58 always fits in a byte.
#[must_use]
pub fn base58(bytes: &[u8]) -> String {
    let mut digits: Vec<u8> = Vec::new();
    for &byte in bytes {
        let mut carry = u32::from(byte);
        for digit in &mut digits {
            carry += u32::from(*digit) << 8;
            *digit = u8::try_from(carry % 58).expect("a remainder of 58 fits a byte");
            carry /= 58;
        }
        while carry > 0 {
            digits.push(u8::try_from(carry % 58).expect("a remainder of 58 fits a byte"));
            carry /= 58;
        }
    }
    let zeros = bytes.iter().take_while(|&&byte| byte == 0).count();
    let ones = std::iter::repeat_n('1', zeros);
    ones.chain(
        digits
            .iter()
            .rev()
            .map(|&digit| char::from(ALPHABET[usize::from(digit)])),
    )
    .collect()
}

fn from_base58(text: &str) -> Option<Vec<u8>> {
    let mut bytes: Vec<u8> = Vec::new();
    for character in text.bytes() {
        let mut carry = u32::try_from(ALPHABET.iter().position(|&c| c == character)?).ok()?;
        for byte in &mut bytes {
            carry += u32::from(*byte) * 58;
            *byte = u8::try_from(carry & 0xff).expect("masked to a byte");
            carry >>= 8;
        }
        while carry > 0 {
            bytes.push(u8::try_from(carry & 0xff).expect("masked to a byte"));
            carry >>= 8;
        }
    }
    let ones = text.bytes().take_while(|&c| c == b'1').count();
    bytes.extend(std::iter::repeat_n(0, ones));
    bytes.reverse();
    Some(bytes)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
}

impl Version {
    /// Returns the part of the version that compatible versions share. Before
    /// `1.0.0`, that includes the minor version.
    const fn compatibility(self) -> Compatibility {
        if self.major == 0 {
            Compatibility {
                major: 0,
                minor: self.minor,
            }
        } else {
            Compatibility {
                major: self.major,
                minor: 0,
            }
        }
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageUrl {
    pub written: String,
    pub hash: [u8; 32],
    pub version: Option<Version>,
    /// The URL without the hash and with `*` in place of the version. A URL
    /// without a version is kept whole.
    package: String,
}

impl PackageUrl {
    #[must_use]
    pub fn hash_text(&self) -> String {
        base58(&self.hash)
    }

    /// Returns whether `written` starts with a scheme, as in `https://`.
    #[must_use]
    pub fn is_url(written: &str) -> bool {
        crate::modules::url_scheme(written).is_some()
    }

    /// Parse a bundle URL.
    ///
    /// # Errors
    /// Rejects unsupported schemes, invalid hashes, queries or fragments, and
    /// multiple versions.
    pub fn parse(written: &str) -> Result<Self, UrlError> {
        let rest = after_scheme(written)?;
        if rest.contains(['?', '#']) {
            return Err(UrlError::QueryOrFragment);
        }
        let (before, last) = rest.rsplit_once('/').unwrap_or(("", rest));
        let hash = last
            .strip_suffix(".tar.zst")
            .filter(|_| rest.contains('/'))
            .and_then(from_base58)
            .and_then(|bytes| <[u8; 32]>::try_from(bytes).ok())
            .ok_or_else(|| UrlError::NotBundle {
                last: last.to_owned(),
            })?;
        let versions = versions(before);
        if let [first, second, ..] = versions.as_slice() {
            return Err(UrlError::TwoVersions {
                versions: [first.version.to_string(), second.version.to_string()],
            });
        }
        let scheme = &written[..written.len() - rest.len()];
        let (version, package) = match versions.first() {
            Some(VersionMatch { range, version }) => (
                Some(*version),
                format!(
                    "{scheme}{}*{}",
                    &before[..range.start],
                    &before[range.end..]
                ),
            ),
            None => (None, format!("{scheme}{before}/{last}")),
        };
        Ok(Self {
            written: written.to_owned(),
            hash,
            version,
            package,
        })
    }

    /// Returns the group of versions that this one belongs to. A URL without a
    /// version has none.
    fn group(&self) -> Option<Group> {
        let version = self.version?;
        Some(Group {
            package: self.package.clone(),
            compatibility: version.compatibility(),
        })
    }
}

/// Returns the URL without its scheme. Plain `http` is allowed only for this
/// machine, so that bundles can be tested.
fn after_scheme(written: &str) -> Result<&str, UrlError> {
    if let Some(rest) = written.strip_prefix("https://") {
        return Ok(rest);
    }
    if let Some(rest) = written.strip_prefix("http://") {
        let host = rest.split(['/', ':']).next().unwrap_or_default();
        if !matches!(host, "localhost" | "127.0.0.1" | "[::1]") {
            return Err(UrlError::PlainHttp);
        }
        return Ok(rest);
    }
    let scheme = crate::modules::url_scheme(written).unwrap_or(written);
    Err(UrlError::OtherScheme {
        scheme: scheme.to_owned(),
    })
}

struct VersionMatch {
    range: Range<usize>,
    version: Version,
}

fn versions(text: &str) -> Vec<VersionMatch> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if !bytes[at].is_ascii_digit() || at > 0 && matches!(bytes[at - 1], b'0'..=b'9' | b'.') {
            at += 1;
            continue;
        }
        let end = at
            + bytes[at..]
                .iter()
                .take_while(|byte| byte.is_ascii_digit() || **byte == b'.')
                .count();
        let parts: Vec<&str> = text[at..end].split('.').collect();
        if let [major, minor, patch] = parts[..]
            && let (Ok(major), Ok(minor), Ok(patch)) = (major.parse(), minor.parse(), patch.parse())
        {
            found.push(VersionMatch {
                range: at..end,
                version: Version {
                    major,
                    minor,
                    patch,
                },
            });
        }
        at = end;
    }
    found
}

/// Gets bundles, for example from the network.
pub trait Fetch {
    /// Returns the directory of the unpacked bundle. Its root module is
    /// `main.fn` in that directory.
    ///
    /// # Errors
    /// Reports failures fetching or unpacking the bundle.
    fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic>;
}

/// Text to read in place of files, by their canonical paths. An editor passes
/// its unsaved buffers.
pub type OpenFiles = HashMap<PathBuf, String>;

#[derive(Clone, Debug, Default)]
pub struct Packages {
    open: OpenFiles,
    /// The root module of the version that was chosen for each written URL.
    urls: HashMap<String, PathBuf>,
    roots: HashMap<PathBuf, ParsedRoot>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedRoot {
    pub(crate) file: Source,
    pub(crate) syntax: Result<Module, ParseError>,
}

impl ParsedRoot {
    fn read(path: &Path) -> Result<Self, Diagnostic> {
        let text = std::fs::read_to_string(path).map_err(|error| cannot_read(path, error))?;
        Ok(Self::parse(path, text))
    }

    fn parse(path: &Path, text: String) -> Self {
        let syntax = crate::parse(&text);
        Self {
            file: Source::detached(path, text),
            syntax,
        }
    }
}

impl Packages {
    pub(crate) fn take_root(&mut self, path: &Path) -> Option<ParsedRoot> {
        self.roots.remove(path)
    }

    /// Returns only the open files, for a package that names no URL.
    pub(crate) fn only_open(&self) -> Self {
        Self {
            open: self.open.clone(),
            ..Self::default()
        }
    }

    pub(crate) fn open_text(&self, path: &Path) -> Option<&str> {
        self.open.get(path).map(String::as_str)
    }

    #[must_use]
    pub fn root(&self, written: &str) -> Option<&Path> {
        self.urls.get(written).map(PathBuf::as_path)
    }

    /// Returns the root module of each package that a URL names. An editor uses
    /// it to tell a downloaded file from the user's own.
    pub fn downloaded_roots(&self) -> impl Iterator<Item = &Path> {
        self.urls.values().map(PathBuf::as_path)
    }
}

#[derive(Debug, PartialOrd, Ord, PartialEq, Eq)]
struct Group {
    package: String,
    compatibility: Compatibility,
}

#[derive(Debug, PartialOrd, Ord, PartialEq, Eq)]
struct Compatibility {
    major: u64,
    minor: u64,
}

/// How many rounds [`resolve`] tries before it reports that its choices don't
/// settle.
const ROUNDS: usize = 64;

/// Chooses the versions of all the packages that the root package needs,
/// directly or not.
///
/// # Errors
/// Reports invalid headers or URLs, fetch failures, version conflicts,
/// duplicate bundles, or nonconvergence.
pub fn resolve(entry: &Path, fetch: &mut dyn Fetch) -> Result<Packages, Diagnostic> {
    resolve_open(entry, fetch, OpenFiles::default())
}

/// Does the same as [`resolve`], but reads the text in `open` in place of those
/// files. The result includes `open`, so the later stages also read it.
///
/// # Errors
/// Reports the same errors as [`resolve`].
pub fn resolve_open(
    entry: &Path,
    fetch: &mut dyn Fetch,
    open: OpenFiles,
) -> Result<Packages, Diagnostic> {
    let mut chosen: BTreeMap<Group, PackageUrl> = BTreeMap::new();
    let mut roots = HashMap::default();
    for _ in 0..ROUNDS {
        let mut walk = Walk {
            fetch: &mut *fetch,
            open: &open,
            roots: &mut roots,
            chosen: &chosen,
            mentions: BTreeMap::new(),
            urls: HashMap::default(),
            visited: HashSet::default(),
        };
        walk.package(
            entry,
            &mut vec![entry.display().to_string()],
            PackagePosition::Entry,
        )?;
        let Walk { mentions, urls, .. } = walk;
        let next = choose(mentions)?;
        if next == chosen {
            return Ok(Packages { open, urls, roots });
        }
        chosen = next;
    }
    Err(Message::from(PackageError::UnstableVersions).without_place())
}

/// Chooses a version for each group. If the root package names a version, that
/// one is used, and it is an error if a dependency needs a higher one.
/// Otherwise the highest version is used.
fn choose(
    mentions: BTreeMap<Group, Vec<Mention>>,
) -> Result<BTreeMap<Group, PackageUrl>, Diagnostic> {
    let mut chosen = BTreeMap::new();
    for (group, mentioned) in mentions {
        let highest = highest(&mentioned)?;
        let own = mentioned
            .iter()
            .find(|mention| mention.origin.position == PackagePosition::Entry);
        if let Some(own) = own
            && own.url.version < highest.url.version
        {
            let needing = &highest.origin.chain;
            let error = PackageError::OlderThanNeeded {
                dependency: own.dependency().to_owned(),
                chain: needing[..needing.len() - 1].to_vec(),
                needed: highest.url.written.clone(),
            };
            return Err(Message::from(error)
                .without_place()
                .at_location(own.origin.location.clone()));
        }
        chosen.insert(group, own.unwrap_or(highest).url.clone());
    }
    Ok(chosen)
}

/// Returns the mention with the highest version. It is an error if two
/// different bundles have that version.
fn highest(mentioned: &[Mention]) -> Result<&Mention, Diagnostic> {
    let highest = mentioned
        .iter()
        .max_by_key(|mention| mention.url.version)
        .expect("a group is mentioned at least once");
    if let Some(other) = mentioned.iter().find(|mention| {
        mention.url.version == highest.url.version && mention.url.hash != highest.url.hash
    }) {
        let version = highest.url.version.expect("a group's versions are written");
        let error = PackageError::TwoBundles {
            dependency: highest.dependency().to_owned(),
            version: version.to_string(),
            urls: [highest.url.written.clone(), other.url.written.clone()],
        };
        return Err(Message::from(error)
            .without_place()
            .at_location(highest.origin.location.clone()));
    }
    Ok(highest)
}

struct Mention {
    url: PackageUrl,
    origin: Origin,
}

impl Mention {
    fn dependency(&self) -> &str {
        self.origin
            .chain
            .last()
            .expect("a chain ends with the dependency")
    }
}

/// Where a package names a dependency.
struct Origin {
    /// The packages from the one being built to the dependency itself.
    chain: Vec<String>,
    position: PackagePosition,
    location: Location,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PackagePosition {
    Entry,
    Dependency,
}

struct Walk<'a> {
    open: &'a OpenFiles,
    roots: &'a mut HashMap<PathBuf, ParsedRoot>,
    fetch: &'a mut dyn Fetch,
    chosen: &'a BTreeMap<Group, PackageUrl>,
    mentions: BTreeMap<Group, Vec<Mention>>,
    urls: HashMap<String, PathBuf>,
    visited: HashSet<PathBuf>,
}

impl Walk<'_> {
    fn dependencies(&mut self, root: &Path) -> Result<Vec<DependencySpec>, Diagnostic> {
        let path = root.canonicalize().unwrap_or_else(|_| root.to_owned());
        let open = self.open.get(&path);
        let parsed = match self.roots.entry(path) {
            std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let read = open.map_or_else(
                    || ParsedRoot::read(root),
                    |text| Ok(ParsedRoot::parse(root, text.clone())),
                );
                entry.insert(read?)
            }
        };
        // The loader reports the syntax error if the module is reachable.
        match &parsed.syntax {
            Ok(module) => dependencies(module, &parsed.file),
            Err(_) => Ok(Vec::new()),
        }
    }

    fn package(
        &mut self,
        root: &Path,
        chain: &mut Vec<String>,
        position: PackagePosition,
    ) -> Result<(), Diagnostic> {
        let directory = root.parent().unwrap_or_else(|| Path::new("."));
        for DependencySpec {
            name,
            written,
            location: at,
        } in self.dependencies(root)?
        {
            let module = if PackageUrl::is_url(&written) {
                let origin = Origin {
                    chain: [&chain[..], std::slice::from_ref(&name)].concat(),
                    position,
                    location: at.clone(),
                };
                self.url(&name, &written, origin)?
            } else {
                // The loader reports paths that do not lead to a module.
                let Ok(module) = module_base(directory, &directory.join(&written)) else {
                    continue;
                };
                module
            };
            let identity = module.canonicalize().unwrap_or_else(|_| module.clone());
            if self.visited.insert(identity) {
                chain.push(name);
                self.package(&module, chain, PackagePosition::Dependency)
                    .map_err(|diagnostic| diagnostic.or_at_location(at))?;
                chain.pop();
            }
        }
        Ok(())
    }
}

impl Walk<'_> {
    fn url(&mut self, name: &str, written: &str, origin: Origin) -> Result<PathBuf, Diagnostic> {
        let url = PackageUrl::parse(written).map_err(|error| {
            Message::from(PackageError::Url {
                dependency: name.to_owned(),
                error,
            })
            .without_place()
            .at_location(origin.location.clone())
        })?;
        let group = url.group();
        let used = group
            .as_ref()
            .and_then(|group| self.chosen.get(group))
            .unwrap_or(&url)
            .clone();
        let location = origin.location.clone();
        if let Some(group) = group {
            self.mentions
                .entry(group)
                .or_default()
                .push(Mention { url, origin });
        }
        let directory = self
            .fetch
            .fetch(&used)
            .map_err(|diagnostic| diagnostic.or_at_location(location))?;
        let module = directory.join("main.fn");
        self.urls.insert(written.to_owned(), module.clone());
        Ok(module)
    }
}

#[derive(Debug)]
pub struct DependencySpec {
    pub name: String,
    pub written: String,
    pub location: Location,
}

/// Read the dependencies declared in a parsed package root.
///
/// # Errors
/// Reports an invalid or misplaced header.
pub(crate) fn dependencies(
    module: &Module,
    file: &Source,
) -> Result<Vec<DependencySpec>, Diagnostic> {
    let Some(header) = package_header(module, file)? else {
        return Ok(Vec::new());
    };
    header_fields(header, &module.tree, file)?
        .into_iter()
        .map(|dependency| {
            let written = decoded(&module.tree[dependency.path], file);
            Ok(DependencySpec {
                name: dependency.name.text(file.text()).to_owned(),
                written,
                location: Location::of(file, dependency.span),
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips_base58() {
        for bytes in [&[][..], &[0], &[0, 0, 1], &[255; 32], b"hello world"] {
            assert_eq!(from_base58(&base58(bytes)).unwrap(), bytes);
        }
        assert_eq!(base58(b"hello world"), "StV1DL6CwTryKyV");
        assert_eq!(from_base58("0OIl"), None);
    }

    fn url(written: &str) -> Result<PackageUrl, UrlError> {
        PackageUrl::parse(written)
    }

    #[test]
    fn parses_bundle_urls() {
        let hash = base58(&[7; 32]);
        let one = url(&format!("https://example.com/pcg/1.2.0/{hash}.tar.zst")).unwrap();
        assert_eq!(
            one.version,
            Some(Version {
                major: 1,
                minor: 2,
                patch: 0
            })
        );
        assert_eq!(one.hash, [7; 32]);
        let two = url(&format!("https://example.com/pcg/1.4.1/{hash}.tar.zst")).unwrap();
        assert_eq!(one.group(), two.group());
        let next = url(&format!("https://example.com/pcg/2.0.0/{hash}.tar.zst")).unwrap();
        assert_ne!(one.group(), next.group());
        let early = url(&format!("https://example.com/pcg-0.3.0/{hash}.tar.zst")).unwrap();
        let later = url(&format!("https://example.com/pcg-0.4.0/{hash}.tar.zst")).unwrap();
        assert_ne!(early.group(), later.group());
        let bare = url(&format!("https://example.com/pcg/{hash}.tar.zst")).unwrap();
        assert_eq!(bare.version, None);
        assert_eq!(bare.group(), None);
        url(&format!("http://localhost:8000/{hash}.tar.zst")).unwrap();
    }

    struct World {
        directory: PathBuf,
        bundles: HashMap<[u8; 32], PathBuf>,
        fetched: Vec<String>,
    }

    impl World {
        fn new(name: &str) -> Self {
            let directory =
                std::env::temp_dir().join(format!("faun-versions-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&directory);
            std::fs::create_dir_all(&directory).unwrap();
            Self {
                directory,
                bundles: HashMap::default(),
                fetched: Vec::new(),
            }
        }

        fn package(&self, path: &str, header: &str) -> PathBuf {
            let root = self.directory.join(path).join("main.fn");
            std::fs::create_dir_all(root.parent().unwrap()).unwrap();
            std::fs::write(&root, format!("package {{uses: {{{header}}}}}\n")).unwrap();
            root
        }

        /// Bundles with different seeds have different hashes, so a test can
        /// make two that claim the same version.
        fn bundle(&mut self, name: &str, version: &str, seed: u8, header: &str) -> String {
            let hash = [seed; 32];
            let root = self.package(&format!("{name}-{version}-{seed}"), header);
            self.bundles
                .insert(hash, root.parent().unwrap().to_path_buf());
            format!(
                "https://example.com/{name}/{version}/{}.tar.zst",
                base58(&hash)
            )
        }
    }

    impl Drop for World {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.directory);
        }
    }

    impl Fetch for World {
        fn fetch(&mut self, url: &PackageUrl) -> Result<PathBuf, Diagnostic> {
            self.fetched.push(url.written.clone());
            Ok(self.bundles[&url.hash].clone())
        }
    }

    #[test]
    fn selects_highest_compatible_version() {
        let mut world = World::new("highest");
        let old = world.bundle("lib", "1.2.0", 1, "");
        let new = world.bundle("lib", "1.4.1", 2, "");
        let next = world.bundle("lib", "2.0.0", 3, "");
        let left = world.package("left", &format!("lib: \"{old}\""));
        let right = world.package("right", &format!("lib: \"{new}\", next: \"{next}\""));
        let entry = world.package(
            "app",
            &format!(
                "left: \"{}\", right: \"{}\"",
                left.with_extension("").display(),
                right.with_extension("").display()
            ),
        );
        let packages = resolve(&entry, &mut world).unwrap();
        assert_eq!(packages.root(&old), packages.root(&new));
        assert_ne!(packages.root(&new), packages.root(&next));
        let chosen = packages.root(&old).unwrap().parent().unwrap();
        assert!(chosen.ends_with("lib-1.4.1-2"), "{}", chosen.display());
        let roots: HashSet<_> = packages.downloaded_roots().collect();
        assert_eq!(
            roots,
            [&new, &next]
                .map(|url| packages.root(url).unwrap())
                .into_iter()
                .collect()
        );
    }

    #[test]
    fn rejects_newer_transitive_version() {
        let mut world = World::new("own");
        let old = world.bundle("lib", "0.3.0", 1, "");
        let new = world.bundle("lib", "0.3.5", 2, "");
        let wanting = world.bundle("wants", "1.0.0", 3, &format!("lib: \"{new}\""));
        let entry = world.package("app", &format!("lib: \"{old}\", wants: \"{wanting}\""));
        let error = resolve(&entry, &mut world).unwrap_err();
        assert_eq!(
            error.message,
            "dependency `lib` is older than `wants` needs"
        );
        assert_eq!(error.help, [format!("update the dependency: `{new}`")]);
        assert!(error.location().unwrap().text.contains(&old));
        let fine = world.package("fine", &format!("lib: \"{new}\", wants: \"{wanting}\""));
        resolve(&fine, &mut world).unwrap();
    }

    #[test]
    fn rejects_conflicting_bundle_hashes() {
        let mut world = World::new("one");
        let first = world.bundle("lib", "1.0.0", 1, "");
        let second = world.bundle("lib", "1.0.0", 2, "");
        let left = world.package("left", &format!("lib: \"{first}\""));
        let entry = world.package(
            "app",
            &format!(
                "left: \"{}\", lib: \"{second}\"",
                left.with_extension("").display()
            ),
        );
        let error = resolve(&entry, &mut world).unwrap_err();
        assert_eq!(
            error.message,
            "dependency `lib` has two bundles of version 1.0.0"
        );
    }

    #[test]
    fn keeps_unversioned_packages_distinct() {
        let mut world = World::new("bare");
        let versioned = world.bundle("lib", "1.0.0", 1, "");
        let hash = [9; 32];
        let root = world.package("bare", "");
        world
            .bundles
            .insert(hash, root.parent().unwrap().to_path_buf());
        let bare = format!("https://example.com/lib/{}.tar.zst", base58(&hash));
        let entry = world.package("app", &format!("a: \"{versioned}\", b: \"{bare}\""));
        let packages = resolve(&entry, &mut world).unwrap();
        assert_ne!(packages.root(&versioned), packages.root(&bare));
    }

    #[test]
    fn rejects_invalid_bundle_urls() {
        let hash = base58(&[7; 32]);
        let not_bundle = |last: &str| UrlError::NotBundle {
            last: last.to_owned(),
        };
        for (written, expected) in [
            (
                format!("http://example.com/{hash}.tar.zst"),
                UrlError::PlainHttp,
            ),
            (
                format!("ftp://example.com/{hash}.tar.zst"),
                UrlError::OtherScheme {
                    scheme: "ftp".to_owned(),
                },
            ),
            (
                "https://example.com/pcg.tar.zst".to_owned(),
                not_bundle("pcg.tar.zst"),
            ),
            (
                format!("https://{hash}.tar.zst"),
                not_bundle(&format!("{hash}.tar.zst")),
            ),
            (
                format!("https://example.com/{hash}.zip"),
                not_bundle(&format!("{hash}.zip")),
            ),
            (
                format!("https://example.com/1.0.0/2.0.0/{hash}.tar.zst"),
                UrlError::TwoVersions {
                    versions: ["1.0.0".to_owned(), "2.0.0".to_owned()],
                },
            ),
            (
                format!("https://example.com/{hash}.tar.zst?x=1"),
                UrlError::QueryOrFragment,
            ),
        ] {
            assert_eq!(url(&written).unwrap_err(), expected, "{written}");
        }
    }

    #[test]
    fn a_version_has_three_parts() {
        assert!(versions("1.2.3.4").is_empty());
    }
}
