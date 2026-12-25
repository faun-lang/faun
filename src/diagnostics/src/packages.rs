//! Mistakes in a package's dependencies.

use crate::diagnostic::{Advised, Message};

#[derive(Clone, Debug)]
pub enum PackageError {
    Url {
        dependency: String,
        error: UrlError,
    },
    OlderThanNeeded {
        dependency: String,
        /// The packages that lead from the one being built to the one that
        /// needs a newer version.
        chain: Vec<String>,
        needed: String,
    },
    TwoBundles {
        dependency: String,
        version: String,
        urls: [String; 2],
    },
    UnstableVersions,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UrlError {
    QueryOrFragment,
    NotBundle {
        /// The last part of the URL, where the name of a bundle belongs.
        last: String,
    },
    TwoVersions {
        versions: [String; 2],
    },
    PlainHttp,
    OtherScheme {
        scheme: String,
    },
}

impl From<PackageError> for Message {
    fn from(error: PackageError) -> Self {
        use PackageError as E;
        match error {
            E::Url { dependency, error } => url_error(&dependency, error),
            E::OlderThanNeeded {
                dependency,
                chain,
                needed,
            } => {
                let chain: Vec<_> = chain.iter().map(|name| format!("`{name}`")).collect();
                let needing = chain.last().expect("a package needs the dependency");
                let error = Self::new(format!(
                    "dependency `{dependency}` is older than {needing} needs"
                ));
                let error = if chain.len() > 2 {
                    error.note(format!("{needing} is reached by {}", chain.join(" → ")))
                } else {
                    error
                };
                error.help(format!("update the dependency: `{needed}`"))
            }
            E::TwoBundles {
                dependency,
                version,
                urls: [first, second],
            } => Self::new(format!(
                "dependency `{dependency}` has two bundles of version {version}"
            ))
            .note(format!("one is `{first}`"))
            .note(format!("the other is `{second}`"))
            .help("use the same URL in every package"),
            E::UnstableVersions => Self::new("these dependencies have no stable set of versions")
                .note("each choice of versions adds a package that needs another choice"),
        }
    }
}

fn url_error(dependency: &str, error: UrlError) -> Message {
    let needs_https = || Message::new(format!("dependency `{dependency}` needs an `https` URL"));
    match error {
        UrlError::QueryOrFragment => Message::new(format!(
            "dependency `{dependency}` has a query or fragment in its URL"
        ))
        .help("remove the `?` or `#` and what follows it"),
        UrlError::NotBundle { last } => Message::new(format!(
            "dependency `{dependency}` has no bundle at the end of its URL"
        ))
        .note(format!("`{last}` is not a hash followed by `.tar.zst`"))
        .help("end the URL with the file name that `faun bundle` writes"),
        UrlError::TwoVersions {
            versions: [first, second],
        } => Message::new(format!(
            "dependency `{dependency}` has two versions in its URL"
        ))
        .note(format!("they are `{first}` and `{second}`"))
        .help("use a URL that contains only the package's version"),
        UrlError::PlainHttp => needs_https().note("only `localhost` can use `http`"),
        UrlError::OtherScheme { scheme } => needs_https().note(format!("this one uses `{scheme}`")),
    }
}
