//! Source text for parsed modules and diagnostics.
//!
//! A parsed module stores the identity of its source once, so each span in it
//! is only a range of bytes.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Cow;
use std::path::PathBuf;
use std::sync::Arc;

pub use faun_diagnostics::{Source, SourceId};

/// The source files of one run of the frontend.
///
/// A snapshot stores only the names of the library's files. Their text is read
/// from the built-in library when the snapshot is loaded.
#[derive(Clone, Debug, Default)]
pub struct Sources {
    // Shared, because loading an import adds files while diagnostics still need
    // the file with the import.
    files: Vec<Arc<Source>>,
}

impl Sources {
    /// Adds a source and returns its identity.
    ///
    /// # Panics
    /// Panics when the next identity reaches `u32::MAX`, which is reserved for
    /// detached syntax.
    pub fn add(&mut self, name: impl Into<PathBuf>, text: impl Into<String>) -> SourceId {
        self.insert(name.into(), text.into()).id()
    }

    pub(crate) fn insert(&mut self, name: PathBuf, text: String) -> Arc<Source> {
        self.store(name, Cow::Owned(text))
    }

    fn store(&mut self, name: PathBuf, text: Cow<'static, str>) -> Arc<Source> {
        let raw = u32::try_from(self.files.len()).expect("fewer than 2^32 source files");
        assert_ne!(raw, u32::MAX, "the detached source ID stays reserved");
        let file = Arc::new(Source::with_text(SourceId::new(raw), name, text));
        self.files.push(Arc::clone(&file));
        file
    }

    #[must_use]
    pub fn get(&self, id: SourceId) -> Option<&Source> {
        self.files.get(id.index()?).map(AsRef::as_ref)
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.files.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

impl Serialize for Sources {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.files.iter().map(|file| file.name()))
    }
}

impl<'de> Deserialize<'de> for Sources {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let names = Vec::<PathBuf>::deserialize(deserializer)?;
        let mut sources = Self::default();
        for name in names {
            let text = crate::standard::built_in_shown(&name).ok_or_else(|| {
                serde::de::Error::custom(format!("`{}` is not built in", name.display()))
            })?;
            sources.store(name, Cow::Borrowed(text));
        }
        Ok(sources)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Span;

    #[test]
    fn shares_the_importing_source_while_loading_imports() {
        let mut sources = Sources::default();
        let file = sources.insert("main.fn".into(), "import math".into());
        sources.add("math.fn", "pi = 3.14");
        let stored = sources.get(file.id()).unwrap();
        assert!(std::ptr::eq(stored, file.as_ref()));
        assert_eq!(stored.text(), "import math");
    }

    #[test]
    fn distinguishes_equal_source_ranges() {
        let mut sources = Sources::default();
        let first = sources.add("first.fn", "Alpha");
        let second = sources.add("second.fn", "Bravo");
        let span = Span::new(0, 5);
        assert_eq!(sources.get(first).unwrap().get(span), "Alpha");
        assert_eq!(sources.get(second).unwrap().get(span), "Bravo");
    }
}
