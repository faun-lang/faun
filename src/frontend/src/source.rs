//! Own source text for parsed modules and diagnostics.
//!
//! Each parsed module stores its source identity once. Individual spans are
//! byte ranges.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Cow;
use std::path::PathBuf;
use std::sync::Arc;

pub use faun_diagnostics::{Source, SourceId};

/// Store source text for one frontend invocation.
///
/// Snapshots serialize built-in library sources by name and reload their text
/// from the library.
#[derive(Clone, Debug, Default)]
pub struct Sources {
    // Loading an import extends the collection while diagnostics still
    // need the importing file.
    files: Vec<Arc<Source>>,
}

impl Sources {
    /// Insert a source and return its identity.
    ///
    /// # Panics
    /// Panics when the next identity reaches `u32::MAX`, which is reserved for
    /// detached syntax.
    pub fn add(
        &mut self,
        name: impl Into<PathBuf>,
        text: impl Into<Cow<'static, str>>,
    ) -> SourceId {
        self.insert(name.into(), text.into()).id()
    }

    pub(crate) fn insert(&mut self, name: PathBuf, text: Cow<'static, str>) -> Arc<Source> {
        let raw = u32::try_from(self.files.len()).expect("fewer than 2^32 source files");
        assert_ne!(raw, u32::MAX, "the detached source ID stays reserved");
        let file = Arc::new(Source::new(SourceId::new(raw), name, text));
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
            sources.add(name, text);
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
