//! Own source text for parsed modules and diagnostics.
//!
//! Each parsed module stores its source identity once. Individual spans are
//! byte ranges.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::path::{Path, PathBuf};

use super::ast::Span;

/// Identifies a source in [`Sources`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SourceId(u32);

impl Default for SourceId {
    fn default() -> Self {
        Self::DETACHED
    }
}

impl SourceId {
    /// Reserved for syntax parsed outside a source collection.
    pub const DETACHED: Self = Self(u32::MAX);

    #[must_use]
    fn index(self) -> Option<usize> {
        (self != Self::DETACHED).then(|| usize::try_from(self.0).expect("u32 fits usize"))
    }
}

#[derive(Clone, Debug)]
pub struct Source {
    name: PathBuf,
    text: String,
}

impl Source {
    #[must_use]
    pub fn name(&self) -> &Path {
        &self.name
    }

    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Read the text covered by a span.
    ///
    /// # Panics
    /// Panics if the span cannot index this source.
    #[must_use]
    pub fn get(&self, span: Span) -> &str {
        span.text(&self.text)
    }
}

/// Store source text for one frontend invocation.
///
/// Snapshots serialize built-in library sources by name and reload their text
/// from the library.
#[derive(Clone, Debug, Default)]
pub struct Sources {
    files: Vec<Source>,
}

impl Sources {
    /// Insert a source and return its identity.
    ///
    /// # Panics
    /// Panics when the next identity reaches `u32::MAX`, which is reserved for
    /// detached syntax.
    pub fn add(&mut self, name: impl Into<PathBuf>, text: impl Into<String>) -> SourceId {
        let raw = u32::try_from(self.files.len()).expect("fewer than 2^32 source files");
        assert_ne!(raw, u32::MAX, "the detached source ID stays reserved");
        let id = SourceId(raw);
        self.files.push(Source {
            name: name.into(),
            text: text.into(),
        });
        id
    }

    #[must_use]
    pub fn get(&self, id: SourceId) -> Option<&Source> {
        id.index().and_then(|index| self.files.get(index))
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
        serializer.collect_seq(self.files.iter().map(|file| &file.name))
    }
}

impl<'de> Deserialize<'de> for Sources {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let names = Vec::<PathBuf>::deserialize(deserializer)?;
        let mut sources = Self::default();
        for name in names {
            let text = crate::standard::shown(&name).ok_or_else(|| {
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
