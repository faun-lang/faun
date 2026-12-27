//! Source text, and places in it.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

/// Some editors write this character at the start of a UTF-8 file. The lexer
/// skips it there and rejects it anywhere else.
pub const BYTE_ORDER_MARK: char = '\u{feff}';

/// A half-open byte range in one source file.
#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize,
)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    /// Creates the span from byte `start` to byte `end`.
    ///
    /// # Panics
    ///
    /// Panics if either offset is past 4 GiB.
    #[must_use]
    pub fn new(start: usize, end: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("source is smaller than 4 GiB"),
            end: u32::try_from(end).expect("source is smaller than 4 GiB"),
        }
    }

    /// Returns the source text this span covers.
    ///
    /// # Panics
    ///
    /// Panics if the span did not come from `source`.
    #[must_use]
    #[inline]
    pub fn text(self, source: &str) -> &str {
        let start = usize::try_from(self.start).expect("u32 fits usize");
        let end = usize::try_from(self.end).expect("u32 fits usize");
        &source[start..end]
    }

    #[must_use]
    pub const fn contains(self, part: Self) -> bool {
        self.start <= part.start && part.end <= self.end
    }

    #[must_use]
    pub const fn through(self, end: Self) -> Self {
        Self {
            start: self.start,
            end: end.end,
        }
    }
}

/// Identifies a module of the program being compiled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ModuleId(u32);

impl ModuleId {
    #[must_use]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// # Panics
    /// Panics on a target whose `usize` is smaller than a `u32`.
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.0).expect("u32 fits usize")
    }
}

/// Identifies a source in the collection that contains it.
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
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// # Panics
    /// Panics on a target whose `usize` is smaller than a `u32`.
    #[must_use]
    pub fn index(self) -> Option<usize> {
        (self != Self::DETACHED).then(|| usize::try_from(self.0).expect("u32 fits usize"))
    }
}

#[derive(Clone, Debug)]
pub struct Source {
    id: SourceId,
    name: PathBuf,
    text: Cow<'static, str>,
}

impl Source {
    #[must_use]
    pub const fn new(id: SourceId, name: PathBuf, text: String) -> Self {
        Self::with_text(id, name, Cow::Owned(text))
    }

    /// Built-in sources can refer directly to the embedded library text.
    #[must_use]
    pub const fn with_text(id: SourceId, name: PathBuf, text: Cow<'static, str>) -> Self {
        Self { id, name, text }
    }

    #[must_use]
    pub fn detached(name: &Path, text: String) -> Self {
        Self::new(SourceId::DETACHED, name.to_owned(), text)
    }

    #[must_use]
    pub fn into_text(self) -> String {
        self.text.into_owned()
    }

    #[must_use]
    pub const fn id(&self) -> SourceId {
        self.id
    }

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
