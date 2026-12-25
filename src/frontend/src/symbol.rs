//! Names stored as small numbers.
//!
//! The syntax tree stores a name as a range of the source. Resolution interns
//! each spelling once, and from then on each occurrence of the name takes four
//! bytes.

use rustc_hash::{FxBuildHasher, FxHashMap as HashMap};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::hash::BuildHasher;

/// An interned spelling. It is only valid with the [`Symbols`] that created it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Symbol(u32);

impl Symbol {
    #[must_use]
    pub(crate) fn index(self) -> usize {
        usize::try_from(self.0).expect("u32 fits usize")
    }
}

/// The spellings interned during one run of the frontend.
///
/// A snapshot stores only the spellings, in order. A symbol is its index in
/// that order, so interning them again gives the same symbols.
#[derive(Clone, Debug, Default)]
pub struct Symbols {
    names: Vec<Name>,
    /// The last name with each hash. [`Name::before`] leads to the others with
    /// the same hash.
    last: HashMap<u64, Symbol>,
}

#[derive(Clone, Debug)]
struct Name {
    text: Box<str>,
    spelling_start: usize,
    before: Option<Symbol>,
}

impl Name {
    fn new(text: Box<str>, before: Option<Symbol>) -> Self {
        // The prefix for the module ends at the last `$$`. Those bytes are
        // ASCII, so the split can't be inside a UTF-8 character.
        let spelling_start = text
            .as_bytes()
            .windows(2)
            .rposition(|pair| pair == b"$$")
            .map_or(0, |at| at + 2);
        Self {
            text,
            spelling_start,
            before,
        }
    }
}

impl Symbols {
    /// Return the existing identity for `text`, or insert it once.
    ///
    /// # Panics
    ///
    /// Panics after more than `u32::MAX` distinct names in one invocation.
    pub fn intern(&mut self, text: &str) -> Symbol {
        self.intern_text(text)
    }

    fn intern_text(&mut self, text: impl AsRef<str> + Into<Box<str>>) -> Symbol {
        let hash = hash(text.as_ref());
        if let Some(found) = self.lookup(hash, text.as_ref()) {
            return found;
        }
        let symbol = Symbol(u32::try_from(self.names.len()).expect("fewer than 2^32 symbols"));
        let before = self.last.insert(hash, symbol);
        self.names.push(Name::new(text.into(), before));
        symbol
    }

    #[must_use]
    pub fn text(&self, symbol: Symbol) -> &str {
        &self.names[symbol.index()].text
    }

    /// Returns a global's name as its program spells it. The full text starts
    /// with the identity of the module and `$$`, which resolution adds.
    #[must_use]
    pub fn spelling(&self, symbol: Symbol) -> &str {
        let name = &self.names[symbol.index()];
        &name.text[name.spelling_start..]
    }

    /// Compares two names in the order used for the fields of a record and the
    /// tags of a row.
    ///
    /// Names are compared by spelling, and then by the whole text if the
    /// spellings are equal. The order depends only on the names. A type is
    /// therefore laid out, compared and printed the same way whatever was
    /// interned first.
    #[must_use]
    pub fn order(&self, a: Symbol, b: Symbol) -> std::cmp::Ordering {
        self.spelling(a)
            .cmp(self.spelling(b))
            .then_with(|| self.text(a).cmp(self.text(b)))
    }

    /// Sorts `entries` by name, in the order of [`Self::order`].
    pub fn sort_named<T>(&self, entries: &mut [(Symbol, T)]) {
        entries.sort_by(|(a, _), (b, _)| self.order(*a, *b));
    }

    #[must_use]
    pub fn find(&self, text: &str) -> Option<Symbol> {
        self.lookup(hash(text), text)
    }

    fn lookup(&self, hash: u64, text: &str) -> Option<Symbol> {
        let last = self.last.get(&hash).copied();
        std::iter::successors(last, |symbol| self.names[symbol.index()].before)
            .find(|&symbol| self.text(symbol) == text)
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.names.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

impl Serialize for Symbols {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.names.iter().map(|name| &name.text))
    }
}

impl<'de> Deserialize<'de> for Symbols {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let names = Vec::<Box<str>>::deserialize(deserializer)?;
        let count = names.len();
        let mut symbols = Self {
            names: Vec::with_capacity(count),
            last: HashMap::with_capacity_and_hasher(count, FxBuildHasher),
        };
        for name in names {
            symbols.intern_text(name);
        }
        if symbols.len() != count {
            return Err(serde::de::Error::custom("a spelling is written twice"));
        }
        Ok(symbols)
    }
}

fn hash(text: &str) -> u64 {
    FxBuildHasher.hash_one(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interns_each_spelling_once() {
        let mut symbols = Symbols::default();
        let first = symbols.intern("Nat");
        let second = symbols.intern("Nat");
        assert_eq!(first, second);
        assert_eq!(symbols.len(), 1);
        assert_eq!(symbols.text(first), "Nat");
    }

    #[test]
    fn spelling_uses_the_last_module_separator() {
        let mut symbols = Symbols::default();
        for (text, spelling) in [
            ("plain", "plain"),
            ("a$b", "a$b"),
            ("α$$β$$γ", "γ"),
            ("a$$$b", "b"),
            ("end$$", ""),
        ] {
            let symbol = symbols.intern(text);
            assert_eq!(symbols.spelling(symbol), spelling);
            assert_eq!(symbols.text(symbol), text);
            assert_eq!(symbols.find(text), Some(symbol));
        }
    }

    #[test]
    fn snapshots_rebuild_spellings_and_preserve_order() {
        let mut symbols = Symbols::default();
        let left = symbols.intern("a$$field");
        let right = symbols.intern("b$$field");
        let names = vec!["a$$field", "b$$field"];
        let bytes = postcard::to_stdvec(&names).unwrap();
        assert_eq!(postcard::to_stdvec(&symbols).unwrap(), bytes);
        let restored: Symbols = postcard::from_bytes(&bytes).unwrap();
        assert_eq!(restored.spelling(left), restored.spelling(right));
        assert_eq!(restored.order(left, right), std::cmp::Ordering::Less);
        let duplicate = postcard::to_stdvec(&["x", "x"]).unwrap();
        assert!(postcard::from_bytes::<Symbols>(&duplicate).is_err());
    }

    /// Interning `y` first doesn't put it before `x`.
    #[test]
    fn sorts_symbols_by_name() {
        let mut symbols = Symbols::default();
        let y = symbols.intern("y");
        let x = symbols.intern("x");
        let mut fields = [(y, 1), (x, 0)];
        symbols.sort_named(&mut fields);
        assert_eq!(fields, [(x, 0), (y, 1)]);
        assert_eq!(symbols.order(y, x), std::cmp::Ordering::Greater);
    }
}
