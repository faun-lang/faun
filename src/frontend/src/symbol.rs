//! Compact names used after source resolution.
//!
//! Parsed names remain spans. Crossing into resolved syntax interns each
//! spelling once and stores this four-byte identity instead of allocating it
//! again at every occurrence.

use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// An interned spelling owned by one [`Symbols`] collection.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Symbol(u32);

impl Symbol {
    #[must_use]
    pub(crate) fn index(self) -> usize {
        usize::try_from(self.0).expect("u32 fits usize")
    }
}

/// Own interned spellings for one frontend invocation.
///
/// A snapshot writes the spellings alone, in order, since a symbol is its
/// index, and reading them back interns each again.
#[derive(Clone, Debug, Default)]
pub struct Symbols {
    names: Vec<Name>,
    buckets: HashMap<u64, Vec<Symbol>>,
}

#[derive(Clone, Debug)]
struct Name {
    text: Box<str>,
    spelling_start: usize,
}

impl Name {
    fn new(text: Box<str>) -> Self {
        // A module prefix ends at the last separator. Its ASCII bytes
        // cannot split a UTF-8 character.
        let spelling_start = text
            .as_bytes()
            .windows(2)
            .rposition(|pair| pair == b"$$")
            .map_or(0, |at| at + 2);
        Self {
            text,
            spelling_start,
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
        let hash = hash(text.as_ref().as_bytes());
        if let Some(found) = self.lookup(hash, text.as_ref()) {
            return found;
        }
        let symbol = Symbol(u32::try_from(self.names.len()).expect("fewer than 2^32 symbols"));
        self.names.push(Name::new(text.into()));
        self.buckets.entry(hash).or_default().push(symbol);
        symbol
    }

    #[must_use]
    pub fn text(&self, symbol: Symbol) -> &str {
        &self.names[symbol.index()].text
    }

    /// A global's name as its program spells it: its text without the
    /// module identity resolution prefixes it with, `$$`.
    #[must_use]
    pub fn spelling(&self, symbol: Symbol) -> &str {
        let name = &self.names[symbol.index()];
        &name.text[name.spelling_start..]
    }

    /// The order a record's fields and a tag row's tags are kept in
    /// wherever it shows: by how the program spells them, and by the whole
    /// text where two spellings are the same. It is fixed by the names
    /// alone, so a type is laid out, compared and printed alike whatever
    /// else the compilation interned first.
    #[must_use]
    pub fn order(&self, a: Symbol, b: Symbol) -> std::cmp::Ordering {
        self.spelling(a)
            .cmp(self.spelling(b))
            .then_with(|| self.text(a).cmp(self.text(b)))
    }

    /// `entries` in [`Self::order`] of their names.
    pub fn sort_named<T>(&self, entries: &mut [(Symbol, T)]) {
        entries.sort_by(|(a, _), (b, _)| self.order(*a, *b));
    }

    #[must_use]
    pub fn find(&self, text: &str) -> Option<Symbol> {
        self.lookup(hash(text.as_bytes()), text)
    }

    fn lookup(&self, hash: u64, text: &str) -> Option<Symbol> {
        self.buckets
            .get(&hash)?
            .iter()
            .copied()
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
            buckets: HashMap::default(),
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

// A fixed hash avoids per-invocation random state and stores each spelling only
// in the indexed pool. Full string comparison in a hash bucket remains the
// authority, so collisions do not change identity.
fn hash(bytes: &[u8]) -> u64 {
    let mut value = 0xcbf2_9ce4_8422_2325u64;
    for &byte in bytes {
        value ^= u64::from(byte);
        value = value.wrapping_mul(0x0000_0100_0000_01b3);
    }
    value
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

    /// Names are ordered by their spelling, not by when each was first
    /// seen.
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
