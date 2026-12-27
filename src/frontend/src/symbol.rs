//! Names stored as small numbers.
//!
//! The syntax tree stores a name as a range of the source. Resolution interns
//! each spelling once, and from then on each occurrence of the name takes four
//! bytes.

use crate::later::Bytes;
use rustc_hash::FxBuildHasher;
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
/// A snapshot stores the arrays as they are, so reading it copies them and
/// hashes nothing. A symbol is its index in `names`.
#[derive(Clone, Debug, Default)]
pub struct Symbols {
    /// Every name, one after another.
    texts: String,
    names: Vec<Name>,
    /// A hash table of names. A slot holds a symbol's index plus one, or zero.
    /// The length is a power of two, and at least a quarter of it is zero.
    slots: Vec<u32>,
}

#[derive(Clone, Copy, Debug)]
struct Name {
    /// Where the text ends in [`Symbols::texts`]. It starts where the one before
    /// ends.
    end: u32,
    spelling_start: u32,
    hash: u32,
}

impl Name {
    fn new(text: &str, end: u32, hash: u32) -> Self {
        // The prefix for the module ends at the last `$$`. Those bytes are
        // ASCII, so the split can't be inside a UTF-8 character.
        let mut pairs = text.as_bytes().windows(2);
        let prefix = pairs.rposition(|pair| pair == b"$$").map_or(0, |at| at + 2);
        let prefix = u32::try_from(prefix).expect("a name is shorter than all names");
        Self {
            end,
            spelling_start: end - length(text) + prefix,
            hash,
        }
    }
}

fn index(n: u32) -> usize {
    usize::try_from(n).expect("u32 fits usize")
}

fn length(text: &str) -> u32 {
    u32::try_from(text.len()).expect("the names have fewer than 2^32 bytes")
}

impl Symbols {
    /// Return the existing identity for `text`, or insert it once.
    ///
    /// # Panics
    ///
    /// Panics if the names of one invocation have more than `u32::MAX` bytes.
    pub fn intern(&mut self, text: &str) -> Symbol {
        if 4 * (self.names.len() + 1) > 3 * self.slots.len() {
            self.grow();
        }
        let hash = hash(text);
        let slot = match self.probe(hash, text) {
            Ok(found) => return found,
            Err(slot) => slot,
        };
        self.texts.push_str(text);
        self.names.push(Name::new(text, length(&self.texts), hash));
        let count = u32::try_from(self.names.len()).expect("fewer than 2^32 symbols");
        self.slots[slot] = count;
        Symbol(count - 1)
    }

    fn grow(&mut self) {
        self.slots = vec![0; (2 * self.slots.len()).max(64)];
        for (name, count) in self.names.iter().zip(1..) {
            let mut slot = self.first_slot(name.hash);
            while self.slots[slot] != 0 {
                slot = (slot + 1) & (self.slots.len() - 1);
            }
            self.slots[slot] = count;
        }
    }

    fn first_slot(&self, hash: u32) -> usize {
        index(hash) & (self.slots.len() - 1)
    }

    /// The symbol of a name, or the slot for a new one.
    fn probe(&self, hash: u32, text: &str) -> Result<Symbol, usize> {
        let mut slot = self.first_slot(hash);
        while let Some(at) = self.slots[slot].checked_sub(1) {
            let symbol = Symbol(at);
            if self.names[symbol.index()].hash == hash && self.text(symbol) == text {
                return Ok(symbol);
            }
            slot = (slot + 1) & (self.slots.len() - 1);
        }
        Err(slot)
    }

    #[must_use]
    pub fn text(&self, symbol: Symbol) -> &str {
        let at = symbol.index();
        let start = at.checked_sub(1).map_or(0, |before| self.names[before].end);
        &self.texts[index(start)..index(self.names[at].end)]
    }

    /// Returns a global's name as its program spells it. The full text starts
    /// with the identity of the module and `$$`, which resolution adds.
    #[must_use]
    pub fn spelling(&self, symbol: Symbol) -> &str {
        let name = &self.names[symbol.index()];
        &self.texts[index(name.spelling_start)..index(name.end)]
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
        if self.slots.is_empty() {
            return None;
        }
        self.probe(hash(text), text).ok()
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
        let names = self.names.iter();
        let names = names.flat_map(|name| [name.end, name.spelling_start, name.hash]);
        let [names, slots] = [names.collect(), self.slots.clone()].map(|words: Vec<u32>| {
            let bytes: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            bytes
        });
        (&self.texts, Bytes(&names), Bytes(&slots)).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Symbols {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (written, names, slots) = <(&str, &[u8], &[u8])>::deserialize(deserializer)?;
        // A program adds names of its own.
        let mut texts = String::with_capacity(written.len() * 5 / 4);
        texts.push_str(written);
        let (names, _) = names.as_chunks::<12>();
        let mut read = Vec::with_capacity(names.len() * 5 / 4);
        read.extend(
            names
                .iter()
                .map(|&[a, b, c, d, e, f, g, h, i, j, k, l]| Name {
                    end: u32::from_le_bytes([a, b, c, d]),
                    spelling_start: u32::from_le_bytes([e, f, g, h]),
                    hash: u32::from_le_bytes([i, j, k, l]),
                }),
        );
        let slots = slots.as_chunks().0.iter().copied();
        Ok(Self {
            texts,
            names: read,
            slots: slots.map(u32::from_le_bytes).collect(),
        })
    }
}

fn hash(text: &str) -> u32 {
    let hash = FxBuildHasher.hash_one(text);
    u32::try_from(hash >> 32).expect("the high half of a hash")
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
    fn snapshots_preserve_spellings_and_order() {
        let mut symbols = Symbols::default();
        let left = symbols.intern("a$$field");
        let right = symbols.intern("b$$field");
        let bytes = postcard::to_stdvec(&symbols).unwrap();
        let restored: Symbols = postcard::from_bytes(&bytes).unwrap();
        assert_eq!(restored.spelling(left), restored.spelling(right));
        assert_eq!(restored.order(left, right), std::cmp::Ordering::Less);
        assert_eq!(restored.find("b$$field"), Some(right));
        assert_eq!(postcard::to_stdvec(&restored).unwrap(), bytes);
    }

    #[test]
    fn finds_every_name_after_growing() {
        let mut symbols = Symbols::default();
        assert_eq!(symbols.find("0"), None);
        let names: Vec<_> = (0..1000).map(|n| n.to_string()).collect();
        let interned: Vec<_> = names.iter().map(|name| symbols.intern(name)).collect();
        for (name, symbol) in names.iter().zip(interned) {
            assert_eq!(
                (symbols.find(name), symbols.text(symbol)),
                (Some(symbol), &**name)
            );
        }
        assert_eq!(symbols.find("1000"), None);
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
