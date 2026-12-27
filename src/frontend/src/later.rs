//! Parts of a snapshot that are decoded when something first needs them. A
//! program uses little of the library, so most parts never are.

use crate::Symbol;
use crate::check::Ty;
use rustc_hash::FxHashMap as HashMap;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Cow;
use std::cell::{Cell, OnceCell};
use std::ops::{Deref, DerefMut, Index};

thread_local! {
    static SNAPSHOT: Cell<&'static [u8]> = const { Cell::new(&[]) };
}

/// Decodes a whole snapshot. The parts left for later refer to its bytes.
pub(crate) fn read<T: Deserialize<'static>>(snapshot: &'static [u8]) -> postcard::Result<T> {
    SNAPSHOT.set(snapshot);
    Ty::in_snapshot(|| postcard::from_bytes(snapshot))
}

/// The same bytes without copying them, if they are in the last snapshot read.
fn stored(bytes: &[u8]) -> Cow<'static, [u8]> {
    let snapshot = SNAPSHOT.get();
    let start = bytes.as_ptr().addr().checked_sub(snapshot.as_ptr().addr());
    let within = start.and_then(|start| snapshot.get(start..start + bytes.len()));
    within.map_or_else(|| Cow::Owned(bytes.to_vec()), Cow::Borrowed)
}

fn encode<T: Serialize>(value: &T) -> Result<Vec<u8>, postcard::Error> {
    Ty::in_snapshot(|| postcard::to_allocvec(value))
}

fn decode<T: DeserializeOwned>(written: &[u8]) -> T {
    Ty::in_snapshot(|| postcard::from_bytes(written))
        .expect("the compiler that wrote a snapshot reads its parts")
}

/// A value that a snapshot stores as separate bytes.
#[derive(Clone)]
pub struct Later<T> {
    /// Empty if the value didn't come from a snapshot or may have been changed
    /// since.
    written: Cow<'static, [u8]>,
    /// Boxed, because most values in a snapshot are never read.
    read: OnceCell<Box<T>>,
}

impl<T: DeserializeOwned> Later<T> {
    pub(crate) fn is_read(&self) -> bool {
        self.read.get().is_some()
    }

    fn read(&self) -> &T {
        self.read.get_or_init(|| Box::new(decode(&self.written)))
    }
}

impl<T> From<T> for Later<T> {
    fn from(value: T) -> Self {
        Self {
            written: Cow::default(),
            read: OnceCell::from(Box::new(value)),
        }
    }
}

impl<T: Default> Default for Later<T> {
    fn default() -> Self {
        T::default().into()
    }
}

impl<T: DeserializeOwned> Deref for Later<T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.read()
    }
}

impl<T: DeserializeOwned> DerefMut for Later<T> {
    fn deref_mut(&mut self) -> &mut T {
        self.read();
        self.written = Cow::default();
        self.read.get_mut().expect("the value was just read")
    }
}

impl<'a, T: DeserializeOwned> IntoIterator for &'a Later<Vec<T>> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: DeserializeOwned + std::fmt::Debug> std::fmt::Debug for Later<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.read().fmt(f)
    }
}

impl<T: Serialize + DeserializeOwned> Serialize for Later<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if !self.written.is_empty() {
            return serializer.serialize_bytes(&self.written);
        }
        let written = encode(self.read()).map_err(serde::ser::Error::custom)?;
        serializer.serialize_bytes(&written)
    }
}

impl<'de, T> Deserialize<'de> for Later<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self {
            written: stored(<&[u8]>::deserialize(deserializer)?),
            read: OnceCell::new(),
        })
    }
}

/// A table by name whose entries from a snapshot are decoded one at a time.
#[derive(Clone)]
pub(crate) struct Table<V> {
    /// The entries that didn't come from the snapshot. They replace those that
    /// did.
    added: HashMap<Symbol, V>,
    /// Each name in the snapshot and where its value starts, in the order of
    /// the names.
    index: Vec<(Symbol, u32)>,
    written: Cow<'static, [u8]>,
    read: Vec<OnceCell<Box<V>>>,
}

impl<V> Default for Table<V> {
    fn default() -> Self {
        Self {
            added: HashMap::default(),
            index: Vec::new(),
            written: Cow::default(),
            read: Vec::new(),
        }
    }
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "a table is used like the `HashMap` that it replaces"
)]
impl<V: DeserializeOwned> Table<V> {
    fn value(&self, at: usize) -> &V {
        self.read[at].get_or_init(|| {
            let start = usize::try_from(self.index[at].1).expect("u32 fits usize");
            // A value says where it ends.
            Box::new(decode(&self.written[start..]))
        })
    }

    pub(crate) fn get(&self, name: &Symbol) -> Option<&V> {
        self.added.get(name).or_else(|| {
            let at = self.index.binary_search_by_key(name, |entry| entry.0);
            Some(self.value(at.ok()?))
        })
    }

    pub(crate) fn contains_key(&self, name: &Symbol) -> bool {
        self.added.contains_key(name)
            || self
                .index
                .binary_search_by_key(name, |entry| entry.0)
                .is_ok()
    }

    pub(crate) fn insert(&mut self, name: Symbol, value: V) {
        self.added.insert(name, value);
    }

    /// The value for a name to change.
    pub(crate) fn change(&mut self, name: Symbol) -> &mut V
    where
        V: Clone + Default,
    {
        if !self.added.contains_key(&name) {
            let value = self.get(&name).cloned().unwrap_or_default();
            self.added.insert(name, value);
        }
        self.added.get_mut(&name).expect("the value was just added")
    }

    /// Decodes every entry, to look at or change them all.
    pub(crate) fn all(&mut self) -> &mut HashMap<Symbol, V> {
        for at in 0..self.index.len() {
            self.value(at);
        }
        let entries = std::mem::take(&mut self.index).into_iter();
        for ((name, _), value) in entries.zip(std::mem::take(&mut self.read)) {
            let value = value.into_inner().expect("the entry was just decoded");
            self.added.entry(name).or_insert(*value);
        }
        self.written = Cow::default();
        &mut self.added
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Symbol, &V)> {
        let written = (self.index.iter().enumerate())
            .filter(|(_, (name, _))| !self.added.contains_key(name))
            .map(|(at, (name, _))| (name, self.value(at)));
        self.added.iter().chain(written)
    }

    /// The names, without decoding their values.
    pub(crate) fn names(&self) -> impl Iterator<Item = &Symbol> {
        let written = self.index.iter().map(|(name, _)| name);
        let written = written.filter(|name| !self.added.contains_key(name));
        self.added.keys().chain(written)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }

    pub(crate) fn len(&self) -> usize {
        self.iter().count()
    }
}

impl<V: DeserializeOwned> Index<&Symbol> for Table<V> {
    type Output = V;

    fn index(&self, name: &Symbol) -> &V {
        self.get(name).expect("a name in the table")
    }
}

impl<V: DeserializeOwned> Extend<(Symbol, V)> for Table<V> {
    fn extend<I: IntoIterator<Item = (Symbol, V)>>(&mut self, entries: I) {
        self.added.extend(entries);
    }
}

impl<V: Serialize + DeserializeOwned> Serialize for Table<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut index = Vec::new();
        let mut written = Vec::new();
        let mut entries: Vec<_> = self.iter().collect();
        entries.sort_unstable_by_key(|(name, _)| **name);
        for (name, value) in entries {
            let start = u32::try_from(written.len()).expect("a snapshot is small");
            index.push((*name, start));
            written.extend(encode(value).map_err(serde::ser::Error::custom)?);
        }
        (index, Bytes(&written)).serialize(serializer)
    }
}

impl<'de, V> Deserialize<'de> for Table<V> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (index, written) = <(Vec<(Symbol, u32)>, &[u8])>::deserialize(deserializer)?;
        Ok(Self {
            added: HashMap::default(),
            read: std::iter::repeat_with(OnceCell::new)
                .take(index.len())
                .collect(),
            index,
            written: stored(written),
        })
    }
}

/// Bytes that are written and read whole, not one at a time.
pub(crate) struct Bytes<'a>(pub(crate) &'a [u8]);

impl Serialize for Bytes<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::{Later, Table};
    use crate::symbol::Symbols;

    #[test]
    fn decodes_only_what_is_needed() {
        let mut symbols = Symbols::default();
        let [a, b, c] = ["a", "b", "c"].map(|name| symbols.intern(name));
        let mut table = Table::<Vec<u32>>::default();
        table.insert(b, vec![2]);
        table.insert(a, vec![1]);
        let bytes = postcard::to_allocvec(&table).unwrap();
        let mut read: Table<Vec<u32>> = postcard::from_bytes(&bytes).unwrap();
        assert_eq!((read.get(&b), read.get(&c)), (Some(&vec![2]), None));
        assert!(read.read[0].get().is_none());
        read.change(b).push(3);
        read.insert(c, vec![4]);
        assert_eq!((read.len(), &read[&b]), (3, &vec![2, 3]));
        read.all().retain(|name, _| *name != a);
        assert!(!read.contains_key(&a));
        assert_eq!(read[&b], [2, 3]);
    }

    #[test]
    fn writes_what_it_read() {
        let mut later = Later::from(vec![1, 2]);
        let bytes = postcard::to_allocvec(&later).unwrap();
        let mut read: Later<Vec<i32>> = postcard::from_bytes(&bytes).unwrap();
        assert!(!read.is_read());
        assert_eq!(postcard::to_allocvec(&read).unwrap(), bytes);
        read.push(3);
        later.push(3);
        assert_eq!(*read, *later);
        assert_ne!(postcard::to_allocvec(&read).unwrap(), bytes);
    }
}
