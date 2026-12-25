//! Typed pools. Each pool has its own four-byte index type, so an index into
//! one pool can't be used with another.
//!
//! A list that belongs to an entry, such as a call's arguments, is a [`Range`]
//! of a shared pool. This saves an allocation per list.

/// Declares ID types, each a `u32` in a struct. `; at $vis` sets the visibility
/// of the constructor, so a module can prevent others from creating IDs.
#[doc(hidden)]
#[macro_export]
macro_rules! __index {
    ($vis:vis $($name:ident),+ ; at $at:vis) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis struct $name($at u32);

        impl $crate::index::Id for $name {
            #[inline]
            fn at(index: usize) -> Self { Self::at(index) }
            #[inline]
            fn index(self) -> usize { self.index() }
        }

        impl $name {
            /// # Panics
            ///
            /// If `index` doesn't fit in `u32`.
            #[inline]
            #[must_use]
            $at fn at(index: usize) -> Self {
                Self(u32::try_from(index).expect("a program within 4G of these"))
            }

            #[inline]
            #[must_use]
            $vis fn index(self) -> usize {
                usize::try_from(self.0).expect("an index that fits a pointer")
            }
        }
    )+};
    ($vis:vis $($name:ident),+ $(,)?) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis struct $name($vis u32);

        impl $crate::index::Id for $name {
            #[inline]
            fn at(index: usize) -> Self { Self::at(index) }
            #[inline]
            fn index(self) -> usize { self.index() }
        }

        impl $name {
            /// # Panics
            ///
            /// If `index` doesn't fit in `u32`.
            #[inline]
            #[must_use]
            $vis fn at(index: usize) -> Self {
                Self(u32::try_from(index).expect("a program within 4G of these"))
            }

            #[inline]
            #[must_use]
            $vis fn index(self) -> usize {
                usize::try_from(self.0).expect("an index that fits a pointer")
            }
        }
    )+};
}

pub use crate::__index as index;

/// A typed index into a [`Pool`]. `Self::at(i).index()` must return `i`, and
/// `at` must panic if the type can't represent `i`.
pub trait Id: Copy {
    fn at(index: usize) -> Self;
    fn index(self) -> usize;
}

/// Values stored by ID. Adding a value doesn't change existing IDs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool<I, T> {
    entries: Vec<T>,
    id: std::marker::PhantomData<fn() -> I>,
}

impl<I, T> Default for Pool<I, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            id: std::marker::PhantomData,
        }
    }
}

impl<I: Id, T> FromIterator<T> for Pool<I, T> {
    fn from_iter<V: IntoIterator<Item = T>>(values: V) -> Self {
        let values = values.into_iter();
        let mut pool = Self::with_capacity(values.size_hint().0);
        for value in values {
            pool.push(value);
        }
        pool
    }
}

impl<I: Id, T> Pool<I, T> {
    /// Removes every entry, which invalidates the pool's IDs. The allocation is
    /// kept for reuse.
    pub fn clear(&mut self) {
        self.entries.clear();
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            ..Self::default()
        }
    }

    /// Keeps only the entries that pass `keep`. The IDs of the entries after a
    /// removed one change.
    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.entries.retain(keep);
    }

    pub fn push(&mut self, value: T) -> I {
        // This panics if the pool is full, before the value is added.
        let id = I::at(self.entries.len());
        self.entries.push(value);
        id
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: I) -> Option<&T> {
        self.entries.get(id.index())
    }

    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        &self.entries
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.entries.iter()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.entries.iter_mut()
    }

    pub fn position(&self, predicate: impl FnMut(&T) -> bool) -> Option<I> {
        self.entries.iter().position(predicate).map(I::at)
    }

    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
        self.entries
            .iter()
            .enumerate()
            .map(|(at, value)| (I::at(at), value))
    }

    /// Returns the IDs that exist now, without borrowing the pool. The caller
    /// can add entries while it iterates.
    pub fn ids(&self) -> impl DoubleEndedIterator<Item = I> + ExactSizeIterator + use<I, T> {
        (0..self.entries.len()).map(I::at)
    }
}

impl<I: Id, T> std::ops::Index<I> for Pool<I, T> {
    type Output = T;
    fn index(&self, id: I) -> &T {
        &self.entries[id.index()]
    }
}

impl<I: Id, T> std::ops::IndexMut<I> for Pool<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.entries[id.index()]
    }
}

impl<I, T> IntoIterator for Pool<I, T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a, I, T> IntoIterator for &'a Pool<I, T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter()
    }
}

impl<'a, I, T> IntoIterator for &'a mut Pool<I, T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter_mut()
    }
}

/// A set of IDs, stored as one bit per possible ID.
pub struct BitSet<I> {
    words: Vec<u64>,
    id: std::marker::PhantomData<fn() -> I>,
}

impl<I> Clone for BitSet<I> {
    fn clone(&self) -> Self {
        Self {
            words: self.words.clone(),
            id: std::marker::PhantomData,
        }
    }

    fn clone_from(&mut self, source: &Self) {
        self.words.clone_from(&source.words);
    }
}

impl<I> PartialEq for BitSet<I> {
    fn eq(&self, other: &Self) -> bool {
        self.words == other.words
    }
}

impl<I> Eq for BitSet<I> {}

impl<I: Id + std::fmt::Debug> std::fmt::Debug for BitSet<I> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<I: Id> BitSet<I> {
    #[must_use]
    pub fn new(bound: usize) -> Self {
        Self {
            words: vec![0; bound.div_ceil(64)],
            id: std::marker::PhantomData,
        }
    }

    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`], rounded up to a
    /// multiple of 64.
    pub fn insert(&mut self, id: I) {
        let (word, bit) = Self::locate(id);
        self.words[word] |= bit;
    }

    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`], rounded up to a
    /// multiple of 64.
    pub fn remove(&mut self, id: I) {
        let (word, bit) = Self::locate(id);
        self.words[word] &= !bit;
    }

    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`], rounded up to a
    /// multiple of 64.
    #[must_use]
    pub fn contains(&self, id: I) -> bool {
        let (word, bit) = Self::locate(id);
        self.words[word] & bit != 0
    }

    /// # Panics
    ///
    /// If the bounds of the two sets differ after rounding up to a multiple of
    /// 64.
    pub fn union_with(&mut self, other: &Self) {
        assert_eq!(self.words.len(), other.words.len(), "sets over one bound");
        for (stored, &added) in self.words.iter_mut().zip(&other.words) {
            *stored |= added;
        }
    }

    /// Removes every member that is not in `other`.
    ///
    /// # Panics
    ///
    /// If the bounds of the two sets differ after rounding up to a multiple of
    /// 64.
    pub fn intersect_with(&mut self, other: &Self) {
        assert_eq!(self.words.len(), other.words.len(), "sets over one bound");
        for (stored, &kept) in self.words.iter_mut().zip(&other.words) {
            *stored &= kept;
        }
    }

    /// # Panics
    ///
    /// If the bounds of the two sets differ after rounding up to a multiple of
    /// 64.
    pub fn subtract(&mut self, other: &Self) {
        assert_eq!(self.words.len(), other.words.len(), "sets over one bound");
        for (stored, &removed) in self.words.iter_mut().zip(&other.words) {
            *stored &= !removed;
        }
    }

    /// Returns the members in ascending order.
    ///
    /// # Panics
    ///
    /// Never, because every member was inserted as an `I`.
    pub fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.words.iter().enumerate().flat_map(|(at, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                (rest != 0).then(|| {
                    let bit = rest.trailing_zeros();
                    rest &= rest - 1;
                    I::at(at * 64 + usize::try_from(bit).expect("a bit within a word"))
                })
            })
        })
    }

    fn locate(id: I) -> (usize, u64) {
        let index = id.index();
        (index / 64, 1 << (index % 64))
    }
}

/// A set of IDs that takes time proportional to its members to iterate, however
/// large its bound is.
#[derive(Clone, Debug)]
pub struct SparseSet<I> {
    dense: Vec<I>,
    /// The position in `dense` of each member. The entry of an ID that isn't a
    /// member can be stale, so `contains` also checks `dense`.
    sparse: Vec<u32>,
}

impl<I: Id> SparseSet<I> {
    #[must_use]
    pub fn new(bound: usize) -> Self {
        Self {
            dense: Vec::new(),
            sparse: vec![0; bound],
        }
    }

    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`], or the set
    /// already has 2^32 members.
    pub fn insert(&mut self, id: I) {
        if !self.contains(id) {
            self.sparse[id.index()] =
                u32::try_from(self.dense.len()).expect("fewer than 2^32 members");
            self.dense.push(id);
        }
    }

    /// Removes `id` by moving the last member into its position.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`].
    pub fn remove(&mut self, id: I) {
        if !self.contains(id) {
            return;
        }
        let at = usize::try_from(self.sparse[id.index()]).expect("u32 fits usize");
        let last = self.dense.pop().expect("a member is there");
        if last.index() != id.index() {
            self.dense[at] = last;
            self.sparse[last.index()] = self.sparse[id.index()];
        }
    }

    /// # Panics
    ///
    /// If `id` is at or past the bound given to [`Self::new`].
    #[must_use]
    pub fn contains(&self, id: I) -> bool {
        let at = usize::try_from(self.sparse[id.index()]).expect("u32 fits usize");
        self.dense
            .get(at)
            .is_some_and(|stored| stored.index() == id.index())
    }

    pub fn clear(&mut self) {
        self.dense.clear();
    }

    /// # Panics
    ///
    /// If [`Self::insert`] panics for one of `ids`.
    pub fn extend(&mut self, ids: impl IntoIterator<Item = I>) {
        for id in ids {
            self.insert(id);
        }
    }

    /// Returns the members in no particular order.
    #[must_use]
    pub fn members(&self) -> &[I] {
        &self.dense
    }
}

/// Appends `values` to `pool` and returns their range. The range of an empty
/// list starts at the end of the pool.
///
/// # Panics
///
/// If the start or the length doesn't fit in `u32`, or cloning a value panics.
pub fn append_range<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}

/// A run of consecutive entries in a pool.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Range {
    start: u32,
    len: u32,
}

impl Range {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// # Panics
    ///
    /// If `start` or `len` doesn't fit in `u32`.
    #[must_use]
    #[inline]
    pub fn of(start: usize, len: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("a pool within 4G"),
            len: u32::try_from(len).expect("a run within 4G"),
        }
    }

    /// # Panics
    ///
    /// Only on a machine with pointers of fewer than 32 bits.
    #[must_use]
    #[inline]
    pub fn len(self) -> usize {
        usize::try_from(self.len).expect("a length that fits a pointer")
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[must_use]
    pub const fn start(self) -> u32 {
        self.start
    }

    /// # Panics
    ///
    /// Only on a machine with pointers of fewer than 32 bits.
    #[must_use]
    #[inline]
    pub fn range(self) -> std::ops::Range<usize> {
        let start = usize::try_from(self.start).expect("an index that fits a pointer");
        start..start + self.len()
    }
}

#[cfg(test)]
mod tests {
    use super::{BitSet, index};

    index!(Probe);

    #[test]
    fn iterates_set_bits_in_order() {
        let mut set = BitSet::new(130);
        for at in [129, 0, 64, 63, 1] {
            set.insert(Probe::at(at));
        }
        set.remove(Probe::at(1));
        assert!(set.contains(Probe::at(63)) && !set.contains(Probe::at(1)));
        let members: Vec<_> = set.iter().map(Probe::index).collect();
        assert_eq!(members, [0, 63, 64, 129]);

        let mut other = BitSet::new(130);
        other.insert(Probe::at(64));
        other.insert(Probe::at(100));
        set.subtract(&other);
        set.union_with(&BitSet::new(130));
        let members: Vec<_> = set.iter().map(Probe::index).collect();
        assert_eq!(members, [0, 63, 129]);
    }
}
