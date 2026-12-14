//! Store compiler entities in flat pools addressed by four-byte typed indices.
//!
//! Separate index types prevent cross-pool access. Contiguous ranges avoid
//! allocating each argument list separately.

/// The optional `at` visibility restricts who can create an ID.
#[doc(hidden)]
#[macro_export]
macro_rules! __index {
    ($vis:vis $($name:ident),+ ; at $at:vis) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis struct $name($at u32);

        impl $crate::index::Id for $name {
            fn at(index: usize) -> Self { Self::at(index) }
            fn index(self) -> usize { self.index() }
        }

        impl $name {
            /// # Panics
            ///
            /// If the program outgrew the four billion of these it may have.
            #[must_use]
            $at fn at(index: usize) -> Self {
                Self(u32::try_from(index).expect("a program within 4G of these"))
            }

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
            fn at(index: usize) -> Self { Self::at(index) }
            fn index(self) -> usize { self.index() }
        }

        impl $name {
            /// # Panics
            ///
            /// If the program outgrew the four billion of these it may have.
            #[must_use]
            $vis fn at(index: usize) -> Self {
                Self(u32::try_from(index).expect("a program within 4G of these"))
            }

            #[must_use]
            $vis fn index(self) -> usize {
                usize::try_from(self.0).expect("an index that fits a pointer")
            }
        }
    )+};
}

pub use crate::__index as index;

/// Index conversion must round trip and reject unrepresentable positions.
pub trait Id: Copy {
    fn at(index: usize) -> Self;
    fn index(self) -> usize;
}

/// Appending never changes existing IDs.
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
    /// Discard all entries and IDs, retaining storage for the next pool.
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

    /// Validate the index before adding an entry so failure leaves storage
    /// intact.
    pub fn push(&mut self, value: T) -> I {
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

    #[must_use]
    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
        self.entries
            .iter()
            .enumerate()
            .map(|(at, value)| (I::at(at), value))
    }

    /// The iterator owns only the length, so the caller may append while
    /// iterating.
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

/// Membership uses one bit per index.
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

    /// Add `id`.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for.
    pub fn insert(&mut self, id: I) {
        let (word, bit) = Self::locate(id);
        self.words[word] |= bit;
    }

    /// Remove `id`.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for.
    pub fn remove(&mut self, id: I) {
        let (word, bit) = Self::locate(id);
        self.words[word] &= !bit;
    }

    /// Whether `id` is a member.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for.
    #[must_use]
    pub fn contains(&self, id: I) -> bool {
        let (word, bit) = Self::locate(id);
        self.words[word] & bit != 0
    }

    /// Add every member of a set over the same bound.
    ///
    /// # Panics
    ///
    /// If `other` was built for a different bound.
    pub fn union_with(&mut self, other: &Self) {
        assert_eq!(self.words.len(), other.words.len(), "sets over one bound");
        for (stored, &added) in self.words.iter_mut().zip(&other.words) {
            *stored |= added;
        }
    }

    /// Remove every member of a set over the same bound.
    ///
    /// # Panics
    ///
    /// If `other` was built for a different bound.
    pub fn subtract(&mut self, other: &Self) {
        assert_eq!(self.words.len(), other.words.len(), "sets over one bound");
        for (stored, &removed) in self.words.iter_mut().zip(&other.words) {
            *stored &= !removed;
        }
    }

    /// Remove the least member in this half-open range, leaving all others pending.
    pub(crate) fn take_first(&mut self, range: std::ops::Range<usize>) -> Option<I> {
        if range.is_empty() {
            return None;
        }
        let mut word = range.start / 64;
        let mut bits = self.words[word] & (u64::MAX << (range.start % 64));
        while bits == 0 {
            word += 1;
            if word * 64 >= range.end {
                return None;
            }
            bits = self.words[word];
        }
        let bit = bits.trailing_zeros();
        let at = word * 64 + usize::try_from(bit).expect("a bit within a word");
        if at >= range.end {
            return None;
        }
        self.words[word] &= !(1 << bit);
        Some(I::at(at))
    }

    /// Members in ascending order.
    ///
    /// # Panics
    ///
    /// Never for a set whose bound its IDs can represent.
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

/// Iteration scales with the number of members, independently of the size of
/// the index space.
#[derive(Clone, Debug)]
pub struct SparseSet<I> {
    dense: Vec<I>,
    /// An absent member can have a stale index in `sparse`.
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

    /// Add `id`.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for, or the set
    /// would hold four billion.
    pub fn insert(&mut self, id: I) {
        if !self.contains(id) {
            self.sparse[id.index()] =
                u32::try_from(self.dense.len()).expect("fewer than 2^32 members");
            self.dense.push(id);
        }
    }

    /// Remove `id`, moving the last member into its place.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for.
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

    /// Whether `id` is a member.
    ///
    /// # Panics
    ///
    /// If `id` is at or past the bound the set was built for.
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

    /// Add each of `ids`.
    ///
    /// # Panics
    ///
    /// As [`Self::insert`] does.
    pub fn extend(&mut self, ids: impl IntoIterator<Item = I>) {
        for id in ids {
            self.insert(id);
        }
    }

    /// Members have no specified order.
    #[must_use]
    pub fn members(&self) -> &[I] {
        &self.dense
    }
}

/// Empty runs retain the current end position.
///
/// # Panics
/// Panics if the start or length exceeds `u32`, or cloning an element panics.
pub fn append_range<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range {
    let range = Range::of(pool.len(), values.len());
    pool.extend_from_slice(values);
    range
}

/// A range addresses contiguous entries in a pool.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Range {
    start: u32,
    len: u32,
}

impl Range {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// # Panics
    ///
    /// If the program outgrew the four billion entries a pool may hold.
    #[must_use]
    pub fn of(start: usize, len: usize) -> Self {
        Self {
            start: u32::try_from(start).expect("a pool within 4G"),
            len: u32::try_from(len).expect("a run within 4G"),
        }
    }

    /// # Panics
    ///
    /// Never, on any machine whose pointers reach 32 bits.
    #[must_use]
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
    /// Never, on any machine whose pointers reach 32 bits.
    #[must_use]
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
    fn takes_only_waiting_members_in_range() {
        let mut set = BitSet::new(192);
        for at in [0, 63, 64, 64, 129] {
            set.insert(Probe::at(at));
        }
        assert_eq!(set.take_first(1..63), None);
        assert_eq!(set.take_first(1..65), Some(Probe::at(63)));
        assert_eq!(set.take_first(1..65), Some(Probe::at(64)));
        assert_eq!(set.take_first(1..129), None);
        assert_eq!(set.take_first(64..192), Some(Probe::at(129)));
        assert_eq!(set.take_first(192..192), None);
        assert_eq!(set.take_first(0..192), Some(Probe::at(0)));
    }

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
