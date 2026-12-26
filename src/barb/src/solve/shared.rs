//! A stack whose copies share what they have in common.

use std::ops::Index;
use std::rc::Rc;

const CHUNK: usize = 16;

/// A stack held in chunks that a copy shares until either writes to one, so
/// taking a state into an arm copies only what the arm changes.
#[derive(Debug)]
pub(super) struct Shared<T> {
    chunks: Vec<Rc<[T; CHUNK]>>,
    len: usize,
}

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Self {
            chunks: self.chunks.clone(),
            len: self.len,
        }
    }

    fn clone_from(&mut self, source: &Self) {
        self.chunks.clone_from(&source.chunks);
        self.len = source.len;
    }
}

impl<T: Copy + PartialEq> Shared<T> {
    pub(super) const fn len(&self) -> usize {
        self.len
    }

    pub(super) fn push(&mut self, value: T) {
        let (chunk, slot) = (self.len / CHUNK, self.len % CHUNK);
        self.len += 1;
        if chunk == self.chunks.len() {
            self.chunks.push(Rc::new([value; CHUNK]));
        } else {
            Rc::make_mut(&mut self.chunks[chunk])[slot] = value;
        }
    }

    pub(super) fn truncate(&mut self, len: usize) {
        self.len = self.len.min(len);
        self.chunks.truncate(self.len.div_ceil(CHUNK));
    }

    pub(super) fn set(&mut self, at: usize, value: T) {
        assert!(at < self.len, "a value in scope");
        if self[at] != value {
            Rc::make_mut(&mut self.chunks[at / CHUNK])[at % CHUNK] = value;
        }
    }

    pub(super) fn to_vec(&self) -> Vec<T> {
        let chunks = self.chunks.iter().flat_map(|chunk| chunk.iter());
        chunks.take(self.len).copied().collect()
    }

    /// Where the values below `len` differ from those of `other`.
    pub(super) fn changed(&self, other: &Self, len: usize) -> impl Iterator<Item = usize> {
        debug_assert!(len <= self.len && len <= other.len, "values both hold");
        let chunks = self.chunks.iter().zip(&other.chunks).enumerate();
        chunks
            .filter(|(_, (chunk, other))| !Rc::ptr_eq(chunk, other))
            .flat_map(|(at, _)| at * CHUNK..(at + 1) * CHUNK)
            .take_while(move |&at| at < len)
            .filter(|&at| self[at] != other[at])
    }

    /// Replace each value that differs from the one of `other` in its place.
    pub(super) fn merge(&mut self, other: &Self, merged: impl Fn(T, T) -> T) {
        let len = self.len.min(other.len);
        for (at, (chunk, right)) in self.chunks.iter_mut().zip(&other.chunks).enumerate() {
            if Rc::ptr_eq(chunk, right) {
                continue;
            }
            for (slot, &value) in right.iter().take(len - at * CHUNK).enumerate() {
                let left = chunk[slot];
                if left != value {
                    let joined = merged(left, value);
                    if left != joined {
                        Rc::make_mut(chunk)[slot] = joined;
                    }
                }
            }
        }
    }
}

impl<T: Copy + PartialEq> Index<usize> for Shared<T> {
    type Output = T;

    fn index(&self, at: usize) -> &T {
        assert!(at < self.len, "a value in scope");
        &self.chunks[at / CHUNK][at % CHUNK]
    }
}

impl<T: Copy + PartialEq> FromIterator<T> for Shared<T> {
    fn from_iter<I: IntoIterator<Item = T>>(values: I) -> Self {
        let mut shared = Self {
            chunks: Vec::new(),
            len: 0,
        };
        values.into_iter().for_each(|value| shared.push(value));
        shared
    }
}

#[cfg(test)]
mod tests {
    use super::Shared;

    #[test]
    fn a_copy_keeps_what_the_other_changes() {
        let mut shared: Shared<usize> = (0..40).collect();
        let copy = shared.clone();
        shared.set(3, 100);
        shared.truncate(35);
        shared.push(200);
        assert_eq!(shared.to_vec()[..4], [0, 1, 2, 100]);
        assert_eq!((shared.len(), shared[35]), (36, 200));
        assert_eq!(copy.to_vec(), (0..40).collect::<Vec<_>>());
        assert_eq!(shared.changed(&copy, 36).collect::<Vec<_>>(), [3, 35]);
        assert_eq!(shared.changed(&copy, 35).collect::<Vec<_>>(), [3]);
    }

    #[test]
    fn a_merge_stops_at_the_shorter() {
        let mut shared: Shared<usize> = (0..20).collect();
        let mut other = shared.clone();
        other.set(1, 50);
        other.truncate(18);
        other.push(60);
        shared.merge(&other, usize::max);
        assert_eq!((shared.len(), shared[1], shared[18]), (20, 50, 60));
        assert_eq!(shared[19], 19);
    }
}
