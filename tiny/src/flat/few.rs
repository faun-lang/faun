//! The words of a value, in an array of a fixed size so that they need no allocation.
use super::layout::WORDS;
use std::ops::{Deref, DerefMut};

/// The words of a record that becomes plain fields, and one for an error.
#[derive(Clone, Copy)]
pub(super) struct Few<T> {
    len: usize,
    all: [T; WORDS + 1],
}

impl<T: Copy> Few<T> {
    pub(super) const fn new(fill: T) -> Self {
        Self {
            len: 0,
            all: [fill; WORDS + 1],
        }
    }

    pub(super) fn insert_first(&mut self, x: T) {
        self.all.copy_within(..self.len, 1);
        self.all[0] = x;
        self.len += 1;
    }

    pub(super) fn remove_first(&mut self) {
        self.all.copy_within(1..self.len, 0);
        self.len -= 1;
    }

    pub(super) fn push(&mut self, x: T) {
        self.all[self.len] = x;
        self.len += 1;
    }

    pub(super) fn of(words: &[T], fill: T) -> Self {
        let mut few = Self::new(fill);
        few.all[..words.len()].copy_from_slice(words);
        few.len = words.len();
        few
    }
}

impl<T> Deref for Few<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.all[..self.len]
    }
}

impl<T> DerefMut for Few<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.all[..self.len]
    }
}

impl<T> IntoIterator for Few<T> {
    type Item = T;
    type IntoIter = std::iter::Take<std::array::IntoIter<T, { WORDS + 1 }>>;
    fn into_iter(self) -> Self::IntoIter {
        self.all.into_iter().take(self.len)
    }
}
