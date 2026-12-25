//! Holds a type with two constructors that each have a number in one word.
//!
//! The first constructor's number is stored as it is, and the second's as its
//! complement, so the top bit is the tag. See
//! [`Storage::Signed`](super::Storage::Signed).

use super::{Binary, Class, LoweredValue, Lowering, Storage, ValueId};
use crate::ir::{Builder, Direction, KnownLeaf};

impl Lowering<'_> {
    /// Returns whether the type of `ctor` is held this way.
    pub(super) fn is_signed(&self, ctor: barb::CtorId) -> bool {
        let owner = self.barb.ctor(ctor).owner;
        matches!(self.carries[owner.index()], Storage::Signed(_))
    }

    /// Reads the tag of the word `value`.
    pub(super) fn signed_tag(&self, b: &mut Builder, value: ValueId) -> ValueId {
        let top = self.arithmetic().bits() - 1;
        let tag = b.shift(Class::Word, Direction::Down, value, top);
        b.fit_word(Class::fixed(1), tag)
    }

    /// Returns the tag of a word known at compile time.
    pub(super) fn known_signed_tag(&self, value: u64) -> u64 {
        value >> (self.arithmetic().bits() - 1)
    }

    fn ones(&self) -> u64 {
        u64::MAX >> (64 - self.arithmetic().bits())
    }

    /// Writes the word for the constructor `ctor` with `number`.
    pub(super) fn signed(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        leaves: barb::Range,
        number: ValueId,
    ) -> LoweredValue {
        let word = b.convert(Class::Word, number);
        LoweredValue::Flat {
            leaves,
            values: [self.complemented(b, ctor, word)].into(),
        }
    }

    /// Reads the number in `value`, which must be built with `ctor`.
    pub(super) fn signed_number(
        &self,
        b: &mut Builder,
        ctor: barb::CtorId,
        value: ValueId,
        class: Class,
    ) -> ValueId {
        let number = self.complemented(b, ctor, value);
        b.fit_word(class, number)
    }

    /// Returns `word`, or its complement if `ctor` is the second constructor.
    fn complemented(&self, b: &mut Builder, ctor: barb::CtorId, word: ValueId) -> ValueId {
        if self.barb.tag(ctor) == 0 {
            return word;
        }
        let ones = b.constant(Class::Word, self.ones());
        b.binary(Binary::Xor, word, ones)
    }

    /// Returns the word for the constructor `ctor` with a known number. Returns
    /// `None` if the number is too large, which can happen in an arm that never
    /// runs.
    pub(super) fn known_signed(&self, ctor: barb::CtorId, number: &KnownLeaf) -> Option<KnownLeaf> {
        let &KnownLeaf::Number(number) = number else {
            return None;
        };
        if self.known_signed_tag(number) != 0 {
            return None;
        }
        let flip = if self.barb.tag(ctor) == 0 {
            0
        } else {
            self.ones()
        };
        Some(KnownLeaf::Number(number ^ flip))
    }
}
