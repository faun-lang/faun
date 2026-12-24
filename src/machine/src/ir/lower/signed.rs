//! A sum of two numbers held in one word: the first constructor's number as
//! it is, and the complement of the second's, so that the top bit is the tag.
//! See [`Storage::Signed`](super::Storage::Signed).

use super::{Binary, Class, LoweredValue, Lowering, Storage, ValueId};
use crate::ir::{Builder, Direction, KnownLeaf};

impl Lowering<'_> {
    /// Whether the sum `ctor` belongs to is held so.
    pub(super) fn is_signed(&self, ctor: barb::CtorId) -> bool {
        let owner = self.barb.ctor(ctor).owner;
        matches!(self.carries[owner.index()], Storage::Signed(_))
    }

    /// Which constructor the word `value` is of.
    pub(super) fn signed_tag(&self, b: &mut Builder, value: ValueId) -> ValueId {
        let top = self.arithmetic().bits() - 1;
        let tag = b.shift(Class::Word, Direction::Down, value, top);
        b.fit_word(Class::fixed(1), tag)
    }

    /// Which constructor the known word `value` is of.
    pub(super) fn known_signed_tag(&self, value: u64) -> u64 {
        value >> (self.arithmetic().bits() - 1)
    }

    fn ones(&self) -> u64 {
        u64::MAX >> (64 - self.arithmetic().bits())
    }

    /// The word a constructor `ctor` of `number` is held as.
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

    /// The number, of `class`, in a `value` known to be of `ctor`.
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

    /// `word`, or its complement where `ctor` is the second constructor.
    fn complemented(&self, b: &mut Builder, ctor: barb::CtorId, word: ValueId) -> ValueId {
        if self.barb.tag(ctor) == 0 {
            return word;
        }
        let ones = b.constant(Class::Word, self.ones());
        b.binary(Binary::Xor, word, ones)
    }

    /// The word a constructor `ctor` of the known `number` is held as, unless
    /// the number is too large, as one in an arm that never runs can be.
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
