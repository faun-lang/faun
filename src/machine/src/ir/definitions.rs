//! Finds the instruction that writes each value of a program. The index is only
//! valid for the program it was built from, so a rewrite needs a new one.

use std::num::NonZeroU32;

use super::{Binary, Class, Op, Program, Range, RegionId, ValueId};

/// Counts from one, so that an `Option` of it also fits in four bytes. A
/// parameter has no instruction and uses `None`.
#[derive(Clone, Copy)]
pub(super) struct InstructionId(NonZeroU32);

impl InstructionId {
    fn at(index: usize) -> Self {
        Self(
            NonZeroU32::new(u32::try_from(index + 1).expect("instruction within 4G"))
                .expect("one-based instruction"),
        )
    }

    fn index(self) -> usize {
        usize::try_from(self.0.get() - 1).expect("an index that fits a pointer")
    }
}

pub(super) struct Definitions<'a> {
    pub(super) source: &'a Program,
    writers: Vec<Option<InstructionId>>,
}

impl Program {
    pub(super) fn instructions(&self, region: RegionId) -> impl Iterator<Item = InstructionId> {
        self.region(region).ops.range().map(InstructionId::at)
    }

    pub(super) fn definitions(&self) -> Definitions<'_> {
        let mut definitions = Definitions::empty(self);
        for i in 0..self.ops.len() {
            definitions.record(InstructionId::at(i));
        }
        definitions
    }

    /// Returns whether `result`, converted from `value`, is the same number.
    ///
    /// The source program may have proved it. Converting to a natural always
    /// keeps the number. Otherwise the class of `result` must have at least as
    /// many bits as the class of `value`, because a conversion keeps the low
    /// bits that fit. An address read as a word has the same bits.
    pub(super) fn keeps_number(&self, value: ValueId, result: ValueId) -> bool {
        let bits = |class: Class| match class {
            Class::Word | Class::Address => Some(self.word().bits()),
            Class::Bounded(_) => class.width(),
            Class::Natural | Class::Cell(_) | Class::Buffer(_) | Class::Frame(_) => None,
        };
        let (from, to) = (self.class(value), self.class(result));
        to == Class::Natural
            || self.fitted.contains(&result)
            || bits(from)
                .zip(bits(to))
                .is_some_and(|(from, to)| from <= to)
    }
}

impl<'a> Definitions<'a> {
    /// Creates an empty index, for a pass that already walks the regions it
    /// needs and records their instructions itself.
    pub(super) fn empty(source: &'a Program) -> Self {
        Self {
            source,
            writers: vec![None; source.values_count()],
        }
    }

    #[inline]
    pub(super) fn record(&mut self, id: InstructionId) -> (Op, Range) {
        let results = self.source.results[id.index()];
        for value in self.source.values(results) {
            self.writers[value.index()] = Some(id);
        }
        (self.source.ops[id.index()], results)
    }

    pub(super) fn op(&self, value: ValueId) -> Option<Op> {
        let id = self.writers[value.index()]?;
        Some(self.source.ops[id.index()])
    }

    /// Follow conversions back only while they preserve the number.
    pub(super) fn kept_from(&self, mut value: ValueId) -> ValueId {
        let p = self.source;
        while let Some(Op::Convert { value: from }) = self.op(value)
            && (p.fitted.contains(&value)
                || p.class(value) == Class::Natural
                || p.class(from).fits(p.class(value), p.word()))
        {
            value = from;
        }
        value
    }

    /// Returns whether the bounds of `value` prove that calculating it drops no
    /// bits.
    pub(super) fn exact(&self, value: ValueId) -> bool {
        let class = self.source.class(value);
        matches!(class, Class::Bounded(_)) && !class.wraps()
    }

    fn exact_sum(&self, value: ValueId) -> Option<[ValueId; 2]> {
        self.exact(value).then_some(())?;
        self.op(value)?.binary_inputs(Binary::Add)
    }

    pub(super) fn added_to(&self, sum: ValueId, base: ValueId) -> Option<ValueId> {
        let base = self.kept_from(base);
        match self.exact_sum(self.kept_from(sum))? {
            [x, y] | [y, x] if self.kept_from(x) == base => Some(y),
            _ => None,
        }
    }

    pub(super) fn one_past(&self, next: ValueId, base: ValueId) -> bool {
        self.offset(next) == Some((base, 1))
    }

    /// Split a nonwrapping addition into a base and a constant offset.
    pub(super) fn offset(&self, value: ValueId) -> Option<(ValueId, u64)> {
        let [a, b] = self.exact_sum(value)?;
        let number = |v| self.source.constant_value(v);
        number(b)
            .map(|n| (a, n))
            .or_else(|| number(a).map(|n| (b, n)))
    }

    /// Returns the position in the program of the instruction that writes
    /// `value`.
    pub(super) fn place(&self, value: ValueId) -> Option<usize> {
        self.writers[value.index()].map(InstructionId::index)
    }

    /// Returns the number that `value` is, if it is a constant or a natural
    /// converted from one.
    pub(super) fn number(&self, value: ValueId) -> Option<u64> {
        self.source
            .constant_value(value)
            .or_else(|| match self.op(value)? {
                Op::NaturalConstant(data) => natural_word(self.source.datum_bytes(data)),
                Op::Convert { value: from } if self.source.class(value) == Class::Natural => {
                    self.number(from)
                }
                _ => None,
            })
    }

    /// Returns the instruction that writes `value`, and which of its results
    /// the value is. Pruning can leave gaps in the IDs of the results, so the
    /// position has to be searched for.
    pub(super) fn result(&self, value: ValueId) -> Option<(Op, usize)> {
        let id = self.writers[value.index()]?;
        let mut results = self.source.values(self.source.results[id.index()]).iter();
        let at = results.position(|&result| result == value)?;
        Some((self.source.ops[id.index()], at))
    }
}

fn natural_word(bytes: &[u8]) -> Option<u64> {
    let mut word = [0; 8];
    word.get_mut(..bytes.len())?.copy_from_slice(bytes);
    Some(u64::from_le_bytes(word))
}
