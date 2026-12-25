//! Defining instructions belong to one immutable program. A rewrite builds
//! its own index if it needs one, so IDs never have to survive a rewrite.

use std::num::NonZeroU32;

use super::{Class, Op, Program, Range, RegionId, ValueId};

/// One-based so a missing definition (a parameter) also fits in four bytes.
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
        for (at, &results) in self.results.iter().enumerate() {
            definitions.write(InstructionId::at(at), results);
        }
        definitions
    }

    /// Whether `result`, converted from `value`, is the same number. The
    /// source may have proved it. Otherwise a conversion keeps the low bits
    /// its class holds, so it is where those are every bit the converted
    /// class holds. An address read as a word is the same bits.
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
    /// For a pass that already walks the regions it needs.
    pub(super) fn empty(source: &'a Program) -> Self {
        Self {
            source,
            writers: vec![None; source.values_count()],
        }
    }

    pub(super) fn record(&mut self, id: InstructionId) -> (Op, Range) {
        let results = self.source.results[id.index()];
        self.write(id, results);
        (self.source.ops[id.index()], results)
    }

    fn write(&mut self, id: InstructionId, results: Range) {
        for value in self.source.values(results) {
            self.writers[value.index()] = Some(id);
        }
    }

    pub(super) fn op(&self, value: ValueId) -> Option<Op> {
        let id = self.writers[value.index()]?;
        Some(self.source.ops[id.index()])
    }

    /// Where among the program's instructions `value` is written.
    pub(super) fn place(&self, value: ValueId) -> Option<usize> {
        self.writers[value.index()].map(InstructionId::index)
    }

    /// The number `value` is, where it is written as one or as a natural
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

    /// Which result of its defining instruction this value is. Pruning leaves
    /// gaps between their numbers, so it is found by its place among them.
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
