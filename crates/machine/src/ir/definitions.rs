//! Defining instructions belong to one immutable program. A rewrite builds
//! its own index if it needs one, so IDs never have to survive a rewrite.

use std::num::NonZeroU32;

use super::{Op, Program, Range, RegionId, ValueId};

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
    source: &'a Program,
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
        for value in self.source.values(results) {
            self.writers[value.index()] = Some(id);
        }
        (self.source.ops[id.index()], results)
    }

    pub(super) fn op(&self, value: ValueId) -> Option<Op> {
        let id = self.writers[value.index()]?;
        Some(self.source.ops[id.index()])
    }

    /// Which result of its defining instruction this value is. The builder
    /// mints all results of an instruction consecutively.
    pub(super) fn result(&self, value: ValueId) -> Option<(Op, usize)> {
        let id = self.writers[value.index()]?;
        let results = self.source.results[id.index()];
        let first = self.source.values(results)[0];
        Some((self.source.ops[id.index()], value.index() - first.index()))
    }
}
