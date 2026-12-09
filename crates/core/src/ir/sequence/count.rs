//! Counts in compact buffers, beside the allocator's ownership of the block.

use super::super::natural::{Counted, Counting, Library};
use super::{A, Binary, Builder, FunctionId, Offset, Program, Relation, ValueId, Width, number};

const SATURATED: u64 = 0xffff_fffd;
pub(super) const CONSTANT: u64 = 0xffff_ffff;

#[derive(Clone, Copy)]
pub(in crate::ir) struct BufferClaims {
    retain: FunctionId,
    pub release: FunctionId,
    inline: Option<Counting>,
    packed: bool,
}

impl BufferClaims {
    pub(super) fn append(program: &mut Program, natural: &Library, free: FunctionId) -> Self {
        let retain = program.declare("buffer.retain", &[A], &[]);
        program.define(retain, |b, args| {
            let (block, refs) = changing(b, args[0], natural.fail);
            let one = number(b, 1);
            let next = b.binary(Binary::Add, refs, one);
            b.store(Width::Bits32, block, Offset::Words(0), next);
            b.ret(&[]);
        });
        let release = program.declare("buffer.release", &[A], &[]);
        program.define(release, |b, args| {
            let (block, refs) = changing(b, args[0], natural.fail);
            let one = number(b, 1);
            let last = b.compare(Relation::Equal, refs, one);
            b.exit_if(last, |b| {
                b.call(free, &[block]);
                b.ret(&[]);
            });
            let next = b.binary(Binary::Sub, refs, one);
            b.store(Width::Bits32, block, Offset::Words(0), next);
            b.ret(&[]);
        });
        Self {
            retain,
            release,
            inline: natural.counting.map(|_| Counting::buffer()),
            packed: false,
        }
    }

    pub(in crate::ir) fn packed(natural: &Library) -> Self {
        Self {
            retain: natural.retain,
            release: natural.release,
            inline: natural.counting.map(|_| Counting::buffer()),
            packed: true,
        }
    }

    const fn counted(self, buffer: ValueId) -> Counted {
        if self.packed {
            Counted::packed_buffer(buffer)
        } else {
            Counted::buffer(buffer)
        }
    }

    pub(in crate::ir) fn take(self, b: &mut Builder<'_>, buffer: ValueId) {
        if let Some(counting) = self.inline {
            counting.take(b, self.counted(buffer), self.retain);
        } else {
            b.call(self.retain, &[buffer]);
        }
    }

    pub(in crate::ir) fn give(self, b: &mut Builder<'_>, buffer: ValueId, last: FunctionId) {
        if let Some(counting) = self.inline {
            counting.give(b, self.counted(buffer), last);
        } else {
            b.call(last, &[buffer]);
        }
    }
}

fn changing(b: &mut Builder<'_>, buffer: ValueId, fail: FunctionId) -> (ValueId, ValueId) {
    let refs = b.load(Width::Bits32, buffer, Offset::Words(0));
    let zero = number(b, 0);
    let freed = b.compare(Relation::Equal, refs, zero);
    b.fail_if(freed, fail);
    let saturated = number(b, SATURATED);
    let changes = b.compare(Relation::Less, refs, saturated);
    b.exit_unless(changes, |b| b.ret(&[]));
    (buffer, refs)
}
