use super::super::{
    Binary, BufferSlice, Builder, Class, Direction, FunctionId, Offset, Program, Relation, ValueId,
    Width, sequence::DECIMAL_TAG,
};

#[derive(Clone, Copy)]
pub(super) enum Decimal {
    Word {
        value: ValueId,
        low: u64,
        high: u64,
    },
    Natural {
        formatter: FunctionId,
        number: ValueId,
        seed: ValueId,
    },
    Signed(super::signed::Signed),
}

impl Decimal {
    pub(super) fn exact(self) -> Option<u64> {
        let Self::Word { low, high, .. } = self else {
            return None;
        };
        let high = digits(high);
        (digits(low) == high).then_some(high)
    }

    pub(super) fn maximum(self) -> Option<u64> {
        match self {
            Self::Word { high, .. } => Some(digits(high)),
            Self::Natural { .. } | Self::Signed(_) => None,
        }
    }
}

fn digits(n: u64) -> u64 {
    n.checked_ilog10().map_or(1, |power| u64::from(power) + 1)
}

pub(super) fn prepare_natural(
    b: &mut Builder<'_>,
    formatter: FunctionId,
    length: FunctionId,
    number: ValueId,
    seed: ValueId,
) -> BufferSlice {
    let word = Class::Word;
    let zero = b.constant(word, 0);
    let tag = b.constant(word, DECIMAL_TAG);
    let limit = b.natural(&DECIMAL_TAG.into());
    let small = b.compare(Relation::Less, number, limit);
    let prepared = b.if_(
        small,
        &[b.class(seed), word, word],
        |b| {
            let magnitude = b.convert(word, number);
            let digits = b.call_one(length, &[magnitude]);
            let marked = b.binary(Binary::Or, digits, tag);
            b.yield_(&[seed, magnitude, marked]);
        },
        |b| {
            let bytes = b.call(formatter, &[number, seed, zero, zero]);
            b.yield_(&bytes);
        },
    );
    BufferSlice::read(&prepared)
}

pub(super) fn define_length(program: &mut Program) -> FunctionId {
    let word = Class::Word;
    let id = program.declare("seq.decimal_length", &[word], &[word]);
    program.mark_inert(id);
    program.define(id, |b, args| {
        let value = args[0];
        let pattern = b.convert(Class::fixed(64), value);
        let zeros = b.count(
            barb::BitCount {
                count: barb::Count::LeadingZeros,
                bits: 64,
            },
            pattern,
        );
        // At each possible bit length this equals floor(bits * log10(2)).
        let factor = b.constant(word, 1233u64.wrapping_neg());
        let discount = b.binary_at(word, Binary::Mul, zeros, factor);
        let full = b.constant(word, 64 * 1233);
        let logarithm = b.binary(Binary::Add, full, discount);
        let digits = b.shift(word, Direction::Down, logarithm, 12);
        let powers: Vec<_> = std::iter::once(0u64)
            .chain((1..20).map(|power| 10u64.pow(power)))
            .flat_map(u64::to_le_bytes)
            .collect();
        let data = b.data(&powers);
        let base = b.address_of(data);
        let offset = b.shift(word, Direction::Up, digits, 3);
        let limit = super::super::cell::byte_offset(b, base, offset);
        let threshold = b.load(Width::Word, limit, Offset::Bytes(0));
        let one = b.constant(word, 1);
        let above = b.binary(Binary::Add, digits, one);
        let below = b.compare(Relation::Less, value, threshold);
        let below = b.convert(Class::fixed(1), below);
        let length = b.select(below, digits, above);
        b.ret(&[length]);
    });
    id
}
