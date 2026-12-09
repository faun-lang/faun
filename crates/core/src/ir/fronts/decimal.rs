use super::super::{
    Binary, Class, Direction, FunctionId, Offset, Program, Relation, ValueId, Width,
};

#[derive(Clone, Copy)]
pub(super) struct Decimal {
    pub(super) value: ValueId,
    pub(super) low: u64,
    pub(super) high: u64,
}

impl Decimal {
    pub(super) fn exact(self) -> Option<u64> {
        let high = digits(self.high);
        (digits(self.low) == high).then_some(high)
    }
}

pub(super) fn digits(n: u64) -> u64 {
    n.checked_ilog10().map_or(1, |power| u64::from(power) + 1)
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
        let width = b.constant(word, 64);
        let bits = b.binary(Binary::Sub, width, zeros);
        // At each possible bit length this equals floor(bits * log10(2)).
        let factor = b.constant(word, 1233);
        let logarithm = b.binary(Binary::Mul, bits, factor);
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
        let correction = b.compare(Relation::Less, value, threshold);
        let one = b.constant(word, 1);
        let above = b.binary(Binary::Add, digits, one);
        let length = b.binary(Binary::Sub, above, correction);
        b.ret(&[length]);
    });
    id
}
