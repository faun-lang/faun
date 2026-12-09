//! A sign branch whose two answers are decimal bytes.

use super::super::{
    Binary, BufferSlice, Builder, Class, Direction, Exit, FunctionId, KnownLeaves, Op, Program,
    RegionId, Relation, ShapeId, ValueId, rewrite,
};
use super::decimal;
use crate::ir::program::Convertible;

#[derive(Clone, Copy, Debug)]
pub(super) struct Signed {
    arms: [Arm; 2],
    formatter: FunctionId,
    shape: ShapeId,
    pub(super) prefix: ValueId,
}

#[derive(Clone, Copy, Debug)]
struct Arm {
    region: RegionId,
    number: ValueId,
    seed: ValueId,
    formatter: FunctionId,
    digits: BufferSlice,
}

impl Signed {
    pub(super) fn read(
        source: &Program,
        uses: &[usize],
        then_region: RegionId,
        else_region: RegionId,
    ) -> Option<Self> {
        let positive = Arm::read(source, uses, then_region)?;
        let negative = Arm::read(source, uses, else_region)?;
        if positive.formatter != negative.formatter
            || source.class(positive.seed) != source.class(negative.seed)
            || !positive.yields_digits(source)
        {
            return None;
        }
        let (prefix, shape) = negative.minus(source, uses)?;
        Some(Self {
            arms: [positive, negative],
            formatter: positive.formatter,
            shape,
            prefix,
        })
    }

    pub(super) fn write(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        condition: ValueId,
        length: FunctionId,
        pass: &mut impl rewrite::Pass,
    ) -> BufferSlice {
        let condition = rebuild.value(condition);
        let [positive, negative] = self.arms;
        let pass = std::cell::RefCell::new(pass);
        let magnitude = b.if_(
            condition,
            &[Class::Natural],
            |b| positive.choose(rebuild, b, &mut **pass.borrow_mut()),
            |b| negative.choose(rebuild, b, &mut **pass.borrow_mut()),
        )[0];
        let Class::Buffer(ty) = rebuild.source().class(positive.seed) else {
            unreachable!("a decimal seed is a byte buffer");
        };
        let seed = b.buffer_empty(ty, self.shape);
        let piece = decimal::prepare_natural(b, self.formatter, length, magnitude, seed);
        let zero = b.constant(Class::Word, 0);
        let negative = b.compare(Relation::Equal, condition, zero);
        let sign = b.shift(Class::Word, Direction::Up, negative, 62);
        let len = b.binary(Binary::Add, piece.len, negative);
        let len = b.binary(Binary::Or, len, sign);
        BufferSlice { len, ..piece }
    }
}

impl Arm {
    fn read(source: &Program, uses: &[usize], region: RegionId) -> Option<Self> {
        let mut empty = None;
        for (&op, results) in source.walk(region) {
            match op {
                Op::BufferEmpty { .. } => empty = Some(results[0]),
                Op::Call { function, args }
                    if source.function(function).contract.prepends_decimal =>
                {
                    let &[number, seed, at, len] = source.values(args) else {
                        return None;
                    };
                    let &[buffer, start, len_out] = results else {
                        return None;
                    };
                    if empty != Some(seed)
                        || !zero(source, at)
                        || !zero(source, len)
                        || source.class(number) != Class::Natural
                        || [buffer, start].iter().any(|id| uses[id.index()] != 1)
                    {
                        return None;
                    }
                    return Some(Self {
                        region,
                        number,
                        seed,
                        formatter: function,
                        digits: BufferSlice::new(buffer, start, len_out),
                    });
                }
                Op::Constant { .. }
                | Op::NaturalConstant(_)
                | Op::Convert { .. }
                | Op::Binary { .. }
                | Op::Compare { .. } => {}
                _ => return None,
            }
        }
        None
    }

    fn after(self, source: &Program) -> impl Iterator<Item = (&Op, &[ValueId])> {
        source
            .walk(self.region)
            .skip_while(move |(_, results)| results.first() != Some(&self.digits.buffer))
            .skip(1)
    }

    fn yielded(self, source: &Program) -> Option<&[ValueId]> {
        let end = source.region(self.region).terminator?;
        (end.exit == Exit::Yield).then(|| source.values(end.values))
    }

    fn yields_digits(self, source: &Program) -> bool {
        self.yielded(source) == Some(self.digits.operands().as_slice())
            && self
                .after(source)
                .all(|(op, _)| matches!(op, Op::Constant { .. }))
    }

    fn minus(self, source: &Program, uses: &[usize]) -> Option<(ValueId, ShapeId)> {
        let &[buffer, front, len] = self.yielded(source)? else {
            return None;
        };
        let mut literal = None;
        let mut prefixed = None;
        let mut added_sign = false;
        for (&op, results) in self.after(source) {
            match op {
                Op::Known(id) if is_minus(source, id) => literal = Some(results[0]),
                Op::BufferExtend { operands, shape } if results == [buffer, front] => {
                    let args = source.values(operands);
                    if Some(args[0]) != literal
                        || !zero(source, args[1])
                        || !one(source, args[2])
                        || args[3..] != self.digits.operands()
                        || [buffer, front].iter().any(|id| uses[id.index()] != 1)
                    {
                        return None;
                    }
                    prefixed = Some((buffer, shape));
                }
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                } if results == [len] => {
                    added_sign = (left == self.digits.len && one(source, right))
                        || (right == self.digits.len && one(source, left));
                }
                Op::Constant { .. } => {}
                _ => return None,
            }
        }
        added_sign.then_some(prefixed).flatten()
    }

    fn choose(
        self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder<'_>,
        pass: &mut impl rewrite::Pass,
    ) {
        for (op, results) in rebuild.source().walk(self.region) {
            if results.first() == Some(&self.digits.buffer) {
                break;
            }
            rebuild.copy(b, *op, results, pass);
        }
        b.yield_(&[rebuild.value(self.number)]);
    }
}

fn zero(source: &Program, value: ValueId) -> bool {
    matches!(
        source.convertible.get(&value),
        Some(Convertible::Constant(0))
    )
}

fn one(source: &Program, value: ValueId) -> bool {
    matches!(
        source.convertible.get(&value),
        Some(Convertible::Constant(1))
    )
}

fn is_minus(source: &Program, id: super::super::KnownId) -> bool {
    let known = source.known(id);
    known.count == 1
        && matches!(&known.leaves, KnownLeaves::Numbers { bytes, width: 1 } if bytes.as_ref() == b"-")
}
