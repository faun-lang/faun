//! Sum a run of small integers in independent lanes of one word.
//! Flush each lane before it can carry into the next. Only low bits
//! of the total survive, just as in the original fixed-width addition.

use super::{
    Binary, Builder, Class, Definitions, Direction, Offset, Op, Program, Rebuild, RegionId,
    Relation, ValueId, W, Width, word_limit,
};

pub(super) struct Sum {
    base: ValueId,
    offset: Offset,
    end: ValueId,
    transform: Option<(Binary, ValueId)>,
    class: Class,
    bits: u16,
}

impl Sum {
    pub(super) fn read(p: &Program, d: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index, total] = *p.values(p.region(body).params) else {
            return None;
        };
        let (end, &[sum]) = super::counted(p, d, body, index)? else {
            return None;
        };
        if p.class(index) != W
            || p.class(end) != W
            || !p.class(total).fits(W, p.word())
            || p.class(sum) != p.class(total)
        {
            return None;
        }
        let Op::Binary {
            op: Binary::Add,
            left,
            right: item,
        } = d.op(sum)?
        else {
            return None;
        };
        if left != total {
            return None;
        }
        Self::items(p, d, body, [index, total], end, item)
    }

    fn items(
        p: &Program,
        d: &Definitions<'_>,
        body: RegionId,
        [index, total]: [ValueId; 2],
        end: ValueId,
        item: ValueId,
    ) -> Option<Self> {
        let (load, transform) = match d.op(item)? {
            Op::Binary {
                op: op @ (Binary::Xor | Binary::Or | Binary::And),
                left,
                right,
            } => (left, Some((op, right))),
            Op::Load { .. } => (item, None),
            _ => return None,
        };
        // At least eight word loads must fit between horizontal sums.
        let bits = p.class(item).width()?;
        if !(9..=12).contains(&bits)
            || !p.class(load).fits(Class::fixed(bits), p.word())
            || !Self::safe(p, body, load)
        {
            return None;
        }
        let (base, offset) = address(p, d, load, index)?;
        let local = |v| v == index || v == total || p.walk(body).any(|(_, vs)| vs.contains(&v));
        if local(base)
            || local(end)
            || transform.is_some_and(|(_, v)| local(v) || !p.class(v).fits(W, p.word()))
        {
            return None;
        }
        Some(Self {
            base,
            offset,
            end,
            transform,
            class: p.class(total),
            bits,
        })
    }

    fn safe(p: &Program, body: RegionId, load: ValueId) -> bool {
        let mut found = false;
        for (op, outputs) in p.walk(body).take(p.ops(body).len() - 1) {
            match op {
                Op::Load { .. } if outputs == [load] => found = true,
                Op::Constant { .. }
                | Op::Convert { .. }
                | Op::Shift { .. }
                | Op::Compare { .. }
                | Op::Binary {
                    op: Binary::Add | Binary::Or | Binary::Xor | Binary::And,
                    ..
                } => {}
                _ => return false,
            }
        }
        found
    }

    pub(super) fn emit(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        start: ValueId,
        seed: ValueId,
    ) -> Vec<ValueId> {
        let end = r.value(self.end);
        let base = b.convert(W, r.value(self.base));
        let span = b.binary(Binary::Monus, end, start);
        // Four lanes per load. Reserve one bit for adding pairs after
        // the loop, so neither a lane nor a pair can reach 65536.
        let group = 4 << (15 - self.bits);
        let mask = b.constant(W, !(group - 1));
        let one = b.constant(W, 1);
        let last = b.binary(Binary::Monus, span, one);
        let count = b.binary(Binary::And, last, mask);
        let limit = b.binary(Binary::Add, start, count);
        let seed = b.convert(self.class, seed);
        let done = b.compare(Relation::Equal, start, limit);
        let result = b.if_(
            done,
            &[self.class],
            |b| b.yield_(&[seed]),
            |b| {
                let scalar = self.transform.map(|(op, v)| {
                    let low = b.constant(W, 0xffff);
                    let value = b.binary_at(W, Binary::And, r.value(v), low);
                    let repeat = b.constant(W, 0x0001_0001_0001_0001);
                    (op, b.binary(Binary::Mul, value, repeat))
                });
                let stride = b.constant(W, group);
                let total = b.loop_(&[start, seed], &[self.class], |b, state| {
                    let next = b.binary(Binary::Add, state[0], stride);
                    let part = self.group(b, base, state[0], next, scalar);
                    let part = b.convert(self.class, part);
                    let sum = b.binary_at(self.class, Binary::Add, state[1], part);
                    let done = b.compare(Relation::Equal, next, limit);
                    b.if_(
                        done,
                        &[],
                        |b| b.break_(&[sum]),
                        |b| b.continue_(&[next, sum]),
                    );
                });
                b.yield_(&total);
            },
        );
        vec![limit, result[0]]
    }

    fn group(
        &self,
        b: &mut Builder,
        base: ValueId,
        start: ValueId,
        end: ValueId,
        scalar: Option<(Binary, ValueId)>,
    ) -> ValueId {
        let zero = b.constant(W, 0);
        let stride = b.constant(W, 4);
        let mask = b.constant(
            W,
            word_limit(Class::fixed(self.bits)) * 0x0001_0001_0001_0001,
        );
        let lanes = b.loop_(&[start, zero], &[W], |b, args| {
            let pos = b.shift(W, Direction::Up, args[0], 1);
            let addr = b.binary(Binary::Add, base, pos);
            let ptr = b.convert(Class::Address, addr);
            let mut word = b.load(Width::Word, ptr, self.offset);
            if let Some((op, v)) = scalar {
                word = b.binary(op, word, v);
            }
            let items = b.binary(Binary::And, word, mask);
            let sum = b.binary(Binary::Add, args[1], items);
            let next = b.binary(Binary::Add, args[0], stride);
            let done = b.compare(Relation::Equal, next, end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[sum]),
                |b| b.continue_(&[next, sum]),
            );
        })[0];
        let high = b.shift(W, Direction::Down, lanes, 32);
        let pair = b.binary(Binary::Add, lanes, high);
        let low = b.constant(W, 0xffff);
        let a = b.binary(Binary::And, pair, low);
        let upper = b.shift(W, Direction::Down, pair, 16);
        let c = b.binary(Binary::And, upper, low);
        b.binary(Binary::Add, a, c)
    }
}

fn address(
    p: &Program,
    d: &Definitions<'_>,
    load: ValueId,
    index: ValueId,
) -> Option<(ValueId, Offset)> {
    let Op::Load {
        width: Width::Bits16,
        address,
        offset,
    } = d.op(load)?
    else {
        return None;
    };
    let Op::Convert { value } = d.op(address)? else {
        return None;
    };
    let Op::Binary {
        op: Binary::Add,
        left,
        right,
    } = d.op(value)?
    else {
        return None;
    };
    let Op::Convert { value: base } = d.op(left)? else {
        return None;
    };
    if p.class(base) != Class::Address
        || p.class(value) != W
        || p.class(left) != W
        || p.class(right) != W
    {
        return None;
    }
    matches!(d.op(right),Some(Op::Shift{direction:Direction::Up,value,by:1}) if value==index)
        .then_some((base, offset))
}
