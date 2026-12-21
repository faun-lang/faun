//! Map adjacent independent IEEE operations without changing the order inside a lane.
use super::{
    Batch, Binary, Builder, Chunk, Class, Cursor, Definitions, Direction, Exit, Format, Kind, Map,
    Offset, Op, Program, RegionId, Relation, Step, ValueId, W, Walk, Width, word_limit,
};
use barb::float::Operation;

pub(super) const BYTES: u64 = 32;

pub(super) fn lanes(f: Format) -> u64 {
    BYTES >> scale(f)
}

pub(super) fn classify(
    p: &Program,
    op: Op,
    out: ValueId,
    f: Format,
    offset: Offset,
    get: impl Fn(ValueId) -> Kind,
) -> Option<Kind> {
    use Kind::{Scalar, Scaled, ScaledPair};
    use Operation::{Add, Div, Mul, Sub};
    let k = match op {
        Op::Load {
            width,
            address,
            offset: o,
        } if width == memory(f)
            && offset == o
            && matches!(get(address), Scaled | ScaledPair | Kind::ScaledHalf(_))
            && word_limit(p.class(out)) >= f.greatest() =>
        {
            Kind::Float
        }
        Op::Float { float, operands }
            if float.format == f
                && matches!(float.operation, Add | Sub | Mul | Div)
                && p.values(operands)
                    .iter()
                    .all(|&v| matches!(get(v), Scalar | Kind::Float)) =>
        {
            Kind::Float
        }
        _ => coordinate(op, f, get)?,
    };
    // The shared guard checks narrow indices. After scaling,
    // accept only full-word addresses so the same byte stride holds.
    (!matches!(k, Scaled | ScaledPair | Kind::ScaledHalf(_))
        || word_limit(p.class(out)) == u64::MAX)
        .then_some(k)
}

pub(super) fn scale(f: Format) -> u16 {
    if f == Format::Binary64 { 3 } else { 2 }
}

fn memory(f: Format) -> Width {
    if f == Format::Binary64 {
        Width::Word
    } else {
        Width::Bits32
    }
}

impl Chunk {
    // The scalar expansion is also the fallback when selection declines a batch.
    pub(super) fn floats(&self, b: &mut Builder, f: Format) {
        // Fetch the whole batch before writing, just like the vector.
        let mut stores = Vec::new();
        let output = if self.paired {
            b.shift(W, Direction::Down, self.index, 1)
        } else {
            self.index
        };
        for lane in 0..lanes(f) {
            let delta = b.constant(W, lane);
            let source = if self.paired {
                b.constant(W, 2 * lane)
            } else {
                delta
            };
            let index = b.binary(Binary::Add, self.index, source);
            let bytes = b.shift(W, Direction::Up, index, scale(f));
            let value = self.lane(b, f, bytes, lane);
            let bytes = if self.paired {
                let to = b.binary(Binary::Add, output, delta);
                b.shift(W, Direction::Up, to, scale(f))
            } else {
                bytes
            };
            let dest = address(b, self.dest, bytes);
            stores.push((dest, value));
        }
        for (dest, value) in stores {
            b.store(memory(f), dest, self.offset, value);
        }
    }
    fn lane(&self, b: &mut Builder, f: Format, bytes: ValueId, lane: u64) -> ValueId {
        let mut data = Vec::new();
        for &step in &self.steps {
            let value = match step {
                Step::Broadcast(v) => v,
                Step::Positive(i) => positive(b, f, data[i]),
                Step::Expand(base, pattern) => {
                    let pos = b.shift(W, Direction::Down, self.index, 1);
                    let delta = b.constant(W, pattern.offset(lane));
                    let pos = b.binary(Binary::Add, pos, delta);
                    let offset = b.shift(W, Direction::Up, pos, scale(f));
                    let ptr = address(b, base, offset);
                    b.load_as(memory(f), ptr, self.offset, Class::fixed(f.bits()))
                }
                Step::Load(base) => {
                    let ptr = address(b, base, bytes);
                    b.load_as(memory(f), ptr, self.offset, Class::fixed(f.bits()))
                }
                Step::Float(op, left, right) => b.float(op, &[data[left], data[right]]),
                _ => unreachable!(),
            };
            data.push(value);
        }
        data[self.stored]
    }
}

fn address(b: &mut Builder, base: ValueId, bytes: ValueId) -> ValueId {
    let base = b.convert(W, base);
    let ptr = b.binary(Binary::Add, base, bytes);
    b.convert(Class::Address, ptr)
}

impl Map {
    // Address strength reduction can replace an element index by a word
    // cursor. Only follow the unequal arm and statically known choices.
    pub(super) fn cursor(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index] = *p.values(p.region(body).params) else {
            return None;
        };
        if p.class(index) != W {
            return None;
        }
        let [
            Op::Convert { value },
            test @ Op::Compare {
                relation: Relation::Equal,
                left,
                right: end,
            },
            Op::If {
                condition,
                else_region,
                ..
            },
        ] = p.ops(body)
        else {
            return None;
        };
        let at = p.region(body).ops.range().start;
        let [address] = *p.values(p.results[at]) else {
            return None;
        };
        if *value != index
            || p.class(address) != Class::Address
            || *left != index
            || p.values(p.results[at + 1]) != [*condition]
            || p.class(*end) != W
        {
            return None;
        }
        let mut prefix = vec![(p.ops(body)[0], address), (*test, *condition)];
        let step = chosen(p, defs, *else_region, &mut prefix)?;
        let (walk, at) = cursor_store(p, defs, step, index, *end, address)?;
        Self::scan(p, Batch::Sixteen, walk, p.walk(step).take(at), prefix, &[])
    }
}

// The store must be the last effect and the cursor must advance by
// exactly one element of the stored format on the only taken back edge.
fn cursor_store(
    p: &Program,
    defs: &Definitions<'_>,
    step: RegionId,
    index: ValueId,
    end: ValueId,
    address: ValueId,
) -> Option<(Walk, usize)> {
    let exit = p.region(step).terminator?;
    let [next] = *p.values(exit.values) else {
        return None;
    };
    let Op::Binary {
        op: Binary::Add,
        left,
        right,
    } = defs.op(next)?
    else {
        return None;
    };
    if exit.exit != Exit::Continue || left != index || p.class(next) != W {
        return None;
    }
    let Op::Constant { value: stride } = defs.op(right)? else {
        return None;
    };
    let at = p
        .ops(step)
        .iter()
        .position(|op| matches!(op, Op::Store { .. }))?;
    let mut walk = Walk::store(index, end, p.ops(step)[at])?;
    let shift = scale(walk.format?);
    if stride != 1 << shift
        || !p
            .walk(step)
            .skip(at + 1)
            .all(|(op, outs)| matches!(op, Op::Constant { .. }) || outs == [next])
    {
        return None;
    }
    walk.cursor = Some(Cursor { address, shift });
    Some((walk, at))
}

fn chosen(
    p: &Program,
    defs: &Definitions<'_>,
    mut body: RegionId,
    prefix: &mut Vec<(Op, ValueId)>,
) -> Option<RegionId> {
    while let Some(Op::If {
        condition,
        then_region,
        else_region,
    }) = p.ops(body).last()
    {
        for (&op, outs) in p.walk(body).take(p.ops(body).len() - 1) {
            if !matches!(op, Op::Constant { .. }) {
                return None;
            }
            prefix.push((op, outs[0]));
        }
        let Op::Constant { value } = defs.op(*condition)? else {
            return None;
        };
        body = if value == 0 {
            *else_region
        } else {
            *then_region
        };
    }
    Some(body)
}

impl Map {
    // A zip can compute its destination index before testing the
    // shorter length. Only replay pure address arithmetic before the
    // test. Leave the exit arm and final iteration to the scalar loop.
    pub(super) fn pretested(p: &Program, defs: &Definitions<'_>, body: RegionId) -> Option<Self> {
        let [index] = *p.values(p.region(body).params) else {
            return None;
        };
        let (arm, end, condition, prefix) = pretest(p, body, index)?;

        let exit = p.region(arm).terminator?;
        let [next] = *p.values(exit.values) else {
            return None;
        };
        if exit.exit != Exit::Continue
            || !p.class(index).fits(p.class(next), p.word())
            || !super::rows::plus_one(defs, next, index)
            || p.ops(arm)
                .iter()
                .any(|op| p.operands(op).any(|v| v == condition))
        {
            return None;
        }
        let walk = Walk::store(index, end, *p.ops(arm).last()?)?;
        walk.format?;
        let ops = p
            .walk(body)
            .take(prefix)
            .chain(p.walk(arm).take(p.ops(arm).len() - 1));
        Self::scan(p, Batch::Sixteen, walk, ops, vec![], &[])
    }
}

fn pretest(
    p: &Program,
    body: RegionId,
    index: ValueId,
) -> Option<(RegionId, ValueId, ValueId, usize)> {
    let [
        prefix @ ..,
        Op::Compare {
            relation: Relation::Less,
            left,
            right: end,
        },
        Op::If {
            condition,
            then_region,
            ..
        },
    ] = p.ops(body)
    else {
        return None;
    };
    if *left != index
        || !p.class(index).fits(W, p.word())
        || !p.class(*end).fits(W, p.word())
        || p.walk(body).nth_back(1)?.1 != [*condition]
        || !prefix.iter().all(|op| {
            matches!(
                op,
                Op::Convert { .. } | Op::Binary { .. } | Op::Constant { .. } | Op::Shift { .. }
            )
        })
    {
        return None;
    }
    Some((*then_region, *end, *condition, prefix.len()))
}

fn positive(b: &mut Builder, f: Format, value: ValueId) -> ValueId {
    let class = Class::fixed(f.bits());
    let sign = b.constant(class, f.sign());
    let flipped = b.binary(Binary::Xor, value, sign);
    let end = b.constant(class, f.infinity() + 1);
    let clear = b.compare(Relation::Less, flipped, end);
    let clear = b.convert(Class::fixed(1), clear);
    let zero = b.constant(class, 0);
    b.select_at(class, clear, zero, value)
}

pub(super) fn positive_steps(steps: &mut Vec<Step>, format: Format, input: usize, squares: usize) {
    steps.push(Step::Positive(input));
    let mul = barb::float::Float {
        format,
        operation: Operation::Mul,
    };
    for _ in 0..squares {
        let last = steps.len() - 1;
        steps.push(Step::Float(mul, last, last));
    }
}

fn coordinate(op: Op, f: Format, get: impl Fn(ValueId) -> Kind) -> Option<Kind> {
    use Kind::{Index, Pair, Scalar, Scaled, ScaledPair};
    Some(match op {
        Op::Constant { .. } => Scalar,
        Op::Convert { value }
            if !matches!(
                get(value),
                Kind::Float | Kind::Test(..) | Kind::Flipped(_) | Kind::Parity(_)
            ) =>
        {
            get(value)
        }
        Op::Binary { op, left, right } => match (op, get(left), get(right)) {
            (Binary::Add | Binary::Sub | Binary::Mul | Binary::Monus, Scalar, Scalar) => Scalar,
            (
                Binary::Add | Binary::Sub,
                k @ (Index | Pair | Scaled | ScaledPair | Kind::Half(_) | Kind::ScaledHalf(_)),
                Scalar,
            )
            | (
                Binary::Add,
                Scalar,
                k @ (Index | Pair | Scaled | ScaledPair | Kind::Half(_) | Kind::ScaledHalf(_)),
            ) => k,
            _ => return None,
        },
        Op::Shift { value, .. } if matches!(get(value), Scalar) => Scalar,
        Op::Shift {
            direction: Direction::Up,
            value,
            by,
        } if by == scale(f) => match get(value) {
            Index => Scaled,
            Pair => ScaledPair,
            Kind::Half(pattern) => Kind::ScaledHalf(pattern),
            _ => return None,
        },
        _ => return None,
    })
}
