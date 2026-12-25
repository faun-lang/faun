//! Map adjacent independent IEEE operations without changing the order inside a lane.
use super::{
    Binary, Builder, Chunk, Class, Direction, Format, Goal, Kind, Offset, Op, Program, Relation,
    Step, ValueId, W, Width, word_limit,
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

pub(super) fn memory(f: Format) -> Width {
    if f == Format::Binary64 {
        Width::Word
    } else {
        Width::Bits32
    }
}

impl Chunk {
    // The scalar expansion is also the fallback when selection declines a batch.
    pub(super) fn floats(&self, b: &mut Builder, f: Format) {
        let Goal::Map { dest, stored } = self.goal else {
            unreachable!("a map")
        };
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
            let value = self.lane(b, f, bytes, lane)[stored];
            let bytes = if self.paired {
                let to = b.binary(Binary::Add, output, delta);
                b.shift(W, Direction::Up, to, scale(f))
            } else {
                bytes
            };
            let dest = address(b, dest, bytes);
            stores.push((dest, value));
        }
        for (dest, value) in stores {
            b.store(memory(f), dest, self.offset, value);
        }
    }

    /// What each step gives in `lane`.
    fn lane(&self, b: &mut Builder, f: Format, bytes: ValueId, lane: u64) -> Vec<ValueId> {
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
        data
    }
}

fn address(b: &mut Builder, base: ValueId, bytes: ValueId) -> ValueId {
    if b.class(base).is_frame() {
        return b.binary(Binary::Add, base, bytes);
    }
    let base = b.convert(W, base);
    let ptr = b.binary(Binary::Add, base, bytes);
    b.convert(Class::Address, ptr)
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
