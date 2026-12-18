//! Map adjacent independent IEEE operations without changing the order inside a lane.
use super::{
    Binary, Builder, Chunk, Class, Direction, Format, Kind, Offset, Op, Program, Step, ValueId, W,
    Width, word_limit,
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
    use Kind::{Index, Scalar, Scaled};
    let k = match op {
        Op::Constant { .. } => Scalar,
        Op::Convert { value } if !matches!(get(value), Kind::Float) => get(value),
        Op::Binary { op, left, right } => match (op, get(left), get(right)) {
            (Binary::Add | Binary::Sub, k @ (Index | Scaled), Scalar)
            | (Binary::Add, Scalar, k @ (Index | Scaled)) => k,
            _ => return None,
        },
        Op::Shift {
            direction: Direction::Up,
            value,
            by,
        } if matches!(get(value), Index) && by == scale(f) => Scaled,
        Op::Load {
            width,
            address,
            offset: o,
        } if width == memory(f)
            && offset == o
            && matches!(get(address), Scaled)
            && word_limit(p.class(out)) >= f.greatest() =>
        {
            Kind::Float
        }
        Op::Float { float, operands }
            if float.format == f
                && matches!(
                    float.operation,
                    Operation::Add | Operation::Sub | Operation::Mul | Operation::Div
                )
                && p.values(operands)
                    .iter()
                    .all(|&v| matches!(get(v), Scalar | Kind::Float)) =>
        {
            Kind::Float
        }
        _ => return None,
    };
    // The shared guard checks narrow unit-stride indices. After scaling,
    // accept only full-word addresses so the same byte stride holds.
    (!matches!(k, Scaled) || word_limit(p.class(out)) == u64::MAX).then_some(k)
}

fn scale(f: Format) -> u16 {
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
        for lane in 0..lanes(f) {
            let delta = b.constant(W, lane);
            let index = b.binary(Binary::Add, self.index, delta);
            let bytes = b.shift(W, Direction::Up, index, scale(f));
            let address = |b: &mut Builder, base| {
                let base = b.convert(W, base);
                let ptr = b.binary(Binary::Add, base, bytes);
                b.convert(Class::Address, ptr)
            };
            let mut data = Vec::new();
            for &step in &self.steps {
                let value = match step {
                    Step::Broadcast(v) => v,
                    Step::Load(base) => {
                        let ptr = address(b, base);
                        b.load_as(memory(f), ptr, self.offset, Class::fixed(f.bits()))
                    }
                    Step::Float(op, left, right) => b.float(op, &[data[left], data[right]]),
                    _ => unreachable!(),
                };
                data.push(value);
            }
            let dest = address(b, self.dest);
            stores.push((dest, data[self.stored]));
        }
        for (dest, value) in stores {
            b.store(memory(f), dest, self.offset, value);
        }
    }
}
