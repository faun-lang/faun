//! Bytes held in lanes of 16 bits, so that a sum or product of two keeps
//! its carry until the lane is wrapped to the byte stored.

use super::{
    Binary, Builder, Chunk, Class, Direction, EVEN, HashMap, Kind, Lane, Map, Offset, Op, Program,
    Relation, Step, Steps, ValueId, W, Width, word_limit,
};

/// The most a lane holds, and the most one compared as signed does.
const LANE: u64 = 0xffff;
const SIGNED: u64 = 0x7fff;
const EACH: u64 = 0x0001_0001_0001_0001;

/// The most each lane of a value holds: a byte's, or that of a number the
/// loop does not change.
fn most(p: &Program, v: ValueId, kind: Kind) -> Option<u64> {
    match kind {
        Kind::Bytes(most) => Some(most),
        Kind::Scalar => {
            let most = p
                .constant_value(v)
                .unwrap_or_else(|| word_limit(p.class(v)));
            (most <= LANE).then_some(most)
        }
        _ => None,
    }
}

pub(super) fn classify(
    p: &Program,
    op: Op,
    offset: Offset,
    get: impl Fn(ValueId) -> Kind,
) -> Option<Kind> {
    let most = |v| most(p, v, get(v));
    let bytes = |values: &[ValueId]| values.iter().any(|&v| matches!(get(v), Kind::Bytes(_)));
    match op {
        Op::Constant { .. } => Some(Kind::Scalar),
        Op::Convert { value } => Some(get(value)),
        Op::Binary { op, left, right } => combined(p, op, [left, right], get),
        Op::Load {
            width: Width::Byte,
            address,
            offset: o,
        } if o == offset && matches!(get(address), Kind::Index) => Some(Kind::Bytes(255)),
        Op::Shift {
            direction,
            value,
            by,
        } if by < 16 && bytes(&[value]) => {
            let most = most(value)?;
            Some(Kind::Bytes(match direction {
                Direction::Up => most << by,
                Direction::Down => most >> by,
            }))
        }
        Op::Select {
            condition,
            then,
            otherwise,
        } => {
            let Kind::Test(_, left, right) = get(condition) else {
                return None;
            };
            (most(left)?.max(most(right)?) <= SIGNED && bytes(&[left, right, then, otherwise]))
                .then_some(Kind::Bytes(most(then)?.max(most(otherwise)?)))
        }
        _ => None,
    }
}

/// What `op` gives of two values, unless a lane would carry into the next
/// or borrow from it.
fn combined(
    p: &Program,
    op: Binary,
    [left, right]: [ValueId; 2],
    get: impl Fn(ValueId) -> Kind,
) -> Option<Kind> {
    let kinds = [get(left), get(right)];
    match (op, kinds) {
        (Binary::Add | Binary::Sub, [Kind::Index, Kind::Scalar])
        | (Binary::Add, [Kind::Scalar, Kind::Index]) => return Some(Kind::Index),
        _ if !kinds.iter().any(|kind| matches!(kind, Kind::Bytes(_))) => return None,
        _ => {}
    }
    let scaled = kinds.iter().any(|kind| matches!(kind, Kind::Scalar));
    let least = p.constant_value(left).unwrap_or(0);
    let (left, right) = (most(p, left, kinds[0])?, most(p, right, kinds[1])?);
    Some(Kind::Bytes(match op {
        Binary::Add => left + right,
        Binary::Mul if scaled => left * right,
        Binary::Sub if least >= right => left,
        Binary::And => left.min(right),
        Binary::Or | Binary::Xor => (left.max(right) + 1).next_power_of_two() - 1,
        _ => return None,
    }))
}

impl Map {
    /// Record `op`, which gives lanes of up to `most`, wrapped to the
    /// `limit` its class holds, and answer the most each then holds.
    pub(super) fn bytes(
        &mut self,
        kinds: &HashMap<ValueId, Kind>,
        op: Op,
        most: u64,
        limit: u64,
        out: ValueId,
    ) -> Option<u64> {
        if most > LANE {
            return None;
        }
        let lane = match op {
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                let Some(&Kind::Test(relation, left, right)) = kinds.get(&condition) else {
                    return None;
                };
                Lane::Chosen(relation, [left, right, then, otherwise])
            }
            _ => Lane::Plain(op),
        };
        self.lanes.push((lane, out));
        if most > limit {
            self.lanes.push((Lane::Wrapped(out, limit), out));
        }
        Some(most.min(limit))
    }
}

impl Steps<'_> {
    pub(super) fn constant(&mut self, value: u64) -> usize {
        self.push(Step::Constant(
            u16::try_from(value).expect("a lane's number"),
        ))
    }

    pub(super) fn wrapped(&mut self, value: ValueId, limit: u64) -> usize {
        let value = self.ids[&value];
        let limit = self.constant(limit);
        self.push(Step::Binary(Binary::And, value, limit))
    }

    /// `otherwise ^ ((then ^ otherwise) & test)`.
    pub(super) fn chosen(
        &mut self,
        relation: Relation,
        [left, right, then, otherwise]: [ValueId; 4],
    ) -> usize {
        let (left, right) = (self.input(left), self.input(right));
        let test = if relation == Relation::Equal {
            let differ = self.push(Step::Binary(Binary::Xor, left, right));
            let one = self.constant(1);
            self.push(Step::Less(differ, one))
        } else {
            self.push(Step::Less(left, right))
        };
        let source = self.rebuild.source();
        let constant = |v| source.constant_value(v);
        let changed = if let Some((a, b)) = constant(then).zip(constant(otherwise)) {
            self.constant(a ^ b)
        } else {
            let (then, otherwise) = (self.input(then), self.input(otherwise));
            self.push(Step::Binary(Binary::Xor, then, otherwise))
        };
        let changed = self.push(Step::Binary(Binary::And, changed, test));
        if constant(otherwise) == Some(0) {
            return changed;
        }
        let otherwise = self.input(otherwise);
        self.push(Step::Binary(Binary::Xor, changed, otherwise))
    }
}

impl Chunk {
    /// Eight bytes from `i`: the even ones in the lanes of one word and the
    /// odd ones in those of another.
    pub(super) fn word(&self, b: &mut Builder, i: ValueId) {
        let mut data = Vec::with_capacity(self.steps.len());
        for &step in &self.steps {
            let pair = self.pair(b, i, &data, step);
            data.push(pair);
        }
        let [lo, hi] = data[self.stored];
        let hi = b.shift(W, Direction::Up, hi, 8);
        let combined = b.binary(Binary::Or, lo, hi);
        let dest = b.binary(Binary::Add, self.dest, i);
        let dest = b.convert(Class::Address, dest);
        b.store(Width::Word, dest, self.offset, combined);
    }

    fn pair(&self, b: &mut Builder, i: ValueId, data: &[[ValueId; 2]], step: Step) -> [ValueId; 2] {
        match step {
            Step::Expand(..) | Step::Positive(_) | Step::Float(..) => unreachable!(),
            Step::Constant(value) => [b.constant(W, u64::from(value) * EACH); 2],
            Step::Broadcast(value) => {
                let value = b.convert(W, value);
                let each = b.constant(W, EACH);
                [b.binary(Binary::Mul, value, each); 2]
            }
            Step::Load(address) => self.load(b, i, address),
            Step::Binary(Binary::Mul, left, right) => self.scaled(b, data, left, right),
            Step::Binary(op, left, right) => {
                [0, 1].map(|j| b.binary(op, data[left][j], data[right][j]))
            }
            Step::Less(left, right) => [0, 1].map(|j| less(b, data[left][j], data[right][j])),
            Step::Shift(direction, value, by) => data[value].map(|v| {
                let shifted = b.shift(W, direction, v, by);
                if direction == Direction::Up {
                    return shifted;
                }
                let m = b.constant(W, EACH * (LANE >> by));
                b.binary(Binary::And, shifted, m)
            }),
        }
    }

    fn load(&self, b: &mut Builder, i: ValueId, address: ValueId) -> [ValueId; 2] {
        let mask = b.constant(W, EVEN);
        let base = b.convert(W, address);
        let ptr = b.binary(Binary::Add, base, i);
        let ptr = b.convert(Class::Address, ptr);
        let word = b.load(Width::Word, ptr, self.offset);
        let hi = b.shift(W, Direction::Down, word, 8);
        [word, hi].map(|v| b.binary(Binary::And, v, mask))
    }

    fn scaled(
        &self,
        b: &mut Builder,
        data: &[[ValueId; 2]],
        left: usize,
        right: usize,
    ) -> [ValueId; 2] {
        let (lanes, by) = match (self.repeated(left), self.repeated(right)) {
            (Some(by), _) => (right, by),
            (_, Some(by)) => (left, by),
            _ => unreachable!("only a product by one number is batched"),
        };
        let by = match by {
            Step::Constant(value) => b.constant(W, u64::from(value)),
            Step::Broadcast(value) => b.convert(W, value),
            _ => unreachable!(),
        };
        data[lanes].map(|v| b.binary(Binary::Mul, v, by))
    }

    /// The step at `at`, where it holds one number in every lane.
    fn repeated(&self, at: usize) -> Option<Step> {
        Some(self.steps[at]).filter(|step| matches!(step, Step::Constant(_) | Step::Broadcast(_)))
    }
}

/// Taking `right` from `left` with each lane's top bit set leaves that bit
/// where `left` is no less.
fn less(b: &mut Builder, left: ValueId, right: ValueId) -> ValueId {
    let top = b.constant(W, EACH << 15);
    let left = b.binary(Binary::Or, left, top);
    let kept = b.binary(Binary::Sub, left, right);
    let less = b.binary(Binary::Xor, kept, top);
    let less = b.shift(W, Direction::Down, less, 15);
    let ones = b.constant(W, EACH);
    let less = b.binary(Binary::And, less, ones);
    let each = b.constant(W, LANE);
    b.binary(Binary::Mul, less, each)
}
