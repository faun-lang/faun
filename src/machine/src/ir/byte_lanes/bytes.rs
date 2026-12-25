//! Bytes held in lanes of 16 bits, so that a sum or product of two keeps
//! its carry until the lane is wrapped to the byte stored.

use super::{
    Binary, Builder, Chunk, Class, Direction, EVEN, Goal, HashMap, Held, Kept, Kind, Lane, Map, Op,
    Program, Relation, Step, Steps, ValueId, W, Walk, Width, word_limit,
};

/// The most a lane holds, and the most one compared as signed does.
pub(super) const LANE: u64 = 0xffff;
const SIGNED: u64 = 0x7fff;
const EACH: u64 = 0x0001_0001_0001_0001;

/// What each lane of a value holds: a byte, or a number the loop does not
/// change.
pub(super) fn held(p: &Program, v: ValueId, kind: Kind) -> Option<Held> {
    match kind {
        Kind::Bytes(held) => Some(held),
        Kind::Scalar => {
            let any = || Held::up_to(word_limit(p.class(v)));
            let held = p.constant_value(v).map_or_else(any, Held::exactly);
            (held.most <= LANE).then_some(held)
        }
        _ => None,
    }
}

/// Whether lanes can be tested as signed numbers, one of the two being of
/// bytes.
pub(super) fn tested(
    p: &Program,
    tests: [ValueId; 2],
    get: impl Fn(ValueId) -> Kind,
) -> Option<()> {
    let mut bytes = false;
    for v in tests {
        let kind = get(v);
        bytes |= matches!(kind, Kind::Bytes(_) | Kind::Past(..));
        if !matches!(kind, Kind::Past(..)) && held(p, v, kind)?.most > SIGNED {
            return None;
        }
    }
    bytes.then_some(())
}

pub(super) fn classify(
    p: &Program,
    op: Op,
    out: ValueId,
    walk: &Walk,
    get: impl Fn(ValueId) -> Kind,
) -> Option<Kind> {
    let held = |v| held(p, v, get(v));
    let bytes = |values: &[ValueId]| values.iter().any(|&v| matches!(get(v), Kind::Bytes(_)));
    match op {
        Op::Constant { .. } => Some(Kind::Scalar),
        Op::Convert { value } => match get(value) {
            Kind::Past(..) => None,
            kind => Some(kind),
        },
        Op::Binary { op, left, right } => {
            combined(op, [left, right], walk, &get, held).or_else(|| {
                (op == Binary::Sub && word_limit(p.class(out)) == u64::MAX)
                    .then(|| past(p, left, get(left), right))?
            })
        }
        Op::Load {
            width: Width::Byte,
            address,
            offset,
        } if offset == walk.offset && matches!(get(address), Kind::Index) => {
            Some(Kind::Bytes(Held::BYTE))
        }
        Op::Shift {
            direction,
            value,
            by,
        } if by < 16 && bytes(&[value]) => Some(Kind::Bytes(held(value)?.shifted(direction, by))),
        Op::Select {
            condition,
            then,
            otherwise,
        } => {
            let Kind::Test(_, left, right) = get(condition) else {
                return None;
            };
            tested(p, [left, right], &get)?;
            Some(Kind::Bytes(held(then)?.or(held(otherwise)?)))
        }
        _ => None,
    }
}

/// A byte less a number a byte can be.
fn past(p: &Program, byte: ValueId, kind: Kind, number: ValueId) -> Option<Kind> {
    let by = p.constant_value(number)?;
    ((1..=255).contains(&by) && matches!(kind, Kind::Bytes(held) if held.most <= 255))
        .then_some(Kind::Past(byte, by))
}

/// What `op` gives of two values, unless a lane would carry into the next
/// or borrow from it. A map may be left to words, which cannot multiply lane
/// by lane.
fn combined(
    op: Binary,
    [left, right]: [ValueId; 2],
    walk: &Walk,
    get: impl Fn(ValueId) -> Kind,
    held: impl Fn(ValueId) -> Option<Held>,
) -> Option<Kind> {
    let kinds = [get(left), get(right)];
    match (op, kinds) {
        (Binary::Add | Binary::Sub, [Kind::Index, Kind::Scalar])
        | (Binary::Add, [Kind::Scalar, Kind::Index]) => return Some(Kind::Index),
        _ if !kinds.iter().any(|kind| matches!(kind, Kind::Bytes(_))) => return None,
        _ => {}
    }
    let multiplies = walk.dest.is_none() || kinds.iter().any(|kind| matches!(kind, Kind::Scalar));
    let (left, right) = (held(left)?, held(right)?);
    Some(Kind::Bytes(match op {
        Binary::Add => Held {
            least: left.least + right.least,
            most: left.most + right.most,
        },
        Binary::Mul if multiplies => Held {
            least: left.least * right.least,
            most: left.most * right.most,
        },
        Binary::Sub if left.least >= right.most => Held {
            least: left.least - right.most,
            most: left.most - right.least,
        },
        Binary::And => Held::up_to(left.most.min(right.most)),
        Binary::Or | Binary::Xor => {
            Held::up_to((left.most.max(right.most) + 1).next_power_of_two() - 1)
        }
        _ => return None,
    }))
}

impl Map {
    /// Record `op`, which gives lanes of `held`, wrapped to the `limit` its
    /// class holds, and answer what each then holds.
    pub(super) fn bytes(
        &mut self,
        kinds: &HashMap<ValueId, Kind>,
        op: Op,
        held: Held,
        limit: u64,
        out: ValueId,
    ) -> Option<Held> {
        if held.most > LANE {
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
        if held.most <= limit {
            return Some(held);
        }
        self.lanes.push((Lane::Wrapped(out, limit), out));
        Some(Held::up_to(limit))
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

    /// All ones in the lanes where `left` is related to `right`, and
    /// otherwise zero.
    fn test(&mut self, relation: Relation, left: ValueId, right: ValueId) -> usize {
        let (left, right) = (self.input(left), self.input(right));
        if relation == Relation::Equal {
            let differ = self.push(Step::Binary(Binary::Xor, left, right));
            let one = self.constant(1);
            self.push(Step::Less(differ, one))
        } else {
            self.push(Step::Less(left, right))
        }
    }

    pub(super) fn kept(&mut self, kept: Kept) -> usize {
        let mut test = self.test(kept.relation, kept.left, kept.right);
        if !kept.when {
            let ones = self.constant(LANE);
            test = self.push(Step::Binary(Binary::Xor, test, ones));
        }
        let term = match kept.term {
            Some(term) => self.input(term),
            None => self.constant(1),
        };
        self.push(Step::Binary(Binary::And, test, term))
    }

    pub(super) fn past(&mut self, byte: ValueId, by: u64) -> usize {
        let byte = self.ids[&byte];
        let up = self.constant(256 - by);
        let past = self.push(Step::Binary(Binary::Add, byte, up));
        let mask = self.constant(255);
        self.push(Step::Binary(Binary::And, past, mask))
    }

    /// `otherwise ^ ((then ^ otherwise) & test)`.
    pub(super) fn chosen(
        &mut self,
        relation: Relation,
        [left, right, then, otherwise]: [ValueId; 4],
    ) -> usize {
        let test = self.test(relation, left, right);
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
        let Goal::Map { dest, stored } = self.goal else {
            unreachable!("a map")
        };
        let mut data = Vec::with_capacity(self.steps.len());
        for &step in &self.steps {
            let pair = self.pair(b, i, &data, step);
            data.push(pair);
        }
        let [lo, hi] = data[stored];
        let hi = b.shift(W, Direction::Up, hi, 8);
        let combined = b.binary(Binary::Or, lo, hi);
        let dest = b.binary(Binary::Add, dest, i);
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
