//! A clamped coordinate has constant stride only between its two edges.
//! Check the lower edge at entry and shorten the run at the upper edge.
//! Coordinates invariant across a row can keep their scalar choices.
use super::{
    Binary, Builder, Class, Direction, HashMap, Kind, Lane, Map, Op, Program, Rebuild, RegionId,
    Relation, ValueId, W,
};

pub(super) enum Limit {
    Lower(ValueId, ValueId),
    Upper(ValueId, ValueId),
}

type Kinds = HashMap<ValueId, Kind>;
fn kind(k: &Kinds, v: ValueId) -> Kind {
    k.get(&v).copied().unwrap_or(Kind::Scalar)
}

impl Map {
    pub(super) fn stencil_op(
        &mut self,
        p: &Program,
        k: &mut Kinds,
        op: Op,
        out: ValueId,
    ) -> Option<()> {
        let result = match op {
            Op::Shift {
                direction: Direction::Up,
                by: 1,
                value,
            } if matches!(kind(k, value), Kind::Index) => {
                self.paired = true;
                self.addresses.push((op, out));
                Kind::Pair
            }
            Op::Compare {
                relation,
                left,
                right,
            } => {
                if matches!(kind(k, left), Kind::Scalar) && matches!(kind(k, right), Kind::Scalar) {
                    self.addresses.push((op, out));
                }
                Kind::Test(relation, left, right)
            }
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } if matches!(kind(k, right), Kind::Scalar) => {
                self.addresses.push((op, out));
                self.lower(kind(k, left), left, right)?
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => return self.choice(p, k, condition, then_region, else_region, out),
            _ => return self.stencil_value(p, k, op, out),
        };
        k.insert(out, result);
        Some(())
    }

    fn stencil_value(&mut self, p: &Program, k: &mut Kinds, op: Op, out: ValueId) -> Option<()> {
        let result = match op {
            Op::Binary {
                op: Binary::Xor,
                left,
                right,
            } if matches!(kind(k, left), Kind::Float)
                && p.constant_value(right) == Some(self.walk.format?.sign())
                && super::word_limit(p.class(out)) >= self.walk.format?.greatest() =>
            {
                Kind::Flipped(left)
            }
            _ => return self.record(p, k, op, out, false),
        };
        k.insert(out, result);
        Some(())
    }

    fn lower(&mut self, stride: Kind, left: ValueId, right: ValueId) -> Option<Kind> {
        match stride {
            Kind::Scalar => Some(Kind::Scalar),
            Kind::Index | Kind::Pair => {
                self.clamps.push(Limit::Lower(left, right));
                Some(stride)
            }
            _ => None,
        }
    }

    fn choice(
        &mut self,
        p: &Program,
        k: &mut Kinds,
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
        out: ValueId,
    ) -> Option<()> {
        let Kind::Test(rel, left, right) = kind(k, condition) else {
            return None;
        };
        let result = match (kind(k, left), kind(k, right), rel) {
            (Kind::Flipped(value), Kind::Scalar, Relation::Less)
                if p.constant_value(right) == Some(self.walk.format?.infinity() + 1)
                    && yields_zero(p, then_region) =>
            {
                self.positive(p, value, else_region, out)?;
                Kind::Float
            }
            (Kind::Scalar, Kind::Scalar, _) => {
                let then = self.scalar_arm(p, k, then_region)?;
                let otherwise = self.scalar_arm(p, k, else_region)?;
                self.addresses.push((
                    Op::Select {
                        condition,
                        then,
                        otherwise,
                    },
                    out,
                ));
                Kind::Scalar
            }
            (Kind::Scalar, stride @ (Kind::Index | Kind::Pair), Relation::Less)
                if identity(p, then_region, left) && identity(p, else_region, right) =>
            {
                self.clamps.push(Limit::Upper(right, left));
                self.addresses.push((Op::Convert { value: right }, out));
                stride
            }
            (Kind::Index | Kind::Pair, Kind::Scalar, Relation::Less) => {
                self.bounds.push((left, right));
                return self.checked_load(p, k, then_region, out);
            }
            _ => return None,
        };
        k.insert(out, result);
        Some(())
    }

    // Flipping the sign maps -0 through -infinity to [0, infinity].
    // NaNs lie outside that interval. Squaring preserves +0, so moving
    // the mask before a chain of squares is exact for the skipped lanes.
    fn positive(&mut self, p: &Program, value: ValueId, arm: RegionId, out: ValueId) -> Option<()> {
        let f = self.walk.format?;
        let mut previous = value;
        let mut squares = 0;
        for (&op, results) in p.walk(arm) {
            let &[id] = results else { return None };
            let Op::Float { float, operands } = op else {
                return None;
            };
            if float.format != f
                || float.operation != barb::float::Operation::Mul
                || p.values(operands) != [previous, previous]
            {
                return None;
            }
            squares += 1;
            previous = id;
        }
        if p.yielded(arm)? != [previous] {
            return None;
        }
        self.lanes.push((Lane::Positive(value, squares), out));
        Some(())
    }

    fn scalar_arm(&mut self, p: &Program, k: &Kinds, region: RegionId) -> Option<ValueId> {
        let &[value] = p.yielded(region)? else {
            return None;
        };
        for (&op, outs) in p.walk(region) {
            let &[out] = outs else {
                return None;
            };
            if !matches!(
                op,
                Op::Constant { .. }
                    | Op::Convert { .. }
                    | Op::Binary {
                        op: Binary::Add | Binary::Sub | Binary::Monus,
                        ..
                    }
            ) || p.operands(&op).any(|v| !matches!(kind(k, v), Kind::Scalar))
            {
                return None;
            }
            self.addresses.push((op, out));
        }
        matches!(kind(k, value), Kind::Scalar).then_some(value)
    }

    fn checked_load(
        &mut self,
        p: &Program,
        k: &mut Kinds,
        region: RegionId,
        out: ValueId,
    ) -> Option<()> {
        let (load, loaded) = p.walk(region).next_back()?;
        if !matches!(load, Op::Load { .. }) || loaded != p.yielded(region)? {
            return None;
        }
        for (&op, outs) in p.walk(region).take(p.ops(region).len() - 1) {
            let &[id] = outs else {
                return None;
            };
            if !matches!(
                op,
                Op::Constant { .. } | Op::Convert { .. } | Op::Binary { .. } | Op::Shift { .. }
            ) {
                return None;
            }
            self.record(p, k, op, id, false)?;
        }
        self.record(p, k, *load, out, false)
    }

    pub(super) fn limit_run(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        mut bad: ValueId,
        mut n: ValueId,
    ) -> (ValueId, ValueId) {
        if self.paired {
            // Both the input counter and the byte span must fit one word.
            let bits = super::floats::scale(self.walk.format.unwrap()) + 1;
            let max = b.constant(W, u64::MAX >> bits);
            let overflow = b.compare(Relation::Less, max, n);
            bad = b.binary(Binary::Or, bad, overflow);
        }
        if self.clamps.is_empty() {
            return (bad, n);
        }
        for limit in &self.clamps {
            match *limit {
                Limit::Lower(at, min) => {
                    let below = b.compare(Relation::Less, r.value(at), r.value(min));
                    bad = b.binary(Binary::Or, bad, below);
                }
                Limit::Upper(at, max) => {
                    let room = b.binary_at(W, Binary::Monus, r.value(max), r.value(at));
                    let room = if self.paired {
                        b.shift(W, Direction::Down, room, 1)
                    } else {
                        room
                    };
                    let shorter = b.compare(Relation::Less, room, n);
                    let shorter = b.convert(Class::fixed(1), shorter);
                    n = b.select(shorter, room, n);
                }
            }
        }
        let mask = b.constant(W, !(self.lanes() - 1));
        let n = b.binary(Binary::And, n, mask);
        let zero = b.constant(W, 0);
        let empty = b.compare(Relation::Equal, n, zero);
        (b.binary(Binary::Or, bad, empty), n)
    }
}
fn identity(p: &Program, region: RegionId, value: ValueId) -> bool {
    p.ops(region).is_empty() && p.yielded(region) == Some(&[value][..])
}

fn yields_zero(p: &Program, arm: RegionId) -> bool {
    matches!(p.yielded(arm),Some(&[v]) if p.constant_value(v)==Some(0))
        && p.ops(arm)
            .iter()
            .all(|op| matches!(op, Op::Constant { .. }))
}
