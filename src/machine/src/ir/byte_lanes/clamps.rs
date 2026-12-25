//! A clamped coordinate has constant stride only between its two edges.
//! Check the lower edge at entry and shorten the run at the upper edge.
//! Coordinates invariant across a row can keep their scalar choices.
use super::{
    Binary, Builder, Class, Direction, HashMap, Kind, Lane, Map, Op, Pairing, Program, Rebuild,
    RegionId, Relation, ValueId, W,
};

pub(super) enum Limit {
    Lower(ValueId, ValueId),
    Even(ValueId),
    Half(ValueId, ValueId),
    Upper(ValueId, ValueId),
}

type Kinds = HashMap<ValueId, Kind>;
pub(super) fn kind(k: &Kinds, v: ValueId) -> Kind {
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
            } if matches!(kind(k, value), Kind::Index) && self.walk.format.is_some() => {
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
                self.wrap_past(p, k, relation, [left, right])?;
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
            _ => return self.chosen_limit(p, k, op, out),
        };
        k.insert(out, result);
        Some(())
    }

    /// Gives lanes to a byte less a number, where the test of it answers the
    /// same modulo 2^8 as modulo 2^64.
    fn wrap_past(
        &mut self,
        p: &Program,
        k: &Kinds,
        relation: Relation,
        [left, right]: [ValueId; 2],
    ) -> Option<()> {
        if matches!(kind(k, right), Kind::Past(..)) {
            return None;
        }
        if let Kind::Past(byte, by) = kind(k, left) {
            // From 256 less the number up, a byte may have wrapped.
            let below = p.constant_value(right)?;
            if relation != Relation::Less || below > 256 - by {
                return None;
            }
            self.lanes.push((Lane::Past(byte, by), left));
        }
        Some(())
    }

    /// A float kept above zero by a choice of values, which a branch may have
    /// been written as before its loop is batched.
    fn chosen_limit(&mut self, p: &Program, k: &mut Kinds, op: Op, out: ValueId) -> Option<()> {
        let result = match op {
            Op::Convert { value } if self.tests_below_zero(p, k, value).is_some() => kind(k, value),
            Op::Select {
                condition,
                then,
                otherwise,
            } if p.constant_value(then) == Some(0)
                && self.tests_below_zero(p, k, condition) == Some(otherwise) =>
            {
                self.lanes.push((Lane::Positive(otherwise, 0), out));
                Kind::Float
            }
            _ => return self.stencil_value(p, k, op, out),
        };
        k.insert(out, result);
        Some(())
    }

    fn stencil_value(&mut self, p: &Program, k: &mut Kinds, op: Op, out: ValueId) -> Option<()> {
        let result = match op {
            Op::Shift {
                direction: Direction::Down,
                by: 1,
                value,
            } if matches!(kind(k, value), Kind::Index)
                && self.walk.format == Some(super::Format::Binary64) =>
            {
                self.clamps.push(Limit::Even(value));
                self.addresses.push((op, out));
                Kind::Half(Pairing::Centers)
            }
            Op::Convert { value }
                if matches!(kind(k, value), Kind::Index) && p.class(out) == Class::fixed(1) =>
            {
                Kind::Parity(value)
            }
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
            _ => return self.record(p, k, op, out),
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
        if let Some(value) = self.tests_below_zero(p, k, condition)
            && yields_zero(p, then_region)
        {
            self.positive(p, value, else_region, out)?;
            k.insert(out, Kind::Float);
            return Some(());
        }
        let Kind::Test(rel, left, right) = kind(k, condition) else {
            return None;
        };
        let result = match (kind(k, left), kind(k, right), rel) {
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
            _ => return self.interpolate(p, k, condition, [then_region, else_region], out),
        };
        k.insert(out, result);
        Some(())
    }

    fn interpolate(
        &mut self,
        p: &Program,
        k: &mut Kinds,
        test: ValueId,
        arms: [RegionId; 2],
        out: ValueId,
    ) -> Option<()> {
        let Kind::Test(rel, left, right) = kind(k, test) else {
            return None;
        };
        let [yes, no] = arms;
        let result = match (kind(k, left), kind(k, right), rel) {
            (Kind::Scalar, stride @ Kind::Half(_), Relation::Less)
                if capped(p, yes, left) && identity(p, no, right) =>
            {
                self.clamps.push(Limit::Half(right, left));
                self.addresses.push((Op::Convert { value: right }, out));
                stride
            }
            (Kind::Half(_), Kind::Scalar, Relation::Less) => {
                self.clamps.push(Limit::Half(left, right));
                return self.checked_load(p, k, yes, out);
            }
            (Kind::Parity(index), Kind::Scalar, Relation::Equal)
                if p.constant_value(right) == Some(1) =>
            {
                let (base, _) = self.neighbor(p, k, yes, Binary::Add)?;
                let (other, minus) = self.neighbor(p, k, no, Binary::Monus)?;
                if base != other {
                    return None;
                }
                self.clamps.push(Limit::Even(index));
                self.addresses.push((Op::Convert { value: minus }, out));
                Kind::Half(Pairing::Neighbors)
            }
            _ => return None,
        };
        k.insert(out, result);
        Some(())
    }

    fn neighbor(
        &mut self,
        p: &Program,
        k: &mut Kinds,
        arm: RegionId,
        expected: Binary,
    ) -> Option<(ValueId, ValueId)> {
        let &[v] = p.yielded(arm)? else { return None };
        let (op, outs) = p.walk(arm).next_back()?;
        let Op::Binary {
            op: actual,
            left,
            right,
        } = *op
        else {
            return None;
        };
        if outs != [v]
            || actual != expected
            || p.constant_value(right) != Some(1)
            || !matches!(kind(k, left), Kind::Half(Pairing::Centers))
        {
            return None;
        }
        for (&op, results) in p.walk(arm).take(p.ops(arm).len() - 1) {
            let &[id] = results else { return None };
            if !matches!(op, Op::Constant { .. }) {
                return None;
            }
            self.addresses.push((op, id));
        }
        if actual == Binary::Monus {
            self.clamps.push(Limit::Lower(left, right));
        }
        self.addresses.push((*op, v));
        k.insert(v, Kind::Half(Pairing::Centers));
        Some((left, v))
    }

    /// The float that `condition` asks is at most zero.
    fn tests_below_zero(&self, p: &Program, k: &Kinds, condition: ValueId) -> Option<ValueId> {
        let Kind::Test(Relation::Less, left, right) = kind(k, condition) else {
            return None;
        };
        let Kind::Flipped(value) = kind(k, left) else {
            return None;
        };
        (p.constant_value(right) == Some(self.walk.format?.infinity() + 1)).then_some(value)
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
            self.record(p, k, op, id)?;
        }
        self.record(p, k, *load, out)
    }

    fn check_span(&self, b: &mut Builder, refused: &mut Vec<ValueId>, n: ValueId) {
        if self.paired || self.expands {
            // Both the input counter and the byte span must fit one word.
            let bits = super::floats::scale(self.walk.format.unwrap()) + 1;
            let max = b.constant(W, u64::MAX >> bits);
            refused.push(b.compare(Relation::Less, max, n));
        }
    }

    pub(super) fn limit_run(
        &self,
        r: &Rebuild<'_>,
        b: &mut Builder,
        refused: &mut Vec<ValueId>,
        mut n: ValueId,
    ) -> ValueId {
        self.check_span(b, refused, n);
        if self.clamps.is_empty() {
            return n;
        }
        for limit in &self.clamps {
            match *limit {
                Limit::Lower(at, min) => {
                    refused.push(b.compare(Relation::Less, r.value(at), r.value(min)));
                }
                Limit::Even(at) => {
                    let low = b.convert(Class::fixed(1), r.value(at));
                    let one = b.constant(W, 1);
                    refused.push(b.compare(Relation::Equal, low, one));
                }
                Limit::Half(at, max) | Limit::Upper(at, max) => {
                    let room = b.binary_at(W, Binary::Monus, r.value(max), r.value(at));
                    let room = match limit {
                        // Reserve one neighbor on either side before doubling.
                        Limit::Half(..) => {
                            let two = b.constant(W, 2);
                            let inside = b.binary(Binary::Monus, room, two);
                            b.shift(W, Direction::Up, inside, 1)
                        }
                        _ if self.paired => b.shift(W, Direction::Down, room, 1),
                        _ => room,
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
        refused.push(b.compare(Relation::Equal, n, zero));
        n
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

fn capped(p: &Program, arm: RegionId, cap: ValueId) -> bool {
    identity(p, arm, cap)
        || (matches!(p.ops(arm),[Op::Convert{value}] if *value==cap)
            && p.walk(arm)
                .next()
                .is_some_and(|(_, outs)| p.yielded(arm) == Some(outs)))
}
