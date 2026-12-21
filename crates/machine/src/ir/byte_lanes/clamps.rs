//! A clamped coordinate has unit stride only between its two edges.
//! Check the lower edge at entry and shorten the run at the upper edge.
//! Coordinates invariant across a row can keep their scalar choices.
use super::{
    Binary, Builder, Class, HashMap, Kind, Map, Op, Program, Rebuild, RegionId, Relation, ValueId,
    W,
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
            Op::Compare {
                relation,
                left,
                right,
            } => Kind::Test(relation, left, right),
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } if matches!(kind(k, right), Kind::Scalar) => {
                self.addresses.push((op, out));
                match kind(k, left) {
                    Kind::Scalar => Kind::Scalar,
                    Kind::Index => {
                        self.clamps.push(Limit::Lower(left, right));
                        Kind::Index
                    }
                    _ => return None,
                }
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => return self.choice(p, k, condition, then_region, else_region, out),
            _ => return self.record(p, k, op, out, false),
        };
        k.insert(out, result);
        Some(())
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
            (Kind::Scalar, Kind::Scalar, _) => {
                self.addresses.push((
                    Op::Compare {
                        relation: rel,
                        left,
                        right,
                    },
                    condition,
                ));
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
            (Kind::Scalar, Kind::Index, Relation::Less)
                if identity(p, then_region, left) && identity(p, else_region, right) =>
            {
                self.clamps.push(Limit::Upper(right, left));
                self.addresses.push((Op::Convert { value: right }, out));
                Kind::Index
            }
            (Kind::Index, Kind::Scalar, Relation::Less) => {
                self.bounds.push((left, right));
                return self.checked_load(p, k, then_region, out);
            }
            _ => return None,
        };
        k.insert(out, result);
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
