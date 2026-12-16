//! Delay arithmetic read by only one arm until that arm runs.
//! After lowering, fields of one product can have different readers.

use super::{Op, Program, Range, RegionId, ValueId};

#[derive(Clone, Copy, Default)]
enum Reads {
    #[default]
    None,
    One(RegionId),
    Many,
}

struct Plan {
    reads: Vec<Reads>,
    prefix: Vec<Vec<usize>>,
    moved: Vec<bool>,
}

pub(super) fn sink(p: &mut Program) {
    if !p.ops.iter().any(|op| matches!(op, Op::Float { .. })) {
        return;
    }
    let mut plan = Plan {
        reads: vec![Reads::None; p.values_count()],
        prefix: vec![vec![]; p.regions.len()],
        moved: vec![false; p.ops.len()],
    };
    let mut parents = vec![None; p.regions.len()];
    for body in p.bodies() {
        plan.visit(p, body, &mut parents);
    }
    if plan.moved.contains(&true) {
        plan.apply(p);
    }
}

impl Plan {
    fn read(&mut self, value: ValueId, region: RegionId) {
        let slot = &mut self.reads[value.index()];
        *slot = match *slot {
            Reads::None => Reads::One(region),
            Reads::One(r) if r == region => Reads::One(r),
            _ => Reads::Many,
        }
    }

    fn visit(&mut self, p: &Program, id: RegionId, parents: &mut [Option<RegionId>]) {
        let region = p.region(id);
        if let Some(exit) = region.terminator {
            for &value in p.values(exit.values) {
                self.read(value, id);
            }
        }
        for at in region.ops.range().rev() {
            let op = &p.ops[at];
            let mut here = id;
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    for child in [then_region, else_region] {
                        parents[child.index()] = Some(id);
                        self.visit(p, child, parents);
                    }
                }
                Op::Loop { body, .. } => self.visit(p, body, parents),
                Op::Float { .. } => {
                    if let [result] = p.values(p.results[at])
                        && let Reads::One(arm) = self.reads[result.index()]
                        && parents[arm.index()] == Some(id)
                    {
                        self.moved[at] = true;
                        self.prefix[arm.index()].push(at);
                        here = arm;
                    }
                }
                _ => {}
            }
            for value in p.operands(op) {
                self.read(value, here);
            }
        }
    }

    fn apply(self, p: &mut Program) {
        let mut ops = Vec::with_capacity(p.ops.len());
        let mut results = Vec::with_capacity(p.ops.len());
        for (region, prefix) in p.regions.iter_mut().zip(self.prefix) {
            let start = ops.len();
            let kept = region.ops.range().filter(|&at| !self.moved[at]);
            for at in prefix.into_iter().rev().chain(kept) {
                ops.push(p.ops[at]);
                results.push(p.results[at]);
            }
            region.ops = Range::of(start, ops.len() - start);
        }
        p.ops = ops;
        p.results = results;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Class, test_support::returned, validate};
    use barb::float::{Float, Format, Operation};

    #[test]
    fn delays_a_chain_but_keeps_the_shared_operand() {
        let add = Float {
            format: Format::Binary64,
            operation: Operation::Add,
        };
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let f = Class::fixed(64);
            let x = b.constant(f, 1.0f64.to_bits());
            let shared = b.float(add, &[x, x]);
            let twice = b.float(add, &[shared, shared]);
            let more = b.float(add, &[twice, shared]);
            let cond = b.constant(Class::Word, 1);
            let result = b.if_(cond, &[f], |b| b.yield_(&[more]), |b| b.yield_(&[shared]))[0];
            let word = b.convert(Class::Word, result);
            b.ret(&[word]);
        });
        let expected = returned(&p, main);
        sink(&mut p);
        validate(&p).unwrap();
        assert_eq!(returned(&p, main), expected);
        let outer = p.ops(p.function(main).body().unwrap());
        let floats = |ops: &[Op]| {
            ops.iter()
                .filter(|op| matches!(op, Op::Float { .. }))
                .count()
        };
        assert_eq!(floats(outer), 1);
        let arm = outer
            .iter()
            .find_map(|op| match op {
                Op::If { then_region, .. } => Some(*then_region),
                _ => None,
            })
            .unwrap();
        assert_eq!(floats(p.ops(arm)), 2);
    }
}
