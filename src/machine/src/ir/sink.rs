//! Delay arithmetic and its loads read by only one arm until that arm runs,
//! however deep the arm, but never into a loop, which would run it again.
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
    parents: Vec<Option<(RegionId, usize)>>,
    reads: Vec<Reads>,
    /// Instructions delayed into each arm, in reverse execution order.
    prefix: Vec<Vec<usize>>,
    moved: Vec<bool>,
    moves: usize,
    /// Loop bodies, which hold what they read but take nothing delayed.
    loops: Vec<bool>,
}

/// How many branches deep an instruction is delayed at most: each round
/// moves it into the outermost arm that reads it.
const ROUNDS: usize = 4;

pub(crate) fn sink(p: &mut Program) {
    let mut candidates = p.bodies().filter(|&body| branches(p, body)).peekable();
    if candidates.peek().is_none() {
        return;
    }
    let mut plan = Plan {
        parents: vec![None; p.regions.len()],
        reads: vec![Reads::None; p.values_count()],
        prefix: vec![vec![]; p.regions.len()],
        moved: vec![false; p.ops.len()],
        moves: 0,
        loops: vec![false; p.regions.len()],
    };
    for body in candidates {
        for _ in 0..ROUNDS {
            let before = plan.moves;
            plan.visit(p, body);
            if plan.moves == before {
                break;
            }
        }
    }
    if plan.moves > 0 {
        plan.apply(p);
    }
}

fn branches(p: &Program, body: RegionId) -> bool {
    p.ops(body).iter().any(|op| match *op {
        Op::If { .. } => true,
        Op::Loop { body, .. } => branches(p, body),
        _ => false,
    })
}

const fn delays(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary { .. }
            | Op::Float { .. }
            | Op::Load { .. }
            | Op::Convert { .. }
            | Op::Shift { .. }
            | Op::SwapBytes { .. }
    )
}

impl Plan {
    /// Note that `region` reads `value`. Reads in different arms are one
    /// read in the innermost region holding both, where branches nest.
    fn read(&mut self, value: ValueId, region: RegionId) {
        let slot = self.reads[value.index()];
        self.reads[value.index()] = match slot {
            Reads::None => Reads::One(region),
            Reads::One(r) if r == region => Reads::One(r),
            Reads::One(r) => self.holding_both(r, region).map_or(Reads::Many, Reads::One),
            Reads::Many => Reads::Many,
        }
    }

    fn ancestors(&self, region: RegionId) -> impl Iterator<Item = RegionId> + '_ {
        std::iter::successors(Some(region), |&r| self.parents[r.index()].map(|(p, _)| p))
    }

    fn holding_both(&self, a: RegionId, b: RegionId) -> Option<RegionId> {
        self.ancestors(a)
            .find(|&r| self.ancestors(b).any(|other| other == r))
    }

    /// The arm of a branch in `id` that holds `region`, where one does.
    fn arm_within(&self, id: RegionId, region: RegionId) -> Option<RegionId> {
        self.ancestors(region)
            .find(|&r| self.parents[r.index()].is_some_and(|(p, _)| p == id))
            .filter(|&r| !self.loops[r.index()])
    }

    fn destination(
        &mut self,
        p: &Program,
        id: RegionId,
        at: usize,
        barrier: usize,
    ) -> Option<RegionId> {
        if !delays(&p.ops[at]) {
            return None;
        }
        let [result] = p.values(p.results[at]) else {
            return None;
        };
        let Reads::One(reader) = std::mem::take(&mut self.reads[result.index()]) else {
            return None;
        };
        let arm = self.arm_within(id, reader)?;
        let (parent, branch) = self.parents[arm.index()]?;
        if parent != id || matches!(p.ops[at], Op::Load { .. }) && branch > barrier {
            return None;
        }
        Some(arm)
    }

    // Return whether a load can cross this whole region. Reuse the
    // bottom-up walk so nested tests cost one visit per instruction.
    fn visit(&mut self, p: &Program, id: RegionId) -> bool {
        let region = p.region(id);
        if let Some(exit) = region.terminator {
            for &value in p.values(exit.values) {
                self.read(value, id);
            }
        }
        let mut barrier = region.ops.range().end;
        for at in region.ops.range().rev() {
            if !self.moved[at] && !self.instruction(p, id, at, barrier) {
                barrier = at;
            }
        }
        // The parent adds new instructions only after both arms finish.
        // A previous round's prefix can move deeper in this round. Every
        // instruction eligible for delay preserves memory.
        let mut prefix = std::mem::take(&mut self.prefix[id.index()]);
        prefix.retain(|&at| {
            let before = self.moves;
            self.instruction(p, id, at, barrier);
            self.moves == before
        });
        self.prefix[id.index()] = prefix;
        barrier == region.ops.range().end
    }

    fn instruction(&mut self, p: &Program, id: RegionId, at: usize, barrier: usize) -> bool {
        let op = &p.ops[at];
        let (mut here, mut preserves) = (id, super::common::keeps_memory(*op));
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                preserves = self.visit_child(p, (id, at), then_region);
                preserves &= self.visit_child(p, (id, at), else_region);
            }
            Op::Loop { body, .. } => {
                self.loops[body.index()] = true;
                self.visit_child(p, (id, at), body);
            }
            _ => {
                if let Some(arm) = self.destination(p, id, at, barrier) {
                    self.moved[at] = true;
                    self.moves += 1;
                    self.prefix[arm.index()].push(at);
                    here = arm;
                }
            }
        }
        for value in p.operands(op) {
            self.read(value, here);
        }
        preserves
    }

    fn visit_child(&mut self, p: &Program, parent: (RegionId, usize), child: RegionId) -> bool {
        self.parents[child.index()] = Some(parent);
        self.visit(p, child)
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
    use crate::ir::{Binary, Builder, Class, Direction, test_support::returned, validate};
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
            let more = b.fit_word(Class::fixed(63), more);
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

    #[test]
    fn delays_a_word_with_the_swap_of_its_bytes() {
        use crate::ir::{Offset, Width};
        let (mut p, main) = Program::new("main");
        let data = p.global(&[1, 2, 3, 4, 5, 6, 7, 8]);
        p.define(main, |b, _| {
            let address = b.address_of(data);
            let word = Class::fixed(64);
            let read = b.load_as(Width::Bits64, address, Offset::Bytes(0), word);
            let swapped = b.swap_bytes(64, read);
            let none = b.constant(word, 0);
            let cond = b.constant(Class::Word, 1);
            let result = b.if_(
                cond,
                &[word],
                |b| b.yield_(&[swapped]),
                |b| b.yield_(&[none]),
            )[0];
            let result = b.convert(Class::Word, result);
            b.ret(&[result]);
        });
        check_load(p, main, false);
    }

    fn check_load(mut p: Program, main: crate::ir::FunctionId, overwrite: bool) {
        let expected = returned(&p, main);
        sink(&mut p);
        validate(&p).unwrap();
        assert_eq!(returned(&p, main), expected);
        let outer = p.ops(p.function(main).body().unwrap());
        let stayed = outer.iter().any(|op| matches!(op, Op::Load { .. }));
        assert_eq!(stayed, overwrite);
    }

    #[test]
    fn delays_a_load_across_nested_tests_only_if_neither_arm_writes() {
        use crate::ir::{Offset, Width};
        for overwrite in [false, true] {
            let (mut p, main) = Program::new("main");
            let data = p.global(&[0; 8]);
            p.define(main, |b, _| {
                let address = b.address_of(data);
                let one = b.constant(Class::Word, 1);
                let read = b.load(Width::Word, address, Offset::Bytes(0));
                let branch = b.if_(
                    one,
                    &[Class::Word],
                    |b| {
                        let inner = b.if_(
                            one,
                            &[Class::Word],
                            |b| {
                                if overwrite {
                                    b.store(Width::Word, address, Offset::Bytes(0), one);
                                }
                                b.yield_(&[one]);
                            },
                            |b| b.yield_(&[one]),
                        );
                        b.yield_(&inner);
                    },
                    |b| b.yield_(&[one]),
                );
                let answer = b.if_(
                    branch[0],
                    &[Class::Word],
                    |b| b.yield_(&[read]),
                    |b| b.yield_(&[one]),
                );
                b.ret(&answer);
            });
            check_load(p, main, overwrite);
        }
    }

    #[test]
    fn delays_loads_with_arithmetic_but_never_across_a_store() {
        use crate::ir::{Offset, Width};
        for overwrite in [false, true] {
            let (mut p, main) = Program::new("main");
            let data = p.global(&[0; 8]);
            p.define(main, |b, _| {
                let address = b.address_of(data);
                let one = b.constant(Class::Word, 1);
                let read = b.load(Width::Word, address, Offset::Bytes(0));
                if overwrite {
                    b.store(Width::Word, address, Offset::Bytes(0), one);
                }
                let f = Class::fixed(64);
                let x = b.constant(f, 1.0f64.to_bits());
                let add = Float {
                    format: Format::Binary64,
                    operation: Operation::Add,
                };
                let sum = b.float(add, &[x, x]);
                let result = b.if_(
                    one,
                    &[Class::Word, f],
                    |b| b.yield_(&[read, sum]),
                    |b| b.yield_(&[one, x]),
                );
                b.ret(&result[..1]);
            });
            check_load(p, main, overwrite);
        }
    }

    /// A program reading one result of `compute` in an arm's arm and another
    /// in a loop in the other arm.
    fn nested_and_looped(
        compute: fn(&mut Builder, ValueId, u16) -> ValueId,
    ) -> (Program, crate::ir::FunctionId) {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let one = b.constant(Class::Word, 1);
            let word = b.constant(Class::Word, 0xff00);
            let nested = compute(b, word, 8);
            let looped = compute(b, word, 4);
            let result = b.if_(
                one,
                &[Class::Word],
                |b| {
                    let inner = b.if_(
                        one,
                        &[Class::Word],
                        |b| b.yield_(&[nested]),
                        |b| b.yield_(&[one]),
                    );
                    b.yield_(&inner);
                },
                |b| {
                    let counted = b.loop_(&[one], &[Class::Word], |b, state| {
                        let sum = b.binary(Binary::Add, state[0], looped);
                        b.break_(&[sum]);
                    });
                    b.yield_(&counted);
                },
            );
            b.ret(&result);
        });
        (p, main)
    }

    /// The arms of the first branch in `region`.
    fn arms(p: &Program, region: RegionId) -> (RegionId, RegionId) {
        p.ops(region)
            .iter()
            .find_map(|op| match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => Some((then_region, else_region)),
                _ => None,
            })
            .unwrap()
    }

    /// What an arm's arm reads moves to it, a level a round, and what a loop
    /// reads moves to the arm holding the loop but not into the loop.
    fn check_nested_and_looped(
        compute: fn(&mut Builder, ValueId, u16) -> ValueId,
        computes: fn(&Op) -> bool,
    ) {
        let (mut p, main) = nested_and_looped(compute);
        let expected = returned(&p, main);
        sink(&mut p);
        validate(&p).unwrap();
        assert_eq!(returned(&p, main), expected);
        let count = |region| p.ops(region).iter().filter(|op| computes(op)).count();
        let body = p.function(main).body().unwrap();
        let (then_region, else_region) = arms(&p, body);
        let (innermost, _) = arms(&p, then_region);
        assert_eq!(
            [body, then_region, innermost, else_region].map(count),
            [0, 0, 1, 1]
        );
    }

    #[test]
    fn delays_an_operand_before_the_instruction_already_in_the_arm() {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let x = b.constant(Class::Word, 1);
            let first = b.binary(Binary::Add, x, x);
            let result = b.if_one(
                x,
                Class::Word,
                |b| {
                    let second = b.binary(Binary::Sub, first, x);
                    b.if_one(x, Class::Word, |_| second, |_| x)
                },
                |_| x,
            );
            b.ret(&[result]);
        });
        let expected = returned(&p, main);
        sink(&mut p);
        validate(&p).unwrap();
        assert_eq!(returned(&p, main), expected);
        let (outer, _) = arms(&p, p.function(main).body().unwrap());
        let (inner, _) = arms(&p, outer);
        assert!(matches!(
            p.ops(inner),
            [
                Op::Binary {
                    op: Binary::Add,
                    ..
                },
                Op::Binary {
                    op: Binary::Sub,
                    ..
                }
            ]
        ));
    }

    #[test]
    fn delays_shifts_into_nested_arms_but_never_into_a_loop() {
        check_nested_and_looped(
            |b, word, by| b.shift(Class::Word, Direction::Down, word, by),
            |op| matches!(op, Op::Shift { .. }),
        );
    }

    #[test]
    fn delays_integer_arithmetic_into_nested_arms_but_never_into_a_loop() {
        check_nested_and_looped(
            |b, word, by| {
                let by = b.constant(Class::Word, by.into());
                b.binary(Binary::Sub, word, by)
            },
            |op| matches!(op, Op::Binary { .. }),
        );
    }
}
