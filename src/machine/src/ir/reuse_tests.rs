//! Tests that a new cell reuses the block of a released one, on each path out
//! of a function. Running a program also checks that it frees everything it
//! allocates.

use num_bigint::BigUint;

use super::cost_tests::run_machine_counting;
use super::natural::ReferenceCounts;
use super::*;
use crate::ir::test_support::CELLS;

/// The use that `stepped` makes of the pair it takes apart.
#[derive(Clone, Copy)]
enum Way {
    Rebuilds,
    Forgets,
    Returns,
}

impl Way {
    fn number(self, b: &mut Builder) -> ValueId {
        let number = match self {
            Self::Rebuilds => 0,
            Self::Forgets => 1,
            Self::Returns => 2,
        };
        b.constant(Class::Word, number)
    }
}

#[derive(Clone, Copy)]
enum Holder {
    Callee,
    CallerToo,
}

/// A program that passes a pair of cells to `stepped`, which builds a new pair,
/// builds a smaller cell, or returns the first cell early.
fn stepped(way: Way, holder: Holder) -> Program {
    let (mut p, main) = test_support::program("main");
    let step = step(&mut p);
    call_step(&mut p, main, step, way, holder);
    p
}

fn step(p: &mut Program) -> FunctionId {
    let step = p.declare(
        "stepped",
        &[Class::Cell(CELLS), Class::Word],
        &[Class::Cell(CELLS)],
    );
    p.define(step, |b, args| {
        let (one, two) = (b.shape(&[Class::Word]), b.shape(&[Class::Cell(CELLS); 2]));
        let first = b.cell_field(Class::Cell(CELLS), two, args[0], 0);
        let second = b.cell_field(Class::Cell(CELLS), two, args[0], 1);
        let is = |b: &mut Builder, way: Way| {
            let way = way.number(b);
            b.compare(Relation::Equal, args[1], way)
        };
        let returns = is(b, Way::Returns);
        b.exit_if(returns, |b| b.ret(&[first]));
        let rebuilds = is(b, Way::Rebuilds);
        let built = b.if_(
            rebuilds,
            &[Class::Cell(CELLS)],
            |b| {
                let pair = b.cell(CELLS, 0, two, &[second, first]);
                b.yield_(&[pair]);
            },
            |b| {
                let five = b.constant(Class::Word, 5);
                let small = b.cell(CELLS, 1, one, &[five]);
                b.yield_(&[small]);
            },
        );
        b.ret(&built);
    });
    step
}

fn call_step(p: &mut Program, main: FunctionId, step: FunctionId, way: Way, holder: Holder) {
    p.define(main, |b, _| {
        let (one, two) = (b.shape(&[Class::Word]), b.shape(&[Class::Cell(CELLS); 2]));
        let leaf = |b: &mut Builder, value| {
            let value = b.constant(Class::Word, value);
            b.cell(CELLS, 1, one, &[value])
        };
        let leaves = [3, 4].map(|value| leaf(b, value));
        let pair = b.cell(CELLS, 0, two, &leaves);
        let how = way.number(b);
        let left = b.call_one(step, &[pair, how]);
        let left = match way {
            Way::Rebuilds => b.cell_field(Class::Cell(CELLS), two, left, 0),
            Way::Forgets | Way::Returns => left,
        };
        let mut answer = b.cell_field(Class::Word, one, left, 0);
        if matches!(holder, Holder::CallerToo) {
            let first = b.cell_field(Class::Cell(CELLS), two, pair, 0);
            let kept = b.cell_field(Class::Word, one, first, 0);
            let ten = b.constant(Class::Word, 10);
            let kept = b.binary(Binary::Mul, kept, ten);
            answer = b.binary(Binary::Add, answer, kept);
        }
        b.ret(&[answer]);
    });
}

fn run(program: &Program) -> (BigUint, u64) {
    let (result, cost) = run_machine_counting(program, ReferenceCounts::Inline);
    (result[0].clone(), cost.allocations)
}

#[test]
fn builds_in_block_held_once() {
    let program = stepped(Way::Rebuilds, Holder::Callee);
    assert_eq!(run(&program), (BigUint::from(4u8), 3));
}

#[test]
fn copies_block_held_twice() {
    let program = stepped(Way::Rebuilds, Holder::CallerToo);
    assert_eq!(run(&program), (BigUint::from(34u8), 4));
}

#[test]
fn frees_block_on_other_ways_out() {
    for (way, answer) in [(Way::Forgets, 5u8), (Way::Returns, 3)] {
        let (result, _) = run(&stepped(way, Holder::Callee));
        assert_eq!(result, BigUint::from(answer));
        let (result, _) = run(&stepped(way, Holder::CallerToo));
        assert_eq!(result, BigUint::from(answer + 30));
    }
}

/// The loop rebuilds a pair in every round and returns from inside. It needs
/// one block, however many rounds it runs.
#[test]
fn rebuilds_one_block_round_loop() {
    let (mut p, main) = test_support::program("main");
    let count = p.declare("counted", &[Class::Cell(CELLS)], &[Class::Word]);
    p.define(count, |b, args| {
        b.loop_(args, &[], |b, state| {
            let two = b.shape(&[Class::Word; 2]);
            let left = b.cell_field(Class::Word, two, state[0], 0);
            let sum = b.cell_field(Class::Word, two, state[0], 1);
            b.exit_unless(left, |b| b.ret(&[sum]));
            let one = b.constant(Class::Word, 1);
            let fewer = b.binary(Binary::Sub, left, one);
            let more = b.binary(Binary::Add, sum, left);
            let next = b.cell(CELLS, 0, two, &[fewer, more]);
            b.continue_(&[next]);
        });
    });
    p.define(main, |b, _| {
        let two = b.shape(&[Class::Word; 2]);
        let start = [100, 0].map(|value| b.constant(Class::Word, value));
        let start = b.cell(CELLS, 0, two, &start);
        let sum = b.call_one(count, &[start]);
        b.ret(&[sum]);
    });
    assert_eq!(run(&p), (BigUint::from(5050u32), 1));
}
