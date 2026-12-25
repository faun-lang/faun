use num_bigint::BigUint;

use super::evaluate::{self, RejectHost};
use super::test_support::{BUFFERS, CELLS, fuel, program, settled};
use super::{
    Alignment, Binary, BufferSlice, Builder, Class, Exit, FunctionId, Offset, Op, Program,
    RegionId, Relation, Returns, Slot, ValueId, Width,
};

const WORD: Class = Class::Word;
const CELL: Class = Class::Cell(CELLS);
const BORROWED: Class = Class::Frame(Slot::Borrowed);

/// Returns the results of `source`, checked by [`settled`], and the functions
/// that the legalized program tail-calls.
///
/// Only the program's own functions count. A runtime routine can also make tail
/// calls, such as a release that frees the last field of a cell.
fn jumped(source: &Program) -> (Vec<BigUint>, Vec<FunctionId>) {
    let mut calls = Vec::new();
    let expected = settled(source, |legalized| {
        calls = tail_calls(legalized, source.functions().len());
    });
    (expected, calls)
}

fn tail_calls(p: &Program, own: usize) -> Vec<FunctionId> {
    let mut found = Vec::new();
    for body in p.functions()[..own]
        .iter()
        .filter_map(super::Function::body)
    {
        tail_calls_within(p, body, &mut found);
    }
    found
}

fn tail_calls_within(p: &Program, region: RegionId, found: &mut Vec<FunctionId>) {
    for op in p.ops(region) {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                tail_calls_within(p, then_region, found);
                tail_calls_within(p, else_region, found);
            }
            Op::Loop { body, .. } => tail_calls_within(p, body, found),
            _ => {}
        }
    }
    if let Some(terminator) = p.region(region).terminator
        && let Exit::TailCall(function) = terminator.exit
    {
        found.push(function);
    }
}

fn word(b: &mut Builder, value: u64) -> ValueId {
    b.constant(WORD, value)
}

fn chain(b: &mut Builder, length: u64) -> ValueId {
    let (nothing, link) = (b.shape(&[]), b.shape(&[WORD, CELL]));
    let end = b.cell(CELLS, 0, nothing, &[]);
    let length = word(b, length);
    b.loop_(&[end, length], &[CELL], |b, state| {
        let zero = word(b, 0);
        let done = b.compare(Relation::Equal, state[1], zero);
        b.if_(
            done,
            &[],
            |b| b.break_(&[state[0]]),
            |b| {
                let one = word(b, 1);
                let less = b.binary(Binary::Sub, state[1], one);
                let linked = b.cell(CELLS, 1, link, &[state[1], state[0]]);
                b.continue_(&[linked, less]);
            },
        );
    })[0]
}

/// Writes one step of a walk. At the end of the chain `args[0]`, it yields
/// `args[1]`. At a link, it yields the result of `step` on the link's word and
/// the rest of the chain.
fn walked(
    b: &mut Builder,
    args: &[ValueId],
    step: impl FnOnce(&mut Builder, ValueId, ValueId) -> ValueId,
) -> Vec<ValueId> {
    let link = b.shape(&[WORD, CELL]);
    let tag = b.cell_tag(args[0]);
    let zero = word(b, 0);
    let end = b.compare(Relation::Equal, tag, zero);
    b.if_(
        end,
        &[WORD],
        |b| b.yield_(&[args[1]]),
        |b| {
            let x = b.cell_field(WORD, link, args[0], 0);
            let rest = b.cell_field(CELL, link, args[0], 1);
            let result = step(b, x, rest);
            b.yield_(&[result]);
        },
    )
}

/// Defines `walk` to add each word to its sum. It passes the rest of the chain
/// to `other` after a multiple of `divisor`, and otherwise to itself.
fn define_walk(p: &mut Program, walk: FunctionId, other: FunctionId, divisor: u64) {
    p.define(walk, |b, args| {
        let sum = walked(b, args, |b, x, rest| {
            let divisor = word(b, divisor);
            let left = b.binary(Binary::Mod, x, divisor);
            let zero = word(b, 0);
            let hands_on = b.compare(Relation::Equal, left, zero);
            let sum = b.binary(Binary::Add, args[1], x);
            let next = |callee| {
                move |b: &mut Builder| {
                    let sum = b.call_one(callee, &[rest, sum]);
                    b.yield_(&[sum]);
                }
            };
            b.if_(hands_on, &[WORD], next(other), next(walk))[0]
        });
        b.ret(&sum);
    });
}

/// Defines an entry that builds a chain of `length` links and calls `first` on
/// it.
fn walking(p: &mut Program, main: FunctionId, first: FunctionId, length: u64) {
    p.define(main, |b, _| {
        let chain = chain(b, length);
        let zero = word(b, 0);
        let sum = b.call_one(first, &[chain, zero]);
        b.ret(&[sum]);
    });
}

/// Two walks pass a chain to each other. Each call is the last thing its caller
/// does.
#[test]
fn walks_handing_on_a_borrowed_chain_become_their_callees() {
    let (mut p, main) = program("main");
    let threes = p.declare("threes", &[CELL, WORD], &[WORD]);
    let fives = p.declare("fives", &[CELL, WORD], &[WORD]);
    define_walk(&mut p, threes, fives, 3);
    define_walk(&mut p, fives, threes, 5);
    walking(&mut p, main, threes, 10_000);
    let (sum, calls) = jumped(&p);
    assert_eq!(sum, [BigUint::from(50_005_000u64)]);
    assert_eq!(calls.len(), 4, "each walk calls both in tail position");
}

/// `looped` is a loop that steps to a field of its chain, so each round holds a
/// claim to it. It passes that claim to `skipping`. That makes `skipping` own
/// the chain, so it passes its claim to `looped`.
#[test]
fn a_loop_holding_its_chain_passes_its_claim_on() {
    let (mut p, main) = program("main");
    let looped = p.declare("looped", &[CELL, WORD], &[WORD]);
    let skipping = p.declare("skipping", &[CELL, WORD], &[WORD]);
    p.define(looped, |b, args| {
        b.loop_(args, &[], |b, state| {
            let sum = walked(b, state, |b, x, rest| {
                let sum = b.binary(Binary::Add, state[1], x);
                let three = word(b, 3);
                let left = b.binary(Binary::Mod, x, three);
                let zero = word(b, 0);
                let hands_on = b.compare(Relation::Equal, left, zero);
                b.exit_unless(hands_on, |b| b.continue_(&[rest, sum]));
                b.call_one(skipping, &[rest, sum])
            });
            b.ret(&sum);
        });
    });
    p.define(skipping, |b, args| {
        let sum = walked(b, args, |b, _, rest| b.call_one(looped, &[rest, args[1]]));
        b.ret(&sum);
    });
    walking(&mut p, main, looped, 10_000);
    let (_, mut calls) = jumped(&p);
    calls.sort();
    assert_eq!(calls, [looped, skipping]);
}

/// `building(n, chain)` adds a link for `n` and passes the chain to `turning`,
/// which passes it back.
///
/// Each function owns the chain, because the chain is returned in the end. So a
/// new link is passed on with its claim.
fn building_and_turning(steps: u64) -> Program {
    let (mut p, main) = program("main");
    let building = p.declare("building", &[WORD, CELL], &[CELL]);
    let turning = p.declare("turning", &[WORD, CELL], &[CELL]);
    p.define(building, |b, args| {
        let zero = word(b, 0);
        let done = b.compare(Relation::Equal, args[0], zero);
        let built = b.if_(
            done,
            &[CELL],
            |b| b.yield_(&[args[1]]),
            |b| {
                let link = b.shape(&[WORD, CELL]);
                let linked = b.cell(CELLS, 1, link, &[args[0], args[1]]);
                let built = b.call_one(turning, &[args[0], linked]);
                b.yield_(&[built]);
            },
        );
        b.ret(&built);
    });
    p.define(turning, |b, args| {
        let one = word(b, 1);
        let less = b.binary(Binary::Sub, args[0], one);
        let built = b.call_one(building, &[less, args[1]]);
        b.ret(&[built]);
    });
    p.define(main, |b, _| {
        let (nothing, link) = (b.shape(&[]), b.shape(&[WORD, CELL]));
        let end = b.cell(CELLS, 0, nothing, &[]);
        let steps = word(b, steps);
        let built = b.call_one(building, &[steps, end]);
        let last = b.cell_field(WORD, link, built, 0);
        b.ret(&[last]);
    });
    p
}

/// `there` and `back` call each other, and each passes a new cell that the
/// other only reads. If `back` adds to its result, its call isn't a tail call,
/// and there is no cycle of tail calls.
#[test]
fn only_a_cycle_of_tail_calls_passes_on_claims_to_what_is_read() {
    for adds in [false, true] {
        let (mut p, main) = program("main");
        let there = p.declare("there", &[CELL, WORD], &[WORD]);
        let back = p.declare("back", &[CELL, WORD], &[WORD]);
        for (function, callee, adds) in [(there, back, false), (back, there, adds)] {
            p.define(function, |b, args| {
                let tag = b.cell_tag(args[0]);
                let zero = word(b, 0);
                let done = b.compare(Relation::Equal, args[1], zero);
                b.exit_if(done, |b| b.ret(&[tag]));
                let one = word(b, 1);
                let less = b.binary(Binary::Sub, args[1], one);
                let nothing = b.shape(&[]);
                let new = b.cell(CELLS, 1, nothing, &[]);
                let mut result = b.call_one(callee, &[new, less]);
                if adds {
                    result = b.binary(Binary::Add, result, one);
                }
                b.ret(&[result]);
            });
        }
        p.define(main, |b, _| {
            let nothing = b.shape(&[]);
            let cell = b.cell(CELLS, 0, nothing, &[]);
            let steps = word(b, 10);
            let result = b.call(there, &[cell, steps]);
            b.ret(&result);
        });
        let owned = super::ownership::owned_parameters(&p);
        for function in [there, back] {
            assert_eq!(owned[function.index()], [!adds, false], "adds: {adds}");
        }
        let (result, _) = jumped(&p);
        assert_eq!(result, [BigUint::from(if adds { 6u8 } else { 1 })]);
    }
}

#[test]
fn passes_a_built_cell_on_with_its_claim() {
    let (last, calls) = jumped(&building_and_turning(10_000));
    assert_eq!(last, [BigUint::from(1u8)]);
    assert_eq!(calls.len(), 2);
}

/// `made(n)` passes a new cell to `read`, which only reads it. The caller
/// releases its claim after `read` returns, so this can't be a tail call.
#[test]
fn keeps_a_call_its_caller_releases_after() {
    let (mut p, main) = program("main");
    let made = p.declare("made", &[WORD], &[WORD]);
    let read = p.declare("read", &[CELL], &[WORD]);
    p.define(read, |b, args| {
        let one = b.shape(&[WORD]);
        let value = b.cell_field(WORD, one, args[0], 0);
        b.ret(&[value]);
    });
    p.define(made, |b, args| {
        let one = b.shape(&[WORD]);
        let cell = b.cell(CELLS, 0, one, &[args[0]]);
        let value = b.call_one(read, &[cell]);
        b.ret(&[value]);
    });
    p.define(main, |b, _| {
        let seven = word(b, 7);
        let value = b.call_one(made, &[seven]);
        b.ret(&[value]);
    });
    let (value, calls) = jumped(&p);
    assert_eq!(value, [BigUint::from(7u8)]);
    assert!(calls.is_empty());
}

/// `boxing(n, box)` and `unboxing(n, box)` each read the word in the box they
/// get, and pass the other a new box of a different size.
///
/// In a cycle of tail calls, the box is passed with its claim, and the function
/// that gets it releases it.
#[test]
fn passes_a_box_it_built_to_a_function_that_reads_it() {
    let program = crate::programs::tails::passes_boxes_by_turns(10_000);
    let (value, calls) = jumped(&program);
    assert_eq!(value, [BigUint::from(15_000u64 % 97)]);
    assert_eq!(calls.len(), 2);
}

/// `counted(n)` releases a cell that it built and then passes on a word, so the
/// release comes before the tail call.
#[test]
fn releases_what_dies_before_the_tail_call() {
    let (mut p, main) = program("main");
    let counted = p.declare("counted", &[WORD], &[WORD]);
    let doubled = p.declare("doubled", &[WORD], &[WORD]);
    p.define(doubled, |b, args| {
        let twice = b.binary(Binary::Add, args[0], args[0]);
        b.ret(&[twice]);
    });
    p.define(counted, |b, args| {
        let one = b.shape(&[WORD]);
        let cell = b.cell(CELLS, 0, one, &[args[0]]);
        let value = b.cell_field(WORD, one, cell, 0);
        let value = b.call_one(doubled, &[value]);
        b.ret(&[value]);
    });
    p.define(main, |b, _| {
        let seven = word(b, 7);
        let value = b.call_one(counted, &[seven]);
        b.ret(&[value]);
    });
    let (value, calls) = jumped(&p);
    assert_eq!(value, [BigUint::from(14u8)]);
    assert_eq!(calls, [doubled]);
}

/// A call can't be a tail call if its caller converts the result. Nor can a
/// call from the entry, whose return ends the program.
#[test]
fn keeps_a_converted_result_and_the_entry_calls() {
    let (mut p, main) = program("main");
    let small = p.declare("small", &[WORD], &[Class::fixed(8)]);
    let widened = p.declare("widened", &[WORD], &[WORD]);
    p.define(small, |b, _| {
        let value = b.constant(Class::fixed(8), 9);
        b.ret(&[value]);
    });
    p.define(widened, |b, args| {
        let value = b.call_one(small, &[args[0]]);
        let value = b.convert(WORD, value);
        b.ret(&[value]);
    });
    p.define(main, |b, _| {
        let zero = word(b, 0);
        let value = b.call_one(widened, &[zero]);
        b.ret(&[value]);
    });
    let (value, calls) = jumped(&p);
    assert_eq!(value, [BigUint::from(9u8)]);
    assert!(calls.is_empty());
}

#[test]
fn the_interpreter_returns_what_the_last_callee_returns() {
    let (mut p, main) = program("main");
    let even = p.declare("even", &[WORD], &[WORD]);
    let odd = p.declare("odd", &[WORD], &[WORD]);
    for (function, other, at_zero) in [(even, odd, 1), (odd, even, 0)] {
        p.define(function, |b, args| {
            let zero = word(b, 0);
            let done = b.compare(Relation::Equal, args[0], zero);
            b.if_(
                done,
                &[],
                |b| {
                    let answer = word(b, at_zero);
                    b.ret(&[answer]);
                },
                |b| {
                    let one = word(b, 1);
                    let less = b.binary(Binary::Sub, args[0], one);
                    b.tail_call(other, &[less]);
                },
            );
        });
    }
    p.define(main, |b, _| {
        let steps = word(b, 100_001);
        let value = b.call_one(even, &[steps]);
        b.ret(&[value]);
    });
    super::validate(&p).unwrap();
    let evaluation = evaluate::evaluate(&p, p.entry(), &[], fuel(64), &mut RejectHost).unwrap();
    assert_eq!(evaluation.returned().unwrap(), [BigUint::from(0u8)]);
}

fn rejected(build: impl FnOnce(&mut Program, FunctionId)) -> String {
    let (mut p, main) = program("main");
    build(&mut p, main);
    super::validate(&p).unwrap_err()
}

#[test]
fn validation_rejects_a_tail_call_from_the_entry() {
    let error = rejected(|p, main| {
        let callee = p.declare("callee", &[], &[WORD]);
        p.define(callee, |b, _| {
            let zero = word(b, 0);
            b.ret(&[zero]);
        });
        p.define(main, |b, _| b.tail_call(callee, &[]));
    });
    assert!(error.contains("logical entry"), "{error}");
}

#[test]
fn validation_rejects_a_tail_call_returning_other_classes() {
    let error = rejected(|p, main| {
        let pair = p.declare("pair", &[], &[WORD, WORD]);
        let single = p.declare("single", &[], &[WORD]);
        p.define(pair, |b, _| {
            let zero = word(b, 0);
            b.ret(&[zero, zero]);
        });
        p.define(single, |b, _| b.tail_call(pair, &[]));
        p.define(main, |b, _| {
            let value = b.call_one(single, &[]);
            b.ret(&[value]);
        });
    });
    assert!(error.contains("returns other than its caller"), "{error}");
}

#[test]
fn validation_rejects_a_tail_call_to_an_external() {
    let error = rejected(|p, main| {
        let outside = p.external("outside", &[], Returns::Values(&[WORD]));
        let inside = p.declare("inside", &[], &[WORD]);
        p.define(inside, |b, _| b.tail_call(outside, &[]));
        p.define(main, |b, _| {
            let value = b.call_one(inside, &[]);
            b.ret(&[value]);
        });
    });
    assert!(error.contains("external"), "{error}");
}

/// `reading` loads a word from the slot it borrows. `lending` passes it either
/// a slot in its own frame, or the slot that `lending` borrowed.
fn lent_slot(own: bool) -> (Program, FunctionId) {
    let (mut p, main) = program("main");
    let reading = p.declare("reading", &[BORROWED], &[WORD]);
    let lending = p.declare("lending", &[BORROWED], &[WORD]);
    p.define(reading, |b, args| {
        let value = b.load(Width::Word, args[0], Offset::Bytes(0));
        b.ret(&[value]);
    });
    p.define(lending, |b, args| {
        let slot = if own {
            let slot = b.frame(8, Alignment::new(8).unwrap());
            let five = word(b, 5);
            b.store(Width::Word, slot, Offset::Bytes(0), five);
            slot
        } else {
            args[0]
        };
        let value = b.call_one(reading, &[slot]);
        b.ret(&[value]);
    });
    p.define(main, |b, _| {
        let slot = b.frame(8, Alignment::new(8).unwrap());
        let five = word(b, 5);
        b.store(Width::Word, slot, Offset::Bytes(0), five);
        let value = b.call_one(lending, &[slot]);
        b.ret(&[value]);
    });
    (p, reading)
}

#[test]
fn passes_on_a_slot_it_was_lent_but_not_its_own() {
    let (borrowed, reading) = lent_slot(false);
    assert_eq!(jumped(&borrowed), (vec![BigUint::from(5u8)], vec![reading]));
    let (own, _) = lent_slot(true);
    assert_eq!(jumped(&own), (vec![BigUint::from(5u8)], vec![]));
}

#[test]
fn validation_rejects_a_tail_call_lending_its_own_slot() {
    let error = rejected(|p, main| {
        let reading = p.declare("reading", &[BORROWED], &[WORD]);
        let lending = p.declare("lending", &[], &[WORD]);
        p.define(reading, |b, args| {
            let value = b.load(Width::Word, args[0], Offset::Bytes(0));
            b.ret(&[value]);
        });
        p.define(lending, |b, _| {
            let slot = b.frame(8, Alignment::new(8).unwrap());
            b.tail_call(reading, &[slot]);
        });
        p.define(main, |b, _| {
            let value = b.call_one(lending, &[]);
            b.ret(&[value]);
        });
    });
    assert!(error.contains("lending a slot"), "{error}");
}

// Loading a natural from a borrowed buffer takes a claim. The claim must last
// until a call that borrows the natural returns, so this can't be a tail call.
#[test]
fn a_loaded_natural_passed_to_a_borrowing_callee_is_not_a_tail_call() {
    let (mut p, main) = program("main");
    let nat = Class::Natural;
    let buffer = Class::Buffer(BUFFERS);
    let equals = p.declare("equals", &[nat], &[WORD]);
    let read = p.declare("read", &[buffer, WORD], &[WORD]);
    let large = BigUint::from(1u8) << 128usize;
    p.define(equals, |b, args| {
        let expected = b.natural(&large);
        let equal = b.compare(Relation::Equal, args[0], expected);
        b.ret(&[equal]);
    });
    p.define(read, |b, args| {
        let shape = b.shape(&[nat]);
        let value = b.buffer_field(nat, shape, [args[0], args[1]].into(), 0);
        let equal = b.call_one(equals, &[value]);
        b.ret(&[equal]);
    });
    p.define(main, |b, _| {
        let shape = b.shape(&[nat]);
        let empty = b.buffer_empty(BUFFERS, shape);
        let zero = word(b, 0);
        let max = b.natural(&large);
        let [buffer, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[max]);
        let equal = b.call_one(read, &[buffer, start]);
        b.ret(&[equal]);
    });
    let (result, calls) = jumped(&p);
    assert_eq!(result, [BigUint::from(1u8)]);
    assert!(
        !calls.contains(&equals),
        "caller must release its field after the call"
    );
}
