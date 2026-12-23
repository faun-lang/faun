use super::test_support::returned;
use super::{
    Binary, Builder, Class, Layout, Offset, Op, Program, Relation, ValueId, Width, counters,
    validate,
};

/// How many parameters each loop of the entry carries.
fn carried(p: &Program) -> Vec<usize> {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter_map(|op| match *op {
            Op::Loop { initial, .. } => Some(initial.len()),
            _ => None,
        })
        .collect()
}

/// How a round of [`walked`] steps and reads its counts.
#[derive(Clone, Copy)]
struct Round {
    /// What the count done goes up by.
    up: u64,
    /// Whether the sum reads the count left too.
    reads_left: bool,
}

/// A walk from `from` over `count` numbers, summing each, with the count
/// left tested against zero: at `from + count - 1` down to `from`.
fn walked(class: Class, from: u64, count: u64, round: Round) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let from = number(b, class, from);
        let count = number(b, class, count);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[from, count, zero], &[Class::Word], |b, now| {
            let (at, left, sum) = (now[0], now[1], now[2]);
            let none = number(b, class, 0);
            let done = b.compare(Relation::Equal, left, none);
            b.exit_if(done, |b| b.break_(&[sum]));
            let up = number(b, class, round.up);
            let one = number(b, class, 1);
            let next = b.binary(Binary::Add, at, up);
            let fewer = b.binary(Binary::Sub, left, one);
            let read = if round.reads_left { left } else { at };
            let sum = b.binary_at(Class::Word, Binary::Add, sum, read);
            b.continue_(&[next, fewer, sum]);
        });
        b.ret(&result);
    });
    p
}

fn number(b: &mut Builder, class: Class, value: u64) -> ValueId {
    if class == Class::Natural {
        b.natural(&value.into())
    } else {
        b.constant(class, value)
    }
}

const ONCE: Round = Round {
    up: 1,
    reads_left: false,
};

#[test]
fn walk_tests_its_count_done_against_where_it_ends() {
    for class in [Class::Word, Class::fixed(16)] {
        let source = walked(class, 5, 4, ONCE);
        validate(&source).unwrap();
        assert_eq!(carried(&source), [3]);
        let value = counters(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [2]);
        assert_eq!(returned(&value, value.entry()), [26u8.into()]);
    }
}

/// Two counts from `starts`, one summed and both answered at the end.
fn twins(starts: [u64; 2], steps: [u64; 2]) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let narrow = Class::fixed(16);
        let first = b.constant(narrow, starts[0]);
        let second = b.constant(Class::Word, starts[1]);
        let results = b.loop_(&[first, second], &[Class::Word; 2], |b, now| {
            let end = b.constant(narrow, 40);
            let done = b.compare(Relation::Less, end, now[0]);
            let odd = b.constant(Class::Word, 3);
            let mixed = b.binary(Binary::Xor, now[1], odd);
            b.exit_if(done, |b| b.break_(&[now[1], mixed]));
            let up = b.constant(narrow, steps[0]);
            let next = b.binary(Binary::Add, now[0], up);
            let up = b.constant(Class::Word, steps[1]);
            let other = b.binary(Binary::Add, now[1], up);
            b.continue_(&[next, other]);
        });
        let both = b.binary(Binary::Add, results[0], results[1]);
        b.ret(&[both]);
    });
    p
}

/// However each is read. Another start or step makes them two.
#[test]
fn counts_that_start_and_step_alike_are_one() {
    for (starts, steps, left) in [
        ([4, 4], [3, 3], 1),
        ([4, 5], [3, 3], 2),
        ([4, 4], [3, 2], 2),
    ] {
        let source = twins(starts, steps);
        let value = counters(&source);
        validate(&value).unwrap();
        assert_eq!(carried(&value), [left], "{starts:?} {steps:?}");
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry())
        );
    }
}

/// From the top of the word, the count done wraps past zero, and so does
/// where it ends.
#[test]
fn walk_wrapping_past_the_word_ends_where_it_did() {
    let source = walked(Class::Word, u64::MAX - 1, 4, ONCE);
    let value = counters(&source);
    assert_eq!(carried(&value), [2]);
    assert_eq!(
        returned(&value, value.entry()),
        returned(&source, source.entry())
    );
}

#[test]
fn count_left_read_by_more_than_its_test_is_carried() {
    let round = Round {
        up: 1,
        reads_left: true,
    };
    let value = counters(&walked(Class::Word, 5, 4, round));
    assert_eq!(carried(&value), [3]);
    assert_eq!(returned(&value, value.entry()), [10u8.into()]);
}

#[test]
fn counts_stepped_by_different_amounts_are_both_carried() {
    let round = Round {
        up: 2,
        reads_left: false,
    };
    let value = counters(&walked(Class::Word, 5, 4, round));
    assert_eq!(carried(&value), [3]);
    assert_eq!(returned(&value, value.entry()), [32u8.into()]);
}

#[test]
fn count_of_a_natural_is_carried() {
    let value = counters(&walked(Class::Natural, 5, 4, ONCE));
    assert_eq!(carried(&value), [3]);
}

#[derive(Clone, Copy)]
enum Update {
    SameSlot,
    AdjacentSlot,
    ReadsIndex,
}

fn element_updates(update: Update) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let buffer = p.global(&[0; 120]);
    p.define(main, |b, _| {
        let class = Class::fixed(16);
        let first = b.constant(class, 0);
        let limit = b.constant(class, 3);
        let buffer = b.address_of(buffer);
        let base = b.convert(Class::Word, buffer);
        let result = b.loop_(&[first], &[Class::fixed(8)], |b, state| {
            let index = state[0];
            let done = b.compare(Relation::Equal, index, limit);
            b.exit_if(done, |b| {
                let first = b.load_as(Width::Byte, buffer, Offset::Bytes(24), Class::fixed(8));
                b.break_(&[first]);
            });
            let one = b.constant(class, 1);
            let next = b.binary(Binary::Add, index, one);
            let address = element_address(b, base, index);
            let address = b.convert(Class::Address, address);
            let byte = b.load_as(Width::Byte, address, Offset::Bytes(24), Class::fixed(8));
            let mixed = match update {
                Update::ReadsIndex => index,
                _ => one,
            };
            let mixed = b.convert(Class::fixed(8), mixed);
            let value = b.binary(Binary::Xor, byte, mixed);
            let written = match update {
                Update::AdjacentSlot => next,
                _ => index,
            };
            write_element(b, base, written, value);
            b.continue_(&[next]);
        });
        b.ret(&result);
    });
    p
}

fn write_element(b: &mut Builder, base: ValueId, index: ValueId, value: ValueId) {
    let written = element_address(b, base, index);
    let header = b.constant(Class::Word, 24);
    let written = b.binary(Binary::Add, written, header);
    let written = b.convert(Class::Address, written);
    b.store(Width::Byte, written, Offset::Bytes(0), value);
}

fn element_address(b: &mut Builder, base: ValueId, index: ValueId) -> ValueId {
    let size = b.constant(Class::Word, 24);
    let scaled = b.binary(Binary::Mul, size, index);
    b.binary(Binary::Add, base, scaled)
}

fn first_loop(program: &Program) -> super::RegionId {
    let entry = program.function(program.entry()).body().unwrap();
    program
        .every(entry)
        .find_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .unwrap()
}

#[test]
fn carries_the_address_of_an_updated_slot() {
    for (update, products) in [
        (Update::SameSlot, 0),
        (Update::AdjacentSlot, 2),
        (Update::ReadsIndex, 2),
    ] {
        let source = element_updates(update);
        let value = counters(&source);
        validate(&value).unwrap();
        let body = first_loop(&value);
        assert_eq!(multiplications(&value), products);
        assert!(value.every(body).any(|op| matches!(
            op,
            Op::Store {
                offset: Offset::Bytes(0),
                ..
            }
        )));
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry())
        );
    }
}

/// Whether a loop's step is written in the program or read from memory.
#[derive(Clone, Copy, PartialEq)]
enum Stepped {
    Written,
    Read,
}

fn strided_sum(word_bits: u16, limit: u64, step: (Stepped, u8), class: Class) -> Program {
    let (stepped, step) = step;
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits }).unwrap();
    let mut bytes = [0; 120];
    bytes[0] = step;
    for i in 0..5 {
        bytes[24 * i + 1] = u8::try_from(i + 1).unwrap();
    }
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let buffer = b.address_of(data);
        let base = b.convert(Class::Word, buffer);
        let stride = match stepped {
            Stepped::Written => b.constant(Class::Word, step.into()),
            Stepped::Read => b.load(Width::Byte, buffer, Offset::Bytes(0)),
        };
        let limit = b.constant(class, limit);
        let first = b.constant(class, 0);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[zero, first, zero], &[Class::Word], |b, args| {
            let done = b.compare(Relation::Equal, args[1], limit);
            b.exit_if(done, |b| b.break_(&[args[0]]));
            let mut sum = args[0];
            for index in [args[1], args[2]] {
                let at = element_address(b, base, index);
                let address = b.convert(Class::Address, at);
                let byte = b.load(Width::Byte, address, Offset::Bytes(1));
                sum = b.binary(Binary::Add, sum, byte);
            }
            let one = b.constant(class, 1);
            let next = b.binary(Binary::Add, args[1], one);
            let other = b.binary(Binary::Add, args[2], stride);
            b.continue_(&[sum, next, other]);
        });
        b.ret(&result);
    });
    p
}

/// Each index becomes the address it reaches where it steps by a constant;
/// one whose step is read from memory still multiplies every round.
#[test]
fn advances_independent_reads_without_losing_the_sum() {
    let steps = [(Stepped::Written, 0), (Stepped::Read, 1)];
    // A full word times 24 can alias the end address before the limit, but
    // only past more reads than there are addresses.
    let classes = [Class::fixed(16), Class::Word];
    for (stepped, products) in steps {
        for (limit, step) in [(0, 2), (3, 0), (3, 2)] {
            for (word_bits, class) in [32, 64]
                .into_iter()
                .flat_map(|bits| classes.map(|c| (bits, c)))
            {
                let source = strided_sum(word_bits, limit, (stepped, step), class);
                let value = counters(&source);
                validate(&value).unwrap();
                assert_eq!(multiplications(&value), products);
                assert_eq!(outcome(&value, word_bits), outcome(&source, word_bits));
            }
        }
    }
}

/// How many products the first loop of the entry works out.
fn multiplications(p: &Program) -> usize {
    p.every(first_loop(p))
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )
        })
        .count()
}

/// `value` as a loop gives it, so that it is not a constant.
fn unknown(b: &mut Builder, class: Class, value: u64) -> ValueId {
    let value = b.constant(class, value);
    b.loop_(&[value], &[class], |b, now| b.break_(&[now[0]]))[0]
}

fn divided(width: u64, step: u64) -> Program {
    divided_from(0, width, step)
}

fn divided_from(from: u64, width: u64, step: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let class = Class::fixed(16);
        let width = unknown(b, Class::Bounded(barb::Bounds::at(width)), width);
        let first = b.constant(class, from);
        let zero = b.constant(class, 0);
        let end = b.constant(class, 12);
        let step = b.constant(class, step);
        let result = b.loop_(&[first, zero], &[class], |b, state| {
            let [at, sum] = [state[0], state[1]];
            let finished = b.compare(Relation::Equal, at, end);
            b.exit_if(finished, |b| b.break_(&[sum]));
            let quotient = b.binary(Binary::Div, at, width);
            let remainder = b.binary(Binary::Mod, at, width);
            let quotient = b.binary_at(class, Binary::Mul, quotient, end);
            let digit = b.binary(Binary::Add, quotient, remainder);
            let sum = b.binary(Binary::Add, digit, sum);
            let next = b.binary(Binary::Add, at, step);
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    program
}

#[test]
fn coordinates_start_at_the_first_index() {
    for (start, width, params) in [(5, 3, 4), (6, 3, 4), (11, 1, 4), (12, 3, 4), (5, 0, 2)] {
        let source = divided_from(start, width, 1);
        let held = counters(&source);
        validate(&held).unwrap();
        assert_eq!(carried(&held).last(), Some(&params));
        assert_eq!(
            returned(&held, held.entry()),
            returned(&source, source.entry())
        );
    }
}

#[test]
fn division_follows_an_exact_unit_counter() {
    for (width, step, divisions) in [(3, 1, 0), (0, 1, 0), (3, 2, 1)] {
        let source = divided(width, step);
        let held = counters(&source);
        validate(&held).unwrap();
        let entry = held.function(held.entry()).body().unwrap();
        assert_eq!(
            held.every(entry)
                .filter(|op| matches!(
                    op,
                    Op::Binary {
                        op: Binary::Div,
                        ..
                    }
                ))
                .count(),
            divisions
        );
        assert_eq!(
            returned(&held, held.entry()),
            returned(&source, source.entry())
        );
    }
}

/// A walk can start by dividing by more than its counter ever reaches.
#[test]
fn coordinates_start_below_a_divisor_wider_than_the_counter() {
    let (mut source, main) = Program::new("main");
    source.define(main, |b, _| {
        let counted = |low, high| {
            Class::Bounded(barb::Bounds {
                low,
                high: Some(high),
            })
        };
        let first = unknown(b, counted(0, 200), 4);
        let width = unknown(b, counted(3, 300), 7);
        let end = b.constant(counted(0, 200), 12);
        let zero = b.constant(Class::fixed(16), 0);
        let result = b.loop_(&[first, zero], &[Class::fixed(16)], |b, state| {
            let quotient = b.binary_at(Class::Word, Binary::Div, state[0], width);
            let quotient = b.convert(Class::fixed(16), quotient);
            let sum = b.binary(Binary::Add, state[1], quotient);
            let one = b.constant(counted(0, 200), 1);
            let next = b.binary_at(counted(0, 200), Binary::Add, state[0], one);
            let done = b.compare(Relation::Equal, next, end);
            b.exit_if(done, |b| b.break_(&[sum]));
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    let held = counters(&source);
    validate(&held).unwrap();
    assert_eq!(divisions(&held), 1);
    assert_eq!(
        returned(&held, held.entry()),
        returned(&source, source.entry())
    );
}

/// What a round reads of its counter divided by a width fixed before the
/// loop.
#[derive(Clone, Copy, Debug)]
enum Reads {
    /// The remainder, and the quotient only on some rounds.
    Branched,
    /// The quotient alone.
    Quotient,
    /// The remainder alone, by a constant.
    ConstantRemainder,
    /// The quotient's remainder, and its quotient, by a height as fixed.
    Nested { height: u64 },
    /// The remainder of twice the quotient, which steps by two.
    Doubled,
}

fn scattered(width: u64, reads: Reads) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let class = Class::fixed(16);
        let divisor = unknown(b, class, width);
        let height = match reads {
            Reads::Nested { height } => height,
            _ => 3,
        };
        let other = unknown(b, class, height);
        let first = b.constant(class, 0);
        let end = b.constant(class, 40);
        let result = b.loop_(&[first, first], &[class], |b, state| {
            let [at, sum] = [state[0], state[1]];
            let finished = b.compare(Relation::Equal, at, end);
            b.exit_if(finished, |b| b.break_(&[sum]));
            let digit = match reads {
                Reads::Branched => branched(b, at, divisor),
                Reads::Quotient => b.binary(Binary::Div, at, divisor),
                Reads::ConstantRemainder => {
                    let width = b.constant(class, width);
                    b.binary(Binary::Mod, at, width)
                }
                Reads::Nested { .. } | Reads::Doubled => {
                    let row = b.binary(Binary::Div, at, divisor);
                    of_quotient(b, reads, row, other)
                }
            };
            let sum = b.binary(Binary::Add, digit, sum);
            let one = b.constant(class, 1);
            let next = b.binary(Binary::Add, at, one);
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    program
}

/// What the round reads of `row`, a quotient of its counter, by `height`.
fn of_quotient(b: &mut Builder, reads: Reads, row: ValueId, height: ValueId) -> ValueId {
    if let Reads::Doubled = reads {
        let row = b.binary(Binary::Add, row, row);
        return b.binary(Binary::Mod, row, height);
    }
    let across = b.binary(Binary::Mod, row, height);
    let plane = b.binary(Binary::Div, row, height);
    let forty = b.constant(b.class(row), 40);
    let plane = b.binary(Binary::Mul, plane, forty);
    b.binary(Binary::Add, plane, across)
}

/// `at`'s remainder by `width`, plus its quotient where the remainder is
/// below two.
fn branched(b: &mut Builder, at: ValueId, width: ValueId) -> ValueId {
    let class = b.class(at);
    let remainder = b.binary(Binary::Mod, at, width);
    let two = b.constant(class, 2);
    let low = b.compare(Relation::Less, remainder, two);
    b.if_(
        low,
        &[class],
        |b| {
            let quotient = b.binary(Binary::Div, at, width);
            let digit = b.binary(Binary::Add, quotient, remainder);
            b.yield_(&[digit]);
        },
        |b| b.yield_(&[remainder]),
    )[0]
}

fn divisions(p: &Program) -> usize {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Div | Binary::Mod,
                    ..
                }
            )
        })
        .count()
}

/// A division the round always makes pays for carrying its counter's
/// remainder and quotient, wherever else the round reads either.
#[test]
fn division_carries_a_lone_or_branched_quotient() {
    for (reads, width, left) in [
        (Reads::Branched, 7, 0),
        (Reads::Branched, 0, 0),
        (Reads::Quotient, 6, 0),
        (Reads::Quotient, 1, 0),
        (Reads::ConstantRemainder, 6, 1),
        (Reads::Nested { height: 3 }, 4, 0),
        (Reads::Nested { height: 1 }, 1, 0),
        (Reads::Nested { height: 0 }, 5, 0),
        (Reads::Nested { height: 2 }, 0, 0),
        (Reads::Doubled, 4, 1),
    ] {
        let source = scattered(width, reads);
        let held = counters(&source);
        validate(&held).unwrap();
        assert_eq!(divisions(&held), left, "width {width}");
        assert_eq!(
            returned(&held, held.entry()),
            returned(&source, source.entry()),
            "width {width}"
        );
    }
}

fn minimum(x: &mut Builder, first: ValueId, second: ValueId) -> ValueId {
    let below = x.compare(Relation::Less, first, second);
    x.if_(
        below,
        &[Class::Word],
        |x| x.yield_(&[first]),
        |x| x.yield_(&[second]),
    )[0]
}

/// A walk over `min(a, b)` indices, or `a` without `clip`, with a count
/// starting at `b` falling by `step` and tested against zero. The clip
/// reads `b` through `held`.
fn prefix_walk(
    a: u64,
    b: u64,
    step: u64,
    clip: bool,
    held: fn(&mut Builder, ValueId) -> ValueId,
) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |x, _| {
        let word = Class::Word;
        let first = x.constant(word, a);
        let second = x.constant(word, b);
        let zero = x.constant(word, 0);
        let end = if clip {
            let second = held(x, second);
            minimum(x, first, second)
        } else {
            first
        };
        let result = x.loop_(&[zero, second], &[word], |x, now| {
            let suffix = x.binary(Binary::Monus, end, now[0]);
            let done = x.compare(Relation::Equal, suffix, zero);
            let r = x.if_(
                done,
                &[word],
                |x| x.yield_(&[now[0]]),
                |x| {
                    let empty = x.compare(Relation::Equal, now[1], zero);
                    let result = x.if_(
                        empty,
                        &[word],
                        |x| x.yield_(&[now[0]]),
                        |x| {
                            let [up, down] = [1, step].map(|n| x.constant(word, n));
                            let i = x.binary(Binary::Add, now[0], up);
                            let left = x.binary(Binary::Sub, now[1], down);
                            x.continue_(&[i, left]);
                        },
                    );
                    x.yield_(&result);
                },
            );
            x.break_(&r);
        });
        x.ret(&result);
    });
    p
}

#[test]
fn only_a_clipped_walk_can_skip_the_second_exit() {
    use super::counters::prefix::remove;
    for (a, b) in [(0, 3), (4, 0), (2, 4), (4, 2), (3, 3)] {
        let p = prefix_walk(a, b, 1, true, |_, b| b);
        let after = remove(&p).unwrap();
        validate(&after).unwrap();
        assert_eq!(returned(&after, after.entry()), returned(&p, p.entry()));
    }
    assert!(remove(&prefix_walk(4, 2, 1, false, |_, b| b)).is_none());
    assert!(remove(&prefix_walk(4, 2, 2, true, |_, b| b)).is_none());
}

/// The second length held at the range proved for it, as a list's length
/// is, is still the count the walk starts from; a conversion without that
/// proof may mask it, so the second exit stays.
#[test]
fn a_clip_reads_a_length_through_its_proved_range() {
    use super::counters::prefix::remove;
    const RANGE: Class = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(1000),
    });
    let fitted: fn(&mut Builder, ValueId) -> ValueId = |x, b| x.fit_word(RANGE, b);
    for (a, b) in [(0, 3), (4, 0), (2, 4), (4, 2), (3, 3)] {
        let p = prefix_walk(a, b, 1, true, fitted);
        let after = remove(&p).unwrap();
        validate(&after).unwrap();
        assert_eq!(returned(&after, after.entry()), returned(&p, p.entry()));
    }
    let masked: fn(&mut Builder, ValueId) -> ValueId = |x, b| x.convert(RANGE, b);
    assert!(remove(&prefix_walk(4, 2000, 1, true, masked)).is_none());
}

fn outcome(p: &Program, word_bits: u16) -> super::evaluate::Outcome {
    use super::evaluate::{Config, RejectHost, evaluate};
    evaluate(
        p,
        p.entry(),
        &[],
        Config {
            word_bits,
            ..Config::default()
        },
        &mut RejectHost,
    )
    .unwrap()
    .outcome
}

/// The sum of `count` bytes of a global from the first, read at its base
/// plus an index that goes up by one while a count left goes down to zero.
fn counted_bytes(word_bits: u16, count: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits }).unwrap();
    let bytes: Vec<u8> = (1..=10).collect();
    let data = p.global(&bytes);
    p.define(main, |b, _| {
        let buffer = b.address_of(data);
        let base = b.convert(Class::Word, buffer);
        let zero = b.constant(Class::Word, 0);
        let left = b.constant(Class::Word, count);
        let result = b.loop_(&[zero, left, zero], &[Class::Word], |b, args| {
            let done = b.compare(Relation::Equal, args[1], zero);
            b.exit_if(done, |b| b.break_(&[args[2]]));
            let at = b.binary(Binary::Add, base, args[0]);
            let address = b.convert(Class::Address, at);
            let byte = b.load(Width::Byte, address, Offset::Bytes(0));
            let sum = b.binary(Binary::Add, args[2], byte);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, args[0], one);
            let fewer = b.binary(Binary::Sub, args[1], one);
            b.continue_(&[next, fewer, sum]);
        });
        b.ret(&result);
    });
    p
}

/// How many additions the first loop of the entry makes.
fn additions(p: &Program) -> usize {
    p.every(first_loop(p))
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            )
        })
        .count()
}

/// A machine whose loads take no index carries the address an index stepped
/// by a constant reaches, in place of adding the index to the base.
#[test]
fn carries_a_single_base_where_loads_take_no_index() {
    let source = counted_bytes(16, 6);
    let carried = super::carry_addresses(source.clone());
    validate(&carried).unwrap();
    assert_eq!(additions(&source), 3);
    assert_eq!(additions(&carried), 2);
    let answer = |p: &Program| {
        let config = super::evaluate::Config {
            word_bits: 16,
            ..super::evaluate::Config::default()
        };
        super::evaluate::evaluate(p, p.entry(), &[], config, &mut super::evaluate::RejectHost)
            .unwrap()
            .returned()
            .unwrap()
            .to_vec()
    };
    assert_eq!(answer(&carried), answer(&source));
    assert_eq!(answer(&source), [21u32.into()]);
}

/// Where a load reaches a base plus an index itself, there is nothing to
/// carry for a single base.
#[test]
fn leaves_a_single_base_where_loads_take_an_index() {
    let source = counted_bytes(64, 6);
    assert!(counters::address::carry(&source, true).is_none());
}

/// A walk over five bytes of a buffer on a 16-bit machine, its index a
/// byte that counts up beside a count left, passed on through a conversion
/// that takes nothing off, as narrowing a counter writes it.
fn narrowed_walk() -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 16 }).unwrap();
    let data = p.global(&[3, 1, 4, 1, 5, 9]);
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let buffer = b.address_of(data);
        let base = b.convert(Class::Word, buffer);
        let left = b.constant(byte, 5);
        let first = b.constant(byte, 0);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[left, first, zero], &[Class::Word], |b, now| {
            let (left, index, sum) = (now[0], now[1], now[2]);
            let none = b.constant(byte, 0);
            let done = b.compare(Relation::Equal, left, none);
            b.exit_if(done, |b| b.break_(&[sum]));
            let at = b.binary(Binary::Add, base, index);
            let address = b.convert(Class::Address, at);
            let read = b.load(Width::Byte, address, Offset::Bytes(0));
            let sum = b.binary_at(Class::Word, Binary::Add, sum, read);
            let one = b.constant(byte, 1);
            let fewer = b.binary_at(byte, Binary::Sub, left, one);
            let word_one = b.constant(Class::Word, 1);
            let next = b.binary_at(Class::Word, Binary::Add, index, word_one);
            let next = b.fit_word(byte, next);
            b.continue_(&[fewer, next, sum]);
        });
        b.ret(&result);
    });
    p
}

/// A narrowed index still becomes the address it reaches, carried from
/// one round to the next, where its step is passed on through a
/// conversion that takes nothing off.
#[test]
fn carries_the_address_of_a_narrowed_index() {
    let source = narrowed_walk();
    let value = super::carry_addresses(source.clone());
    validate(&value).unwrap();
    let body = first_loop(&value);
    let params = value.values(value.region(body).params);
    let bytes = params
        .iter()
        .filter(|&&param| value.class(param) == Class::fixed(8))
        .count();
    assert_eq!(bytes, 1, "an address carried in place of the byte index");
    for p in [&source, &value] {
        let result = super::evaluate::evaluate(
            p,
            p.entry(),
            &[],
            super::evaluate::Config {
                word_bits: 16,
                ..Default::default()
            },
            &mut super::evaluate::RejectHost,
        )
        .unwrap();
        assert_eq!(result.returned().unwrap(), &[14u8.into()]);
    }
}

/// The byte at `address`, a word, read as a word.
fn byte_at(b: &mut Builder, address: ValueId) -> ValueId {
    let address = b.convert(Class::Address, address);
    let byte = b.load_as(Width::Byte, address, Offset::Bytes(0), Class::fixed(8));
    b.convert(Class::Word, byte)
}

/// A walk over two tables at once: the first read at `i` from zero, the
/// second at `j` and `2 * j` from two, until `j` reaches six. With
/// `multiplies`, the sum takes in `i * j` too, which no distance joins.
fn walked_together(multiplies: bool) -> Program {
    let (mut program, main) = Program::new("main");
    let first = program.intern(&[1, 2, 3, 4, 5, 6, 7, 8]);
    let second = program.intern(&[10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120]);
    program.define(main, |b, _| {
        let first = b.address_of(first);
        let first = b.convert(Class::Word, first);
        let second = b.address_of(second);
        let second = b.convert(Class::Word, second);
        let zero = b.constant(Class::Word, 0);
        let two = b.constant(Class::Word, 2);
        let result = b.loop_(&[zero, two, zero], &[Class::Word], |b, now| {
            let (at, other, sum) = (now[0], now[1], now[2]);
            let six = b.constant(Class::Word, 6);
            let done = b.compare(Relation::Equal, other, six);
            b.exit_if(done, |b| b.break_(&[sum]));
            let mut sum = sum;
            let doubled = b.shift(Class::Word, super::Direction::Up, other, 1);
            for (table, index) in [(first, at), (second, other), (second, doubled)] {
                let address = b.binary(Binary::Add, table, index);
                let byte = byte_at(b, address);
                sum = b.binary(Binary::Add, sum, byte);
            }
            if multiplies {
                let product = b.binary(Binary::Mul, at, other);
                sum = b.binary(Binary::Add, sum, product);
            }
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            let next_other = b.binary(Binary::Add, other, one);
            b.continue_(&[next, next_other, sum]);
        });
        b.ret(&result);
    });
    program
}

/// `i` is `j - 2` on every round, so the loop carries `j` alone and reads
/// both tables, and tests where it ends, through it.
#[test]
fn walks_two_tables_with_one_counter() {
    let source = walked_together(false);
    validate(&source).unwrap();
    let together = counters(&source);
    validate(&together).unwrap();
    assert_eq!(carried(&source), [3]);
    assert_eq!(carried(&together), [2]);
    assert_eq!(
        returned(&together, together.entry()),
        returned(&source, source.entry())
    );
    assert_eq!(
        returned(&source, source.entry()),
        [(10 + 180 + 320_u32).into()]
    );
}

/// Counters multiplied are read as themselves, so both stay.
#[test]
fn keeps_counters_read_as_themselves() {
    let source = walked_together(true);
    assert_eq!(
        returned(&source, source.entry()),
        [(510 + 3 + 8 + 15_u32).into()]
    );
    assert_eq!(carried(&counters(&source)), [3]);
}

/// A counter wider than a 32-bit word, stepped with one the loop reads
/// tables through, is not one a sum of words can read in that one's place.
#[test]
fn keeps_a_counter_a_word_holds_over_a_wider_one() {
    let (mut program, main) = Program::new("main");
    let table = program.intern(&[1, 2, 3, 4, 5, 6, 7, 8]);
    program.define(main, |b, _| {
        let table = b.address_of(table);
        let table = b.convert(Class::Word, table);
        let wide = Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(1 << 40),
        });
        let start = b.constant(wide, 1 << 33);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[start, zero, zero], &[Class::Word], |b, now| {
            let (far, at, sum) = (now[0], now[1], now[2]);
            let four = b.constant(Class::Word, 4);
            let done = b.compare(Relation::Equal, at, four);
            b.exit_if(done, |b| b.break_(&[sum]));
            let address = b.binary(Binary::Add, table, at);
            let byte = byte_at(b, address);
            let sum = b.binary(Binary::Add, sum, byte);
            let one = b.constant(wide, 1);
            let next_far = b.binary_at(wide, Binary::Add, far, one);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            b.continue_(&[next_far, next, sum]);
        });
        b.ret(&result);
    });
    program
        .bind_word(super::WordWidth::new(32))
        .expect("an unbound word");
    validate(&program).unwrap();
    assert_eq!(returned(&program, program.entry()), [10_u32.into()]);
    let held = counters(&program);
    validate(&held).unwrap();
    assert_eq!(carried(&held), [3]);
}

/// How a loop of [`elements`] reads its table.
#[derive(Clone, Copy, PartialEq)]
enum Addressed {
    /// At `table + (start + at) * 2`.
    FromAStart,
    /// The same, summing `start + at` too.
    AndSumsTheIndex,
    /// At `table + (start * 2 + at) * 2`.
    FromARow,
    /// At `table + (step * 2 + at) * 2`, for the step of this round.
    FromItsStep,
    /// At `table + at * 2`.
    FromItsTable,
}

impl Addressed {
    fn index(self, b: &mut Builder, start: ValueId, at: ValueId, step: ValueId) -> ValueId {
        let row = match self {
            Self::FromItsTable => return at,
            Self::FromAStart | Self::AndSumsTheIndex => {
                return b.binary(Binary::Add, start, at);
            }
            Self::FromARow => start,
            Self::FromItsStep => step,
        };
        let first = b.shift(Class::Word, super::Direction::Up, row, 1);
        b.binary(Binary::Add, first, at)
    }
}

/// The sum of the elements a loop reads at 0, 1, 3 and 6 past the first:
/// steps that change, so that no address is stepped in the index's place.
fn elements(reads: Addressed) -> Program {
    let (mut p, main) = Program::new("main");
    let table: Vec<u8> = (1..=16_u16).flat_map(u16::to_le_bytes).collect();
    let table = p.intern(&table);
    p.define(main, |b, _| {
        let table = b.address_of(table);
        let table = b.convert(Class::Word, table);
        let two = b.constant(Class::Word, 2);
        let second = b.binary(Binary::Add, table, two);
        let start = byte_at(b, second);
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let result = b.loop_(&[zero, one, zero], &[Class::Word], |b, now| {
            let (at, step, mut sum) = (now[0], now[1], now[2]);
            let ten = b.constant(Class::Word, 10);
            let done = b.compare(Relation::Equal, at, ten);
            b.exit_if(done, |b| b.break_(&[sum]));
            let index = reads.index(b, start, at, step);
            let offset = b.shift(Class::Word, super::Direction::Up, index, 1);
            let address = b.binary(Binary::Add, table, offset);
            let address = b.convert(Class::Address, address);
            let read = b.load_as(Width::Bits16, address, Offset::Bytes(0), Class::fixed(16));
            let read = b.convert(Class::Word, read);
            sum = b.binary(Binary::Add, sum, read);
            if reads == Addressed::AndSumsTheIndex {
                sum = b.binary(Binary::Add, sum, index);
            }
            let next = b.binary(Binary::Add, at, step);
            let one = b.constant(Class::Word, 1);
            let step = b.binary(Binary::Add, step, one);
            b.continue_(&[next, step, sum]);
        });
        b.ret(&result);
    });
    p
}

/// How many sums each round of the entry's loops works out.
fn sums_a_round(p: &Program) -> usize {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .flat_map(|body| p.every(body))
        .filter(|op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            )
        })
        .count()
}

#[test]
fn an_element_is_read_from_a_base_outside_the_loop() {
    let source = elements(Addressed::FromAStart);
    validate(&source).unwrap();
    let based = super::hoist_bases(&source).expect("a table and a start to sum");
    let based = super::prune(based);
    validate(&based).unwrap();
    assert_eq!(returned(&source, source.entry()), [22_u8.into()]);
    assert_eq!(returned(&based, based.entry()), [22_u8.into()]);
    assert_eq!(sums_a_round(&based) + 1, sums_a_round(&source));
}

/// Where a row starts is a multiple worked out in the loop of a number that
/// is not.
#[test]
fn a_multiple_of_what_is_outside_the_loop_joins_the_base() {
    let source = elements(Addressed::FromARow);
    validate(&source).unwrap();
    let based = super::hoist_bases(&source).expect("a table and a row to sum");
    let based = super::prune(based);
    validate(&based).unwrap();
    assert_eq!(returned(&source, source.entry()), [30_u8.into()]);
    assert_eq!(returned(&based, based.entry()), [30_u8.into()]);
    assert_eq!(sums_a_round(&based) + 1, sums_a_round(&source));
}

/// An index read besides is summed all the same, a table alone is already
/// one register, and a multiple of what a round changes is in no base.
#[test]
fn an_address_with_no_sum_to_save_stays() {
    for (reads, sum) in [
        (Addressed::AndSumsTheIndex, 22 + 18_u8),
        (Addressed::FromItsTable, 14),
        (Addressed::FromItsStep, 34),
    ] {
        let source = elements(reads);
        assert_eq!(returned(&source, source.entry()), [sum.into()]);
        assert!(super::hoist_bases(&source).is_none());
    }
}

/// The sum of the bytes at `table + (start + (row + at))`, for rows of four
/// an outer loop steps through.
#[test]
fn a_row_joins_the_base_before_the_loop_along_it() {
    let (mut p, main) = Program::new("main");
    let table = p.intern(&[1, 2, 3, 4, 5, 6, 7, 8, 9]);
    p.define(main, |b, _| {
        let table = b.address_of(table);
        let table = b.convert(Class::Word, table);
        let start = byte_at(b, table);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[zero, zero], &[Class::Word], |b, now| {
            let (row, sum) = (now[0], now[1]);
            let end = b.constant(Class::Word, 8);
            let done = b.compare(Relation::Equal, row, end);
            b.exit_if(done, |b| b.break_(&[sum]));
            let zero = b.constant(Class::Word, 0);
            let along = b.loop_(&[zero, sum], &[Class::Word], |b, now| {
                let (at, sum) = (now[0], now[1]);
                let four = b.constant(Class::Word, 4);
                let done = b.compare(Relation::Equal, at, four);
                b.exit_if(done, |b| b.break_(&[sum]));
                let index = b.binary(Binary::Add, row, at);
                let index = b.binary(Binary::Add, start, index);
                let address = b.binary(Binary::Add, table, index);
                let byte = byte_at(b, address);
                let sum = b.binary(Binary::Add, sum, byte);
                let one = b.constant(Class::Word, 1);
                let next = b.binary(Binary::Add, at, one);
                b.continue_(&[next, sum]);
            })[0];
            let four = b.constant(Class::Word, 4);
            let next = b.binary(Binary::Add, row, four);
            b.continue_(&[next, along]);
        });
        b.ret(&result);
    });
    validate(&p).unwrap();
    let based = super::prune(super::hoist_bases(&p).expect("terms to sum outside"));
    validate(&based).unwrap();
    assert_eq!(returned(&p, p.entry()), [44_u8.into()]);
    assert_eq!(returned(&based, based.entry()), [44_u8.into()]);
    // A round along a row adds the index, the byte and the step. Before
    // each row its number joins the base. Each is counted once more as part
    // of the loop around it.
    assert_eq!((sums_a_round(&p), sums_a_round(&based)), (11, 8));
}

/// The sum of the first byte of the second to fourth of some records of 16
/// bytes, from a start and to an end the program reads. With `skips`, a
/// round where the sum is two goes on without reading.
fn some_records(skips: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    let table: Vec<u8> = (1..=6)
        .flat_map(|first| [&[first][..], &[0; 15]].concat())
        .collect();
    let table = p.intern(&table);
    p.define(main, |b, _| {
        let table = b.address_of(table);
        let table = b.convert(Class::Word, table);
        let start = byte_at(b, table);
        let three = b.constant(Class::Word, 3);
        let end = b.binary(Binary::Add, start, three);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[start, zero], &[Class::Word], |b, now| {
            let (at, sum) = (now[0], now[1]);
            let done = b.compare(Relation::Equal, at, end);
            b.exit_if(done, |b| b.break_(&[sum]));
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            if skips {
                let two = b.constant(Class::Word, 2);
                let skipped = b.compare(Relation::Equal, sum, two);
                b.exit_if(skipped, |b| b.continue_(&[next, sum]));
            }
            let offset = b.shift(Class::Word, super::Direction::Up, at, 4);
            let address = b.binary(Binary::Add, table, offset);
            let byte = byte_at(b, address);
            let sum = b.binary(Binary::Add, sum, byte);
            b.continue_(&[next, sum]);
        });
        b.ret(&result);
    });
    p
}

/// No load scales an index by 16, so the walk carries the address. The
/// index is any word, but a round that reads cannot go all the way around.
#[test]
fn a_walk_reading_each_round_ends_at_an_address() {
    for (skips, sum) in [(false, 2 + 3 + 4_u8), (true, 2)] {
        let source = some_records(skips);
        validate(&source).unwrap();
        assert_eq!(returned(&source, source.entry()), [sum.into()]);
        let held = counters(&source);
        validate(&held).unwrap();
        assert_eq!(returned(&held, held.entry()), [sum.into()]);
        let scales = held
            .every(first_loop(&held))
            .any(|op| matches!(op, Op::Shift { .. }));
        assert_eq!(scales, skips);
    }
}
