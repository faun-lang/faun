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

/// A walk over six numbers from `from`, each round adding 1 where the count
/// done is below six, as a read checked against a list's length is: the
/// six it is compared with is the one it counts down from.
fn checked(from: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let class = Class::fixed(16);
        let from = b.constant(class, from);
        let count = b.constant(class, 6);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[from, count, zero], &[Class::Word], |b, now| {
            let (at, left, sum) = (now[0], now[1], now[2]);
            let none = b.constant(class, 0);
            let done = b.compare(Relation::Equal, left, none);
            b.exit_if(done, |b| b.break_(&[sum]));
            let below = b.compare(Relation::Less, at, count);
            let one = b.constant(class, 1);
            let counted = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let one = b.constant(Class::Word, 1);
                    b.yield_(&[one]);
                },
                |b| b.yield_(&[zero]),
            );
            let next = b.binary(Binary::Add, at, one);
            let fewer = b.binary(Binary::Sub, left, one);
            let sum = b.binary_at(Class::Word, Binary::Add, sum, counted[0]);
            b.continue_(&[next, fewer, sum]);
        });
        b.ret(&result);
    });
    p
}

fn comparisons(p: &Program) -> usize {
    let entry = p.function(p.entry()).body().unwrap();
    p.every(entry)
        .filter(|op| {
            matches!(
                op,
                Op::Compare {
                    relation: Relation::Less,
                    ..
                }
            )
        })
        .count()
}

#[test]
fn count_done_from_zero_is_below_where_it_ends() {
    let source = checked(0);
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(comparisons(&value), 0);
    assert_eq!(returned(&value, value.entry()), [6u8.into()]);
}

/// From 3, the count done passes 6 before the walk ends.
#[test]
fn count_done_from_elsewhere_is_compared() {
    let value = counters(&checked(3));
    assert_eq!(comparisons(&value), 1);
    assert_eq!(returned(&value, value.entry()), [3u8.into()]);
}

fn projected(independent_count: Option<u64>) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let class = Class::fixed(8);
        let zero = b.constant(class, 0);
        let sum = b.constant(Class::Word, 0);
        let len = b.constant(
            Class::Word,
            if independent_count.is_some() { 2 } else { 258 },
        );
        let left = match independent_count {
            Some(count) => b.constant(class, count),
            None => b.convert(class, len),
        };
        let result = b.loop_(&[zero, left, sum], &[Class::Word], |b, now| {
            let [done, left, sum] = [now[0], now[1], now[2]];
            let empty = b.compare(Relation::Equal, left, zero);
            b.exit_if(empty, |b| b.break_(&[sum]));
            let at = b.binary_at(Class::Word, Binary::Monus, len, left);
            let below = b.compare(Relation::Less, at, len);
            let read = b.binary_at(Class::Word, Binary::Mul, at, below);
            let sum = b.binary_at(Class::Word, Binary::Add, sum, read);
            let one = b.constant(class, 1);
            let done = b.binary(Binary::Add, done, one);
            let left = b.binary(Binary::Sub, left, one);
            b.continue_(&[done, left, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn position_from_remaining_keeps_the_start_offset() {
    let source = projected(None);
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [2]);
    assert_eq!(comparisons(&value), 0);
    assert_eq!(returned(&value, value.entry()), [513u16.into()]);
}

#[test]
fn position_from_an_independent_count_is_checked() {
    let source = projected(Some(3));
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [3]);
    assert_eq!(comparisons(&value), 1);
    assert_eq!(returned(&value, value.entry()), [1u8.into()]);
}

/// A walk as [`projected`] counts it, whose rounds convert the length to
/// `inside` again before taking what is left from it, as a loop does that
/// reads the length of a list it writes: the count left starts at the
/// length's low eight bits. Where it `pauses`, the first round steps
/// neither count.
fn reconverted(inside: Class, pauses: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let class = Class::fixed(8);
        let zero = b.constant(class, 0);
        let sum = b.constant(Class::Word, 0);
        let len = b.constant(Class::Word, 258);
        let left = b.convert(class, len);
        let result = b.loop_(&[zero, left, sum], &[Class::Word], |b, now| {
            let [done, left, sum] = [now[0], now[1], now[2]];
            let empty = b.compare(Relation::Equal, left, zero);
            b.exit_if(empty, |b| b.break_(&[sum]));
            if pauses {
                let unstarted = b.compare(Relation::Equal, sum, zero);
                let seven = b.constant(Class::Word, 7);
                b.exit_if(unstarted, |b| b.continue_(&[done, left, seven]));
            }
            let length = b.convert(inside, len);
            let at = b.binary_at(Class::Word, Binary::Monus, length, left);
            let below = b.compare(Relation::Less, at, len);
            let read = b.binary_at(Class::Word, Binary::Mul, at, below);
            let sum = b.binary_at(Class::Word, Binary::Add, sum, read);
            let one = b.constant(class, 1);
            let done = b.binary(Binary::Add, done, one);
            let left = b.binary(Binary::Sub, left, one);
            b.continue_(&[done, left, sum]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn position_from_a_length_converted_again_is_the_count_done() {
    let source = reconverted(Class::fixed(8), false);
    validate(&source).unwrap();
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [2]);
    assert_eq!(comparisons(&value), 0);
    assert_eq!(returned(&value, value.entry()), [1u8.into()]);
}

/// The length's low four bits are its low eight here, but nothing says so
/// of a length in general.
#[test]
fn position_from_a_length_converted_otherwise_is_checked() {
    let source = reconverted(Class::fixed(4), false);
    validate(&source).unwrap();
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [3]);
    assert_eq!(comparisons(&value), 1);
    assert_eq!(returned(&value, value.entry()), [1u8.into()]);
}

#[test]
fn position_from_a_count_a_round_leaves_alone_is_checked() {
    let source = reconverted(Class::fixed(8), true);
    validate(&source).unwrap();
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(carried(&value), [3]);
    assert_eq!(comparisons(&value), 1);
    assert_eq!(returned(&value, value.entry()), [8u8.into()]);
}

fn countdown(shared_extent: bool) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let class = Class::fixed(16);
        let start = b.constant(class, 4);
        let zero = b.constant(class, 0);
        let length = if shared_extent { start } else { zero };
        let result = b.loop_(&[start, zero], &[class], |b, now| {
            let [left, total] = [now[0], now[1]];
            let finished = b.compare(Relation::Equal, left, zero);
            b.exit_if(finished, |b| b.break_(&[total]));
            let at = b.binary(Binary::Monus, length, left);
            let below = b.compare(Relation::Less, at, length);
            let below = b.convert(class, below);
            let total = b.binary(Binary::Add, total, below);
            let one = b.constant(class, 1);
            let fewer = b.binary(Binary::Sub, left, one);
            b.continue_(&[fewer, total]);
        });
        b.ret(&result);
    });
    program
}

#[test]
fn projected_countdown_keeps_only_its_exit_test() {
    let source = countdown(true);
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(comparisons(&value), 0);
    assert_eq!(returned(&value, value.entry()), [4u8.into()]);
}

#[test]
fn projected_countdown_checks_another_extent() {
    let source = countdown(false);
    let value = counters(&source);
    validate(&value).unwrap();
    assert_eq!(comparisons(&value), 1);
    assert_eq!(returned(&value, value.entry()), [0u8.into()]);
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
        let multiplications = value
            .every(body)
            .filter(|op| {
                matches!(
                    op,
                    Op::Binary {
                        op: Binary::Mul,
                        ..
                    }
                )
            })
            .count();
        assert_eq!(multiplications, products);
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

fn strided_sum(word_bits: u16, limit: u64, step: u8, class: Class) -> Program {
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
        let stride = b.load(Width::Byte, buffer, Offset::Bytes(0));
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

#[test]
fn advances_independent_reads_without_losing_the_sum() {
    for bits in [32, 64] {
        for (limit, step) in [(0, 2), (3, 0), (3, 2)] {
            for (class, products) in [(Class::fixed(16), 0), (Class::Word, 1)] {
                // A full word times 24 can alias the end address before the limit.
                let source = strided_sum(bits, limit, step, class);
                let value = counters(&source);
                validate(&value).unwrap();
                let body = first_loop(&value);
                assert_eq!(
                    value
                        .every(body)
                        .filter(|op| matches!(
                            op,
                            Op::Binary {
                                op: Binary::Mul,
                                ..
                            }
                        ))
                        .count(),
                    products
                );
                for p in [&source, &value] {
                    let result = super::evaluate::evaluate(
                        p,
                        p.entry(),
                        &[],
                        super::evaluate::Config {
                            word_bits: bits,
                            ..Default::default()
                        },
                        &mut super::evaluate::RejectHost,
                    )
                    .unwrap();
                    let expected = if limit == 0 { 0u8 } else { 9 + 3 * step };
                    assert_eq!(result.returned().unwrap(), &[expected.into()]);
                }
            }
        }
    }
}

fn divided(width: u64, step: u64) -> Program {
    divided_from(0, width, step)
}

fn divided_from(from: u64, width: u64, step: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let class = Class::fixed(16);
        let width = b.constant(Class::Bounded(barb::Bounds::at(width)), width);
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
        assert_eq!(carried(&held), [params]);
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

/// What a round reads of its counter divided by a width worked out in
/// the round from one fixed before the loop.
#[derive(Clone, Copy, Debug)]
enum Reads {
    /// The remainder, and the quotient only on some rounds.
    Branched,
    /// The quotient alone.
    Quotient,
    /// The remainder alone, by a constant.
    ConstantRemainder,
    /// The remainder, and the quotient's own remainder and quotient by
    /// another width.
    Planes,
}

fn scattered(width: u64, reads: Reads) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let class = Class::fixed(16);
        let half = b.constant(class, width / 2);
        let outside = b.binary(Binary::Add, half, half);
        let first = b.constant(class, 0);
        let end = b.constant(class, 40);
        let result = b.loop_(&[first, first], &[class], |b, state| {
            let [at, sum] = [state[0], state[1]];
            let finished = b.compare(Relation::Equal, at, end);
            b.exit_if(finished, |b| b.break_(&[sum]));
            let odd = b.constant(class, width % 2);
            let divisor = b.binary(Binary::Add, outside, odd);
            let digit = match reads {
                Reads::Branched => branched(b, at, divisor),
                Reads::Quotient => b.binary(Binary::Div, at, divisor),
                Reads::ConstantRemainder => {
                    let width = b.constant(class, width);
                    b.binary(Binary::Mod, at, width)
                }
                Reads::Planes => {
                    let height = b.binary(Binary::Add, outside, half);
                    planes(b, at, divisor, height)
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

/// The sum of `at`'s column, row and plane in a block `width` wide and
/// `height` high.
fn planes(b: &mut Builder, at: ValueId, width: ValueId, height: ValueId) -> ValueId {
    let column = b.binary(Binary::Mod, at, width);
    let rows = b.binary(Binary::Div, at, width);
    let row = b.binary(Binary::Mod, rows, height);
    let plane = b.binary(Binary::Div, rows, height);
    let sum = b.binary(Binary::Add, column, row);
    b.binary(Binary::Add, sum, plane)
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
/// remainder and quotient, wherever else the round reads either, and by a
/// width the round works out from what it was before the loop.
#[test]
fn division_carries_a_lone_or_branched_quotient() {
    for (reads, width, left) in [
        (Reads::Branched, 7, 0),
        (Reads::Branched, 0, 0),
        (Reads::Quotient, 6, 0),
        (Reads::Quotient, 1, 0),
        (Reads::ConstantRemainder, 6, 1),
        (Reads::Planes, 3, 0),
        (Reads::Planes, 2, 0),
        (Reads::Planes, 0, 0),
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

#[test]
fn local_passes_defer_quotient_carry_to_global_pruning() {
    let passes = super::FinalPasses {
        choices: false,
        remainders: false,
        word: 64,
    };
    assert!(passes.run(&divided(3, 1)).is_none());
    let source = divided(3, 2);
    let result = passes.run(&source).unwrap();
    validate(&result).unwrap();
    assert_eq!(
        returned(&result, result.entry()),
        returned(&source, source.entry())
    );
}

#[test]
fn local_passes_reuse_storage_across_different_bodies() {
    let (mut source, main) = Program::new("main");
    let helpers =
        ["one", "two", "three"].map(|name| source.declare(name, &[Class::Word], &[Class::Word]));
    for (id, step) in helpers.into_iter().zip(1..=3) {
        source.define(id, |b, args| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let increment = b.constant(Class::Word, step);
            let result = b.loop_(&[args[0], zero, increment], &[Class::Word], |b, state| {
                let done = b.compare(Relation::Equal, state[0], zero);
                b.exit_if(done, |b| b.break_(&[state[1]]));
                let next = b.binary(Binary::Sub, state[0], one);
                let sum = b.binary(Binary::Add, state[1], state[2]);
                b.continue_(&[next, sum, state[2]]);
            });
            b.ret(&result);
        });
    }
    source.define(main, |b, _| {
        let mut n = b.constant(Class::Word, 4);
        for helper in helpers {
            n = b.call(helper, &[n])[0];
        }
        b.ret(&[n]);
    });
    let passes = super::FinalPasses {
        choices: true,
        remainders: true,
        word: 64,
    };
    let result = passes.run(&source).unwrap();
    validate(&result).unwrap();
    assert_eq!(returned(&result, main), returned(&source, main));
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

#[derive(Clone, Copy, Debug)]
enum Row {
    Plain(u64),
    Interior(u16),
    Write,
    Read,
    Wrap,
}

fn guarded_row(width: u64, end: u64, kind: Row, word_bits: u16) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits }).unwrap();
    let cell = p.global(&[0; 8]);
    p.define(main, |b, _| {
        let address = b.address_of(cell);
        let class = Class::fixed(if matches!(kind, Row::Wrap) { 8 } else { 16 });
        let margin = b.constant(
            class,
            match kind {
                Row::Plain(n) => n,
                _ => 2,
            },
        );
        let width = b.constant(Class::fixed(8), width);
        let stop = b.constant(class, end);
        let zero = b.constant(class, 0);
        let one = b.constant(class, 1);
        b.loop_(&[zero], &[], |b, args| {
            let at = args[0];
            let done = b.compare(Relation::Equal, at, stop);
            b.if_(
                done,
                &[],
                |b| b.break_(&[]),
                |b| {
                    let next = b.binary(Binary::Add, at, one);
                    let row = b.binary(Binary::Div, at, width);
                    let column = b.binary(Binary::Mod, at, width);
                    let edge = row_edge(b, kind, column, row, width, margin, class);
                    write_sum(b, address, edge, next, row, kind);
                    b.continue_(&[next]);
                },
            );
        });
        let answer = b.load(Width::Word, address, Offset::Bytes(0));
        b.ret(&[answer]);
    });
    p
}

fn row_edge(
    b: &mut Builder,
    kind: Row,
    column: ValueId,
    row: ValueId,
    width: ValueId,
    margin: ValueId,
    class: Class,
) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let column = match kind {
        Row::Interior(bits) => b.convert(Class::fixed(bits), column),
        _ => column,
    };
    let following = b.binary_at(class, Binary::Add, column, margin);
    let mut within = b.compare(Relation::Less, following, width);
    if matches!(kind, Row::Interior(_)) {
        let one = b.constant(class, 1);
        for coord in [row, column] {
            let low = b.compare(Relation::Less, coord, one);
            within = b.if_(
                low,
                &[Class::Word],
                |b| b.yield_(&[zero]),
                |b| b.yield_(&[within]),
            )[0];
        }
    }
    b.compare(Relation::Equal, within, zero)
}

fn write_sum(
    b: &mut Builder,
    address: ValueId,
    edge: ValueId,
    next: ValueId,
    row: ValueId,
    kind: Row,
) {
    if matches!(kind, Row::Write) {
        b.store(Width::Word, address, Offset::Bytes(0), row);
    }
    let next = if matches!(kind, Row::Read) {
        b.load(Width::Word, address, Offset::Bytes(0))
    } else {
        next
    };
    let sum = b.if_(
        edge,
        &[Class::Word],
        |b| {
            let n = b.convert(Class::Word, row);
            b.yield_(&[n]);
        },
        |b| {
            let prior = b.load(Width::Word, address, Offset::Bytes(0));
            let n = b.binary(Binary::Add, prior, next);
            b.yield_(&[n]);
        },
    );
    b.store(Width::Word, address, Offset::Bytes(0), sum[0]);
}

#[test]
fn runs_stop_on_both_row_and_input_boundaries() {
    for width in [0, 1, 2, 3, 7] {
        for end in 0..=15 {
            for (kind, loops) in [
                (Row::Plain(1), 2),
                (Row::Plain(2), 2),
                (Row::Interior(8), 2),
                (Row::Interior(2), 1),
                (Row::Write, 1),
                (Row::Read, 1),
                (Row::Wrap, 1),
            ] {
                for word_bits in [32, 64] {
                    let p = guarded_row(width, end, kind, word_bits);
                    let value = counters(&p);
                    validate(&value).unwrap();
                    assert!(!value.ops.iter().any(|op| matches!(op, Op::Select { .. })));
                    assert_eq!(carried(&value).len(), loops);
                    assert_eq!(
                        outcome(&value, word_bits),
                        outcome(&p, word_bits),
                        "{width} {end} {kind:?} {word_bits}"
                    );
                }
            }
        }
    }
}

#[test]
fn strides_require_a_stable_factor_and_unit_steps() {
    for (varying, step) in [(false, 1), (true, 1), (false, 2)] {
        let (mut p, entry) = Program::new("main");
        p.define(entry, |b, _| {
            let class = Class::fixed(16);
            let zero = b.constant(class, 0);
            let four = b.constant(class, 4);
            let stride = b.loop_(&[four], &[class], |b, now| b.break_(&[now[0]]))[0];
            let sum = b.loop_(&[zero, four, zero], &[class], |b, now| {
                let done = b.compare(Relation::Equal, now[1], zero);
                b.exit_if(done, |b| b.break_(&[now[2]]));
                let by = b.constant(class, step);
                let left = b.binary(Binary::Sub, now[1], by);
                let next = b.binary(Binary::Add, now[0], by);
                let factor = if varying { next } else { stride };
                let product = b.binary(Binary::Mul, now[0], factor);
                let index = b.binary(Binary::Add, product, four);
                let sum = b.binary(Binary::Add, now[2], index);
                b.continue_(&[next, left, sum]);
            });
            b.ret(&sum);
        });
        let after = counters(&p);
        validate(&after).unwrap();
        assert_eq!(returned(&after, entry), returned(&p, entry));
        let body = after.function(entry).body().unwrap();
        assert_eq!(
            after.every(body).any(|op| matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )),
            varying || step != 1
        );
    }
}

#[test]
fn a_counted_walk_multiplies_its_captures_once() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let three = b.constant(Class::Word, 3);
        let result = b.loop_(&[zero, three, zero], &[Class::Word], |b, vars| {
            let done = b.compare(Relation::Equal, vars[1], zero);
            b.exit_if(done, |b| b.break_(&[vars[2]]));
            let base = b.binary(Binary::Mul, three, three);
            let term = b.binary(Binary::Mul, vars[0], base);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, vars[0], one);
            let left = b.binary(Binary::Sub, vars[1], one);
            let sum = b.binary(Binary::Add, vars[2], term);
            b.continue_(&[next, left, sum]);
        });
        b.ret(&result);
    });
    let result = counters(&p);
    validate(&result).unwrap();
    let body = result.function(main).body().unwrap();
    let products = result
        .walk(body)
        .filter(|(op, _)| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )
        })
        .count();
    assert_eq!(products, 1);
    assert_eq!(returned(&result, main), [27u8.into()]);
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

#[derive(Clone, Copy)]
enum Pitch {
    Fixed,
    Local,
    Guarded,
}

fn row_neighbors(mode: Pitch, bits: u16) -> Program {
    let (mut p, main) = Program::new("main");
    p.bind_layout(Layout { word_bits: bits }).unwrap();
    let data = p.global(&[2, 3, 4, 5, 6, 7, 8, 9]);
    p.define(main, |b, _| {
        let buffer = b.address_of(data);
        let base = b.convert(Class::Word, buffer);
        let first = b.constant(Class::Word, 2);
        let one = b.constant(Class::Word, 1);
        let end = b.constant(Class::Word, 6);
        let pitch = b.load(Width::Byte, buffer, Offset::Bytes(0));
        let result = b.loop_(&[first], &[Class::Word], |b, args| {
            let index = args[0];
            let pitch = if matches!(mode, Pitch::Local) {
                b.load(Width::Byte, buffer, Offset::Bytes(0))
            } else {
                pitch
            };
            if matches!(mode, Pitch::Guarded) {
                let stop = b.compare(Relation::Equal, index, pitch);
                b.exit_if(stop, |b| b.break_(&[index]));
            }
            let mut neighbor = |op| {
                let at = b.binary(op, index, pitch);
                let address = b.binary(Binary::Add, base, at);
                let address = b.convert(Class::Address, address);
                b.load(Width::Byte, address, Offset::Bytes(0))
            };
            let left = neighbor(Binary::Sub);
            let right = neighbor(Binary::Add);
            let sum = b.binary(Binary::Add, left, right);
            b.store(Width::Byte, buffer, Offset::Bytes(7), sum);
            let next = b.binary(Binary::Add, index, one);
            let done = b.compare(Relation::Equal, next, end);
            b.exit_if(done, |b| b.break_(&[sum]));
            b.continue_(&[next]);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn only_invariant_row_offsets_leave_a_bottom_tested_loop() {
    for word_bits in [32, 64] {
        for mode in [Pitch::Fixed, Pitch::Local, Pitch::Guarded] {
            let p = row_neighbors(mode, word_bits);
            let value = counters(&p);
            validate(&value).unwrap();
            let body = first_loop(&value);
            let subtracts = value.every(body).any(|op| {
                matches!(
                    op,
                    Op::Binary {
                        op: Binary::Sub,
                        ..
                    }
                )
            });
            assert_eq!(subtracts, !matches!(mode, Pitch::Fixed));
            assert_eq!(outcome(&value, word_bits), outcome(&p, word_bits));
        }
    }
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
    assert!(counters::address::plan(&source, true).is_none());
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
/// `sums_both`, the sum takes in `i` and `j` themselves, which is not a
/// value from before the loop.
fn walked_together(sums_both: bool) -> Program {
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
            if sums_both {
                sum = b.binary(Binary::Add, sum, at);
                sum = b.binary(Binary::Add, sum, other);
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

/// `j` is `i + 2` on every round, so the loop carries `i` alone and reads
/// both tables, and tests where it ends, through it.
#[test]
fn walks_two_tables_with_one_counter() {
    let source = walked_together(false);
    validate(&source).unwrap();
    let together = counters::together::together(&source).expect("one counter");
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

/// Counters the sum takes in are read as themselves, so both stay.
#[test]
fn keeps_counters_read_as_themselves() {
    let source = walked_together(true);
    assert_eq!(
        returned(&source, source.entry()),
        [(510 + 6 + 14_u32).into()]
    );
    assert!(counters::together::together(&source).is_none());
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
    if let Some(together) = counters::together::together(&program) {
        validate(&together).unwrap();
        assert_eq!(carried(&together), [3]);
    }
}
