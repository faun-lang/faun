use super::test_support::returned;
use super::{
    Binary, Builder, Class, Offset, Op, Program, Relation, ValueId, Width, merge_ifs::merge_ifs,
    validate,
};

/// How many branches `p`'s entry holds.
fn branches(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter(|op| matches!(op, Op::If { .. }))
        .count()
}

/// How many branches `p`'s entry, or the function it calls, holds once
/// merged on a machine with room for code and on a small one. On both it
/// returns `expected`.
fn merged_branches(p: &Program, expected: u8) -> [usize; 2] {
    [64, 16].map(|word_bits| {
        let merged = merge_ifs(p, usize::MAX, word_bits);
        validate(&merged).unwrap();
        assert_eq!(returned(&merged, merged.entry()), [expected.into()]);
        merged
            .bodies()
            .flat_map(|body| merged.every(body))
            .filter(|op| matches!(op, Op::If { .. }))
            .count()
    })
}

/// A program returning what `define` does with `argument`, which it cannot
/// tell beforehand.
fn applied(argument: u64, define: impl FnOnce(&mut Builder, ValueId) -> ValueId) -> Program {
    let (mut p, main) = Program::new("main");
    let applied = p.declare("applied", &[Class::Word], &[Class::Word]);
    p.define(applied, |b, args| {
        let answer = define(b, args[0]);
        b.ret(&[answer]);
    });
    p.define(main, |b, _| {
        let argument = b.constant(Class::Word, argument);
        let answer = b.call_one(applied, &[argument]);
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    p
}

/// Two branches on one condition, the second reading what the first
/// answered, are one branch answering the same.
#[test]
fn merges_adjacent_branches_with_same_condition() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| {
                let ten = b.constant(Class::Word, 10);
                b.yield_(&[ten]);
            },
            |b| {
                let twenty = b.constant(Class::Word, 20);
                b.yield_(&[twenty]);
            },
        );
        let second = b.if_(
            below,
            &[Class::Word],
            |b| {
                let more = b.binary(Binary::Add, first[0], three);
                b.yield_(&[more]);
            },
            |b| b.yield_(&[four]),
        );
        let sum = b.binary(Binary::Add, first[0], second[0]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&p), 2);
    assert_eq!(branches(&merged), 1);
    assert_eq!(returned(&merged, merged.entry()), returned(&p, p.entry()));
    assert_eq!(returned(&merged, merged.entry()), [23u8.into()]);
}

/// A target carrying two values out of a branch keeps a run answering
/// three as two branches: the first two merged, the third as it was.
#[test]
fn limits_branch_merging_by_carried_values() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let mut results = Vec::new();
        for (yes, no) in [(1, 2), (10, 20), (100, 200)] {
            let branch_values = b.if_(
                below,
                &[Class::Word],
                |b| {
                    let yes = b.constant(Class::Word, yes);
                    b.yield_(&[yes]);
                },
                |b| {
                    let no = b.constant(Class::Word, no);
                    b.yield_(&[no]);
                },
            );
            results.push(branch_values[0]);
        }
        let some = b.binary(Binary::Add, results[0], results[1]);
        let all = b.binary(Binary::Add, some, results[2]);
        b.ret(&[all]);
    });
    let merged = merge_ifs(&p, 2, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 2);
    assert_eq!(returned(&merged, merged.entry()), [111u8.into()]);
}

/// What the first branch answers that only the second's arms read is not
/// answered by the merged branch.
#[test]
fn keeps_branch_local_inputs_inside_merged_branch() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[three]),
            |b| b.yield_(&[four]),
        );
        let second = b.if_(
            below,
            &[Class::Word],
            |b| {
                let more = b.binary(Binary::Add, first[0], three);
                b.yield_(&[more]);
            },
            |b| b.yield_(&[first[0]]),
        );
        b.ret(&[second[0]]);
    });
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    let body = merged.function(merged.entry()).body().unwrap();
    let branch_values: Vec<usize> = merged
        .walk(body)
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .map(|(_, results)| results.len())
        .collect();
    assert_eq!(branch_values, [1]);
    assert_eq!(returned(&merged, merged.entry()), [6u8.into()]);
}

/// Two branches on `below` with `between` written between them, the second
/// branch reading `between`'s result or not.
fn branches_around_a_sum(second_reads_between: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[three]),
            |b| b.yield_(&[four]),
        );
        let between = b.binary(Binary::Add, first[0], four);
        let read = if second_reads_between { between } else { three };
        let second = b.if_(
            below,
            &[Class::Word],
            |b| {
                let more = b.binary(Binary::Add, read, three);
                b.yield_(&[more]);
            },
            |b| b.yield_(&[four]),
        );
        let sum = b.binary(Binary::Add, between, second[0]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn merges_branches_past_a_calculation_the_second_does_not_read() {
    let p = branches_around_a_sum(false);
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 1);
    assert_eq!(returned(&merged, merged.entry()), [13u8.into()]);
}

#[test]
fn takes_what_the_second_branch_reads_into_the_arms() {
    assert_eq!(merged_branches(&branches_around_a_sum(true), 17), [1, 2]);
}

/// Three branches on `below`, a sum after the first, the third reading the
/// sum or not. The third follows the second straight away, but merged it
/// would stand before the sum too.
fn branches_past_an_earlier_sum(third_reads_sum: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let choose = |b: &mut Builder, yes, no| {
            b.if_(
                below,
                &[Class::Word],
                |b| b.yield_(&[yes]),
                |b| b.yield_(&[no]),
            )[0]
        };
        let first = choose(b, three, four);
        let between = b.binary(Binary::Add, first, four);
        let second = choose(b, four, first);
        let third = choose(b, if third_reads_sum { between } else { three }, second);
        let sum = b.binary(Binary::Add, between, third);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn merges_a_third_branch_reading_nothing_between() {
    let p = branches_past_an_earlier_sum(false);
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 1);
    assert_eq!(returned(&merged, merged.entry()), [10u8.into()]);
}

#[test]
fn takes_what_a_third_branch_reads_into_the_arms() {
    assert_eq!(
        merged_branches(&branches_past_an_earlier_sum(true), 14),
        [1, 2]
    );
}

/// What a call does stays before the second branch, in each arm. A small
/// machine cannot spare writing it twice.
#[test]
fn takes_a_call_between_branches_into_the_arms() {
    let (mut p, main) = Program::new("main");
    let other = p.declare("other", &[], &[Class::Word]);
    p.define(other, |b, _| {
        let one = b.constant(Class::Word, 1);
        b.ret(&[one]);
    });
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[three]),
            |b| b.yield_(&[four]),
        );
        let called = b.call(other, &[]);
        let second = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[four]),
            |b| b.yield_(&[three]),
        );
        let sum = b.binary(Binary::Add, first[0], second[0]);
        let sum = b.binary(Binary::Add, sum, called[0]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    assert_eq!(merged_branches(&p, 8), [1, 2]);
}

/// Two branches on one condition with a natural converted between them,
/// the second branch reading that natural or not.
fn branches_around_a_conversion(second_reads_natural: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        // Not a conversion of `four`, which converting back would only read.
        let wide = b.natural(&num_bigint::BigUint::from(4u8));
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[three]),
            |b| b.yield_(&[four]),
        );
        let between = b.convert(Class::Word, wide);
        let second = b.if_(
            below,
            &[Class::Word],
            |b| {
                let read = if second_reads_natural {
                    b.convert(Class::Word, wide)
                } else {
                    four
                };
                b.yield_(&[read]);
            },
            |b| b.yield_(&[three]),
        );
        let sum = b.binary(Binary::Add, first[0], second[0]);
        let sum = b.binary(Binary::Add, sum, between);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn merges_branches_past_a_conversion_of_a_natural_neither_reads() {
    let merged = merge_ifs(&branches_around_a_conversion(false), usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 1);
    assert_eq!(returned(&merged, merged.entry()), [11u8.into()]);
}

#[test]
fn takes_a_conversion_of_a_natural_the_second_reads_into_the_arms() {
    assert_eq!(
        merged_branches(&branches_around_a_conversion(true), 11),
        [1, 2]
    );
}

/// A word may be too large for a natural held in place, and making room
/// for it can stop the program, so it stays between the branches.
#[test]
fn takes_a_natural_that_may_be_allocated_into_the_arms() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let first = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[three]),
            |b| b.yield_(&[four]),
        );
        let wide = b.convert(Class::Natural, first[0]);
        let second = b.if_(
            below,
            &[Class::Word],
            |b| b.yield_(&[four]),
            |b| b.yield_(&[three]),
        );
        let narrow = b.convert(Class::Word, wide);
        let sum = b.binary(Binary::Add, narrow, second[0]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    assert_eq!(merged_branches(&p, 7), [1, 2]);
}

/// Two branches on `three < four` with what `between` writes between them,
/// which the second reads.
fn branches_around(between: impl FnOnce(&mut Builder, ValueId) -> ValueId) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        let below = b.compare(Relation::Less, three, four);
        let choose = |b: &mut Builder, yes, no| {
            b.if_(
                below,
                &[Class::Word],
                |b| b.yield_(&[yes]),
                |b| b.yield_(&[no]),
            )[0]
        };
        let first = choose(b, three, four);
        let between = between(b, first);
        let second = choose(b, between, four);
        b.ret(&[second]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn takes_no_more_into_the_arms_than_a_test_is_worth() {
    let sums = |count| {
        branches_around(|b, first| {
            (0..count).fold(first, |sum, _| b.binary(Binary::Add, sum, first))
        })
    };
    assert_eq!(merged_branches(&sums(24), 75), [1, 2]);
    assert_eq!(merged_branches(&sums(25), 78), [2, 2]);
}

/// The third branch counted is the loop's own.
#[test]
fn keeps_branches_apart_around_a_loop() {
    let p = branches_around(|b, first| {
        b.loop_(&[first], &[Class::Word], |b, args| {
            let ten = b.constant(Class::Word, 10);
            let done = b.compare(Relation::Equal, args[0], ten);
            b.exit_if(done, |b| b.break_(&[args[0]]));
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, args[0], one);
            b.continue_(&[next]);
        })[0]
    });
    assert_eq!(merged_branches(&p, 10), [3, 3]);
}

/// Whether nothing is left of `limit` less `index` is whether `index` is
/// no less than it: the second branch asks what the first did, the other
/// way round. Of `index` less `limit`, it asks something else.
#[test]
fn a_difference_of_nothing_asks_which_is_less() {
    for (index, limit) in [(3, 4), (4, 4), (5, 4)] {
        for swapped in [false, true] {
            let (mut p, main) = Program::new("main");
            p.define(main, |b, _| {
                let index = b.constant(Class::Word, index);
                let limit = b.constant(Class::Word, limit);
                let zero = b.constant(Class::Word, 0);
                let below = b.compare(Relation::Less, index, limit);
                let (from, less) = if swapped {
                    (index, limit)
                } else {
                    (limit, index)
                };
                let left = b.binary(Binary::Monus, from, less);
                let none = b.compare(Relation::Equal, left, zero);
                let choose = |b: &mut Builder, condition, yes, no| {
                    b.if_(
                        condition,
                        &[Class::Word],
                        |b| b.yield_(&[yes]),
                        |b| b.yield_(&[no]),
                    )[0]
                };
                let first = choose(b, below, index, zero);
                let second = choose(b, none, limit, first);
                let sum = b.binary(Binary::Add, first, second);
                b.ret(&[sum]);
            });
            validate(&p).unwrap();
            let expected = match (index < limit, swapped) {
                (true, false) => 6,
                (true, true) => 7,
                (false, _) if !swapped || index == limit => 4,
                _ => 0,
            };
            let merged = if swapped { 2 } else { 1 };
            assert_eq!(merged_branches(&p, expected), [merged; 2]);
        }
    }
}

/// Whether `number` is less than ten, asked again of what converting it to
/// `kept` bits leaves.
fn asked_again_of(number: u64, kept: u16) -> Program {
    applied(number, |b, number| {
        let ten = b.constant(Class::Word, 10);
        let number = b.convert(Class::fixed(12), number);
        let kept = b.convert(Class::fixed(kept), number);
        let [first, second] = [number, kept].map(|value| {
            let value = b.convert(Class::Word, value);
            let below = b.compare(Relation::Less, value, ten);
            b.if_(
                below,
                &[Class::Word],
                |b| {
                    let one = b.constant(Class::Word, 1);
                    b.yield_(&[one]);
                },
                |b| {
                    let two = b.constant(Class::Word, 2);
                    b.yield_(&[two]);
                },
            )[0]
        });
        let shifted = b.binary(Binary::Mul, first, ten);
        b.binary(Binary::Add, shifted, second)
    })
}

/// A conversion that may cut a number asks about another number.
#[test]
fn looks_through_a_conversion_that_keeps_the_number() {
    assert_eq!(merged_branches(&asked_again_of(259, 12), 22), [1; 2]);
    assert_eq!(merged_branches(&asked_again_of(259, 16), 22), [1; 2]);
    assert_eq!(merged_branches(&asked_again_of(259, 8), 21), [2; 2]);
    assert_eq!(merged_branches(&asked_again_of(3, 8), 11), [2; 2]);
}

/// A tag is read again for each branch on it.
#[test]
fn merges_branches_on_two_reads_of_one_tag() {
    let p = applied(6, |b, number| {
        let zero = b.constant(Class::Word, 0);
        let answers = [0, 1].map(|_| {
            let tag = b.convert(Class::fixed(1), number);
            let clear = b.compare(Relation::Equal, tag, zero);
            b.if_(
                clear,
                &[Class::Word],
                |b| {
                    let half = b.shift(Class::Word, super::Direction::Down, number, 1);
                    b.yield_(&[half]);
                },
                |b| b.yield_(&[zero]),
            )[0]
        });
        b.binary(Binary::Add, answers[0], answers[1])
    });
    assert_eq!(merged_branches(&p, 6), [1; 2]);
}

/// How many branches `p`'s entry holds outside any other branch.
fn outer_branches(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.walk(body)
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .count()
}

/// What the second branch of [`tag_tested_twice`] tests.
#[derive(Clone, Copy)]
enum Second {
    /// The low bit of `y` again, converted anew.
    SameBit,
    /// The low bit of `y`, the first branch testing the sum of both bits.
    BitOfSum,
    /// `y` itself, the first branch testing the sum of `x` and `y`.
    WordOfSum,
    /// The low bit of `y`, the first branch testing whether it is zero.
    BitIsZero,
    /// The low bit of `y`, the first branch testing whether it is one.
    BitIsOne,
}

/// A branch answering a number, then one answering nothing that stores 1
/// to memory where its test holds and `otherwise` where it does not;
/// `main` returns the number and what is stored.
fn tag_tested_twice(second: Second, x: u64, y: u64, otherwise: Option<u64>) -> Program {
    let (mut p, main) = Program::new("main");
    // Read from memory, so that no conversion of them is a constant.
    let numbers: Vec<u8> = [x, y].iter().flat_map(|n| n.to_le_bytes()).collect();
    let numbers = p.global(&numbers);
    let data = p.global(&[0; 8]);
    p.define(main, |b, _| {
        let at = b.address_of(data);
        let numbers = b.address_of(numbers);
        let x = b.load(Width::Word, numbers, Offset::Bytes(0));
        let y = b.load(Width::Word, numbers, Offset::Bytes(8));
        let tested = first_test(b, second, x, y);
        let ten = b.constant(Class::Word, 10);
        let twenty = b.constant(Class::Word, 20);
        let first = b.if_(
            tested,
            &[Class::Word],
            |b| b.yield_(&[ten]),
            |b| b.yield_(&[twenty]),
        );
        let again = match second {
            Second::SameBit | Second::BitOfSum | Second::BitIsZero | Second::BitIsOne => {
                b.convert(Class::fixed(1), y)
            }
            Second::WordOfSum => y,
        };
        b.if_(
            again,
            &[],
            |b| stored(b, at, 1),
            |b| match otherwise {
                Some(value) => stored(b, at, value),
                None => b.yield_(&[]),
            },
        );
        let stored = b.load(Width::Word, at, Offset::Bytes(0));
        let sum = b.binary(Binary::Add, first[0], stored);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

/// An arm storing `value` at `at`.
fn stored(b: &mut Builder, at: ValueId, value: u64) {
    let value = b.constant(Class::Word, value);
    b.store(Width::Word, at, Offset::Bytes(0), value);
    b.yield_(&[]);
}

/// What the first branch of [`tag_tested_twice`] tests.
fn first_test(b: &mut Builder, second: Second, x: ValueId, y: ValueId) -> ValueId {
    let bit = Class::fixed(1);
    let y_bit = b.convert(bit, y);
    match second {
        Second::SameBit => y_bit,
        Second::BitOfSum => {
            let x_bit = b.convert(bit, x);
            let x_bit = b.convert(Class::Word, x_bit);
            b.binary(Binary::Add, x_bit, y_bit)
        }
        Second::WordOfSum => b.binary(Binary::Add, x, y),
        Second::BitIsZero | Second::BitIsOne => {
            let compared = u64::from(matches!(second, Second::BitIsOne));
            let compared = b.constant(bit, compared);
            b.compare(Relation::Equal, y_bit, compared)
        }
    }
}

/// Each case's merged program, after checking it returns what the
/// program did.
fn merged_alike(second: Second, otherwise: Option<u64>) -> Vec<Program> {
    [(0, 0), (0, 1), (1, 0), (2, 3)]
        .into_iter()
        .map(|(x, y)| {
            let p = tag_tested_twice(second, x, y, otherwise);
            let merged = merge_ifs(&p, usize::MAX, 64);
            validate(&merged).unwrap();
            assert_eq!(returned(&merged, merged.entry()), returned(&p, p.entry()));
            merged
        })
        .collect()
}

/// A release after a sum tests the tag the sum tested, converted anew.
#[test]
fn merges_branch_answering_nothing_on_the_same_conversion() {
    for merged in merged_alike(Second::SameBit, None) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 1);
    }
}

/// Where a sum of tags is zero each tag is, so the second branch goes in
/// the first's first arm, still a branch.
#[test]
fn moves_branch_on_a_part_of_the_condition_into_its_first_arm() {
    for merged in merged_alike(Second::BitOfSum, None) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 2);
    }
}

/// Two words can sum to zero when neither is.
#[test]
fn keeps_branch_on_a_part_of_a_sum_that_can_wrap() {
    for merged in merged_alike(Second::WordOfSum, None) {
        assert_eq!(outer_branches(&merged), 2);
    }
}

/// The second arm would be written in both merged arms.
#[test]
fn keeps_branch_on_a_part_whose_second_arm_does_something() {
    for merged in merged_alike(Second::BitOfSum, Some(2)) {
        assert_eq!(outer_branches(&merged), 2);
    }
}

/// A division of a natural tests that its tag is zero, and the release
/// after it that the tag is one: the second branch's arms go the other
/// way round in the merged branch.
#[test]
fn merges_branch_on_the_opposite_of_the_condition() {
    for merged in merged_alike(Second::BitIsZero, Some(2)) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 1);
    }
}

/// A comparison with one is not the opposite of the bit compared.
#[test]
fn keeps_branch_on_a_comparison_with_another_number() {
    for merged in merged_alike(Second::BitIsOne, Some(2)) {
        assert_eq!(outer_branches(&merged), 2);
    }
}
