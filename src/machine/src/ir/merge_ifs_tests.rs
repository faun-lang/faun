use super::test_support::returned;
use super::{
    Binary, Builder, Class, Offset, Op, Program, Relation, ValueId, Width, merge_ifs::merge_ifs,
    validate,
};

fn branches(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter(|op| matches!(op, Op::If { .. }))
        .count()
}

/// Merges the branches of `p` on a 64-bit and on a 16-bit machine. Checks that
/// both still return `expected`, and returns the number of branches left in the
/// program on each.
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

/// Builds a program that applies `define` to `argument` in a function of its
/// own, so that the argument isn't a constant there.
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

/// The second branch reads the result of the first, and the merged branch gives
/// the same result.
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

/// The target can carry two values out of a branch. Three branches with one
/// result each become two: the first two are merged and the third stays.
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

/// The merged branch doesn't return the first branch's result, because only the
/// arms of the second branch read it.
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

/// Builds two branches on the same condition with a sum between them. The
/// second branch reads the sum if `second_reads_between` is set.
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

/// Builds three branches on the same condition, with a sum after the first.
///
/// The third directly follows the second, but merging all three would move it
/// before the sum, which it reads if `third_reads_sum` is set.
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

/// The call is copied into each arm, before the code of the second branch. On a
/// small machine a second copy costs too much code.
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

/// Builds two branches on one condition with a natural converted between them.
/// The second branch reads that natural if `second_reads_natural` is set.
fn branches_around_a_conversion(second_reads_natural: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = b.constant(Class::Word, 3);
        let four = b.constant(Class::Word, 4);
        // If this were a conversion of `four`, converting it back would just
        // read `four`.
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

/// The word may need an allocated natural, and an allocation can stop the
/// program. The conversion therefore can't move before the first branch or
/// after the second, so it is copied into the arms.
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

/// Builds two branches on `three < four`. `between` writes code between them,
/// and the second branch reads its result.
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

/// The loop itself contains the third branch.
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

/// `limit - index`, stopping at zero, is zero exactly if `index` isn't less
/// than `limit`.
///
/// The second branch therefore tests the opposite of the first. `index - limit`
/// gives a different test, so those branches stay apart.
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

/// Tests whether `number` is less than ten, and then tests it again after
/// converting it to `kept` bits.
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

/// A conversion that can cut the number gives a different test.
#[test]
fn looks_through_a_conversion_that_keeps_the_number() {
    assert_eq!(merged_branches(&asked_again_of(259, 12), 22), [1; 2]);
    assert_eq!(merged_branches(&asked_again_of(259, 16), 22), [1; 2]);
    assert_eq!(merged_branches(&asked_again_of(259, 8), 21), [2; 2]);
    assert_eq!(merged_branches(&asked_again_of(3, 8), 11), [2; 2]);
}

/// Each branch reads the tag anew.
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

/// Counts the branches in the entry of `p` that aren't inside another branch.
fn outer_branches(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.walk(body)
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .count()
}

/// The tests of the two branches of [`tag_tested_twice`].
#[derive(Clone, Copy)]
enum Second {
    /// Both test the low bit of `y`, each with its own conversion.
    SameBit,
    /// The first tests the sum of the low bits of `x` and `y`, and the second
    /// tests the low bit of `y`.
    BitOfSum,
    /// The first tests `x + y`, and the second tests `y`.
    WordOfSum,
    /// The first tests whether the low bit of `y` is zero, and the second tests
    /// the bit itself.
    BitIsZero,
    /// The first tests whether the low bit of `y` is one, and the second tests
    /// the bit itself.
    BitIsOne,
}

/// Builds a branch with a number as its result, followed by a branch without
/// results. The second stores 1 if its test holds, and `otherwise` if it
/// doesn't. `main` returns the number and the stored value.
fn tag_tested_twice(second: Second, x: u64, y: u64, otherwise: Option<u64>) -> Program {
    let (mut p, main) = Program::new("main");
    // The numbers are read from memory, so that no conversion of them is a
    // constant.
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

fn stored(b: &mut Builder, at: ValueId, value: u64) {
    let value = b.constant(Class::Word, value);
    b.store(Width::Word, at, Offset::Bytes(0), value);
    b.yield_(&[]);
}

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

/// Merges the program for several values of `x` and `y`. Checks that each
/// returns the same as before, and returns the merged programs.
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

/// A release after an addition tests the same tag as the addition did, but
/// converts it again.
#[test]
fn merges_branch_answering_nothing_on_the_same_conversion() {
    for merged in merged_alike(Second::SameBit, None) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 1);
    }
}

/// If a sum of tags is zero, each tag is zero. The second branch can therefore
/// move into the arm where the sum isn't zero, and it is still a branch there.
#[test]
fn moves_branch_on_a_part_of_the_condition_into_its_first_arm() {
    for merged in merged_alike(Second::BitOfSum, None) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 2);
    }
}

/// The sum of two nonzero words can wrap to zero.
#[test]
fn keeps_branch_on_a_part_of_a_sum_that_can_wrap() {
    for merged in merged_alike(Second::WordOfSum, None) {
        assert_eq!(outer_branches(&merged), 2);
    }
}

/// The code of the second arm would be written in both arms of the merged
/// branch.
#[test]
fn keeps_branch_on_a_part_whose_second_arm_does_something() {
    for merged in merged_alike(Second::BitOfSum, Some(2)) {
        assert_eq!(outer_branches(&merged), 2);
    }
}

/// A division of a natural tests whether its tag is zero, and the release after
/// it tests whether the tag is one. Merging the branches swaps the arms of the
/// second.
#[test]
fn merges_branch_on_the_opposite_of_the_condition() {
    for merged in merged_alike(Second::BitIsZero, Some(2)) {
        assert_eq!(outer_branches(&merged), 1);
        assert_eq!(branches(&merged), 1);
    }
}

/// Comparing a bit with one gives the same answer as the bit, but the pass only
/// looks for a comparison with zero.
#[test]
fn keeps_branch_on_a_comparison_with_another_number() {
    for merged in merged_alike(Second::BitIsOne, Some(2)) {
        assert_eq!(outer_branches(&merged), 2);
    }
}
