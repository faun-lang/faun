use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, merge_ifs::merge_ifs, validate};

/// How many branches `p`'s entry holds.
fn branches(p: &Program) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body)
        .filter(|op| matches!(op, Op::If { .. }))
        .count()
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
fn keeps_branches_apart_where_the_second_reads_what_is_between() {
    let p = branches_around_a_sum(true);
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 2);
    assert_eq!(returned(&merged, merged.entry()), [17u8.into()]);
}

/// What a call does must stay before the second branch.
#[test]
fn keeps_branches_apart_around_a_call() {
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
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 2);
    assert_eq!(returned(&merged, merged.entry()), [8u8.into()]);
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
fn keeps_branches_apart_where_the_second_reads_a_natural_converted_between() {
    let merged = merge_ifs(&branches_around_a_conversion(true), usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 2);
    assert_eq!(returned(&merged, merged.entry()), [11u8.into()]);
}

/// A word may be too large for a natural held in place, and making room
/// for it can stop the program.
#[test]
fn keeps_branches_apart_around_a_natural_that_may_be_allocated() {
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
    let merged = merge_ifs(&p, usize::MAX, 64);
    validate(&merged).unwrap();
    assert_eq!(branches(&merged), 2);
    assert_eq!(returned(&merged, merged.entry()), [7u8.into()]);
}
