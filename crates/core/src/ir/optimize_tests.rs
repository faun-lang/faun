//! What the machine passes recognise, what they leave alone, and that a
//! program answers the same either way.
//!
//! Programs here are written straight into machine IR rather than read from
//! source, so each one says only the shape it is about. What lowering
//! actually writes is the frontend's business, and shown where it is read.

use num_bigint::BigUint;

use barb::Bounds;

use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, Returns, ValueId, evaluate, optimize, validate};

const BIT: Class = Class::fixed(1);

fn returns(p: &Program) -> BigUint {
    validate(p).expect("a sound program");
    returned(p, p.entry())[0].clone()
}

/// Optimized, having checked that it still answers what it answered.
fn settled(p: &Program) -> Program {
    let before = returns(p);
    let held = optimize(p);
    assert_eq!(returns(&held), before, "a pass changed what it answers");
    held
}

fn count(p: &Program, expected: impl Fn(&Op) -> bool) -> usize {
    let body = p.function(p.entry()).body().expect("a body");
    p.every(body).filter(|op| expected(op)).count()
}

/// The same, where what an instruction writes is held at decides.
fn count_at(p: &Program, expected: impl Fn(&Op, Class) -> bool) -> usize {
    let body = p.function(p.entry()).body().expect("a body");
    p.walk_within(body)
        .filter(|(op, results)| {
            results
                .first()
                .is_some_and(|&value| expected(op, p.class(value)))
        })
        .count()
}

const fn is_if(op: &Op) -> bool {
    matches!(*op, Op::If { .. })
}

/// The tag a comparison answers with, and a branch asking which tag it was:
/// what lowering writes when a match reads a comparison, and what the two
/// of them mean read together.
///
/// `tags` are what the comparison answers, true arm first.
fn tagged(tags: (u64, u64)) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = opaque(b, 3);
        let five = b.constant(Class::Word, 5);
        let test = b.compare(Relation::Less, three, five);
        let tag = b.if_(
            test,
            &[BIT],
            |b| {
                let held = b.constant(BIT, tags.0);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.constant(BIT, tags.1);
                b.yield_(&[held]);
            },
        )[0];
        let zero = b.constant(BIT, 0);
        let asks = b.compare(Relation::Equal, tag, zero);
        let answer = arms(b, asks);
        b.ret(&[answer]);
    });
    p
}

/// Two arms answering two numbers, so which one ran can be read off the
/// program's own result.
fn arms(b: &mut super::Builder, condition: ValueId) -> ValueId {
    b.if_(
        condition,
        &[Class::Word],
        |b| {
            let held = b.constant(Class::Word, 10);
            b.yield_(&[held]);
        },
        |b| {
            let held = b.constant(Class::Word, 20);
            b.yield_(&[held]);
        },
    )[0]
}

#[test]
fn a_branch_asking_which_tag_a_comparison_answered_becomes_the_comparison() {
    let held = settled(&tagged((1, 0)));
    assert_eq!(count(&held, is_if), 1, "one branch, not two");
    assert_eq!(
        count(&held, |op| matches!(
            *op,
            Op::Compare {
                relation: Relation::Equal,
                ..
            }
        )),
        0,
        "nothing left asking which tag it was"
    );
    // 3 < 5, so the comparison holds, so the arm the `True` tag chose runs.
    assert_eq!(returns(&held), BigUint::from(20u8));
}

/// The tags say which arm is which, and a type may name its constructors
/// the other way round. Reading the comparison instead of the tag has to
/// keep them straight, which is the whole of what it must not get wrong.
#[test]
fn which_arm_a_fused_branch_runs_follows_the_tags() {
    for (tags, answer) in [((1, 0), 20u8), ((0, 1), 10)] {
        let held = settled(&tagged(tags));
        assert_eq!(count(&held, is_if), 1);
        assert_eq!(returns(&held), BigUint::from(answer), "tags {tags:?}");
    }
}

/// Two arms answering the same number say nothing about which one ran, so
/// asking which it was is not asking about the comparison.
#[test]
fn a_tag_that_says_nothing_is_not_read_as_a_comparison() {
    let held = settled(&tagged((1, 1)));
    assert_eq!(count(&held, is_if), 2, "neither branch is the other");
}

/// A tag something else reads is still worked out. Reading the comparison
/// at the branch takes nothing away from whoever wanted the number.
#[test]
fn a_tag_read_elsewhere_survives_the_branch_that_no_longer_needs_it() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let three = opaque(b, 3);
        let five = b.constant(Class::Word, 5);
        let test = b.compare(Relation::Less, three, five);
        let tag = b.if_(
            test,
            &[BIT],
            |b| {
                let held = b.constant(BIT, 1);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.constant(BIT, 0);
                b.yield_(&[held]);
            },
        )[0];
        let zero = b.constant(BIT, 0);
        let asks = b.compare(Relation::Equal, tag, zero);
        let answer = arms(b, asks);
        let held = b.convert(Class::Word, tag);
        let total = b.binary(Binary::Add, answer, held);
        b.ret(&[total]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_if), 2, "the tag is still worked out");
    assert_eq!(returns(&held), BigUint::from(21u8), "20, and the tag");
}

#[test]
fn a_constant_is_written_at_the_width_it_is_read_at() {
    let wide = Class::fixed(9);
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let narrow = b.constant(Class::fixed(3), 5);
        let read = b.convert(wide, narrow);
        // Worked out, so the sum is not one known before it runs.
        let other = unknown(b, wide, 256);
        let total = b.binary(Binary::Add, read, other);
        let answer = b.convert(Class::Word, total);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    // Nothing widens it: what three bits can be, nine bits admit, so the
    // constant is read where it stands and stays as narrow as it is.
    assert_eq!(
        count_at(&held, |op, class| {
            matches!(*op, Op::Convert { .. }) && class == wide
        }),
        0,
        "nothing is widened to be read"
    );
    assert_eq!(
        count_at(&held, |op, class| {
            *op == Op::Constant { value: 5 } && class == Class::fixed(3)
        }),
        1
    );
    assert_eq!(returns(&held), BigUint::from(261u16));
}

/// Read narrower, a constant is the number that fits, which is what writing
/// it at that width already means.
#[test]
fn a_constant_read_narrower_is_the_number_that_fits() {
    let narrow = Class::fixed(3);
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let wide = b.constant(Class::fixed(9), 13);
        let read = b.convert(narrow, wide);
        let answer = b.convert(Class::Word, read);
        b.ret(&[answer]);
    });
    assert_eq!(
        returns(&settled(&p)),
        BigUint::from(5u8),
        "13 in three bits"
    );
}

#[test]
fn what_nothing_reads_goes_and_what_reads_it_keeps_it() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let kept = b.constant(Class::Word, 7);
        let dead = b.constant(Class::Word, 9);
        let also_dead = b.binary(Binary::Add, dead, dead);
        b.convert(Class::fixed(4), also_dead);
        b.ret(&[kept]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, |_| true), 1, "the one constant it returns");
    assert_eq!(returns(&held), BigUint::from(7u8));
}

/// An arm that does something runs for what it does. Nobody wanting its
/// answer is not nobody wanting it.
#[test]
fn a_branch_nothing_reads_stays_for_what_its_arms_do() {
    let (mut p, main) = Program::new("main");
    let note = p.external("note", &[Class::Word], Returns::Values(&[]));
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        // Asked of something worked out, so which arm runs is not known.
        let unknown_zero = opaque(b, 0);
        let test = b.compare(Relation::Less, unknown_zero, one);
        b.if_(
            test,
            &[],
            |b| {
                let held = b.constant(Class::Word, 4);
                b.call(note, &[held]);
                b.yield_(&[]);
            },
            |b| b.yield_(&[]),
        );
        b.ret(&[zero]);
    });
    validate(&p).expect("a sound program");
    let held = optimize(&p);
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_if), 1, "the branch stays");
    assert_eq!(count(&held, |op| matches!(*op, Op::Call { .. })), 1);
}

/// And one whose arms do nothing, and whose answer nothing reads, is gone
/// along with the comparison it asked.
#[test]
fn a_branch_that_does_nothing_and_answers_nobody_goes() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let test = b.compare(Relation::Less, zero, one);
        arms(b, test);
        b.ret(&[zero]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_if), 0);
    assert_eq!(count(&held, |op| matches!(*op, Op::Compare { .. })), 0);
    assert_eq!(count(&held, |_| true), 1, "the constant it returns");
}

/// Each stage alone leaves the other's shapes where they were, which is
/// what says the schedule is two stages rather than one.
#[test]
fn each_stage_alone_does_only_its_own_part() {
    let p = tagged((1, 0));
    let fused = super::simplify::simplify(&p);
    assert_eq!(count(&fused, is_if), 2, "the tag is written and unread");
    let swept = super::prune::prune(&p);
    assert_eq!(count(&swept, is_if), 2, "nothing recognised it");
    for held in [&fused, &swept] {
        validate(held).expect("a sound program");
        assert_eq!(returns(held), BigUint::from(20u8));
    }
}

/// A number reached by adding one four times is that number plus four.
///
/// One past another is a constructor where a program is written, and the
/// tier above has no addition to fold a run of them into. This one does.
#[test]
fn a_run_of_steps_past_a_value_is_one_step() {
    let held = settled(&stepped(WIDE, &[1, 1, 1, 1]));
    assert_eq!(count(&held, is_add), 1, "one step, not four");
    // The number it steps by can be nothing but four.
    assert_eq!(
        count_at(&held, |op, class| {
            *op == Op::Constant { value: 4 } && class == Class::Bounded(Bounds::at(4))
        }),
        1
    );
    assert_eq!(
        returns(&held),
        BigUint::from(7u8),
        "three, and four past it"
    );
}

/// A run whose total does not fit the width it is taken at is not a run
/// this can say anything about.
///
/// No valid program has one: where each step fits, so does their total. So
/// what this is about is an invalid program not being quietly turned into a
/// valid-looking one that answers something else.
#[test]
fn a_run_that_would_not_fit_its_width_is_left_alone() {
    let narrow = Class::fixed(3);
    // Three, and eight past it, which three bits do not hold.
    let held = optimize(&stepped(narrow, &[4, 4]));
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_add), 2, "eight would not fit three bits");
}

/// One taken at a wider width than the step before it asserts something the
/// narrower one did not, so the two are not one step.
#[test]
fn a_run_that_changes_width_is_two_runs() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let narrow = Class::fixed(3);
        let start = unknown(b, narrow, 1);
        let one = b.constant(narrow, 1);
        let held = b.binary_at(narrow, Binary::Add, start, one);
        let wide = b.convert(WIDE, held);
        let two = b.constant(WIDE, 2);
        let total = b.binary_at(WIDE, Binary::Add, wide, two);
        let answer = b.convert(Class::Word, total);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_add), 2);
    assert_eq!(returns(&held), BigUint::from(4u8));
}

/// A value part way along a run is still worked out for whoever reads it.
#[test]
fn a_step_something_reads_survives_the_run_it_is_part_of() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = unknown(b, WIDE, 0);
        let one = b.constant(WIDE, 1);
        let first = b.binary_at(WIDE, Binary::Add, start, one);
        let second = b.binary_at(WIDE, Binary::Add, first, one);
        // Both ends of the run are read, so both are written.
        let total = b.binary_at(WIDE, Binary::Add, first, second);
        let answer = b.convert(Class::Word, total);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_add), 3, "the run, and what reads into it");
    assert_eq!(returns(&held), BigUint::from(3u8), "one and two");
}

/// A step of something worked out is not a step of a known number. It is a
/// doubling, which is a shift, and the run it steps from stays a run.
#[test]
fn a_step_of_something_worked_out_is_left_alone() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = unknown(b, WIDE, 1);
        let one = b.constant(WIDE, 1);
        let held = b.binary_at(WIDE, Binary::Add, start, one);
        let doubled = b.binary_at(WIDE, Binary::Add, held, held);
        let answer = b.convert(Class::Word, doubled);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_add), 1, "the run it steps from");
    assert_eq!(count(&held, is_shift), 1, "the doubling");
    assert_eq!(returns(&held), BigUint::from(4u8));
}

/// A product or quotient by a power of two is the shift it is, and by
/// anything else is left where it stands.
#[test]
fn a_product_by_a_power_of_two_is_a_shift() {
    for (by, shifts, adds) in [(2u64, 1, 0), (8, 1, 0), (3, 0, 0), (1, 0, 0)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let start = unknown(b, WIDE, 1);
            let places = b.constant(WIDE, by);
            let held = b.binary_at(WIDE, Binary::Mul, start, places);
            let answer = b.convert(Class::Word, held);
            b.ret(&[answer]);
        });
        let held = settled(&p);
        assert_eq!(count(&held, is_shift), shifts, "a product by {by}");
        assert_eq!(count(&held, is_add), adds, "a product by {by}");
        assert_eq!(returns(&held), BigUint::from(by), "one times {by}");
    }
}

/// A quotient too, and the distance has to be one every target can take.
#[test]
fn a_quotient_by_a_power_of_two_is_a_shift() {
    // Nine bits wide, so eight places is a shift and nine is not: a machine
    // told to move a value further than it is wide answers something else.
    for (by, shifts) in [(2u64, 1), (256, 1), (512, 0), (6, 0)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let start = unknown(b, WIDE, 384);
            let places = b.constant(WIDE, by);
            let held = b.binary_at(WIDE, Binary::Div, start, places);
            let answer = b.convert(Class::Word, held);
            b.ret(&[answer]);
        });
        let held = settled(&p);
        assert_eq!(count(&held, is_shift), shifts, "a quotient by {by}");
        assert_eq!(returns(&held), BigUint::from(384 / by), "384 over {by}");
    }
}

const WIDE: Class = Class::fixed(9);

/// `value` as a word that a loop answers, going round once: what a loop
/// leaves with is worked out, so no pass knows it before the program runs.
fn opaque(b: &mut super::Builder, value: u64) -> ValueId {
    let held = b.constant(Class::Word, value);
    b.loop_(&[held], &[Class::Word], |b, state| b.break_(&[state[0]]))[0]
}

/// `value` at `class`, where no pass can see it: whichever arm a comparison
/// chose, each answering it. Arithmetic on it is arithmetic on something
/// worked out, which is what a pass recognising shapes of arithmetic reads.
fn unknown(b: &mut super::Builder, class: Class, value: u64) -> ValueId {
    let zero = opaque(b, 0);
    let one = b.constant(Class::Word, 1);
    let test = b.compare(Relation::Less, zero, one);
    b.if_(
        test,
        &[class],
        |b| {
            let held = b.constant(class, value);
            b.yield_(&[held]);
        },
        |b| {
            let held = b.constant(class, value);
            b.yield_(&[held]);
        },
    )[0]
}

/// Arithmetic on numbers known before the program runs is the number it
/// comes to, and an identity is what it was applied to.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one table of folds and one of identities, each checked against the reference"
)]
fn arithmetic_on_known_numbers_is_the_number_it_comes_to() {
    for (op, x, y) in [
        (Binary::Add, 300, 11),
        (Binary::Sub, 300, 11),
        (Binary::Monus, 11, 300),
        (Binary::Mul, 20, 25),
        (Binary::Div, 300, 0),
        (Binary::Mod, 300, 0),
        (Binary::Mod, 300, 7),
    ] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let left = b.constant(WIDE, x);
            let right = b.constant(WIDE, y);
            let held = b.binary_at(WIDE, op, left, right);
            let answer = b.convert(Class::Word, held);
            b.ret(&[answer]);
        });
        let held = settled(&p);
        assert_eq!(
            count(&held, |op| matches!(
                *op,
                Op::Binary { .. } | Op::Shift { .. }
            )),
            0,
            "{op:?} of {x} and {y}"
        );
    }
    for (op, known, left_known) in [
        (Binary::Add, 0, true),
        (Binary::Add, 0, false),
        (Binary::Sub, 0, false),
        (Binary::Mul, 1, true),
        (Binary::Div, 1, false),
    ] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let held = unknown(b, WIDE, 300);
            let known = b.constant(WIDE, known);
            let (left, right) = if left_known {
                (known, held)
            } else {
                (held, known)
            };
            let answer = b.binary_at(WIDE, op, left, right);
            let answer = b.convert(Class::Word, answer);
            b.ret(&[answer]);
        });
        let held = settled(&p);
        assert_eq!(
            count(&held, |op| matches!(*op, Op::Binary { .. })),
            0,
            "{op:?} by {known}"
        );
        assert_eq!(returns(&held), BigUint::from(300u16));
    }
}

/// A sum that would not fit the class it is claimed to fit is not folded
/// into a number that does: that would be a pass choosing a modulus.
#[test]
fn a_known_sum_too_wide_for_its_class_is_left_alone() {
    let narrow = Class::fixed(3);
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let left = b.constant(narrow, 6);
        let right = b.constant(narrow, 5);
        let held = b.binary_at(narrow, Binary::Add, left, right);
        let answer = b.convert(Class::Word, held);
        b.ret(&[answer]);
    });
    let held = optimize(&p);
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_add), 1);
}

const fn is_add(op: &Op) -> bool {
    matches!(
        *op,
        Op::Binary {
            op: Binary::Add,
            ..
        }
    )
}

const fn is_shift(op: &Op) -> bool {
    matches!(*op, Op::Shift { .. })
}

/// Three, then each of `by` added to it in turn, answered as a word.
fn stepped(class: Class, by: &[u64]) -> Program {
    let (mut p, main) = Program::new("main");
    let by = by.to_vec();
    p.define(main, |b, _| {
        let mut held = unknown(b, class, 3);
        for step in by {
            let step = b.constant(class, step);
            held = b.binary_at(class, Binary::Add, held, step);
        }
        let answer = b.convert(Class::Word, held);
        b.ret(&[answer]);
    });
    p
}

/// A remainder by a power of two is every bit below it, which is what
/// reading a value at that width already means.
#[test]
fn a_remainder_by_a_power_of_two_is_a_width() {
    for (by, bits) in [(256u64, 8), (4, 2), (1, 0)] {
        let held = settled(&remainder(by, 300));
        assert_eq!(
            count(&held, |op| matches!(
                *op,
                Op::Binary {
                    op: Binary::Mod,
                    ..
                }
            )),
            0,
            "by {by}"
        );
        assert_eq!(returns(&held), BigUint::from(300 % by), "by {by}");
        assert!(
            count_at(&held, |_, class| class == Class::fixed(bits)) > 0,
            "by {by}: read at {bits} bits"
        );
    }
}

/// By anything else it is a division, and stays one.
#[test]
fn a_remainder_by_anything_else_is_left_as_it_stands() {
    let held = settled(&remainder(10, 300));
    assert_eq!(
        count(&held, |op| matches!(
            *op,
            Op::Binary {
                op: Binary::Mod,
                ..
            }
        )),
        1
    );
    assert_eq!(returns(&held), BigUint::from(0u8), "300 mod 10");
}

/// A value masked by one less than a power of two is its bits below the
/// power, as its remainder by the power is: `x & 7` is `x % 8`, on either
/// side of the `&`.
#[test]
fn a_mask_of_the_low_bits_is_a_width() {
    for (mask, bits) in [(255u64, 8), (7, 3), (1, 1)] {
        for mask_first in [false, true] {
            let held = settled(&masked(mask, 300, mask_first));
            let ands = count(&held, |op| {
                matches!(
                    *op,
                    Op::Binary {
                        op: Binary::And,
                        ..
                    }
                )
            });
            assert_eq!(ands, 0, "& {mask}");
            assert_eq!(
                returns(&held),
                BigUint::from(0b1_0010_1100 & mask),
                "300 & {mask}"
            );
            assert!(
                count_at(&held, |_, class| class == Class::fixed(bits)) > 0,
                "& {mask}: read at {bits} bits"
            );
        }
    }
}

/// A mask with a gap in it keeps bits no width does, and stays a mask.
#[test]
fn a_mask_with_a_gap_is_left_as_it_stands() {
    let held = settled(&masked(5, 300, false));
    let ands = count(&held, |op| {
        matches!(
            *op,
            Op::Binary {
                op: Binary::And,
                ..
            }
        )
    });
    assert_eq!(ands, 1);
    assert_eq!(
        returns(&held),
        BigUint::from(0b1_0010_1100_u64 & 0b101),
        "300 & 5"
    );
}

/// A difference that stops at nought, asked whether it is nought, is asking
/// whether one number is no more than the other: one comparison, and no
/// subtraction left, answering what the two did.
#[test]
fn a_difference_asked_whether_it_is_nought_is_a_comparison() {
    for value in [100u64, 200, 201, 300] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let class = Class::fixed(9);
            let held = unknown(b, class, value);
            let bound = b.constant(class, 200);
            let rest = b.binary_at(class, Binary::Monus, held, bound);
            let zero = b.constant(class, 0);
            let at_most = b.compare(Relation::Equal, rest, zero);
            b.ret(&[at_most]);
        });
        let held = settled(&p);
        let monus = |op: &Op| {
            matches!(
                *op,
                Op::Binary {
                    op: Binary::Monus,
                    ..
                }
            )
        };
        assert_eq!(count(&held, monus), 0, "{value}");
        assert_eq!(
            returns(&held),
            BigUint::from(u8::from(value <= 200)),
            "{value}"
        );
    }
}

/// A value already narrow enough is read where it stands.
#[test]
fn a_conversion_that_takes_nothing_off_is_not_written() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let held = b.constant(Class::fixed(3), 5);
        let wider = b.convert(Class::fixed(9), held);
        let answer = b.convert(Class::Word, wider);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, |op| matches!(*op, Op::Convert { .. })), 0);
    assert_eq!(returns(&held), BigUint::from(5u8));
}

/// A sum, a difference and a product of two sixty-four-bit numbers, each
/// worked out as a natural and taken modulo 2^64 as a `U64`'s are, are
/// worked out at sixty-four bits, wrapping, with no natural left: the
/// product past the top, the sum past it, and the difference below nought.
#[test]
fn a_words_arithmetic_worked_out_as_a_natural_wraps_at_sixty_four_bits() {
    let (a, c) = (0xffff_ffff_ffff_fff1_u64, 0x0100_0000_01b3_u64);
    let cases = [
        (Binary::Mul, a, c, a.wrapping_mul(c)),
        (Binary::Add, a, c, a.wrapping_add(c)),
        (Binary::Sub, c, a, c.wrapping_sub(a)),
    ];
    for (op, left, right, expected) in cases {
        let held = settled(&exact_then_low(op, left, right));
        assert_eq!(
            count_at(&held, |_, class| class == Class::Natural),
            0,
            "{op:?}"
        );
        assert_eq!(
            count_at(&held, |held, class| class.wraps()
                && matches!(*held, Op::Binary { op: done, .. } if done == op)),
            1,
            "{op:?}"
        );
        assert_eq!(returns(&held), BigUint::from(expected), "{op:?}");
    }
}

/// `left op right` worked out as naturals and taken modulo 2^64, as a
/// `U64`'s arithmetic is written, answered as a word. A difference is
/// `(left + 2^64 - right) % 2^64`, so that it never stops at nought.
fn exact_then_low(op: Binary, left: u64, right: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let wide = Class::fixed(64);
        let left = unknown(b, wide, left);
        let right = unknown(b, wide, right);
        let left = b.convert(Class::Natural, left);
        let right = b.convert(Class::Natural, right);
        let modulus = b.natural(&(BigUint::from(1u8) << 64));
        let exact = if op == Binary::Sub {
            let lifted = b.binary(Binary::Add, left, modulus);
            b.binary(Binary::Monus, lifted, right)
        } else {
            b.binary(op, left, right)
        };
        let low = b.binary(Binary::Mod, exact, modulus);
        let answer = b.convert(wide, low);
        let answer = b.convert(Class::Word, answer);
        b.ret(&[answer]);
    });
    p
}

/// A natural taken modulo a power of two no more than 2^64, as a narrower
/// word's `of_nat` takes one, is its low bits: no remainder is left,
/// whether the power is a machine number converted to a natural or a
/// natural, the remainder is read as a machine number or as a natural, and
/// the natural is past sixty-four bits or below.
#[test]
fn a_natural_modulo_a_power_of_two_is_its_low_bits() {
    let values = [
        BigUint::from(0xfedc_ba98_7654_3210_u64),
        (BigUint::from(0xabcd_u16) << 64) + 0x0123_4567_89ab_cdef_u64,
    ];
    for bits in [8u16, 16, 32, 64] {
        for value in &values {
            for as_natural in [false, true] {
                let held = settled(&natural_remainder(bits, value, as_natural));
                let divides = count(&held, |op| {
                    matches!(
                        *op,
                        Op::Binary {
                            op: Binary::Mod,
                            ..
                        }
                    )
                });
                assert_eq!(
                    divides, 0,
                    "{value} mod 2^{bits}, as a natural: {as_natural}"
                );
                let expected = if as_natural {
                    BigUint::from(1u8)
                } else {
                    value % (BigUint::from(1u8) << bits)
                };
                assert_eq!(returns(&held), expected, "{value} mod 2^{bits}");
            }
        }
    }
}

/// `value % 2^bits` for a natural no pass can see, the power written as
/// lowering writes it, and the remainder read at as many bits and answered
/// as a word, or compared as a natural with what it should be.
fn natural_remainder(bits: u16, value: &BigUint, as_natural: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let test = b.compare(Relation::Less, zero, one);
        let held = b.if_(
            test,
            &[Class::Natural],
            |b| {
                let held = b.natural(value);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.natural(value);
                b.yield_(&[held]);
            },
        )[0];
        let modulus = if bits < 64 {
            let power = b.constant(Class::fixed(bits + 1), 1 << bits);
            b.convert(Class::Natural, power)
        } else {
            b.natural(&(BigUint::from(1u8) << bits))
        };
        let low = b.binary(Binary::Mod, held, modulus);
        if as_natural {
            let expected = b.natural(&(value % (BigUint::from(1u8) << bits)));
            let same = b.compare(Relation::Equal, low, expected);
            b.ret(&[same]);
            return;
        }
        let answer = b.convert(Class::fixed(bits), low);
        let answer = b.convert(Class::Word, answer);
        b.ret(&[answer]);
    });
    p
}

/// `value & mask`, or `mask & value`, answered as a word.
fn masked(mask: u64, value: u64, mask_first: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let class = Class::fixed(9);
        let held = unknown(b, class, value);
        let mask = b.constant(class, mask);
        let (left, right) = if mask_first {
            (mask, held)
        } else {
            (held, mask)
        };
        let answer = b.binary_at(class, Binary::And, left, right);
        let answer = b.convert(Class::Word, answer);
        b.ret(&[answer]);
    });
    p
}

/// `value % by`, answered as a word.
fn remainder(by: u64, value: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let class = Class::fixed(9);
        let held = unknown(b, class, value);
        let by = b.constant(class, by);
        let answer = b.binary_at(class, Binary::Mod, held, by);
        let answer = b.convert(Class::Word, answer);
        b.ret(&[answer]);
    });
    p
}

#[test]
fn projecting_a_temporary_wide_product_does_not_allocate_it() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        // An explicitly boxed pair of n-body records has fourteen leaves.
        // Forwarding does not depend on the source-level flattening budget.
        let shape = b.shape(&[Class::Word; 14]);
        let fields: Vec<_> = (0..14).map(|n| b.constant(Class::Word, n)).collect();
        let pair = b.cell(0, shape, &fields);
        let first = b.cell_field((Class::Word, shape), pair, 0);
        let last = b.cell_field((Class::Word, shape), pair, 13);
        let answer = b.binary(Binary::Add, first, last);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(returns(&held), BigUint::from(13u8));
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Cell { .. } | Op::CellField { .. }
        )),
        0
    );
}

#[test]
fn a_constructed_cells_tag_is_known() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[]);
        let cell = b.cell(7, shape, &[]);
        let tag = b.cell_tag(cell);
        b.ret(&[tag]);
    });
    let held = settled(&p);
    assert_eq!(returns(&held), BigUint::from(7u8));
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Cell { .. } | Op::CellTag { .. }
        )),
        0
    );
}

#[test]
fn forwarding_a_managed_field_keeps_its_value() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Natural]);
        let number = b.natural(&(BigUint::from(1u8) << 128usize));
        let cell = b.cell(0, shape, &[number]);
        let field = b.cell_field((Class::Natural, shape), cell, 0);
        let difference = b.binary(Binary::Monus, field, number);
        let answer = b.convert(Class::Word, difference);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Cell { .. } | Op::CellField { .. }
        )),
        0
    );
}

#[test]
fn forwarding_one_field_preserves_eager_calls_in_all_fields() {
    struct Recording(Vec<BigUint>);
    impl evaluate::Host for Recording {
        fn call(
            &mut self,
            _: &str,
            args: &[BigUint],
            _: &mut evaluate::Memory<'_>,
        ) -> Result<evaluate::HostResult, evaluate::Error> {
            self.0.extend_from_slice(args);
            Ok(evaluate::HostResult::Return(args.to_vec()))
        }
    }

    let (mut p, main) = Program::new("main");
    let record = p.external("record", &[Class::Word], Returns::Values(&[Class::Word]));
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word; 2]);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let first = b.call_one(record, &[one]);
        let second = b.call_one(record, &[two]);
        let cell = b.cell(0, shape, &[first, second]);
        let field = b.cell_field((Class::Word, shape), cell, 0);
        b.ret(&[field]);
    });
    let held = optimize(&p);
    assert_eq!(count(&held, |op| matches!(op, Op::Cell { .. })), 0);
    for program in [&p, &held] {
        validate(program).unwrap();
        let mut host = Recording(Vec::new());
        let result =
            evaluate::evaluate(program, main, &[], evaluate::Config::default(), &mut host).unwrap();
        assert_eq!(result.returned().unwrap(), &[BigUint::from(1u8)]);
        assert_eq!(host.0, [BigUint::from(1u8), BigUint::from(2u8)]);
    }
}

#[test]
fn a_projection_through_a_call_still_reads_the_returned_cell() {
    let (mut p, main) = Program::new("main");
    let identity = p.declare("identity", &[Class::Cell], &[Class::Cell]);
    p.define(identity, |b, args| b.ret(&[args[0]]));
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let number = b.constant(Class::Word, 42);
        let cell = b.cell(0, shape, &[number]);
        let returned = b.call_one(identity, &[cell]);
        let field = b.cell_field((Class::Word, shape), returned, 0);
        b.ret(&[field]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, |op| matches!(op, Op::Cell { .. })), 1);
    assert_eq!(count(&held, |op| matches!(op, Op::CellField { .. })), 1);
}

#[path = "simplify/prepend_tests.rs"]
mod prepend_tests;

/// A branch on a condition known before the program runs is the arm it
/// takes: a small natural written as a constant, held as twice itself, is
/// known not to name an object, so the test of its low bit and the arm
/// that would have given up an object's claim go, and the shift that
/// doubled it is the number it came to.
#[test]
fn a_branch_on_a_number_known_before_it_runs_is_the_arm_it_takes() {
    let (mut p, main) = Program::new("main");
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    let note = p.external("note", &[Class::Word], Returns::Values(&[]));
    p.define(main, |b, _| {
        let three = b.constant(Class::Bounded(Bounds::at(3)), 3);
        let doubled = b.shift(Class::Word, super::Direction::Up, three, 1);
        let handle = b.convert(Class::Address, doubled);
        let held = b.convert(Class::Word, handle);
        let named = b.convert(BIT, held);
        let answer = b.if_(
            named,
            &[Class::Word],
            |b| {
                b.call(note, &[held]);
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
            |b| b.yield_(&[held]),
        )[0];
        let two = b.constant(Class::Word, 2);
        let below = b.compare(Relation::Less, answer, two);
        let reported = arms(b, below);
        b.ret(&[reported]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_if), 0, "every branch is decided");
    assert_eq!(count(&held, |op| matches!(*op, Op::Call { .. })), 0);
    assert_eq!(count(&held, |op| matches!(*op, Op::Shift { .. })), 0);
    // Six is not below two, so the second arm answers.
    assert_eq!(returns(&held), BigUint::from(20u8));
}

/// A number worked out while the program runs, moved up one place at a
/// word, as a small natural is held: its lowest bit is nought, so a test of
/// it is decided, but not of the two lowest; and moved down again it is
/// what it was where it had a place to spare at the top, but not a word,
/// whose top bit the move up lost.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "three cases of one program, each checked for what it answers and what is left"
)]
fn a_number_moved_up_has_its_low_bits_clear_and_comes_back_down() {
    for (class, bits) in [(Class::fixed(8), 1), (Class::fixed(8), 2), (Class::Word, 1)] {
        let (mut p, main) = Program::new("main");
        p.bind_layout(super::Layout { word_bits: 64 })
            .expect("a layout the program allows");
        p.define(main, |b, _| {
            let word = opaque(b, 200);
            let number = if class == Class::Word {
                word
            } else {
                b.convert(class, word)
            };
            let doubled = b.shift(Class::Word, super::Direction::Up, number, 1);
            let handle = b.convert(Class::Address, doubled);
            let held = b.convert(Class::Word, handle);
            let low = b.convert(Class::fixed(bits), held);
            let back = b.shift(Class::Word, super::Direction::Down, held, 1);
            let answer = b.if_(
                low,
                &[Class::Word],
                |b| {
                    let zero = b.constant(Class::Word, 0);
                    b.yield_(&[zero]);
                },
                |b| b.yield_(&[back]),
            )[0];
            b.ret(&[answer]);
        });
        let held = settled(&p);
        assert_eq!(returns(&held), BigUint::from(200u8));
        let decided = bits == 1;
        assert_eq!(count(&held, is_if) == 0, decided, "{class:?} {bits}");
        let down = |op: &Op| {
            matches!(
                *op,
                Op::Shift {
                    direction: super::Direction::Down,
                    ..
                }
            )
        };
        assert_eq!(count(&held, down), usize::from(class == Class::Word));
    }
}

/// A byte read a known number past a sum is read from the sum at that
/// number: the header added to an index and a buffer's start is the load's
/// offset, so the address is one sum and the number no instruction.
#[test]
fn a_known_number_added_to_an_address_is_the_offset_it_is_read_at() {
    let (mut p, main) =
        Program::new_with_params("main", &[("start", Class::Word), ("index", Class::Word)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let header = b.constant(Class::Word, 56);
        let past = b.binary(Binary::Add, header, args[1]);
        let sum = b.binary(Binary::Add, args[0], past);
        let address = b.convert(Class::Address, sum);
        let byte = b.load(super::Width::Byte, address, super::Offset::Bytes(0));
        b.ret(&[byte]);
    });
    validate(&p).unwrap();
    let held = optimize(&p);
    validate(&held).unwrap();
    let body = held.function(held.entry()).body().unwrap();
    let offsets: Vec<_> = held
        .every(body)
        .filter_map(|op| match *op {
            Op::Load { offset, .. } => Some(offset),
            _ => None,
        })
        .collect();
    assert_eq!(offsets, [super::Offset::Bytes(56)]);
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Binary {
                op: Binary::Add,
                ..
            }
        )),
        1
    );
}

/// A word divided by eight, the eight held as exactly itself and read as a
/// word, is the word moved down three places, as legalization writes a
/// small natural's quotient.
#[test]
fn a_word_divided_by_a_held_power_of_two_is_moved_down() {
    let (mut p, main) = Program::new_with_params("main", &[("x", Class::Word)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let eight = b.constant(Class::Bounded(Bounds::at(8)), 8);
        let eight = b.convert(Class::Word, eight);
        let halved = b.shift(Class::Word, super::Direction::Down, args[0], 1);
        let quotient = b.binary_at(Class::Word, Binary::Div, halved, eight);
        b.ret(&[quotient]);
    });
    validate(&p).unwrap();
    let held = optimize(&p);
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Binary {
                op: Binary::Div,
                ..
            }
        )),
        0,
        "{held:?}"
    );
}

/// A word's every bit less `x` is `x` flipped, and that plus one is nought
/// less `x`: `!x + 1` is the negation `0 - x` is, worked out the same way.
#[test]
fn a_words_complement_plus_one_is_its_negation() {
    let word = Class::Bounded(Bounds {
        low: 0,
        high: Some(u64::MAX),
    });
    let (mut p, main) = Program::new_with_params("main", &[("x", word)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let ones = b.constant(word, u64::MAX);
        let flipped = b.binary_at(word, Binary::Monus, ones, args[0]);
        let one = b.constant(Class::Bounded(Bounds::at(1)), 1);
        let negated = b.binary_at(word, Binary::Add, flipped, one);
        let kept = b.binary_at(word, Binary::And, args[0], negated);
        b.ret(&[kept]);
    });
    validate(&p).unwrap();
    let held = optimize(&p);
    validate(&held).unwrap();
    let binaries = |expected: Binary| {
        count(
            &held,
            |op| matches!(*op, Op::Binary { op, .. } if op == expected),
        )
    };
    assert_eq!(
        [Binary::Monus, Binary::Sub, Binary::Add].map(binaries),
        [0, 1, 0],
        "{held:?}"
    );
}

/// Under `a < b`, asking `b < a` or `a == b` again is answered: the branch
/// asking it goes, and with it the arm it would not take.
#[test]
fn a_comparison_a_branch_above_it_answered_is_answered() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let (a, len) = (opaque(b, 3), opaque(b, 5));
        let within = b.compare(Relation::Less, a, len);
        let answer = b.if_(
            within,
            &[Class::Word],
            |b| {
                let past = b.compare(Relation::Less, len, a);
                let clamped = b.if_(
                    past,
                    &[Class::Word],
                    |b| b.yield_(&[len]),
                    |b| b.yield_(&[a]),
                )[0];
                let still = b.compare(Relation::Less, clamped, len);
                let same = b.compare(Relation::Equal, a, len);
                let first = arms(b, still);
                let second = arms(b, same);
                let total = b.binary(Binary::Add, first, second);
                b.yield_(&[total]);
            },
            |b| {
                let held = b.constant(Class::Word, 0);
                b.yield_(&[held]);
            },
        )[0];
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_if), 1, "only the outer branch is asked");
    assert_eq!(returns(&held), BigUint::from(30u8), "10 then 20");
}

/// A difference stopping at nought under a branch finding what it takes
/// off no more than what it takes it from never stopped there: it is a
/// plain difference.
#[test]
fn a_difference_a_branch_says_never_stops_is_a_plain_difference() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let n = opaque(b, 9);
        let two = b.constant(Class::Word, 2);
        let eight = b.constant(Class::Word, 8);
        let below = b.compare(Relation::Less, n, eight);
        let guarded = b.if_(
            below,
            &[Class::Word],
            |b| {
                let held = b.constant(Class::Word, 0);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.binary(Binary::Monus, n, two);
                b.yield_(&[held]);
            },
        )[0];
        b.ret(&[guarded]);
    });
    let held = settled(&p);
    let monus = |op: &Op| {
        matches!(
            *op,
            Op::Binary {
                op: Binary::Monus,
                ..
            }
        )
    };
    assert_eq!(count(&held, monus), 0, "the difference is plain");
    assert_eq!(returns(&held), BigUint::from(7u8));
}
