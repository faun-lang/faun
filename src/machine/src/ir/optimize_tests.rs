//! Optimization tests compare evaluated results before and after a pass.

use num_bigint::BigUint;

use barb::Bounds;

use super::test_support::returned;
use super::{
    Binary, Class, Offset, Op, Program, Relation, Returns, ValueId, Width, WordWidth, evaluate,
    optimize, validate,
};
use crate::ir::test_support::{self, CELLS};

const BIT: Class = Class::fixed(1);

fn returns(p: &Program) -> BigUint {
    validate(p).expect("a sound program");
    returned(p, p.entry())[0].clone()
}

fn settled(p: &Program) -> Program {
    let mut p = p.clone();
    p.bind_word(WordWidth::new(64)).unwrap();
    let before = returns(&p);
    let held = optimize(&p, 64);
    assert_eq!(returns(&held), before, "a pass changed what it answers");
    held
}

/// `p` simplified for a word of 64 bits.
fn simplified(p: &Program) -> Program {
    let mut p = p.clone();
    p.bind_word(WordWidth::new(64)).unwrap();
    super::simplify::simplify(&p, super::Optimization::Lowered)
}

fn count(p: &Program, expected: impl Fn(&Op) -> bool) -> usize {
    let body = p.function(p.entry()).body().expect("a body");
    p.every(body).filter(|op| expected(op)).count()
}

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

fn tagged([then_tag, else_tag]: [u64; 2]) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let three = unknown(b, Class::Word, 3);
        let five = b.constant(Class::Word, 5);
        let test = b.compare(Relation::Less, three, five);
        let tag = b.if_(
            test,
            &[BIT],
            |b| {
                let held = b.constant(BIT, then_tag);
                b.yield_(&[held]);
            },
            |b| {
                let held = b.constant(BIT, else_tag);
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
fn branches_directly_on_comparison() {
    let held = settled(&tagged([1, 0]));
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
    assert_eq!(returns(&held), BigUint::from(20u8));
}

/// Branches on whether `make`'s tag is `expected`.
fn asking_tag(expected: u64, make: impl Fn(&mut super::Builder) -> ValueId) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let tag = make(b);
        let expected = b.constant(BIT, expected);
        let asks = b.compare(Relation::Equal, tag, expected);
        let answer = arms(b, asks);
        b.ret(&[answer]);
    });
    p
}

/// After legalization, `if (value & 1) == 1` branches on the bit. Before it,
/// passes look for the comparison. A tag that is loaded is always compared.
#[test]
fn branches_on_an_extracted_bit_without_comparing_it() {
    let compares = |p: &Program| count(p, |op| matches!(*op, Op::Compare { .. }));
    let legalized = super::Optimization::Legalized {
        constant_division_bits: 0,
        software_division: false,
    };
    for (expected, answer) in [(1, 10u8), (0, 20)] {
        let extracted = settled(&asking_tag(expected, |b| {
            let three = unknown(b, Class::Word, 3);
            b.convert(BIT, three)
        }));
        assert_eq!(compares(&extracted), 1);
        let held = super::prune::prune(super::simplify(&extracted, legalized));
        assert_eq!(compares(&held), 0, "{held:?}");
        assert_eq!(returns(&held), BigUint::from(answer));

        let loaded = settled(&asking_tag(expected, |b| unknown(b, BIT, 1)));
        let held = super::prune::prune(super::simplify(&loaded, legalized));
        assert_eq!(compares(&held), 1, "{held:?}");
        assert_eq!(returns(&held), BigUint::from(answer));
    }
}

/// Constructor order can differ from the order used by the comparison.
#[test]
fn preserves_tag_arm_order_when_fusing() {
    for (tags, answer) in [([1, 0], 20u8), ([0, 1], 10)] {
        let held = settled(&tagged(tags));
        assert_eq!(count(&held, is_if), 1);
        assert_eq!(returns(&held), BigUint::from(answer), "tags {tags:?}");
    }
}

#[test]
fn fuses_a_test_of_the_second_branch_result() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let three = unknown(b, Class::Word, 3);
        let five = b.constant(Class::Word, 5);
        let test = b.compare(Relation::Less, three, five);
        let zero = b.constant(BIT, 0);
        let one = b.constant(BIT, 1);
        let tags = b.if_(
            test,
            &[BIT, BIT],
            |b| b.yield_(&[zero, one]),
            |b| b.yield_(&[one, zero]),
        );
        let asks = b.compare(Relation::Equal, tags[1], zero);
        let answer = arms(b, asks);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_if), 1);
    assert_eq!(returns(&held), BigUint::from(20u8));
}

/// A tag both arms answer alike is that answer, so its test needs no branch,
/// and nor does the branch that chose it.
#[test]
fn answers_a_tag_both_arms_agree_on() {
    let held = settled(&tagged([1, 1]));
    assert_eq!(count(&held, is_if), 0);
    assert_eq!(returns(&held), BigUint::from(20u8));
}

/// A count of three, or zero where it equals `ruled`, then asked whether it
/// is zero: the arm that yields the count lies where the count was found
/// not to be `ruled`.
fn ruled_out(ruled: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let count = unknown(b, Class::Word, 3);
        let ruled = b.constant(Class::Word, ruled);
        let is_ruled = b.compare(Relation::Equal, count, ruled);
        let zero = b.constant(Class::Word, 0);
        let kept = b.if_(
            is_ruled,
            &[Class::Word],
            |b| b.yield_(&[zero]),
            |b| b.yield_(&[count]),
        )[0];
        let asks = b.compare(Relation::Equal, kept, zero);
        let answer = arms(b, asks);
        b.ret(&[answer]);
    });
    p
}

/// The arm yielding the count lies where it was found not to be zero, so
/// the later test is decided there: one branch, not two.
#[test]
fn answers_a_test_an_enclosing_branch_decided() {
    let held = settled(&ruled_out(0));
    assert_eq!(count(&held, is_if), 1, "one branch, not two");
    assert_eq!(returns(&held), BigUint::from(20u8));
    // Found not to be five, the count may still be zero.
    let held = settled(&ruled_out(5));
    assert_eq!(count(&held, is_if), 2, "the count is asked again");
    assert_eq!(returns(&held), BigUint::from(20u8));
}

fn answers(b: &mut super::Builder, number: u64) {
    let number = b.constant(Class::Word, number);
    b.yield_(&[number]);
}

/// `count` asked whether it is zero, then one, then two, each answering
/// `failed[at]` where it is, with work between each: where it is two, the
/// count and what was worked out between, and nothing else answers that.
fn counted_chain(count: u64, failed: [u64; 2]) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let count = unknown(b, Class::Word, count);
        let ask = |b: &mut super::Builder, number: u64| {
            let number = b.constant(Class::Word, number);
            b.compare(Relation::Equal, count, number)
        };
        let is_zero = ask(b, 0);
        let answer = b.if_(
            is_zero,
            &[Class::Word],
            |b| answers(b, failed[0]),
            |b| {
                let ten = b.constant(Class::Word, 10);
                let worked = b.binary(Binary::Add, count, ten);
                let is_one = ask(b, 1);
                let answer = b.if_(
                    is_one,
                    &[Class::Word],
                    |b| answers(b, failed[1]),
                    |b| {
                        let is_two = ask(b, 2);
                        let answer = b.if_(
                            is_two,
                            &[Class::Word],
                            |b| b.yield_(&[worked]),
                            |b| answers(b, failed[0]),
                        );
                        b.yield_(&answer);
                    },
                )[0];
                b.yield_(&[answer]);
            },
        )[0];
        b.ret(&[answer]);
    });
    p
}

/// Every test but the last fails the count alike, so the count passes just
/// where it is two: one test of two, with the work between written there.
#[test]
fn asks_a_chain_of_counts_as_its_last() {
    let equal = |op: &Op| {
        matches!(
            *op,
            Op::Compare {
                relation: Relation::Equal,
                ..
            }
        )
    };
    for (asked, answer) in [(2, 12u8), (1, 7), (0, 7), (3, 7)] {
        let held = settled(&counted_chain(asked, [7, 7]));
        assert_eq!(count(&held, is_if), 1, "one branch for {asked}");
        assert_eq!(count(&held, equal), 1, "one test for {asked}");
        assert_eq!(returns(&held), BigUint::from(answer));
    }
    // Where the tests fail it with different answers, each is still asked.
    let held = settled(&counted_chain(1, [7, 8]));
    assert_eq!(count(&held, is_if), 3);
    assert_eq!(returns(&held), BigUint::from(8u8));
}

/// How a loop asks two questions of its count before it goes on.
#[derive(Clone, Copy)]
enum Questions {
    /// It goes on where both hold.
    Both,
    /// It goes on where either holds.
    Either,
}

/// A count from 0 that goes on while the `questions` hold of its being below
/// 9 and below `most`, which one branch asks and another tests the answer of.
fn counted_while(questions: Questions, most: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let most = unknown(b, Class::Word, most);
        let first = b.loop_(&[zero], &[Class::Word], |b, state| {
            let nine = b.constant(Class::Word, 9);
            let below = b.compare(Relation::Less, state[0], nine);
            let ask = |b: &mut super::Builder| {
                let below = b.compare(Relation::Less, state[0], most);
                arms_answering(b, below, [1, 0]);
            };
            let answer = |number| {
                move |b: &mut super::Builder| {
                    let held = b.constant(BIT, number);
                    b.yield_(&[held]);
                }
            };
            let goes_on = match questions {
                Questions::Both => b.if_(below, &[BIT], ask, answer(0)),
                Questions::Either => b.if_(below, &[BIT], answer(1), ask),
            }[0];
            go_on_where(b, goes_on, state[0]);
        });
        b.ret(&first);
    });
    validate(&p).unwrap();
    p
}

/// End a round by counting on from `count` where the tag `goes_on` is 1, and
/// by leaving with `count` where it is 0.
fn go_on_where(b: &mut super::Builder, goes_on: ValueId, count: ValueId) {
    let zero = b.constant(BIT, 0);
    let ended = b.compare(Relation::Equal, goes_on, zero);
    let found = b.if_(
        ended,
        &[Class::Word],
        |b| b.yield_(&[count]),
        |b| {
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, count, one);
            b.continue_(&[next]);
        },
    );
    b.break_(&found);
}

/// End an arm with a branch on `condition` that answers `answers`.
fn arms_answering(b: &mut super::Builder, condition: ValueId, answers: [u64; 2]) {
    let [then, otherwise] = answers;
    let answer = b.if_(
        condition,
        &[BIT],
        |b| {
            let held = b.constant(BIT, then);
            b.yield_(&[held]);
        },
        |b| {
            let held = b.constant(BIT, otherwise);
            b.yield_(&[held]);
        },
    );
    b.yield_(&answer);
}

#[test]
fn leaves_a_loop_where_the_first_of_several_tests_fails() {
    for most in [4, 20] {
        let p = counted_while(Questions::Both, most);
        let threaded = super::thread::thread(&p).expect("a branch each arm decides");
        validate(&threaded).unwrap();
        assert_eq!(count(&threaded, is_if), 2, "a branch for each question");
        assert_eq!(returns(&threaded), BigUint::from(most.min(9)));
    }
}

/// A branch that one of its own arms reads the tag of, in a branch of its
/// own. The tag is read again below them where `read_after`.
fn tag_read_in_its_arm(read_after: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let three = unknown(b, Class::Word, 3);
        let five = b.constant(Class::Word, 5);
        let test = b.compare(Relation::Less, three, five);
        let answer = |number| {
            move |b: &mut super::Builder| {
                let held = b.constant(BIT, number);
                b.yield_(&[held]);
            }
        };
        let tag = b.if_(test, &[BIT], answer(1), answer(0))[0];
        let read = |b: &mut super::Builder| {
            let held = b.convert(Class::Word, tag);
            b.yield_(&[held]);
        };
        let first = |b: &mut super::Builder| {
            let two = b.constant(Class::Word, 2);
            let small = b.compare(Relation::Less, three, two);
            let read = b.if_(small, &[Class::Word], |b| b.yield_(&[three]), read);
            b.yield_(&read);
        };
        let answer = b.if_(tag, &[Class::Word], first, |b| b.yield_(&[five]))[0];
        let after = if read_after {
            b.convert(Class::Word, tag)
        } else {
            five
        };
        let total = b.binary(Binary::Add, answer, after);
        b.ret(&[total]);
    });
    validate(&p).unwrap();
    p
}

/// An arm may read the tag it is reached by, however deep in what it writes,
/// as the tag is known there. Any other reader still needs the tag.
#[test]
fn threads_past_a_tag_its_own_arms_read() {
    let threaded = super::thread::thread(&tag_read_in_its_arm(false)).expect("only arms read it");
    assert_eq!(returns(&threaded), BigUint::from(6u8));
    let kept = tag_read_in_its_arm(true);
    assert!(super::thread::thread(&kept).is_none());
    assert_eq!(returns(&kept), BigUint::from(2u8));
}

/// Both ends of a range are one test, and two branches that leave are not
/// joined into it again.
#[test]
fn asks_a_loop_once_whether_its_count_is_in_a_range() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let start = unknown(b, Class::Word, 3);
        let first = b.loop_(&[start], &[Class::Word], |b, state| {
            let two = b.constant(Class::Word, 2);
            let below = b.compare(Relation::Less, state[0], two);
            let within = b.if_(
                below,
                &[BIT],
                |b| {
                    let out = b.constant(BIT, 0);
                    b.yield_(&[out]);
                },
                |b| {
                    let nine = b.constant(Class::Word, 9);
                    let above = b.compare(Relation::Less, nine, state[0]);
                    arms_answering(b, above, [0, 1]);
                },
            )[0];
            go_on_where(b, within, state[0]);
        });
        b.ret(&first);
    });
    validate(&p).unwrap();
    assert!(super::thread::thread(&p).is_none());
    assert_eq!(returns(&settled(&p)), BigUint::from(10u8));
}

/// The round that goes on would be written for each question that holds.
#[test]
fn keeps_what_is_asked_where_two_answers_go_on() {
    let p = counted_while(Questions::Either, 4);
    assert!(super::thread::thread(&p).is_none());
    assert_eq!(returns(&settled(&p)), BigUint::from(9u8));
}

/// Another user of the tag still needs it after the branch rewrite.
#[test]
fn keeps_comparison_tag_with_other_uses() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let three = unknown(b, Class::Word, 3);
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
    assert_eq!(
        count(&held, is_if),
        1,
        "each arm of the first branch takes one of the second"
    );
    assert_eq!(returns(&held), BigUint::from(21u8), "20, and the tag");
}

#[test]
fn emits_constant_at_read_width() {
    let wide = Class::fixed(9);
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let narrow = b.constant(Class::fixed(3), 5);
        let read = b.convert(wide, narrow);
        let other = unknown(b, wide, 256);
        let total = b.binary(Binary::Add, read, other);
        let answer = b.convert(Class::Word, total);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(
        count_at(&held, |op, class| {
            matches!(*op, Op::Convert { .. }) && class == wide
        }),
        0,
        "nothing is widened to be read"
    );
    assert_eq!(
        count_at(&held, |op, class| {
            *op == Op::Constant { value: 5 } && class == wide
        }),
        1
    );
    assert_eq!(returns(&held), BigUint::from(261u16));
}

#[test]
fn folds_constant_narrowing() {
    let narrow = Class::fixed(3);
    let (mut p, main) = test_support::program("main");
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
fn removes_only_unused_values() {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn preserves_effectful_branch_without_results() {
    let (mut p, main) = test_support::program("main");
    let note = p.external("note", &[Class::Word], Returns::Values(&[]));
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let unknown_zero = unknown(b, Class::Word, 0);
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
    let held = optimize(&p, 64);
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_if), 1, "the branch stays");
    assert_eq!(count(&held, |op| matches!(*op, Op::Call { .. })), 1);
}

#[test]
fn removes_unused_pure_branch() {
    let (mut p, main) = test_support::program("main");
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

/// A branch choosing a number, each arm handing on beside it `list`, or
/// `other` in one arm where `changed`.
fn handing_on(changed: bool) -> Program {
    let list = Class::Buffer(test_support::BUFFERS);
    let params = [("list", list), ("other", list), ("test", Class::Word)];
    let (mut p, main) = test_support::program_with_params("main", &params);
    p.define(main, |b, args| {
        let shape = b.shape(&[Class::Word]);
        let [zero, one] = [0, 1].map(|value| b.constant(Class::Word, value));
        let chosen = b.if_(
            args[2],
            &[list, Class::Word],
            |b| b.yield_(&[args[0], zero]),
            |b| b.yield_(&[if changed { args[1] } else { args[0] }, one]),
        );
        let at = super::BufferPosition::new(chosen[0], zero);
        let first = b.buffer_field(Class::Word, shape, at, 0);
        let sum = b.binary(Binary::Add, first, chosen[1]);
        b.ret(&[sum]);
    });
    validate(&p).expect("a sound program");
    p
}

/// What both arms of a branch hand on as it came is read from before the
/// branch, a list as a number is; what an arm changes still crosses it.
#[test]
fn reads_what_both_arms_hand_on_from_before_the_branch() {
    for (changed, crossing) in [(false, 1), (true, 2)] {
        let pruned = super::prune::prune(handing_on(changed));
        validate(&pruned).expect("a sound program");
        let body = pruned.function(pruned.entry()).body().expect("a body");
        let results = pruned
            .walk_within(body)
            .find_map(|(op, results)| is_if(op).then_some(results.len()));
        assert_eq!(results, Some(crossing));
    }
}

/// A target asks every value a program holds for its class, so one whose
/// writer went must go as well.
#[test]
fn a_pruned_program_holds_only_what_it_still_writes() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let test = b.constant(Class::Word, 1);
        b.if_(
            test,
            &[Class::Natural],
            |b| {
                let one = b.constant(Class::Natural, 1);
                b.yield_(&[one]);
            },
            |b| {
                let two = b.constant(Class::Natural, 2);
                b.yield_(&[two]);
            },
        );
        let answer = b.constant(Class::Word, 7);
        b.ret(&[answer]);
    });
    validate(&p).expect("a sound program");
    assert!(p.values_count() > 1);
    let mut pruned = super::prune::prune(p);
    super::drop_unwritten(&mut pruned);
    validate(&pruned).expect("a sound program");
    assert_eq!(pruned.values_count(), 1);
    assert_eq!(returns(&pruned), BigUint::from(7u8));
}

/// A call to a loop that only returns is what it was passed, whether the
/// function has lost the results nothing reads by then or not: `kept` comes
/// before its caller and `late` after.
#[test]
fn a_call_that_returns_its_arguments_is_those_read() {
    let words = [Class::Word; 3];
    let (mut p, main) = Program::new("main");
    let kept = p.declare("kept", &words, &words);
    let caller = p.declare("caller", &words, &[Class::Word]);
    let late = p.declare("late", &words, &words);
    for function in [kept, late] {
        p.define(function, |b, args| {
            b.loop_(args, &[], |b, state| b.leave(super::Exit::Return, state));
        });
        p.functions[function].contract.effects = super::Effects::Inert;
    }
    p.define(caller, |b, args| {
        let mut sum = b.constant(Class::Word, 0);
        for function in [kept, late] {
            let results = b.call(function, args);
            for &result in &results[1..] {
                let ten = b.constant(Class::Word, 10);
                let tens = b.binary(Binary::Mul, sum, ten);
                sum = b.binary(Binary::Add, tens, result);
            }
        }
        b.ret(&[sum]);
    });
    p.define(main, |b, _| {
        let args = [1, 2, 3].map(|value| b.constant(Class::Word, value));
        let answer = b.call_one(caller, &args);
        b.ret(&[answer]);
    });
    let pruned = super::prune::prune(p);
    validate(&pruned).expect("a sound program");
    assert_eq!(count(&pruned, |op| matches!(op, Op::Call { .. })), 1);
    assert_eq!(returns(&pruned), BigUint::from(2323u16));
}

#[test]
fn constant_subscripts_select_numeric_fields_in_packed_rows() {
    use super::{Known, KnownLeaves};
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word, Class::Word]);
        let table = b.known(
            Known {
                tag: None,
                shape,
                count: 2,
                leaves: KnownLeaves::numbers(&[11, 22, 33, 0x1234]),
            },
            test_support::BUFFERS,
        );
        let one = b.constant(Class::Word, 1);
        let value = b.buffer_field(Class::Word, shape, [table, one].into(), 1);
        b.ret(&[value]);
    });
    let folded = super::prune::prune(simplified(&p));
    assert_eq!(count(&folded, |op| matches!(op, Op::BufferField { .. })), 0);
    assert_eq!(returns(&folded), BigUint::from(0x1234u16));
}

#[test]
fn runs_optimization_stages_independently() {
    let p = tagged([1, 0]);
    let fused = simplified(&p);
    assert_eq!(count(&fused, is_if), 2, "the tag is written and unread");
    let swept = super::prune::prune(p);
    assert_eq!(count(&swept, is_if), 2, "nothing recognised it");
    for held in [&fused, &swept] {
        validate(held).expect("a sound program");
        assert_eq!(returns(held), BigUint::from(20u8));
    }
}

/// Pruning leaves gaps between the numbers of the results it keeps.
#[test]
fn finds_a_result_by_its_place_after_pruning() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let zero = unknown(b, Class::Word, 0);
        let condition = b.compare(Relation::Equal, zero, one);
        let arm = |values: [u64; 3]| {
            move |b: &mut super::Builder| {
                let values = values.map(|value| b.constant(Class::Word, value));
                b.yield_(&values);
            }
        };
        let results = b.if_(condition, &[Class::Word; 3], arm([1, 2, 3]), arm([4, 5, 6]));
        let sum = b.binary(Binary::Add, results[0], results[2]);
        b.ret(&[sum]);
    });
    let pruned = super::prune::prune(p);
    let definitions = pruned.definitions();
    let body = pruned.function(main).body().expect("a body");
    let (_, results) = pruned
        .walk_within(body)
        .find(|(op, results)| is_if(op) && results.len() == 2)
        .expect("the branch keeps two results");
    let places: Vec<_> = (results.iter())
        .map(|&value| definitions.result(value).expect("written").1)
        .collect();
    assert_eq!(places, [0, 1]);
}

#[test]
fn combines_consecutive_constant_offsets() {
    let held = settled(&stepped(WIDE, &[1, 1, 1, 1]));
    assert_eq!(count(&held, is_add), 1, "one step, not four");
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

#[test]
fn skips_out_of_range_offset_combination() {
    let narrow = Class::fixed(3);
    let held = optimize(&stepped(narrow, &[4, 4]), 64);
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_add), 2, "eight would not fit three bits");
}

/// A 16-bit word wraps one past 65535, so the two steps are not one of
/// 65536, which no word of that width holds.
#[test]
fn skips_offset_combination_past_the_word() {
    let mut p = stepped(Class::Word, &[1, 65535]);
    p.bind_layout(super::Layout { word_bits: 16 })
        .expect("a layout the program allows");
    let held = optimize(&p, 16);
    validate(&held).expect("a sound program");
    assert_eq!(count(&held, is_add), 2, "65536 would not fit the word");
}

#[test]
fn combines_offsets_only_at_same_width() {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn keeps_shared_intermediate_offset() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let start = unknown(b, WIDE, 0);
        let one = b.constant(WIDE, 1);
        let first = b.binary_at(WIDE, Binary::Add, start, one);
        let second = b.binary_at(WIDE, Binary::Add, first, one);
        let total = b.binary_at(WIDE, Binary::Add, first, second);
        let answer = b.convert(Class::Word, total);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, is_add), 3, "the run, and what reads into it");
    assert_eq!(returns(&held), BigUint::from(3u8), "one and two");
}

#[test]
fn leaves_dynamic_offsets_unchanged() {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn shifts_for_power_of_two_product() {
    for (by, shifts, adds) in [(2u64, 1, 0), (8, 1, 0), (3, 0, 0), (1, 0, 0)] {
        let (mut p, main) = test_support::program("main");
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

/// The shift count must fit even the narrowest target.
#[test]
fn shifts_for_power_of_two_quotient() {
    // An eight-place shift fits a nine-bit result, while nine places does not.
    for (by, shifts) in [(2u64, 1), (256, 1), (512, 0), (6, 0)] {
        let (mut p, main) = test_support::program("main");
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

/// How many products are left of `value * (1 << count)` wrapped at 64 bits,
/// with the count read at `counted`, checked against the wrapped product.
fn wrapped_power_products(counted: Class, value: u64, count: u64) -> usize {
    let wide = Class::fixed(64);
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let value = unknown(b, wide, value);
        let count = unknown(b, counted, count);
        let one = b.constant(wide, 1);
        let power = b.binary_at(wide, Binary::ShiftUp, one, count);
        let product = b.binary_at(wide, Binary::Mul, value, power);
        let answer = b.convert(Class::Word, product);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    let wrapped = value.wrapping_mul(1 << count);
    assert_eq!(returns(&held), BigUint::from(wrapped));
    count_op(&held, Binary::Mul)
}

fn count_op(p: &Program, expected: Binary) -> usize {
    count(
        p,
        |op| matches!(*op, Op::Binary { op, .. } if op == expected),
    )
}

/// A wrapping product by a power of two below the width drops the bits a
/// shift by its exponent drops.
#[test]
fn shifts_for_wrapping_product_by_power_below_width() {
    for (value, count) in [(3, 5), (u64::MAX - 5, 63), (0x8000_0000_0000_0001, 1)] {
        assert_eq!(wrapped_power_products(Class::fixed(6), value, count), 0);
    }
}

/// By a power that may be the width or more the product is zero, where an
/// instruction moves by the count modulo the width.
#[test]
fn keeps_wrapping_product_by_power_that_may_reach_width() {
    assert_eq!(wrapped_power_products(Class::fixed(7), u64::MAX - 5, 3), 1);
}

/// How many float products and quotients are left of `dividend / by`, with
/// `by` a constant where `known`, checked against the host's quotient.
fn float_quotient(
    format: barb::float::Format,
    [dividend, by]: [u64; 2],
    known: bool,
) -> [usize; 2] {
    use barb::float::{Float, Operation};
    let class = Class::fixed(format.bits());
    let divide = Float {
        operation: Operation::Div,
        format,
    };
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let dividend = unknown(b, class, dividend);
        let by = if known {
            b.constant(Class::Bounded(Bounds::at(by)), by)
        } else {
            unknown(b, class, by)
        };
        let quotient = b.float(divide, &[dividend, by]);
        let answer = b.convert(Class::Word, quotient);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    assert_eq!(
        returns(&held),
        BigUint::from(divide.calculate(&[dividend, by]))
    );
    [Operation::Mul, Operation::Div].map(|expected| {
        count(
            &held,
            |op| matches!(op, Op::Float { float, .. } if float.operation == expected),
        )
    })
}

/// A float quotient by a constant is a product only where the constant's
/// reciprocal is exact: by a power of two that has a normal one.
#[test]
fn multiplies_for_float_quotient_by_exact_reciprocal() {
    use barb::float::Format::{Binary32, Binary64};
    let wide = f64::to_bits;
    let narrow = |value: f32| u64::from(value.to_bits());
    for (format, operands, products) in [
        (Binary64, [3.0, 8.0].map(wide), 1),
        (Binary64, [0.1, -0.25].map(wide), 1),
        (Binary64, [4.5, 0.25].map(wide), 1),
        (Binary64, [f64::from_bits(1), 2f64.powi(53)].map(wide), 1),
        (Binary64, [3.0, 10.0].map(wide), 0),
        (Binary64, [3.0, 0.0].map(wide), 0),
        (Binary64, [3.0, 2f64.powi(1023)].map(wide), 0),
        (Binary64, [3.0, f64::from_bits(1)].map(wide), 0),
        (Binary32, [3.0, 16.0].map(narrow), 1),
        (Binary32, [4.5, 0.5].map(narrow), 1),
        (Binary32, [3.0, 3.0].map(narrow), 0),
        (Binary32, [3.0, 2f32.powi(127)].map(narrow), 0),
    ] {
        assert_eq!(
            float_quotient(format, operands, true),
            [products, 1 - products],
            "{operands:x?} as {format}"
        );
    }
}

/// A float quotient by a power of two nothing knows stays a quotient.
#[test]
fn keeps_float_quotient_by_unknown_divisor() {
    let operands = [3.0f64, 8.0].map(f64::to_bits);
    assert_eq!(
        float_quotient(barb::float::Format::Binary64, operands, false),
        [0, 1]
    );
}

/// A quotient or remainder by a power of two may be zero however narrow
/// the dividend is: one over two is.
#[test]
fn shifted_quotient_of_one_reaches_zero() {
    for (op, places, expected) in [
        (Binary::Div, 0, 1u8),
        (Binary::Div, 1, 0),
        (Binary::Mod, 0, 0),
        (Binary::Mod, 1, 1),
    ] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let one = b.constant(Class::Bounded(Bounds::at(1)), 1);
            let one = b.convert(Class::Natural, one);
            let places = unknown(b, Class::fixed(8), places);
            let power = b.binary_at(Class::Natural, Binary::ShiftUp, one, places);
            let held = b.binary_at(Class::Natural, op, one, power);
            let answer = b.convert(Class::Word, held);
            b.ret(&[answer]);
        });
        let held = settled(&p);
        let down = |op: &Op| {
            matches!(
                *op,
                Op::Binary {
                    op: Binary::ShiftDown,
                    ..
                }
            )
        };
        assert_eq!(count(&held, down), 1, "{op:?} by 1 << {places}");
        assert_eq!(
            returns(&held),
            BigUint::from(expected),
            "{op:?} by 1 << {places}"
        );
    }
}

const WIDE: Class = Class::fixed(9);

/// A match of a read, as `if read is Ok(Data([a, b])) then ...` writes it:
/// a first branch answering two tags and a count, the count a constant in
/// the arms but the one that goes on, and a second asking each tag, then
/// the count, with work where it passes. Where `known_second` is false, the
/// arm with no count answers its second tag as a value, not a constant.
fn read_match(known_second: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let count = unknown(b, Class::Word, 2);
        let second = second_tag(b, known_second);
        let [failed, low] = [1, 9].map(|limit| {
            let limit = b.constant(Class::Word, limit);
            b.compare(Relation::Less, count, limit)
        });
        let [first_tag, second_tag, counted] = b.if_(
            low,
            &[BIT, BIT, Class::Word],
            |b| {
                let answered = b.if_(
                    failed,
                    &[BIT, BIT, Class::Word],
                    |b| {
                        let tag = b.constant(BIT, 0);
                        yields_tags(b, [tag, second], None);
                    },
                    |b| {
                        let tag = b.constant(BIT, 0);
                        yields_tags(b, [tag, tag], Some(count));
                    },
                );
                b.yield_(&answered);
            },
            |b| {
                let tag = b.constant(BIT, 1);
                yields_tags(b, [tag, tag], None);
            },
        )[..] else {
            unreachable!("three results")
        };
        let answer = asked_read(b, [first_tag, second_tag], counted);
        b.ret(&[answer]);
    });
    p
}

/// One, as a constant or as a value.
fn second_tag(b: &mut super::Builder, known: bool) -> ValueId {
    if known {
        return b.constant(BIT, 1);
    }
    let one = unknown(b, Class::Word, 1);
    b.convert(BIT, one)
}

/// Yield `tags` and `count`, or a count of zero.
fn yields_tags(b: &mut super::Builder, [first, second]: [ValueId; 2], count: Option<ValueId>) {
    let count = count.unwrap_or_else(|| b.constant(Class::Word, 0));
    b.yield_(&[first, second, count]);
}

/// What a match of a read answers, from its two tags and its count: nine
/// where both tags are zero and the count two.
fn asked_read(
    b: &mut super::Builder,
    [first_tag, second_tag]: [ValueId; 2],
    counted: ValueId,
) -> ValueId {
    let zero = b.constant(BIT, 0);
    let ok = b.compare(Relation::Equal, first_tag, zero);
    b.if_(
        ok,
        &[Class::Word],
        |b| {
            let data = b.compare(Relation::Equal, second_tag, zero);
            let answer = b.if_(
                data,
                &[Class::Word],
                |b| {
                    let two = b.constant(Class::Word, 2);
                    let pair = b.compare(Relation::Equal, counted, two);
                    let answer = b.if_(
                        pair,
                        &[Class::Word],
                        |b| {
                            let seven = b.constant(Class::Word, 7);
                            let worked = b.binary(Binary::Add, counted, seven);
                            b.yield_(&[worked]);
                        },
                        |b| answers(b, 10),
                    );
                    b.yield_(&answer);
                },
                |b| answers(b, 20),
            );
            b.yield_(&answer);
        },
        |b| answers(b, 20),
    )[0]
}

/// The tags every arm answers as constants are asked where each arm answers
/// them, though the count is not: two branches on them go, and the count is
/// asked once, where it was read. A second tag one arm answers as a value
/// is asked where it was.
#[test]
fn answers_the_tags_every_arm_knows() {
    let held = settled(&read_match(true));
    assert_eq!(returns(&held), BigUint::from(9u8));
    assert_eq!(count(&held, is_if), 3, "the read's two and the count's");
    let held = settled(&read_match(false));
    assert_eq!(returns(&held), BigUint::from(9u8));
    assert_eq!(count(&held, is_if), 5, "each tag asked where it was");
}

/// Whether nothing of `len` is left past `index`, whose low byte alone is
/// compared where `byte`.
fn emptied(index: u64, len: u64, byte: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let [index, len] = [index, len].map(|value| unknown(b, Class::Word, value));
        let compared = if byte {
            let low = b.convert(Class::fixed(8), index);
            b.convert(Class::Word, low)
        } else {
            index
        };
        let within = b.compare(Relation::Less, compared, len);
        let smaller = b.if_(
            within,
            &[Class::Word],
            |b| b.yield_(&[index]),
            |b| b.yield_(&[len]),
        )[0];
        let rest = b.binary(Binary::Sub, len, smaller);
        let zero = b.constant(Class::Word, 0);
        let empty = b.compare(Relation::Equal, rest, zero);
        let answer = arms(b, empty);
        b.ret(&[answer]);
    });
    p
}

#[test]
fn asks_once_whether_an_index_is_within_a_length() {
    let rests = |p: &Program| {
        count(p, |op| {
            matches!(
                op,
                Op::Binary {
                    op: Binary::Sub,
                    ..
                }
            )
        })
    };
    for (index, len) in [(0, 0), (0, 5), (4, 5), (5, 5), (9, 5)] {
        let held = settled(&emptied(index, len, false));
        assert_eq!(rests(&held), 0, "{index} of {len}");
    }
    // The byte of 256 is below it, though nothing is left past it.
    for (index, len) in [(256, 256), (4, 5)] {
        let held = settled(&emptied(index, len, true));
        assert_eq!(rests(&held), 1, "{index} of {len}");
    }
}

/// `value`, read from memory so that no pass knows what it is.
fn unknown(b: &mut super::Builder, class: Class, value: u64) -> ValueId {
    let width = match class.width() {
        None => Width::Word,
        Some(0..=8) => Width::Byte,
        Some(9..=16) => Width::Bits16,
        Some(17..=32) => Width::Bits32,
        Some(_) => Width::Bits64,
    };
    let data = b.data(&value.to_le_bytes());
    let address = b.address_of(data);
    b.load_as(width, address, Offset::Bytes(0), class)
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one table of folds and one of identities, each checked against the reference"
)]
fn folds_constant_arithmetic() {
    for (op, x, y) in [
        (Binary::Add, 300, 11),
        (Binary::Sub, 300, 11),
        (Binary::Monus, 11, 300),
        (Binary::Mul, 20, 25),
        (Binary::Div, 300, 0),
        (Binary::Mod, 300, 0),
        (Binary::Mod, 300, 7),
    ] {
        let (mut p, main) = test_support::program("main");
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
        let (mut p, main) = test_support::program("main");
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

#[test]
fn skips_folding_out_of_range_sum() {
    let narrow = Class::fixed(3);
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let left = b.constant(narrow, 6);
        let right = b.constant(narrow, 5);
        let held = b.binary_at(narrow, Binary::Add, left, right);
        let answer = b.convert(Class::Word, held);
        b.ret(&[answer]);
    });
    let held = optimize(&p, 64);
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

fn stepped(class: Class, by: &[u64]) -> Program {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn narrows_power_of_two_remainder() {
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

#[test]
fn preserves_non_power_of_two_remainder() {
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

#[test]
fn narrows_contiguous_low_bit_mask() {
    for (mask, bits) in [(255u64, 8), (7, 3), (1, 1)] {
        for position in [MaskPosition::Right, MaskPosition::Left] {
            let held = settled(&masked(mask, 300, position));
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

#[test]
fn preserves_mask_with_gap() {
    let held = settled(&masked(5, 300, MaskPosition::Right));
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

/// `held - 1 - 1 == asked`, for `held` of `class`.
fn twice_less(class: Class, number: u64, asked: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let start = unknown(b, class, number);
        let one = b.constant(class, 1);
        let first = b.binary_at(class, Binary::Sub, start, one);
        let twice = b.binary_at(class, Binary::Sub, first, one);
        let asked = b.constant(class, asked);
        let same = b.compare(Relation::Equal, twice, asked);
        b.ret(&[same]);
    });
    p
}

const fn is_sub(op: &Op) -> bool {
    matches!(
        *op,
        Op::Binary {
            op: Binary::Sub,
            ..
        }
    )
}

#[test]
fn asks_of_a_number_before_what_is_taken_off() {
    for value in [2u64, 3, 9] {
        let held = settled(&twice_less(Class::Word, value, 1));
        assert_eq!(count(&held, is_sub), 0, "{value}");
        assert_eq!(
            returns(&held),
            BigUint::from(u8::from(value == 3)),
            "{value}"
        );
    }
}

/// Comparing a fitted difference can skip both subtractions. A conversion
/// that drops high bits can make a different number equal to the constant.
#[test]
fn compares_through_a_fitted_difference_but_not_a_truncation() {
    for (x, fits, expected) in [(245, true, 1u8), (246, true, 0), (229, false, 1)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let byte = Class::fixed(8);
            let x = unknown(b, byte, x);
            let one = b.constant(byte, 1);
            let less = b.binary(Binary::Sub, x, one);
            let max = b.constant(byte, 255);
            let difference = b.binary(Binary::Sub, max, less);
            let digit = Class::fixed(4);
            let low = if fits {
                b.fit_word(digit, difference)
            } else {
                b.convert(digit, difference)
            };
            let eleven = b.constant(digit, 11);
            let same = b.compare(Relation::Equal, low, eleven);
            b.ret(&[same]);
        });
        let held = settled(&p);
        assert_eq!(returns(&held), BigUint::from(expected));
        assert_eq!(count(&held, is_sub) == 0, fits);
    }
}

#[test]
fn keeps_a_difference_where_its_number_does_not_fit() {
    // `held - 2 == 254` asks whether `held` is 256, which 0..255 never is.
    let class = Class::fixed(8);
    let held = settled(&twice_less(class, 255, 254));
    assert_eq!(count(&held, is_sub), 1);
    assert_eq!(returns(&held), BigUint::from(0u8));
}

#[test]
fn asks_of_a_difference_something_else_reads() {
    for value in [1u64, 4] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let start = unknown(b, Class::Word, value);
            let one = b.constant(Class::Word, 1);
            let less = b.binary_at(Class::Word, Binary::Sub, start, one);
            let zero = b.constant(Class::Word, 0);
            let none = b.compare(Relation::Equal, less, zero);
            let both = b.binary(Binary::Add, less, none);
            b.ret(&[both]);
        });
        let held = settled(&p);
        let definitions = held.definitions();
        let of_difference = |op: &Op| {
            matches!(*op, Op::Compare { left, .. }
                if definitions.op(left).as_ref().is_some_and(is_sub))
        };
        assert_eq!(count(&held, of_difference), 1, "{value}");
    }
}

/// For `count` of `0..=high`: 10 where it is zero, 11 where it is one,
/// 12 where it is two, and 13 otherwise, asked in that order.
fn counted_to(high: u64, count: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let class = Class::Bounded(Bounds::new(0, Some(high)));
        let count = unknown(b, Class::Word, count);
        let count = b.convert(class, count);
        let answer = asked_from(b, count, 0);
        b.ret(&[answer]);
    });
    p
}

fn asked_from(b: &mut super::Builder, count: ValueId, from: u64) -> ValueId {
    if from == 3 {
        return b.constant(Class::Word, 13);
    }
    let asked = b.constant(Class::Word, from);
    let same = b.compare(Relation::Equal, count, asked);
    b.if_(
        same,
        &[Class::Word],
        |b| {
            let answer = b.constant(Class::Word, 10 + from);
            b.yield_(&[answer]);
        },
        |b| {
            let answer = asked_from(b, count, from + 1);
            b.yield_(&[answer]);
        },
    )[0]
}

/// The branches left of [`counted_to`], each count checked.
fn branches_counted_to(high: u64) -> usize {
    let counts: Vec<usize> = (0..=high)
        .map(|count| {
            let held = settled(&counted_to(high, count));
            assert_eq!(returns(&held), BigUint::from(10 + count), "{count}");
            count_at(&held, |op, _| is_if(op))
        })
        .collect();
    assert!(counts.iter().all(|&n| n == counts[0]));
    counts[0]
}

#[test]
fn answers_the_last_number_a_count_can_be() {
    // A count of at most two that is not zero and not one is two; a count
    // of at most three is asked whether it is two.
    assert_eq!(branches_counted_to(2) + 1, branches_counted_to(3));
}

#[test]
fn removes_lossless_conversion() {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn folds_u64_arithmetic_with_wraparound() {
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

fn exact_then_low(op: Binary, left: u64, right: u64) -> Program {
    let (mut p, main) = test_support::program("main");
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

#[test]
fn extracts_low_bits_for_natural_remainder() {
    let values = [
        BigUint::from(0xfedc_ba98_7654_3210_u64),
        (BigUint::from(0xabcd_u16) << 64) + 0x0123_4567_89ab_cdef_u64,
    ];
    for bits in [8u16, 16, 32, 64] {
        for value in &values {
            for result in [Remainder::Fixed, Remainder::Natural] {
                let held = settled(&natural_remainder(bits, value, result));
                let divides = count(&held, |op| {
                    matches!(
                        *op,
                        Op::Binary {
                            op: Binary::Mod,
                            ..
                        }
                    )
                });
                assert_eq!(divides, 0, "{value} mod 2^{bits}, result: {result:?}");
                let expected = if result == Remainder::Natural {
                    BigUint::from(1u8)
                } else {
                    value % (BigUint::from(1u8) << bits)
                };
                assert_eq!(returns(&held), expected, "{value} mod 2^{bits}");
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Remainder {
    Fixed,
    Natural,
}

fn natural_remainder(bits: u16, value: &BigUint, result: Remainder) -> Program {
    let (mut p, main) = test_support::program("main");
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
        if result == Remainder::Natural {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum MaskPosition {
    Left,
    Right,
}

fn masked(mask: u64, value: u64, position: MaskPosition) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let class = Class::fixed(9);
        let held = unknown(b, class, value);
        let mask = b.constant(class, mask);
        let (left, right) = if position == MaskPosition::Left {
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

fn remainder(by: u64, value: u64) -> Program {
    let (mut p, main) = test_support::program("main");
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
fn projects_temporary_product_without_allocation() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        // The boxed pair uses fourteen leaves.
        let shape = b.shape(&[Class::Word; 14]);
        let fields: Vec<_> = (0..14).map(|n| b.constant(Class::Word, n)).collect();
        let pair = b.cell(CELLS, 0, shape, &fields);
        let first = b.cell_field(Class::Word, shape, pair, 0);
        let last = b.cell_field(Class::Word, shape, pair, 13);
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
fn folds_tag_of_constructed_cell() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[]);
        let cell = b.cell(CELLS, 7, shape, &[]);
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
fn preserves_forwarded_managed_field() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Natural]);
        let number = b.natural(&(BigUint::from(1u8) << 128usize));
        let cell = b.cell(CELLS, 0, shape, &[number]);
        let field = b.cell_field(Class::Natural, shape, cell, 0);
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
fn preserves_eager_calls_when_forwarding_field() {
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

    let (mut p, main) = test_support::program("main");
    let record = p.external("record", &[Class::Word], Returns::Values(&[Class::Word]));
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word; 2]);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let first = b.call_one(record, &[one]);
        let second = b.call_one(record, &[two]);
        let cell = b.cell(CELLS, 0, shape, &[first, second]);
        let field = b.cell_field(Class::Word, shape, cell, 0);
        b.ret(&[field]);
    });
    let held = optimize(&p, 64);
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
fn projects_cell_returned_by_call() {
    let (mut p, main) = test_support::program("main");
    let identity = p.declare("identity", &[Class::Cell(CELLS)], &[Class::Cell(CELLS)]);
    p.define(identity, |b, args| b.ret(&[args[0]]));
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let number = b.constant(Class::Word, 42);
        let cell = b.cell(CELLS, 0, shape, &[number]);
        let returned = b.call_one(identity, &[cell]);
        let field = b.cell_field(Class::Word, shape, returned, 0);
        b.ret(&[field]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, |op| matches!(op, Op::Cell { .. })), 1);
    assert_eq!(count(&held, |op| matches!(op, Op::CellField { .. })), 1);
}

#[path = "simplify/prepend_tests.rs"]
mod prepend_tests;

#[test]
fn folds_branch_on_known_condition() {
    let (mut p, main) = test_support::program("main");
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
    assert_eq!(returns(&held), BigUint::from(20u8));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "three cases of one program, each checked for what it answers and what is left"
)]
fn folds_low_bits_and_inverse_of_left_shift() {
    for (class, bits) in [(Class::fixed(8), 1), (Class::fixed(8), 2), (Class::Word, 1)] {
        let (mut p, main) = test_support::program("main");
        p.bind_layout(super::Layout { word_bits: 64 })
            .expect("a layout the program allows");
        p.define(main, |b, _| {
            let word = unknown(b, Class::Word, 200);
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

#[test]
fn folds_constant_address_offset() {
    let (mut p, main) = test_support::program_with_params(
        "main",
        &[("start", Class::Word), ("index", Class::Word)],
    );
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let header = b.constant(Class::Word, 56);
        let past = b.binary(Binary::Add, header, args[1]);
        let sum = b.binary(Binary::Add, args[0], past);
        let address = b.convert(Class::Address, sum);
        let byte = b.load(Width::Byte, address, Offset::Bytes(0));
        b.ret(&[byte]);
    });
    validate(&p).unwrap();
    let held = optimize(&p, 64);
    validate(&held).unwrap();
    let body = held.function(held.entry()).body().unwrap();
    let offsets: Vec<_> = held
        .every(body)
        .filter_map(|op| match *op {
            Op::Load { offset, .. } => Some(offset),
            _ => None,
        })
        .collect();
    assert_eq!(offsets, [Offset::Bytes(56)]);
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

#[test]
fn folds_an_offset_beside_a_bounded_index_at_a_word() {
    let index = Class::Bounded(Bounds::new(0, Some(286)));
    let (mut p, main) =
        test_support::program_with_params("main", &[("start", Class::Word), ("index", index)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let header = b.constant(Class::Word, 352);
        let table = b.binary(Binary::Add, args[0], header);
        let sum = b.binary_at(Class::Word, Binary::Add, args[1], table);
        let address = b.convert(Class::Address, sum);
        let byte = b.load(Width::Byte, address, Offset::Bytes(24));
        b.ret(&[byte]);
    });
    validate(&p).unwrap();
    let held = optimize(&p, 64);
    validate(&held).expect("a sum of a word's class");
    assert_eq!(
        count(&held, |op| matches!(
            op,
            Op::Load {
                offset: Offset::Bytes(376),
                ..
            }
        )),
        1
    );
}

/// The offsets a program reads at, from the element `past` an index of a
/// list of four-byte elements that start 24 bytes on. Where the program
/// reads `again`, it adds up the places beside their elements.
fn element_offsets(past: &[i64], again: bool) -> (Vec<Offset>, usize) {
    let (mut p, main) =
        test_support::program_with_params("main", &[("list", Class::Word), ("start", Class::Word)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let mut sum = b.constant(Class::Word, 0);
        for &past in past {
            let by = b.constant(Class::Word, past.unsigned_abs());
            let step = if past < 0 { Binary::Sub } else { Binary::Add };
            let index = b.binary_at(Class::Word, step, args[1], by);
            let size = b.constant(Class::Word, 4);
            let bytes = b.binary_at(Class::Word, Binary::Mul, index, size);
            let header = b.constant(Class::Word, 24);
            let within = b.binary(Binary::Add, header, bytes);
            let place = b.binary(Binary::Add, args[0], within);
            let address = b.convert(Class::Address, place);
            let element = b.load(Width::Bits32, address, Offset::Bytes(0));
            sum = b.binary_at(Class::Word, Binary::Add, sum, element);
            if again {
                sum = b.binary_at(Class::Word, Binary::Add, sum, index);
            }
        }
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    let held = optimize(&p, 64);
    validate(&held).unwrap();
    let body = held.function(held.entry()).body().unwrap();
    let offsets = held
        .every(body)
        .filter_map(|op| match *op {
            Op::Load { offset, .. } => Some(offset),
            _ => None,
        })
        .collect();
    let addresses = count(&held, |op| matches!(op, Op::Convert { .. }));
    (offsets, addresses)
}

/// The elements a number past an index are read from the index's own
/// address, which they share.
#[test]
fn folds_a_number_past_an_index_into_the_offset_of_its_element() {
    let (offsets, addresses) = element_offsets(&[3, 5, -2], false);
    let bytes = |at| Offset::Bytes(at);
    assert_eq!(offsets, [bytes(36), bytes(44), bytes(16)]);
    assert_eq!(addresses, 1);
}

/// The element at an index narrower than a word and the one past it are
/// read from one address, as nothing widens the index for either.
#[test]
fn reads_past_a_narrow_index_from_its_own_address() {
    let narrow = Class::Bounded(Bounds::at(7)).down_to_zero();
    let (mut p, main) =
        test_support::program_with_params("main", &[("list", Class::Word), ("at", narrow)]);
    p.bind_layout(super::Layout { word_bits: 64 })
        .expect("a layout the program allows");
    p.define(main, |b, args| {
        let one = b.constant(Class::Word, 1);
        let next = b.binary_at(Class::Word, Binary::Add, args[1], one);
        let elements = [args[1], next].map(|index| {
            let bytes = b.shift(Class::Word, super::Direction::Up, index, 2);
            let place = b.binary(Binary::Add, args[0], bytes);
            let address = b.convert(Class::Address, place);
            b.load(Width::Bits32, address, Offset::Bytes(24))
        });
        let sum = b.binary_at(Class::Word, Binary::Add, elements[0], elements[1]);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    let held = optimize(&p, 64);
    validate(&held).unwrap();
    assert_eq!(count(&held, |op| matches!(op, Op::Shift { .. })), 1);
}

#[test]
fn keeps_an_index_whose_element_is_before_the_address() {
    let (offsets, _) = element_offsets(&[-7], false);
    assert_eq!(offsets, [Offset::Bytes(24)]);
}

/// A place the program reads as a number is worked out all the same, so
/// its element is read from it.
#[test]
fn keeps_an_index_the_program_reads_again() {
    let (offsets, _) = element_offsets(&[3], true);
    assert_eq!(offsets, [Offset::Bytes(24)]);
}

#[test]
fn shifts_word_for_proven_power_of_two_divisor() {
    let (mut p, main) = test_support::program_with_params("main", &[("x", Class::Word)]);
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
    let held = optimize(&p, 64);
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

#[test]
fn reuses_comparison_from_enclosing_branch() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let (a, len) = (unknown(b, Class::Word, 3), unknown(b, Class::Word, 5));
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

#[test]
fn index_from_remaining_uses_the_read_guard_for_the_write() {
    for (remaining, expected) in [(3, 7u8), (0, 0)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let len = unknown(b, Class::Word, 10);
            let left = unknown(b, Class::Word, remaining);
            let at = b.binary(Binary::Monus, len, left);
            let in_range = b.compare(Relation::Less, at, len);
            let answer = b.if_(
                in_range,
                &[Class::Word],
                |b| {
                    let past_end = b.compare(Relation::Less, len, at);
                    let clamped = b.if_(
                        past_end,
                        &[Class::Word],
                        |b| b.yield_(&[len]),
                        |b| {
                            b.yield_(&[at]);
                        },
                    )[0];
                    let checked = b.compare(Relation::Less, clamped, len);
                    let result = b.binary(Binary::Mul, clamped, checked);
                    b.yield_(&[result]);
                },
                |b| {
                    let zero = b.constant(Class::Word, 0);
                    b.yield_(&[zero]);
                },
            )[0];
            b.ret(&[answer]);
        });
        let held = simplified(&p);
        let held = super::prune::prune(held);
        validate(&held).expect("a sound program");
        assert_eq!(count(&held, |op| matches!(op, Op::Compare { .. })), 1);
        assert_eq!(returns(&held), BigUint::from(expected));
    }
}

#[test]
fn a_difference_can_exceed_an_independent_limit() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let len = unknown(b, Class::Word, 10);
        let left = unknown(b, Class::Word, 3);
        let limit = unknown(b, Class::Word, 6);
        let at = b.binary(Binary::Monus, len, left);
        let beyond = b.compare(Relation::Less, limit, at);
        b.ret(&[beyond]);
    });
    let held = settled(&p);
    assert_eq!(count(&held, |op| matches!(op, Op::Compare { .. })), 1);
    assert_eq!(returns(&held), BigUint::from(1u8));
}

#[test]
fn a_positive_difference_keeps_its_bounded_subtraction() {
    let class = Class::Bounded(Bounds::new(1, Some(16)));
    let (mut p, main) = test_support::program("main");
    let sides = p.declare("sides", &[], &[Class::Word; 2]);
    p.define(sides, |b, _| {
        let left = b.constant(Class::Word, 1016);
        let right = b.constant(Class::Word, 1000);
        b.ret(&[left, right]);
    });
    p.define(main, |b, _| {
        let sides = b.call(sides, &[]);
        let result = b.binary_at(class, Binary::Monus, sides[0], sides[1]);
        let result = b.convert(Class::Word, result);
        b.ret(&[result]);
    });
    let held = optimize(&p, 64);
    assert_eq!(
        count_at(&held, |op, result| matches!(
            op,
            Op::Binary {
                op: Binary::Monus,
                ..
            }
        ) && result == class),
        1
    );
    assert_eq!(returns(&held), BigUint::from(16u8));
}

/// A shift and a sum of numbers no bits wide are the constant zero, which
/// a target can hold at that width; a byte's shift beside them stays.
#[test]
fn folds_zero_width_arithmetic() {
    let zero = Class::fixed(0);
    let byte = Class::fixed(8);
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let nothing = unknown(b, zero, 0);
        let count = unknown(b, byte, 6);
        let shifted = b.binary_at(zero, Binary::ShiftDown, nothing, count);
        let down = b.shift(zero, super::Direction::Down, nothing, 1);
        let sum = b.binary_at(zero, Binary::Add, shifted, down);
        let kept = b.shift(byte, super::Direction::Down, count, 1);
        let answer = b.binary_at(Class::Word, Binary::Add, sum, kept);
        b.ret(&[answer]);
    });
    let held = settled(&p);
    let zero_width =
        |op: &Op, class: Class| matches!(op, Op::Binary { .. } | Op::Shift { .. }) && class == zero;
    assert_eq!(count_at(&held, zero_width), 0);
    assert_eq!(count(&held, is_shift), 1, "the byte's shift");
    assert_eq!(returns(&held), BigUint::from(3u8));
}

/// A conversion to fewer bits keeps only the low ones: two is zero as one
/// bit, and a branch finding that bit zero says nothing of whether two is.
#[test]
fn reads_no_guard_through_a_conversion_that_drops_bits() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let two = unknown(b, Class::Word, 2);
        let bit = b.convert(BIT, two);
        let zero = b.constant(BIT, 0);
        let low_clear = b.compare(Relation::Equal, bit, zero);
        let answer = b.if_(
            low_clear,
            &[Class::Word],
            |b| {
                let none = b.compare(Relation::Equal, two, zero);
                b.yield_(&[none]);
            },
            |b| {
                let three = b.constant(Class::Word, 3);
                b.yield_(&[three]);
            },
        )[0];
        b.ret(&[answer]);
    });
    let simplified = simplified(&p);
    validate(&simplified).expect("a sound program");
    assert_eq!(returns(&simplified), BigUint::ZERO);
}

/// A byte shifted down by four is at most 15, so it is below 16 whatever
/// it is. Nothing says it is below 15.
#[test]
fn decides_a_comparison_by_what_its_operands_can_be() {
    for (limit, compared) in [(16, 0), (15, 1)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let word = unknown(b, Class::Word, 200);
            let byte = b.convert(Class::fixed(8), word);
            let high = b.shift(Class::Word, super::Direction::Down, byte, 4);
            let limit = b.constant(Class::Word, limit);
            let below = b.compare(Relation::Less, high, limit);
            b.ret(&[below]);
        });
        let simplified = simplified(&p);
        assert_eq!(
            count(&simplified, |op| matches!(*op, Op::Compare { .. })),
            compared,
            "below {limit}"
        );
        assert_eq!(returns(&simplified), BigUint::from(1u8));
    }
}

/// A clamp chosen by a refuted comparison, as a float's order leaves one,
/// answers at most its limit, so a later test against a greater number is
/// decided. A limit past that number leaves the test.
#[test]
fn bounds_a_clamp_chosen_by_a_refuted_comparison() {
    for (most, tested) in [(255, 0), (2000, 1)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let x = unknown(b, Class::Word, 300);
            let limit = b.constant(Class::Word, 256);
            let zero = b.constant(Class::Word, 0);
            let below = b.compare(Relation::Less, x, limit);
            let past = b.compare(Relation::Equal, below, zero);
            let clamped = b.if_(
                past,
                &[Class::Word],
                |b| {
                    let most = b.constant(Class::Word, most);
                    b.yield_(&[most]);
                },
                |b| b.yield_(&[x]),
            )[0];
            let thousand = b.constant(Class::Word, 1000);
            let small = b.compare(Relation::Less, clamped, thousand);
            let answer = b.binary(Binary::Add, small, clamped);
            b.ret(&[answer]);
        });
        let simplified = simplified(&p);
        let simplified = super::prune::prune(simplified);
        assert_eq!(
            count(&simplified, |op| matches!(
                *op,
                Op::Constant { value: 1000 }
            )),
            tested,
            "a clamp to {most}"
        );
        assert_eq!(
            returns(&simplified),
            BigUint::from(most + u64::from(most < 1000))
        );
    }
}

/// An address read as a word is the same number, so a branch comparing it
/// answers the same comparison of it read again.
#[test]
fn reads_a_guard_through_an_address_read_as_a_word() {
    let (mut p, main) = Program::new("main");
    let datum = p.intern(&[7; 4]);
    p.define(main, |b, _| {
        let at = b.address_of(datum);
        let at = b.loop_(&[at], &[Class::Address], |b, state| b.break_(&[state[0]]))[0];
        let limit = unknown(b, Class::Word, 1 << 40);
        let word = b.convert(Class::Word, at);
        let below = b.compare(Relation::Less, word, limit);
        let answer = b.if_(
            below,
            &[Class::Word],
            |b| {
                let again = b.convert(Class::Word, at);
                let still = b.compare(Relation::Less, again, limit);
                b.yield_(&[still]);
            },
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
        )[0];
        b.ret(&[answer]);
    });
    let simplified = simplified(&p);
    validate(&simplified).expect("a sound program");
    assert_eq!(
        count(&simplified, |op| matches!(*op, Op::Compare { .. })),
        1,
        "the second comparison is the first's answer"
    );
    assert_eq!(returns(&simplified), BigUint::from(1u8));
}

/// Reads a word from each of a zeroed global, a written one and a constant.
fn reads_globals(zeroed: &[u8], written: &[u8]) -> (Program, [super::DataId; 3]) {
    let (mut p, main) = Program::new("main");
    let first = p.global(zeroed);
    let second = p.global(written);
    let constant = p.intern(&[5, 0, 0, 0, 0, 0, 0, 0]);
    p.define(main, |b, _| {
        let mut sum = b.constant(Class::Word, 0);
        for data in [first, second, constant] {
            let at = b.address_of(data);
            let word = b.load(Width::Word, at, Offset::Words(0));
            sum = b.binary(Binary::Add, sum, word);
        }
        b.ret(&[sum]);
    });
    (p, [first, second, constant])
}

#[test]
fn moves_zeroed_globals_after_written_ones() {
    let (p, [zeroed, written, constant]) = reads_globals(&[0; 24], &[7, 0, 0, 0, 0, 0, 0, 0]);
    let packed = super::prune::prune(p.clone());
    validate(&packed).expect("a sound program");
    assert_eq!(packed.datum(written).start, 0);
    assert_eq!(packed.datum(zeroed).start, 16, "aligned as it was");
    assert_eq!(packed.datum(constant), p.datum(constant));
    assert_eq!(returns(&packed), BigUint::from(12u8));
}

#[test]
fn keeps_the_order_of_globals_all_written() {
    let (p, [first, second, _]) = reads_globals(&[1; 24], &[7, 0, 0, 0, 0, 0, 0, 0]);
    let packed = super::prune::prune(p.clone());
    assert_eq!(
        (packed.datum(first).start, packed.datum(second).start),
        (0, 24)
    );
    assert_eq!(packed.globals(), p.globals());
}

#[test]
fn dropping_a_call_result_removes_the_store_only_that_result_reads() {
    use super::{Offset, Width};
    let (mut p, main) = Program::new("main");
    let pair = p.declare("pair", &[], &[Class::Word; 2]);
    let globals = [p.global(&[0; 8]), p.global(&[0; 8])];
    p.define(pair, |b, _| {
        let words = globals.map(|data| {
            let at = b.address_of(data);
            b.load(Width::Word, at, Offset::Words(0))
        });
        b.ret(&words);
    });
    p.define(main, |b, _| {
        for (data, value) in globals.into_iter().zip([17, 42]) {
            let at = b.address_of(data);
            let word = b.constant(Class::Word, value);
            b.store(Width::Word, at, Offset::Words(0), word);
        }
        let words = b.call(pair, &[]);
        b.ret(&words[1..]);
    });
    let swept = super::prune::prune(p);
    assert_eq!(returns(&swept), BigUint::from(42_u8));
    assert_eq!(count(&swept, |op| matches!(op, Op::Store { .. })), 1);
    assert_eq!(swept.globals().len(), 8);
}

/// How many calls and loops remain of one each, both unread, the loop marked
/// as one that may hang and leaving each round by `exit`.
fn unread_and_unproven(effects: super::Effects, exit: super::Exit) -> [usize; 2] {
    let (mut p, main) = Program::new("main");
    let callee = p.declare("callee", &[Class::Word], &[Class::Word]);
    p.define(callee, |b, args| b.ret(&[args[0]]));
    p.functions[callee].contract.effects = effects;
    p.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        b.call(callee, &[one]);
        b.loop_(&[one], &[Class::Word], |b, state| {
            b.ends(super::Termination::MayHang);
            b.exit_if(state[0], |b| b.break_(state));
            b.leave(exit, state);
        });
        b.ret(&[one]);
    });
    let swept = super::prune::prune(p);
    validate(&swept).unwrap();
    [
        count(&swept, |op| matches!(op, Op::Call { .. })),
        count(&swept, |op| matches!(op, Op::Loop { .. })),
    ]
}

#[test]
fn keeps_unread_calls_and_loops_that_may_hang() {
    let kept = unread_and_unproven(super::Effects::MayHang, super::Exit::Continue);
    assert_eq!(kept, [1, 1]);
}

#[test]
fn drops_unread_calls_and_loops_that_end() {
    let kept = unread_and_unproven(super::Effects::Inert, super::Exit::Break);
    assert_eq!(kept, [0, 0]);
}

#[test]
fn nonempty_suffix_proves_the_write_index_is_in_bounds() {
    for index in [2, 5, 8] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let len = unknown(b, Class::Word, 5);
            let at = unknown(b, Class::Word, index);
            let remaining = b.binary(Binary::Monus, len, at);
            let zero = b.constant(Class::Word, 0);
            let empty = b.compare(Relation::Equal, remaining, zero);
            let result = b.if_(
                empty,
                &[Class::Word],
                |b| b.yield_(&[zero]),
                |b| {
                    let within = b.compare(Relation::Less, at, len);
                    let kept = b.binary(Binary::Mul, at, within);
                    b.yield_(&[kept]);
                },
            )[0];
            b.ret(&[result]);
        });
        let held = simplified(&p);
        let held = super::prune::prune(held);
        assert_eq!(returns(&held), returns(&p));
        assert_eq!(count(&held, |op| matches!(op, Op::Compare { .. })), 1);
    }
}

fn between(x: u64, trace: bool, ask: Option<u64>) -> Program {
    let (mut p, main) = test_support::program("main");
    let note = p.external("note", &[Class::Word], Returns::Values(&[]));
    p.define(main, |b, _| {
        let value = unknown(b, Class::Word, x);
        let first = b.constant(Class::Word, 48);
        let below = b.compare(Relation::Less, value, first);
        let no = b.constant(BIT, 0);
        let yes = b.constant(BIT, 1);
        let result = b.if_(
            below,
            &[BIT],
            |b| b.yield_(&[no]),
            |b| {
                if trace {
                    b.call(note, &[value]);
                }
                let last = b.constant(Class::Word, 57);
                let above = b.compare(Relation::Less, last, value);
                let inside = b.if_(above, &[BIT], |b| b.yield_(&[no]), |b| b.yield_(&[yes]));
                b.yield_(&inside);
            },
        );
        let answer = if let Some(expected) = ask {
            let tag = b.constant(BIT, expected);
            let test = b.compare(Relation::Equal, result[0], tag);
            arms(b, test)
        } else {
            b.convert(Class::Word, result[0])
        };
        b.ret(&[answer]);
    });
    p
}

#[test]
fn interval_keeps_endpoints_and_guarded_effects() {
    for n in [0, 47, 48, 49, 57, 58, 255] {
        let held = settled(&between(n, false, None));
        assert_eq!(count(&held, is_if), 0);
        assert_eq!(
            returns(&held),
            BigUint::from(u8::from((48..=57).contains(&n)))
        );
    }
    let kept = optimize(&between(49, true, None), 64);
    assert_eq!(count(&kept, |op| matches!(op, Op::Call { .. })), 1);
    assert!(count(&kept, is_if) > 0);
}

#[test]
fn branches_on_the_new_interval_in_one_pass() {
    for n in [47, 48, 57, 58] {
        for tag in [0, 1] {
            let p = between(n, false, Some(tag));
            let held = simplified(&p);
            let held = super::prune::prune(held);
            assert_eq!(returns(&held), returns(&p));
            assert_eq!(count(&held, |op| matches!(op, Op::Compare { .. })), 1);
        }
    }
}

/// What an arm of a branch on one bit answers of another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Answers {
    Bit,
    Opposite,
    Traced,
    Zero,
}

/// A branch on the bit `x`, whose `[set, clear]` arms answer the bit `y`.
fn of_two_bits(x: u64, y: u64, answers: [Answers; 2]) -> Program {
    let (mut p, main) = test_support::program("main");
    let note = p.external("note", &[], Returns::Values(&[]));
    p.define(main, |b, _| {
        let [x, y] = [x, y].map(|bit| {
            let bit = unknown(b, Class::Word, bit);
            b.convert(BIT, bit)
        });
        let [no, yes] = [0, 1].map(|bit| b.constant(BIT, bit));
        let set = b.compare(Relation::Equal, x, yes);
        let arm = |b: &mut super::Builder, answer| {
            let answer = match answers[answer] {
                Answers::Bit => y,
                Answers::Zero => no,
                Answers::Opposite | Answers::Traced => {
                    if answers[answer] == Answers::Traced {
                        b.call(note, &[]);
                    }
                    let is_set = b.compare(Relation::Equal, y, yes);
                    b.if_(is_set, &[BIT], |b| b.yield_(&[no]), |b| b.yield_(&[yes]))[0]
                }
            };
            b.yield_(&[answer]);
        };
        let answer = b.if_(set, &[BIT], |b| arm(b, 0), |b| arm(b, 1))[0];
        let answer = b.convert(Class::Word, answer);
        b.ret(&[answer]);
    });
    p
}

#[test]
fn compares_two_bits_without_asking_either() {
    use Answers::{Bit, Opposite, Traced, Zero};
    for (answers, branches) in [
        ([Opposite, Bit], false),
        ([Bit, Opposite], false),
        ([Traced, Bit], true),
        ([Zero, Bit], true),
        ([Opposite, Opposite], true),
    ] {
        for (x, y) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            let p = of_two_bits(x, y, answers);
            let held = simplified(&p);
            let held = super::prune::prune(held);
            assert_eq!(count(&held, is_if) > 0, branches, "{answers:?}");
            if !answers.contains(&Traced) {
                let answer = match answers[usize::from(x == 0)] {
                    Bit => y,
                    Zero => 0,
                    Opposite | Traced => 1 - y,
                };
                assert_eq!(returns(&held), BigUint::from(answer), "{answers:?} {x} {y}");
            }
        }
    }
}

/// What the arms of a branch on a bit do to a total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Counts {
    Set,
    Clear,
    Pairs,
    Traced,
    Another,
}

/// The total a branch on `bit` leaves of 5.
fn counting(bit: u64, counts: Counts) -> Program {
    let (mut p, main) = test_support::program("main");
    let note = p.external("note", &[], Returns::Values(&[]));
    p.define(main, |b, _| {
        let bit = unknown(b, Class::Word, bit);
        let bit = b.convert(BIT, bit);
        let [total, other] = [5, 9].map(|number| unknown(b, Class::Word, number));
        let asked = b.constant(BIT, u64::from(counts != Counts::Clear));
        let test = b.compare(Relation::Equal, bit, asked);
        let after = b.if_(
            test,
            &[Class::Word],
            |b| {
                if counts == Counts::Traced {
                    b.call(note, &[]);
                }
                let by = b.constant(Class::Word, if counts == Counts::Pairs { 2 } else { 1 });
                let more = b.binary(Binary::Add, total, by);
                b.yield_(&[more]);
            },
            |b| {
                b.yield_(&[if counts == Counts::Another {
                    other
                } else {
                    total
                }]);
            },
        );
        b.ret(&after);
    });
    p
}

#[test]
fn adds_a_bit_that_a_branch_counts() {
    use Counts::{Another, Clear, Pairs, Set, Traced};
    for counts in [Set, Clear, Pairs, Traced, Another] {
        for bit in [0, 1] {
            let p = counting(bit, counts);
            let held = simplified(&p);
            let held = super::prune::prune(held);
            assert_eq!(count(&held, is_if) > 0, counts != Set, "{counts:?}");
            if counts != Traced {
                assert_eq!(returns(&held), returns(&p), "{counts:?} {bit}");
            }
        }
    }
}

/// The arms may go on with the loop around them, as a fold's do.
#[test]
fn adds_a_bit_that_a_loop_counts() {
    let (mut p, main) = test_support::program("main");
    let flags = p.global(&[1, 0, 1, 1, 0]);
    p.define(main, |b, _| {
        let [zero, one, end] = [0, 1, 5].map(|number| b.constant(Class::Word, number));
        let flags = b.address_of(flags);
        let flags = b.convert(Class::Word, flags);
        let total = b.loop_(&[zero, zero], &[Class::Word], |b, args| {
            let done = b.compare(Relation::Equal, args[0], end);
            b.if_(done, &[], |b| b.break_(&args[1..]), |b| b.yield_(&[]));
            let at = b.binary(Binary::Add, flags, args[0]);
            let at = b.convert(Class::Address, at);
            let flag = b.load_as(Width::Byte, at, Offset::Bytes(0), BIT);
            let next = b.binary(Binary::Add, args[0], one);
            let clear = b.compare(Relation::Equal, flag, zero);
            b.if_(
                clear,
                &[],
                |b| b.continue_(&[next, args[1]]),
                |b| {
                    let more = b.binary(Binary::Add, args[1], one);
                    b.continue_(&[next, more]);
                },
            );
        });
        b.ret(&total);
    });
    let held = simplified(&p);
    assert_eq!(count(&held, is_if), 1);
    assert_eq!(returns(&held), 3_u8.into());
}

fn choice(index: u64, width: u16, traced: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    let note = p.external("note", &[], Returns::Values(&[]));
    p.define(main, |b, _| {
        let ty = Class::fixed(width);
        let held = unknown(b, Class::Word, index);
        let key = b.convert(Class::fixed(2), held);
        let answers = [11, 4, 0, 9].map(|x| b.constant(ty, x));
        let [zero, one, two] = [0, 1, 2].map(|n| b.constant(Class::Word, n));
        let first = b.compare(Relation::Equal, key, zero);
        let value = b.if_(
            first,
            &[ty],
            |b| b.yield_(&answers[..1]),
            |b| {
                if traced {
                    b.call(note, &[]);
                }
                let second = b.compare(Relation::Equal, key, one);
                let value = b.if_(
                    second,
                    &[ty],
                    |b| b.yield_(&answers[1..2]),
                    |b| {
                        let third = b.compare(Relation::Equal, key, two);
                        let value = b.if_(
                            third,
                            &[ty],
                            |b| b.yield_(&answers[2..3]),
                            |b| b.yield_(&answers[3..]),
                        );
                        b.yield_(&value);
                    },
                );
                b.yield_(&value);
            },
        );
        let answer = b.convert(Class::Word, value[0]);
        b.ret(&[answer]);
    });
    p
}

#[test]
fn packs_only_pure_choices_that_fit_a_word() {
    for index in 0..4 {
        for width in [1, 4] {
            let held = settled(&choice(index, width, false));
            assert_eq!(count(&held, is_if), 0);
        }
    }
    let wide = settled(&choice(1, 32, false));
    assert!(count(&wide, is_if) > 0);
    let traced = optimize(&choice(0, 4, true), 64);
    assert_eq!(count(&traced, |op| matches!(op, Op::Call { .. })), 1);
}

#[test]
fn forwards_only_unchanged_scalar_fields() {
    for cond in [0, 1] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let flag = b.constant(Class::Word, cond);
            let x = b.constant(Class::Word, 7);
            let y = b.constant(Class::Word, 9);
            let pair = b.if_(
                flag,
                &[Class::Word; 2],
                |b| b.yield_(&[x, y]),
                |b| b.yield_(&[x, x]),
            );
            let sum = b.binary(Binary::Add, pair[0], pair[1]);
            b.ret(&[sum]);
        });
        let result = super::prune::prune(p.clone());
        assert_eq!(returns(&result), returns(&p));
        let body = result.function(main).body().unwrap();
        let (_, outputs) = result
            .walk(body)
            .find(|(op, _)| matches!(op, Op::If { .. }))
            .unwrap();
        assert_eq!(outputs.len(), 1);
    }
}

/// What preparation first makes of a program once it is legalized.
fn legalized(p: &Program, constant_division_bits: u16, software_division: bool) -> Program {
    let legalized = super::Optimization::Legalized {
        constant_division_bits,
        software_division,
    };
    super::common(super::simplify(&super::steady(p), legalized))
}

fn digit_product(rounds: u64, high: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let input = unknown(b, Class::fixed(8), 17);
        let factor = unknown(b, Class::fixed(4), 3);
        let zero = b.constant(Class::Word, 0);
        let end = b.constant(Class::Word, rounds);
        let answer = b.loop_(&[zero, zero, input], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], end);
            b.if_(
                done,
                &[],
                |b| b.break_(&[state[1]]),
                |b| {
                    let nine = b.constant(Class::fixed(8), 9);
                    let residue = b.binary(Binary::Mod, state[2], nine);
                    let digit = b.fit_word(Class::Bounded(Bounds::new(0, Some(high))), residue);
                    let product = b.binary_at(Class::fixed(8), Binary::Mul, digit, factor);
                    let term = b.convert(Class::Word, product);
                    let sum = b.binary(Binary::Add, state[1], term);
                    let one = b.constant(Class::Word, 1);
                    let next = b.binary(Binary::Add, state[0], one);
                    b.continue_(&[next, sum, state[2]]);
                },
            );
        });
        b.ret(&answer);
    });
    p
}

/// The product uses a fit whose bounds follow from the remainder alone.
/// A tighter fit would require a fact from the loop body.
#[test]
fn moves_proven_arithmetic_without_copying_the_entry_test() {
    for (rounds, high) in [(0, 8), (1, 8), (3, 8), (0, 7)] {
        let p = digit_product(rounds, high);
        let moved = super::hoist::hoist(&p, 64);
        if high == 7 {
            assert!(moved.is_none());
            continue;
        }
        let moved = moved.expect("one bounded expression");
        assert_eq!(returns(&moved), returns(&p));
        assert_eq!(count(&moved, is_if), 1);
        assert_eq!(count(&moved, |op| matches!(op, Op::Loop { .. })), 1);
        let body = moved.function(moved.entry()).body().unwrap();
        assert!(moved.ops(body).iter().any(|op| matches!(
            op,
            Op::Binary {
                op: Binary::Mul,
                ..
            }
        )));
    }
}

#[test]
fn folds_a_loop_input_only_when_every_continue_preserves_it() {
    for change in [false, true] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let end = b.constant(Class::Word, 3);
            let five = b.constant(Class::Word, 5);
            let answer = b.loop_(&[zero, zero, five], &[Class::Word], |b, state| {
                let done = b.compare(Relation::Equal, state[0], end);
                b.exit_if(done, |b| b.break_(&[state[1]]));
                let term = b.binary(Binary::Mul, state[2], five);
                let sum = b.binary(Binary::Add, state[1], term);
                let next = b.binary(Binary::Add, state[0], one);
                let first = b.compare(Relation::Equal, state[0], zero);
                b.exit_if(first, |b| {
                    b.continue_(&[next, sum, if change { one } else { state[2] }]);
                });
                b.continue_(&[next, sum, state[2]]);
            });
            b.ret(&answer);
        });
        let folded = simplified(&p);
        assert_eq!(returns(&folded), returns(&p));
        assert_eq!(
            count(&folded, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )),
            usize::from(change)
        );
    }
}

#[test]
fn reads_the_low_word_of_a_fixed_natural_once() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let limit = b.constant(Class::Word, 3);
        let input = b.natural(&((BigUint::from(1u8) << 80) + BigUint::from(7u8)));
        let answer = b.loop_(&[zero, zero, input], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], limit);
            b.exit_if(done, |b| b.break_(&[state[1]]));
            let word = b.convert(Class::Word, state[2]);
            let sum = b.binary(Binary::Add, state[1], word);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next, sum, state[2]]);
        });
        b.ret(&answer);
    });
    p.bind_word(WordWidth::new(64)).unwrap();
    let folded = super::index_sums::index_sums(&p, 64).unwrap();
    assert_eq!(returns(&folded), returns(&p));
    let body = folded.function(main).body().unwrap();
    assert!(
        folded
            .ops(body)
            .iter()
            .any(|op| matches!(op, Op::Convert {value} if folded.class(*value) == Class::Natural))
    );
}

#[test]
fn unchanged_loop_inputs_expose_a_shared_product() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let x = unknown(b, Class::Word, 3);
        let y = unknown(b, Class::Word, 5);
        let initial = b.binary(Binary::Mul, x, y);
        let zero = b.constant(Class::Word, 0);
        let sum = b.loop_(&[zero, x, initial], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], y);
            b.exit_if(done, |b| b.break_(&[state[2]]));
            let term = b.binary(Binary::Mul, state[1], y);
            let sum = b.binary(Binary::Add, state[2], term);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next, state[1], sum]);
        });
        b.ret(&sum);
    });
    let optimized = legalized(&p, 64, false);
    assert_eq!(returns(&optimized), BigUint::from(90u8));
    assert_eq!(
        count(&optimized, |op| matches!(
            op,
            Op::Binary {
                op: Binary::Mul,
                ..
            }
        )),
        1
    );
}

/// Where division is a routine, a number below twice a constant divisor is
/// divided by one comparison. One that may reach twice it keeps the
/// division, as does every number where division is an instruction.
#[test]
fn divides_below_twice_the_divisor_by_comparing() {
    for (most, software, divides) in [
        (200, true, false),
        (509, true, false),
        (510, true, true),
        (509, false, true),
    ] {
        for op in [Binary::Div, Binary::Mod] {
            for x in [0, 254, 255, 300, most].into_iter().filter(|&x| x <= most) {
                let class = Class::Bounded(Bounds::new(0, Some(most)));
                let (mut p, main) = test_support::program("main");
                p.define(main, |b, _| {
                    let value = unknown(b, class, x);
                    let divisor = b.constant(class, 255);
                    let held = b.binary_at(class, op, value, divisor);
                    let answer = b.convert(Class::Word, held);
                    b.ret(&[answer]);
                });
                let optimized = legalized(&p, 0, software);
                let expected = if op == Binary::Div { x / 255 } else { x % 255 };
                assert_eq!(
                    returns(&optimized),
                    BigUint::from(expected),
                    "{op:?} of {x}"
                );
                let left = count(
                    &optimized,
                    |found| matches!(found, Op::Binary { op: kept, .. } if *kept == op),
                );
                assert_eq!(left == 1, divides, "{op:?} of {x} below {most}");
            }
        }
    }
}

#[test]
fn products_share_across_lower_bounds_but_keep_different_widths() {
    for (high, expected) in [(255, 1), (65535, 2)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let x = b.constant(Class::fixed(4), 3);
            let y = b.constant(Class::fixed(4), 5);
            let first = b.binary_at(Class::fixed(8), Binary::Mul, x, y);
            let range = Class::Bounded(Bounds::new(2, Some(high)));
            let second = b.binary_at(range, Binary::Mul, x, y);
            let sum = b.binary_at(Class::Word, Binary::Add, first, second);
            b.ret(&[sum]);
        });
        let shared = super::common::common(p);
        assert_eq!(returns(&shared), BigUint::from(30u8));
        assert_eq!(
            count(&shared, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )),
            expected
        );
    }
}

/// A term lowered again for a sum is given the sum's range, as `i + n` is
/// for `i + n + 1`: the same sum, held in as many bits.
#[test]
fn sums_share_across_ranges_of_one_width_but_keep_different_widths() {
    for (high, expected) in [(200, 2), (65535, 3)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let x = b.constant(Class::fixed(4), 3);
            let y = b.constant(Class::fixed(4), 5);
            let first = b.binary_at(Class::fixed(8), Binary::Add, x, y);
            let range = Class::Bounded(Bounds::new(2, Some(high)));
            let second = b.binary_at(range, Binary::Add, x, y);
            let sum = b.binary_at(Class::Word, Binary::Add, first, second);
            b.ret(&[sum]);
        });
        let shared = super::common::common(p);
        assert_eq!(returns(&shared), BigUint::from(16u8));
        assert_eq!(
            count(&shared, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            )),
            expected
        );
    }
}

#[test]
fn cancels_matching_offsets_only_when_both_sums_fit() {
    for (left, right, adds) in [(128, 128, 0), (128, 127, 2), (129, 129, 2)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let small = Class::fixed(7);
            let byte = Class::fixed(8);
            let x = unknown(b, small, 1);
            let y = unknown(b, small, 2);
            let left_offset = b.constant(byte, left);
            let right_offset = b.constant(byte, right);
            let first = b.binary_at(byte, Binary::Add, x, left_offset);
            let second = b.binary_at(byte, Binary::Add, right_offset, y);
            let less = b.compare(Relation::Less, first, second);
            b.ret(&[less]);
        });
        let held = settled(&p);
        assert_eq!(
            count(&held, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Add,
                    ..
                }
            )),
            adds
        );
    }
}

/// `if x < 10 then x else other`, a word.
fn held_under(other: impl Fn(&mut super::Builder, ValueId) -> ValueId) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let x = unknown(b, Class::Word, 3);
        let ten = b.constant(Class::Word, 10);
        let test = b.compare(Relation::Less, x, ten);
        let held = b.if_(
            test,
            &[Class::Word],
            |b| b.yield_(&[x]),
            |b| {
                let answer = other(b, x);
                b.yield_(&[answer]);
            },
        )[0];
        b.ret(&[held]);
    });
    p
}

fn branch_classes(p: &Program) -> Vec<Class> {
    let body = p.function(p.entry()).body().expect("a body");
    p.walk_within(body)
        .filter(|(op, _)| is_if(op))
        .flat_map(|(_, results)| results.iter().map(|&result| p.class(result)))
        .collect()
}

/// Both arms answer less than ten, so the branch's result is held so.
#[test]
fn narrows_a_branch_result_to_what_its_arms_answer() {
    let p = held_under(|b, _| b.constant(Class::Word, 3));
    let narrowed = super::branch_bounds::narrow_branches(&p, 16).expect("a narrower result");
    assert_eq!(returns(&narrowed), returns(&p));
    let bounds = Bounds::new(0, Some(9));
    assert_eq!(branch_classes(&narrowed), [Class::Bounded(bounds)]);
}

/// `if (x < 10) == 0 then 3 else x` answers less than ten too, and with
/// its arms the other way round, `x` past the test, nothing is bounded.
#[test]
fn narrows_under_a_test_found_not_to_hold() {
    for (bounded, classes) in [(true, vec![up_to(9)]), (false, vec![])] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let x = unknown(b, Class::Word, 3);
            let [zero, three, ten] = [0, 3, 10].map(|value| b.constant(Class::Word, value));
            let under = b.compare(Relation::Less, x, ten);
            let past = b.compare(Relation::Equal, under, zero);
            let arms = if bounded { [three, x] } else { [x, three] };
            let word = [Class::Word];
            let held = b.if_(
                past,
                &word,
                |b| b.yield_(&arms[..1]),
                |b| b.yield_(&arms[1..]),
            );
            b.ret(&held);
        });
        let narrowed = super::branch_bounds::narrow_branches(&p, 16);
        let found = narrowed.map_or(vec![], |narrowed| branch_classes(&narrowed));
        assert_eq!(found, classes);
    }
}

/// An arm that answers `x` past the test bounds nothing, so the branch's
/// result stays a word.
#[test]
fn keeps_a_branch_result_an_arm_does_not_bound() {
    let p = held_under(|_, x| x);
    assert!(super::branch_bounds::narrow_branches(&p, 16).is_none());
}

/// An arm answering a constant past what a 32-bit word holds bounds the
/// result only where a word holds it: there the bound is wider than the
/// word, not narrower.
#[test]
fn keeps_a_branch_result_a_word_past_the_word() {
    let past = 5_000_000_000;
    let p = held_under(|b, _| b.constant(Class::Word, past));
    assert!(super::branch_bounds::narrow_branches(&p, 32).is_none());
    let narrowed = super::branch_bounds::narrow_branches(&p, 64).expect("a narrower result");
    assert_eq!(branch_classes(&narrowed), [up_to(past)]);
}

/// A loop over one word from `start`, continuing with what `step` gives
/// where the test `going` writes is as it says and answering the word
/// where it is not.
fn counted(
    start: u64,
    going: impl Fn(&mut super::Builder, ValueId) -> (ValueId, bool),
    step: impl Fn(&mut super::Builder, ValueId) -> ValueId,
) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let start = b.constant(Class::Word, start);
        let ended = b.loop_(&[start], &[Class::Word], |b, state| {
            let count = state[0];
            let (test, held) = going(b, count);
            let go = |b: &mut super::Builder| {
                let next = step(b, count);
                b.continue_(&[next]);
            };
            let answer_it = |b: &mut super::Builder| b.yield_(&[count]);
            let answer = if held {
                b.if_(test, &[Class::Word], go, answer_it)
            } else {
                b.if_(test, &[Class::Word], answer_it, go)
            }[0];
            b.break_(&[answer]);
        })[0];
        b.ret(&[ended]);
    });
    p
}

fn loop_classes(p: &Program) -> Vec<Class> {
    let body = p.function(p.entry()).body().expect("a body");
    p.walk_within(body)
        .filter_map(|(op, _)| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .flat_map(|body| {
            p.values(p.region(body).params)
                .iter()
                .map(|&param| p.class(param))
        })
        .collect()
}

fn not_zero(b: &mut super::Builder, count: ValueId) -> (ValueId, bool) {
    let zero = b.constant(Class::Word, 0);
    (b.compare(Relation::Equal, count, zero), false)
}

fn by(op: Binary, amount: u64) -> impl Fn(&mut super::Builder, ValueId) -> ValueId {
    move |b, count| {
        let amount = b.constant(Class::Word, amount);
        b.binary(op, count, amount)
    }
}

fn below(limit: u64) -> impl Fn(&mut super::Builder, ValueId) -> (ValueId, bool) {
    move |b, count| {
        let limit = b.constant(Class::Word, limit);
        (b.compare(Relation::Less, count, limit), true)
    }
}

fn narrowed_loop(p: &Program) -> Vec<Class> {
    let narrowed = super::branch_bounds::narrow_branches(p, 16).expect("a narrower loop");
    assert_eq!(returns(&narrowed), returns(p));
    loop_classes(&narrowed)
}

const fn up_to(high: u64) -> Class {
    Class::Bounded(Bounds::new(0, Some(high)))
}

/// A count down from at most 200 by one, going on only while it is not
/// zero, as `Nat.times` and a list's walk count, is at most 200.
#[test]
fn narrows_a_count_down_to_its_start() {
    let p = counted(200, not_zero, by(Binary::Sub, 1));
    assert_eq!(narrowed_loop(&p), [up_to(200)]);
}

/// A count up from zero by one, going on only while it is below 7, is at
/// most 7.
#[test]
fn narrows_a_count_up_to_its_bound() {
    let p = counted(0, below(7), by(Binary::Add, 1));
    assert_eq!(narrowed_loop(&p), [up_to(7)]);
}

/// A count up from 5 by one beside a count down from at most 200 to zero
/// keeps their sum, so is at most 205, and its first value starts the
/// loop in that class, not converted to it.
#[test]
fn narrows_a_count_up_beside_one_down_to_their_sum() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let left = b.constant(Class::Word, 200);
        let at = b.constant(Class::Word, 5);
        let ended = b.loop_(&[left, at], &[Class::Word], |b, state| {
            let [left, at] = [state[0], state[1]];
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, left, zero);
            let answer = b.if_(
                done,
                &[Class::Word],
                |b| b.yield_(&[at]),
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let less = b.binary(Binary::Sub, left, one);
                    let more = b.binary(Binary::Add, at, one);
                    b.continue_(&[less, more]);
                },
            );
            b.break_(&answer);
        })[0];
        b.ret(&[ended]);
    });
    let narrowed = super::branch_bounds::narrow_branches(&p, 16).expect("a narrower loop");
    assert_eq!(returns(&narrowed), returns(&p));
    assert_eq!(loop_classes(&narrowed), [up_to(200), up_to(205)]);
    let starts_converted = narrowed
        .walk(narrowed.function(narrowed.entry()).body().expect("a body"))
        .any(|(op, _)| matches!(op, Op::Convert { .. }));
    assert!(
        !starts_converted,
        "constant starts are written in the class"
    );
}

/// A value a loop passes on unchanged, beside a count down from 200 to
/// zero, is at most what it starts as, here 3 or 7, so the loop holds it
/// in that class.
#[test]
fn narrows_a_value_a_loop_passes_on_unchanged() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let left = b.constant(Class::Word, 200);
        let [one, two] = [1, 2].map(|number| b.constant(Class::Word, number));
        let smaller = b.compare(Relation::Less, one, two);
        let limit = b.if_(
            smaller,
            &[Class::Word],
            |b| {
                let three = b.constant(Class::Word, 3);
                b.yield_(&[three]);
            },
            |b| {
                let seven = b.constant(Class::Word, 7);
                b.yield_(&[seven]);
            },
        )[0];
        let ended = b.loop_(&[left, limit], &[Class::Word], |b, state| {
            let [left, limit] = [state[0], state[1]];
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, left, zero);
            let answer = b.if_(
                done,
                &[Class::Word],
                |b| b.yield_(&[limit]),
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let less = b.binary(Binary::Sub, left, one);
                    b.continue_(&[less, limit]);
                },
            );
            b.break_(&answer);
        })[0];
        b.ret(&[ended]);
    });
    let narrowed = super::branch_bounds::narrow_branches(&p, 16).expect("a narrower loop");
    assert_eq!(returns(&narrowed), returns(&p));
    assert_eq!(loop_classes(&narrowed), [up_to(200), up_to(7)]);
}

/// A count down by two is not one the rules know, so it stays a word.
#[test]
fn keeps_a_count_by_two_a_word() {
    let p = counted(200, not_zero, by(Binary::Sub, 2));
    assert!(super::branch_bounds::narrow_branches(&p, 16).is_none());
}

/// Bytes `0x34, 0x12` read one at a time and joined little-endian, with a
/// store of `stored` between the two reads when it is `Some`.
fn joined_bytes(stored: Option<u64>) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let table = b.data(&[0x34, 0x12]);
        let at = b.address_of(table);
        let low = b.load_as(Width::Byte, at, Offset::Bytes(0), byte);
        if let Some(stored) = stored {
            let value = b.constant(byte, stored);
            b.store(Width::Byte, at, Offset::Bytes(1), value);
        }
        let high = b.load_as(Width::Byte, at, Offset::Bytes(1), byte);
        let wide = Class::Bounded(Bounds::new(0, Some(0xFF00)));
        let shifted = b.shift(wide, super::Direction::Up, high, 8);
        let word = Class::Bounded(Bounds::new(0, Some(0xFFFF)));
        let joined = b.binary_at(word, Binary::Or, low, shifted);
        b.ret(&[joined]);
    });
    p
}

const fn little_endian(widest: u16) -> super::Reads {
    super::Reads {
        widest,
        swapped: false,
    }
}

/// Two adjacent bytes joined little-endian are one 16-bit read, and the
/// bytes' reads go.
#[test]
fn reads_two_joined_bytes_as_a_word() {
    let p = joined_bytes(None);
    let joined = super::join_loads(&p, little_endian(16)).expect("a joined read");
    assert_eq!(returns(&joined), BigUint::from(0x1234_u32));
    let joined = super::prune::prune(joined);
    let reads: Vec<Width> = joined
        .walk(joined.function(joined.entry()).body().expect("a body"))
        .filter_map(|(op, _)| match *op {
            Op::Load { width, .. } => Some(width),
            _ => None,
        })
        .collect();
    assert_eq!(reads, [Width::Bits16]);
}

/// A store between the two reads may change the second byte, so they stay
/// two reads.
#[test]
fn keeps_bytes_a_store_comes_between() {
    assert!(super::join_loads(&joined_bytes(Some(0x56)), little_endian(16)).is_none());
}

/// Bytes `0x99, 0x78, 0x56, 0x34, 0x12` read one at a time from `1 + k`
/// past the table's start, for `k` from `order`, each address worked out on
/// its own, and joined little-endian in a 64-bit word.
fn joined_word(order: [u64; 4]) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let table = b.data(&[0x99, 0x78, 0x56, 0x34, 0x12]);
        let at = b.address_of(table);
        let start = b.convert(Class::Word, at);
        let one = b.constant(Class::Word, 1);
        let mut joined = None;
        for (k, past) in order.into_iter().enumerate() {
            let past = b.constant(Class::Word, past);
            let index = b.binary(Binary::Add, one, past);
            let address = b.binary(Binary::Add, start, index);
            let address = b.convert(Class::Address, address);
            let read = b.load_as(Width::Byte, address, Offset::Bytes(0), byte);
            let shifted = if k == 0 {
                b.convert(Class::Word, read)
            } else {
                let by = 8 * u16::try_from(k).expect("a small k");
                b.shift(Class::Word, super::Direction::Up, read, by)
            };
            joined = Some(joined.map_or(shifted, |joined| b.binary(Binary::Or, joined, shifted)));
        }
        b.ret(&[joined.expect("four bytes")]);
    });
    p.bind_word(WordWidth::new(64)).expect("an unbound word");
    p
}

/// The widths of the reads left in `p`'s entry.
fn reads(p: &Program) -> Vec<Width> {
    p.walk(p.function(p.entry()).body().expect("a body"))
        .filter_map(|(op, _)| match *op {
            Op::Load { width, .. } => Some(width),
            _ => None,
        })
        .collect()
}

/// Four bytes read through addresses summed apart, each one past the last,
/// are one 32-bit read where the target reads one.
#[test]
fn reads_four_adjacent_bytes_as_a_word() {
    let p = joined_word([0, 1, 2, 3]);
    assert_eq!(returns(&p), BigUint::from(0x1234_5678_u32));
    let joined = super::join_loads(&p, little_endian(64)).expect("a joined read");
    assert_eq!(returns(&joined), returns(&p));
    assert_eq!(reads(&super::prune::prune(joined)), [Width::Bits32]);
    let halves = super::join_loads(&p, little_endian(16)).expect("a joined read");
    assert_eq!(returns(&halves), returns(&p));
    assert_eq!(reads(&super::prune::prune(halves)).len(), 3);
}

/// Bytes joined with the last one lowest are the word at the first with its
/// bytes swapped, where the target swaps them.
#[test]
fn swaps_a_word_joined_with_its_last_byte_lowest() {
    let p = joined_word([3, 2, 1, 0]);
    assert_eq!(returns(&p), BigUint::from(0x7856_3412_u32));
    assert!(super::join_loads(&p, little_endian(64)).is_none());
    for (widest, left) in [(64, 1), (16, 3)] {
        let swapped = super::Reads {
            widest,
            swapped: true,
        };
        let joined = super::join_loads(&p, swapped).expect("a joined read");
        assert_eq!(returns(&joined), returns(&p));
        assert_eq!(reads(&super::prune::prune(joined)).len(), left);
    }
}

/// Bytes read out of order are not the word at the first.
#[test]
fn keeps_bytes_read_out_of_order() {
    let p = joined_word([0, 1, 3, 2]);
    assert_eq!(returns(&p), BigUint::from(0x3412_5678_u32));
    let joined = super::join_loads(&p, little_endian(64)).map_or(p, super::prune::prune);
    assert_eq!(returns(&joined), BigUint::from(0x3412_5678_u32));
    assert!(!reads(&joined).contains(&Width::Bits32));
}

/// Two bytes read from a table, the table released, and the bytes then
/// combined by `op`.
fn read_then_released(op: Binary) -> Program {
    let (mut p, main) = test_support::program("main");
    let release = p.declare("nat.release", &[Class::Address], &[]);
    p.define(release, |b, _| b.ret(&[]));
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let table = b.data(&[40, 21]);
        let at = b.address_of(table);
        let left = b.load_as(Width::Byte, at, Offset::Bytes(0), byte);
        let right = b.load_as(Width::Byte, at, Offset::Bytes(1), byte);
        b.call(release, &[at]);
        let combined = b.binary_at(Class::Word, op, left, right);
        b.ret(&[combined]);
    });
    p
}

/// Where the call to release the table is, counted in instructions.
fn released_at(p: &Program) -> usize {
    p.walk(p.function(p.entry()).body().expect("a body"))
        .position(|(op, _)| matches!(op, Op::Call { .. }))
        .expect("a release")
}

/// A release waits past a sum of what was read through what it gives up,
/// so the sum may read the memory where it lies and only it is kept
/// across the call.
#[test]
fn releases_after_a_sum_of_what_was_read() {
    let p = read_then_released(Binary::Add);
    let late = super::late_releases(&p).expect("a release that waits");
    assert_eq!(returns(&late), BigUint::from(61_u32));
    assert_eq!(released_at(&late), released_at(&p) + 1);
}

/// A product reads its operands no differently after the call, so the
/// release stays where it is.
#[test]
fn releases_before_a_product() {
    assert!(super::late_releases(&read_then_released(Binary::Mul)).is_none());
}

/// A release waits past a difference that cannot fall below zero, and over
/// a conversion that reads nothing from the memory, to the last
/// instruction that reads what was read from it for the last time.
#[test]
fn releases_after_a_difference_and_what_follows_it() {
    let (mut p, main) = test_support::program("main");
    let release = p.declare("nat.release", &[Class::Address], &[]);
    p.define(release, |b, _| b.ret(&[]));
    p.define(main, |b, _| {
        let byte = Class::fixed(8);
        let table = b.data(&[40, 21, 7]);
        let at = b.address_of(table);
        let left = b.load_as(Width::Byte, at, Offset::Bytes(0), byte);
        let right = b.load_as(Width::Byte, at, Offset::Bytes(1), byte);
        let other = b.load_as(Width::Byte, at, Offset::Bytes(2), byte);
        b.call(release, &[at]);
        let above = Class::Bounded(Bounds::new(256, Some(511)));
        let high = b.constant(Class::fixed(9), 256);
        let whole = b.binary_at(above, Binary::Add, left, high);
        let difference = b.binary_at(Class::fixed(9), Binary::Monus, whole, right);
        let low = b.convert(byte, difference);
        let mixed = b.binary_at(byte, Binary::Xor, low, other);
        b.ret(&[mixed]);
    });
    let late = super::late_releases(&p).expect("a release that waits");
    assert_eq!(returns(&late), BigUint::from(0x13_u32 ^ 0x07));
    // The constant 256 comes before the release too.
    assert_eq!(released_at(&late), released_at(&p) + 5);
}

/// `count` clamped as a read's count is, `if 4 < count then 0 else count`,
/// and the clamp asked whether it is `asked`; with `also`, the clamp is
/// added to the answer too, so the test is not its only reader.
fn clamped(count: u64, asked: u64, also: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let count = unknown(b, Class::Word, count);
        let four = b.constant(Class::Word, 4);
        let over = b.compare(Relation::Less, four, count);
        let range = Class::Bounded(Bounds::new(0, Some(4)));
        let clamp = b.if_(
            over,
            &[range],
            |b| {
                let zero = b.constant(range, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let held = b.convert(range, count);
                b.yield_(&[held]);
            },
        )[0];
        let asked = b.constant(range, asked);
        let is = b.compare(Relation::Equal, clamp, asked);
        let answer = if also {
            b.binary(Binary::Add, is, clamp)
        } else {
            is
        };
        b.ret(&[answer]);
    });
    p
}

const fn is_less(op: &Op) -> bool {
    matches!(
        *op,
        Op::Compare {
            relation: Relation::Less,
            ..
        }
    )
}

/// The clamp answers 0 where `4 < count`, and the count is not 4 there,
/// so whether the clamp is 4 is whether the count is: the clamp goes.
#[test]
fn asks_a_clamped_count_of_the_count() {
    for (given, answer) in [(4, 1u8), (3, 0), (0, 0), (5, 0), (300, 0)] {
        let held = settled(&clamped(given, 4, false));
        assert_eq!(count(&held, is_less), 0, "no clamp for {given}");
        assert_eq!(returns(&held), BigUint::from(answer));
    }
    for (given, answer) in [(2, 1u8), (4, 0), (6, 0)] {
        let held = settled(&clamped(given, 2, false));
        assert_eq!(count(&held, is_less), 0, "no clamp asking 2 of {given}");
        assert_eq!(returns(&held), BigUint::from(answer));
    }
}

/// Asking 0, which the clamp answers past four too, or a clamp read again,
/// keeps the clamp.
#[test]
fn keeps_a_clamp_asked_what_it_answers_or_read_again() {
    for given in [0, 7] {
        let held = settled(&clamped(given, 0, false));
        assert_eq!(count(&held, is_less), 1);
        assert_eq!(returns(&held), BigUint::from(1u8));
    }
    let held = settled(&clamped(4, 4, true));
    assert_eq!(count(&held, is_less), 1);
    assert_eq!(returns(&held), BigUint::from(5u8));
}

/// One where `first[0] < first[1]` and `second[0] <= second[1]`, as a
/// test of both is lowered, a branch answering a branch, and zero where not.
fn both(b: &mut super::Builder, first: [ValueId; 2], second: [ValueId; 2]) -> ValueId {
    let (no, yes) = (b.constant(BIT, 0), b.constant(BIT, 1));
    let before = b.compare(Relation::Less, first[0], first[1]);
    b.if_(
        before,
        &[BIT],
        |b| {
            let short = b.compare(Relation::Less, second[1], second[0]);
            let room = b.if_(short, &[BIT], |b| b.yield_(&[no]), |b| b.yield_(&[yes]));
            b.yield_(&room);
        },
        |b| b.yield_(&[no]),
    )[0]
}

const SMALL: Class = Class::Bounded(Bounds::new(0, Some(1000)));

const SUMMED: Class = Class::Bounded(Bounds::new(0, Some(1010)));

/// Reads `at + read` of `len` where `at < 50 & at + 4 <= len` held: the
/// test of the read is answered for every read within the four.
fn window(len: u64, at: u64, read: u64) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let (len, at, end) = (
            unknown(b, SMALL, len),
            unknown(b, SMALL, at),
            unknown(b, SMALL, 50),
        );
        let four = b.constant(SMALL, 4);
        let reach = b.binary_at(SUMMED, Binary::Add, at, four);
        let no = b.constant(BIT, 0);
        let room = both(b, [at, end], [reach, len]);
        let none = b.compare(Relation::Equal, room, no);
        let result = b.if_(
            none,
            &[Class::Word],
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let byte = read_within(b, at, read, len);
                b.yield_(&[byte]);
            },
        )[0];
        b.ret(&[result]);
    });
    p
}

/// `at + read` where it is below `len`, and 999 where not.
fn read_within(b: &mut super::Builder, at: ValueId, read: u64, len: ValueId) -> ValueId {
    let read = b.constant(SMALL, read);
    let at = b.binary_at(SUMMED, Binary::Add, at, read);
    let within = b.compare(Relation::Less, at, len);
    let missed = b.constant(SUMMED, 999);
    let byte = b.if_(
        within,
        &[SUMMED],
        |b| b.yield_(&[at]),
        |b| b.yield_(&[missed]),
    );
    b.convert(Class::Word, byte[0])
}

#[test]
fn a_sum_guarded_by_a_larger_sum_reads_within_the_window() {
    for (len, at) in [(10, 3), (10, 6), (10, 7), (3, 0), (100, 60)] {
        let compares = |read| {
            let source = window(len, at, read);
            let held = simplified(&source);
            let held = super::prune::prune(held);
            assert_eq!(returns(&held), returns(&source), "{len} {at} {read}");
            count(&held, |op| matches!(op, Op::Compare { .. }))
        };
        // `at + 3 < len` follows from `at + 4 <= len`; `at + 4 < len` does not.
        assert_eq!(compares(3) + 1, compares(4), "{len} {at}");
    }
}

/// Reads `at + read` of a length held as a word where `at < 50` and
/// `at + 4 <= len` held, the guard testing the length converted to
/// [`SMALL`] where `narrowed` and the read testing the other.
fn window_of_a_word(len: u64, at: u64, read: u64, narrowed: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let (word, at, end) = (
            unknown(b, Class::Word, len),
            unknown(b, SMALL, at),
            unknown(b, SMALL, 50),
        );
        let small = b.convert(SMALL, word);
        let (guarded, read_of) = if narrowed {
            (small, word)
        } else {
            (word, small)
        };
        let four = b.constant(SMALL, 4);
        let reach = b.binary_at(SUMMED, Binary::Add, at, four);
        let no = b.constant(BIT, 0);
        let room = both(b, [at, end], [reach, guarded]);
        let none = b.compare(Relation::Equal, room, no);
        let result = b.if_(
            none,
            &[Class::Word],
            |b| {
                let zero = b.constant(Class::Word, 0);
                b.yield_(&[zero]);
            },
            |b| {
                let byte = read_within(b, at, read, read_of);
                b.yield_(&[byte]);
            },
        )[0];
        b.ret(&[result]);
    });
    p
}

#[test]
fn a_guard_of_a_narrowed_length_bounds_the_length() {
    for (len, at) in [(10, 3), (10, 6), (10, 7), (3, 0), (100, 60)] {
        let compares = |read, narrowed| {
            let source = window_of_a_word(len, at, read, narrowed);
            let held = simplified(&source);
            let held = super::prune::prune(held);
            assert_eq!(returns(&held), returns(&source), "{len} {at} {read}");
            count(&held, |op| matches!(op, Op::Compare { .. }))
        };
        // The length's low bits are no more than it, so what bounds them
        // from below bounds it: `at + 3 < len` is answered.
        assert_eq!(compares(3, true) + 1, compares(4, true), "{len} {at}");
        // What bounds the length says nothing of a conversion read as its
        // low bits, so the read of them is tested.
        assert_eq!(compares(3, false), compares(4, false), "{len} {at}");
    }
}

/// Whether the low bits of a length held as a word, or of another number
/// equal to it where `other`, are below the length once less `taken`.
fn less_a_number(len: u64, taken: u64, other: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let whole = unknown(b, Class::Word, len);
        let from = if other {
            unknown(b, SMALL, len)
        } else {
            b.convert(SMALL, whole)
        };
        let taken = b.constant(SMALL, taken);
        let less = b.binary_at(SMALL, Binary::Sub, from, taken);
        let below = b.compare(Relation::Less, less, whole);
        b.ret(&[below]);
    });
    p
}

#[test]
fn a_length_less_a_number_is_below_the_length() {
    for (len, taken) in [(10, 1), (10, 7), (3, 3)] {
        for other in [false, true] {
            let source = less_a_number(len, taken, other);
            let held = simplified(&source);
            let held = super::prune::prune(held);
            assert_eq!(returns(&held), returns(&source), "{len} {taken}");
            let compares = count(&held, |op| matches!(op, Op::Compare { .. }));
            assert_eq!(compares, usize::from(other), "{len} {taken}");
        }
    }
}

/// Each arm makes its own constant. A different number must still be
/// tested, even though it has the same class.
fn repeated_test(value: u64, again: u64, reverse: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let x = unknown(b, Class::Word, value);
        let limit = b.constant(Class::Word, 5);
        let small = b.compare(Relation::Less, x, limit);
        let result = b.if_(
            small,
            &[Class::Word],
            |b| {
                let other = b.constant(Class::Word, again);
                let answer = b.compare(Relation::Less, x, other);
                b.yield_(&[answer]);
            },
            |b| {
                let other = b.constant(Class::Word, again);
                let answer = if reverse {
                    b.compare(Relation::Less, other, x)
                } else {
                    b.compare(Relation::Less, x, other)
                };
                b.yield_(&[answer]);
            },
        );
        b.ret(&result);
    });
    p
}

#[test]
fn guards_recognize_another_copy_of_a_constant() {
    for value in [3, 4, 5, 6] {
        for (again, reverse, expected) in [(5, false, 1), (5, true, 2), (4, false, 3)] {
            let source = repeated_test(value, again, reverse);
            let held = super::prune::prune(simplified(&source));
            assert_eq!(returns(&held), returns(&source));
            assert_eq!(
                count(&held, |op| matches!(op, Op::Compare { .. })),
                expected
            );
        }
    }
}

/// Under `at + by < 10`, whether a sum worked out there is below ten too:
/// `at + by` again where `repeated`, and `at + 6` where not, held at `again`.
fn sum_worked_out_again(at: u64, by: u64, repeated: bool, again: Class) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let [at, by, six, len] = [at, by, 6, 10].map(|number| unknown(b, SMALL, number));
        let reach = b.binary_at(SUMMED, Binary::Add, at, by);
        let within = b.compare(Relation::Less, reach, len);
        let result = b.if_(
            within,
            &[Class::Word],
            |b| {
                let more = if repeated { by } else { six };
                let reach = b.binary_at(again, Binary::Add, at, more);
                let within = b.compare(Relation::Less, reach, len);
                let within = b.convert(Class::Word, within);
                b.yield_(&[within]);
            },
            |b| {
                let missed = b.constant(Class::Word, 7);
                b.yield_(&[missed]);
            },
        );
        b.ret(&result);
    });
    p
}

/// How many comparisons [`sum_worked_out_again`] is left without.
fn answered(at: u64, by: u64, repeated: bool, again: Class) -> usize {
    let source = sum_worked_out_again(at, by, repeated, again);
    let held = simplified(&source);
    let held = super::prune::prune(held);
    assert_eq!(returns(&held), returns(&source), "{at} {by}");
    count(&source, |op| matches!(op, Op::Compare { .. }))
        - count(&held, |op| matches!(op, Op::Compare { .. }))
}

#[test]
fn a_sum_worked_out_again_is_the_sum_a_guard_compared() {
    // The second class is a bit wider than the first.
    for again in [SUMMED, Class::fixed(11)] {
        for (at, by) in [(3, 4), (6, 2), (6, 4), (50, 50)] {
            let [other, same] = [false, true].map(|repeated| answered(at, by, repeated, again));
            assert_eq!(same, other + 1, "{at} {by}");
        }
    }
}

/// A sum held as a word may have wrapped, so it is not the sum compared.
#[test]
fn a_sum_that_may_wrap_is_not_the_sum_a_guard_compared() {
    let [other, same] = [false, true].map(|repeated| answered(3, 4, repeated, Class::Word));
    assert_eq!(same, other);
}

/// Three numbers taken from `from` one after another. Where `read`, what is
/// left after the first is returned too.
fn taken_in_turn(class: Class, from: u64, read: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let from = unknown(b, class, from);
        let [one, two, three] = [1, 2, 3].map(|number| b.constant(class, number));
        let first = b.binary_at(class, Binary::Sub, from, one);
        let second = b.binary_at(class, Binary::Sub, first, two);
        let last = b.binary_at(class, Binary::Sub, second, three);
        let result = if read {
            b.binary_at(class, Binary::Xor, first, last)
        } else {
            last
        };
        let result = b.convert(Class::Word, result);
        b.ret(&[result]);
    });
    p
}

#[test]
fn takes_numbers_at_once_where_nothing_reads_what_is_left_between() {
    let differences =
        |class, from, read| count(&settled(&taken_in_turn(class, from, read)), is_sub);
    // From four, a word wraps.
    for (class, from) in [(Class::Word, 40), (Class::Word, 4), (SMALL, 40)] {
        assert_eq!(differences(class, from, false), 1, "{class:?} {from}");
        assert_eq!(differences(class, from, true), 2, "{class:?} {from}");
    }
}

#[test]
fn pruning_follows_a_discarded_result_back_through_callers() {
    let (mut program, main) = Program::new("main");
    let pair = [Class::Word; 2];
    let leaf = program.declare("leaf", &[], &pair);
    program.define(leaf, |b, _| {
        let values = [7, 42].map(|n| b.constant(Class::Word, n));
        b.ret(&values);
    });
    let mut inner = leaf;
    for name in ["inner", "outer"] {
        let caller = program.declare(name, &[], &pair);
        program.define(caller, |b, _| {
            let values = b.call(inner, &[]);
            b.ret(&values);
        });
        inner = caller;
    }
    program.define(main, |b, _| {
        let values = b.call(inner, &[]);
        b.ret(&values[1..]);
    });
    let pruned = super::prune::prune(program);
    assert_eq!(returns(&pruned), BigUint::from(42_u8));
    assert_eq!(pruned.function(leaf).returns.classes().len(), 1);
}

#[test]
fn shared_zero_tests_can_drop_the_saturating_difference() {
    for at in [1, 5, 7] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let len = unknown(b, Class::Word, 5);
            let at = unknown(b, Class::Word, at);
            let rest = b.binary(Binary::Monus, len, at);
            let [x, y] = [(); 2].map(|()| {
                let zero = b.constant(Class::Word, 0);
                let empty = b.compare(Relation::Equal, rest, zero);
                arms(b, empty)
            });
            let sum = b.binary(Binary::Add, x, y);
            b.ret(&[sum]);
        });
        p.bind_word(WordWidth::new(64)).unwrap();
        let held = super::prune::prune(legalized(&p, 0, false));
        assert_eq!(returns(&held), returns(&p));
        assert_eq!(
            count(&held, |op| op.binary_inputs(Binary::Monus).is_some()),
            0
        );
    }
}
