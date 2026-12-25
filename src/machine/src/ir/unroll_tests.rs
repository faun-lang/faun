use super::test_support::{left_unread, returned};
use super::{Binary, Class, Op, Program, Relation, Termination, ValueId, unroll::unroll, validate};

/// The kinds of loop that add up squares.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sum {
    /// The number of iterations is a constant.
    Counted,
    /// The number of iterations is the result of a call.
    Asked,
    /// The number of iterations is a constant, and each one contains another
    /// loop.
    Nested,
}

/// Writes one iteration of a loop that adds up the squares of the numbers below
/// `rounds`.
fn squares(b: &mut super::Builder, state: &[ValueId], rounds: ValueId, nested: bool) {
    let [index, sum] = [state[0], state[1]];
    let done = b.compare(Relation::Equal, index, rounds);
    b.if_(
        done,
        &[],
        |b| b.break_(&[sum]),
        |b| {
            let square = b.binary(Binary::Mul, index, index);
            let square = if nested {
                b.loop_(&[square], &[Class::Word], |b, state| b.break_(&[state[0]]))[0]
            } else {
                square
            };
            let sum = b.binary(Binary::Add, sum, square);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, index, one);
            b.continue_(&[next, sum]);
        },
    );
}

fn summing(rounds: u64, sum: Sum) -> Program {
    let (mut p, main) = Program::new("main");
    let asked = p.declare("asked", &[], &[Class::Word]);
    p.define(asked, |b, _| {
        let rounds = b.constant(Class::Word, rounds);
        b.ret(&[rounds]);
    });
    p.define(main, |b, _| {
        let rounds = if sum == Sum::Asked {
            b.call_one(asked, &[])
        } else {
            b.constant(Class::Word, rounds)
        };
        let zero = b.constant(Class::Word, 0);
        let start = b.call_one(asked, &[]);
        let answer = b.loop_(&[zero, start], &[Class::Word], |b, state| {
            squares(b, state, rounds, sum == Sum::Nested);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

fn count(p: &Program, expected: impl Fn(&Op) -> bool) -> usize {
    let body = p.function(p.entry()).body().unwrap();
    p.every(body).filter(|op| expected(op)).count()
}

const fn is_loop(op: &Op) -> bool {
    matches!(op, Op::Loop { .. })
}

const fn is_product(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary {
            op: Binary::Mul,
            ..
        }
    )
}

#[test]
fn writes_out_a_loop_of_a_few_known_rounds() {
    let p = summing(5, Sum::Counted);
    let written = unroll(&p).expect("five rounds counted in constants");
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 0);
    assert_eq!(count(&written, is_product), 5);
    assert_eq!(count(&written, |op| matches!(op, Op::If { .. })), 0);
    assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
}

#[test]
fn keeps_a_loop_whose_rounds_it_cannot_count() {
    assert!(unroll(&summing(5, Sum::Asked)).is_none());
}

#[test]
fn keeps_a_loop_of_many_rounds() {
    assert!(unroll(&summing(16, Sum::Counted)).is_some());
    assert!(unroll(&summing(17, Sum::Counted)).is_none());
}

/// Builds a loop of five iterations. Each one adds its index seventy times,
/// either to the index itself or, with `summed`, to the sum so far.
fn adding(summed: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let asked = p.declare("asked", &[], &[Class::Word]);
    p.define(asked, |b, _| {
        let start = b.constant(Class::Word, 7);
        b.ret(&[start]);
    });
    p.define(main, |b, _| {
        let [zero, rounds] = [0, 5].map(|value| b.constant(Class::Word, value));
        let start = b.call_one(asked, &[]);
        let answer = b.loop_(&[zero, start], &[Class::Word], |b, state| {
            let [index, sum] = [state[0], state[1]];
            let done = b.compare(Relation::Equal, index, rounds);
            b.exit_if(done, |b| b.break_(&[sum]));
            let first = if summed { sum } else { index };
            let added = (0..70).fold(first, |last, _| b.binary(Binary::Add, last, index));
            let sum = b.binary(Binary::Add, sum, added);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, index, one);
            b.continue_(&[next, sum]);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn counts_only_the_instructions_left_to_run() {
    let folded = adding(false);
    let written = unroll(&folded).expect("every sum but one a round is of constants");
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 0);
    assert_eq!(
        returned(&written, written.entry()),
        returned(&folded, folded.entry())
    );
    assert!(unroll(&adding(true)).is_none());
}

#[test]
fn keeps_a_loop_holding_another() {
    let written = unroll(&summing(5, Sum::Nested)).expect("the inner loop, of one round");
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 1);
    assert_eq!(count(&written, is_product), 1);
}

/// On a small machine the size of the code matters more, so loops aren't
/// unrolled.
#[test]
fn keeps_loops_for_a_small_word() {
    let p = summing(5, Sum::Counted);
    assert_eq!(count(&super::optimize_lowered(&p, 16), is_loop), 1);
    assert_eq!(count(&super::optimize_lowered(&p, 64), is_loop), 0);
}

/// Builds a loop of three iterations that adds each index to a list. The result
/// is the list's second element. With `returns`, the loop returns from the
/// function itself, so no code follows it.
fn listing(returns: bool) -> Program {
    use super::test_support::BUFFERS;
    use super::{BufferPosition, BufferSlice, Exit};
    let (mut p, main) = super::test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let empty = b.buffer_empty(BUFFERS, shape);
        let [zero, one, three] = [0, 1, 3].map(|value| b.constant(Class::Word, value));
        let results: &[Class] = if returns { &[] } else { &[Class::Word] };
        let last = b.loop_(&[empty, zero, zero], results, |b, state| {
            let done = b.compare(Relation::Equal, state[2], three);
            b.exit_if(done, |b| {
                let at = b.binary(Binary::Add, state[1], one);
                let at = BufferPosition::new(state[0], at);
                let read = b.buffer_field(Class::Word, shape, at, 0);
                let exit = if returns { Exit::Return } else { Exit::Break };
                b.leave(exit, &[read]);
            });
            let list = BufferSlice::new(state[0], state[1], state[2]);
            let [buffer, start] = b.buffer_append(list, shape, &[state[2]]);
            let length = b.binary(Binary::Add, state[2], one);
            b.continue_(&[buffer, start, length]);
        });
        if !returns {
            b.ret(&last);
        }
    });
    validate(&p).unwrap();
    p
}

#[test]
fn writes_out_a_loop_adding_to_a_list() {
    for returns in [false, true] {
        let p = listing(returns);
        let written = unroll(&p).unwrap();
        validate(&written).unwrap();
        let appends = count(&written, |op| matches!(op, Op::BufferAppend { .. }));
        assert_eq!((count(&written, is_loop), appends), (0, 3));
        assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
    }
}

/// Builds a list of three numbers in a loop and then adds a fourth at the end,
/// or at the front if `front` is set. The result combines the first and the
/// last element.
fn building_round(front: bool) -> Program {
    use super::test_support::BUFFERS;
    use super::{BufferPosition, BufferSlice};
    let (mut p, main) = super::test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let empty = b.buffer_empty(BUFFERS, shape);
        let [zero, one, three, nine] = [0, 1, 3, 9].map(|value| b.constant(Class::Word, value));
        let state = [empty, zero, zero];
        let classes = [Class::Buffer(BUFFERS), Class::Word];
        let built = b.loop_(&state, &classes, |b, state| {
            let done = b.compare(Relation::Equal, state[2], three);
            b.exit_if(done, |b| b.break_(&state[..2]));
            let list = BufferSlice::new(state[0], state[1], state[2]);
            let [buffer, start] = b.buffer_append(list, shape, &[state[2]]);
            let length = b.binary(Binary::Add, state[2], one);
            b.continue_(&[buffer, start, length]);
        });
        let list = BufferSlice::new(built[0], built[1], three);
        let [buffer, start] = if front {
            b.buffer_push(list, shape, &[nine])
        } else {
            b.buffer_append(list, shape, &[nine])
        };
        let end = b.binary(Binary::Add, start, three);
        let [first, fourth] = [start, end]
            .map(|at| b.buffer_field(Class::Word, shape, BufferPosition::new(buffer, at), 0));
        let ten = b.constant(Class::Word, 10);
        let first = b.binary(Binary::Mul, first, ten);
        let sum = b.binary(Binary::Add, first, fourth);
        b.release(buffer);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

/// A loop with a known count can leave room at the front of its list for
/// elements that are added there later.
#[test]
fn leaves_the_loop_of_a_list_more_is_put_in_front_of() {
    assert!(unroll(&building_round(true)).is_none());
    let after = building_round(false);
    let written = unroll(&after).unwrap();
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 0);
    assert_eq!(
        returned(&written, written.entry()),
        returned(&after, after.entry())
    );
}

/// Builds a search for the first of four numbers that equals `sought`.
///
/// Each number is computed from the index alone or, with `asked`, from a value
/// that isn't a constant. The result is the index, or four if none matches.
fn searching(sought: u64, asked: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let ask = p.declare("ask", &[Class::Word], &[Class::Word]);
    p.define(ask, |b, params| b.ret(&[params[0]]));
    p.define(main, |b, _| {
        let [zero, one, four, sought] =
            [0, 1, 4, sought].map(|value| b.constant(Class::Word, value));
        let sought = b.call_one(ask, &[sought]);
        let start = b.call_one(ask, &[zero]);
        let answer = b.loop_(&[zero, start], &[Class::Word], |b, state| {
            let [index, number] = [state[0], state[1]];
            let done = b.compare(Relation::Equal, index, four);
            let found = b.if_(
                done,
                &[Class::Word],
                |b| b.yield_(&[four]),
                |b| {
                    let scaled = if asked { number } else { index };
                    let square = b.binary(Binary::Mul, scaled, scaled);
                    let tripled = b.binary(Binary::Mul, square, four);
                    let tripled = b.binary(Binary::Add, tripled, scaled);
                    let here = b.compare(Relation::Equal, tripled, sought);
                    b.exit_if(here, |b| b.break_(&[index]));
                    let next = b.binary(Binary::Add, index, one);
                    let number = b.binary(Binary::Add, number, one);
                    b.continue_(&[next, number]);
                },
            );
            b.break_(&found);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

/// Each iteration is written in the arm where the one before it continues. The
/// result comes from the iteration that leaves the loop.
#[test]
fn writes_out_a_loop_that_may_leave_early() {
    // The search tests `4 * index * index + index == sought`.
    for (sought, found) in [(0, 0_u64), (5, 1), (39, 3), (7, 4)] {
        let p = searching(sought, false);
        assert_eq!(returned(&p, p.entry()), [found.into()]);
        let written = unroll(&p).expect("four rounds, each of constants but one test");
        validate(&written).unwrap();
        assert_eq!(count(&written, is_loop), 0);
        assert_eq!(count(&written, |op| matches!(op, Op::If { .. })), 4);
        assert_eq!(returned(&written, written.entry()), [found.into()]);
    }
}

/// Only the count can be folded here. Copies of iterations that may never run
/// would then cost more than they save.
#[test]
fn keeps_a_loop_that_may_leave_early_and_folds_little() {
    assert!(unroll(&searching(5, true)).is_none());
}

/// The inner loop is unrolled inside the outer loop, whose count isn't a
/// constant.
#[test]
fn a_loop_that_may_hang_stays_unread_round_one_written_out() {
    let (mut p, main) = Program::new("main");
    let asked = p.declare("asked", &[], &[Class::Word]);
    p.define(asked, |b, _| {
        let rounds = b.constant(Class::Word, 9);
        b.ret(&[rounds]);
    });
    p.define(main, |b, _| {
        let rounds = b.call_one(asked, &[]);
        let zero = b.constant(Class::Word, 0);
        let sum = b.loop_(&[zero, zero], &[Class::Word], |b, outer| {
            let few = b.constant(Class::Word, 3);
            let zero = b.constant(Class::Word, 0);
            let inner = b.loop_(&[zero, outer[1]], &[Class::Word], |b, state| {
                squares(b, state, few, false);
            });
            squares(b, &[outer[0], inner[0]], rounds, false);
        });
        b.ret(&sum);
    });
    let left = |termination| {
        left_unread(p.clone(), termination, |p| {
            unroll(&p).expect("three rounds")
        })
    };
    assert_eq!(left(Termination::MayHang), 1);
    assert_eq!(left(Termination::Ends), 0);
}

/// Builds a loop that breaks in its tenth iteration, and a sum that reads its
/// result. With `early`, the function returns in the fourth iteration.
fn returning(early: bool) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let [zero, one, three, nine] = [0, 1, 3, 9].map(|value| b.constant(Class::Word, value));
        let answer = b.loop_(&[zero], &[Class::Word], |b, state| {
            let index = state[0];
            if early {
                let returns = b.compare(Relation::Equal, index, three);
                b.exit_if(returns, |b| b.ret(&[index]));
            }
            let done = b.compare(Relation::Equal, index, nine);
            b.exit_if(done, |b| b.break_(&[index]));
            let next = b.binary(Binary::Add, index, one);
            b.continue_(&[next]);
        });
        let sum = b.binary(Binary::Add, answer[0], one);
        b.ret(&[sum]);
    });
    p
}

/// With `early`, every path leaves the function before the loop breaks. The
/// code after the loop would then have no result to read.
#[test]
fn keeps_a_loop_with_no_answer_for_what_follows() {
    assert!(unroll(&returning(false)).is_some());
    assert!(unroll(&returning(true)).is_none());
}
