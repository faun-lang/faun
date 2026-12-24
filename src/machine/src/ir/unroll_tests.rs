use super::test_support::{left_unread, returned};
use super::{Binary, Class, Op, Program, Relation, Termination, ValueId, unroll::unroll, validate};

/// What a loop summing squares is like.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sum {
    /// The program knows how many rounds it takes.
    Counted,
    /// It asks a function how many.
    Asked,
    /// It knows, and each round holds a loop of its own.
    Nested,
}

/// One round of a loop adding the squares of the indexes below `rounds`.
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

/// The sum of the squares below `rounds`.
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

/// Five rounds, each adding its index seventy times to itself, or to the sum
/// so far where `summed`.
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

/// The sum of the squares below what `main` passes each time it asks.
fn asking(passed: [u64; 2]) -> Program {
    let (mut p, main) = Program::new("main");
    let sum = p.declare("sum", &[Class::Word], &[Class::Word]);
    p.define(sum, |b, a| {
        let zero = b.constant(Class::Word, 0);
        let answer = b.loop_(&[zero, zero], &[Class::Word], |b, state| {
            squares(b, state, a[0], false);
        });
        b.ret(&answer);
    });
    p.define(main, |b, _| {
        let sums = passed.map(|rounds| {
            let rounds = b.constant(Class::Word, rounds);
            b.call_one(sum, &[rounds])
        });
        let both = b.binary(Binary::Add, sums[0], sums[1]);
        b.ret(&[both]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn counts_the_rounds_every_caller_asks_for() {
    let p = asking([5, 5]);
    let written = unroll(&p).expect("both callers ask for five rounds");
    validate(&written).unwrap();
    assert!(!written.ops.iter().any(is_loop));
    assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
    assert!(unroll(&asking([5, 6])).is_none());
}

/// Five rounds, each tripling one of twelve words and adding its index
/// `sums` times. The words go on in the places after their own where
/// `turned`.
fn turning(sums: usize, turned: bool) -> Program {
    let (mut p, main) = Program::new("main");
    let asked = p.declare("asked", &[], &[Class::Word; 12]);
    p.define(asked, |b, _| {
        let words: Vec<_> = (0..12).map(|at| b.constant(Class::Word, at * at)).collect();
        b.ret(&words);
    });
    p.define(main, |b, _| {
        let [zero, rounds] = [0, 5].map(|value| b.constant(Class::Word, value));
        let mut start = vec![zero];
        start.extend(b.call(asked, &[]));
        let answer = b.loop_(&start, &[Class::Word], |b, state| {
            let (index, words) = (state[0], &state[1..]);
            let done = b.compare(Relation::Equal, index, rounds);
            b.exit_if(done, |b| b.break_(&words[..1]));
            let three = b.constant(Class::Word, 3);
            let first = (0..sums).fold(words[0], |sum, _| {
                let tripled = b.binary(Binary::Mul, sum, three);
                b.binary(Binary::Add, tripled, index)
            });
            let one = b.constant(Class::Word, 1);
            let mut next = vec![b.binary(Binary::Add, index, one), first];
            next.extend(&words[1..]);
            if turned {
                next[1..].rotate_left(1);
            }
            b.continue_(&next);
        });
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn writes_out_longer_rounds_that_turn_their_words() {
    let p = turning(40, true);
    let written = unroll(&p).expect("the words pay for the rounds");
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 0);
    assert_eq!(returned(&written, written.entry()), returned(&p, p.entry()));
    // Sixteen instructions are the most a word changing places pays for.
    for (sums, turned) in [(40, false), (100, true)] {
        assert!(unroll(&turning(sums, turned)).is_none());
    }
}

#[test]
fn keeps_a_loop_holding_another() {
    let written = unroll(&summing(5, Sum::Nested)).expect("the inner loop, of one round");
    validate(&written).unwrap();
    assert_eq!(count(&written, is_loop), 1);
    assert_eq!(count(&written, is_product), 1);
}

/// A small machine's code is counted in bytes, so its loops stay.
#[test]
fn keeps_loops_for_a_small_word() {
    let p = summing(5, Sum::Counted);
    assert_eq!(count(&super::optimize_lowered(&p, 16), is_loop), 1);
    assert_eq!(count(&super::optimize_lowered(&p, 64), is_loop), 0);
}

/// Three rounds, each adding its index to a list whose second element is the
/// answer. The loop ends the function where it `returns`, which leaves
/// nothing to write after it.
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

/// Three numbers added to a list in a loop, and one more put after them, or
/// before them where `front`. Answers the first and the last.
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

/// A counted loop leaves room before its list for what is put there.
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

/// Whether the first four numbers a scale of an index gives all differ
/// from `sought`, asked in a loop that leaves at the first that does not.
/// The scale is of the index alone, or of a number the program asks for
/// where `asked`.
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

/// Each round is written where the one before it goes on, and the answer
/// is that of the round that leaves.
#[test]
fn writes_out_a_loop_that_may_leave_early() {
    // An index is found where 4 * index * index + index is what is sought.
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

/// Where only the count folds away, rounds that may never run stay a loop.
#[test]
fn keeps_a_loop_that_may_leave_early_and_folds_little() {
    assert!(unroll(&searching(5, true)).is_none());
}

/// The inner loop's rounds are written out in each round of the outer one, whose
/// count the program asks for.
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

/// A loop that answers in its tenth round. Where `early`, the function returns
/// in its fourth.
/// The answer is read after it.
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

/// Every round of the second is found to leave the function, so nothing
/// answers what follows the loop.
#[test]
fn keeps_a_loop_with_no_answer_for_what_follows() {
    assert!(unroll(&returning(false)).is_some());
    assert!(unroll(&returning(true)).is_none());
}
