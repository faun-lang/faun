use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, validate};
use super::{BufferPosition, BufferSlice};
use crate::ir::test_support::{self, BUFFERS};

fn counted(p: &Program) -> (usize, usize) {
    let body = p.function(p.entry()).body().unwrap();
    let claims = p
        .every(body)
        .filter(|op| matches!(op, Op::Claim { .. }))
        .count();
    let releases = p
        .every(body)
        .filter(|op| matches!(op, Op::Release { .. }))
        .count();
    (claims, releases)
}

/// Pushes twice onto the same buffer of one element.
///
/// The buffer is still needed after the first push, so that push takes a claim
/// of its own. The second push is the last use and takes over the buffer's
/// claim. The two longer buffers are released once they have been read.
#[test]
fn moves_claim_only_at_last_use() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let one = b.constant(Class::Word, 1);
        let [first, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[one]);
        let two = b.constant(Class::Word, 2);
        let left = b.buffer_push(BufferSlice::new(first, start, one), word, &[two]);
        let three = b.constant(Class::Word, 3);
        let right = b.buffer_push(BufferSlice::new(first, start, one), word, &[three]);
        let a = b.buffer_field(Class::Word, word, left.into(), 0);
        let c = b.buffer_field(Class::Word, word, right.into(), 0);
        let sum = b.binary(Binary::Add, a, c);
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    let placed = test_support::placed(&p);
    assert_eq!(counted(&p), (0, 0));
    assert_eq!(counted(&placed), (1, 2));
    assert_eq!(returned(&placed, placed.entry()), returned(&p, p.entry()));
    assert_eq!(returned(&placed, placed.entry()), [5u8.into()]);
}

/// Two accumulators start with the same buffer. One can take its original
/// claim unless another reader needs it during or after the loop.
#[test]
fn shares_the_last_claim_between_loop_inputs() {
    for (borrow, keep, claims) in [(false, false, 1), (false, true, 2), (true, false, 1)] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let word = b.shape(&[Class::Word]);
            let zero = b.constant(Class::Word, 0);
            let one = b.constant(Class::Word, 1);
            let initial = b.buffer_repeat(BUFFERS, one, &[one], word);
            let result = b.loop_(&[initial, initial], &[Class::Word], |b, state| {
                let mut sum = zero;
                for (i, &buffer) in state.iter().enumerate() {
                    let at = if borrow && i == 1 {
                        BufferPosition::new(buffer, zero)
                    } else {
                        let slice = BufferSlice::new(buffer, zero, one);
                        b.buffer_replace(slice, zero, word, &[zero]).into()
                    };
                    let read = b.buffer_field(Class::Word, word, at, 0);
                    sum = b.binary(Binary::Add, sum, read);
                }
                b.break_(&[sum]);
            });
            let mut total = result[0];
            if keep {
                let at = BufferPosition::new(initial, zero);
                let original = b.buffer_field(Class::Word, word, at, 0);
                total = b.binary(Binary::Add, total, original);
            }
            b.ret(&[total]);
        });
        validate(&p).unwrap();
        let placed = test_support::placed(&p);
        assert_eq!(counted(&placed).0, claims, "borrow={borrow}, keep={keep}");
        assert_eq!(returned(&placed, main), returned(&p, main));
    }
}

/// A byte converted to a natural, and twice that byte, always fit in a word.
/// Neither needs a claim or a release.
#[test]
fn skips_claim_for_word_sized_natural() {
    let (mut p, main) = test_support::program("main");
    let keep = p.declare("keep", &[Class::Natural, Class::Natural], &[Class::Word]);
    p.define(keep, |b, params| {
        let small = b.convert(Class::Natural, params[0]);
        let _ = small;
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.define(main, |b, _| {
        let byte = b.constant(Class::fixed(8), 200);
        let wide = b.convert(Class::Natural, byte);
        let doubled = b.binary(Binary::Add, wide, wide);
        let result = b.call(keep, &[doubled, wide]);
        b.ret(&result);
    });
    validate(&p).unwrap();
    let placed = test_support::placed(&p);
    assert_eq!(counted(&placed), (0, 0));
    assert_eq!(returned(&placed, placed.entry()), returned(&p, p.entry()));
}

/// A loop that only reads a buffer and passes it unchanged to its next round
/// borrows the buffer.
///
/// Neither the loop nor the function around it takes or releases a claim, and
/// the function borrows the buffer from its caller.
#[test]
fn borrows_unchanged_loop_state() {
    let (p, sum) = summed();
    validate(&p).unwrap();
    assert!(!test_support::owned_parameters(&p)[sum][0]);
    let placed = test_support::placed(&p);
    let body = placed.function(sum).body().unwrap();
    assert_eq!(
        placed
            .every(body)
            .filter(|op| matches!(op, Op::Claim { .. } | Op::Release { .. }))
            .count(),
        0
    );
    assert_eq!(returned(&placed, placed.entry()), [7u8.into()]);
}

/// A program that calls a function once. The function passes a buffer unchanged
/// to its loop, which sums the elements.
fn summed() -> (Program, super::FunctionId) {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let sum = p.declare(
        "sum",
        &[Class::Buffer(BUFFERS), Class::Word, Class::Word],
        &[Class::Word],
    );
    p.define(sum, |b, params| {
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[params[0], zero, zero], &[Class::Word], |b, state| {
            let (buffer, at, total) = (state[0], state[1], state[2]);
            let done = b.compare(Relation::Equal, at, params[2]);
            b.exit_if(done, |b| b.break_(&[total]));
            let start = b.binary(Binary::Add, params[1], at);
            let read = b.buffer_field(Class::Word, word, BufferPosition::new(buffer, start), 0);
            let total = b.binary(Binary::Add, total, read);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, at, one);
            b.continue_(&[buffer, next, total]);
        });
        b.ret(&result);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let seven = b.constant(Class::Word, 7);
        let [one, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[seven]);
        let count = b.constant(Class::Word, 1);
        let result = b.call(sum, &[one, start, count]);
        b.ret(&result);
    });
    (p, sum)
}

/// Checks a `join` of two parts of one buffer: a list's front, `1, 2`, and its
/// rest, `3`. The buffer isn't used again, so its one claim is enough for both
/// parts.
fn assert_self_join_shares_claim(
    join: impl Fn(&mut super::Builder, [BufferSlice; 2], super::ShapeId) -> [super::ValueId; 2],
    expected: u8,
) {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = b.buffer_empty(BUFFERS, word);
        let mut list = BufferSlice::new(empty, zero, zero);
        for (value, len) in [(3, 1), (2, 2), (1, 3)] {
            let value = b.constant(Class::Word, value);
            let [buffer, start] = b.buffer_push(list, word, &[value]);
            list = BufferSlice::new(buffer, start, b.constant(Class::Word, len));
        }
        let BufferSlice { buffer, start, .. } = list;
        let two = b.constant(Class::Word, 2);
        let one = b.constant(Class::Word, 1);
        let rest = b.binary(Binary::Add, start, two);
        let front = BufferSlice::new(buffer, start, two);
        let joined = join(b, [front, BufferSlice::new(buffer, rest, one)], word);
        let first = b.buffer_field(Class::Word, word, joined.into(), 0);
        b.ret(&[first]);
    });
    validate(&p).unwrap();
    let placed = test_support::placed(&p);
    assert_eq!(counted(&placed).0, 0);
    assert_eq!(returned(&placed, placed.entry()), [expected.into()]);
}

/// If nothing else holds the buffer, legalization reverses the front in place.
#[test]
fn shares_claim_for_self_prepend() {
    assert_self_join_shares_claim(
        |b, [front, rest], word| b.buffer_prepend(rest, front, word),
        2,
    );
}

/// Legalization copies the rest out of the same buffer.
#[test]
fn shares_claim_for_self_extend() {
    assert_self_join_shares_claim(
        |b, [front, rest], word| b.buffer_extend(front, rest, word),
        1,
    );
}

/// A program with a function that borrows a buffer of rows.
///
/// Both arms of a branch read the same row, and the function then reads the
/// row's first word. If `grown` is set, it first pushes a word onto the row.
/// `main` passes one row of one word.
fn row_read(grown: bool) -> (Program, super::FunctionId) {
    let (mut p, main) = test_support::program("main");
    let word = p.shape(&[Class::Word]);
    let row = p.shape(&[Class::Buffer(BUFFERS)]);
    let read = p.declare(
        "read",
        &[Class::Buffer(BUFFERS), Class::Word, Class::Word],
        &[Class::Word],
    );
    p.define(read, |b, params| {
        let (rows, inner) = (BufferPosition::new(params[0], params[1]), params[2]);
        let one = b.constant(Class::Word, 1);
        let arm = |b: &mut super::Builder| {
            let chosen = b.buffer_field(Class::Buffer(BUFFERS), row, rows, 0);
            b.yield_(&[chosen]);
        };
        let chosen = b.if_(one, &[Class::Buffer(BUFFERS)], arm, arm)[0];
        let position = if grown {
            let five = b.constant(Class::Word, 5);
            b.buffer_push(BufferSlice::new(chosen, inner, one), word, &[five])
                .into()
        } else {
            BufferPosition::new(chosen, inner)
        };
        let first = b.buffer_field(Class::Word, word, position, 0);
        let kept = b.buffer_field(Class::Buffer(BUFFERS), row, rows, 0);
        let other = b.buffer_field(Class::Word, word, BufferPosition::new(kept, inner), 0);
        let sum = b.binary(Binary::Add, first, other);
        b.ret(&[sum]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        let seven = b.constant(Class::Word, 7);
        let empty = b.buffer_empty(BUFFERS, word);
        let [pushed, inner] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[seven]);
        let empty = b.buffer_empty(BUFFERS, row);
        let [rows, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), row, &[pushed]);
        let result = b.call(read, &[rows, start, inner]);
        b.ret(&result);
    });
    (p, read)
}

/// A row read from a borrowed buffer is borrowed too, even if a branch selects
/// it. Pushing onto the row takes one claim.
#[test]
fn borrows_element_of_borrowed_buffer() {
    for (grown, claims) in [(false, 0), (true, 1)] {
        let (p, read) = row_read(grown);
        validate(&p).unwrap();
        let placed = test_support::placed(&p);
        let body = placed.function(read).body().unwrap();
        let count = |claim: bool| {
            placed
                .every(body)
                .filter(|op| match op {
                    Op::Claim { .. } => claim,
                    Op::Release { .. } => !claim,
                    _ => false,
                })
                .count()
        };
        assert_eq!((count(true), count(false)), (claims, claims), "{grown}");
        assert_eq!(returned(&placed, placed.entry()), returned(&p, p.entry()));
    }
}

/// A call that never returns reads the message through its address, so the
/// message isn't released before the call. A buffer that was already read is
/// released.
#[test]
fn keeps_buffer_whose_address_a_nonreturning_call_reads() {
    let (p, stop) = stopped_with_a_message();
    validate(&p).unwrap();
    let placed = test_support::placed(&p);
    let body = placed.function(placed.entry()).body().unwrap();
    let ops = placed.ops(body);
    let pushed: Vec<_> = placed
        .walk(body)
        .filter(|(op, _)| matches!(op, Op::BufferPush { .. }))
        .map(|(_, results)| results[0])
        .collect();
    let released: Vec<_> = ops
        .iter()
        .filter_map(|op| match *op {
            Op::Release { value } => Some(value),
            _ => None,
        })
        .collect();
    assert_eq!(released, [pushed[0]]);
    assert!(matches!(ops.last(), Some(Op::Call { function, .. }) if *function == stop));
}

fn stopped_with_a_message() -> (Program, super::FunctionId) {
    let (mut p, main) = test_support::program("main");
    let stop = p.external(
        "stop",
        &[Class::Address, Class::Word],
        super::Returns::Never,
    );
    p.define(main, |b, _| {
        let byte = b.shape(&[Class::fixed(8)]);
        let [zero, letter] = [0, 65].map(|n| b.constant(Class::Word, n));
        let letter = b.convert(Class::fixed(8), letter);
        let empty = b.buffer_empty(BUFFERS, byte);
        let read = b.buffer_push(BufferSlice::new(empty, zero, zero), byte, &[letter]);
        let length = b.buffer_field(Class::fixed(8), byte, read.into(), 0);
        let length = b.convert(Class::Word, length);
        let empty = b.buffer_empty(BUFFERS, byte);
        let message = b.buffer_push(BufferSlice::new(empty, zero, zero), byte, &[letter]);
        let at = b.buffer_at(message.into(), byte);
        b.call(stop, &[at, length]);
    });
    (p, stop)
}

/// If the divisor is at least one, the remainder is less than the divisor.
///
/// The remainder of a large natural divided by three therefore fits in a word
/// and isn't counted. If the divisor can be zero, the remainder can be the
/// dividend, so it is counted.
#[test]
fn counts_a_remainder_by_a_divisor_that_may_be_zero() {
    let releases = |divisor: Option<u64>| {
        let (mut p, main) =
            test_support::program_with_params("main", &[("divisor", Class::fixed(2))]);
        p.define(main, |b, params| {
            let max = b.constant(Class::Natural, u64::MAX);
            let large = b.binary(Binary::Mul, max, max);
            let narrow = divisor.map_or(params[0], |value| b.constant(Class::fixed(2), value));
            let divisor = b.convert(Class::Natural, narrow);
            let remainder = b.binary(Binary::Mod, large, divisor);
            let word = b.convert(Class::Word, remainder);
            b.ret(&[word]);
        });
        let placed = test_support::placed(&p);
        counted(&placed).1
    };
    assert_eq!(releases(None), releases(Some(3)) + 1);
}

const UNION: [Class; 3] = [Class::Word, Class::Word, Class::Buffer(BUFFERS)];

/// Defines a function that returns a tagged union of a word and a buffer.
///
/// With tag 1, the buffer is one that was pushed onto. With tag 0, it is the
/// empty buffer, or another pushed buffer if `filled` is set.
fn define_pick(p: &mut Program, pick: super::FunctionId, filled: bool) {
    let union = UNION;
    p.define(pick, |b, params| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let first = b.compare(Relation::Equal, params[0], zero);
        let results = b.if_(
            first,
            &union,
            |b| {
                let empty = b.buffer_empty(BUFFERS, word);
                let held = if filled {
                    b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[zero])[0]
                } else {
                    empty
                };
                let seven = b.constant(Class::Word, 7);
                b.yield_(&[zero, seven, held]);
            },
            |b| {
                let empty = b.buffer_empty(BUFFERS, word);
                let [pushed, start] =
                    b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[params[0]]);
                let one = b.constant(Class::Word, 1);
                b.yield_(&[one, start, pushed]);
            },
        );
        b.ret(&results);
    });
}

/// A program that calls `pick` and then reads the word if the tag is 0, or the
/// buffer's first element if the tag is 1.
fn picked(filled: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    let pick = p.declare("pick", &[Class::Word], &UNION);
    define_pick(&mut p, pick, filled);
    p.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let picked = b.call(pick, &[zero]);
        let held = b.compare(Relation::Equal, picked[0], zero);
        let result = b.if_(
            held,
            &[Class::Word],
            |b| b.yield_(&[picked[1]]),
            |b| {
                let read = b.buffer_field(Class::Word, word, [picked[2], picked[1]].into(), 0);
                b.yield_(&[read]);
            },
        );
        b.ret(&result);
    });
    validate(&p).unwrap();
    p
}

/// With tag 0, every return of `pick` has the empty buffer in the slot, and
/// releasing that would do nothing. So only the arm that reads the buffer
/// releases it.
#[test]
fn leaves_inactive_slot_unreleased() {
    let p = picked(false);
    let placed = test_support::placed(&p);
    assert_eq!(counted(&placed), (0, 1));
    assert_eq!(returned(&placed, placed.entry()), [7u8.into()]);
}

/// If some return has a counted buffer in the slot under the same tag, that arm
/// still releases it.
#[test]
fn releases_slot_another_return_fills() {
    let p = picked(true);
    let placed = test_support::placed(&p);
    assert_eq!(counted(&placed), (0, 2));
    assert_eq!(returned(&placed, placed.entry()), [7u8.into()]);
}

#[test]
fn a_repeated_loop_result_moves_one_claim_and_acquires_the_other() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let word = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let classes = [Class::Buffer(BUFFERS), Class::Buffer(BUFFERS), Class::Word];
        let result = b.loop_(&[], &classes, |b, _| {
            let empty = b.buffer_empty(BUFFERS, word);
            let seven = b.constant(Class::Word, 7);
            let [list, at] = b.buffer_push(BufferSlice::new(empty, zero, zero), word, &[seven]);
            b.break_(&[list, list, at]);
        });
        let [left, right] = [0, 1].map(|i| {
            b.buffer_field(
                Class::Word,
                word,
                BufferPosition::new(result[i], result[2]),
                0,
            )
        });
        let sum = b.binary(Binary::Add, left, right);
        b.ret(&[sum]);
    });
    let placed = test_support::placed(&p);
    assert_eq!(counted(&placed), (1, 2));
    assert_eq!(returned(&placed, placed.entry()), [14u8.into()]);
}

/// Defines a function that borrows a list and reads a natural from it, or uses
/// zero if the list is empty. It returns the natural if `kept` is set, and
/// otherwise the natural plus one.
fn define_read(p: &mut Program, read: super::FunctionId, kept: bool) {
    let shape = p.shape(&[Class::Natural]);
    p.define(read, |b, params| {
        let zero = b.constant(Class::Word, 0);
        let some = b.compare(Relation::Less, zero, params[2]);
        let found = b.if_(
            some,
            &[Class::Natural],
            |b| {
                let at = BufferPosition::new(params[0], params[1]);
                let natural = b.buffer_field(Class::Natural, shape, at, 0);
                b.yield_(&[natural]);
            },
            |b| {
                let nothing = b.constant(Class::Natural, 0);
                b.yield_(&[nothing]);
            },
        )[0];
        let answer = if kept {
            found
        } else {
            let one = b.constant(Class::Natural, 1);
            b.binary(Binary::Add, found, one)
        };
        b.ret(&[answer]);
    });
}

/// Returns how many claims and releases that function has. The program calls it
/// twice with a list that holds a natural too large for a word.
fn natural_read(kept: bool) -> (usize, usize) {
    let (mut p, main) = test_support::program("main");
    let list = [Class::Buffer(BUFFERS), Class::Word, Class::Word];
    let read = p.declare("read", &list, &[Class::Natural]);
    define_read(&mut p, read, kept);
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Natural]);
        let [zero, one] = [0, 1].map(|n| b.constant(Class::Word, n));
        let large = b.constant(Class::Natural, u64::MAX);
        let large = b.binary(Binary::Mul, large, large);
        let empty = b.buffer_empty(BUFFERS, shape);
        let [held, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[large]);
        let twice = [0; 2].map(|_| b.call(read, &[held, start, one])[0]);
        let same = b.compare(Relation::Equal, twice[0], twice[1]);
        b.ret(&[same]);
    });
    validate(&p).unwrap();
    let placed = test_support::placed(&p);
    assert_eq!(returned(&placed, placed.entry()), [1u8.into()]);
    let body = placed.function(read).body().unwrap();
    let count = |wanted: fn(&Op) -> bool| placed.every(body).filter(|op| wanted(op)).count();
    (
        count(|op| matches!(op, Op::Claim { .. })),
        count(|op| matches!(op, Op::Release { .. })),
    )
}

/// A natural read from a borrowed list is borrowed too, even if it comes
/// through a branch whose other arm yields a constant. If the function returns
/// the natural, it takes a claim.
#[test]
fn borrows_a_natural_from_a_borrowed_list() {
    assert_eq!(natural_read(false), (0, 0));
    assert_eq!(natural_read(true), (1, 0));
}
