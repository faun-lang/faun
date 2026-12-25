use super::test_support::returned;
use super::{Binary, Class, Op, Program, Relation, claims::place, validate};
use super::{BufferPosition, BufferSlice};
use crate::ir::test_support::{self, BUFFERS};

/// How many claims and releases `p` writes.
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

/// A one-element buffer pushed onto twice: the first push reads it before
/// its last use, so it takes a claim of its own, and the second moves the
/// buffer's claim; each longer buffer is given up after it is read.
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
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
    assert_eq!(counted(&p), (0, 0));
    assert_eq!(counted(&placed), (1, 2));
    assert_eq!(returned(&placed, placed.entry()), returned(&p, p.entry()));
    assert_eq!(returned(&placed, placed.entry()), [5u8.into()]);
}

/// Every claim to a natural a word holds goes: a byte widened, and that
/// doubled, are each held in a word, so neither is counted.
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
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
    assert_eq!(counted(&placed), (0, 0));
    assert_eq!(returned(&placed, placed.entry()), returned(&p, p.entry()));
}

/// A loop reading a buffer it forwards as it came, round after round,
/// borrows it: the loop takes no claim to it, carries none round and gives
/// none up, and the function handing it in borrows it from its caller.
#[test]
fn borrows_unchanged_loop_state() {
    use super::ownership::owned_parameters;
    let (p, sum) = summed();
    validate(&p).unwrap();
    assert!(!owned_parameters(&p)[sum.index()][0]);
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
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

/// A function summing a buffer it hands its loop as it came, called once.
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

/// `join` puts a list's own front, `1, 2`, and its rest, `3`, together, both
/// runs of one buffer value read nowhere after. It takes the buffer's one
/// claim for the two, so nothing is claimed.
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
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
    assert_eq!(counted(&placed).0, 0);
    assert_eq!(returned(&placed, placed.entry()), [expected.into()]);
}

/// Legalization turns the front round where nothing else holds the buffer.
#[test]
fn shares_claim_for_self_prepend() {
    assert_self_join_shares_claim(
        |b, [front, rest], word| b.buffer_prepend(rest, front, word),
        2,
    );
}

/// Legalization copies the rest from where it lies in the buffer.
#[test]
fn shares_claim_for_self_extend() {
    assert_self_join_shares_claim(
        |b, [front, rest], word| b.buffer_extend(front, rest, word),
        1,
    );
}

/// A function reading a row of the buffer it borrows on either arm of a
/// branch, then the row's first word, or with `grown` pushing a word onto
/// the row first; `main` passes it one row of one word.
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

/// A row read from a buffer the function borrows is borrowed too, through
/// the branch choosing it; pushing onto the row takes one claim to it.
#[test]
fn borrows_element_of_borrowed_buffer() {
    for (grown, claims) in [(false, 0), (true, 1)] {
        let (p, read) = row_read(grown);
        validate(&p).unwrap();
        let placed = place(
            &p,
            64,
            super::natural::Heap::Requested { first_bytes: 1024 },
        );
        validate(&placed).unwrap();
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
/// message is not released before the call; a buffer read before it is.
#[test]
fn keeps_buffer_whose_address_a_nonreturning_call_reads() {
    let (p, stop) = stopped_with_a_message();
    validate(&p).unwrap();
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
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

/// A program that reads one buffer, then passes another's address to `stop`,
/// which never returns.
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

/// A remainder by a divisor above zero is no wider than the divisor, so a
/// remainder of a large natural by three is held in a word and counted by
/// no claim; by a divisor that may be zero it may be the dividend, and is.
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
        let placed = place(
            &p,
            64,
            super::natural::Heap::Requested { first_bytes: 1024 },
        );
        counted(&placed).1
    };
    assert_eq!(releases(None), releases(Some(3)) + 1);
}

const UNION: [Class; 3] = [Class::Word, Class::Word, Class::Buffer(BUFFERS)];

/// A tagged union of a word and a buffer: tag 1 holds a pushed buffer, and
/// tag 0 the empty one, or another pushed buffer where `filled`.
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

/// `main` asks `pick` for its union, and reads the word where the tag is 0
/// and the buffer's first element where it is 1.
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

/// Where the tag says the buffer is the empty one every return of `pick`
/// leaves there, releasing it would count nothing, so only the arm that
/// reads it gives it up.
#[test]
fn leaves_inactive_slot_unreleased() {
    let p = picked(false);
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
    assert_eq!(counted(&placed), (0, 1));
    assert_eq!(returned(&placed, placed.entry()), [7u8.into()]);
}

/// A return holding a buffer of its own under the same tag keeps the
/// release there.
#[test]
fn releases_slot_another_return_fills() {
    let p = picked(true);
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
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
    let placed = place(
        &p,
        64,
        super::natural::Heap::Requested { first_bytes: 1024 },
    );
    validate(&placed).unwrap();
    assert_eq!(counted(&placed), (1, 2));
    assert_eq!(returned(&placed, placed.entry()), [14u8.into()]);
}

/// A function reading a natural from the list it borrows, or a constant
/// where the list is empty, and adding one to it or, where `kept`,
/// returning it.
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

/// How many claims and releases that function takes, called twice with a
/// list of a natural no word holds.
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
    let heap = super::natural::Heap::Requested { first_bytes: 1024 };
    let placed = place(&p, 64, heap);
    validate(&placed).unwrap();
    assert_eq!(returned(&placed, placed.entry()), [1u8.into()]);
    let body = placed.function(read).body().unwrap();
    let count = |wanted: fn(&Op) -> bool| placed.every(body).filter(|op| wanted(op)).count();
    (
        count(|op| matches!(op, Op::Claim { .. })),
        count(|op| matches!(op, Op::Release { .. })),
    )
}

/// A list lends the naturals read from it as it lends what it holds by
/// address, on through a branch whose other arm answers a number; one that
/// outlives the reading is claimed.
#[test]
fn borrows_a_natural_from_a_borrowed_list() {
    assert_eq!(natural_read(false), (0, 0));
    assert_eq!(natural_read(true), (1, 0));
}
