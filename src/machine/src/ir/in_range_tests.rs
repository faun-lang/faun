use super::test_support::returned;
use super::{
    Binary, BufferSlice, Builder, Class, Direction, Holds, Layout, ListForm, Op, Program, Relation,
    TypeId, ValueId,
};
use super::{in_range::in_range, validate};

/// The index that each round of a walk tests against a length.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Index {
    /// The start plus the count.
    Sum,
    /// Three times the count, minus the start.
    Stride,
    /// Four times the count plus the start, divided by two.
    Shifted,
    /// Sixteen times the count, plus sixteen. In the last round of the longest
    /// possible walk, this just fits its class.
    Tight,
    /// Thirty-two times the count, plus sixteen. In the last round of the
    /// longest possible walk, this would be too large for its class. The class
    /// therefore proves that no walk is that long.
    Proved,
    /// The start minus the count.
    Falling,
    /// The low eight bits of the sum.
    Cut,
    /// The start, in every round.
    Steady,
}

/// The way that a walk decides whether to continue.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Until no rounds are left.
    CountingDown,
    /// Until the count equals the number of rounds.
    CountingTo,
    ByLength,
    /// While the count is less than the number of rounds.
    CountingBelow,
    /// Until none of three rounds are left.
    ThreeRounds,
    /// The same as [`Self::ThreeRounds`], but each round adds to a list.
    Appending,
    /// Until no rounds are left, with the length one less in each round.
    Shortening,
    /// Until no rounds are left, with another loop in each round.
    Nesting,
}

/// Values from outside the walk.
#[derive(Clone, Copy)]
struct Outside {
    from: ValueId,
    rounds: ValueId,
    list: TypeId,
}

const COUNT: Class = Class::fixed(16);

fn index(b: &mut Builder, index: Index, from: ValueId, at: ValueId) -> ValueId {
    let wide = Class::fixed(20);
    match index {
        Index::Sum => b.binary_at(wide, Binary::Add, from, at),
        Index::Stride => {
            let three = b.constant(COUNT, 3);
            let far = b.binary_at(wide, Binary::Mul, at, three);
            b.binary_at(wide, Binary::Monus, far, from)
        }
        Index::Shifted => {
            let far = b.shift(wide, Direction::Up, at, 2);
            let sum = b.binary_at(wide, Binary::Add, far, from);
            b.shift(wide, Direction::Down, sum, 1)
        }
        Index::Tight => {
            let far = b.shift(wide, Direction::Up, at, 4);
            let sixteen = b.constant(COUNT, 16);
            b.binary_at(wide, Binary::Add, far, sixteen)
        }
        Index::Proved => {
            let times = b.constant(COUNT, 32);
            let far = b.binary_at(wide, Binary::Mul, at, times);
            let sixteen = b.constant(COUNT, 16);
            b.binary_at(wide, Binary::Add, far, sixteen)
        }
        Index::Falling => b.binary_at(wide, Binary::Monus, from, at),
        Index::Cut => {
            let sum = b.binary_at(wide, Binary::Add, from, at);
            b.convert(Class::fixed(8), sum)
        }
        Index::Steady => from,
    }
}

/// Returns the number that a round adds to the sum: the index plus one if it is
/// in range, and otherwise 1000.
fn added(b: &mut Builder, index: ValueId, length: ValueId) -> ValueId {
    let within = b.compare(Relation::Less, index, length);
    b.if_(
        within,
        &[Class::Word],
        |b| {
            let index = b.convert(Class::Word, index);
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Add, index, one);
            b.yield_(&[next]);
        },
        |b| {
            let thousand = b.constant(Class::Word, 1000);
            b.yield_(&[thousand]);
        },
    )[0]
}

fn round(b: &mut Builder, state: &[ValueId], outside: Outside, asked: Index, walk: Walk) {
    let [at, left, length, sum] = [state[0], state[1], state[2], state[3]];
    let leave = |b: &mut Builder| b.break_(&[sum]);
    let go_on = |b: &mut Builder| {
        if walk == Walk::Nesting {
            b.loop_(&[], &[], |b, _| b.break_(&[]));
        }
        if walk == Walk::Appending {
            let words = b.shape(&[Class::Word]);
            let none = b.constant(Class::Word, 0);
            let list = b.buffer_empty(outside.list, words);
            b.buffer_append(BufferSlice::new(list, none, none), words, &[sum]);
        }
        let index = index(b, asked, outside.from, at);
        let added = added(b, index, length);
        let sum = b.binary(Binary::Add, sum, added);
        let one = b.constant(COUNT, 1);
        let at = b.binary_at(b.class(at), Binary::Add, at, one);
        let left = b.binary_at(COUNT, Binary::Sub, left, one);
        let length = if walk == Walk::Shortening {
            b.binary_at(COUNT, Binary::Monus, length, one)
        } else {
            length
        };
        b.continue_(&[at, left, length, sum]);
    };
    if walk == Walk::CountingBelow {
        let below = b.compare(Relation::Less, at, outside.rounds);
        b.if_(below, &[], go_on, leave);
        return;
    }
    let done = if matches!(walk, Walk::CountingTo | Walk::ByLength) {
        b.compare(Relation::Equal, at, outside.rounds)
    } else {
        let zero = b.constant(COUNT, 0);
        b.compare(Relation::Equal, left, zero)
    };
    b.if_(done, &[], leave, go_on);
}

/// A program that runs one walk for each `[start, rounds, length]` and combines
/// their sums, for a 64-bit word.
fn walks(asked: Index, walk: Walk, of: &[[u64; 3]]) -> Program {
    let mut p = walks_of_any_word(asked, walk, of);
    p.bind_layout(Layout { word_bits: 64 }).unwrap();
    p
}

fn walks_of_any_word(asked: Index, walk: Walk, of: &[[u64; 3]]) -> Program {
    let (mut p, main) = Program::new("main");
    let list = p.declare_type("List", Holds::Elements(ListForm::Slice));
    let walked = p.declare("walked", &[COUNT; 3], &[Class::Word]);
    p.define(walked, |b, args| {
        let [from, rounds, length] = [args[0], args[1], args[2]];
        let (start, outside) = limits(b, walk, from, rounds, list);
        let left = if matches!(walk, Walk::ThreeRounds | Walk::Appending) {
            b.constant(COUNT, 3)
        } else {
            rounds
        };
        let none = b.constant(Class::Word, 0);
        let sum = b.loop_(&[start, left, length, none], &[Class::Word], |b, state| {
            round(b, state, outside, asked, walk);
        });
        b.ret(&sum);
    });
    p.define(main, |b, _| {
        let sums: Vec<_> = of
            .iter()
            .map(|numbers| {
                let numbers = numbers.map(|number| b.constant(COUNT, number));
                b.call_one(walked, &numbers)
            })
            .collect();
        let zero = b.constant(Class::Word, 0);
        let thousands = b.constant(Class::Word, 1_000_000);
        let sum = sums.into_iter().fold(zero, |sum, next| {
            let sum = b.binary(Binary::Mul, sum, thousands);
            b.binary(Binary::Add, sum, next)
        });
        b.ret(&[sum]);
    });
    validate(&p).unwrap();
    p
}

/// Counts the comparisons with `<` in each loop of `p`.
fn asked_in_loops(p: &Program) -> Vec<usize> {
    p.ops
        .iter()
        .filter_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .map(|body| {
            let is_less = |op: &&Op| {
                matches!(
                    op,
                    Op::Compare {
                        relation: Relation::Less,
                        ..
                    }
                )
            };
            p.every(body).filter(is_less).count()
        })
        .collect()
}

/// Checks that one copy of the loop tests the index and the other doesn't, and
/// that the walks still give the same sums.
fn asks_once(asked: Index, walk: Walk, of: &[[u64; 3]]) {
    let p = walks(asked, walk, of);
    let once = in_range(&p).expect("a loop whose indexes rise");
    validate(&once).unwrap();
    let mut asked = asked_in_loops(&once);
    asked.sort_unstable();
    // This walk also has a `<` test of its own in each round.
    let own = usize::from(walk == Walk::CountingBelow);
    assert_eq!(asked, [own, own + 1]);
    assert_eq!(returned(&once, once.entry()), returned(&p, p.entry()));
}

/// The last index is first the last one in range, and then one past the end. In
/// the other pairs, a walk with no rounds starts past the end.
#[test]
fn asks_of_the_last_index_once() {
    let sums = [[3, 12, 15], [3, 13, 15]];
    asks_once(Index::Sum, Walk::CountingDown, &sums);
    asks_once(Index::Sum, Walk::CountingDown, &[[40, 0, 15], [15, 1, 15]]);
    asks_once(Index::Sum, Walk::CountingTo, &sums);
    asks_once(Index::Sum, Walk::CountingTo, &[[40, 0, 15], [0, 11, 0]]);
    asks_once(Index::Sum, Walk::CountingBelow, &sums);
    asks_once(Index::Sum, Walk::CountingBelow, &[[40, 0, 15], [0, 11, 0]]);
}

/// In round `n`, counted from 0, these indexes are `16n + 16`, `32n + 16`,
/// `3n - 4` and `2n + 5`.
#[test]
fn asks_of_the_last_of_any_index_that_rises() {
    asks_once(Index::Tight, Walk::CountingDown, &[[0, 3, 49], [0, 3, 48]]);
    asks_once(Index::Proved, Walk::CountingDown, &[[0, 3, 81], [0, 3, 80]]);
    asks_once(
        Index::Stride,
        Walk::CountingDown,
        &[[4, 11, 27], [4, 11, 26]],
    );
    asks_once(
        Index::Shifted,
        Walk::CountingDown,
        &[[10, 11, 26], [10, 11, 25]],
    );
}

/// The first index falls, so it is greatest in the first round. The second
/// starts again from zero after 255. The third never changes.
#[test]
fn asks_every_round_of_an_index_that_does_not_rise() {
    for asked in [Index::Falling, Index::Cut, Index::Steady] {
        assert!(in_range(&walks(asked, Walk::CountingDown, &[[250, 12, 200]])).is_none());
    }
}

#[test]
fn asks_every_round_within_a_length_that_changes() {
    assert!(in_range(&walks(Index::Sum, Walk::Shortening, &[[3, 8, 15]])).is_none());
}

/// Few rounds are normally written out one by one, but not if they add to a
/// list.
#[test]
fn asks_once_of_few_rounds_that_add_to_a_list() {
    asks_once(Index::Sum, Walk::Appending, &[[3, 3, 6], [3, 3, 5]]);
}

/// Three known rounds are written out by another pass. A loop that holds
/// another one isn't copied.
#[test]
fn leaves_known_rounds_and_nested_loops() {
    for walk in [Walk::ThreeRounds, Walk::Nesting] {
        assert!(in_range(&walks(Index::Sum, walk, &[[3, 3, 15]])).is_none());
    }
}

/// The sum of two 16-bit numbers may not fit in a 16-bit word.
#[test]
fn asks_every_round_where_the_last_index_may_not_fit_a_word() {
    let sums = [[3, 12, 15]];
    let mut p = walks_of_any_word(Index::Sum, Walk::CountingDown, &sums);
    p.bind_layout(Layout { word_bits: 16 }).unwrap();
    assert!(in_range(&p).is_none());
}

#[test]
fn a_known_trip_count_needs_no_subtraction_of_the_start() {
    let cases = [[5, 0, 3], [2, 4, 8], [3, 5, 10]];
    for walk in [Walk::CountingTo, Walk::ByLength] {
        let p = walks(Index::Sum, walk, &cases);
        let once = in_range(&p).unwrap();
        validate(&once).unwrap();
        assert_eq!(returned(&once, once.entry()), returned(&p, p.entry()));
        // Only the subtraction of one for the last index remains.
        assert_eq!(
            once.ops
                .iter()
                .filter(|op| op.binary_inputs(Binary::Monus).is_some())
                .count(),
            1
        );
    }
}

fn limits(
    b: &mut Builder,
    walk: Walk,
    from: ValueId,
    rounds: ValueId,
    list: TypeId,
) -> (ValueId, Outside) {
    let mut outside = Outside { from, rounds, list };
    if walk == Walk::ByLength {
        outside.rounds = b.binary_at(Class::fixed(17), Binary::Add, rounds, from);
        (b.convert(Class::fixed(17), from), outside)
    } else {
        (b.constant(COUNT, 0), outside)
    }
}
