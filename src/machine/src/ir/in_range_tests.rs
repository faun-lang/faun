use super::test_support::returned;
use super::{
    Binary, BufferSlice, Builder, Class, Direction, Holds, Layout, ListForm, Op, Program, Relation,
    TypeId, ValueId,
};
use super::{in_range::in_range, validate};

/// What each round of a walk asks is less than a length.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Index {
    /// How far the walk starts, and the count.
    Sum,
    /// Three times the count, less how far the walk starts.
    Stride,
    /// Four times the count and how far the walk starts, in halves.
    Shifted,
    /// Sixteen times the count, and sixteen: in the last of the most rounds
    /// there can be, as much as its class holds.
    Tight,
    /// Thirty-two times the count, and sixteen: more than its class holds in
    /// the last of the most rounds there can be, so there are never as many.
    Proved,
    /// How far the walk starts, less the count.
    Falling,
    /// What eight bits keep of the sum.
    Cut,
    /// Where the walk starts, whatever the count.
    Steady,
}

/// How a walk goes on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    /// Until none are left.
    CountingDown,
    /// Until the count is what the walk is told.
    CountingTo,
    /// While the count is less than what the walk is told.
    CountingBelow,
    /// Until none of three are left.
    ThreeRounds,
    /// The same, adding to a list in each round.
    Appending,
    /// Until none are left, the length one less each round.
    Shortening,
    /// Until none are left, another walk in each round.
    Nesting,
}

/// What a walk reads from outside it.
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

/// What a round adds: one more than the index where that is in range, and
/// a thousand where it is not.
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
        let at = b.binary_at(COUNT, Binary::Add, at, one);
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
    let done = if walk == Walk::CountingTo {
        b.compare(Relation::Equal, at, outside.rounds)
    } else {
        let zero = b.constant(COUNT, 0);
        b.compare(Relation::Equal, left, zero)
    };
    b.if_(done, &[], leave, go_on);
}

/// The sums of walks that start so far, go so many rounds and are within
/// such a length, for a machine with a word of 64 bits.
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
        let outside = Outside { from, rounds, list };
        let zero = b.constant(COUNT, 0);
        let left = if matches!(walk, Walk::ThreeRounds | Walk::Appending) {
            b.constant(COUNT, 3)
        } else {
            rounds
        };
        let none = b.constant(Class::Word, 0);
        let sum = b.loop_(&[zero, left, length, none], &[Class::Word], |b, state| {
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

/// How many comparisons each loop of `p` makes of an index.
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

/// `asked` is asked in one copy of the loop and not the other, and walks
/// come to what they did, whichever they take.
fn asks_once(asked: Index, walk: Walk, of: &[[u64; 3]]) {
    let p = walks(asked, walk, of);
    let once = in_range(&p).expect("a loop whose indexes rise");
    validate(&once).unwrap();
    let mut asked = asked_in_loops(&once);
    asked.sort_unstable();
    // A walk that goes on while its count is less asks that of each round.
    let own = usize::from(walk == Walk::CountingBelow);
    assert_eq!(asked, [own, own + 1]);
    assert_eq!(returned(&once, once.entry()), returned(&p, p.entry()));
}

/// The last index is the last there is, then one past it, and then no
/// round reaches the one the walk starts past.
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

/// The index of round `n` from the first, 0, is `16n + 16`, `32n + 16`,
/// `3n - 4` or `2n + 5`.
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

/// The first of these is greatest before the last round, the second
/// starts again from zero past 255, and the third never changes.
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

/// Rounds that add to a list are not written out, however few.
#[test]
fn asks_once_of_few_rounds_that_add_to_a_list() {
    asks_once(Index::Sum, Walk::Appending, &[[3, 3, 6], [3, 3, 5]]);
}

/// A few rounds are written out instead, and one loop is not copied for
/// the sake of what stands around another.
#[test]
fn leaves_known_rounds_and_nested_loops() {
    for walk in [Walk::ThreeRounds, Walk::Nesting] {
        assert!(in_range(&walks(Index::Sum, walk, &[[3, 3, 15]])).is_none());
    }
}

/// Two numbers of 16 bits can come to more than a word of 16.
#[test]
fn asks_every_round_where_the_last_index_may_not_fit_a_word() {
    let sums = [[3, 12, 15]];
    let mut p = walks_of_any_word(Index::Sum, Walk::CountingDown, &sums);
    p.bind_layout(Layout { word_bits: 16 }).unwrap();
    assert!(in_range(&p).is_none());
}
