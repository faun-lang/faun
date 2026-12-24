use super::test_support::{left_unread, returned};
use super::{
    Binary, Builder, Class, Op, Program, Relation, Residue, Termination, ValueId, rotate, validate,
};

/// `value` as a word no pass knows before the program runs: what a loop
/// iterating no times leaves with.
fn opaque(b: &mut Builder, value: u64) -> ValueId {
    let value = b.constant(Class::Word, value);
    b.loop_(&[value], &[Class::Word], |b, state| b.break_(&[state[0]]))[0]
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Start {
    Constant,
    Runtime,
}

/// The numbers from `start` to fifteen added up, the start known before
/// the program runs or not.
fn count(start: u64, source: Start) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = if source == Start::Constant {
            b.constant(Class::Word, start)
        } else {
            opaque(b, start)
        };
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[start, zero], &[Class::Word], |b, state| {
            let (at, sum) = (state[0], state[1]);
            let limit = b.constant(Class::Word, 16);
            let more = b.compare(Relation::Less, at, limit);
            let left = b.if_(
                more,
                &[Class::Word],
                |b| {
                    let one = b.constant(Class::Word, 1);
                    let next = b.binary(Binary::Add, at, one);
                    let sum = b.binary(Binary::Add, sum, at);
                    b.continue_(&[next, sum]);
                },
                |b| b.yield_(&[sum]),
            );
            b.break_(&left);
        });
        b.ret(&result);
    });
    p
}

/// Where `expected` is among the numbers from `start` to fifteen, or
/// sixteen: a walk that stops at what it seeks or at the end.
fn search(start: u64, source: Start, expected: u64) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = if source == Start::Constant {
            b.constant(Class::Word, start)
        } else {
            opaque(b, start)
        };
        let expected = opaque(b, expected);
        let result = b.loop_(&[start], &[Class::Word], |b, state| {
            let at = state[0];
            let limit = b.constant(Class::Word, 16);
            let more = b.compare(Relation::Less, at, limit);
            let left = b.if_(
                more,
                &[Class::Word],
                |b| {
                    let hit = b.compare(Relation::Equal, at, expected);
                    let found = b.if_(
                        hit,
                        &[Class::Word],
                        |b| b.yield_(&[at]),
                        |b| {
                            let one = b.constant(Class::Word, 1);
                            let next = b.binary(Binary::Add, at, one);
                            b.continue_(&[next]);
                        },
                    );
                    b.yield_(&found);
                },
                |b| b.yield_(&[at]),
            );
            b.break_(&left);
        });
        b.ret(&result);
    });
    p
}

/// Whether the entry asks anything before its last loop, and whether that
/// loop asks whether it is done before anything else, as one not written
/// again does.
fn laid_out(p: &Program) -> (bool, bool) {
    let entry = p.function(p.entry()).body().unwrap();
    let guarded = p.walk(entry).any(|(op, _)| matches!(op, Op::If { .. }));
    let body = p
        .every(entry)
        .filter_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        })
        .last()
        .unwrap();
    let asks_first = p
        .walk(body)
        .map(|(op, _)| op)
        .find(|op| !matches!(op, Op::Constant { .. }))
        .is_some_and(|op| {
            matches!(
                op,
                Op::Compare {
                    relation: Relation::Less,
                    ..
                }
            )
        });
    (guarded, asks_first)
}

#[test]
fn rotates_guaranteed_loop_without_entry_check() {
    let source = count(0, Start::Constant);
    validate(&source).unwrap();
    let value = rotate(&source);
    validate(&value).unwrap();
    // No question before it, and its own at the bottom.
    assert_eq!(laid_out(&value), (false, false));
    assert_eq!(returned(&value, value.entry()), [120u8.into()]);
}

#[test]
fn retains_entry_check_for_optional_loop() {
    for start in [0, 5, 16, 20] {
        let source = count(start, Start::Runtime);
        validate(&source).unwrap();
        let value = rotate(&source);
        validate(&value).unwrap();
        assert_eq!(laid_out(&value), (true, false), "from {start}");
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry()),
            "from {start}"
        );
    }
}

#[test]
fn rotates_guaranteed_search_to_latch_check() {
    for expected in [0, 1, 7, 15, 16, 99] {
        let source = search(0, Start::Constant, expected);
        validate(&source).unwrap();
        let value = rotate(&source);
        validate(&value).unwrap();
        assert_eq!(laid_out(&value), (false, false), "seeking {expected}");
        assert_eq!(
            returned(&value, value.entry()),
            [expected.min(16).into()],
            "seeking {expected}"
        );
    }
}

/// Written again it would have its question twice, for the walk that may
/// be over before it starts: it is left as it was written.
#[test]
fn leaves_optional_search_unrotated() {
    for (start, expected) in [(0, 3), (5, 3), (16, 3), (20, 20), (4, 4)] {
        let source = search(start, Start::Runtime, expected);
        validate(&source).unwrap();
        let value = rotate(&source);
        validate(&value).unwrap();
        assert_eq!(laid_out(&value), (false, true), "from {start}");
        assert_eq!(
            returned(&value, value.entry()),
            returned(&source, source.entry()),
            "from {start} seeking {expected}"
        );
    }
}

/// A loop whose step stops the program instead of iterating, started below
/// its limit or not known to be.
#[test]
fn leaves_loop_whose_step_never_iterates() {
    for source in [Start::Constant, Start::Runtime] {
        let (mut p, main) = Program::new("main");
        let stop = p.declare_never("stop", &[]);
        p.define(stop, |b, _| {
            b.call(stop, &[]);
        });
        p.define(main, |b, _| {
            let start = if source == Start::Constant {
                b.constant(Class::Word, 3)
            } else {
                opaque(b, 3)
            };
            let result = b.loop_(&[start], &[Class::Word], |b, state| {
                let limit = b.constant(Class::Word, 16);
                let more = b.compare(Relation::Less, state[0], limit);
                let left = b.if_(
                    more,
                    &[Class::Word],
                    |b| {
                        b.call(stop, &[]);
                    },
                    |b| b.yield_(&[state[0]]),
                );
                b.break_(&left);
            });
            b.ret(&result);
        });
        validate(&p).unwrap();
        validate(&rotate(&p)).unwrap();
    }
}

/// The even numbers below sixteen added up, the step a constant the loop
/// writes before its question and reads only when it iterates.
fn stepped_by_header_constant() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = opaque(b, 0);
        let zero = b.constant(Class::Word, 0);
        let result = b.loop_(&[start, zero], &[Class::Word], |b, state| {
            let (at, sum) = (state[0], state[1]);
            let step = b.constant(Class::Word, 2);
            let limit = b.constant(Class::Word, 16);
            let more = b.compare(Relation::Less, at, limit);
            let left = b.if_(
                more,
                &[Class::Word],
                |b| {
                    let next = b.binary(Binary::Add, at, step);
                    let sum = b.binary(Binary::Add, sum, at);
                    b.continue_(&[next, sum]);
                },
                |b| b.yield_(&[sum]),
            );
            b.break_(&left);
        });
        b.ret(&result);
    });
    p
}

#[test]
fn writes_step_constant_only_where_step_reads_it() {
    let source = stepped_by_header_constant();
    validate(&source).unwrap();
    let value = rotate(&source);
    validate(&value).unwrap();
    assert!(laid_out(&value).0);
    assert_eq!(Residue::of(&value).unused_values, 0);
    assert_eq!(returned(&value, value.entry()), [56u8.into()]);
}

#[test]
fn a_rotated_loop_that_may_hang_stays_unread() {
    let left = |termination| {
        left_unread(count(0, Start::Runtime), termination, |p| {
            let rotated = rotate(&p);
            assert_ne!(rotated.ops.len(), p.ops.len(), "nothing was rotated");
            rotated
        })
    };
    assert_eq!(left(Termination::MayHang), 1);
    assert_eq!(left(Termination::Unsaid), 1);
    assert_eq!(left(Termination::Ends), 0);
}
