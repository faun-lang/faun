use super::*;
use crate::ir::test_support::{self, BUFFERS};
use crate::ir::{BufferPosition, BufferSlice, Builder, Offset, Relation, Width, validate};

#[derive(Clone, Copy, Debug)]
enum Replacement {
    SameElement,
    Shared,
    DifferentIndex,
    InterveningStore,
    /// At the least of the length and the index, as an update clamps it.
    Clamped,
    /// At the same number written again, as a byte.
    IndexWrittenAgain,
    /// Carried round a loop as a list in `Ok(l)` is: its start and length
    /// before its buffer, and the index after it.
    CarriedAfterItsStart,
}

/// Where the replacement writes: 1, of a sequence of 2, but for the cases
/// that change it.
fn replaced_at(b: &mut Builder, case: Replacement, [zero, one, two]: [ValueId; 3]) -> ValueId {
    match case {
        Replacement::DifferentIndex => zero,
        Replacement::IndexWrittenAgain => b.constant(Class::fixed(8), 1),
        Replacement::Clamped => {
            let past = b.compare(Relation::Less, two, one);
            b.if_(
                past,
                &[Class::Word],
                |b| b.yield_(&[two]),
                |b| b.yield_(&[one]),
            )[0]
        }
        _ => one,
    }
}

fn replacement(case: Replacement) -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let class = Class::fixed(8);
        let shape = b.shape(&[class; 2]);
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        let [three, four] = [3, 4].map(|value| b.constant(class, value));
        let empty = b.buffer_empty(BUFFERS, shape);
        let [buffer, start] =
            b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[four, three]);
        let [buffer, start] =
            b.buffer_push(BufferSlice::new(buffer, start, one), shape, &[three, four]);
        let at = b.binary(Binary::Add, start, one);
        let position = BufferPosition::new(buffer, at);
        let first = b.buffer_field(class, shape, position, 0);
        if matches!(case, Replacement::InterveningStore) {
            let address = b.buffer_at(position, shape);
            b.store(Width::Byte, address, Offset::Bytes(0), three);
        }
        let index = replaced_at(b, case, [zero, one, two]);
        let sequence = BufferSlice::new(buffer, start, two);
        let [written, front] = b.buffer_replace(sequence, index, shape, &[first, four]);
        let at = b.binary(Binary::Add, front, index);
        let read = BufferPosition::new(written, at);
        let value = b.buffer_field(class, shape, read, 0);
        if matches!(case, Replacement::Shared) {
            let old = b.buffer_field(class, shape, position, 0);
            let both = b.binary(Binary::Add, value, old);
            b.ret(&[both]);
            return;
        }
        b.ret(&[value]);
    });
    program
}

fn replacement_carried_after_its_start() -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let class = Class::fixed(8);
        let shape = b.shape(&[class; 2]);
        let [zero, one, two] = [0, 1, 2].map(|value| b.constant(Class::Word, value));
        let [three, four] = [3, 4].map(|value| b.constant(class, value));
        let empty = b.buffer_empty(BUFFERS, shape);
        let [buffer, start] =
            b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[four, three]);
        let [buffer, start] =
            b.buffer_push(BufferSlice::new(buffer, start, one), shape, &[three, four]);
        let read = b.loop_(&[start, two, buffer, one], &[class], |b, state| {
            let &[start, length, buffer, index] = state else {
                unreachable!("four parameters");
            };
            let at = b.binary(Binary::Add, start, index);
            let first = b.buffer_field(class, shape, BufferPosition::new(buffer, at), 0);
            let sequence = BufferSlice::new(buffer, start, length);
            let [written, front] = b.buffer_replace(sequence, index, shape, &[first, four]);
            let at = b.binary(Binary::Add, front, index);
            let value = b.buffer_field(class, shape, BufferPosition::new(written, at), 0);
            b.break_(&[value]);
        });
        let old = b.buffer_field(class, shape, BufferPosition::new(buffer, start), 0);
        let both = b.binary(Binary::Add, read[0], old);
        b.ret(&[both]);
    });
    program
}

#[test]
fn keeps_fields_only_in_the_unmodified_destination() {
    for (case, expected) in [
        (Replacement::SameElement, Some([0].as_slice())),
        (Replacement::Shared, None),
        (Replacement::DifferentIndex, Some([].as_slice())),
        (Replacement::InterveningStore, Some([].as_slice())),
        (Replacement::CarriedAfterItsStart, Some([0].as_slice())),
    ] {
        let program = match case {
            Replacement::CarriedAfterItsStart => replacement_carried_after_its_start(),
            _ => replacement(case),
        };
        validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        let result = program
            .walk_within(body)
            .find_map(|(op, results)| matches!(op, Op::BufferReplace { .. }).then(|| results[0]))
            .unwrap();
        let unique = unique(&program, &ownership::owned_parameters(&program), &|_| true);
        assert_eq!(
            unique.replaced.get(&result).map(Vec::as_slice),
            expected,
            "{case:?}"
        );
    }
}

/// A replacement's leaves read from its element with nothing written since
/// are kept whether or not the buffer is shared, the index clamped to the
/// length or not, and whether or not elements of the shape hold claims,
/// but not one read at another index or written since.
#[test]
fn keeps_fields_read_from_the_element_replaced() {
    for (case, expected) in [
        (Replacement::SameElement, Some([0].as_slice())),
        (Replacement::Shared, Some([0].as_slice())),
        (Replacement::Clamped, Some([0].as_slice())),
        (Replacement::IndexWrittenAgain, Some([0].as_slice())),
        (Replacement::DifferentIndex, None),
        (Replacement::InterveningStore, None),
    ] {
        let program = replacement(case);
        validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        let result = program
            .walk_within(body)
            .find_map(|(op, results)| matches!(op, Op::BufferReplace { .. }).then(|| results[0]))
            .unwrap();
        for plain in [true, false] {
            let unique = unique(&program, &ownership::owned_parameters(&program), &|_| plain);
            assert_eq!(
                unique.kept.get(&result).map(Vec::as_slice),
                expected,
                "{case:?}"
            );
        }
    }
}

fn optional_append(alias: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let empty = b.buffer_empty(BUFFERS, shape);
        let [zero, one, two] = [0, 1, 2].map(|n| b.constant(Class::Word, n));
        let result = b.loop_(&[empty, zero, zero, two, empty], &[Class::Word], |b, x| {
            let done = b.compare(Relation::Equal, x[3], zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[x[2]]),
                |b| {
                    let next = b.binary(Binary::Sub, x[3], one);
                    let skip = b.compare(Relation::Equal, next, zero);
                    b.if_(
                        skip,
                        &[],
                        |b| {
                            let second = if alias { x[0] } else { x[4] };
                            b.continue_(&[x[0], x[1], x[2], next, second]);
                        },
                        |b| {
                            let seq = BufferSlice::new(x[0], x[1], x[2]);
                            let [data, start] = b.buffer_append(seq, shape, &[x[3]]);
                            let len = b.binary(Binary::Add, x[2], one);
                            b.continue_(&[data, start, len, next, x[4]]);
                        },
                    );
                },
            );
        });
        b.ret(&result);
    });
    p
}

#[test]
fn skipping_a_write_preserves_only_an_exclusive_transfer() {
    for alias in [false, true] {
        let p = optional_append(alias);
        validate(&p).unwrap();
        let found = unique(&p, &ownership::owned_parameters(&p), &|_| true);
        assert_eq!(found.grown.len(), usize::from(!alias));
        assert!(found.owned.is_empty());
    }
}

/// What a loop does with the list of bytes passed to it, which its caller
/// may share.
#[derive(Clone, Copy, Debug)]
enum Carrying {
    /// Reads it and reserves room in it, as a reader does before it reads
    /// more: the reservation tests for other owners itself.
    ReadsAndReserves,
    /// Pushes onto it on every iteration, which copies a shared one itself.
    Pushes,
    Replaces,
    /// Replaces on one path, and passes it on unchanged on the other.
    ReplacesOnOnePath,
    /// Passes it to an inner loop, which replaces on every iteration.
    ReplacesInAnInnerLoop,
}

/// `list` after a loop replaces its first byte on each of two iterations.
fn replacing_loop(b: &mut Builder, list: BufferSlice, shape: ShapeId) -> [ValueId; 2] {
    let [zero, one, two] = [0, 1, 2].map(|value| b.constant(Class::Word, value));
    let seven = b.constant(Class::fixed(8), 7);
    let BufferSlice { buffer, start, len } = list;
    let results = [Class::Buffer(BUFFERS), Class::Word];
    let replaced = b.loop_(&[buffer, start, len, two], &results, |b, state| {
        let &[buffer, start, len, rounds] = state else {
            unreachable!("four parameters");
        };
        let done = b.compare(Relation::Equal, rounds, zero);
        b.if_(
            done,
            &[],
            |b| b.break_(&[buffer, start]),
            |b| {
                let left = b.binary(Binary::Sub, rounds, one);
                let list = BufferSlice::new(buffer, start, len);
                let [written, front] = b.buffer_replace(list, zero, shape, &[seven]);
                b.continue_(&[written, front, len, left]);
            },
        );
    });
    [replaced[0], replaced[1]]
}

/// The list that a loop of `case` passes to its next iteration.
fn carried_on(
    b: &mut Builder,
    case: Carrying,
    list: BufferSlice,
    shape: ShapeId,
    left: ValueId,
) -> [ValueId; 2] {
    let [zero, one] = [0, 1].map(|value| b.constant(Class::Word, value));
    let seven = b.constant(Class::fixed(8), 7);
    match case {
        Carrying::ReadsAndReserves => b.buffer_reserve(list, one, shape),
        Carrying::Pushes => b.buffer_push(list, shape, &[seven]),
        Carrying::Replaces => b.buffer_replace(list, zero, shape, &[seven]),
        Carrying::ReplacesOnOnePath => {
            let ending = b.compare(Relation::Equal, left, zero);
            let passed = b.if_(
                ending,
                &[Class::Buffer(BUFFERS), Class::Word],
                |b| {
                    let written = b.buffer_replace(list, zero, shape, &[seven]);
                    b.yield_(&written);
                },
                |b| b.yield_(&[list.buffer, list.start]),
            );
            [passed[0], passed[1]]
        }
        Carrying::ReplacesInAnInnerLoop => replacing_loop(b, list, shape),
    }
}

/// A loop over a list of bytes passed in. A replacement in another list
/// of bytes follows it, so that every case replaces in a list of bytes
/// somewhere.
fn carrying(case: Carrying) -> Program {
    let list = Class::Buffer(BUFFERS);
    let params = [("list", list), ("start", Class::Word), ("len", Class::Word)];
    let (mut program, main) = test_support::program_with_params("main", &params);
    program.define(main, |b, params| {
        let byte = Class::fixed(8);
        let shape = b.shape(&[byte]);
        let [zero, one, two] = [0, 1, 2].map(|value| b.constant(Class::Word, value));
        let initial = [params[0], params[1], params[2], two];
        let read = b.loop_(&initial, &[byte], |b, state| {
            let &[buffer, start, len, rounds] = state else {
                unreachable!("four parameters");
            };
            let first = b.buffer_field(byte, shape, BufferPosition::new(buffer, start), 0);
            let done = b.compare(Relation::Equal, rounds, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[first]),
                |b| {
                    let left = b.binary(Binary::Sub, rounds, one);
                    let list = BufferSlice::new(buffer, start, len);
                    let [next, front] = carried_on(b, case, list, shape, left);
                    b.continue_(&[next, front, len, left]);
                },
            );
        });
        let empty = b.buffer_empty(BUFFERS, shape);
        let pushed = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[read[0]]);
        let other = BufferSlice::new(pushed[0], pushed[1], one);
        let [written, front] = b.buffer_replace(other, zero, shape, &[read[0]]);
        let value = b.buffer_field(byte, shape, BufferPosition::new(written, front), 0);
        b.ret(&[value]);
    });
    program
}

/// A loop establishes that its buffer is unique on entry only where a
/// write in place relies on it: in the loop, on one of its paths, or in an
/// inner loop that the buffer is passed to. A loop that only reads its
/// buffer and reserves room in it, or pushes onto it, would copy a shared
/// one for nothing,
/// though the program replaces in a list of that shape elsewhere.
#[test]
fn owns_on_entry_only_a_buffer_written_in_place() {
    for (case, in_place) in [
        (Carrying::ReadsAndReserves, 0),
        (Carrying::Pushes, 0),
        (Carrying::Replaces, 1),
        (Carrying::ReplacesOnOnePath, 1),
        (Carrying::ReplacesInAnInnerLoop, 1),
    ] {
        let program = carrying(case);
        validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        let outer = program
            .walk(body)
            .find_map(|(op, _)| match *op {
                Op::Loop { body, .. } => Some(body),
                _ => None,
            })
            .unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| true);
        // The replacement after the loop is in a list built there.
        assert_eq!(found.replaced.len(), in_place + 1, "{case:?}");
        assert!(found.grown.is_empty(), "{case:?}");
        let owned: Vec<_> = found
            .owned
            .iter()
            .map(|(&body, owned)| (body, owned.len(), owned[0].by))
            .collect();
        let expected = if in_place == 0 {
            vec![]
        } else {
            vec![(outer, 1, Rewrite::Replacing)]
        };
        assert_eq!(owned, expected, "{case:?}");
    }
}

/// How the natural an element is written back with is claimed first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claimed {
    /// Once, for the replacement.
    Once,
    /// Twice, and compared once it is written back.
    TwiceAndReadAfter,
    /// Once, and given up before the replacement.
    GivenUp,
}

/// An element of a large natural and a byte, written back with the
/// natural as read and another byte.
fn written_back(case: Claimed) -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let byte = Class::fixed(8);
        let shape = b.shape(&[Class::Natural, byte]);
        let [zero, one] = [0, 1].map(|value| b.constant(Class::Word, value));
        let large = b.constant(Class::Natural, u64::MAX);
        let [three, four] = [3, 4].map(|value| b.constant(byte, value));
        let empty = b.buffer_empty(BUFFERS, shape);
        let pushed = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[large, three]);
        let [buffer, start] = pushed;
        let held = b.buffer_field(Class::Natural, shape, BufferPosition::new(buffer, start), 0);
        b.claim(held);
        match case {
            Claimed::Once => {}
            Claimed::TwiceAndReadAfter => b.claim(held),
            Claimed::GivenUp => b.release(held),
        }
        let sequence = BufferSlice::new(buffer, start, one);
        let [written, front] = b.buffer_replace(sequence, zero, shape, &[held, four]);
        let read = b.buffer_field(byte, shape, BufferPosition::new(written, front), 1);
        let read = b.convert(Class::Word, read);
        if case == Claimed::TwiceAndReadAfter {
            let same = b.compare(Relation::Equal, held, large);
            let both = b.binary(Binary::Add, read, same);
            b.ret(&[both]);
            return;
        }
        b.ret(&[read]);
    });
    program
}

/// The claim a replacement keeps is the last one taken before it, where
/// it is still held there: reading the value afterwards takes a claim of
/// its own, and a claim given up before the replacement is not one for it.
#[test]
fn keeps_the_claim_taken_for_a_replacement() {
    for (case, kept) in [
        (Claimed::Once, true),
        (Claimed::TwiceAndReadAfter, true),
        (Claimed::GivenUp, false),
    ] {
        let program = written_back(case);
        let body = program.function(program.entry()).body().unwrap();
        let ops: Vec<_> = program.walk(body).collect();
        let place = |wanted: fn(&Op) -> bool| {
            let found = ops.iter().rposition(|(op, _)| wanted(op));
            found.expect("an instruction of the kind")
        };
        let result = ops[place(|op| matches!(op, Op::BufferReplace { .. }))].1[0];
        let unique = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        // Taking and giving up a claim writes no buffer.
        assert_eq!(unique.kept.get(&result).map(Vec::as_slice), Some(&[0][..]));
        let claims = unique
            .kept_claims
            .get(&result)
            .map(|kept| kept.claims.clone());
        let last = (body, place(|op| matches!(op, Op::Claim { .. })));
        assert_eq!(claims, kept.then(|| vec![last]), "{case:?}");
    }
}

/// What a refill writes beside the list taken out of an element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// The natural there before, with a claim for each write.
    Kept,
    /// That, with a claim for one write only.
    ClaimedOnce,
    /// Another natural.
    Another,
}

/// An element of a list and a natural with the list taken out, by a write
/// that leaves the natural, and then put back beside a natural.
fn refilled(case: Beside) -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let list = Class::Buffer(BUFFERS);
        let shape = b.shape(&[list, Class::Natural]);
        let [zero, one] = [0, 1].map(|value| b.constant(Class::Word, value));
        let large = b.constant(Class::Natural, u64::MAX);
        let nothing = b.buffer_empty(BUFFERS, shape);
        let none = BufferSlice::new(nothing, zero, zero);
        let [rows, start] = b.buffer_push(none, shape, &[nothing, large]);
        let at = BufferPosition::new(rows, start);
        let natural = b.buffer_field(Class::Natural, shape, at, 1);
        b.claim(natural);
        if case == Beside::Kept {
            b.claim(natural);
        }
        let taken = BufferSlice::new(rows, start, one);
        let [hole, start] = b.buffer_replace(taken, zero, shape, &[nothing, natural]);
        let beside = if case == Beside::Another {
            large
        } else {
            natural
        };
        let hole = BufferSlice::new(hole, start, one);
        b.buffer_replace(hole, zero, shape, &[nothing, beside]);
        b.ret(&[zero]);
    });
    program
}

/// What both writes leave as it was stays in the slot, on the first claim
/// taken for it where there is one for each.
#[test]
fn keeps_what_a_refill_leaves_as_it_was() {
    for (case, clears, claims) in [
        (Beside::Kept, true, Some(1)),
        (Beside::ClaimedOnce, true, None),
        (Beside::Another, false, None),
    ] {
        let program = refilled(case);
        validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        let writes: Vec<_> = program
            .walk(body)
            .filter(|(op, _)| matches!(op, Op::BufferReplace { .. }))
            .map(|(_, results)| results[0])
            .collect();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        assert_eq!(found.cleared.contains(&writes[0]), clears, "{case:?}");
        assert_eq!(
            found
                .kept_claims
                .get(&writes[1])
                .map(|kept| kept.claims.len()),
            claims,
            "{case:?}"
        );
    }
}

/// A word read from an element and put back, with another, in the second
/// arm of a branch whose first writes the element too, or `past` it.
fn put_back_in_an_arm(past: bool) -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let shape = b.shape(&[Class::Word, Class::Word]);
        let [zero, one, five] = [0, 1, 5].map(|value| b.constant(Class::Word, value));
        let nothing = b.buffer_empty(BUFFERS, shape);
        let none = BufferSlice::new(nothing, zero, zero);
        let [rows, start] = b.buffer_push(none, shape, &[five, five]);
        let word = b.buffer_field(Class::Word, shape, BufferPosition::new(rows, start), 0);
        let taken = BufferSlice::new(rows, start, one);
        let first = b.compare(Relation::Equal, word, one);
        let written =
            |b: &mut Builder, words: &[ValueId]| b.buffer_replace(taken, zero, shape, words);
        let filled = b.if_(
            first,
            &[Class::Buffer(BUFFERS), Class::Word],
            |b| {
                let filled = written(b, &[one, one]);
                b.yield_(&filled);
            },
            |b| {
                let filled = if past {
                    [rows, start]
                } else {
                    written(b, &[word, one])
                };
                b.yield_(&filled);
            },
        );
        if past {
            written(b, &[word, one]);
        }
        let read = b.buffer_field(
            Class::Word,
            shape,
            BufferPosition::new(filled[0], filled[1]),
            1,
        );
        b.ret(&[read]);
    });
    program
}

/// A write in the arm of a branch not taken is not between a reading before
/// the branch and a write in the other arm. It may be before one past it.
#[test]
fn keeps_what_only_another_arm_writes_over() {
    for (past, kept) in [(false, &[vec![0]][..]), (true, &[])] {
        let program = put_back_in_an_arm(past);
        validate(&program).unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        // The write in the first arm puts nothing back.
        let found: Vec<_> = found.kept.into_values().collect();
        assert_eq!(found, kept, "{past}");
    }
}

/// What becomes of the word beside the list a loop works on while it is
/// out of its element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Word {
    /// It is put back as it was.
    PutBack,
    /// Another is put there.
    Changed,
    /// It is put back, after the emptied element is read.
    Observed,
}

/// An element of a list and a word with both taken out, a loop, and both
/// put back.
fn refilled_after_a_loop(case: Word) -> Program {
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let list = Class::Buffer(BUFFERS);
        let shape = b.shape(&[list, Class::Word]);
        let [zero, one, five] = [0, 1, 5].map(|value| b.constant(Class::Word, value));
        let nothing = b.buffer_empty(BUFFERS, shape);
        let none = BufferSlice::new(nothing, zero, zero);
        let [rows, start] = b.buffer_push(none, shape, &[nothing, five]);
        let at = BufferPosition::new(rows, start);
        let word = b.buffer_field(Class::Word, shape, at, 1);
        let taken = BufferSlice::new(rows, start, one);
        let [hole, start] = b.buffer_replace(taken, zero, shape, &[nothing, zero]);
        let counted = b.loop_(&[zero], &[Class::Word], |b, state| {
            let done = b.compare(Relation::Equal, state[0], five);
            b.exit_if(done, |b| b.break_(&[state[0]]));
            let next = b.binary(Binary::Add, state[0], one);
            b.continue_(&[next]);
        })[0];
        let seen = if case == Word::Observed {
            b.buffer_field(Class::Word, shape, BufferPosition::new(hole, start), 1)
        } else {
            zero
        };
        let beside = if case == Word::Changed { one } else { word };
        let hole = BufferSlice::new(hole, start, one);
        let [full, start] = b.buffer_replace(hole, zero, shape, &[nothing, beside]);
        let read = b.buffer_field(Class::Word, shape, BufferPosition::new(full, start), 1);
        let sum = b.binary(Binary::Add, read, counted);
        let sum = b.binary(Binary::Add, sum, seen);
        b.ret(&[sum]);
    });
    program
}

/// Nothing between the two writes, a loop included, sees an element whose
/// only use refills it, and a word put back as it was need not be written.
#[test]
fn skips_emptying_an_element_nothing_sees_before_its_refill() {
    for (case, clears, unwritten) in [
        (Word::PutBack, true, true),
        (Word::Changed, true, false),
        (Word::Observed, false, false),
    ] {
        let program = refilled_after_a_loop(case);
        validate(&program).unwrap();
        let body = program.function(program.entry()).body().unwrap();
        let writes: Vec<_> = program
            .walk(body)
            .filter(|(op, _)| matches!(op, Op::BufferReplace { .. }))
            .map(|(_, results)| results[0])
            .collect();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        assert_eq!(found.cleared.contains(&writes[0]), clears, "{case:?}");
        let left = found.replaced.get(&writes[1]);
        assert_eq!(
            left.is_some_and(|left| left.contains(&1)),
            unwritten,
            "{case:?}"
        );
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one managed loop fixture varying entry and back edge ownership"
)]
fn managed_loop_replacement_requires_private_entry_and_back_edge() {
    for (shared_entry, shared_round) in [(false, false), (true, false), (false, true)] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let word = Class::Word;
            let inner = b.shape(&[word]);
            let outer = b.shape(&[Class::Buffer(BUFFERS), word]);
            let [zero, one] = [0, 1].map(|n| b.constant(word, n));
            let list = b.buffer_empty(BUFFERS, inner);
            let table = b.buffer_empty(BUFFERS, outer);
            let [rows, start] =
                b.buffer_push(BufferSlice::new(table, zero, zero), outer, &[list, zero]);
            let result = b.loop_(&[rows, start, one], &[word], |b, state| {
                let [table, from, len] = state else {
                    unreachable!()
                };
                let old = b.buffer_field(word, outer, BufferPosition::new(*table, *from), 1);
                let done = b.compare(Relation::Equal, old, one);
                b.if_(
                    done,
                    &[],
                    |b| b.break_(&[old]),
                    |b| {
                        let [next, at] = b.buffer_replace(
                            BufferSlice::new(*table, *from, *len),
                            zero,
                            outer,
                            &[list, one],
                        );
                        if shared_round {
                            b.claim(next);
                        }
                        b.continue_(&[next, at, *len]);
                    },
                );
            });
            let previous = if shared_entry {
                b.buffer_field(word, outer, BufferPosition::new(rows, start), 1)
            } else {
                zero
            };
            let sum = b.binary(Binary::Add, result[0], previous);
            b.ret(&[sum]);
        });
        validate(&program).unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        assert_eq!(
            found.replaced.len(),
            usize::from(!shared_entry && !shared_round)
        );
        assert!(found.owned.is_empty());
    }
}

/// Which end of its list `grow` writes at.
#[derive(Clone, Copy, Debug)]
enum End {
    Front,
    Back,
}

/// `grow`, which adds one word to its list on each of two iterations.
fn declare_grow(program: &mut Program, end: End) -> FunctionId {
    let word = Class::Word;
    let list = [Class::Buffer(BUFFERS), word, word];
    let grow = program.declare("grow", &list, &list);
    program.define(grow, |b, list| {
        let shape = b.shape(&[word]);
        let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
        let state = [list[0], list[1], list[2], two];
        let grown = b.loop_(&state, &[Class::Buffer(BUFFERS), word, word], |b, state| {
            let &[buffer, start, len, left] = state else {
                unreachable!("four parameters");
            };
            let sequence = BufferSlice::new(buffer, start, len);
            let [buffer, start] = match end {
                End::Front => b.buffer_push(sequence, shape, &[left]),
                End::Back => b.buffer_append(sequence, shape, &[left]),
            };
            let len = b.binary(Binary::Add, len, one);
            let left = b.binary(Binary::Sub, left, one);
            let done = b.compare(Relation::Equal, left, zero);
            b.if_(
                done,
                &[],
                |b| b.break_(&[buffer, start, len]),
                |b| b.continue_(&[buffer, start, len, left]),
            );
        });
        b.ret(&grown);
    });
    grow
}

/// A list built by a call to `grow`, then passed to it twice more through a
/// function that ends in a tail call. Returns the sum of the lists' ends.
fn grown_twice_through_a_tail_call() -> Program {
    let (mut program, main) = test_support::program("main");
    let word = Class::Word;
    let list = [Class::Buffer(BUFFERS), word, word];
    let grow = declare_grow(&mut program, End::Back);
    let forward = program.declare("forward", &list, &list);
    program.define(forward, |b, list| b.tail_call(grow, list));
    program.define(main, |b, _| {
        let shape = b.shape(&[word]);
        let zero = b.constant(word, 0);
        let empty = b.buffer_empty(BUFFERS, shape);
        let base = b.call(grow, &[empty, zero, zero]);
        let first = b.call(forward, &base);
        let second = b.call(forward, &base);
        let read_end = |b: &mut Builder, list: &[ValueId]| {
            let one = b.constant(word, 1);
            let before = b.binary(Binary::Sub, list[2], one);
            let at = b.binary(Binary::Add, list[1], before);
            b.buffer_field(word, shape, BufferPosition::new(list[0], at), 0)
        };
        let values = [&first, &second, &base].map(|list| read_end(b, list));
        let sum = b.binary(Binary::Add, values[0], values[1]);
        let sum = b.binary(Binary::Add, sum, values[2]);
        b.ret(&[sum]);
    });
    program
}

#[test]
fn list_passed_by_a_tail_call_may_not_be_empty() {
    let program = grown_twice_through_a_tail_call();
    validate(&program).unwrap();
    let found = unique(&program, &ownership::owned_parameters(&program), &|_| true);
    assert_eq!(found.owned.len(), 1, "the loop copies a list it may share");
}

/// How `main` uses a list between building it and passing it to `grow`.
#[derive(Clone, Copy, Debug)]
enum Caller {
    /// Passes on what another call returned.
    PassesResult,
    /// Passes one list to two calls.
    PassesTwice,
    /// Reads the list after the call.
    ReadsAfter,
    /// Passes it through a function that ends in a call to `grow`.
    PassesThroughTailCall,
    /// Passes on one of two lists, the other of which it reads later.
    PassesEither,
}

fn grown_by(caller: Caller, end: End) -> Program {
    let (mut program, main) = test_support::program("main");
    let word = Class::Word;
    let list = [Class::Buffer(BUFFERS), word, word];
    let grow = declare_grow(&mut program, end);
    let forward = program.declare("forward", &list, &list);
    program.define(forward, |b, list| b.tail_call(grow, list));
    program.define(main, |b, _| {
        let shape = b.shape(&[word]);
        let zero = b.constant(word, 0);
        let empty = b.buffer_empty(BUFFERS, shape);
        let built = b.call(grow, &[empty, zero, zero]);
        let grown = match caller {
            Caller::PassesThroughTailCall => b.call(forward, &built),
            Caller::PassesEither => {
                let other = b.call(grow, &[empty, zero, zero]);
                let read = b.buffer_field(word, shape, BufferPosition::new(built[0], built[1]), 0);
                let list = b.if_(read, &list, |b| b.yield_(&built), |b| b.yield_(&other));
                let grown = b.call(grow, &list);
                b.buffer_field(word, shape, BufferPosition::new(other[0], other[1]), 0);
                let kept = b.call(grow, &other);
                let len = b.binary(Binary::Add, grown[2], kept[2]);
                vec![grown[0], grown[1], len]
            }
            _ => b.call(grow, &built),
        };
        let mut sum = grown[2];
        if matches!(caller, Caller::PassesTwice) {
            let again = b.call(grow, &built);
            sum = b.binary(Binary::Add, sum, again[2]);
        }
        if matches!(caller, Caller::ReadsAfter) {
            let read = b.buffer_field(word, shape, BufferPosition::new(built[0], built[1]), 0);
            sum = b.binary(Binary::Add, sum, read);
        }
        b.ret(&[sum]);
    });
    program
}

#[test]
fn unshared_only_where_every_caller_gives_its_list_up() {
    for (caller, is_unshared) in [
        (Caller::PassesResult, true),
        (Caller::PassesThroughTailCall, true),
        (Caller::PassesTwice, false),
        (Caller::ReadsAfter, false),
        (Caller::PassesEither, false),
    ] {
        for end in [End::Front, End::Back] {
            let program = grown_by(caller, end);
            validate(&program).unwrap();
            let found = unique(&program, &ownership::owned_parameters(&program), &|_| true);
            // An append's loop copies a list it may share, and a push tests.
            let (grown, owned) = match end {
                End::Front => (is_unshared, false),
                End::Back => (true, !is_unshared),
            };
            assert_eq!(found.grown.len(), usize::from(grown), "{caller:?} {end:?}");
            assert_eq!(found.owned.len(), usize::from(owned), "{caller:?} {end:?}");
            test_support::settled(&program, |_| {});
        }
    }
}

/// A chain of functions, each passing its list to the next, the last of
/// which appends to it. `main` passes a list it does or does not read again.
fn passed_down(depth: usize, is_read_after: bool) -> Program {
    let (mut program, main) = test_support::program("main");
    let word = Class::Word;
    let list = [Class::Buffer(BUFFERS), word, word];
    let mut next = declare_grow(&mut program, End::Back);
    for at in 0..depth {
        let through = program.declare(&format!("through{at}"), &list, &list);
        program.define(through, |b, list| {
            let returned = b.call(next, list);
            b.ret(&returned);
        });
        next = through;
    }
    program.define(main, |b, _| {
        let shape = b.shape(&[word]);
        let zero = b.constant(word, 0);
        let empty = b.buffer_empty(BUFFERS, shape);
        let built = b.call(next, &[empty, zero, zero]);
        let grown = b.call(next, &built);
        let mut sum = grown[2];
        if is_read_after {
            let read = b.buffer_field(word, shape, BufferPosition::new(built[0], built[1]), 0);
            sum = b.binary(Binary::Add, sum, read);
        }
        b.ret(&[sum]);
    });
    program
}

#[test]
fn follows_a_list_through_a_chain_of_calls() {
    for is_read_after in [false, true] {
        let program = passed_down(100, is_read_after);
        validate(&program).unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| true);
        assert_eq!(found.owned.is_empty(), !is_read_after);
    }
}
