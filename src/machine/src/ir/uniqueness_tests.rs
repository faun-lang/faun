use super::*;
use crate::ir::test_support::{self, BUFFERS};
use crate::ir::{BufferPosition, BufferSlice, Builder, Offset, Relation, Width, validate};

#[derive(Clone, Copy, Debug)]
enum Replacement {
    SameElement,
    Shared,
    DifferentIndex,
    InterveningStore,
    /// At the smaller of the length and the index, as an update clamps it.
    Clamped,
    /// At the same index, written as a constant of another class.
    IndexWrittenAgain,
    /// Passed around a loop as in `Ok(list)`: the start and length come before
    /// the buffer, and the index after it.
    CarriedAfterItsStart,
}

/// The index that the replacement writes, in a list of two elements.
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
        let unique = unique(&program, &test_support::owned_parameters(&program), &|_| {
            true
        });
        assert_eq!(
            unique.replaced.get(&result).map(Vec::as_slice),
            expected,
            "{case:?}"
        );
    }
}

/// A replacement can keep a field that it only copies from the old element.
/// This also works if the buffer is shared or the index is clamped.
///
/// It doesn't work if the field came from another index, or if the element was
/// written in between.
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
            let unique = unique(&program, &test_support::owned_parameters(&program), &|_| {
                plain
            });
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
        let found = unique(&p, &test_support::owned_parameters(&p), &|_| true);
        assert_eq!(found.grown.len(), usize::from(!alias));
        assert!(found.owned.is_empty());
    }
}

/// What a loop does with the list of bytes passed to it. The caller may share
/// the list.
#[derive(Clone, Copy, Debug)]
enum Carrying {
    /// Reads the list and reserves room in it. The reservation itself checks
    /// whether the list is shared.
    ReadsAndReserves,
    /// Pushes onto the list on every iteration. The push itself copies a
    /// shared list.
    Pushes,
    Replaces,
    /// Replaces on one path, and passes the list on unchanged on the other.
    ReplacesOnOnePath,
    /// Passes the list to an inner loop, which replaces on every iteration.
    ReplacesInAnInnerLoop,
}

/// Builds a loop that replaces the first byte of `list` in each of two
/// iterations.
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

/// Builds what a loop of `case` does with `list`, and returns the list for the
/// next iteration.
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

/// Builds a loop over a list that is passed in, and then a replacement in
/// another list. Every case then has a replacement in a list of bytes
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

/// A loop makes sure on entry that its buffer is unshared only if a write in
/// place depends on that. The write can be in the loop, on one of its paths,
/// or in an inner loop.
///
/// A loop that only reads and reserves, or pushes, would copy a shared list
/// for nothing. That is also true if the program replaces in a list of the
/// same shape elsewhere.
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
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            true
        });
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

/// A loop over a value of two cases, told apart by a tag that `is_told`
/// says it has. One is a list, and the other a number held where the first
/// holds the list's start. The loop answers with the number, or with the
/// first byte once it has replaced it.
fn either_number_or_list(is_told: bool) -> Program {
    let list = Class::Buffer(BUFFERS);
    let tag = Class::fixed(1);
    let word = Class::Word;
    let params = [("tag", tag), ("list", list), ("start", word), ("len", word)];
    let (mut program, main) = test_support::program_with_params("main", &params);
    program.define(main, |b, params| {
        let byte = Class::fixed(8);
        let shape = b.shape(&[byte]);
        let [zero, one, two] = [0, 1, 2].map(|value| b.constant(word, value));
        let is_number = b.constant(tag, 0);
        let seven = b.constant(byte, 7);
        let initial = [params[0], params[1], params[2], params[3], two];
        let answer = b.loop_(&initial, &[word], |b, state| {
            let &[tag, buffer, start, len, rounds] = state else {
                unreachable!("five parameters");
            };
            if is_told {
                let holds_number = b.compare(Relation::Equal, tag, is_number);
                b.exit_if(holds_number, |b| b.break_(&[start]));
            }
            let first = b.buffer_field(byte, shape, BufferPosition::new(buffer, start), 0);
            let done = b.compare(Relation::Equal, rounds, zero);
            b.exit_if(done, |b| {
                let first = b.convert(word, first);
                b.break_(&[first]);
            });
            let left = b.binary(Binary::Sub, rounds, one);
            let list = BufferSlice::new(buffer, start, len);
            let [next, front] = b.buffer_replace(list, zero, shape, &[seven]);
            b.continue_(&[tag, next, front, len, left]);
        });
        b.ret(&answer);
    });
    program
}

/// Copying the list on entry would write zero over the number.
#[test]
fn does_not_copy_on_entry_what_one_case_holds_a_number_in() {
    for is_told in [false, true] {
        let program = either_number_or_list(is_told);
        validate(&program).unwrap();
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            true
        });
        assert_eq!(found.owned.is_empty(), is_told);
    }
}

/// How often a natural is claimed before it is written back into its element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claimed {
    Once,
    /// Twice, because it is also compared after it is written back.
    TwiceAndReadAfter,
    /// Once, and released before the replacement.
    GivenUp,
}

/// Builds an element of a large natural and a byte, and replaces it with the
/// same natural and another byte.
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

/// A replacement can take over the last claim on a natural taken before it, if
/// that claim is still held. A later read of the natural needs a claim of its
/// own.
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
        let unique = unique(&program, &test_support::owned_parameters(&program), &|_| {
            false
        });
        assert_eq!(unique.kept.get(&result).map(Vec::as_slice), Some(&[0][..]));
        let claims = unique
            .kept_claims
            .get(&result)
            .map(|kept| kept.claims.clone());
        let last = (body, place(|op| matches!(op, Op::Claim { .. })));
        assert_eq!(claims, kept.then(|| vec![last]), "{case:?}");
    }
}

/// What is written next to the list when it is put back into its element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// The same natural as before, claimed once for each write.
    Kept,
    /// The same natural, claimed for one write only.
    ClaimedOnce,
    Another,
}

/// Builds an element of a list and a natural. One write takes the list out and
/// keeps the natural, and a second write puts the list back next to a natural.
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

/// A natural that both writes leave unchanged stays in its slot. If each write
/// has a claim for it, the first claim is kept.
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
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            false
        });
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

/// Builds a branch that writes an element in its first arm. A word read from
/// the element before the branch is put back in the second arm, or after the
/// branch if `past` is set.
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

/// The first arm's write doesn't happen between the read and a write in the
/// second arm. It can happen before a write after the branch.
#[test]
fn keeps_what_only_another_arm_writes_over() {
    for (past, kept) in [(false, &[vec![0]][..]), (true, &[])] {
        let program = put_back_in_an_arm(past);
        validate(&program).unwrap();
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            false
        });
        let found: Vec<_> = found.kept.into_values().collect();
        assert_eq!(found, kept, "{past}");
    }
}

/// What happens to the word next to a list while a loop works on the list
/// outside its element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Word {
    /// It is put back unchanged.
    PutBack,
    /// Another word is written.
    Changed,
    /// It is put back unchanged, but the emptied element is read first.
    Observed,
}

/// Builds an element of a list and a word that are both taken out before a
/// loop and put back after it.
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

/// Emptying an element can be skipped if nothing reads it before it is
/// refilled, even with a loop in between. A word that is put back unchanged
/// isn't written either.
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
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            false
        });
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
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            false
        });
        assert_eq!(
            found.replaced.len(),
            usize::from(!shared_entry && !shared_round)
        );
        assert!(found.owned.is_empty());
    }
}

/// The end of the list that `grow` adds to.
#[derive(Clone, Copy, Debug)]
enum End {
    Front,
    Back,
}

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

/// Builds a list with `grow`, then passes it to `grow` twice more through a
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
    let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
        true
    });
    assert_eq!(found.owned.len(), 1, "the loop copies a list it may share");
}

#[derive(Clone, Copy, Debug)]
enum Caller {
    /// Passes on the list that another call returned.
    PassesResult,
    PassesTwice,
    ReadsAfter,
    /// Passes the list through a function that ends in a call to `grow`.
    PassesThroughTailCall,
    /// Passes on one of two lists, and reads the other one later.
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
            let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
                true
            });
            // A loop that appends copies a list that may be shared before it
            // starts. A push tests this itself.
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

/// Builds a chain of functions that pass on a list, the last of which appends
/// to it. `main` reads the list again afterwards if `is_read_after` is set.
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
        let found = unique(&program, &test_support::owned_parameters(&program), &|_| {
            true
        });
        assert_eq!(found.owned.is_empty(), !is_read_after);
    }
}
