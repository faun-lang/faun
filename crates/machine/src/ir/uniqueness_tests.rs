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
        assert_eq!(found.appended.len(), usize::from(!alias));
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
/// buffer and reserves room in it would copy a shared one for nothing,
/// though the program replaces in a list of that shape elsewhere.
#[test]
fn owns_on_entry_only_a_buffer_written_in_place() {
    for (case, in_place) in [
        (Carrying::ReadsAndReserves, 0),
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

#[test]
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

#[test]
fn ignores_only_writes_on_the_opposite_arm() {
    for opposite in [true, false] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let word = Class::Word;
            let shape = b.shape(&[word]);
            let [zero, one] = [0, 1].map(|n| b.constant(word, n));
            let empty = b.buffer_empty(BUFFERS, shape);
            let [rows, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[one]);
            let at = BufferPosition::new(rows, start);
            let field = b.buffer_field(word, shape, at, 0);
            let store = |b: &mut Builder| {
                let address = b.buffer_at(at, shape);
                b.store(Width::Word, address, Offset::Words(0), zero);
            };
            let result = b.if_(
                field,
                &[word],
                |b| {
                    if opposite {
                        store(b);
                    }
                    b.yield_(&[zero]);
                },
                |b| {
                    if !opposite {
                        store(b);
                    }
                    let [written, pos] =
                        b.buffer_replace(BufferSlice::new(rows, start, one), zero, shape, &[field]);
                    let current = b.buffer_field(word, shape, BufferPosition::new(written, pos), 0);
                    b.yield_(&[current]);
                },
            );
            b.ret(&result);
        });
        validate(&program).unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| true);
        assert_eq!(found.kept.len(), usize::from(opposite));
    }
}

#[test]
fn delays_an_extra_claim_only_while_the_table_holds_it() {
    for release_table in [false, true] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let word = Class::Word;
            let buffer = Class::Buffer(BUFFERS);
            let inner = b.shape(&[word]);
            let outer = b.shape(&[buffer]);
            let [zero, one] = [0, 1].map(|n| b.constant(word, n));
            let list = b.buffer_empty(BUFFERS, inner);
            let rows = b.buffer_empty(BUFFERS, outer);
            let [rows, start] = b.buffer_push(BufferSlice::new(rows, zero, zero), outer, &[list]);
            let child = b.buffer_field(buffer, outer, BufferPosition::new(rows, start), 0);
            b.claim(child);
            b.claim(child);
            let [new, _] =
                b.buffer_replace(BufferSlice::new(rows, start, one), zero, outer, &[child]);
            if release_table {
                b.release(new);
            }
            let result = b.if_(
                one,
                &[word],
                |b| {
                    b.release(child);
                    b.yield_(&[one]);
                },
                |b| {
                    let [next, _] =
                        b.buffer_append(BufferSlice::new(child, zero, zero), inner, &[one]);
                    b.release(next);
                    b.yield_(&[zero]);
                },
            );
            if !release_table {
                b.release(new);
            }
            b.ret(&result);
        });
        validate(&program).unwrap();
        let found = unique(&program, &ownership::owned_parameters(&program), &|_| false);
        assert_eq!(found.delayed.len(), usize::from(!release_table));
        assert_eq!(found.cancelled.len(), 2 * usize::from(!release_table));
    }
}

#[test]
fn passes_a_claim_directly_only_if_the_loop_cannot_read_the_slot() {
    for observed in [false, true] {
        let (mut p, main) = test_support::program("main");
        p.define(main, |b, _| {
            let word = Class::Word;
            let buf = Class::Buffer(BUFFERS);
            let inner = b.shape(&[word]);
            let outer = b.shape(&[buf, word]);
            let [zero, one] = [0, 1].map(|n| b.constant(word, n));
            let list = b.buffer_empty(BUFFERS, inner);
            let rows = b.buffer_empty(BUFFERS, outer);
            let [rows, start] =
                b.buffer_push(BufferSlice::new(rows, zero, zero), outer, &[list, zero]);
            let child = b.buffer_field(buf, outer, BufferPosition::new(rows, start), 0);
            b.claim(child);
            b.claim(child);
            let [table, front] = b.buffer_replace(
                BufferSlice::new(rows, start, one),
                zero,
                outer,
                &[child, one],
            );
            let result = b.if_(
                one,
                &[word],
                |b| {
                    b.release(child);
                    b.release(table);
                    b.yield_(&[zero]);
                },
                |b| {
                    let len = b.constant(word, 1);
                    let result = b.loop_(&[table, front, len, zero, child], &[word], |b, state| {
                        let [table, start, len, key, nested] = state else {
                            unreachable!()
                        };
                        if observed {
                            let old =
                                b.buffer_field(buf, outer, BufferPosition::new(*table, *start), 0);
                            b.claim(old);
                            b.release(old);
                        }
                        let [new, _] =
                            b.buffer_append(BufferSlice::new(*nested, zero, zero), inner, &[one]);
                        let [updated, _] = b.buffer_replace(
                            BufferSlice::new(*table, *start, *len),
                            *key,
                            outer,
                            &[new, one],
                        );
                        b.release(updated);
                        b.break_(&[one]);
                    });
                    b.yield_(&result);
                },
            );
            b.ret(&result);
        });
        validate(&p).unwrap();
        let found = unique(&p, &ownership::owned_parameters(&p), &|_| false);
        assert_eq!(found.taken.len(), usize::from(!observed));
        assert_eq!(
            found.delayed.values().flatten().count(),
            usize::from(observed)
        );
    }
}
