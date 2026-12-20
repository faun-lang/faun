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
