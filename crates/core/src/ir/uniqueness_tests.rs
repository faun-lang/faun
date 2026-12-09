use super::*;
use crate::ir::test_support::{self, BUFFERS};
use crate::ir::{BufferPosition, BufferSlice, Offset, Relation, Width, validate};

#[derive(Clone, Copy, Debug)]
enum Replacement {
    SameElement,
    Shared,
    DifferentIndex,
    InterveningStore,
    /// Carried round a loop as a list in `Ok(l)` is: its start and length
    /// before its buffer, and the index after it.
    CarriedAfterItsStart,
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
        let index = if matches!(case, Replacement::DifferentIndex) {
            zero
        } else {
            one
        };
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

#[test]
fn appending_loops_can_carry_bounds_only_for_their_own_buffer() {
    for substitute in [false, true] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let shape = b.shape(&[Class::Word]);
            let [zero, one, three] = [0, 1, 3].map(|n| b.constant(Class::Word, n));
            let empty = b.buffer_empty(BUFFERS, shape);
            let answer = b.loop_(&[empty, zero, zero], &[Class::Word], |b, state| {
                let done = b.compare(Relation::Equal, state[2], three);
                b.exit_if(done, |b| b.break_(&[state[2]]));
                let sequence = BufferSlice::new(state[0], state[1], state[2]);
                let [grown, front] = b.buffer_append(sequence, shape, &[state[2]]);
                let [buffer, start] = if substitute {
                    b.keep(grown);
                    let fresh = b.buffer_empty(BUFFERS, shape);
                    b.buffer_push(BufferSlice::new(fresh, zero, zero), shape, &[one])
                } else {
                    [grown, front]
                };
                let length = b.binary(Binary::Add, state[2], one);
                b.continue_(&[buffer, start, length]);
            });
            b.ret(&answer);
        });
        validate(&program).unwrap();
        let unique = unique(&program, &ownership::owned_parameters(&program), &|_| true);
        assert_eq!(!unique.append_loops.is_empty(), !substitute);
    }
}
