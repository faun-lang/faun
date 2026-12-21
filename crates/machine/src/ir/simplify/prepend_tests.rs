//! Preserve sequence order and live snapshots when fusing short joins.

use super::{BigUint, Binary, Class, Op, Program, count, returns, settled};
use crate::ir::test_support::{self, BUFFERS};
use crate::ir::{BufferPosition, BufferSlice};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ownership {
    Unique,
    Shared,
}

#[test]
fn prepends_reversed_fresh_elements_directly() {
    // Each case builds [1, 2, ..., n], takes a view, reverses it onto [9],
    // then reads back the result as decimal digits. A shared group also
    // contributes its original head, so that snapshot has to stay live.
    for (size, skip, len, ownership, expected, fused) in [
        (1, 0, 1, Ownership::Unique, 19u64, true),
        (4, 0, 4, Ownership::Unique, 43_219, true),
        (5, 0, 5, Ownership::Unique, 543_219, false),
        (3, 1, 2, Ownership::Unique, 329, false),
        (3, 0, 2, Ownership::Unique, 219, false),
        (2, 0, 2, Ownership::Shared, 220, false),
    ] {
        let p = group(Join::Prepend, size, skip, len, ownership);
        let held = settled(&p);
        assert_eq!(returns(&held), BigUint::from(expected));
        assert_eq!(
            count(&held, |op| matches!(op, Op::BufferPrepend { .. })),
            usize::from(!fused)
        );
        if fused {
            assert_eq!(
                count(&held, |op| matches!(op, Op::BufferPush { .. })),
                usize::try_from(size).unwrap() + 1
            );
        }
    }
}

#[derive(Clone, Copy)]
enum Join {
    Prepend,
    Append,
}

#[test]
fn appends_fresh_elements_in_source_order() {
    for (size, skip, len, ownership, expected, fused) in [
        (2, 0, 2, Ownership::Unique, 912u64, true),
        (4, 0, 4, Ownership::Unique, 91_234, true),
        (5, 0, 5, Ownership::Unique, 912_345, false),
        (3, 1, 2, Ownership::Unique, 923, false),
        (3, 0, 2, Ownership::Unique, 912, false),
        (2, 0, 2, Ownership::Shared, 913, false),
    ] {
        let held = settled(&group(Join::Append, size, skip, len, ownership));
        assert_eq!(returns(&held), BigUint::from(expected));
        assert_eq!(
            count(&held, |op| matches!(op, Op::BufferExtend { .. })),
            usize::from(!fused)
        );
    }
}

fn group(join: Join, size: u64, skip: u64, len: u64, ownership: Ownership) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let empty = b.buffer_empty(BUFFERS, shape);
        let nine = b.constant(Class::Word, 9);
        let [dest, start] = b.buffer_push(BufferSlice::new(empty, zero, zero), shape, &[nine]);
        let (mut group, mut first) = (empty, zero);
        for digit in (1..=size).rev() {
            let used = b.constant(Class::Word, size - digit);
            let digit = b.constant(Class::Word, digit);
            [group, first] = b.buffer_push(BufferSlice::new(group, first, used), shape, &[digit]);
        }
        let view = if skip == 0 {
            first
        } else {
            b.binary(Binary::Add, first, one)
        };
        let dest = BufferSlice::new(dest, start, one);
        let piece = BufferSlice::new(group, view, b.constant(Class::Word, len));
        let [out, mut at] = match join {
            Join::Prepend => b.buffer_prepend(dest, piece, shape),
            Join::Append => b.buffer_extend(dest, piece, shape),
        };
        let ten = b.constant(Class::Word, 10);
        let mut answer = zero;
        for _ in 0..=len {
            answer = b.binary(Binary::Mul, answer, ten);
            let digit = b.buffer_field(Class::Word, shape, BufferPosition::new(out, at), 0);
            answer = b.binary(Binary::Add, answer, digit);
            at = b.binary(Binary::Add, at, one);
        }
        if ownership == Ownership::Shared {
            let original = b.buffer_field(Class::Word, shape, BufferPosition::new(group, first), 0);
            answer = b.binary(Binary::Add, answer, original);
        }
        b.ret(&[answer]);
    });
    p
}

#[test]
fn replaces_a_record_pushed_back_onto_its_tail() {
    for same in [false, true] {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let word = Class::Word;
            let pair = b.shape(&[word, word]);
            let [zero, one, two] = [0, 1, 2].map(|n| b.constant(word, n));
            let empty = b.buffer_empty(BUFFERS, pair);
            let [rows, start] =
                b.buffer_push(BufferSlice::new(empty, zero, zero), pair, &[one, one]);
            let [other, base] =
                b.buffer_push(BufferSlice::new(empty, zero, zero), pair, &[two, two]);
            let read = if same {
                BufferPosition::new(rows, start)
            } else {
                BufferPosition::new(other, base)
            };
            let kept = b.buffer_field(word, pair, read, 0);
            let from = b.binary(Binary::Add, start, one);
            let len = b.binary(Binary::Sub, one, one);
            let [new, at] = b.buffer_push(BufferSlice::new(rows, from, len), pair, &[kept, two]);
            let old = b.buffer_field(word, pair, BufferPosition::new(rows, start), 1);
            let new = b.buffer_field(word, pair, BufferPosition::new(new, at), 1);
            let both = b.binary(Binary::Add, old, new);
            b.ret(&[both]);
        });
        let held = settled(&program);
        assert_eq!(returns(&held), BigUint::from(3u8));
        assert_eq!(
            count(&held, |op| matches!(op, Op::BufferReplace { .. })),
            usize::from(same)
        );
    }
}
