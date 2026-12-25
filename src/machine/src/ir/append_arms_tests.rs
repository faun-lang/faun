use num_bigint::BigUint;

use super::append_arms::append_arms;
use super::prune::prune;
use super::test_support::{self, BUFFERS, returned};
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Op, Program, Relation, ShapeId, ValueId,
    validate,
};

/// The list that an arm returns to be appended.
#[derive(Clone, Copy)]
enum Piece {
    /// These elements, pushed onto an empty list.
    Built(&'static [u64]),
    /// One or two elements, depending on another branch inside the arm.
    Chosen,
    View,
}

fn number(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Class::Word, value)
}

fn built(b: &mut Builder, shape: ShapeId, elements: &[u64]) -> BufferSlice {
    let mut list = BufferSlice::new(b.buffer_empty(BUFFERS, shape), number(b, 0), number(b, 0));
    for (len, &element) in (1..).zip(elements.iter().rev()) {
        let element = number(b, element);
        let [buffer, start] = b.buffer_push(list, shape, &[element]);
        list = BufferSlice::new(buffer, start, number(b, len));
    }
    list
}

fn piece(b: &mut Builder, shape: ShapeId, chosen: ValueId, piece: Piece) {
    let slice = match piece {
        Piece::Built(elements) => built(b, shape, elements),
        Piece::Chosen => BufferSlice::read(&b.if_(
            chosen,
            &[Class::Buffer(BUFFERS), Class::Word, Class::Word],
            |b| {
                let one = built(b, shape, &[1]);
                b.yield_(&one.operands());
            },
            |b| {
                let two = built(b, shape, &[1, 2]);
                b.yield_(&two.operands());
            },
        )),
        Piece::View => {
            let list = built(b, shape, &[7, 1, 2]);
            let one = number(b, 1);
            let start = b.binary(Binary::Add, list.start, one);
            BufferSlice::new(list.buffer, start, number(b, 2))
        }
    };
    b.yield_(&slice.operands());
}

/// Returns the elements of `list` as the digits of a decimal number.
fn digits(b: &mut Builder, shape: ShapeId, list: BufferSlice) -> ValueId {
    let zero = number(b, 0);
    b.loop_(&[zero, zero], &[Class::Word], |b, state| {
        let [at, digits] = [state[0], state[1]];
        let more = b.compare(Relation::Less, at, list.len);
        b.if_(
            more,
            &[],
            |b| {
                let start = b.binary(Binary::Add, list.start, at);
                let position = BufferPosition::new(list.buffer, start);
                let digit = b.buffer_field(Class::Word, shape, position, 0);
                let ten = number(b, 10);
                let digits = b.binary(Binary::Mul, digits, ten);
                let digits = b.binary(Binary::Add, digits, digit);
                let one = number(b, 1);
                let next = b.binary(Binary::Add, at, one);
                b.continue_(&[next, digits]);
            },
            |b| b.break_(&[digits]),
        );
    })[0]
}

/// Returns the digits of `[9]` followed by the list from the arm that runs. If
/// `reread`, the program also reads the first element of that list and adds it.
fn joined(taken: Piece, other: Piece, reread: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let list = built(b, shape, &[9]);
        let ran = number(b, 3);
        let ran = b.loop_(&[ran], &[Class::Word], |b, state| b.break_(&[state[0]]))[0];
        let three = number(b, 3);
        let is_three = b.compare(Relation::Equal, ran, three);
        let answered = BufferSlice::read(&b.if_(
            is_three,
            &[Class::Buffer(BUFFERS), Class::Word, Class::Word],
            |b| piece(b, shape, is_three, taken),
            |b| piece(b, shape, is_three, other),
        ));
        let len = b.binary(Binary::Add, list.len, answered.len);
        let [buffer, start] = b.buffer_extend(list, answered, shape);
        let digits = digits(b, shape, BufferSlice::new(buffer, start, len));
        let answer = if reread {
            let first = BufferPosition::new(answered.buffer, answered.start);
            let first = b.buffer_field(Class::Word, shape, first, 0);
            b.binary(Binary::Add, digits, first)
        } else {
            digits
        };
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    p
}

fn joins(p: &Program) -> usize {
    p.ops
        .iter()
        .filter(|op| matches!(op, Op::BufferExtend { .. }))
        .count()
}

#[test]
fn an_arm_appends_its_elements_to_the_list() {
    for (taken, other, digits) in [
        (Piece::Built(&[]), Piece::Built(&[5]), 9u32),
        (Piece::Built(&[5]), Piece::Built(&[]), 95),
        (Piece::Built(&[1, 2, 3, 4]), Piece::Built(&[5]), 91_234),
        (Piece::Chosen, Piece::Built(&[]), 91),
    ] {
        let p = joined(taken, other, false);
        let appended = prune(append_arms(&p).expect("each arm answers a literal"));
        validate(&appended).unwrap();
        assert_eq!(joins(&appended), 0);
        assert_eq!(
            returned(&appended, appended.entry()),
            [BigUint::from(digits)]
        );
        assert_eq!(returned(&p, p.entry()), [BigUint::from(digits)]);
    }
}

/// The arm with the long list still copies it. The other arm appends its
/// element directly.
#[test]
fn an_arm_copies_a_long_list_after_the_list() {
    for (taken, other, digits) in [
        (Piece::Built(&[5]), Piece::Built(&[1, 2, 3, 4, 5]), 95u32),
        (Piece::Built(&[1, 2, 3, 4, 5]), Piece::Built(&[5]), 912_345),
    ] {
        let p = joined(taken, other, false);
        let appended = prune(append_arms(&p).expect("each arm answers a known length"));
        validate(&appended).unwrap();
        assert_eq!(joins(&appended), 1);
        assert_eq!(
            returned(&appended, appended.entry()),
            [BigUint::from(digits)]
        );
    }
}

/// An arm has to build its list if the list is a view or is read again. If both
/// lists are long or both are empty, the change would gain nothing.
#[test]
fn an_arm_that_must_build_its_list_keeps_the_join() {
    for (taken, other, reread) in [
        (
            Piece::Built(&[1, 2, 3, 4, 5]),
            Piece::Built(&[5, 4, 3, 2, 1]),
            false,
        ),
        (Piece::View, Piece::Built(&[5]), false),
        (Piece::Built(&[5]), Piece::Built(&[6]), true),
        (Piece::Built(&[]), Piece::Built(&[]), false),
    ] {
        assert!(append_arms(&joined(taken, other, reread)).is_none());
    }
}
