use num_bigint::BigUint;

use super::late_fields::late_fields;
use super::test_support::{self, BUFFERS, returned};
use super::{
    Binary, BufferPosition, BufferSlice, Builder, Class, Op, Program, Relation, ShapeId, ValueId,
    validate,
};

/// What an arm does with the element's second field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    Nothing,
    Adds,
    /// Adds it twice, in a loop.
    Loops,
    /// Adds it after replacing the element, which holds words.
    Replaces,
}

struct Element {
    shape: ShapeId,
    at: BufferPosition,
    field: ValueId,
}

fn number(b: &mut Builder, value: u64) -> ValueId {
    b.constant(Class::Word, value)
}

fn sum(b: &mut Builder, element: &Element, value: ValueId) -> ValueId {
    let field = b.convert(Class::Word, element.field);
    b.binary(Binary::Add, value, field)
}

fn arm(b: &mut Builder, element: &Element, does: Use) {
    let hundred = number(b, 100);
    let answer = match does {
        Use::Nothing => hundred,
        Use::Adds => sum(b, element, hundred),
        Use::Loops => {
            let two = number(b, 2);
            b.loop_(&[two, hundred], &[Class::Word], |b, state| {
                let [left, total] = [state[0], state[1]];
                b.if_(
                    left,
                    &[],
                    |b| {
                        let total = sum(b, element, total);
                        let one = number(b, 1);
                        let left = b.binary(Binary::Sub, left, one);
                        b.continue_(&[left, total]);
                    },
                    |b| b.break_(&[total]),
                );
            })[0]
        }
        Use::Replaces => {
            let BufferPosition { buffer, start } = element.at;
            let [zero, one] = [number(b, 0), number(b, 1)];
            let seven = number(b, 7);
            let list = BufferSlice::new(buffer, start, one);
            let [buffer, start] = b.buffer_replace(list, zero, element.shape, &[seven, seven]);
            let replaced = BufferPosition::new(buffer, start);
            let seven = b.buffer_field(Class::Word, element.shape, replaced, 0);
            let total = b.binary(Binary::Add, hundred, seven);
            sum(b, element, total)
        }
    };
    b.yield_(&[answer]);
}

/// Reads both fields of the element `(kind, 5)`, then branches on `kind`
/// being 0, 1 or anything else.
fn matched(classes: [Class; 2], kind: u64, uses: [Use; 3]) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&classes);
        let zero = number(b, 0);
        let empty = BufferSlice::new(b.buffer_empty(BUFFERS, shape), zero, zero);
        let fields = [b.constant(classes[0], kind), b.constant(classes[1], 5)];
        let [buffer, start] = b.buffer_push(empty, shape, &fields);
        let at = BufferPosition::new(buffer, start);
        let kind = b.buffer_field(classes[0], shape, at, 0);
        let field = b.buffer_field(classes[1], shape, at, 1);
        let element = Element { shape, at, field };
        let kind = b.convert(Class::Word, kind);
        let is_first = b.compare(Relation::Equal, kind, zero);
        let answer = b.if_(
            is_first,
            &[Class::Word],
            |b| arm(b, &element, uses[0]),
            |b| {
                let one = number(b, 1);
                let is_second = b.compare(Relation::Equal, kind, one);
                let answer = b.if_(
                    is_second,
                    &[Class::Word],
                    |b| arm(b, &element, uses[1]),
                    |b| arm(b, &element, uses[2]),
                );
                b.yield_(&answer);
            },
        );
        b.ret(&answer);
    });
    validate(&p).unwrap();
    p
}

const WORDS: [Class; 2] = [Class::Word, Class::Word];

/// How many times the second field is read outside every arm, and in all.
fn reads(p: &Program) -> [usize; 2] {
    let is_read = |op: &&Op| matches!(op, Op::BufferField { index: 1, .. });
    let body = p.function(p.entry()).body().unwrap();
    [
        p.walk(body).filter(|(op, _)| is_read(op)).count(),
        p.every(body).filter(is_read).count(),
    ]
}

#[test]
fn a_field_some_arms_use_is_read_in_those() {
    use Use::{Adds, Loops, Nothing, Replaces};
    for (uses, answers) in [
        ([Adds, Nothing, Nothing], [105u32, 100, 100]),
        ([Adds, Nothing, Adds], [105, 100, 105]),
        ([Nothing, Loops, Adds], [100, 110, 105]),
        ([Nothing, Replaces, Nothing], [100, 112, 100]),
    ] {
        for (kind, answer) in (0..).zip(answers) {
            let p = matched(WORDS, kind, uses);
            let late = late_fields(&p, 64).expect("an arm that uses nothing");
            validate(&late).unwrap();
            let arms = uses.iter().filter(|&&does| does != Nothing).count();
            assert_eq!(reads(&late), [0, arms], "{uses:?}");
            assert_eq!(returned(&p, p.entry()), [BigUint::from(answer)]);
            assert_eq!(returned(&late, late.entry()), [BigUint::from(answer)]);
        }
    }
}

/// Moving a read that every path makes saves nothing, and one that shares a
/// word with a field read already is no load of its own.
#[test]
fn a_field_every_arm_uses_or_packed_with_another_stays() {
    use Use::{Adds, Loops, Nothing};
    assert!(late_fields(&matched(WORDS, 0, [Adds, Loops, Adds]), 64).is_none());
    let packed = [Class::fixed(20), Class::fixed(40)];
    assert!(late_fields(&matched(packed, 0, [Adds, Nothing, Nothing]), 64).is_none());
}

/// Read after the buffer is taken, the field would keep the old one alive.
#[test]
fn a_field_is_read_before_its_buffer_is_taken() {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&WORDS);
        let [zero, one, five] = [0, 1, 5].map(|value| number(b, value));
        let empty = BufferSlice::new(b.buffer_empty(BUFFERS, shape), zero, zero);
        let [buffer, start] = b.buffer_push(empty, shape, &[zero, five]);
        let field = b.buffer_field(Class::Word, shape, BufferPosition::new(buffer, start), 1);
        let list = BufferSlice::new(buffer, start, one);
        let [buffer, start] = b.buffer_replace(list, zero, shape, &[one, one]);
        let kind = b.buffer_field(Class::Word, shape, BufferPosition::new(buffer, start), 0);
        let answer = b.if_(
            kind,
            &[Class::Word],
            |b| b.yield_(&[field]),
            |b| b.yield_(&[kind]),
        );
        b.ret(&answer);
    });
    validate(&p).unwrap();
    assert!(late_fields(&p, 64).is_none());
}
