use super::test_support::{self, BUFFERS};
use super::unbuilt_joins::limit_lengths;
use super::{Binary, BufferPosition, BufferSlice, Class, Op, Program, validate};

const MOST: u64 = 100;

/// A program that joins a list to itself. It returns the length of the joined
/// list, or one of its elements if `reads` is set. The list has at most
/// `longest` elements, or any number if that is `None`.
fn joined(longest: Option<u64>, reads: bool) -> Program {
    let (mut p, main) = test_support::program("main");
    p.define(main, |b, _| {
        let shape = b.shape(&[Class::Word]);
        let zero = b.constant(Class::Word, 0);
        let empty = BufferSlice::new(b.buffer_empty(BUFFERS, shape), zero, zero);
        let [buffer, start] = b.buffer_push(empty, shape, &[zero]);
        let class = longest.map_or(Class::Word, |high| {
            Class::Bounded(barb::Bounds {
                high: Some(high),
                ..barb::Bounds::ANY
            })
        });
        let one = b.constant(class, 1);
        let len = b.loop_(&[one], &[class], |b, state| b.break_(&[state[0]]))[0];
        let list = BufferSlice::new(buffer, start, len);
        let [buffer, start] = b.buffer_extend(list, list, shape);
        let sum = b.binary_at(Class::Word, Binary::Add, len, len);
        let answer = if reads {
            let at = b.binary(Binary::Sub, sum, len);
            let at = b.binary(Binary::Add, start, at);
            b.buffer_field(Class::Word, shape, BufferPosition::new(buffer, at), 0)
        } else {
            sum
        };
        b.ret(&[answer]);
    });
    validate(&p).unwrap();
    p
}

#[test]
fn limits_the_length_of_a_join_nothing_builds() {
    for longest in [None, Some(MOST / 2 + 1)] {
        let limited = limit_lengths(&joined(longest, false), MOST).expect("a sum may be too long");
        validate(&limited).unwrap();
        let is_checked = limited.ops.iter().any(|op| match *op {
            Op::Call { function, .. } => {
                limited.name(limited.function(function).name) == "seq.too_long"
            }
            _ => false,
        });
        assert!(is_checked, "{longest:?}");
    }
}

/// If the join is built, building it checks the length. If the bounds show that
/// the length fits, no check is needed.
#[test]
fn leaves_a_join_that_is_built_or_fits() {
    assert!(limit_lengths(&joined(None, true), MOST).is_none());
    assert!(limit_lengths(&joined(Some(MOST / 2), false), MOST).is_none());
}
