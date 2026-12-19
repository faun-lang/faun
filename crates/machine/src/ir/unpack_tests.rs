use super::evaluate::{Config, RejectHost, evaluate};
use super::*;
use num_bigint::BigUint;

/// The fields answered where `pick` is set, and `pick` beside them where
/// `three` says so.
fn answered(b: &mut Builder, word: ValueId, pick: ValueId, three: bool) {
    let low = b.shift(Class::Word, Direction::Down, word, 3);
    let low = b.convert(Class::fixed(3), low);
    let high = b.shift(Class::Word, Direction::Down, word, 8);
    let high = b.convert(Class::fixed(1), high);
    let mut answered = vec![low, high];
    if three {
        answered.push(pick);
    }
    b.yield_(&answered);
}

/// The first field plus one where the second is set, and 9 where not.
fn after(b: &mut Builder, low: ValueId, high: ValueId) -> Vec<ValueId> {
    let set = b.convert(Class::fixed(1), high);
    b.if_(
        set,
        &[Class::Word],
        |b| {
            let low = b.convert(Class::Word, low);
            let one = b.constant(Class::Word, 1);
            let sum = b.binary(Binary::Add, low, one);
            b.yield_(&[sum]);
        },
        |b| {
            let nine = b.constant(Class::Word, 9);
            b.yield_(&[nine]);
        },
    )
}

/// `f(word, pick)`: a branch answering two fields of `word`, three bits
/// from bit 3 and one from bit 8, where `pick` is set, and 5 and 1
/// otherwise; then the first field plus one where the second is set, and 9
/// where it is not. With `three`, a third result crosses the branch beside
/// the fields: `pick` itself.
fn fields(three: bool) -> (Program, FunctionId) {
    let (mut p, main) = crate::programs::program("main");
    let f = p.declare("f", &[Class::Word, Class::Word], &[Class::Word]);
    p.define(f, |b, args| {
        let (word, pick) = (args[0], args[1]);
        let picked = b.convert(Class::fixed(1), pick);
        let mut classes = vec![Class::fixed(3), Class::fixed(1)];
        if three {
            classes.push(Class::Word);
        }
        let fields = b.if_(
            picked,
            &classes,
            |b| answered(b, word, pick, three),
            |b| {
                let low = b.constant(Class::fixed(3), 5);
                let high = b.constant(Class::fixed(1), 1);
                let mut answered = vec![low, high];
                if three {
                    answered.push(pick);
                }
                b.yield_(&answered);
            },
        );
        let result = after(b, fields[0], fields[1]);
        b.ret(&result);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    (p, f)
}

fn called(p: &Program, f: FunctionId, word: u64, pick: u64) -> Vec<BigUint> {
    let args = [BigUint::from(word), BigUint::from(pick)];
    evaluate(p, f, &args, Config::default(), &mut RejectHost)
        .unwrap_or_else(|error| panic!("{error}"))
        .returned()
        .expect("a return")
        .to_vec()
}

/// How many results each branch of `f` has, in the order written.
fn branch_results(p: &Program, f: FunctionId) -> Vec<usize> {
    let body = p.function(f).body().expect("a body");
    p.walk(body)
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .map(|(_, results)| results.len())
        .collect()
}

#[test]
fn fields_of_one_word_cross_a_branch_as_the_word() {
    for three in [false, true] {
        let (p, f) = fields(three);
        validate(&p).unwrap();
        let unpacked = unpack::unpack_late(&p).expect("the fields cross as their word");
        validate(&unpacked).unwrap();
        let kept = usize::from(three);
        assert_eq!(branch_results(&unpacked, f)[0], kept + 1);
        for word in [0, 0b1_0010_1000, 0b0_0111_1000, u64::MAX, 0x1234_5678] {
            for pick in [0, 1] {
                assert_eq!(
                    called(&unpacked, f, word, pick),
                    called(&p, f, word, pick),
                    "{word:#x} {pick}"
                );
            }
        }
    }
}

/// The first field is read only where the second is set, so it is taken
/// out of the word there, and nowhere before.
#[test]
fn a_field_is_taken_out_where_it_is_read() {
    let (p, f) = fields(false);
    let unpacked = unpack::unpack_late(&p).unwrap();
    let body = unpacked.function(f).body().unwrap();
    let shifts_before = unpacked
        .walk(body)
        .filter(|(op, _)| matches!(op, Op::Shift { by: 3, .. }))
        .count();
    assert_eq!(shifts_before, 0);
}

/// A branch answering one field of a word, or fields of two words, is
/// left alone.
#[test]
fn a_branch_with_one_field_of_a_word_is_left_alone() {
    let (mut p, main) = crate::programs::program("main");
    let f = p.declare(
        "f",
        &[Class::Word, Class::Word, Class::Word],
        &[Class::Word],
    );
    p.define(f, |b, args| {
        let picked = b.convert(Class::fixed(1), args[2]);
        let answered = b.if_(
            picked,
            &[Class::fixed(3), Class::fixed(3)],
            |b| {
                let one = b.shift(Class::Word, Direction::Down, args[0], 3);
                let one = b.convert(Class::fixed(3), one);
                let other = b.shift(Class::Word, Direction::Down, args[1], 3);
                let other = b.convert(Class::fixed(3), other);
                b.yield_(&[one, other]);
            },
            |b| {
                let five = b.constant(Class::fixed(3), 5);
                b.yield_(&[five, five]);
            },
        );
        let sum = b.binary(Binary::Add, answered[0], answered[1]);
        let sum = b.convert(Class::Word, sum);
        b.ret(&[sum]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&p).unwrap();
    assert!(unpack::unpack_late(&p).is_none());
}
