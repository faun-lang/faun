use super::{Class, Op, Program, ValueId, validate};

/// What a value converted to `through` and then to `to` is a conversion of.
#[derive(Debug, PartialEq, Eq)]
enum Converted {
    /// The value itself, with nothing converted.
    Unchanged,
    /// The value, converted once.
    Original,
    /// The value's conversion to `through`.
    Through,
}

fn converted(from: Class, through: Class, to: Class) -> Converted {
    let (mut program, main) = Program::new_with_params("main", &[("value", from)]);
    let mut values: [Option<ValueId>; 3] = [None; 3];
    program.define(main, |b, params| {
        let middle = b.convert(through, params[0]);
        let last = b.convert(to, middle);
        values = [Some(params[0]), Some(middle), Some(last)];
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&program).unwrap();
    let [value, middle, last] = values.map(|value| value.expect("the body was built"));
    if last == value {
        return Converted::Unchanged;
    }
    let body = program.function(main).body().unwrap();
    let read = program
        .walk(body)
        .find_map(|(op, results)| match *op {
            Op::Convert { value } if results == [last] => Some(value),
            _ => None,
        })
        .expect("a conversion wrote the last value");
    if read == value {
        Converted::Original
    } else {
        assert_eq!(read, middle);
        Converted::Through
    }
}

#[test]
fn converts_original_where_first_conversion_kept_every_bit() {
    let (byte, half, word, address) = (
        Class::fixed(8),
        Class::fixed(32),
        Class::Word,
        Class::Address,
    );
    let cases = [
        (byte, half, byte, Converted::Unchanged),
        (word, address, word, Converted::Unchanged),
        (address, word, address, Converted::Unchanged),
        (byte, half, word, Converted::Original),
        (byte, half, Class::fixed(4), Converted::Original),
        (byte, word, Class::Natural, Converted::Original),
        (byte, Class::Natural, byte, Converted::Unchanged),
        (byte, Class::Natural, word, Converted::Original),
        // The low byte of a word is not the word.
        (word, byte, word, Converted::Through),
        (half, byte, half, Converted::Through),
        (half, byte, Class::fixed(4), Converted::Through),
        // An address is converted to a number only as a word.
        (address, word, byte, Converted::Through),
        (byte, word, address, Converted::Through),
    ];
    for (from, through, to, expected) in cases {
        assert_eq!(
            converted(from, through, to),
            expected,
            "{from:?} to {through:?} to {to:?}"
        );
    }
}

#[test]
fn returns_value_already_at_class() {
    let (mut program, main) = Program::new_with_params("main", &[("value", Class::Word)]);
    program.define(main, |b, params| {
        let same = b.convert(Class::Word, params[0]);
        assert_eq!(same, params[0]);
        b.ret(&[same]);
    });
    assert!(
        program
            .ops(program.function(main).body().unwrap())
            .is_empty()
    );
}

/// The instruction that wrote what `main` returns, built by `build`.
fn written(build: impl FnOnce(&mut super::Builder) -> ValueId) -> (Op, Class) {
    let (mut program, main) = Program::new("main");
    let mut returned = None;
    program.define(main, |b, _| {
        let value = build(b);
        returned = Some(value);
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    let returned = returned.expect("the body was built");
    let body = program.function(main).body().unwrap();
    let (op, _) = program
        .walk(body)
        .find(|(_, results)| *results == [returned])
        .expect("an instruction wrote the value");
    (*op, program.class(returned))
}

#[test]
fn writes_converted_constant_as_constant() {
    let digit = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(9),
    });
    for (from, number, to) in [
        (Class::fixed(1), 1, Class::Word),
        (Class::Word, 7, digit),
        (Class::fixed(8), 200, Class::fixed(32)),
    ] {
        let (op, class) = written(|b| {
            let constant = b.constant(from, number);
            b.convert(to, constant)
        });
        assert_eq!((op, class), (Op::Constant { value: number }, to));
    }
}

#[test]
fn converts_constant_its_class_does_not_hold() {
    let digit = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(9),
    });
    for (from, number, to) in [
        (Class::Word, 12, digit),
        (Class::Word, 300, Class::fixed(8)),
        (Class::fixed(32), 70_000, Class::Word),
        (Class::Word, 0, Class::Address),
        (Class::Word, 10, Class::Natural),
    ] {
        let (op, _) = written(|b| {
            let constant = b.constant(from, number);
            b.convert(to, constant)
        });
        assert!(matches!(op, Op::Convert { .. }), "{number} to {to:?}");
    }
}

#[test]
fn known_numbers_stay_local_to_the_open_region() {
    let (mut program, main) = Program::new_with_params("main", &[]);
    program.define(main, |b, _| {
        let outer = b.constant(Class::Word, 1);
        let arm = |b: &mut super::Builder| {
            assert_eq!(b.known_number(outer), None);
            let local = b.constant(Class::Word, 2);
            assert_eq!(b.known_number(local), Some(2));
            b.yield_(&[local]);
        };
        let result = b.if_(outer, &[Class::Word], arm, arm);
        assert_eq!(b.known_number(outer), Some(1));
        b.ret(&result);
    });
    validate(&program).unwrap();
}

#[test]
fn definitions_distinguish_parameters_and_results_of_one_instruction() {
    let (mut program, main) = Program::new_with_params("main", &[("condition", Class::fixed(1))]);
    program.define(main, |b, params| {
        let zero = b.constant(Class::Word, 0);
        let one = b.constant(Class::Word, 1);
        let pair = b.if_(
            params[0],
            &[Class::Word; 2],
            |b| b.yield_(&[zero, one]),
            |b| b.yield_(&[one, zero]),
        );
        b.ret(&[pair[1]]);
    });
    validate(&program).unwrap();
    let body = program.function(main).body().unwrap();
    let definitions = program.definitions();
    let parameter = program.values(program.region(body).params)[0];
    assert_eq!(definitions.op(parameter), None);
    let (branch, results) = program.walk(body).next_back().unwrap();
    assert_eq!(definitions.result(results[0]), Some((*branch, 0)));
    assert_eq!(definitions.result(results[1]), Some((*branch, 1)));
    assert_eq!(size_of::<Option<super::definitions::InstructionId>>(), 4);
}
