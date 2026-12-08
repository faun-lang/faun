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
