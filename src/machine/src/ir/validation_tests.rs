use super::*;

#[test]
fn validates_target_fixtures() {
    for (name, p, _) in crate::programs::printing() {
        validate(&p).unwrap_or_else(|error| panic!("{name}: {error}"));
    }
}

/// Laid out for a word, a shift down by a count read at run time must stay
/// below the width the value is held in, as an instruction takes the count
/// modulo it.
#[test]
fn rejects_a_shift_down_whose_count_may_reach_the_width() {
    for (count, accepted) in [
        (Class::fixed(5), true),
        (Class::fixed(6), true),
        (Class::fixed(7), false),
        (Class::Word, false),
    ] {
        let (mut p, main) = Program::new("main");
        let test = p.declare("test", &[Class::Word, count], &[Class::Word]);
        p.define(test, |b, args| {
            let moved = b.binary(Binary::ShiftDown, args[0], args[1]);
            b.ret(&[moved]);
        });
        p.define(main, |b, _| {
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        p.bind_layout(Layout { word_bits: 64 }).unwrap();
        assert_eq!(validate(&p).is_ok(), accepted, "by {count:?}");
    }
}
