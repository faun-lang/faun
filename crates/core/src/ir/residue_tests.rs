use super::{Binary, Builder, Class, Program, Residue, ValueId, validate};

fn counted(build: impl FnOnce(&mut Builder) -> ValueId) -> Residue {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let result = build(b);
        b.ret(&[result]);
    });
    validate(&program).unwrap();
    Residue::of(&program)
}

fn byte(b: &mut Builder) -> ValueId {
    let word = b.constant(Class::Word, 7);
    b.convert(Class::fixed(8), word)
}

#[test]
fn counts_conversion_that_changes_nothing() {
    let residue = counted(|b| {
        let word = b.constant(Class::Word, 7);
        b.convert(Class::Word, word)
    });
    assert_eq!(residue.identity_conversions, 1);
}

#[test]
fn counts_widening_converted_back() {
    let residue = counted(|b| {
        let narrow = byte(b);
        let wide = b.convert(Class::fixed(32), narrow);
        let back = b.convert(Class::fixed(8), wide);
        b.convert(Class::Word, back)
    });
    assert_eq!(residue.undone_conversions, 1);
}

#[test]
fn counts_widening_converted_onward() {
    let residue = counted(|b| {
        let narrow = byte(b);
        let wide = b.convert(Class::fixed(16), narrow);
        let wider = b.convert(Class::fixed(32), wide);
        b.convert(Class::Word, wider)
    });
    assert_eq!(residue.chained_conversions, 2);
}

#[test]
fn keeps_narrowing_converted_back() {
    let residue = counted(|b| {
        let word = b.constant(Class::Word, 300);
        let low = b.convert(Class::fixed(8), word);
        b.convert(Class::Word, low)
    });
    assert_eq!(residue.undone_conversions, 0);
    assert_eq!(residue.chained_conversions, 0);
}

#[test]
fn counts_value_nothing_reads() {
    let residue = counted(|b| {
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        b.binary(Binary::Add, one, two);
        one
    });
    assert_eq!(residue.unused_values, 2);
}

#[test]
fn counts_value_only_an_unused_result_reads() {
    let residue = counted(|b| {
        let one = b.constant(Class::Word, 1);
        let chosen = b.if_(
            one,
            &[Class::Word, Class::Word],
            |b| {
                let two = b.constant(Class::Word, 2);
                b.yield_(&[one, two]);
            },
            |b| {
                let three = b.constant(Class::Word, 3);
                b.yield_(&[one, three]);
            },
        );
        chosen[0]
    });
    assert_eq!(residue.unused_values, 2);
}

#[test]
fn counts_work_a_region_repeats() {
    let residue = counted(|b| {
        let one = b.constant(Class::Word, 1);
        let again = b.constant(Class::Word, 1);
        let first = b.binary(Binary::Add, one, one);
        let second = b.binary(Binary::Add, again, one);
        b.binary(Binary::Mul, first, second)
    });
    assert_eq!(residue.repeated_constants, 1);
    assert_eq!(residue.repeated_calculations, 1);
}

#[test]
fn counts_constant_outside_its_class() {
    let residue = counted(|b| {
        let low = barb::Bounds {
            low: 3,
            high: Some(7),
        };
        let placeholder = b.constant(Class::Bounded(low), 0);
        b.convert(Class::Word, placeholder)
    });
    assert_eq!(residue.placeholders, 1);
}

#[test]
fn counts_branch_whose_arms_agree() {
    let residue = counted(|b| {
        let one = b.constant(Class::Word, 1);
        let chosen = b.if_(
            one,
            &[Class::Word],
            |b| b.yield_(&[one]),
            |b| b.yield_(&[one]),
        );
        chosen[0]
    });
    assert_eq!(residue.idle_branches, 1);
    assert_eq!(residue.empty_regions, 2);
}

#[test]
fn counts_loop_parameter_passed_back_unchanged() {
    let residue = counted(|b| {
        let zero = b.constant(Class::Word, 0);
        let step = b.constant(Class::Word, 2);
        let spare = b.constant(Class::Word, 9);
        let total = b.loop_(&[zero, step, spare], &[Class::Word], |b, state| {
            let ten = b.constant(Class::Word, 10);
            let done = b.compare(super::Relation::Equal, state[0], ten);
            b.exit_if(done, |b| b.break_(&[state[0]]));
            let next = b.binary(Binary::Add, state[0], state[1]);
            b.continue_(&[next, state[1], state[2]]);
        });
        total[0]
    });
    assert_eq!(residue.carried_parameters, 2);
    assert_eq!(residue.unread_carried_parameters, 1);
}

#[test]
fn counts_function_that_only_calls_another() {
    let (mut program, main) = Program::new("main");
    let inner = program.declare("inner", &[Class::Word], &[Class::Word]);
    let outer = program.declare("outer", &[Class::Word], &[Class::Word]);
    program.define(inner, |b, params| {
        let one = b.constant(Class::Word, 1);
        let sum = b.binary(Binary::Add, params[0], one);
        b.ret(&[sum]);
    });
    program.define(outer, |b, params| {
        let result = b.call(inner, params);
        b.ret(&result);
    });
    program.define(main, |b, _| {
        let one = b.constant(Class::Word, 1);
        let result = b.call(outer, &[one]);
        b.ret(&result);
    });
    validate(&program).unwrap();
    let residue = Residue::of(&program);
    assert_eq!(residue.forwarding_functions, 1);
    assert_eq!(residue.wrapping_regions, 1);
}
