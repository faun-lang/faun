use super::contract::decide_passing;
use super::*;

/// `keep` owns its parameter because it returns it. `read` borrows its
/// parameter because it returns only a word. Both are marked inert.
fn keeping_and_reading() -> (Program, FunctionId, FunctionId) {
    let (mut p, main) = Program::new("main");
    let keep = p.declare("keep", &[Class::Natural], &[Class::Natural]);
    p.define(keep, |b, args| b.ret(&[args[0]]));
    let read = p.declare("read", &[Class::Natural], &[Class::Word]);
    p.define(read, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p.mark_inert(keep);
    p.mark_inert(read);
    (p, keep, read)
}

fn passing(p: &Program, function: FunctionId) -> Vec<Option<Passing>> {
    p.parameters[p.function(function).parameters.range()]
        .iter()
        .map(|parameter| parameter.passing)
        .collect()
}

#[test]
fn deciding_passing_makes_only_an_owning_function_observable() {
    let (p, keep, read) = keeping_and_reading();
    assert_eq!(passing(&p, keep), [None]);
    let mut decided = p.clone();
    decide_passing(&mut decided, &test_support::owned_parameters(&p));
    assert_eq!(passing(&decided, keep), [Some(Passing::Owned)]);
    assert_eq!(passing(&decided, read), [Some(Passing::Borrowed)]);
    assert_eq!(decided.function(keep).contract.effects, Effects::Observable);
    assert_eq!(decided.function(read).contract.effects, Effects::Inert);
    validate(&decided).unwrap();
}

#[test]
fn rejects_an_inert_function_owning_a_parameter() {
    let (p, keep, _) = keeping_and_reading();
    let mut decided = p.clone();
    decide_passing(&mut decided, &test_support::owned_parameters(&p));
    decided.mark_inert(keep);
    let error = validate(&decided).unwrap_err();
    assert!(error.contains("owns a parameter"), "{error}");
}

#[test]
fn rejects_an_inert_function_that_never_returns() {
    let (mut p, main) = Program::new("main");
    let fail = p.declare_never("fail", &[]);
    p.define(fail, |b, _| {
        b.loop_(&[], &[], |b, _| b.continue_(&[]));
    });
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    validate(&p).unwrap();
    p.mark_inert(fail);
    let error = validate(&p).unwrap_err();
    assert!(error.contains("never returns"), "{error}");
}
