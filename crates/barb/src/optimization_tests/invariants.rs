use super::{calls_to, named, run};
use crate::{FnId, Program, fixture::Library, lift::invariant, tests::nat, validate};

#[derive(Clone, Copy)]
enum Input {
    Fixed,
    Changing,
    Effectful,
}

fn score(library: &mut Library, input: Input) -> FnId {
    let program = &mut library.program;
    let (nat, zero, add) = (library.nat, library.zero, library.add);
    let tick = program.declare("tick!", &[], nat);
    let offset = program.declare("offset", &[], nat);
    let two = program.intern_number(nat, 2).unwrap();
    program.define(offset, |b, _| {
        if matches!(input, Input::Effectful) {
            b.call(tick, &[]);
        }
        b.known(two)
    });
    let score = program.declare("score", &[nat], nat);
    program.define(score, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            let extra = b.call(offset, &[]);
            if ctor == zero {
                return extra;
            }
            let rest = b.call(score, fields);
            b.call(add, &[extra, rest])
        })
    });
    score
}

fn program(input: Input) -> Program {
    let mut library = Library::new();
    let score = score(&mut library, input);
    let Library {
        mut program,
        nat,
        zero,
        add,
        ..
    } = library;
    let before = program.declare("before!", &[], nat);
    let after = program.declare("after!", &[], nat);
    let walk = program.declare("walk", &[nat, nat, nat], nat);
    program.define(walk, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                return args[1];
            }
            b.call(before, &[]);
            let value = b.call(score, &[args[2]]);
            let sum = b.call(add, &[args[1], value]);
            b.call(after, &[]);
            let next = if matches!(input, Input::Changing) {
                fields[0]
            } else {
                args[2]
            };
            b.call(walk, &[fields[0], sum, next])
        })
    });
    program.set_entry(walk);
    program
}

#[test]
fn saves_the_first_result_without_moving_effects() {
    let mut p = program(Input::Fixed);
    let original = p.clone();
    invariant::lift(&mut p);
    validate(&p).unwrap();
    let worker = named(&p, "walk.invariant");
    let score = named(&p, "score");
    assert_eq!(calls_to(&p, p.entry(), score), 1);
    assert_eq!(calls_to(&p, worker, score), 0);
    assert_eq!(calls_to(&p, worker, worker), 1);
    let ty = p.params(p.entry())[0];
    for trips in [0, 1, 4] {
        let args = vec![nat(&p, ty, trips), nat(&p, ty, 1), nat(&p, ty, 2)];
        let mut trace = Vec::new();
        let expected = run(&original, original.entry(), args.clone(), &mut trace);
        let mut observed = Vec::new();
        assert_eq!(run(&p, p.entry(), args, &mut observed), expected);
        assert_eq!(observed, trace);
        assert_eq!(u64::try_from(observed.len()).unwrap(), trips * 2);
    }
}

#[test]
fn keeps_changing_inputs_and_transitive_effects_in_the_loop() {
    for input in [Input::Changing, Input::Effectful] {
        let mut p = program(input);
        let count = p.functions().len();
        invariant::lift(&mut p);
        validate(&p).unwrap();
        assert_eq!(p.functions().len(), count);
    }
}
