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

fn wrapped_walk() -> (Program, crate::TypeId, FnId, FnId) {
    let mut library = Library::new();
    let score = score(&mut library, Input::Fixed);
    let Library {
        mut program,
        nat,
        zero,
        add,
        ..
    } = library;
    let wrapper = program.declare_type("Wrapped");
    program.define_type(wrapper, &[crate::constructor("Wrap", &[nat])]);
    let wrap = program.ctor_at(wrapper, 0);
    let walk = program.declare("walk", &[nat, nat, nat], nat);
    program.define(walk, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                return args[1];
            }
            let acc = b.con(wrap, &[args[1]]);
            b.match_(acc, wrapper, |b, _, a| {
                let value = b.call(score, &[args[2]]);
                let result = b.con(wrap, &[value]);
                b.match_(result, wrapper, |b, _, v| {
                    let sum = b.call(add, &[a[0], v[0]]);
                    b.call(walk, &[fields[0], sum, args[2]])
                })
            })
        })
    });
    program.set_entry(walk);
    (program, nat, walk, score)
}

#[test]
fn product_matches_do_not_hide_a_fixed_input() {
    let (mut program, nat, walk, score) = wrapped_walk();
    let original = program.clone();
    invariant::lift(&mut program);
    validate(&program).unwrap();
    let worker = named(&program, "walk.invariant");
    assert_eq!(calls_to(&program, worker, score), 0);
    for i in [0, 1, 4] {
        let args = vec![
            crate::tests::nat(&program, nat, i),
            crate::tests::nat(&program, nat, 1),
            crate::tests::nat(&program, nat, 2),
        ];
        assert_eq!(
            run(&program, walk, args.clone(), &mut vec![]),
            run(&original, walk, args, &mut vec![])
        );
    }
}

fn increment(input: Input) -> (Program, crate::TypeId, FnId, FnId) {
    let l = Library::new();
    let (mut p, ty) = (l.program, l.nat);
    let tick = p.declare("tick!", &[], ty);
    let sum = p.declare("sum", &[ty, ty, ty], ty);
    p.define(sum, |b, a| {
        b.match_(a[1], ty, |b, ctor, fields| {
            if ctor == l.zero {
                return a[2];
            }
            if matches!(input, Input::Effectful) {
                b.call(tick, &[]);
            }
            let next = b.call(l.add, &[a[0], a[2]]);
            let by = if matches!(input, Input::Changing) {
                a[1]
            } else {
                a[0]
            };
            b.call(sum, &[by, fields[0], next])
        })
    });
    p.set_entry(sum);
    (p, ty, sum, l.mul)
}

#[test]
fn multiply_only_a_fixed_natural_increment() {
    for input in [Input::Fixed, Input::Changing, Input::Effectful] {
        let (mut p, ty, sum, mul) = increment(input);
        let before = p.clone();
        crate::unread::unread(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            calls_to(&p, sum, mul),
            usize::from(matches!(input, Input::Fixed))
        );
        for count in [0, 1, 4] {
            let args = vec![nat(&p, ty, 3), nat(&p, ty, count), nat(&p, ty, 2)];
            let mut a = vec![];
            let mut b = vec![];
            assert_eq!(
                run(&before, sum, args.clone(), &mut a),
                run(&p, sum, args, &mut b)
            );
            assert_eq!(a, b);
        }
    }
}

#[test]
fn a_local_increment_must_be_independent_of_every_changing_value() {
    let mut l = Library::new();
    let two = l.number(2);
    let (mut p, ty) = (l.program, l.nat);
    // The four possible inputs are the rate, count, state and predecessor.
    for source in 0..4 {
        let sum = p.declare("accumulate", &[ty, ty, ty], ty);
        p.define(sum, |b, a| {
            b.match_(a[1], ty, |b, c, fields| {
                if c == l.zero {
                    return a[2];
                }
                let base = [a[0], a[1], a[2], fields[0]][source];
                let offset = b.known(two);
                let by = b.call(l.add, &[offset, base]);
                let next = b.call(l.add, &[a[2], by]);
                b.call(sum, &[a[0], fields[0], next])
            })
        });
        p.set_entry(sum);
        let before = p.clone();
        crate::unread::unread(&mut p);
        validate(&p).unwrap();
        assert_eq!(calls_to(&p, sum, l.mul), usize::from(source == 0));
        for count in [0, 1, 3] {
            let args = vec![nat(&p, ty, 2), nat(&p, ty, count), nat(&p, ty, 1)];
            assert_eq!(
                run(&before, sum, args.clone(), &mut vec![]),
                run(&p, sum, args, &mut vec![])
            );
        }
    }
}

fn periodic_walk(input: Input, period: u64) -> Program {
    let mut l = Library::new();
    let score = score(&mut l, input);
    let one = l.number(1);
    let modulus = l.number(period);
    let (mut p, ty) = (l.program, l.nat);
    let sample = p.declare("sample", &[ty], ty);
    p.define(sample, |b, args| {
        let step = b.known(one);
        let offset = b.call(l.add, &[args[0], step]);
        let m = b.known(modulus);
        let at = b.call(l.modulo, &[offset, m]);
        let result = b.call(score, &[at]);
        if matches!(input, Input::Changing) {
            b.call(l.add, &[result, args[0]])
        } else {
            result
        }
    });
    let tick = p.declare("before!", &[], ty);
    let walk = p.declare("sample_loop", &[ty, ty, ty], ty);
    p.define(walk, |b, args| {
        b.match_(args[0], ty, |b, ctor, fields| {
            if ctor == l.zero {
                return args[1];
            }
            b.call(tick, &[]);
            let value = b.call(sample, &[args[2]]);
            let total = b.call(l.add, &[args[1], value]);
            let step = b.known(one);
            let next = b.call(l.add, &[args[2], step]);
            b.call(walk, &[fields[0], total, next])
        })
    });
    p.set_entry(walk);
    p
}

#[test]
fn reuses_periodic_calls_only_after_the_first_cycle() {
    for period in 2..=4 {
        let mut p = periodic_walk(Input::Fixed, period);
        let before = p.clone();
        crate::lift::periodic::lift(&mut p);
        validate(&p).unwrap();
        let worker = named(&p, &format!("sample_loop.periodic{period}"));
        assert_eq!(calls_to(&p, worker, named(&p, "sample")), 0);
        assert_eq!(calls_to(&p, worker, worker), 1);
        let ty = p.params(p.entry())[0];
        for trips in 0..=10 {
            let args = vec![nat(&p, ty, trips), nat(&p, ty, 0), nat(&p, ty, 5)];
            let mut expected = Vec::new();
            let mut actual = Vec::new();
            assert_eq!(
                run(&before, before.entry(), args.clone(), &mut expected),
                run(&p, p.entry(), args, &mut actual)
            );
            assert_eq!(expected, actual);
        }
    }
}

#[test]
fn declines_effects_unreduced_inputs_and_large_periods() {
    for (input, period) in [
        (Input::Effectful, 3),
        (Input::Changing, 2),
        (Input::Fixed, 5),
    ] {
        let mut p = periodic_walk(input, period);
        let count = p.functions().len();
        crate::lift::periodic::lift(&mut p);
        assert_eq!(p.functions().len(), count);
    }
}

#[test]
fn saves_a_constant_walk_but_keeps_a_changing_exit_and_its_effects() {
    let mut library = Library::new();
    let score = score(&mut library, Input::Fixed);
    let (ty, zero, add) = (library.nat, library.zero, library.add);
    let mut program = library.program;
    let two = program.intern_number(ty, 2).unwrap();
    let tick = program.declare("tick!", &[], ty);
    let walk = program.declare("guarded", &[ty, ty, ty], ty);
    program.define(walk, |b, args| {
        b.match_(args[0], ty, |b, ctor, rest| {
            if ctor == zero {
                return args[2];
            }
            let input = b.known(two);
            let value = b.call(score, &[input]);
            b.call(tick, &[]);
            b.match_(args[1], ty, |b, guard, remaining| {
                if guard == zero {
                    return value;
                }
                let sum = b.call(add, &[args[2], value]);
                b.call(walk, &[rest[0], remaining[0], sum])
            })
        })
    });
    program.set_entry(walk);
    let original = program.clone();
    invariant::lift(&mut program);
    validate(&program).unwrap();
    let worker = named(&program, "guarded.invariant");
    assert_eq!(calls_to(&program, worker, score), 0);
    for (trips, limit) in [(0, 1), (3, 0), (5, 2), (5, 6)] {
        let args = [trips, limit, 1].map(|n| nat(&program, ty, n)).to_vec();
        let mut trace = Vec::new();
        let expected = run(&original, walk, args.clone(), &mut trace);
        let mut observed = Vec::new();
        assert_eq!(run(&program, walk, args, &mut observed), expected);
        assert_eq!(observed, trace);
    }
}

#[test]
fn checks_every_arm_before_reusing_a_match_result() {
    for input in [Input::Fixed, Input::Changing, Input::Effectful] {
        let mut library = Library::new();
        let score = score(&mut library, Input::Fixed);
        let (mut program, nat, zero) = (library.program, library.nat, library.zero);
        let tick = program.declare("tick!", &[], nat);
        let walk = program.declare("walk", &[nat; 3], nat);
        program.define(walk, |b, args| {
            b.match_(args[0], nat, |b, ctor, rest| {
                if ctor == zero {
                    return args[1];
                }
                let x = b.match_(args[2], nat, |b, tag, fields| {
                    if tag == zero {
                        return args[2];
                    }
                    match input {
                        Input::Effectful => {
                            b.call(tick, &[]);
                        }
                        Input::Changing => return rest[0],
                        Input::Fixed => {}
                    }
                    fields[0]
                });
                let value = b.call(score, &[x]);
                b.call(walk, &[rest[0], value, args[2]])
            })
        });
        program.set_entry(walk);
        let count = program.functions().len();
        invariant::lift(&mut program);
        validate(&program).unwrap();
        assert_eq!(
            program.functions().len() - count,
            usize::from(matches!(input, Input::Fixed))
        );
    }
}

fn with_index(input: Input) -> (Program, crate::TypeId, FnId, FnId, FnId) {
    let mut l = Library::new();
    let score = score(&mut l, input);
    let (mut p, ty) = (l.program, l.nat);
    let sum = p.declare("sum", &[ty; 4], ty);
    p.define(sum, |b, a| {
        b.match_(a[1], ty, |b, ctor, fields| {
            if ctor == l.zero {
                return a[2];
            }
            let index = b.con(l.succ, &[a[3]]);
            let by = b.match_(a[0], ty, |b, c, parts| {
                if c == l.zero {
                    return a[0];
                }
                let base = if matches!(input, Input::Changing) {
                    a[2]
                } else {
                    parts[0]
                };
                b.call(score, &[base])
            });
            let next = b.call(l.add, &[by, a[2]]);
            b.call(sum, &[a[0], fields[0], next, index])
        })
    });
    // Keep the index out of the entry signature so unread can drop it.
    let entry = p.declare("start", &[ty; 3], ty);
    p.define(entry, |b, a| {
        let zero = b.con(l.zero, &[]);
        b.call(sum, &[a[0], a[1], a[2], zero])
    });
    p.set_entry(entry);
    (p, ty, entry, sum, l.mul)
}

#[test]
fn sums_a_fixed_match_after_dropping_the_index_but_keeps_effects() {
    for input in [Input::Fixed, Input::Changing, Input::Effectful] {
        let (mut p, ty, entry, sum, mul) = with_index(input);
        let before = p.clone();
        crate::unread::unread(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            calls_to(&p, sum, mul),
            usize::from(matches!(input, Input::Fixed))
        );
        for count in [0, 1, 3] {
            let args = [2, count, 1].map(|x| nat(&p, ty, x)).to_vec();
            let (mut first, mut second) = (vec![], vec![]);
            assert_eq!(
                run(&before, entry, args.clone(), &mut first),
                run(&p, entry, args, &mut second)
            );
            assert_eq!(first, second);
        }
    }
}
