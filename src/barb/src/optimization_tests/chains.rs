use crate::chains::chains;
use crate::{Atom, Builder, CtorId, FnId, Program, TypeId, TypeShape, constructor, type_shape};

/// `Trail = Start | Step(Nat, Trail)` beside the library, and a pair of
/// trails.
struct Trails {
    nat: TypeId,
    trail: TypeId,
    pair: TypeId,
    start: CtorId,
    step: CtorId,
    both: CtorId,
    succ: CtorId,
    add: FnId,
}

fn trails() -> (Program, Trails) {
    let library = crate::fixture::Library::new();
    let (nat, succ, add) = (library.nat, library.succ, library.add);
    let mut p = library.program;
    let trail = p.declare_type("Trail");
    p.define_type(
        trail,
        &[
            constructor("Start", &[]),
            constructor("Step", &[nat, trail]),
        ],
    );
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[trail, trail])]);
    let walks = Trails {
        nat,
        trail,
        pair,
        start: p.ctor_at(trail, 0),
        step: p.ctor_at(trail, 1),
        both: p.ctor_at(pair, 0),
        succ,
        add,
    };
    (p, walks)
}

/// `fork(trail, n) = Pair(Step(n, trail), Step(Succ(n), trail))`: the first
/// step is built on a trail that the second reads again.
fn fork(p: &mut Program, w: &Trails) -> FnId {
    let fork = p.declare("fork", &[w.trail, w.nat], w.pair);
    p.define(fork, |b, args| {
        let first = b.con(w.step, &[args[1], args[0]]);
        let next = b.con(w.succ, &[args[1]]);
        let second = b.con(w.step, &[next, args[0]]);
        b.con(w.both, &[first, second])
    });
    fork
}

/// `total(trail, sum)`, which calls itself only in tail position.
fn total(p: &mut Program, w: &Trails) -> FnId {
    let total = p.declare("total", &[w.trail, w.nat], w.nat);
    p.define(total, |b, args| {
        b.match_(args[0], w.trail, |b, ctor, fields| {
            if ctor == w.start {
                args[1]
            } else {
                let sum = b.call(w.add, &[args[1], fields[0]]);
                b.call(total, &[fields[1], sum])
            }
        })
    });
    total
}

/// Adds an entry that calls each function in `called`, so that all of them are
/// reachable. It passes the empty trail and its own parameter.
fn enter(p: &mut Program, w: &Trails, called: &[FnId]) {
    let entry = p.declare("entry", &[w.nat], w.nat);
    let signatures: Vec<Vec<TypeId>> = called.iter().map(|&id| p.params(id).to_vec()).collect();
    p.define(entry, |b, args| {
        let empty = b.con(w.start, &[]);
        for (&id, params) in called.iter().zip(&signatures) {
            let passed: Vec<Atom> = params
                .iter()
                .map(|&ty| if ty == w.trail { empty } else { args[0] })
                .collect();
            b.call(id, &passed);
        }
        args[0]
    });
    p.set_entry(entry);
}

fn is_chain(p: &Program, w: &Trails) -> bool {
    match type_shape(p, w.trail) {
        TypeShape::Spine { .. } => true,
        TypeShape::Sequence { .. } => false,
        other => panic!("a trail is a spine or a sequence, not {other:?}"),
    }
}

/// Returns whether the trail becomes a chain in a program with `fork`, `total`
/// and the definitions that `define` adds. `define` is given `total`.
fn chained_with(define: impl FnOnce(&mut Program, &Trails, FnId) -> Vec<FnId>) -> bool {
    let (mut p, w) = trails();
    let total = total(&mut p, &w);
    let mut called = vec![fork(&mut p, &w), total];
    called.extend(define(&mut p, &w, total));
    enter(&mut p, &w, &called);
    crate::validate(&p).unwrap();
    chains(&mut p);
    crate::validate(&p).unwrap();
    is_chain(&p, &w)
}

#[test]
fn a_step_built_on_a_trail_that_is_read_again_makes_a_chain() {
    assert!(chained_with(|_, _, _| Vec::new()));
}

#[test]
fn a_trail_built_once_and_folded_stays_a_sequence() {
    let (mut p, w) = trails();
    // built(n, trail) = match n { Zero => trail, Succ(m) => built(m, Step(m, trail)) }
    let built = p.declare("built", &[w.nat, w.trail], w.trail);
    p.define(built, |b, args| {
        b.match_(args[0], w.nat, |b, ctor, fields| {
            if ctor == w.succ {
                let longer = b.con(w.step, &[fields[0], args[1]]);
                b.call(built, &[fields[0], longer])
            } else {
                args[1]
            }
        })
    });
    let total = total(&mut p, &w);
    let entry = p.declare("entry", &[w.nat], w.nat);
    p.define(entry, |b, args| {
        let empty = b.con(w.start, &[]);
        let trail = b.call(built, &[args[0], empty]);
        b.call(total, &[trail, args[0]])
    });
    p.set_entry(entry);
    chains(&mut p);
    assert!(!is_chain(&p, &w));
}

#[test]
fn a_trail_passed_to_a_callee_that_extends_it_and_read_again_makes_a_chain() {
    let (mut p, w) = trails();
    // longer(n, trail) = Step(n, trail), which `pass` calls with its own trail.
    let longer = p.declare("longer", &[w.nat, w.trail], w.trail);
    p.define(longer, |b, args| b.con(w.step, &[args[0], args[1]]));
    let pass = p.declare("pass", &[w.trail, w.nat], w.trail);
    p.define(pass, |b, args| b.call(longer, &[args[1], args[0]]));
    let twice = p.declare("twice", &[w.trail, w.nat], w.pair);
    p.define(twice, |b, args| {
        let first = b.call(pass, &[args[0], args[1]]);
        b.con(w.both, &[first, args[0]])
    });
    enter(&mut p, &w, &[twice]);
    chains(&mut p);
    assert!(is_chain(&p, &w));
}

/// Returns whether the trail becomes a chain in a program with
/// `choose(trail, n)`.
///
/// One arm of a match in `choose` adds a step to `trail` and the other returns
/// `trail`. `choose` pairs that result with the result of `after`, which is
/// given the trail and the chosen value. `other` swaps the arms.
fn chooses(after: impl Fn(&mut Builder, Atom, Atom) -> Atom, other: bool) -> bool {
    let (mut p, w) = trails();
    let choose = p.declare("choose", &[w.trail, w.nat], w.pair);
    p.define(choose, |b, args| {
        let chosen = b.match_(args[1], w.nat, |b, ctor, _| {
            if (ctor == w.succ) == other {
                args[0]
            } else {
                b.con(w.step, &[args[1], args[0]])
            }
        });
        let second = after(b, args[0], chosen);
        b.con(w.both, &[chosen, second])
    });
    enter(&mut p, &w, &[choose]);
    crate::validate(&p).unwrap();
    chains(&mut p);
    is_chain(&p, &w)
}

#[test]
fn a_read_after_the_match_that_built_the_step_makes_a_chain() {
    assert!(chooses(|_, trail, _| trail, false));
    assert!(chooses(|_, trail, _| trail, true));
}

#[test]
fn a_read_only_in_the_other_arm_leaves_a_sequence() {
    assert!(!chooses(|_, _, chosen| chosen, false));
}

#[test]
fn a_trail_reversed_as_a_list_stays_a_sequence() {
    assert!(!chained_with(|p, w, _| {
        let reverse = p.declare("reverse", &[w.trail, w.trail], w.trail);
        p.define(reverse, |b, args| {
            b.match_(args[0], w.trail, |b, ctor, fields| {
                if ctor == w.start {
                    args[1]
                } else {
                    let onto = b.con(w.step, &[fields[0], args[1]]);
                    b.call(reverse, &[fields[1], onto])
                }
            })
        });
        vec![reverse]
    }));
}

#[test]
fn a_trail_an_external_routine_takes_stays_a_sequence() {
    assert!(!chained_with(|p, w, _| {
        vec![p.declare("written!", &[w.trail], w.nat)]
    }));
}

#[test]
fn a_trail_inside_an_external_routine_result_stays_a_sequence() {
    assert!(!chained_with(|p, w, _| {
        vec![p.declare("read!", &[w.nat], w.pair)]
    }));
}

#[test]
fn a_walk_of_the_rest_outside_tail_position_keeps_a_sequence() {
    assert!(!chained_with(|p, w, _| {
        // weight(trail, n) = match trail { Start => n, Step(m, rest) => add(m, weight(rest, n)) }
        let weight = p.declare("weight", &[w.trail, w.nat], w.nat);
        p.define(weight, |b, args| {
            b.match_(args[0], w.trail, |b, ctor, fields| {
                if ctor == w.start {
                    args[1]
                } else {
                    let rest = b.call(weight, &[fields[1], args[1]]);
                    b.call(w.add, &[fields[0], rest])
                }
            })
        });
        vec![weight]
    }));
}

#[test]
fn a_walk_that_builds_on_its_own_result_keeps_a_sequence() {
    assert!(!chained_with(|p, w, _| {
        // counted(trail, n) = match n { Zero => trail, Succ(m) => Step(m, counted(trail, m)) }
        let counted = p.declare("counted", &[w.trail, w.nat], w.trail);
        p.define(counted, |b, args| {
            b.match_(args[1], w.nat, |b, ctor, fields| {
                if ctor == w.succ {
                    let rest = b.call(counted, &[args[0], fields[0]]);
                    b.con(w.step, &[fields[0], rest])
                } else {
                    args[0]
                }
            })
        });
        vec![counted]
    }));
}

#[test]
fn a_walk_outside_tail_position_that_passes_the_trail_unchanged_makes_a_chain() {
    assert!(chained_with(|p, w, total| {
        // heavier(trail, n) = match n { Zero => total(trail, n), Succ(m) => Succ(heavier(trail, m)) }
        let heavier = p.declare("heavier", &[w.trail, w.nat], w.nat);
        p.define(heavier, |b, args| {
            b.match_(args[1], w.nat, |b, ctor, fields| {
                if ctor == w.succ {
                    let rest = b.call(heavier, &[args[0], fields[0]]);
                    b.con(w.succ, &[rest])
                } else {
                    b.call(total, &[args[0], args[1]])
                }
            })
        });
        vec![heavier]
    }));
}
