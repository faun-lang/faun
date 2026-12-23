use crate::chains::chains;
use crate::tests::nat;
use crate::{Atom, Builder, CtorId, FnId, Program, TypeId, TypeShape, Value};
use crate::{constructor, type_shape};

use super::{calls_to, named, run};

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

/// An entry calling each of `called` with the empty trail and the number
/// it is passed, so that all of them are reached.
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

/// The program with `define` adding definitions beside `fork` and `total`,
/// which it is passed, and whether its trail was made a chain.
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
    // longer(n, trail) = Step(n, trail), which `pass` calls with its own.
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

/// Whether a trail is a chain where `choose(trail, n)` builds a step on
/// `trail` in one arm of a match, returns `trail` in the other, and pairs
/// the match's result with what `after` returns for the trail and that
/// result. `other` swaps the arms.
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

/// `weight(trail, n)`, which returns `n` for the empty trail, and otherwise
/// what `weigh` makes of a step's number and the weight of the rest.
fn weight(p: &mut Program, w: &Trails, weigh: impl Fn(&mut Builder, Atom, Atom) -> Atom) -> FnId {
    let weight = p.declare("weight", &[w.trail, w.nat], w.nat);
    p.define(weight, |b, args| {
        b.match_(args[0], w.trail, |b, ctor, fields| {
            if ctor == w.start {
                return args[1];
            }
            let rest = b.call(weight, &[fields[1], args[1]]);
            weigh(b, fields[0], rest)
        })
    });
    weight
}

#[test]
fn a_walk_that_only_adds_to_its_own_result_makes_a_chain() {
    assert!(chained_with(|p, w, _| {
        vec![weight(p, w, |b, number, rest| {
            b.call(w.add, &[number, rest])
        })]
    }));
}

#[test]
fn a_walk_that_waits_on_the_rest_for_more_than_a_sum_keeps_a_sequence() {
    // Of a number and the rest, the rest where that is not zero.
    assert!(!chained_with(|p, w, _| {
        vec![weight(p, w, |b, number, rest| {
            b.match_(
                rest,
                w.nat,
                |_, ctor, _| {
                    if ctor == w.succ { rest } else { number }
                },
            )
        })]
    }));
}

/// `counted(trail, n) = match n { Zero => trail, Succ(m) => .. }`, which
/// makes a step of `m` and what it returns for `m`, or of `m` and the rest
/// of that where `replacing`.
fn counted(p: &mut Program, w: &Trails, replacing: bool) -> FnId {
    let counted = p.declare("counted", &[w.trail, w.nat], w.trail);
    p.define(counted, |b, args| {
        b.match_(args[1], w.nat, |b, ctor, less| {
            if ctor != w.succ {
                return args[0];
            }
            let below = b.call(counted, &[args[0], less[0]]);
            if !replacing {
                return b.con(w.step, &[less[0], below]);
            }
            b.match_(below, w.trail, |b, ctor, fields| {
                let rest = if ctor == w.start { below } else { fields[1] };
                b.con(w.step, &[less[0], rest])
            })
        })
    });
    counted
}

#[test]
fn a_walk_that_puts_a_step_on_its_own_result_makes_a_chain() {
    assert!(chained_with(|p, w, _| vec![counted(p, w, false)]));
}

#[test]
fn a_walk_that_takes_its_own_result_apart_keeps_a_sequence() {
    assert!(!chained_with(|p, w, _| vec![counted(p, w, true)]));
}

#[test]
fn a_walk_that_builds_a_chain_becomes_a_loop() {
    let (mut p, w) = trails();
    let counted = counted(&mut p, &w, false);
    p.set_entry(counted);
    p.chain(w.trail);
    let args = |p: &Program| {
        let end = Value(w.start, vec![]);
        let one = Value(w.step, vec![nat(p, w.nat, 7), end]);
        vec![one, nat(p, w.nat, 3)]
    };
    let before = run(&p, counted, args(&p), &mut Vec::new());
    crate::forward::forward(&mut p);
    crate::validate(&p).unwrap();
    assert_eq!(calls_to(&p, counted, counted), 0);
    let forward = named(&p, "counted.forward");
    assert!(crate::flow::tail_recursive(&p, forward));
    assert_eq!(run(&p, counted, args(&p), &mut Vec::new()), before);
}

/// How often a recursion that moves steps between two trails calls itself.
#[derive(Clone, Copy)]
enum Moves {
    /// Twice, one call after the other.
    Twice,
    /// Once, by its number.
    Once,
}

/// Whether a trail is a chain where `move` takes two and returns two.
fn moves(calls: Moves) -> bool {
    let (mut p, w) = trails();
    let moved = p.declare_type("Moved");
    p.define_type(moved, &[constructor("Moved", &[w.trail, w.trail, w.nat])]);
    let ends = p.ctor_at(moved, 0);
    // move(from, to, n) = match n { Zero => Moved(from, to, n), Succ(m) => .. }
    let move_ = p.declare("move", &[w.trail, w.trail, w.nat], moved);
    p.define(move_, |b, args| {
        b.match_(args[2], w.nat, |b, ctor, less| {
            if ctor != w.succ {
                return b.con(ends, &[args[0], args[1], args[2]]);
            }
            let once = b.call(move_, &[args[1], args[0], less[0]]);
            if matches!(calls, Moves::Once) {
                return once;
            }
            b.match_(once, moved, |b, _, piles| {
                let longer = b.con(w.step, &[args[2], piles[0]]);
                b.call(move_, &[longer, piles[1], less[0]])
            })
        })
    });
    enter(&mut p, &w, &[move_]);
    crate::validate(&p).unwrap();
    chains(&mut p);
    is_chain(&p, &w)
}

#[test]
fn trails_that_a_branching_recursion_takes_and_returns_make_chains() {
    assert!(moves(Moves::Twice));
}

#[test]
fn trails_that_a_loop_takes_and_returns_stay_sequences() {
    assert!(!moves(Moves::Once));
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
