use crate::constructor;
use crate::{Expr, FnId, Program, TypeId, validate};

use super::{calls_to, expressions, named, run};

fn nested_capture_program() -> Program {
    let (mut program, ty, _, _) = crate::tests::types();
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[ty, ty])]);
    let pair = program.ctor_at(pair, 0);
    let succ = program.ctor_at(ty, 1);
    let first = program.declare("first!", &[], ty);
    let second = program.declare("second!", &[ty], ty);
    let zero = program.intern_number(ty, 0).unwrap();
    let test = program.declare("nested", &[ty, ty], ty);
    program.define(test, |b, args| {
        b.known(zero);
        let effect = b.call(first, &[]);
        b.con(pair, &[effect, args[1]]);
        b.match_(args[0], ty, |b, _, fields| {
            let capture = fields.first().copied().unwrap_or(args[1]);
            b.known(zero);
            b.con(pair, &[capture, args[1]]);
            b.match_(args[1], ty, |b, _, fields| {
                let inner = fields.first().copied().unwrap_or(capture);
                b.con(pair, &[inner, capture]);
                b.call(second, &[effect]);
                b.con(succ, &[inner])
            })
        })
    });
    program.set_entry(test);
    program
}

#[test]
fn cleanup_preserves_captures_and_eager_arguments() {
    let original = nested_capture_program();
    let test = original.entry();
    let ty = original.function(test).result;
    let mut cleaned = original.clone();
    crate::cleanup::cleanup(&mut cleaned);
    validate(&cleaned).unwrap();
    assert!(
        expressions(&cleaned, test).iter().all(|expr| match expr {
            Expr::Static(..) => false,
            Expr::Con(ctor, _) => cleaned.ctor(*ctor).owner == ty,
            _ => true,
        }),
        "dead constants and Pair constructors were removed inside every arm"
    );
    for a in 0..4 {
        for b in 0..4 {
            let args = vec![
                crate::tests::nat(&original, ty, a),
                crate::tests::nat(&original, ty, b),
            ];
            let expected = run(&original, test, args.clone(), &mut vec![]);
            let mut trace = vec![];
            assert_eq!(run(&cleaned, test, args, &mut trace), expected);
            assert_eq!(
                trace,
                [named(&original, "first!"), named(&original, "second!")]
            );
        }
    }
}

#[test]
fn cleanup_substitutes_captured_aliases() {
    let (mut program, ty, _, _) = crate::tests::types();
    let one = program.intern_number(ty, 1).unwrap();
    let succ = program.ctor_at(ty, 1);
    let test = program.declare("alias", &[ty], ty);
    program.define(test, |b, args| {
        b.known(one);
        let alias = b.known(one);
        b.match_(args[0], ty, |b, _, _| {
            b.known(one);
            b.con(succ, &[alias])
        })
    });
    let body = program.function(test).body().unwrap();
    let alias = program.bindings(body.bindings)[1];
    program.write(alias, Expr::Atom(crate::Atom(crate::Local::at(0))));
    program.set_entry(test);
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    assert!(
        program
            .bindings(program.function(test).body().unwrap().bindings)
            .is_empty()
    );
    for n in 0..4 {
        assert_eq!(
            run(
                &program,
                test,
                vec![crate::tests::nat(&program, ty, n)],
                &mut vec![]
            ),
            crate::tests::nat(&program, ty, n + 1)
        );
    }
}

#[test]
fn cleanup_keeps_effectful_terms_in_order() {
    let (mut program, ty, _, _) = crate::tests::types();
    let first = program.declare("first!", &[], ty);
    let second = program.declare("second!", &[], ty);
    let zero = program.intern_number(ty, 0).unwrap();
    let pure = program.declare("pure", &[], ty);
    program.define(pure, |b, _| b.known(zero));
    let test = program.declare("unused", &[ty], ty);
    program.define(test, |b, args| {
        b.call(first, &[]);
        b.call(pure, &[]);
        b.match_(args[0], ty, |b, _, _| b.call(second, &[]));
        b.known(zero)
    });
    crate::cleanup::cleanup(&mut program);
    // A call reaching no external routine is pure: unread, it goes.
    assert_eq!(calls_to(&program, test, pure), 0);
    assert_eq!(
        expressions(&program, test)
            .iter()
            .filter(|expr| matches!(expr, Expr::Match(..)))
            .count(),
        1
    );
    for n in 0..2 {
        let mut trace = vec![];
        run(
            &program,
            test,
            vec![crate::tests::nat(&program, ty, n)],
            &mut trace,
        );
        assert_eq!(trace, [first, second]);
    }
}

#[test]
fn cleanup_removes_dead_constructor_chain() {
    let (mut program, ty, _, _) = crate::tests::types();
    let zero = program.intern_number(ty, 0).unwrap();
    let succ = program.ctor_at(ty, 1);
    let test = program.declare("wide", &[], ty);
    program.define(test, |b, _| {
        let zero = b.known(zero);
        let mut dead = zero;
        for _ in 0..10_000 {
            dead = b.con(succ, &[dead]);
        }
        zero
    });
    crate::cleanup::cleanup(&mut program);
    assert!(
        program
            .bindings(program.function(test).body().unwrap().bindings)
            .len()
            <= 1
    );
    assert!(
        !expressions(&program, test)
            .iter()
            .any(|expr| matches!(expr, Expr::Con(..)))
    );
}

/// The bindings of `test`'s own body, not those of its arms.
fn top_level(program: &Program, test: FnId) -> Vec<Expr> {
    let body = program.function(test).body().unwrap();
    program
        .bindings(body.bindings)
        .iter()
        .map(|&id| program.expr(id))
        .collect()
}

#[derive(Clone, Copy)]
enum Readers {
    ZeroArm,
    BothArms,
}

/// `sunk(a, b)` builds `b + 2` ahead of a match on `a` and reads it only
/// where `a` is zero; with both arms selected, the other arm reads it as well.
fn built_ahead(readers: Readers) -> (Program, FnId, TypeId) {
    let (mut program, ty, _, _) = crate::tests::types();
    let zero_ctor = program.ctor_at(ty, 0);
    let succ = program.ctor_at(ty, 1);
    let zero = program.intern_number(ty, 0).unwrap();
    let test = program.declare("sunk", &[ty, ty], ty);
    program.define(test, |b, args| {
        let once = b.con(succ, &[args[1]]);
        let twice = b.con(succ, &[once]);
        b.match_(args[0], ty, |b, built, _| {
            if built == zero_ctor {
                twice
            } else if matches!(readers, Readers::BothArms) {
                b.con(succ, &[twice])
            } else {
                b.known(zero)
            }
        })
    });
    program.set_entry(test);
    (program, test, ty)
}

/// Inert work read in one arm of a match is evaluated only there, the
/// work it depends on with it, so the other arm evaluates none of it.
#[test]
fn sinks_inert_work_into_one_arm() {
    let (original, test, ty) = built_ahead(Readers::ZeroArm);
    let mut program = original.clone();
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    assert!(top_level(&program, test).is_empty());
    assert_eq!(
        expressions(&program, test)
            .iter()
            .filter(|expr| matches!(expr, Expr::Con(..)))
            .count(),
        2
    );
    for a in 0..3 {
        for b in 0..3 {
            let args = vec![
                crate::tests::nat(&original, ty, a),
                crate::tests::nat(&original, ty, b),
            ];
            assert_eq!(
                run(&program, test, args.clone(), &mut vec![]),
                run(&original, test, args, &mut vec![])
            );
        }
    }
}

/// A match moved into an arm still reads its own fields where it binds
/// them, beneath the arm's.
#[test]
fn sinks_match_with_its_fields() {
    let (mut original, ty, _, _) = crate::tests::types();
    let zero_ctor = original.ctor_at(ty, 0);
    let succ = original.ctor_at(ty, 1);
    let zero = original.intern_number(ty, 0).unwrap();
    let test = original.declare("before", &[ty, ty], ty);
    original.define(test, |b, args| {
        let before = b.match_(args[1], ty, |b, built, fields| {
            if built == zero_ctor {
                b.known(zero)
            } else {
                fields[0]
            }
        });
        b.match_(args[0], ty, |b, built, _| {
            if built == zero_ctor {
                b.known(zero)
            } else {
                b.con(succ, &[before])
            }
        })
    });
    original.set_entry(test);
    let mut program = original.clone();
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    assert!(top_level(&program, test).is_empty());
    for a in 0..3 {
        for b in 0..3 {
            let args = vec![
                crate::tests::nat(&original, ty, a),
                crate::tests::nat(&original, ty, b),
            ];
            assert_eq!(
                run(&program, test, args.clone(), &mut vec![]),
                run(&original, test, args, &mut vec![])
            );
        }
    }
}

/// A call of a definition reaching no external routine is pure, so it
/// moves into the one arm reading it; one reaching an external routine,
/// however far down, stays and happens on every path.
#[test]
fn sinks_pure_calls_without_moving_effects() {
    let (mut original, ty, _, _) = crate::tests::types();
    let zero_ctor = original.ctor_at(ty, 0);
    let succ = original.ctor_at(ty, 1);
    let effect = original.declare("effect!", &[], ty);
    let pure = original.declare("pure", &[ty], ty);
    original.define(pure, |b, args| b.con(succ, &[args[0]]));
    let wrapped = original.declare("wrapped", &[], ty);
    original.define(wrapped, |b, _| b.call(effect, &[]));
    let test = original.declare("calls", &[ty], ty);
    original.define(test, |b, args| {
        let pured = b.call(pure, &[args[0]]);
        let effected = b.call(wrapped, &[]);
        b.match_(args[0], ty, |b, built, _| {
            if built == zero_ctor {
                b.con(succ, &[pured])
            } else {
                b.con(succ, &[effected])
            }
        })
    });
    original.set_entry(test);
    let mut program = original.clone();
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    let top = top_level(&program, test);
    let ahead = |called| matches!(top[..], [Expr::Call(first, _)] if first == called);
    assert!(ahead(wrapped) && !ahead(pure));
    assert_eq!(calls_to(&program, test, pure), 1);
    for n in 0..3 {
        let args = vec![crate::tests::nat(&original, ty, n)];
        let mut trace = vec![];
        assert_eq!(
            run(&program, test, args.clone(), &mut trace),
            run(&original, test, args, &mut vec![])
        );
        assert_eq!(trace, [effect]);
    }
}

#[test]
fn keeps_work_shared_by_arms() {
    let (mut program, test, _) = built_ahead(Readers::BothArms);
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    assert_eq!(
        top_level(&program, test)
            .iter()
            .filter(|expr| matches!(expr, Expr::Con(..)))
            .count(),
        2
    );
}

/// A call of unknown meaning read in one arm may have effects, so it stays
/// where it was, and happens on every path.
#[test]
fn keeps_effectful_call_before_match() {
    let (mut program, ty, _, _) = crate::tests::types();
    let zero_ctor = program.ctor_at(ty, 0);
    let first = program.declare("first!", &[], ty);
    let zero = program.intern_number(ty, 0).unwrap();
    let test = program.declare("called", &[ty], ty);
    program.define(test, |b, args| {
        let called = b.call(first, &[]);
        b.match_(args[0], ty, |b, built, _| {
            if built == zero_ctor {
                called
            } else {
                b.known(zero)
            }
        })
    });
    program.set_entry(test);
    crate::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    for n in 0..2 {
        let mut trace = vec![];
        run(
            &program,
            test,
            vec![crate::tests::nat(&program, ty, n)],
            &mut trace,
        );
        assert_eq!(trace, [first]);
    }
}
