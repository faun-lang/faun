use crate::constructor;
use crate::{Atom, Body, Builder, CtorId, Expr, FnId, Program, TypeId, Value, validate};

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
    program.write(alias, Expr::Atom(Atom(crate::Local::at(0))));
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

/// `first!` may have an effect, so it still runs on every path, even though only
/// one arm uses its result.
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

/// A program that declares `f(list, x, y)` without a body, some list operations,
/// and `observe!`, which has a visible effect.
struct Ordered {
    program: Program,
    f: FnId,
    nat: TypeId,
    list: TypeId,
    zero: CtorId,
    triple: CtorId,
    nil: CtorId,
    prepend: FnId,
    append: FnId,
    drop: FnId,
    length: FnId,
    observe: FnId,
}

impl Ordered {
    fn new() -> Self {
        let (mut program, nat, _, _) = crate::tests::types();
        let list = program.declare_type("List");
        program.define_type(
            list,
            &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
        );
        let triple = program.declare_type("Triple");
        program.define_type(triple, &[constructor("Triple", &[list, nat, list])]);
        let reverse = crate::sequence::write_reverse_onto(&mut program, list);
        let prepend = crate::sequence::write_prepend(&mut program, list, reverse);
        let append = crate::sequence::write_append(&mut program, list, nat, prepend);
        let drop = crate::sequence::write_drop(&mut program, list, nat);
        let length = crate::sequence::write_length(&mut program, list, nat);
        let observe = program.declare("observe!", &[list], nat);
        let f = program.declare("f", &[list, nat, nat], triple);
        program.set_entry(f);
        Self {
            f,
            nat,
            list,
            zero: program.ctor_at(nat, 0),
            triple: program.ctor_at(triple, 0),
            nil: program.ctor_at(list, 0),
            prepend,
            append,
            drop,
            length,
            observe,
            program,
        }
    }

    fn if_zero(&self, b: &mut Builder, on: Atom, then: Atom, otherwise: Atom) -> Atom {
        b.match_(on, self.nat, |_, ctor, _| {
            if ctor == self.zero { then } else { otherwise }
        })
    }

    /// Give `f` a body, run the pass, and check that `f` still returns the same
    /// results. Return its calls in order: `append [length | ]` is an `append`,
    /// then a match that calls `length` in its first arm.
    #[track_caller]
    fn cleaned(mut self, build: impl FnOnce(&Self, &mut Builder, [Atom; 3]) -> Atom) -> String {
        let mut program = std::mem::take(&mut self.program);
        program.define(self.f, |b, args| build(&self, b, args.try_into().unwrap()));
        validate(&program).unwrap();
        let original = program.clone();
        crate::cleanup::cleanup(&mut program);
        validate(&program).unwrap();
        self.assert_same(&original, &program);
        order(&program, program.function(self.f).body().unwrap())
    }

    #[track_caller]
    fn assert_same(&self, original: &Program, cleaned: &Program) {
        let nil = original.ctor_at(self.list, 0);
        let cons = original.ctor_at(self.list, 1);
        let nat = |n| crate::tests::nat(original, self.nat, n);
        for length in 0..3 {
            let list = (0..length).fold(Value(nil, vec![]), |rest, n| {
                Value(cons, vec![nat(n + 5), rest])
            });
            for (x, y) in [(0, 1), (1, 0), (2, 2)] {
                let args = vec![list.clone(), nat(x), nat(y)];
                let (mut before, mut after) = (vec![], vec![]);
                assert_eq!(
                    run(original, self.f, args.clone(), &mut before),
                    run(cleaned, self.f, args, &mut after)
                );
                assert_eq!(before, after);
            }
        }
    }
}

fn order(program: &Program, body: Body) -> String {
    let exprs = program.bindings(body.bindings).iter().chain([&body.tail]);
    let shown = exprs.filter_map(|&id| match program.expr(id) {
        Expr::Call(called, _) => Some(program.name(program.function(called).name).to_owned()),
        Expr::Match(_, arms) => {
            let arms = program.arms(arms).iter();
            let arms: Vec<_> = arms.map(|arm| order(program, arm.body)).collect();
            Some(format!("[{}]", arms.join(" | ")))
        }
        Expr::Atom(_) | Expr::Static(_) | Expr::Con(..) => None,
    });
    shown.collect::<Vec<_>>().join(" ")
}

#[test]
fn reads_a_list_before_a_write_to_it() {
    let order = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let longer = b.call(c.append, &[list, x]);
        let size = b.call(c.length, &[list]);
        b.con(c.triple, &[longer, size, longer])
    });
    assert_eq!(order, "length append");

    // `rest` shares memory with `list`, so reading it also has to come first.
    let order = Ordered::new().cleaned(|c, b, [list, x, y]| {
        let rest = b.call(c.drop, &[list, x]);
        let longer = b.call(c.append, &[list, x]);
        let after = b.call(c.drop, &[rest, y]);
        let size = b.call(c.length, &[after]);
        b.con(c.triple, &[longer, size, longer])
    });
    assert_eq!(order, "drop drop length append");
}

#[test]
fn keeps_a_write_before_reads_that_have_to_follow_it() {
    let tail_reads = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let longer = b.call(c.append, &[list, x]);
        let size = b.call(c.length, &[list]);
        b.con(c.triple, &[longer, size, list])
    });
    assert_eq!(tail_reads, "append length");

    let tail_reads_run = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let rest = b.call(c.drop, &[list, x]);
        let longer = b.call(c.append, &[list, x]);
        let size = b.call(c.length, &[list]);
        b.con(c.triple, &[longer, size, rest])
    });
    assert_eq!(tail_reads_run, "drop append length");

    let needs_write = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let longer = b.call(c.append, &[list, x]);
        let size = b.call(c.length, &[longer]);
        let rest = b.call(c.drop, &[list, size]);
        let left = b.call(c.length, &[rest]);
        b.con(c.triple, &[longer, left, longer])
    });
    assert_eq!(needs_write, "append length drop length");

    let observable = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let longer = b.call(c.append, &[list, x]);
        let seen = b.call(c.observe, &[list]);
        b.con(c.triple, &[longer, seen, longer])
    });
    assert_eq!(observable, "append observe!");

    // `second` moves into the match, so the match now changes the list too.
    let writes = Ordered::new().cleaned(|c, b, [list, x, y]| {
        let first = b.call(c.append, &[list, x]);
        let second = b.call(c.append, &[list, y]);
        let chosen = c.if_zero(b, x, second, list);
        b.con(c.triple, &[first, x, chosen])
    });
    assert_eq!(writes, "append [append | ]");
}

/// Reading the first element stays in front of the `append`, so that `append`
/// can reuse the list. A call such as `length` moves into the arm that needs it,
/// even though `append` then copies.
#[test]
fn keeps_an_element_read_out_of_an_arm_past_a_write() {
    let head = |c: &Ordered, b: &mut Builder, list: Atom, x: Atom| {
        b.match_(list, c.list, |_, _, fields| {
            fields.first().copied().unwrap_or(x)
        })
    };
    let element = Ordered::new().cleaned(|c, b, [list, x, y]| {
        let first = head(c, b, list, x);
        let longer = b.call(c.append, &[list, x]);
        let chosen = c.if_zero(b, y, first, x);
        b.con(c.triple, &[longer, chosen, longer])
    });
    assert_eq!(element, "[ | ] append [ | ]");

    let length = Ordered::new().cleaned(|c, b, [list, x, y]| {
        let size = b.call(c.length, &[list]);
        let longer = b.call(c.append, &[list, x]);
        let chosen = c.if_zero(b, y, size, x);
        b.con(c.triple, &[longer, chosen, longer])
    });
    assert_eq!(length, "[length | ] append");
}

/// The first match moves into an arm of the second. Its fields are locals 3 and
/// 4, and the field of that arm is also local 4. The arm must still read its own
/// field afterwards.
#[test]
fn sinks_a_match_ahead_of_what_reads_the_fields_of_its_arm() {
    let order = Ordered::new().cleaned(|c, b, [list, x, y]| {
        let first = b.match_(list, c.list, |_, _, fields| {
            fields.first().copied().unwrap_or(x)
        });
        b.match_(y, c.nat, |b, _, fields| match fields.first() {
            Some(&field) => {
                let rest = b.call(c.drop, &[list, field]);
                b.con(c.triple, &[rest, first, list])
            }
            None => b.con(c.triple, &[list, x, list]),
        })
    });
    assert_eq!(order, "[ | [ | ] drop]");
}

/// Moving `prepend` would save a copy of `list`. It stays because it builds a
/// list of its own, which can be the start of a longer chain.
#[test]
fn keeps_a_write_before_a_read_that_builds_another_list() {
    let order = Ordered::new().cleaned(|c, b, [list, x, _]| {
        let longer = b.call(c.append, &[list, x]);
        let empty = b.con(c.nil, &[]);
        let other = b.call(c.prepend, &[empty, list]);
        b.con(c.triple, &[longer, x, other])
    });
    assert_eq!(order, "append prepend");
}
