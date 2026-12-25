use super::inline::Inlining;
use super::{
    Atom, Builder, Expr, ExprId, FnId, InlineLimits, Local, Program, normalize_with_limits,
    structural, validate,
};
use crate::constructor;

fn fixture() -> (Program, FnId, FnId) {
    let (mut program, nat, _, _) = super::tests::types();
    let effect = program.declare("effect", &[], nat);
    let helper = program.declare("helper", &[], nat);
    let zero = program.intern_number(nat, 0).unwrap();
    program.define(helper, |b, _| {
        b.call(effect, &[]);
        b.known(zero)
    });
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        b.call(helper, &[]);
        let alias = b.known(zero);
        b.known(zero); // An unused eager binding must survive normalization.
        alias
    });
    let body = program.function(main).body().unwrap();
    let alias = program.bindings(body.bindings)[1];
    program.write(alias, Expr::Atom(Atom(Local::at(0))));
    program.set_entry(main);
    validate(&program).unwrap();
    (program, helper, effect)
}

#[test]
fn removes_aliases_and_preserves_calls() {
    let (mut program, helper, effect) = fixture();
    structural(&mut program);
    validate(&program).unwrap();
    let body = program.function(program.entry()).body().unwrap();
    let bindings = program.bindings(body.bindings);
    assert_eq!(bindings.len(), 2);
    assert!(matches!(program.expr(bindings[0]), Expr::Call(id, _) if id == helper));
    assert!(matches!(program.expr(bindings[1]), Expr::Static(..)));
    assert_eq!(program.expr(body.tail), Expr::Atom(Atom(Local::at(0))));
    let body = program.function(helper).body().unwrap();
    let bindings = program.bindings(body.bindings);
    assert_eq!(bindings.len(), 1);
    assert!(matches!(program.expr(bindings[0]), Expr::Call(id, _) if id == effect));
}

#[test]
fn inlines_from_original_bodies() {
    let (mut program, nat, _, _) = super::tests::types();
    let effect = program.declare("effect", &[], nat);
    let mut chain = vec![];
    for at in 0..8 {
        let called = chain.last().copied().unwrap_or(effect);
        let id = program.declare(&format!("helper_{at}"), &[], nat);
        program.define(id, |b, _| b.call(called, &[]));
        chain.push(id);
    }
    program.set_entry(*chain.last().unwrap());
    normalize_with_limits(
        &mut program,
        InlineLimits {
            max_depth: 1,
            ..Default::default()
        },
    );
    validate(&program).unwrap();
    for (at, &id) in chain.iter().enumerate() {
        let expected = at.checked_sub(2).map_or(effect, |at| chain[at]);
        let tail = program.function(id).body().unwrap().tail;
        assert!(
            matches!(program.expr(tail), Expr::Call(called, _) if called == expected),
            "helper_{at} expanded beyond the original-body depth limit"
        );
    }
}

#[test]
fn rebuilds_structurally_with_zero_inline_limits() {
    let (original, _, _) = fixture();
    let mut expected = original.clone();
    structural(&mut expected);
    assert!(Inlining::new(&original, InlineLimits::default()).is_some());
    for limits in [
        InlineLimits {
            max_callee: 0,
            ..Default::default()
        },
        InlineLimits {
            per_function: 0,
            ..Default::default()
        },
        InlineLimits {
            total: 0,
            ..Default::default()
        },
        InlineLimits {
            max_depth: 0,
            ..Default::default()
        },
    ] {
        assert!(Inlining::new(&original, limits).is_none());
        let mut actual = original.clone();
        normalize_with_limits(&mut actual, limits);
        validate(&actual).unwrap();
        assert_eq!(actual, expected, "{limits:?}");
    }
}

#[test]
fn eliminates_identity_matches() {
    let (mut program, nat, _, _) = super::tests::types();
    let id = program.declare("id", &[nat], nat);
    program.define(id, |b, args| b.match_(args[0], nat, Builder::con));
    program.set_entry(id);
    validate(&program).unwrap();

    structural(&mut program);
    validate(&program).unwrap();
    let body = program.function(id).body().unwrap();
    assert!(
        program.bindings(body.bindings).is_empty(),
        "nothing is left"
    );
    assert_eq!(program.expr(body.tail), Expr::Atom(Atom(Local::at(0))));
}

#[test]
fn eliminates_identity_match_with_constant_tags() {
    let mut program = Program::default();
    let bool_ = program.declare_type("Bool");
    program.define_type(
        bool_,
        &[constructor("False", &[]), constructor("True", &[])],
    );
    let comparison = program.declare("comparison", &[], bool_);
    let function = program.declare("test", &[], bool_);
    program.define(function, |b, _| {
        let compared = b.call(comparison, &[]);
        b.match_(compared, bool_, |b, ctor, _| {
            let known = b.value(bool_, &crate::Value(ctor, vec![])).unwrap();
            b.known(known)
        })
    });
    program.set_entry(function);
    structural(&mut program);
    validate(&program).unwrap();

    let body = program.function(function).body().unwrap();
    assert!(program.bindings(body.bindings).is_empty());
    assert!(matches!(program.expr(body.tail), Expr::Call(id, _) if id == comparison));
}

#[test]
fn keeps_matches_that_change_values() {
    let mut program = Program::default();
    let bool_ = program.declare_type("Bool");
    program.define_type(
        bool_,
        &[constructor("False", &[]), constructor("True", &[])],
    );
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Both", &[bool_, bool_])]);

    let (no, yes) = (program.ctor_at(bool_, 0), program.ctor_at(bool_, 1));
    let not = program.declare("not", &[bool_], bool_);
    program.define(not, |b, args| {
        b.match_(args[0], bool_, |b, ctor, _| {
            b.con(if ctor == no { yes } else { no }, &[])
        })
    });
    let swap = program.declare("swap", &[pair], pair);
    program.define(swap, |b, args| {
        b.match_(args[0], pair, |b, ctor, fields| {
            b.con(ctor, &[fields[1], fields[0]])
        })
    });
    program.set_entry(not);
    validate(&program).unwrap();

    structural(&mut program);
    validate(&program).unwrap();
    for function in [not, swap] {
        let body = program.function(function).body().unwrap();
        assert!(
            matches!(program.expr(body.tail), Expr::Match(..)),
            "the match stays"
        );
    }
}

#[test]
fn keeps_matches_with_effects() {
    let (mut program, nat, _, _) = super::tests::types();
    let effect = program.declare("effect", &[], nat);
    let function = program.declare("held", &[nat], nat);
    program.define(function, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            b.call(effect, &[]);
            b.con(ctor, fields)
        })
    });
    program.set_entry(function);
    validate(&program).unwrap();

    structural(&mut program);
    validate(&program).unwrap();
    let body = program.function(function).body().unwrap();
    assert!(matches!(program.expr(body.tail), Expr::Match(..)));
}

#[test]
fn rejects_matches_on_uninhabited_types() {
    let mut program = Program::default();
    let never = program.declare_type("Never");
    program.define_type(never, &[]);
    let function = program.declare("held", &[never], never);
    program.define(function, |b, args| {
        b.match_(args[0], never, |_, _, _| unreachable!("no arm to build"))
    });
    program.set_entry(function);
    let error = validate(&program).unwrap_err();
    assert!(
        error.message.contains("matches on nothing at all"),
        "{error}"
    );
}

fn declare_order(program: &mut Program) -> crate::TypeId {
    let order = program.declare_type("Order");
    program.define_type(
        order,
        &[
            constructor("Lt", &[]),
            constructor("Eq", &[]),
            constructor("Gt", &[]),
        ],
    );
    order
}

#[test]
fn collapses_boolean_tag_round_trip() {
    let library = super::fixture::Library::new();
    let (nat, bool_, less_than) = (library.nat, library.bool_, library.less_than);
    let (false_, true_) = (library.false_, library.true_);
    let mut program = library.program;
    let order = declare_order(&mut program);
    let [lt, eq, gt] = [0, 1, 2].map(|at| program.ctor_at(order, at));
    let main = program.declare("main", &[nat, nat], nat);
    program.define(main, |b, args| {
        let below = b.call(less_than, &args[..2]);
        let same = b.call(library.equals, &args[..2]);
        let ordered = b.match_(below, bool_, |b, ctor, _| {
            if ctor == true_ {
                return b.con(lt, &[]);
            }
            b.match_(same, bool_, |b, ctor, _| {
                b.con(if ctor == true_ { eq } else { gt }, &[])
            })
        });
        let truth = b.match_(ordered, order, |b, ctor, _| {
            b.con(if ctor == lt { true_ } else { false_ }, &[])
        });
        b.match_(
            truth,
            bool_,
            |_, ctor, _| if ctor == true_ { args[0] } else { args[1] },
        )
    });
    program.set_entry(main);
    validate(&program).unwrap();
    structural(&mut program);
    validate(&program).unwrap();
    let body = program.function(main).body().unwrap();
    assert!(
        matches!(program.expr(body.tail), Expr::Match(Atom(on), _) if on.index() == 2),
        "{}",
        program.render()
    );
}

#[test]
fn folds_comparison_below_zero() {
    let library = super::fixture::Library::new();
    let mut program = library.program;
    let function = program.declare("test", &[library.nat], library.bool_);
    let one = program.declare("below_one", &[library.nat], library.bool_);
    for (function, limit) in [(function, 0), (one, 1)] {
        program.define(function, |b, args| {
            let limit = b.number(library.nat, limit).unwrap();
            let limit = b.known(limit);
            b.call(library.less_than, &[args[0], limit])
        });
    }
    program.set_entry(function);
    super::normalize::identities(&mut program);
    validate(&program).unwrap();

    let tail = |function| program.expr(program.function(function).body().unwrap().tail);
    assert!(matches!(tail(function), Expr::Con(ctor, _) if ctor == library.false_));
    assert!(matches!(tail(one), Expr::Call(id, _) if id == library.less_than));
}

/// `main`, rendered after the whole schedule, where it takes a byte's
/// number apart, orders it against a number, and asks whether the order
/// is one `answers` says yes to.
#[expect(
    clippy::too_many_lines,
    reason = "the byte, the order and the question are each built by hand"
)]
fn asked_of_order(answers: fn(usize) -> bool) -> String {
    let library = super::fixture::Library::new();
    let (nat, bool_, less_than, equals) = (
        library.nat,
        library.bool_,
        library.less_than,
        library.equals,
    );
    let (false_, true_) = (library.false_, library.true_);
    let mut program = library.program;
    let byte = program.declare_type("Byte");
    program.define_type(byte, &[constructor("Byte", &[nat])]);
    let order = declare_order(&mut program);
    let [lt, eq, gt] = [0, 1, 2].map(|at| program.ctor_at(order, at));
    let main = program.declare("main", &[byte, nat, nat, nat], nat);
    program.define(main, |b, args| {
        let ordered = b.match_(args[0], byte, |b, _, fields| {
            let below = b.call(less_than, &[fields[0], args[1]]);
            let same = b.call(equals, &[fields[0], args[1]]);
            b.match_(below, bool_, |b, ctor, _| {
                if ctor == true_ {
                    return b.con(lt, &[]);
                }
                b.match_(same, bool_, |b, ctor, _| {
                    b.con(if ctor == true_ { eq } else { gt }, &[])
                })
            })
        });
        let truth = b.match_(ordered, order, |b, ctor, _| {
            let at = [lt, eq, gt].iter().position(|&tag| tag == ctor).unwrap();
            b.con(if answers(at) { true_ } else { false_ }, &[])
        });
        b.match_(
            truth,
            bool_,
            |_, ctor, _| if ctor == true_ { args[2] } else { args[3] },
        )
    });
    program.set_entry(main);
    validate(&program).unwrap();
    super::schedule(&mut program);
    validate(&program).unwrap();
    let rendered = program.render();
    rendered
        .split("\n\n")
        .find(|definition| definition.starts_with("main"))
        .unwrap()
        .to_owned()
}

#[test]
fn reduces_at_most_to_one_comparison() {
    let body = asked_of_order(|at| at != 2);
    assert_eq!(body.matches("less_than(v1, v4)").count(), 1, "{body}");
    assert!(!body.contains("equals"), "{body}");
}

#[test]
fn asks_above_as_one_comparison() {
    let body = asked_of_order(|at| at == 2);
    assert_eq!(body.matches("less_than(v1, v4)").count(), 1, "{body}");
    assert!(!body.contains("equals"), "{body}");
}

/// `main(a, b, x, y, z)`: whether `a` is below `b` and, where not and
/// asked inside that arm, whether they are equal, each answer going on to
/// an unknown call of `x`, `y` or `z` by `arms`, for below, equal and
/// above.
fn ordered_calls(arms: [usize; 3]) -> String {
    let library = super::fixture::Library::new();
    let (nat, bool_, true_) = (library.nat, library.bool_, library.true_);
    let mut program = library.program;
    let unknown = program.declare("unknown", &[nat], nat);
    let main = program.declare("main", &[nat, nat, nat, nat, nat], nat);
    program.define(main, |b, args| {
        let below = b.call(library.less_than, &args[..2]);
        b.match_(below, bool_, |b, ctor, _| {
            if ctor == true_ {
                return b.call(unknown, &[args[2 + arms[0]]]);
            }
            let same = b.call(library.equals, &args[..2]);
            b.match_(same, bool_, |b, ctor, _| {
                let arm = if ctor == true_ { arms[1] } else { arms[2] };
                b.call(unknown, &[args[2 + arm]])
            })
        })
    });
    scheduled_main(program, main)
}

#[test]
fn asks_one_comparison_where_two_answers_go_on_alike() {
    // Below or equal is not above.
    let body = ordered_calls([0, 0, 1]);
    assert_eq!(body.matches("less_than(v1, v0)").count(), 1, "{body}");
    assert!(!body.contains("equals"), "{body}");
    // Below is not equal.
    let body = ordered_calls([0, 1, 0]);
    assert_eq!(body.matches("equals(v0, v1)").count(), 1, "{body}");
    assert!(!body.contains("less_than"), "{body}");
}

#[test]
fn asks_both_comparisons_where_three_answers_differ() {
    let body = ordered_calls([0, 1, 2]);
    assert_eq!(body.matches("less_than").count(), 1, "{body}");
    assert_eq!(body.matches("equals").count(), 1, "{body}");
}

#[derive(Clone, Copy)]
enum Carried {
    Argument,
    Sum,
}

/// `r = if flag then Some(a) else None`, or `Some(a + a)`, read by two
/// matches.
fn option_read_twice(carried: Carried) -> (Program, FnId) {
    let library = super::fixture::Library::new();
    let (nat, bool_, add, true_) = (library.nat, library.bool_, library.add, library.true_);
    let mut program = library.program;
    let option = program.declare_type("Option");
    program.define_type(
        option,
        &[constructor("None", &[]), constructor("Some", &[nat])],
    );
    let [none, some] = [0, 1].map(|at| program.ctor_at(option, at));
    let main = program.declare("main", &[bool_, nat, nat], nat);
    program.define(main, |b, args| {
        let built = b.match_(args[0], bool_, |b, ctor, _| {
            if ctor != true_ {
                return b.con(none, &[]);
            }
            let value = match carried {
                Carried::Argument => args[1],
                Carried::Sum => b.call(add, &[args[1], args[1]]),
            };
            b.con(some, &[value])
        });
        let mut read = |fallback: Atom| {
            b.match_(built, option, |_, ctor, fields| {
                if ctor == none { fallback } else { fields[0] }
            })
        };
        let x = read(args[2]);
        let y = read(args[1]);
        b.call(add, &[x, y])
    });
    program.set_entry(main);
    validate(&program).unwrap();
    structural(&mut program);
    validate(&program).unwrap();
    (program, main)
}

/// Whether anything reads the option, bound after the three parameters.
fn option_read(program: &Program, function: FnId) -> bool {
    let body = program.function(function).body().unwrap();
    super::walk::reads(program, super::walk::within(program, body), 3) > 0
}

/// Each read of an option a match built asks that match's question, so
/// nothing reads the option and cleanup drops it.
#[test]
fn reads_through_match_building_constructors() {
    let (program, main) = option_read_twice(Carried::Argument);
    assert!(!option_read(&program, main), "{}", program.render());
}

/// Where building it evaluates a call, reading through would evaluate the
/// call again, so the option is built once and read.
#[test]
fn keeps_constructor_built_after_a_call() {
    let (program, main) = option_read_twice(Carried::Sum);
    assert!(option_read(&program, main), "{}", program.render());
}

/// `Ok(Data(n))`, `Ok(End)` or `Error`, as a read returns, taken apart by an
/// arm for `Ok` that calls a definition: for `Data` alone, or for either.
#[expect(
    clippy::too_many_lines,
    reason = "one definition per type and function, as a frontend writes them"
)]
fn read_taken_apart(called_for_either: bool) -> (Program, usize) {
    let library = super::fixture::Library::new();
    let (nat, bool_, true_, succ) = (library.nat, library.bool_, library.true_, library.succ);
    let mut program = library.program;
    let chunk = program.declare_type("Chunk");
    program.define_type(
        chunk,
        &[constructor("End", &[]), constructor("Data", &[nat])],
    );
    let [end, data] = [0, 1].map(|at| program.ctor_at(chunk, at));
    let read = program.declare_type("Read");
    program.define_type(
        read,
        &[constructor("Error", &[]), constructor("Ok", &[chunk])],
    );
    let [err, ok] = [0, 1].map(|at| program.ctor_at(read, at));
    let next = program.declare("next", &[nat], nat);
    program.define(next, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == succ {
                b.call(next, &[fields[0]])
            } else {
                args[0]
            }
        })
    });
    let main = program.declare("main", &[bool_, bool_, nat], nat);
    program.define(main, |b, args| {
        let built = b.match_(args[0], bool_, |b, ctor, _| {
            if ctor != true_ {
                return b.con(err, &[]);
            }
            b.match_(args[1], bool_, |b, ctor, _| {
                let chunk = if ctor == true_ {
                    b.con(data, &[args[2]])
                } else {
                    b.con(end, &[])
                };
                b.con(ok, &[chunk])
            })
        });
        b.match_(built, read, |b, ctor, fields| {
            if ctor == err {
                return args[2];
            }
            let either = called_for_either.then(|| b.call(next, &[args[2]]));
            b.match_(fields[0], chunk, |b, ctor, fields| {
                if ctor == end {
                    either.unwrap_or(args[2])
                } else {
                    b.call(next, &[fields[0]])
                }
            })
        })
    });
    program.set_entry(main);
    validate(&program).unwrap();
    super::normalize::reread(&mut program);
    super::cleanup::cleanup(&mut program);
    validate(&program).unwrap();
    let body = program.function(main).body().unwrap();
    let calls = super::walk::within(&program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Call(callee, _) if callee == next))
        .count();
    (program, calls)
}

/// The arm for `Ok` is reached from two places, but only `Data` reaches the
/// call in it, so the call is written once.
#[test]
fn reads_through_an_arm_whose_call_one_constructor_reaches() {
    let (program, calls) = read_taken_apart(false);
    let text = program.render();
    assert!(!text.contains("Ok(v"), "{text}");
    assert_eq!(calls, 1, "{text}");
}

/// A call both constructors reach would be written twice.
#[test]
fn keeps_a_constructor_whose_copied_arm_would_repeat_a_call() {
    let (program, calls) = read_taken_apart(true);
    let text = program.render();
    assert!(text.contains("Ok(v"), "{text}");
    assert_eq!(calls, 2, "{text}");
}

/// A known value the program takes apart itself is passed whole where it
/// was, so a loop started from one keeps its shape.
#[test]
fn rereading_leaves_a_known_value_it_did_not_build() {
    let (mut program, nat, _, _) = super::tests::types();
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[nat, nat])]);
    let start = program.declare("start", &[nat], nat);
    let [one, two] = [1, 2].map(|n| super::tests::nat(&program, nat, n));
    let known = super::Value(program.ctor_at(pair, 0), vec![one, two]);
    program.define(start, |b, _| {
        let known = b.value(pair, &known).unwrap();
        let known = b.known(known);
        b.match_(known, pair, |_, _, fields| fields[1])
    });
    program.set_entry(start);
    validate(&program).unwrap();
    let before = program.render();
    super::normalize::reread(&mut program);
    assert_eq!(program.render(), before);
}

/// A word in the only wrapper its type has, chosen by a match and then
/// taken out, is chosen once: reading through would write what follows in
/// both arms for a wrapper that costs nothing to build.
#[test]
fn keeps_a_wrapper_chosen_by_a_match() {
    let library = super::fixture::Library::new();
    let (nat, bool_, true_, add) = (library.nat, library.bool_, library.true_, library.add);
    let mut program = library.program;
    let word = program.declare_type("Word");
    program.define_type(word, &[constructor("Word", &[nat])]);
    let wrap = program.ctor_at(word, 0);
    let main = program.declare("main", &[bool_, nat, nat], nat);
    program.define(main, |b, args| {
        let chosen = b.match_(args[0], bool_, |b, ctor, _| {
            b.con(wrap, &[args[if ctor == true_ { 1 } else { 2 }]])
        });
        b.match_(chosen, word, |b, _, fields| {
            b.call(add, &[fields[0], args[1]])
        })
    });
    program.set_entry(main);
    validate(&program).unwrap();
    structural(&mut program);
    validate(&program).unwrap();
    let body = program.function(main).body().unwrap();
    let sums = super::walk::within(&program, body)
        .filter(|&expr| matches!(program.expr(expr), Expr::Call(callee, _) if callee == add))
        .count();
    assert_eq!(sums, 1, "{}", program.render());
}

fn declare_result(
    program: &mut Program,
    nat: crate::TypeId,
) -> (crate::TypeId, [crate::CtorId; 2]) {
    let result = program.declare_type("Result");
    program.define_type(
        result,
        &[constructor("Ok", &[nat]), constructor("Error", &[nat])],
    );
    (result, [0, 1].map(|at| program.ctor_at(result, at)))
}

/// `main(a, b, c)`: a `Result` decided as a call would decide it, `Ok(a)`
/// where `a` is below `b`, else `Ok(c)` where `a` is `c`, else `Error` of
/// `b` less `a` as many times as `steps`, then taken apart by `reads` matches, the first adding its value
/// to `c` or multiplying it by `c`, the second doing so with `b`, the
/// answers added: `main` as the whole schedule leaves it.
fn result_read(reads: usize, steps: usize) -> String {
    let library = super::fixture::Library::new();
    let (nat, bool_, true_) = (library.nat, library.bool_, library.true_);
    let mut program = library.program;
    let (result, [ok, err]) = declare_result(&mut program, nat);
    let main = program.declare("main", &[nat, nat, nat], nat);
    program.define(main, |b, args| {
        let below = b.call(library.less_than, &args[..2]);
        let built = b.match_(below, bool_, |b, ctor, _| {
            if ctor == true_ {
                return b.con(ok, &[args[0]]);
            }
            let same = b.call(library.equals, &[args[0], args[2]]);
            b.match_(same, bool_, |b, ctor, _| {
                if ctor == true_ {
                    return b.con(ok, &[args[2]]);
                }
                let left =
                    (0..steps).fold(args[1], |left, _| b.call(library.sub, &[left, args[0]]));
                b.con(err, &[left])
            })
        });
        let mut total = None;
        for at in 0..reads {
            let read = b.match_(built, result, |b, ctor, fields| {
                let by = if ctor == ok { library.add } else { library.mul };
                b.call(by, &[fields[0], args[2 - at]])
            });
            total = Some(total.map_or(read, |sum| b.call(library.add, &[sum, read])));
        }
        total.unwrap()
    });
    scheduled_main(program, main)
}

/// `main` as the whole schedule leaves it.
fn scheduled_main(mut program: Program, main: FnId) -> String {
    program.set_entry(main);
    validate(&program).unwrap();
    super::schedule(&mut program);
    validate(&program).unwrap();
    let rendered = program.render();
    rendered
        .split("\n\n")
        .find(|definition| definition.starts_with("main"))
        .unwrap()
        .to_owned()
}

/// A `Result` matched once, right where it was decided, is never built:
/// each arm that decided it goes on to what the match does with it,
/// with what it evaluated before building, however much that is.
#[test]
fn reads_through_a_result_decided_after_work() {
    for steps in [1, 20] {
        let body = result_read(1, steps);
        assert!(!body.contains("Ok(") && !body.contains("Error("), "{body}");
        assert_eq!(body.matches("sub(").count(), steps, "{body}");
    }
}

/// Read twice, working out again what the arms worked out would work it
/// out twice, so the `Result` is built and read.
#[test]
fn builds_a_result_read_twice_after_work() {
    let body = result_read(2, 1);
    assert!(body.contains("Error("), "{body}");
    assert_eq!(body.matches("sub(").count(), 1, "{body}");
}

/// `main(a, b, c)`: the number below `a`, or `b` for none, then the same
/// again bound one local deeper, with `b` or `c` for none.
fn matched_twice(fallback: usize) -> String {
    let library = super::fixture::Library::new();
    let nat = library.nat;
    let mut program = library.program;
    let zero = program.ctor_at(nat, 0);
    let main = program.declare("main", &[nat, nat, nat], nat);
    program.define(main, |b, args| {
        let below = |none: Atom| {
            b.match_(
                args[0],
                nat,
                |_, ctor, fields| {
                    if ctor == zero { none } else { fields[0] }
                },
            )
        };
        let both = [args[1], args[fallback]].map(below);
        b.call(library.mul, &both)
    });
    scheduled_main(program, main)
}

/// Two matches doing the same are one, though the locals their arms bind
/// have other numbers.
#[test]
fn shares_matches_that_do_the_same() {
    let body = matched_twice(1);
    assert_eq!(body.matches("match").count(), 1, "{body}");
}

#[test]
fn keeps_matches_whose_arms_differ() {
    let body = matched_twice(2);
    assert_eq!(body.matches("match").count(), 2, "{body}");
}

/// `main(a, b, c)`: whether `a` is below `b` and `b` is not `c`, decided by two
/// questions and built as a `Bool`, then read once, adding `a` to `c` where
/// it holds and multiplying `b` by `c` where not: `main` as the whole
/// schedule leaves it.
fn both_hold() -> String {
    let library = super::fixture::Library::new();
    let (nat, bool_, true_, false_) = (library.nat, library.bool_, library.true_, library.false_);
    let mut program = library.program;
    let main = program.declare("main", &[nat, nat, nat], nat);
    program.define(main, |b, args| {
        let below = b.call(library.less_than, &args[..2]);
        let both = b.match_(below, bool_, |b, ctor, _| {
            if ctor != true_ {
                return b.con(false_, &[]);
            }
            let same = b.call(library.equals, &args[1..]);
            b.match_(same, bool_, |b, ctor, _| {
                b.con(if ctor == true_ { false_ } else { true_ }, &[])
            })
        });
        b.match_(both, bool_, |b, ctor, _| {
            if ctor == true_ {
                b.call(library.add, &[args[0], args[2]])
            } else {
                b.call(library.mul, &[args[1], args[2]])
            }
        })
    });
    scheduled_main(program, main)
}

/// A `Bool` costs nothing to build, and a target asks a condition built as
/// one in a single test, so the arm reached from two places is not copied
/// to read through it.
#[test]
fn builds_a_bool_whose_arm_would_be_copied() {
    let body = both_hold();
    assert_eq!(body.matches("mul(").count(), 1, "{body}");
}

/// Say that source wrote `value` on `line` of `file`.
fn note(b: &mut Builder, value: Atom, file: &str, line: u32) {
    let place = b.places().on_line(file, line);
    b.note_expression(value, place);
}

/// The file and line of `expr`.
fn line_of(program: &Program, expr: ExprId) -> Option<(String, u32)> {
    let line = program.places().line(program.place(expr)?)?;
    Some((program.places().path(line.file).to_string(), line.line))
}

/// Where `main` calls `effect` once `helper`, which calls it, is inlined:
/// `helper` wrote its call at `written`, and `main` calls `helper` at line 9.
fn inlined_call_line(written: Option<u32>) -> Option<(String, u32)> {
    let (mut program, nat, _, _) = super::tests::types();
    let effect = program.declare("effect", &[], nat);
    let helper = program.declare("helper", &[], nat);
    program.define(helper, |b, _| {
        let value = b.call(effect, &[]);
        if let Some(line) = written {
            note(b, value, "helper.fn", line);
        }
        value
    });
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let value = b.call(helper, &[]);
        note(b, value, "main.fn", 9);
        value
    });
    program.set_entry(main);
    normalize_with_limits(
        &mut program,
        InlineLimits {
            max_depth: 1,
            ..Default::default()
        },
    );
    validate(&program).unwrap();
    let tail = program.function(main).body().unwrap().tail;
    assert!(matches!(program.expr(tail), Expr::Call(called, _) if called == effect));
    line_of(&program, tail)
}

#[test]
fn an_inlined_call_keeps_the_line_it_was_written_at() {
    assert_eq!(
        inlined_call_line(Some(3)),
        Some(("helper.fn".to_owned(), 3))
    );
}

#[test]
fn an_inlined_call_written_at_no_line_is_at_its_caller_line() {
    assert_eq!(inlined_call_line(None), Some(("main.fn".to_owned(), 9)));
}

/// The line of the one call `main` keeps of two alike, written at the
/// lines `first` and `second`.
fn shared_call_line(first: u32, second: u32) -> Option<u32> {
    let (mut program, nat, _, _) = super::tests::types();
    let truth = program.declare_type("Bool");
    program.define_type(
        truth,
        &[constructor("False", &[]), constructor("True", &[])],
    );
    let yes = program.ctor_at(truth, 1);
    let both = program.declare_type("Both");
    program.define_type(both, &[constructor("Both", &[truth, truth])]);
    let pair = program.ctor_at(both, 0);
    let ends = program.declare("ends", &[nat], truth);
    program.define(ends, |b, args| {
        b.match_(args[0], nat, |b, _, fields| match fields {
            [] => b.con(yes, &[]),
            fields => b.call(ends, fields),
        })
    });
    let main = program.declare("main", &[nat], both);
    program.define(main, |b, args| {
        let once = b.call(ends, args);
        note(b, once, "main.fn", first);
        let again = b.call(ends, args);
        note(b, again, "main.fn", second);
        b.con(pair, &[once, again])
    });
    program.set_entry(main);
    validate(&program).unwrap();
    super::normalize::simplify(&mut program);
    validate(&program).unwrap();
    let body = program.function(main).body().unwrap();
    let [call] = program.bindings(body.bindings) else {
        panic!("two calls alike are one");
    };
    assert!(matches!(program.expr(*call), Expr::Call(called, _) if called == ends));
    line_of(&program, *call).map(|(_, line)| line)
}

/// The second call is never made: the first, at its line, is the one that
/// runs.
#[test]
fn one_call_written_for_two_is_at_the_line_of_the_first() {
    assert_eq!(shared_call_line(4, 5), Some(4));
}

/// A definition written whole while an expression is rewritten is no part
/// of that expression, so that inlined it is at the line of each call.
#[test]
fn a_definition_written_while_rewriting_a_line_is_not_at_it() {
    let (mut program, nat, _, _) = super::tests::types();
    let effect = program.declare("effect", &[], nat);
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let value = b.call(effect, &[]);
        note(b, value, "main.fn", 3);
        value
    });
    let rewritten = program.function(main).body().unwrap().tail;
    let helper = program.declare("helper", &[], nat);
    let outer = program.terms.write_at(program.terms.place(rewritten));
    program.define(helper, |b, _| b.call(effect, &[]));
    let beside = program.terms.push(Expr::Call(effect, super::Range::EMPTY));
    program.terms.resume(outer);
    let written = program.function(helper).body().unwrap().tail;
    assert_eq!(program.place(written), None);
    assert_eq!(line_of(&program, beside), Some(("main.fn".to_owned(), 3)));
}
