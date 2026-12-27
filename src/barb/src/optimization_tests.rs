mod branches;
mod chains;
mod cleanup;
mod invariants;
mod leaves;
mod sequences;

use super::budget::{Budget, LimitExceeded};
use super::constant::OwnedConstant;
use super::evaluate::{CannotFold, Evaluator};
use super::normalize::fold_with_limits;
use super::{
    Body, ConstantView, Expr, ExprId, FnId, FoldLimits, InlineLimits, Program, TypeId, Value,
    arithmetic, decode, fold, normalize_with_limits, schedule, validate,
};
use crate::constructor;

/// `Nat`, `Bool` and their arithmetic, as a source library writes them. A
/// test gives the program its entry.
fn library() -> Program {
    super::fixture::Library::new().program
}

/// `id` of `original` in `optimized`, found by name: sweep renumbers what
/// it keeps.
fn same(original: &Program, optimized: &Program, id: FnId) -> FnId {
    named(optimized, original.name(original.function(id).name))
}

/// The names of the bodyless calls `trace` recorded.
fn names(program: &Program, trace: &[FnId]) -> Vec<String> {
    trace
        .iter()
        .map(|&id| program.name(program.function(id).name).to_owned())
        .collect()
}

fn named(program: &Program, name: &str) -> FnId {
    FnId::at(
        program
            .functions()
            .iter()
            .position(|f| program.name(f.name) == name)
            .unwrap(),
    )
}

/// How a program may be optimized: not at all, by each stage of the
/// schedule alone, and by the whole schedule. Each stage must keep what a
/// program means on its own, not only after the stages before it.
fn schedules() -> Vec<(&'static str, Stages)> {
    vec![
        ("nothing", |_| {}),
        ("structural", super::structural),
        ("swaps", super::swap::swaps),
        ("descent", super::descent::descend),
        ("inlining", |p| {
            normalize_with_limits(p, InlineLimits::default());
        }),
        ("fusion", super::fuse::fuse),
        ("first elements", super::head::heads),
        ("identities", super::normalize::identities),
        ("folding", fold),
        ("simplifying each definition", |p| {
            for id in p.graph().callees_first() {
                super::normalize::resimplify(p, &[id]);
            }
        }),
        ("simplifying", super::normalize::simplify),
        ("loop invariants", super::lift::invariant::lift),
        ("unread parameters", super::unread::unread),
        ("cleanup", super::cleanup::cleanup),
        ("everything", schedule),
    ]
}

/// Some stages of the schedule, run in order on a program.
type Stages = fn(&mut Program);

// Independent, deliberately small structural oracle. It executes every eager
// binding, records opaque calls, and does not use recognition or the folder.
fn run(program: &Program, id: FnId, args: Vec<Value>, trace: &mut Vec<FnId>) -> Value {
    fn body(program: &Program, b: Body, mut env: Vec<Value>, trace: &mut Vec<FnId>) -> Value {
        for &id in program.bindings(b.bindings) {
            let value = expr(program, id, &env, trace);
            env.push(value);
        }
        expr(program, b.tail, &env, trace)
    }
    fn expr(program: &Program, id: ExprId, env: &[Value], trace: &mut Vec<FnId>) -> Value {
        let args = |range| {
            program
                .atoms(range)
                .iter()
                .map(|a| env[a.0.index()].clone())
                .collect()
        };
        match program.expr(id) {
            Expr::Atom(a) => env[a.0.index()].clone(),
            Expr::Static(value) => {
                let value = program.constant(value);
                decode(program, value.owner(), value.encoded()).0
            }
            Expr::Con(ctor, fields) => Value(ctor, args(fields)),
            Expr::Call(called, fields) => run(program, called, args(fields), trace),
            Expr::Match(a, arms) => {
                let Value(ctor, fields) = &env[a.0.index()];
                let arm = program.arms(arms).iter().find(|a| a.ctor == *ctor).unwrap();
                let mut inner = env.to_vec();
                inner.extend(fields.iter().cloned());
                body(program, arm.body, inner, trace)
            }
        }
    }
    if let Some(b) = program.function(id).body() {
        body(program, b, args, trace)
    } else {
        trace.push(id);
        let result = program.function(id).result;
        Value(program.ctor_at(result, 0), vec![])
    }
}

fn arithmetic_probes() -> (Program, Vec<FnId>) {
    let mut original = library();
    let ty = original.params(named(&original, "add"))[0];
    let mut probes = vec![];
    for name in ["add", "sub", "mul", "div", "mod", "equals", "less_than"] {
        let called = named(&original, name);
        for left in 0..3 {
            for right in 0..3 {
                let id = original.declare(
                    &format!("probe_{name}_{left}_{right}"),
                    &[ty],
                    original.function(called).result,
                );
                let zero = original.intern_number(ty, 0).unwrap();
                let one = original.intern_number(ty, 1).unwrap();
                original.define(id, |b, args| {
                    let values = [b.known(zero), b.known(one), args[0]];
                    b.call(called, &[values[left], values[right]])
                });
                probes.push(id);
            }
        }
    }
    super::fixture::enter(&mut original, &probes);
    validate(&original).unwrap();
    (original, probes)
}

#[test]
fn ablation_preserves_arithmetic_and_recognition() {
    let (original, probes) = arithmetic_probes();
    let ty = original.params(named(&original, "add"))[0];
    let recognized = arithmetic::recognise(&original);
    for (schedule, stages) in schedules() {
        // Each probe is its own program, entered there.
        for &id in &probes {
            let mut optimized = original.clone();
            optimized.set_entry(id);
            stages(&mut optimized);
            validate(&optimized).unwrap();
            let preserved = arithmetic::recognise(&optimized);
            for (at, function) in optimized.functions().iter().enumerate() {
                let name = optimized.name(function.name);
                if let Some(before) = (0..original.functions().len())
                    .find(|&before| original.name(original.function(FnId::at(before)).name) == name)
                {
                    assert_eq!(
                        preserved.operation(FnId::at(at)),
                        recognized.operation(FnId::at(before)),
                        "{name}, {schedule}"
                    );
                }
            }
            for n in 0..6 {
                let args = vec![super::tests::nat(&original, ty, n)];
                let expected = run(&original, id, args.clone(), &mut vec![]);
                assert_eq!(
                    run(&optimized, optimized.entry(), args, &mut vec![]),
                    expected,
                    "{}({n}), {schedule}",
                    original.name(original.function(id).name)
                );
            }
        }
    }
}

#[test]
fn collects_constants_using_safe_laws() {
    let mut original = library();
    let add = named(&original, "add");
    let mul = named(&original, "mul");
    let monus = named(&original, "sub");
    let div = named(&original, "div");
    let ty = original.params(add)[0];
    let three = original.intern_number(ty, 3).unwrap();
    let five = original.intern_number(ty, 5).unwrap();
    let mut probes = vec![];
    for (name, called, expected) in [
        ("sum", add, 8),
        ("product", mul, 15),
        ("monus", monus, 8),
        ("quotient", div, 15),
    ] {
        let id = algebra_probe(&mut original, name, called, ty, three, five);
        probes.push(ArithmeticProbe {
            name,
            before: id,
            called,
            expected,
        });
    }
    for probe in probes {
        let mut entered = original.clone();
        entered.set_entry(probe.before);
        validate(&entered).unwrap();
        let mut optimized = entered.clone();
        schedule(&mut optimized);
        validate(&optimized).unwrap();
        assert_normalized_arithmetic(&entered, &optimized, ty, probe);
    }
}

#[test]
fn summarizes_shared_linear_terms() {
    let mut program = library();
    let add = named(&program, "add");
    let ty = program.params(add)[0];
    let three = program.intern_number(ty, 3).unwrap();
    let test = program.declare("shared_affine", &[ty], ty);
    program.define(test, |b, args| {
        let three = b.known(three);
        let a = b.call(add, &[args[0], three]);
        let sum = b.call(add, &[a, args[0]]);
        b.call(add, &[a, sum])
    });
    program.set_entry(test);
    validate(&program).unwrap();

    let facts = program.analyze();
    let tail = program.function(test).body().unwrap().tail;
    let affine = facts.affine(tail).expect("a bounded affine summary");
    assert_eq!(affine.constant, 6);
    assert_eq!(
        affine.terms,
        vec![super::AffineTerm {
            atom: super::Atom(super::Local::at(0)),
            coefficient: 3
        }]
    );
}

#[test]
fn limits_affine_summaries() {
    let mut program = library();
    let add = named(&program, "add");
    let mul = named(&program, "mul");
    let ty = program.params(add)[0];

    let nonlinear = program.declare("nonlinear", &[ty, ty], ty);
    program.define(nonlinear, |b, args| b.call(mul, args));

    let params = vec![ty; 9];
    let crowded = program.declare("crowded", &params, ty);
    program.define(crowded, |b, args| {
        args[1..]
            .iter()
            .fold(args[0], |sum, &term| b.call(add, &[sum, term]))
    });
    super::fixture::enter(&mut program, &[nonlinear, crowded]);
    validate(&program).unwrap();

    let facts = program.analyze();
    for id in [nonlinear, crowded] {
        let tail = program.function(id).body().unwrap().tail;
        assert!(facts.affine(tail).is_none(), "{}", program.render());
    }
}

fn algebra_probe(
    program: &mut Program,
    name: &str,
    called: FnId,
    ty: TypeId,
    three: super::ConstId,
    five: super::ConstId,
) -> FnId {
    let id = program.declare(name, &[ty], ty);
    program.define(id, |b, args| {
        let three = b.known(three);
        let five = b.known(five);
        match name {
            "sum" => {
                let inner = b.call(called, &[args[0], five]);
                b.call(called, &[three, inner])
            }
            "product" => {
                let inner = b.call(called, &[five, args[0]]);
                b.call(called, &[inner, three])
            }
            "monus" | "quotient" => {
                let inner = b.call(called, &[args[0], three]);
                b.call(called, &[inner, five])
            }
            _ => unreachable!("an arithmetic probe"),
        }
    });
    id
}

struct ArithmeticProbe<'a> {
    name: &'a str,
    before: FnId,
    called: FnId,
    expected: u64,
}

fn assert_normalized_arithmetic(
    original: &Program,
    optimized: &Program,
    ty: TypeId,
    ArithmeticProbe {
        name,
        before,
        called,
        expected,
    }: ArithmeticProbe<'_>,
) {
    let id = optimized.entry();
    let called = same(original, optimized, called);
    assert_eq!(calls_to(optimized, id, called), 1, "{}", optimized.render());
    let body = optimized.function(id).body().unwrap();
    let Expr::Call(actual, args) = optimized.expr(body.tail) else {
        panic!("normalized arithmetic is one call\n{}", optimized.render());
    };
    assert_eq!(actual, called);
    let [dynamic, constant] = optimized.atoms(args) else {
        panic!("binary arithmetic");
    };
    assert_eq!(dynamic.0.index(), 0, "constant belongs on the right");
    let binding = optimized.bindings(body.bindings)[constant.0.index() - 1];
    let Expr::Static(value) = optimized.expr(binding) else {
        panic!("combined constant\n{}", optimized.render());
    };
    let ConstantView::Natural(value) = optimized.constant(value).view() else {
        panic!("a natural constant");
    };
    assert_eq!(value.try_u64(), Ok(expected));

    for n in [0, 1, 5, 8, 14, 15, 16, 31] {
        let args = vec![super::tests::nat(original, ty, n)];
        assert_eq!(
            run(optimized, id, args.clone(), &mut vec![]),
            run(original, before, args, &mut vec![]),
            "{name}({n})"
        );
    }
}

#[test]
fn keeps_self_division_and_unrecognized_calls() {
    let mut program = library();
    let div = named(&program, "div");
    let ty = program.params(div)[0];
    let test = program.declare("self_div", &[ty], ty);
    program.define(test, |b, args| b.call(div, &[args[0], args[0]]));
    let fake = program.declare("add_lookalike", &[ty, ty], ty);
    program.define(fake, |_, args| args[0]);
    let use_fake = program.declare("use_fake", &[ty], ty);
    let zero = program.intern_number(ty, 0).unwrap();
    program.define(use_fake, |b, args| {
        let zero = b.known(zero);
        b.call(fake, &[zero, args[0]])
    });
    super::normalize::identities(&mut program);
    assert!(
        matches!(program.expr(program.function(test).body().unwrap().tail), Expr::Call(called, _) if called == div)
    );
    assert!(
        matches!(program.expr(program.function(use_fake).body().unwrap().tail), Expr::Call(called, _) if called == fake)
    );
}

fn effect_program() -> Program {
    let mut original = library();
    let mul = named(&original, "mul");
    let ty = original.params(mul)[0];
    let first = original.declare("first_effect!", &[], ty);
    let second = original.declare("second_effect!", &[], ty);
    let zero = original.intern_number(ty, 0).unwrap();
    let helper = original.declare("effect_then_zero", &[], ty);
    original.define(helper, |b, _| {
        b.call(first, &[]);
        b.known(zero)
    });
    let test = original.declare("eager_test", &[], ty);
    original.define(test, |b, _| {
        let value = b.call(helper, &[]);
        b.match_(value, ty, |b, _, _| {
            let effect = b.call(second, &[]);
            let zero = b.known(zero);
            b.call(mul, &[zero, effect])
        })
    });
    original.set_entry(test);
    original
}

#[test]
fn preserves_eager_effects() {
    let original = effect_program();
    let helper = named(&original, "effect_then_zero");
    let ty = original.function(helper).result;
    for (schedule, stages) in schedules() {
        let mut optimized = original.clone();
        stages(&mut optimized);
        let mut trace = vec![];
        assert_eq!(
            run(&optimized, optimized.entry(), vec![], &mut trace),
            super::tests::nat(&original, ty, 0)
        );
        assert_eq!(
            names(&optimized, &trace),
            ["first_effect!", "second_effect!"],
            "{schedule}"
        );
    }
    // The evaluator must decline the whole helper, even though its answer is
    // known: an error is not permission to skip an eager binding.
    let recognised = arithmetic::recognise(&original);
    assert_eq!(
        Evaluator {
            program: &original,
            recognised: &recognised
        }
        .body(
            original.function(helper).body().unwrap(),
            vec![],
            &mut Budget::new(FoldLimits::default())
        )
        .unwrap_err(),
        CannotFold::ExternalCall
    );
}

#[test]
fn preserves_effect_paths() {
    let (mut program, ty, _, _) = super::tests::types();
    let first = program.declare("zero_effect", &[], ty);
    let second = program.declare("successor_effect", &[], ty);
    let helper = program.declare("helper", &[ty], ty);
    program.define(helper, |b, args| {
        b.match_(args[0], ty, |b, _, fields| {
            b.call(if fields.is_empty() { first } else { second }, &[])
        })
    });
    let test = program.declare("test", &[ty], ty);
    program.define(test, |b, args| b.call(helper, args));
    program.set_entry(test);
    schedule(&mut program);
    for (n, effect) in [(0, "zero_effect"), (1, "successor_effect")] {
        let mut trace = vec![];
        run(
            &program,
            program.entry(),
            vec![super::tests::nat(&program, ty, n)],
            &mut trace,
        );
        assert_eq!(names(&program, &trace), [effect]);
    }
}

#[test]
fn preserves_effects_in_selected_arm() {
    let (mut program, ty, _, _) = super::tests::types();
    let effect = program.declare("effect!", &[], ty);
    let zero = program.intern_number(ty, 0).unwrap();
    let test = program.declare("test", &[], ty);
    program.define(test, |b, _| {
        let zero = b.known(zero);
        b.match_(zero, ty, |b, _, _| {
            b.call(effect, &[]);
            zero
        })
    });
    fold(&mut program);
    let mut trace = vec![];
    run(&program, test, vec![], &mut trace);
    assert_eq!(trace, [effect]);
    // The arm is taken where the match stood, and its call stays in it.
    assert!(
        expressions(&program, test)
            .iter()
            .any(|expr| matches!(expr, Expr::Call(called, _) if *called == effect))
    );
}

#[test]
fn preserves_unknown_nonreturning_bindings() {
    let (mut program, ty, _, _) = super::tests::types();
    let looping = program.declare("looping", &[], ty);
    program.define(looping, |b, _| b.call(looping, &[]));
    let zero = program.intern_number(ty, 0).unwrap();
    let helper = program.declare("helper", &[], ty);
    program.define(helper, |b, _| {
        b.call(looping, &[]);
        b.known(zero)
    });
    let test = program.declare("test", &[], ty);
    program.define(test, |b, _| b.call(helper, &[]));
    program.set_entry(test);
    validate(&program).expect("validation must accept nonterminating definitions");
    fold(&mut program);
    assert!(matches!(
        program.expr(program.function(test).body().unwrap().tail),
        Expr::Call(..)
    ));
}

#[test]
fn refolds_only_selected_functions() {
    let mut program = library();
    let mul = named(&program, "mul");
    let ty = program.params(mul)[0];
    let effect = program.declare("effect!", &[], ty);
    let first = program.declare("first!", &[], ty);
    let second = program.declare("second!", &[], ty);
    let three = program.intern_number(ty, 3).unwrap();
    for id in [first, second] {
        program.define(id, |b, _| {
            b.call(effect, &[]);
            let three = b.known(three);
            b.call(mul, &[three, three])
        });
    }
    super::fixture::enter(&mut program, &[first, second]);
    validate(&program).unwrap();
    let original = program.clone();
    super::normalize::resimplify(&mut program, &[]);
    assert_eq!(program, original);
    super::normalize::resimplify(&mut program, &[first]);
    assert!(matches!(
        program.expr(program.function(first).body().unwrap().tail),
        Expr::Static(..)
    ));
    assert_eq!(
        expressions(&program, second),
        expressions(&original, second)
    );
    let mut trace = vec![];
    assert_eq!(
        run(&program, first, vec![], &mut trace),
        super::tests::nat(&program, ty, 9)
    );
    assert_eq!(trace, [effect]);

    // Recognition and external declarations remain untouched on the local path.
    let folded = program.clone();
    super::normalize::resimplify(&mut program, &[mul]);
    super::normalize::resimplify(&mut program, &[effect]);
    assert_eq!(program, folded);
}

#[test]
fn refolds_callees_before_callers() {
    let (mut program, ty, _, _) = super::tests::types();
    let zero = program.intern_number(ty, 0).unwrap();
    // Evaluating this chain at once exceeds the depth limit. Folding its
    // callees first makes every call just one step, even in caller-first input.
    let ids: Vec<_> = (0..=FoldLimits::default().max_depth)
        .map(|at| program.declare(&format!("step_{at}"), &[], ty))
        .collect();
    for (at, &id) in ids.iter().enumerate() {
        program.define(id, |b, _| {
            if let Some(&next) = ids.get(at + 1) {
                b.call(next, &[])
            } else {
                b.known(zero)
            }
        });
    }
    super::normalize::resimplify(&mut program, &ids);
    for id in ids {
        assert!(matches!(
            program.expr(program.function(id).body().unwrap().tail),
            Expr::Static(..)
        ));
    }
}

/// A match of one arm floated in the arm of another floats what follows
/// that one too, so what the inner arm evaluated is in scope for the rest
/// of the outer body: taking the same value apart again takes the same
/// arm, and the same sum over what it holds is the sum already evaluated.
#[test]
fn reuses_results_across_nested_matches() {
    let library = super::fixture::Library::new();
    let (nat, add, mul) = (library.nat, library.add, library.mul);
    let mut p = library.program;
    let wrapped = p.declare_type("Wrapped");
    p.define_type(wrapped, &[constructor("Wrap", &[nat])]);
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[wrapped, nat])]);
    let (wrap, both) = (p.ctor_at(wrapped, 0), p.ctor_at(pair, 0));
    // sum(r) = match r { Pair(w, k) => match w { Wrap(n) => n + k } }
    let sum = |b: &mut super::builder::Builder<'_>, r| {
        b.match_(r, pair, |b, _, fields| {
            let k = fields[1];
            b.match_(fields[0], wrapped, |b, _, inner| {
                b.call(add, &[inner[0], k])
            })
        })
    };
    let twice = p.declare("twice", &[pair], nat);
    p.define(twice, |b, args| {
        let first = sum(b, args[0]);
        let second = sum(b, args[0]);
        b.call(mul, &[first, second])
    });
    super::fixture::enter(&mut p, &[twice]);
    validate(&p).unwrap();
    let original = p.clone();
    super::normalize::simplify(&mut p);
    validate(&p).unwrap();
    let adds = callees(&p, twice).iter().filter(|&&f| f == add).count();
    assert_eq!(adds, 1, "{}", p.render());
    for (n, k) in [(0, 0), (2, 3), (7, 1)] {
        let value = |program: &Program| {
            let n = super::tests::nat(program, nat, n);
            let k = super::tests::nat(program, nat, k);
            vec![Value(both, vec![Value(wrap, vec![n]), k])]
        };
        let expected = run(&original, twice, value(&original), &mut vec![]);
        assert_eq!(run(&p, twice, value(&p), &mut vec![]), expected);
    }
}

#[test]
fn shares_fold_fuel_across_definitions() {
    let mut program = library();
    let mul = named(&program, "mul");
    let ty = program.params(mul)[0];
    let mut tests = vec![];
    // Each on its own number: one call already worked out is not paid for
    // again.
    let three = program.intern_number(ty, 3).unwrap();
    for at in 0..200 {
        let n = program.intern_number(ty, at).unwrap();
        let id = program.declare(&format!("wide_{at}"), &[], ty);
        program.define(id, |b, _| {
            let args = [b.known(n), b.known(three)];
            b.call(mul, &args)
        });
        tests.push(id);
    }
    fold_with_limits(
        &mut program,
        FoldLimits {
            work: 500,
            ..FoldLimits::default()
        },
    );
    let folded = tests
        .iter()
        .filter(|&&id| {
            matches!(
                program.expr(program.function(id).body().unwrap().tail),
                Expr::Static(..)
            )
        })
        .count();
    assert!(folded > 0 && folded < tests.len(), "folded {folded}");
    let last = *tests.last().unwrap();
    assert_eq!(
        run(&program, last, vec![], &mut vec![]),
        super::tests::nat(&program, ty, 199 * 3)
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "size refusal, work refusal, and success for the same arithmetic expression"
)]
fn checks_bigint_limits_before_operating() {
    let mut program = library();
    let mul = named(&program, "mul");
    let ty = program.params(mul)[0];
    let n = num_bigint::BigUint::from(1u8) << 4000usize;
    let value = program.intern_natural(ty, &n).unwrap();
    let test = program.declare("expensive", &[], ty);
    program.define(test, |b, _| {
        let n = b.known(value);
        b.call(mul, &[n, n])
    });
    let recognised = arithmetic::recognise(&program);
    let evaluator = Evaluator {
        program: &program,
        recognised: &recognised,
    };
    let body = program.function(test).body().unwrap();
    let mut size = Budget::new(FoldLimits {
        max_bytes: 600,
        ..FoldLimits::default()
    });
    assert_eq!(
        evaluator.body(body, vec![], &mut size).unwrap_err(),
        CannotFold::Limit(LimitExceeded::ValueSize)
    );
    assert!(size.remaining > 0, "size, not fuel, declined");
    let mut work = Budget::new(FoldLimits {
        work: 4000,
        ..FoldLimits::default()
    });
    assert_eq!(
        evaluator.body(body, vec![], &mut work).unwrap_err(),
        CannotFold::Limit(LimitExceeded::Work)
    );
    assert_eq!(
        work.remaining, 0,
        "bigint work is charged, not just one expression"
    );
    let value = evaluator
        .body(body, vec![], &mut Budget::new(FoldLimits::default()))
        .unwrap();
    let ConstantView::Natural(number) = value.as_constant(program.type_info()).view() else {
        panic!("a natural");
    };
    assert_eq!(number.to_biguint(), &n * &n);
}

fn calls_to(program: &Program, id: FnId, called: FnId) -> usize {
    let mut bodies = vec![program.function(id).body().unwrap()];
    let mut count = 0;
    while let Some(body) = bodies.pop() {
        for expr in program.expressions(body) {
            match program.expr(expr) {
                Expr::Call(target, _) if target == called => count += 1,
                Expr::Match(_, arms) => bodies.extend(program.arms(arms).iter().map(|a| a.body)),
                _ => {}
            }
        }
    }
    count
}

fn inline_program() -> Program {
    let (mut original, ty, _, _) = super::tests::types();
    let effect = original.declare("effect!", &[], ty);
    let zero = original.intern_number(ty, 0).unwrap();
    let helper = original.declare("helper", &[], ty);
    original.define(helper, |b, _| {
        b.call(effect, &[]);
        b.known(zero)
    });
    for at in 0..2 {
        let id = original.declare(&format!("caller_{at}"), &[], ty);
        original.define(id, |b, _| {
            let mut result = b.known(zero);
            for _ in 0..20 {
                result = b.call(helper, &[]);
            }
            result
        });
    }
    original
}

#[test]
fn charges_each_inline_budget() {
    let original = inline_program();
    let helper = named(&original, "helper");
    let effect = named(&original, "effect!");
    let ty = original.function(helper).result;
    let callers = [named(&original, "caller_0"), named(&original, "caller_1")];
    // The helper costs four entries: two expressions, a binding, and a
    // possible manufactured alias tail. No allocation is made on refusal.
    for (max_callee, per_function, total, expected) in [
        (3, 100, 100, [20, 20]),
        (4, 4, 100, [19, 19]),
        (4, 100, 8, [18, 20]),
        (4, 100, 0, [20, 20]),
    ] {
        let mut program = original.clone();
        normalize_with_limits(
            &mut program,
            InlineLimits {
                max_callee,
                per_function,
                total,
                max_depth: 8,
                small_callee: 0,
            },
        );
        for (&id, expected) in callers.iter().zip(expected) {
            assert_eq!(calls_to(&program, id, helper), expected);
            let mut trace = vec![];
            assert_eq!(
                run(&program, id, vec![], &mut trace),
                super::tests::nat(&program, ty, 0)
            );
            assert_eq!(trace, vec![effect; 20]);
        }
    }
}

#[test]
fn avoids_expanding_large_or_deep_helpers() {
    let (mut program, ty, _, _) = super::tests::types();
    let zero = program.intern_number(ty, 0).unwrap();
    let wide = program.declare("wide", &[], ty);
    program.define(wide, |b, _| {
        for _ in 0..1000 {
            b.known(zero);
        }
        b.known(zero)
    });
    let mut last = wide;
    for at in 0..100 {
        let id = program.declare(&format!("deep_{at}"), &[], ty);
        let called = last;
        program.define(id, |b, _| b.call(called, &[]));
        last = id;
    }
    normalize_with_limits(
        &mut program,
        InlineLimits {
            max_depth: 4,
            ..InlineLimits::default()
        },
    );
    let first = named(&program, "deep_0");
    assert_eq!(calls_to(&program, first, wide), 1);
    let Expr::Call(called, _) = program.expr(program.function(last).body().unwrap().tail) else {
        panic!("depth cap must retain a call")
    };
    assert_eq!(called, named(&program, "deep_94"));
    assert_eq!(
        run(&program, last, vec![], &mut vec![]),
        super::tests::nat(&program, ty, 0)
    );
}

/// `walker` calls itself, and `wide`, which calls `walker` back where
/// `back` says, from `sites` places: `wide` is far past what a copy may
/// cost.
fn walking(sites: usize, back: bool) -> Program {
    let (mut program, ty, _, _) = super::tests::types();
    let zero = program.intern_number(ty, 0).unwrap();
    let walker = program.declare("walker", &[], ty);
    let wide = program.declare("wide", &[], ty);
    program.define(wide, |b, _| {
        for _ in 0..1000 {
            b.known(zero);
        }
        if back {
            b.call(walker, &[])
        } else {
            b.known(zero)
        }
    });
    program.define(walker, |b, _| {
        b.call(walker, &[]);
        let mut result = b.known(zero);
        for _ in 0..sites {
            result = b.call(wide, &[]);
        }
        result
    });
    program
}

/// Called from one place, in a definition kept whole that it calls back,
/// `wide` is moved there whatever it costs: nothing is copied, and the two
/// are one definition calling itself.
#[test]
fn moves_a_definition_called_once_into_a_breaker_it_calls() {
    for (sites, back, left) in [(1, true, 0), (2, true, 2), (1, false, 1)] {
        let mut program = walking(sites, back);
        normalize_with_limits(&mut program, InlineLimits::default());
        let walker = named(&program, "walker");
        let wide = named(&program, "wide");
        assert_eq!(calls_to(&program, walker, wide), left, "{sites} {back}");
    }
}

#[test]
fn checks_constructor_size_before_concatenating() {
    let (mut program, ty, _, _) = super::tests::types();
    let record = program.declare_type("Pair");
    program.define_type(record, &[constructor("Pair", &[ty, ty])]);
    let ctor = program.ctor_at(record, 0);
    let value = program
        .intern_natural(ty, &(num_bigint::BigUint::from(1u8) << 200usize))
        .unwrap();
    let test = program.declare("pair", &[], record);
    program.define(test, |b, _| {
        let n = b.known(value);
        b.con(ctor, &[n, n])
    });
    fold_with_limits(
        &mut program,
        FoldLimits {
            max_bytes: 32,
            ..FoldLimits::default()
        },
    );
    assert!(matches!(
        program.expr(program.function(test).body().unwrap().tail),
        Expr::Con(..)
    ));
}

#[test]
fn zero_fold_budget_preserves_program() {
    let mut program = library();
    let original = program.clone();
    fold_with_limits(
        &mut program,
        FoldLimits {
            work: 0,
            ..FoldLimits::default()
        },
    );
    assert_eq!(program, original);
}

#[derive(Clone, Copy)]
enum RecursivePosition {
    Tail,
    ConstructorField,
}

fn counting(position: RecursivePosition) -> (Program, FnId, TypeId) {
    let (mut program, ty, _, _) = super::tests::types();
    let succ = program.ctor_at(ty, 1);
    let count = program.declare("count", &[ty], ty);
    program.define(count, |b, args| {
        b.match_(args[0], ty, |b, _, fields| {
            if let [rest] = fields {
                let counted = b.call(count, &[*rest]);
                match position {
                    RecursivePosition::Tail => counted,
                    RecursivePosition::ConstructorField => b.con(succ, &[counted]),
                }
            } else {
                args[0]
            }
        })
    });
    (program, count, ty)
}

#[test]
fn evaluates_loops_beyond_depth_limit() {
    let (program, count, ty) = counting(RecursivePosition::Tail);
    let value = OwnedConstant::number(program.type_info(), ty, &num_bigint::BigUint::from(1000u32));
    let recognised = arithmetic::recognise(&program);
    let mut budget = Budget::new(FoldLimits {
        max_depth: 16,
        ..FoldLimits::default()
    });
    let result = Evaluator {
        program: &program,
        recognised: &recognised,
    }
    .body(
        program.function(count).body().unwrap(),
        vec![Ok(value)],
        &mut budget,
    )
    .unwrap();
    let zero_value =
        OwnedConstant::number(program.type_info(), ty, &num_bigint::BigUint::default());
    assert_eq!(result.encoded(), zero_value.encoded());
}

#[test]
fn rejects_deep_evaluation_without_spending_all_fuel() {
    let (program, count, ty) = counting(RecursivePosition::ConstructorField);
    let value = OwnedConstant::number(
        program.type_info(),
        ty,
        &num_bigint::BigUint::from(1_000_000u32),
    );
    let recognised = arithmetic::recognise(&program);
    let mut budget = Budget::new(FoldLimits {
        max_depth: 16,
        ..FoldLimits::default()
    });
    assert_eq!(
        Evaluator {
            program: &program,
            recognised: &recognised
        }
        .body(
            program.function(count).body().unwrap(),
            vec![Ok(value)],
            &mut budget
        )
        .unwrap_err(),
        CannotFold::Limit(LimitExceeded::Depth)
    );
    assert!(budget.remaining > 0);
}

/// A definition taking two numbers down together until one is zero is
/// what its base cases answer for the two differences, and calls itself no
/// more; a caller may then take it in whole.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two definitions of the shape, rewritten and compared on every small pair"
)]
fn reduces_parallel_descent_to_differences() {
    let library = super::fixture::Library::new();
    let (nat, zero, succ, bool_) = (library.nat, library.zero, library.succ, library.bool_);
    let (false_, true_) = (library.false_, library.true_);
    let mut p = library.program;
    // at_most(a, b): whether a <= b, by taking both down.
    let at_most = p.declare("at_most", &[nat, nat], bool_);
    p.define(at_most, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(true_, &[])
            } else {
                let x = fields[0];
                b.match_(args[1], nat, |b, ctor, fields| {
                    if ctor == zero {
                        b.con(false_, &[])
                    } else {
                        b.call(at_most, &[x, fields[0]])
                    }
                })
            }
        })
    });
    // gap(a, b): b - a where a <= b, and a - b past it, plus one.
    let gap = p.declare("gap", &[nat, nat], nat);
    p.define(gap, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                args[1]
            } else {
                let x = fields[0];
                b.match_(args[1], nat, |b, ctor, fields| {
                    if ctor == zero {
                        b.con(succ, &[x])
                    } else {
                        b.call(gap, &[x, fields[0]])
                    }
                })
            }
        })
    });
    super::fixture::enter(&mut p, &[at_most, gap]);
    validate(&p).unwrap();
    let original = p.clone();
    super::descent::descend(&mut p);
    validate(&p).unwrap();
    for id in [at_most, gap] {
        assert!(!callees(&p, id).contains(&id), "no longer calls itself");
        for a in 0..5 {
            for c in 0..5 {
                let args = vec![super::tests::nat(&p, nat, a), super::tests::nat(&p, nat, c)];
                let expected = run(&original, id, args.clone(), &mut vec![]);
                assert_eq!(run(&p, id, args, &mut vec![]), expected, "({a} {c})");
            }
        }
    }
}

/// A match on a value written as a constructor takes that constructor's
/// arm, and one whose arms bind nothing and say the same is that arm.
#[test]
fn simplifies_known_and_identical_match_arms() {
    let library = super::fixture::Library::new();
    let (nat, zero, succ) = (library.nat, library.zero, library.succ);
    let (bool_, add) = (library.bool_, library.add);
    let mut p = library.program;
    let matched = p.declare("decided", &[nat, bool_], nat);
    p.define(matched, |b, args| {
        let one = b.con(zero, &[]);
        let one = b.con(succ, &[one]);
        // Known to be a step: its arm, with the field that built it.
        let known = b.match_(one, nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(zero, &[])
            } else {
                b.call(add, &[fields[0], args[0]])
            }
        });
        // Either way the same.
        b.match_(args[1], bool_, |b, _, _| b.call(add, &[known, known]))
    });
    super::fixture::enter(&mut p, &[matched]);
    validate(&p).unwrap();
    let original = p.clone();
    super::structural(&mut p);
    validate(&p).unwrap();
    let body = p.function(matched).body().unwrap();
    let mut exprs: Vec<_> = p.bindings(body.bindings).to_vec();
    exprs.push(body.tail);
    assert!(
        exprs
            .iter()
            .all(|&expr| !matches!(p.expr(expr), Expr::Match(..))),
        "{}",
        p.render()
    );
    for n in 0..3 {
        for flag in [0, 1] {
            let flag = Value(p.ctor_at(bool_, flag), vec![]);
            let args = vec![super::tests::nat(&p, nat, n), flag];
            let expected = run(&original, matched, args.clone(), &mut vec![]);
            assert_eq!(run(&p, matched, args, &mut vec![]), expected);
        }
    }
}

#[derive(Clone, Copy)]
enum Observation {
    ExternalCall,
    None,
}

fn counted(observation: Observation) -> (Program, FnId) {
    let mut p = library();
    let add = named(&p, "add");
    let nat = p.params(add)[0];
    let (zero, succ) = (p.ctor_at(nat, 0), p.ctor_at(nat, 1));
    let observe = p.declare("observe!", &[nat], nat);
    let count = p.declare("count", &[nat, nat, nat], nat);
    p.define(count, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                return args[2];
            }
            if matches!(observation, Observation::ExternalCall) {
                b.call(observe, &[args[0]]);
            }
            let zero_value = b.con(zero, &[]);
            let one = b.con(succ, &[zero_value]);
            let next = b.call(add, &[args[0], one]);
            let total = b.call(add, &[args[2], fields[0]]);
            b.call(count, &[next, fields[0], total])
        })
    });
    let entry = p.declare("entry", &[nat], nat);
    p.define(entry, |b, args| {
        let zero_value = b.con(zero, &[]);
        b.call(count, &[zero_value, args[0], zero_value])
    });
    p.set_entry(entry);
    (p, count)
}

/// A routine is an effect only where its name ends in `!`.
#[test]
fn drops_unread_call_of_pure_routine() {
    for (name, calls) in [("ask", 0), ("ask!", 1)] {
        let mut p = library();
        let nat = p.params(named(&p, "add"))[0];
        let ask = p.declare(name, &[nat], nat);
        let entry = p.declare("entry", &[nat], nat);
        p.define(entry, |b, args| {
            b.call(ask, &[args[0]]);
            args[0]
        });
        p.set_entry(entry);
        super::cleanup::cleanup(&mut p);
        validate(&p).unwrap();
        assert_eq!(calls_to(&p, entry, ask), calls, "{}", p.render());
    }
}

/// The arguments `id` hands itself in `program`.
fn recursive_arguments(program: &Program, id: FnId) -> Vec<Vec<super::Atom>> {
    let body = program.function(id).body().unwrap();
    super::walk::within(program, body)
        .filter_map(|expr| match program.expr(expr) {
            Expr::Call(callee, args) if callee == id => Some(program.atoms(args).to_vec()),
            _ => None,
        })
        .collect()
}

#[test]
fn forwards_unchanged_recursive_arguments() {
    let (original, count) = counted(Observation::None);
    let mut p = original.clone();
    super::unread::unread(&mut p);
    super::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    let arguments = recursive_arguments(&p, count);
    assert_eq!(arguments.len(), 1, "{}", p.render());
    assert_eq!(
        arguments[0][0],
        super::Atom(super::Local::at(0)),
        "{}",
        p.render()
    );
    // Only the total is added to: the count is never evaluated.
    assert_eq!(calls_to(&p, count, named(&p, "add")), 1, "{}", p.render());
    let nat = original.params(count)[0];
    for n in 0..5 {
        let args = vec![super::tests::nat(&original, nat, n)];
        assert_eq!(
            run(&p, p.entry(), args.clone(), &mut vec![]),
            run(&original, original.entry(), args, &mut vec![]),
        );
    }
}

#[test]
fn evaluates_arguments_used_by_effects() {
    let (original, count) = counted(Observation::ExternalCall);
    let mut p = original.clone();
    super::unread::unread(&mut p);
    super::cleanup::cleanup(&mut p);
    validate(&p).unwrap();
    assert_eq!(calls_to(&p, count, named(&p, "add")), 2, "{}", p.render());
    let nat = original.params(count)[0];
    let args = vec![super::tests::nat(&original, nat, 3)];
    let (mut before, mut after) = (vec![], vec![]);
    assert_eq!(
        run(&p, p.entry(), args.clone(), &mut after),
        run(&original, original.entry(), args, &mut before),
    );
    assert_eq!(after, before);
}

fn one_less(step_subtraction: u64) -> (Program, FnId) {
    let mut p = library();
    let sub = named(&p, "sub");
    let nat = p.params(sub)[0];
    let zero = p.ctor_at(nat, 0);
    let one = p.intern_number(nat, 1).unwrap();
    let step_subtraction = p.intern_number(nat, step_subtraction).unwrap();
    let less = p.declare("less", &[nat], nat);
    p.define(less, |b, args| {
        b.match_(args[0], nat, |b, ctor, _| {
            if ctor == zero {
                let one = b.known(one);
                return b.call(sub, &[args[0], one]);
            }
            let by = b.known(step_subtraction);
            b.call(sub, &[args[0], by])
        })
    });
    p.set_entry(less);
    (p, less)
}

#[test]
fn cancels_successor_and_predecessor() {
    for step_subtraction in [1, 2] {
        let (original, less) = one_less(step_subtraction);
        let mut p = original.clone();
        super::normalize::identities(&mut p);
        validate(&p).unwrap();
        // One less than a step is what it took, and than zero is zero:
        // only two less than a step is still evaluated.
        assert_eq!(
            calls_to(&p, less, named(&p, "sub")),
            usize::from(step_subtraction == 2),
            "{}",
            p.render()
        );
        let nat = original.params(less)[0];
        for n in 0..5 {
            let args = vec![super::tests::nat(&original, nat, n)];
            assert_eq!(
                run(&p, less, args.clone(), &mut vec![]),
                run(&original, less, args, &mut vec![]),
            );
        }
    }
}

fn expressions(program: &Program, id: FnId) -> Vec<Expr> {
    let mut pending = vec![program.function(id).body().unwrap()];
    let mut found = vec![];
    while let Some(body) = pending.pop() {
        for id in program.expressions(body) {
            let expr = program.expr(id);
            if let Expr::Match(_, arms) = expr {
                pending.extend(program.arms(arms).iter().map(|a| a.body));
            }
            found.push(expr);
        }
    }
    found
}

/// Every function a body calls, anywhere in it.
fn callees(program: &Program, id: FnId) -> Vec<FnId> {
    let mut found = vec![];
    let body = program.function(id).body().unwrap();
    let mut exprs: Vec<_> = program.bindings(body.bindings).to_vec();
    exprs.push(body.tail);
    while let Some(expr) = exprs.pop() {
        match program.expr(expr) {
            Expr::Call(called, _) => found.push(called),
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    exprs.extend_from_slice(program.bindings(arm.body.bindings));
                    exprs.push(arm.body.tail);
                }
            }
            _ => {}
        }
    }
    found
}

#[test]
fn redirects_each_constant_to_its_own_simplified_copy() {
    let library = super::fixture::Library::new();
    let (nat, zero, succ) = (library.nat, library.zero, library.succ);
    let mut p = library.program;
    let choose = p.declare("choose", &[nat, nat], nat);
    p.define(choose, |b, args| {
        b.match_(args[0], nat, |b, ctor, _| {
            if ctor == zero {
                args[1]
            } else {
                b.con(succ, &[args[1]])
            }
        })
    });
    let callers = [
        p.declare("first", &[nat], nat),
        p.declare("second", &[nat], nat),
    ];
    for (number, caller) in [0, 1].into_iter().zip(callers) {
        let flag = p.intern_number(nat, number).unwrap();
        p.define(caller, |b, args| {
            let flag = b.known(flag);
            b.call(choose, &[flag, args[0]])
        });
    }
    super::fixture::enter(&mut p, &callers);
    validate(&p).unwrap();
    super::specialize::specialize(&mut p);
    validate(&p).unwrap();
    for (caller, expected) in callers.into_iter().zip([3, 4]) {
        let Expr::Call(copy, _) = p.expr(p.function(caller).body().unwrap().tail) else {
            panic!("{}", p.render());
        };
        assert_ne!(copy, choose);
        let input = super::tests::nat(&p, nat, 3);
        assert_eq!(
            run(&p, caller, vec![input], &mut vec![]),
            super::tests::nat(&p, nat, expected)
        );
    }
}

#[test]
fn specializes_the_flag_but_keeps_the_changing_counter() {
    let library = super::fixture::Library::new();
    let (nat, zero, succ) = (library.nat, library.zero, library.succ);
    let mut p = library.program;
    let walk = p.declare("walk", &[nat, nat], nat);
    p.define(walk, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                b.match_(args[0], nat, |b, flag, _| {
                    if flag == zero {
                        args[1]
                    } else {
                        b.con(succ, &[args[1]])
                    }
                })
            } else {
                let rest = b.call(walk, &[args[0], fields[0]]);
                b.con(succ, &[rest])
            }
        })
    });
    let count = p.intern_number(nat, 3).unwrap();
    let callers = ["first", "second"].map(|name| p.declare(name, &[], nat));
    for (number, caller) in [0, 1].into_iter().zip(callers) {
        let flag = p.intern_number(nat, number).unwrap();
        p.define(caller, |b, _| {
            let args = [b.known(flag), b.known(count)];
            b.call(walk, &args)
        });
    }
    super::fixture::enter(&mut p, &callers);
    super::specialize::specialize(&mut p);
    validate(&p).unwrap();
    for (caller, expected) in callers.into_iter().zip([3, 4]) {
        let copy = callees(&p, caller)[0];
        assert_ne!(copy, walk);
        assert_eq!(callees(&p, copy), [copy]);
        let result = run(&p, caller, vec![], &mut vec![]);
        assert_eq!(result, super::tests::nat(&p, nat, expected));
    }
}

#[test]
fn keeps_constructions_with_two_live_readers() {
    let library = super::fixture::Library::new();
    let (nat, succ, add) = (library.nat, library.succ, library.add);
    let mut p = library.program;
    let read = p.declare("read", &[nat], nat);
    p.define(read, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == succ {
                b.con(succ, &[fields[0]])
            } else {
                args[0]
            }
        })
    });
    let observe = p.declare("observe", &[nat], nat);
    let caller = p.declare("caller", &[nat], nat);
    p.define(caller, |b, args| {
        let built = b.con(succ, args);
        let first = b.call(read, &[built]);
        let second = b.call(read, &[built]);
        let sum = b.call(add, &[first, second]);
        let field = b.call(observe, &[sum]);
        let single = b.con(succ, &[field]);
        b.call(read, &[single])
    });
    super::fixture::enter(&mut p, &[caller, caller]);
    super::unbuilt::constructions(&mut p);
    validate(&p).unwrap();
    // Only the last call can take the field directly.
    assert_eq!(calls_to(&p, caller, read), 2);
    let mut trace = vec![];
    let input = super::tests::nat(&p, nat, 3);
    let result = run(&p, caller, vec![input], &mut trace);
    assert_eq!(trace, [observe]);
    assert_eq!(result, super::tests::nat(&p, nat, 1));
}

#[test]
fn specializes_both_constructor_shapes_in_one_round() {
    let library = super::fixture::Library::new();
    let (nat, succ) = (library.nat, library.succ);
    let mut p = library.program;
    let choice = p.declare_type("Choice");
    p.define_type(
        choice,
        &[constructor("Left", &[nat]), constructor("Right", &[nat])],
    );
    let left = p.ctor_at(choice, 0);
    let right = p.ctor_at(choice, 1);
    let read = p.declare("read", &[choice], nat);
    p.define(read, |b, args| {
        b.match_(args[0], choice, |b, ctor, fields| {
            if ctor == left {
                fields[0]
            } else {
                b.con(succ, &[fields[0]])
            }
        })
    });
    let callers = ["first", "second"].map(|name| p.declare(name, &[nat], nat));
    for (caller, ctor) in callers.into_iter().zip([left, right]) {
        p.define(caller, |b, args| {
            let built = b.con(ctor, args);
            b.call(read, &[built])
        });
    }
    // Each caller is reached twice, so it is eligible for specialization.
    super::fixture::enter(&mut p, &[callers[0], callers[1], callers[0], callers[1]]);
    validate(&p).unwrap();
    super::unbuilt::constructions(&mut p);
    validate(&p).unwrap();
    for (caller, expected) in callers.into_iter().zip([3, 4]) {
        assert_eq!(calls_to(&p, caller, read), 0);
        let input = super::tests::nat(&p, nat, 3);
        assert_eq!(
            run(&p, caller, vec![input], &mut vec![]),
            super::tests::nat(&p, nat, expected)
        );
    }
}

/// `walk(n, (i, s))` stepping `(i + 1, i)` down `n`, and `pass(n, p)`,
/// which carries its pair round without reading it.
fn pair_walks() -> (Program, TypeId, [FnId; 2]) {
    let library = super::fixture::Library::new();
    let (nat, succ) = (library.nat, library.succ);
    let mut p = library.program;
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("Pair", &[nat, nat])]);
    let built = p.ctor_at(pair, 0);
    let walk = p.declare("walk", &[nat, pair], nat);
    p.define(walk, |b, args| {
        let (count, state) = (args[0], args[1]);
        b.match_(count, nat, |b, ctor, fields| {
            b.match_(state, pair, |b, _, pair_fields| {
                if ctor == succ {
                    let next = b.con(succ, &[pair_fields[0]]);
                    let state = b.con(built, &[next, pair_fields[0]]);
                    b.call(walk, &[fields[0], state])
                } else {
                    pair_fields[1]
                }
            })
        })
    });
    let pass = p.declare("pass", &[nat, pair], pair);
    p.define(pass, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == succ {
                b.call(pass, &[fields[0], args[1]])
            } else {
                args[1]
            }
        })
    });
    (p, pair, [walk, pass])
}

#[test]
fn passes_a_recursion_the_fields_of_its_pair() {
    let (mut p, _, [walk, pass]) = pair_walks();
    let nat = p.params(walk)[0];
    super::fixture::enter(&mut p, &[walk, pass]);
    validate(&p).unwrap();
    super::unpack::products(&mut p);
    validate(&p).unwrap();
    let walk = named(&p, "walk");
    assert_eq!(p.params(walk).len(), 3, "{}", p.render());
    assert_eq!(calls_to(&p, walk, walk), 1);
    let [three, zero] = [3, 0].map(|n| super::tests::nat(&p, nat, n));
    assert_eq!(
        run(&p, walk, vec![three, zero.clone(), zero], &mut vec![]),
        super::tests::nat(&p, nat, 2)
    );
}

#[test]
fn keeps_a_pair_a_recursion_only_passes_on() {
    let (mut p, _, [walk, pass]) = pair_walks();
    super::fixture::enter(&mut p, &[walk, pass]);
    super::unpack::products(&mut p);
    assert_eq!(p.params(named(&p, "pass")).len(), 2, "{}", p.render());
}

/// A loop takes in a helper only it calls, whatever the helper costs.
#[test]
fn moves_a_lone_helper_into_its_loop() {
    let (mut p, ty, _, list) = super::tests::types();
    let effect = p.declare("effect!", &[], ty);
    let helper = p.declare("helper", &[ty], ty);
    let caller = p.declare("caller", &[ty], list);
    p.define(helper, |b, _| {
        b.call(effect, &[]);
        b.call(effect, &[])
    });
    p.define(caller, |b, args| {
        b.call(helper, &[args[0]]);
        b.call(caller, &[args[0]])
    });
    let limits = InlineLimits {
        max_callee: 1,
        small_callee: 0,
        ..InlineLimits::default()
    };
    let recognised = p.recognised();
    let mut policy = super::inline::Inlining::for_loops(&p, limits, &recognised).unwrap();
    assert_eq!(policy.loops(&p, &recognised), [caller]);
    policy.begin_function();
    assert!(policy.callee(&p, helper, 0).is_some());
}

#[test]
fn allows_extra_fields_to_offset_a_call() {
    let (mut p, ty, _, _) = super::tests::types();
    let wide = p.declare_type("Triple");
    p.define_type(wide, &[constructor("Triple", &[ty, ty, ty])]);
    let effect = p.declare("effect!", &[], ty);
    for arg in [wide, ty] {
        let helper = p.declare("helper", &[wide, arg], ty);
        p.define(helper, |b, _| {
            b.call(effect, &[]);
            b.call(effect, &[])
        });
        let mut policy = super::inline::Inlining::new(
            &p,
            InlineLimits {
                per_function: 1,
                small_callee: 1,
                ..InlineLimits::default()
            },
        )
        .unwrap();
        policy.begin_function();
        assert_eq!(policy.callee(&p, helper, 0).is_some(), arg == wide);
    }
}

#[test]
fn inlines_only_the_arm_decided_by_a_callers_range() {
    check_guarded_calls(false, 1);
    check_guarded_calls(true, 0);
}

fn check_guarded_calls(both_small: bool, remaining: usize) {
    let lib = super::fixture::Library::new();
    let nat = lib.nat;
    let mut p = lib.program;
    let eight = p.intern_number(nat, 8).unwrap();
    let choose = p.declare("choose", &[nat], nat);
    p.define(choose, |b, args| {
        let limit = b.known(eight);
        let test = b.call(lib.less_than, &[args[0], limit]);
        b.match_(test, lib.bool_, |b, ctor, _| {
            if ctor == lib.true_ {
                b.call(lib.add, &[limit, args[0]])
            } else {
                b.call(lib.sub, &[args[0], limit])
            }
        })
    });
    let entry = p.declare("both", &[nat], nat);
    p.define(entry, |b, args| {
        let modulus = b.known(eight);
        let residue = b.call(lib.modulo, &[args[0], modulus]);
        let small = b.call(choose, &[residue]);
        let other = if both_small {
            b.call(choose, &[residue])
        } else {
            b.call(choose, args)
        };
        b.call(lib.add, &[small, other])
    });
    p.set_entry(entry);
    let original = p.clone();
    super::inline::bounded(&mut p, &super::Assumed::default());
    validate(&p).unwrap();
    assert_eq!(calls_to(&p, entry, choose), remaining, "{}", p.render());
    for n in [0, 7, 8, 9, 16] {
        let args = vec![super::tests::nat(&p, nat, n)];
        assert_eq!(
            run(&p, entry, args.clone(), &mut vec![]),
            run(&original, entry, args, &mut vec![])
        );
    }
}

#[test]
fn leaves_recursive_guards_for_loop_lowering() {
    let lib = super::fixture::Library::new();
    let nat = lib.nat;
    let mut p = lib.program;
    let ten = p.intern_number(nat, 10).unwrap();
    let digits = p.declare("digits", &[nat], nat);
    p.define(digits, |b, args| {
        let limit = b.known(ten);
        let test = b.call(lib.less_than, &[args[0], limit]);
        b.match_(test, lib.bool_, |b, ctor, _| {
            if ctor == lib.true_ {
                args[0]
            } else {
                let next = b.call(lib.div, &[args[0], limit]);
                b.call(digits, &[next])
            }
        })
    });
    let entry = p.declare("both", &[nat], nat);
    p.define(entry, |b, args| {
        let modulus = b.known(ten);
        let residue = b.call(lib.modulo, &[args[0], modulus]);
        let small = b.call(digits, &[residue]);
        let any = b.call(digits, args);
        b.call(lib.add, &[small, any])
    });
    p.set_entry(entry);
    validate(&p).unwrap();
    super::inline::bounded(&mut p, &super::Assumed::default());
    assert_eq!(calls_to(&p, entry, digits), 2);
}

#[test]
fn moves_a_single_use_helper_into_a_loop_within_budget() {
    for (uses, budget, moves) in [(1, 100, true), (2, 100, false), (1, 2, false)] {
        let (mut p, ty, _, _) = super::tests::types();
        let effect = p.declare("effect!", &[], ty);
        let helper = p.declare("helper", &[ty], ty);
        let caller = p.declare("caller", &[ty], ty);
        p.define(helper, |b, _| {
            b.call(effect, &[]);
            b.call(effect, &[])
        });
        p.define(caller, |b, args| {
            for _ in 0..uses {
                b.call(helper, &[args[0]]);
            }
            b.call(caller, &[args[0]])
        });
        let mut policy = super::inline::Inlining::new(
            &p,
            InlineLimits {
                max_callee: 1,
                per_function: budget,
                small_callee: 0,
                ..InlineLimits::default()
            },
        )
        .unwrap();
        policy.begin_function();
        assert_eq!(policy.callee(&p, helper, 0).is_some(), moves);
        assert!(policy.callee(&p, helper, 0).is_none());
    }
}

/// Callers of `helper`, two effects that a copy may cost: `walk` and
/// `long`, loops that enter no other, where `long` also calls `wide`, far
/// past what a copy may cost; `around`, a loop that enters the loop `deep`;
/// `through`, a loop that calls `entering`, a helper that enters `deep`;
/// `tree`, a recursion that waits for its own answer; and `plain`, which
/// calls nothing else. `entry` calls each, and `wide` and `entering`, so
/// that neither is a helper with one caller.
#[expect(
    clippy::too_many_lines,
    reason = "each caller and what it calls, built in full"
)]
fn helper_callers() -> Program {
    let (mut p, ty, _, _) = super::tests::types();
    let effect = p.declare("effect!", &[], ty);
    let helper = p.declare("helper", &[ty], ty);
    p.define(helper, |b, _| {
        b.call(effect, &[]);
        b.call(effect, &[])
    });
    let wide = p.declare("wide", &[ty], ty);
    p.define(wide, |b, _| {
        for _ in 0..1000 {
            b.call(effect, &[]);
        }
        b.call(effect, &[])
    });
    let deep = p.declare("deep", &[ty], ty);
    p.define(deep, |b, args| {
        b.match_(args[0], ty, |b, _, fields| match fields {
            [] => b.call(effect, &[]),
            fields => b.call(deep, fields),
        })
    });
    let entering = p.declare("entering", &[ty], ty);
    p.define(entering, |b, args| b.call(deep, args));
    let stepping = |p: &mut Program, name: &str, tail: bool, others: &[FnId]| {
        let id = p.declare(name, &[ty], ty);
        p.define(id, |b, args| {
            b.match_(args[0], ty, |b, _, fields| match fields {
                [] => args[0],
                fields => {
                    b.call(helper, fields);
                    for &other in others {
                        b.call(other, fields);
                    }
                    if tail {
                        b.call(helper, fields);
                        b.call(id, fields)
                    } else {
                        let rest = b.call(id, fields);
                        b.call(helper, &[rest])
                    }
                }
            })
        });
        id
    };
    stepping(&mut p, "walk", true, &[]);
    stepping(&mut p, "tree", false, &[]);
    stepping(&mut p, "long", true, &[wide]);
    stepping(&mut p, "around", true, &[deep]);
    stepping(&mut p, "through", true, &[entering]);
    let plain = p.declare("plain", &[ty], ty);
    p.define(plain, |b, args| {
        b.call(helper, args);
        b.call(helper, args)
    });
    let entry = p.declare("entry", &[ty], ty);
    let callers =
        ["walk", "tree", "long", "around", "through", "plain"].map(|name| named(&p, name));
    p.define(entry, |b, args| {
        for caller in callers {
            b.call(caller, args);
        }
        b.call(wide, args);
        b.call(entering, args)
    });
    p.set_entry(entry);
    p
}

/// Once the program is simplified, a loop that enters no other takes a
/// copy of each small helper it calls, at every call; what costs more than
/// a copy may, and what enters a loop itself, stay calls there.
#[test]
fn copies_small_helpers_into_a_loop_that_calls_them() {
    let original = helper_callers();
    let mut p = original.clone();
    super::normalize::inline_loops(&mut p);
    validate(&p).unwrap();
    let [helper, wide, entering, effect] =
        ["helper", "wide", "entering", "effect!"].map(|name| named(&p, name));
    let [walk, long, through] = ["walk", "long", "through"].map(|name| named(&p, name));
    assert_eq!(calls_to(&p, walk, helper), 0, "{}", p.render());
    assert_eq!(calls_to(&p, long, helper), 0, "{}", p.render());
    assert_eq!(calls_to(&p, long, wide), 1);
    assert_eq!(calls_to(&p, through, helper), 0, "{}", p.render());
    assert_eq!(calls_to(&p, through, entering), 1);
    let ty = p.params(walk)[0];
    let three = super::tests::nat(&p, ty, 3);
    let (mut before, mut after) = (vec![], vec![]);
    assert_eq!(
        run(&p, walk, vec![three.clone()], &mut after),
        run(&original, walk, vec![three], &mut before)
    );
    assert_eq!(after, vec![effect; 12]);
    assert_eq!(after, before);
}

/// A recursion that waits for its own answer makes a call each step
/// whatever is copied into it, a definition that calls nothing but helpers
/// runs them once, and a loop around another spends its rounds in that
/// one: none is a loop a helper's call is most of, and each keeps its
/// calls.
#[test]
fn leaves_helpers_called_outside_an_innermost_loop() {
    let mut p = helper_callers();
    super::normalize::inline_loops(&mut p);
    let helper = named(&p, "helper");
    for caller in ["tree", "plain", "around"] {
        assert_eq!(calls_to(&p, named(&p, caller), helper), 2, "{caller}");
    }
}

#[test]
fn unfold_a_known_tree_only_while_the_whole_walk_fits() {
    // Two calls can read the very same field. Both execute even if a
    // later pass can share their results.
    for (depth, right_field, remaining) in [(2, 1, 0), (3, 1, 1), (2, 0, 0), (3, 0, 1)] {
        let mut p = library();
        let nat = p.function(named(&p, "add")).result;
        let tree = p.declare_type("Tree");
        p.define_type(
            tree,
            &[
                constructor("Tip", &[nat]),
                constructor("Pair", &[tree, tree]),
            ],
        );
        let tip = p.ctor_at(tree, 0);
        let pair = p.ctor_at(tree, 1);
        let add = named(&p, "add");
        let sum = p.declare("sum", &[tree], nat);
        p.define(sum, |b, args| {
            b.match_(args[0], tree, |b, ctor, fields| {
                if ctor == tip {
                    return fields[0];
                }
                let left = b.call(sum, &[fields[0]]);
                let right = b.call(sum, &[fields[right_field]]);
                b.call(add, &[left, right])
            })
        });
        let main = p.declare("main", &[nat], nat);
        p.define(main, |b, args| {
            let mut node = b.con(tip, args);
            for _ in 0..depth {
                node = b.con(pair, &[node, node]);
            }
            b.call(sum, &[node])
        });
        p.set_entry(main);
        normalize_with_limits(&mut p, InlineLimits::default());
        validate(&p).unwrap();
        assert_eq!(calls_to(&p, main, sum), remaining);
        let n = |i| crate::tests::nat(&p, nat, i);
        assert_eq!(run(&p, main, vec![n(3)], &mut vec![]), n(3 << depth));
    }
}

fn repeat_steps(p: &mut Program, nat: TypeId, effects: [FnId; 2], stalled: bool) -> FnId {
    let [before, after] = effects;
    let steps = p.declare_type("Steps");
    p.define_type(
        steps,
        &[
            constructor("Stop", &[]),
            constructor("Next", &[steps]),
            constructor("Skip", &[steps]),
        ],
    );
    let repeat = p.declare("repeat!", &[steps, nat], nat);
    p.define(repeat, |b, args| {
        b.match_(args[0], steps, |b, _, fields| {
            let Some(&rest) = fields.first() else {
                return args[1];
            };
            b.call(before, &[]);
            let next = if stalled { args[0] } else { rest };
            let result = b.call(repeat, &[next, args[1]]);
            b.call(after, &[]);
            result
        })
    });
    repeat
}

#[test]
fn unfold_in_order_and_leave_a_stalled_call_alone() {
    let default = InlineLimits::default();
    let shallow = InlineLimits {
        max_depth: 1,
        ..default
    };
    for (count, stalled, limits, remaining) in [
        (8, false, default, 0),
        (9, false, default, 1),
        (1, true, default, 1),
        (2, false, shallow, 1),
    ] {
        check_unfolding(count, stalled, limits, remaining);
    }
}

fn check_unfolding(count: usize, stalled: bool, limits: InlineLimits, remaining: usize) {
    let mut p = library();
    let nat = p.function(named(&p, "add")).result;
    let before = p.declare("before!", &[], nat);
    let after = p.declare("after!", &[], nat);
    let repeat = repeat_steps(&mut p, nat, [before, after], stalled);
    let steps = p.params(repeat)[0];
    let stop = p.ctor_at(steps, 0);
    let next = p.ctor_at(steps, 1);
    let main = p.declare("main", &[nat], nat);
    p.define(main, |b, args| {
        let mut times = b.con(stop, &[]);
        for _ in 0..count {
            times = b.con(next, &[times]);
        }
        b.call(repeat, &[times, args[0]])
    });
    p.set_entry(main);
    normalize_with_limits(&mut p, limits);
    validate(&p).unwrap();
    assert_eq!(calls_to(&p, main, repeat), remaining);
    if remaining != 0 {
        assert_eq!(calls_to(&p, main, before), 0);
    }
    if !stalled {
        let x = crate::tests::nat(&p, nat, 7);
        let mut trace = Vec::new();
        assert_eq!(run(&p, main, vec![x.clone()], &mut trace), x);
        let expected: Vec<_> = [before, after]
            .into_iter()
            .flat_map(|id| (0..count).map(move |_| id))
            .collect();
        assert_eq!(trace, expected);
    }
}

#[test]
fn unfold_a_constant_tree_with_a_dynamic_argument() {
    let mut p = library();
    let nat = p.function(named(&p, "add")).result;
    let before = p.declare("before!", &[], nat);
    let after = p.declare("after!", &[], nat);
    let repeat = repeat_steps(&mut p, nat, [before, after], false);
    let steps = p.params(repeat)[0];
    let stop = Value(p.ctor_at(steps, 0), vec![]);
    let next = Value(p.ctor_at(steps, 1), vec![stop]);
    let times = Value(p.ctor_at(steps, 2), vec![next]);
    let main = p.declare("main", &[nat], nat);
    p.define(main, |b, args| {
        let value = b.value(steps, &times).unwrap();
        let known = b.known(value);
        b.call(repeat, &[known, args[0]])
    });
    p.set_entry(main);
    normalize_with_limits(&mut p, InlineLimits::default());
    validate(&p).unwrap();
    assert_eq!(calls_to(&p, main, repeat), 0);
    let x = crate::tests::nat(&p, nat, 7);
    let mut trace = Vec::new();
    assert_eq!(run(&p, main, vec![x.clone()], &mut trace), x);
    assert_eq!(trace, [before, before, after, after]);
}

fn guarded_walk(lib: &mut crate::fixture::Library, decision: TypeId) -> (FnId, FnId) {
    let p = &mut lib.program;
    let steps = p.declare_type("Steps");
    p.define_type(
        steps,
        &[
            constructor("Stop", &[]),
            constructor("Guard", &[decision, steps]),
            constructor("Next", &[steps]),
        ],
    );
    let finish = p.ctor_at(decision, 0);
    let visit = p.declare("visit!", &[], lib.nat);
    let walk = p.declare("walk!", &[steps, lib.nat], lib.nat);
    p.define(walk, |b, args| {
        b.match_(args[0], steps, |b, _, fields| match fields {
            [] => args[1],
            [rest] => b.call(walk, &[*rest, args[1]]),
            [stop, rest] => {
                b.call(visit, &[]);
                b.match_(*stop, decision, |b, ctor, payload| {
                    if let [value] = payload {
                        *value
                    } else if ctor == finish {
                        args[1]
                    } else {
                        b.call(walk, &[*rest, args[1]])
                    }
                })
            }
            _ => unreachable!(),
        })
    });
    (walk, visit)
}

/// A known decision can stop the walk even if its payload is dynamic.
#[test]
fn unfolds_only_when_the_known_arm_skips_the_unknown_tail() {
    let mut lib = crate::fixture::Library::new();
    let decision = lib.program.declare_type("Decision");
    lib.program.define_type(
        decision,
        &[
            constructor("Finish", &[]),
            constructor("Continue", &[]),
            constructor("Give", &[lib.nat]),
        ],
    );
    let (walk, visit) = guarded_walk(&mut lib, decision);
    let [finish, go, give] = [0, 1, 2].map(|i| lib.program.ctor_at(decision, i));
    for flag in [Some(finish), Some(go), Some(give), None] {
        let mut p = lib.program.clone();
        let steps = p.params(walk)[0];
        let params = [steps, lib.nat, decision, lib.nat];
        let main = p.declare("main!", &params, lib.nat);
        let guard = p.ctor_at(steps, 1);
        p.define(main, |b, args| {
            let stop = match flag {
                Some(tag) if tag == give => b.con(give, &[args[3]]),
                Some(tag) => b.con(tag, &[]),
                None => args[2],
            };
            let root = b.con(guard, &[stop, args[0]]);
            b.call(walk, &[root, args[1]])
        });
        p.set_entry(main);
        normalize_with_limits(&mut p, InlineLimits::default());
        validate(&p).unwrap();
        let unfolds = flag == Some(finish) || flag == Some(give);
        assert_eq!(calls_to(&p, main, walk), usize::from(!unfolds), "{flag:?}");
        assert_eq!(calls_to(&p, main, visit), usize::from(unfolds));
        if unfolds {
            let tail = p.function(main).body().unwrap().tail;
            let answer = if flag == Some(give) { 3 } else { 1 };
            assert_eq!(p.expr(tail).atom(), Some(crate::Atom::at(answer)));
        }
    }
}
