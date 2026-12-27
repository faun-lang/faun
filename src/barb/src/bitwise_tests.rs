//! Tests that bitwise operations and powers are recognized as the standard
//! library writes them.
//!
//! The recognized definition is the one that starts the loop with its identity.
//! A loop with any wrong equation must not be recognized.

#![expect(
    clippy::many_single_char_names,
    reason = "the walks' own equations name their numbers a, b and so on"
)]

use super::*;
use num_bigint::BigUint;

/// The loop to define, and any equation in it that is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Walk {
    And,
    Or,
    Xor,
    /// An `or` that drops the rest of the other number when one reaches zero,
    /// as an `and` does.
    OrForgettingTheRest,
    /// An `xor` that divides one side by three instead of two.
    XorByThree,
    /// An `and` that combines each pair of bits with `or`.
    AndOfEither,
    Pow,
    /// A power that multiplies when the exponent is even instead of odd.
    PowOnEven,
}

/// Defines the loop and `start(a, b)`, which calls it with its identity. For a
/// bitwise loop, that is a place of one and a result of zero. For a power, it
/// is a result of one.
#[expect(
    clippy::too_many_lines,
    reason = "each walk written as its equations, in one fixture"
)]
fn walk(kind: Walk) -> (Program, FnId, FnId) {
    let library = fixture::Library::new();
    let (nat, zero, true_) = (library.nat, library.zero, library.true_);
    let fixture::Library {
        add,
        mul,
        div,
        modulo,
        equals,
        ..
    } = library;
    let mut p = library.program;
    let pow = matches!(kind, Walk::Pow | Walk::PowOnEven);
    let params: &[TypeId] = if pow { &[nat; 3] } else { &[nat; 4] };
    let walk = p.declare("walk", params, nat);
    p.define(walk, |b, args| {
        let one = b.number(nat, 1).unwrap();
        let one = b.known(one);
        let two = b.number(nat, 2).unwrap();
        let two = b.known(two);
        if pow {
            // walk(_, 0, built) -> built
            // walk(base, 1, built) -> built * base
            // walk(base, e, built) ->
            //   walk(base * base, e / 2, e % 2 == 1 ? built * base : built)
            let [base, exponent, built] = [args[0], args[1], args[2]];
            return b.match_(exponent, nat, |b, ctor, _| {
                if ctor == zero {
                    return built;
                }
                let low = b.call(modulo, &[exponent, two]);
                let odd = b.call(equals, &[low, one]);
                let times = b.call(mul, &[built, base]);
                let kept = b.match_(odd, library.bool_, |_, ctor, _| {
                    if (ctor == true_) == (kind == Walk::Pow) {
                        times
                    } else {
                        built
                    }
                });
                let squared = b.call(mul, &[base, base]);
                let half = b.call(div, &[exponent, two]);
                b.call(walk, &[squared, half, kept])
            });
        }
        // walk(0, b, place, built) -> built + b * place (or built)
        // walk(a, 0, place, built) -> built + a * place (or built)
        // walk(a, b, place, built) ->
        //   walk(a / 2, b / 2, place * 2, built + bit * place)
        let [a, c, place, built] = [args[0], args[1], args[2], args[3]];
        let keeps = matches!(kind, Walk::Or | Walk::Xor | Walk::XorByThree);
        let rest = |b: &mut Builder<'_>, rest: Atom| {
            if keeps {
                let scaled = b.call(mul, &[rest, place]);
                b.call(add, &[built, scaled])
            } else {
                built
            }
        };
        b.match_(a, nat, |b, ctor, _| {
            if ctor == zero {
                return rest(b, c);
            }
            b.match_(c, nat, |b, ctor, _| {
                if ctor == zero {
                    return rest(b, a);
                }
                let x = b.call(modulo, &[a, two]);
                let y = b.call(modulo, &[c, two]);
                let bit = match kind {
                    Walk::And => b.call(mul, &[x, y]),
                    Walk::Xor | Walk::XorByThree => {
                        let sum = b.call(add, &[a, c]);
                        b.call(modulo, &[sum, two])
                    }
                    _ => {
                        let either = b.call(add, &[x, y]);
                        let both = b.call(mul, &[x, y]);
                        b.call(library.sub, &[either, both])
                    }
                };
                let three = b.number(nat, 3).unwrap();
                let three = b.known(three);
                let halves = [a, c].map(|n| b.call(div, &[n, two]));
                let halves = if kind == Walk::XorByThree {
                    [halves[0], b.call(div, &[c, three])]
                } else {
                    halves
                };
                let doubled = b.call(mul, &[place, two]);
                let scaled = b.call(mul, &[bit, place]);
                let sum = b.call(add, &[built, scaled]);
                b.call(walk, &[halves[0], halves[1], doubled, sum])
            })
        })
    });
    let start = p.declare("start", &[nat, nat], nat);
    p.define(start, |b, args| {
        let one = b.number(nat, 1).unwrap();
        let one = b.known(one);
        if pow {
            return b.call(walk, &[args[0], args[1], one]);
        }
        let zero = b.number(nat, 0).unwrap();
        let zero = b.known(zero);
        b.call(walk, &[args[0], args[1], one, zero])
    });
    let main = p.declare("main", &[], nat);
    p.define(main, |b, _| b.con(zero, &[]));
    p.set_entry(main);
    validate(&p).unwrap();
    (p, walk, start)
}

#[test]
fn recognizes_bitwise_walks_from_identity() {
    for (kind, op) in [
        (Walk::And, Operation::And),
        (Walk::Or, Operation::Or),
        (Walk::Xor, Operation::Xor),
        (Walk::Pow, Operation::Pow),
    ] {
        let (program, walk, start) = walk(kind);
        let recognised = arithmetic::recognise(&program);
        assert_eq!(recognised.operation(start), Some(op), "{kind:?}");
        // The loop itself has more than two parameters, so it isn't an
        // operation.
        assert_eq!(recognised.operation(walk), None, "{kind:?}");
    }
}

#[test]
fn rejects_near_miss_bitwise_walks() {
    for kind in [
        Walk::OrForgettingTheRest,
        Walk::XorByThree,
        Walk::AndOfEither,
        Walk::PowOnEven,
    ] {
        let (program, _, start) = walk(kind);
        let recognised = arithmetic::recognise(&program);
        assert_eq!(recognised.operation(start), None, "{kind:?}");
    }
}

#[test]
fn folds_recognized_bitwise_walks() {
    for (kind, op) in [
        (Walk::And, Operation::And),
        (Walk::Or, Operation::Or),
        (Walk::Xor, Operation::Xor),
        (Walk::Pow, Operation::Pow),
    ] {
        for (a, b) in [(0u64, 0u64), (12, 10), (255, 3), (7, 0), (0, 9)] {
            let expected = op.calculate(&BigUint::from(a), &BigUint::from(b)).unwrap();
            let (mut program, _, start) = walk(kind);
            let main = program.entry();
            let nat = program.function(start).result;
            program.define(main, |builder, _| {
                let [x, y] = [a, b].map(|n| {
                    let n = builder.number(nat, n).unwrap();
                    builder.known(n)
                });
                builder.call(start, &[x, y])
            });
            schedule(&mut program);
            let main = program.entry();
            let body = program.function(main).body().unwrap();
            let Expr::Static(result) = program.expr(body.tail) else {
                panic!("{kind:?} {a} {b} folds:\n{}", program.render());
            };
            let ConstantView::Natural(n) = program.constant(result).view() else {
                panic!("a number");
            };
            assert_eq!(n.to_biguint(), expected, "{kind:?} {a} {b}");
        }
    }
}

#[test]
fn rotations_require_the_same_shift_in_both_halves() {
    let (mut p, _, pow) = walk(Walk::Pow);
    let ty = p.function(pow).result;
    let arithmetic = arithmetic::recognise(&p);
    let op = |kind| arithmetic.operation_over(&p, kind, &[ty, ty], ty).unwrap();
    let [add, mul, modulo, div] = [
        Operation::Add,
        Operation::Mul,
        Operation::Mod,
        Operation::Div,
    ]
    .map(op);
    let tick = p.declare("tick!", &[], ty);
    for (wrong_shift, effect) in [(false, false), (true, false), (false, true)] {
        let turn = p.declare("turn", &[ty, ty], ty);
        p.define(turn, |b, args| {
            if effect {
                b.call(tick, &[]);
            }
            let [two, eight] = [2, 8].map(|n| {
                let value = b.number(ty, n).unwrap();
                b.known(value)
            });
            let limit = b.call(pow, &[two, eight]);
            let mut shift = |amount| {
                let count = b.call(modulo, &[amount, eight]);
                let power = b.call(pow, &[two, count]);
                b.call(mul, &[args[0], power])
            };
            let first = shift(args[1]);
            let second = shift(if wrong_shift { args[0] } else { args[1] });
            let low = b.call(modulo, &[first, limit]);
            let high = b.call(div, &[second, limit]);
            b.call(add, &[low, high])
        });
        validate(&p).unwrap();
        assert_eq!(
            p.recognised().rotation(turn),
            (!wrong_shift && !effect).then_some(Rotation { bits: 8 })
        );
    }
}

#[test]
fn symbolic_arithmetic_shares_doubled_values_and_limits_helpers() {
    let fixture::Library {
        mut program,
        nat,
        add,
        ..
    } = fixture::Library::new();
    let double = program.declare("double", &[nat], nat);
    program.define(double, |b, args| b.call(add, &[args[0], args[0]]));
    let chain = program.declare("chain", &[nat], nat);
    program.define(chain, |b, args| {
        (0..50).fold(args[0], |value, _| b.call(double, &[value]))
    });
    program.set_entry(chain);
    validate(&program).unwrap();
    let facts = program.recognised();
    let evaluate = |steps, depth| symbolic::evaluate(&program, &facts, chain, steps, depth);
    assert!(evaluate(200, 0).is_none());
    assert!(evaluate(49, 1).is_none());
    let result = evaluate(200, 1).unwrap();
    let mut term = &*result;
    for _ in 0..50 {
        let symbolic::Term::Call(Operation::Add, left, right) = term else {
            panic!("a doubling should still be an addition");
        };
        assert!(std::rc::Rc::ptr_eq(left, right));
        term = left;
    }
    assert!(matches!(term, symbolic::Term::Parameter(0)));
}
