use super::budget::Budget;
use super::constant::OwnedConstant;
use super::evaluate::{CannotFold, Evaluator};
use super::recognised::Recognised;

fn budget(work: u64) -> Budget {
    Budget::new(FoldLimits {
        work,
        max_depth: 512,
        ..FoldLimits::default()
    })
}
use super::*;
use num_bigint::BigUint;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FixtureNames {
    Standard,
    Renamed,
}

/// The fixture's arithmetic, with an entry that returns zero so that the
/// program is valid.
fn library() -> Program {
    let mut library = fixture::Library::new();
    let zero = library.number(0);
    let main = library.program.declare("main", &[], library.nat);
    library.program.define(main, |b, _| b.known(zero));
    library.program.set_entry(main);
    library.program
}

/// The operation that [`variant`] defines with a mistake.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Miss {
    Nothing,
    Div,
    Mod,
    Sub,
    Mul,
    Equals,
}

/// Defines the fixture's arithmetic again, with a mistake in the operation
/// `miss`.
///
/// In the renamed case, the number type is called `Count` and addition is
/// called `plus`. `Succ` and `True` are then declared before the other
/// constructor of their type.
#[expect(
    clippy::too_many_lines,
    reason = "one definition per operation, as the fixture writes them"
)]
fn variant(names: FixtureNames, miss: Miss) -> Program {
    let mut p = Program::default();
    let nat = p.declare_type(if names == FixtureNames::Renamed {
        "Count"
    } else {
        "Nat"
    });
    let bool_ = p.declare_type("Bool");
    if names == FixtureNames::Renamed {
        p.define_type(
            nat,
            &[constructor("Succ", &[nat]), constructor("Zero", &[])],
        );
        p.define_type(
            bool_,
            &[constructor("True", &[]), constructor("False", &[])],
        );
    } else {
        p.define_type(
            nat,
            &[constructor("Zero", &[]), constructor("Succ", &[nat])],
        );
        p.define_type(
            bool_,
            &[constructor("False", &[]), constructor("True", &[])],
        );
    }
    let (zero, succ) = (named_ctor(&p, nat, "Zero"), named_ctor(&p, nat, "Succ"));
    let (false_, true_) = (
        named_ctor(&p, bool_, "False"),
        named_ctor(&p, bool_, "True"),
    );
    let two = [nat, nat];

    let add = p.declare(
        if names == FixtureNames::Renamed {
            "plus"
        } else {
            "add"
        },
        &two,
        nat,
    );
    p.define(add, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                args[0]
            } else {
                let rest = b.call(add, &[args[0], fields[0]]);
                b.con(succ, &[rest])
            }
        })
    });
    let sub = p.declare("sub", &two, nat);
    p.define(sub, |b, args| {
        b.match_(args[0], nat, |b, ctor, left| {
            if ctor == zero {
                return if miss == Miss::Sub {
                    args[1]
                } else {
                    b.con(zero, &[])
                };
            }
            b.match_(args[1], nat, |b, ctor, right| {
                if ctor == zero {
                    b.con(succ, &[left[0]])
                } else {
                    b.call(sub, &[left[0], right[0]])
                }
            })
        })
    });
    let mul = p.declare("mul", &two, nat);
    p.define(mul, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor != zero {
                let rest = b.call(mul, &[args[0], fields[0]]);
                b.call(add, &[args[0], rest])
            } else if miss == Miss::Mul {
                args[0]
            } else {
                b.con(zero, &[])
            }
        })
    });
    let equals = p.declare("equals", &two, bool_);
    p.define(equals, |b, args| {
        b.match_(args[0], nat, |b, ctor, left| {
            let left_zero = ctor == zero;
            b.match_(args[1], nat, |b, ctor, right| {
                match (left_zero, ctor == zero) {
                    (true, true) => b.con(true_, &[]),
                    (true, false) if miss == Miss::Equals => b.con(true_, &[]),
                    (true, false) | (false, true) => b.con(false_, &[]),
                    (false, false) => b.call(equals, &[left[0], right[0]]),
                }
            })
        })
    });
    let mod_step = p.declare("mod_step", &[bool_, nat], nat);
    p.define(mod_step, |b, args| {
        b.match_(args[0], bool_, |b, ctor, _| {
            if ctor == true_ {
                b.con(zero, &[])
            } else {
                b.con(succ, &[args[1]])
            }
        })
    });
    let modulo = p.declare("mod", &two, nat);
    p.define(modulo, |b, args| {
        b.match_(args[1], nat, |b, ctor, divisor| {
            if ctor == zero {
                return if miss == Miss::Mod {
                    b.con(zero, &[])
                } else {
                    args[0]
                };
            }
            b.match_(args[0], nat, |b, ctor, dividend| {
                if ctor == zero {
                    return b.con(zero, &[]);
                }
                let whole = b.con(succ, &[divisor[0]]);
                let r = b.call(modulo, &[dividend[0], whole]);
                let last = b.call(equals, &[r, divisor[0]]);
                b.call(mod_step, &[last, r])
            })
        })
    });
    let div_step = p.declare("div_step", &[bool_, nat], nat);
    p.define(div_step, |b, args| {
        b.match_(args[0], bool_, |b, ctor, _| {
            if ctor == true_ {
                b.con(succ, &[args[1]])
            } else {
                args[1]
            }
        })
    });
    let div = p.declare("div", &two, nat);
    p.define(div, |b, args| {
        b.match_(args[1], nat, |b, ctor, divisor| {
            if ctor == zero {
                return if miss == Miss::Div {
                    args[0]
                } else {
                    b.con(zero, &[])
                };
            }
            b.match_(args[0], nat, |b, ctor, dividend| {
                if ctor == zero {
                    return b.con(zero, &[]);
                }
                let whole = b.con(succ, &[divisor[0]]);
                let q = b.call(div, &[dividend[0], whole]);
                let whole = b.con(succ, &[divisor[0]]);
                let r = b.call(modulo, &[dividend[0], whole]);
                let last = b.call(equals, &[r, divisor[0]]);
                b.call(div_step, &[last, q])
            })
        })
    });
    let main = p.declare("main", &[], nat);
    p.define(main, |b, _| b.con(zero, &[]));
    p.set_entry(main);
    p
}

/// Returns the constructor of `owner` called `name`.
fn named_ctor(program: &Program, owner: TypeId, name: &str) -> CtorId {
    let tag = program
        .ctors(owner)
        .iter()
        .position(|ctor| program.name(ctor.name) == name)
        .unwrap();
    program.ctor_at(owner, u32::try_from(tag).unwrap())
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
fn number(program: &Program, owner: TypeId, n: u64) -> OwnedConstant {
    OwnedConstant::number(program.type_info(), owner, &BigUint::from(n))
}

#[test]
fn recognizes_equations_after_folding() {
    let mut program = library();
    validate(&program).unwrap();
    for _ in 0..2 {
        let facts = program.analyze();
        for (name, op) in [
            ("add", Operation::Add),
            ("sub", Operation::Monus),
            ("mul", Operation::Mul),
            ("div", Operation::Div),
            ("mod", Operation::Mod),
        ] {
            assert_eq!(
                facts.operation(named(&program, name)),
                Some(op),
                "{name}\n{}",
                program.render()
            );
        }
        assert!(matches!(
            facts.operation(named(&program, "equals")),
            Some(Operation::Equals { .. })
        ));
        assert!(matches!(
            facts.operation(named(&program, "less_than")),
            Some(Operation::LessThan { .. })
        ));
        fold(&mut program);
    }
}

#[test]
fn recognizes_arithmetic_by_structure() {
    let program = variant(FixtureNames::Renamed, Miss::Nothing);
    assert_eq!(
        program.analyze().operation(named(&program, "plus")),
        Some(Operation::Add)
    );
    assert_eq!(
        program.analyze().operation(named(&program, "mod")),
        Some(Operation::Mod)
    );
    let program = variant(FixtureNames::Standard, Miss::Nothing);
    assert_eq!(
        program.analyze().operation(named(&program, "div")),
        Some(Operation::Div)
    );
    for (miss, name) in [
        (Miss::Div, "div"),
        (Miss::Mod, "mod"),
        (Miss::Sub, "sub"),
        (Miss::Mul, "mul"),
        (Miss::Equals, "equals"),
    ] {
        let program = variant(FixtureNames::Standard, miss);
        validate(&program).unwrap();
        assert_eq!(
            program.analyze().operation(named(&program, name)),
            None,
            "{name}"
        );
    }
}

#[test]
fn evaluates_small_arithmetic_structurally() {
    let program = library();
    let recognised = arithmetic::recognise(&program);
    let unknown = Recognised::default();
    for name in ["add", "sub", "mul", "div", "mod", "equals", "less_than"] {
        let id = named(&program, name);
        let ty = program.params(id)[0];
        for a in 0..12 {
            for b in 0..8 {
                let args = vec![Ok(number(&program, ty, a)), Ok(number(&program, ty, b))];
                let body = program.function(id).body().unwrap();
                let baseline = Evaluator {
                    program: &program,
                    recognised: &unknown,
                }
                .body(body, args.clone(), &mut budget(1_000_000))
                .unwrap_or_else(|reason| panic!("baseline {name}({a}, {b}): {reason:?}"));
                // Evaluate a call, so that the recognized operation is also
                // used at the root. The inputs include a zero divisor and
                // comparisons.
                let mut caller = program.clone();
                let test = caller.declare("test", &[ty, ty], caller.function(id).result);
                caller.define(test, |builder, args| builder.call(id, args));
                let fast = Evaluator {
                    program: &caller,
                    recognised: &recognised,
                }
                .body(
                    caller.function(test).body().unwrap(),
                    args,
                    &mut budget(1000),
                )
                .unwrap();
                assert_eq!(baseline.owner(), fast.owner());
                assert_eq!(baseline.encoded(), fast.encoded(), "{name}({a}, {b})");
            }
        }
    }
}

#[test]
fn folds_beyond_word_width() {
    let mut program = library();
    let mul = named(&program, "mul");
    let ty = program.params(mul)[0];
    let n = BigUint::from(1u8) << 100usize;
    let value = program.intern_natural(ty, &n).unwrap();
    let test = program.declare("huge", &[], ty);
    program.define(test, |b, _| {
        let n = b.known(value);
        b.call(mul, &[n, n])
    });
    fold(&mut program);
    let Expr::Static(value) = program.expr(program.function(test).body().unwrap().tail) else {
        panic!("not folded")
    };
    let ConstantView::Natural(number) = program.constant(value).view() else {
        panic!("a natural");
    };
    assert_eq!(number.to_biguint(), &n * &n);
    assert_eq!(number.try_u64(), Err(TooWide));
    assert!(program.render().contains(&(&n * &n).to_string()));
}

#[test]
fn limits_unrecognized_recursion() {
    let mut program = library();
    let nat = program.params(named(&program, "add"))[0];
    let zero = program.ctor_at(nat, 0);
    // count(Zero) -> Zero
    // count(Succ(n)) -> count(n)
    let id = program.declare("count", &[nat], nat);
    program.define(id, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(zero, &[])
            } else {
                b.call(id, &[fields[0]])
            }
        })
    });
    let ty = program.params(id)[0];
    let recognised = arithmetic::recognise(&program);
    assert_eq!(recognised.operation(id), None);
    let result = Evaluator {
        program: &program,
        recognised: &recognised,
    }
    .body(
        program.function(id).body().unwrap(),
        vec![Ok(number(&program, ty, 1_000_000))],
        &mut budget(32),
    );
    assert_eq!(result.unwrap_err(), CannotFold::Limit(LimitExceeded::Work));
}

#[test]
fn propagates_results_within_a_round() {
    let (mut program, nat, _, _) = tests::types();
    let seven = program.intern_number(nat, 7).unwrap();
    let first = program.declare("first", &[], nat);
    program.define(first, |b, _| b.known(seven));
    let mut previous = first;
    // The chain is longer than the limit on rounds. The bounds only reach its
    // end if each definition uses the results that were found earlier in the
    // same round.
    let mut chain = vec![first];
    for at in 0..64 {
        let id = program.declare(&format!("forward_{at}"), &[], nat);
        program.define(id, |b, _| b.call(previous, &[]));
        chain.push(id);
        previous = id;
    }
    program.set_entry(previous);
    validate(&program).unwrap();
    let facts = program.analyze();
    for id in chain {
        assert_eq!(facts.result_bounds(id), Bounds::at(7));
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "every operation's bounds against every small answer, in one table"
)]
fn intervals_cover_small_arithmetic_results() {
    for a0 in 0..5 {
        for a1 in a0..6 {
            for b0 in 0..5 {
                for b1 in b0..6 {
                    let a = Bounds::new(a0, Some(a1));
                    let b = Bounds::new(b0, Some(b1));
                    for (op, bounds) in [
                        (Operation::Add, a.plus(b)),
                        (Operation::Monus, a.monus(b)),
                        (Operation::Mul, a.times(b)),
                        (Operation::Div, a.quotient(b)),
                        (Operation::Mod, a.remainder(b)),
                        (Operation::And, a.masked(b)),
                        (Operation::Or, a.merged(b, BitwiseMerge::Or)),
                        (Operation::Xor, a.merged(b, BitwiseMerge::Xor)),
                        (Operation::Pow, a.power(b)),
                    ] {
                        for x in a0..=a1 {
                            for y in b0..=b1 {
                                let n = op.calculate(&BigUint::from(x), &BigUint::from(y)).unwrap();
                                assert!(n >= BigUint::from(bounds.low), "{op:?}: {a:?}, {b:?}");
                                assert!(
                                    bounds.high.is_none_or(|high| n <= BigUint::from(high)),
                                    "{op:?}: {a:?}, {b:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(Bounds::at(u64::MAX).plus(Bounds::at(1)).high, None);
    assert_eq!(Bounds::ANY.times(Bounds::at(0)), Bounds::at(0));
    assert_eq!(Bounds::ANY.remainder(Bounds::at(0)), Bounds::ANY);
    let positive = Bounds::new(1, Some(49));
    assert_eq!(positive.remainder(Bounds::at(50)), positive);
    assert_eq!(positive.remainder(Bounds::at(49)).low, 0);
    assert_eq!(Bounds::ANY.quotient(Bounds::at(0)), Bounds::at(0));
    assert_eq!(
        Bounds::at(0).merged(Bounds::at(0), BitwiseMerge::Or),
        Bounds::at(0)
    );
    assert_eq!(
        Bounds::at(u64::MAX)
            .merged(Bounds::at(1), BitwiseMerge::Or)
            .high,
        Some(u64::MAX)
    );
    assert_eq!(
        Bounds::at(2).power(Bounds::at(64)),
        Bounds::new(u64::MAX, None)
    );
    assert_eq!(
        Bounds::at(2).power(Bounds::new(20, Some(23))),
        Bounds::new(1 << 20, Some(1 << 23))
    );
    assert_eq!(Bounds::at(0).power(Bounds::ANY).low, 0);
    assert_eq!(Bounds::ANY.power(Bounds::at(0)).high, None);
    assert_eq!(Bounds::at(1).power(Bounds::ANY), Bounds::at(1));
}

/// A sum modulo a power of two reduces its operands first, so the whole sum can
/// be computed in a machine word.
#[test]
fn reduces_sums_modulo_powers_of_two() {
    // Both operands are the same, so one remainder is shared. The other is of
    // the sum.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.n]);
        b.call(t.modulo, &[sum, t.two_fifty_six])
    });
    assert_eq!(observed.matches("mod(").count(), 2, "{observed}");
    assert!(observed.contains("add(v"), "{observed}");

    // The constant is below the modulus, so its remainder would be itself. Only
    // the count and the sum need one.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.four]);
        b.call(t.modulo, &[sum, t.two_fifty_six])
    });
    assert_eq!(observed.matches("mod(").count(), 2, "{observed}");
    assert!(observed.contains("add(v"), "{observed}");

    // The constant equals the modulus, so its remainder is zero and the
    // addition disappears. The remainder of the count's remainder is then the
    // same value, which leaves one.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.sixteen]);
        b.call(t.modulo, &[sum, t.sixteen])
    });
    assert_eq!(observed.matches("mod(").count(), 1, "{observed}");
    assert!(!observed.contains("add("), "{observed}");
}

/// Nested sums and products are all reduced in one pass over the program. A
/// second pass finds nothing left to change.
#[test]
fn pushes_remainder_through_nested_sums() {
    let mut program = reduced_program(|b, t| {
        let twice = b.call(t.add, &[t.n, t.n]);
        let product = b.call(t.mul, &[twice, t.n]);
        let more = b.call(t.add, &[product, t.n]);
        b.call(t.modulo, &[more, t.two_fifty_six])
    });
    let once = program.render();
    normalize::simplify(&mut program);
    cleanup::cleanup(&mut program);
    assert_eq!(program.render(), once);
    // One remainder of the count, shared by its three reads, and one for each
    // sum and product.
    let (_, main) = once.split_once("main!(v0: Host)").expect("an entry");
    assert_eq!(main.matches("mod(").count(), 4, "{main}");
}

#[test]
fn reduces_products_modulo_powers_of_two() {
    let observed = reduced(|b, t| {
        let product = b.call(t.mul, &[t.n, t.n]);
        b.call(t.modulo, &[product, t.two_fifty_six])
    });
    assert_eq!(observed.matches("mod(").count(), 2, "{observed}");
}

/// For another modulus, reducing the operands first would take three divisions
/// instead of one.
#[test]
fn keeps_sums_under_other_moduli() {
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.n]);
        b.call(t.modulo, &[sum, t.ten])
    });
    assert_eq!(observed.matches("mod(").count(), 1, "{observed}");
}

/// Subtraction that stops at zero can't reduce its operands first, and neither
/// can division or remainder.
#[test]
fn reduces_only_congruent_operations() {
    // The operands differ, so the expression can't be simplified for having
    // equal ones.
    let inner: [(&str, Pick); 3] = [
        ("sub", |t| t.sub),
        ("div", |t| t.div),
        ("mod", |t| t.modulo),
    ];
    for (observed, operation) in inner {
        let rendered = reduced(|b, t| {
            let inside = b.call(operation(t), &[t.n, t.four]);
            b.call(t.modulo, &[inside, t.two_fifty_six])
        });
        let expected = usize::from(observed == "mod") + 1;
        assert_eq!(
            rendered.matches("mod(").count(),
            expected,
            "{observed}: {rendered}"
        );
    }
}

/// Adding one constant and subtracting another becomes a single addition or
/// subtraction of the difference.
#[test]
fn offsets_a_sum_by_a_constant_difference() {
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.sixteen]);
        b.call(t.sub, &[sum, t.four])
    });
    assert!(!observed.contains("sub("), "{observed}");
    assert!(observed.contains("12"), "{observed}");

    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.four]);
        b.call(t.sub, &[sum, t.sixteen])
    });
    assert!(!observed.contains("add("), "{observed}");
    assert!(observed.contains("12"), "{observed}");

    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.four, t.n]);
        b.call(t.sub, &[sum, t.four])
    });
    assert!(
        !observed.contains("add(") && !observed.contains("sub("),
        "{observed}"
    );
}

/// Subtraction stops at zero, so `(n - 4) + 16` isn't always `n + 12`.
#[test]
fn keeps_a_difference_added_to() {
    let observed = reduced(|b, t| {
        let less = b.call(t.sub, &[t.n, t.four]);
        b.call(t.add, &[less, t.sixteen])
    });
    assert!(observed.contains("sub("), "{observed}");
    assert!(observed.contains("add("), "{observed}");
}

/// The locals and operations that a test can use in `main!`. `n` is the count
/// that `main!` was passed.
struct Terms {
    n: Atom,
    four: Atom,
    sixteen: Atom,
    two_fifty_six: Atom,
    ten: Atom,
    add: FnId,
    sub: FnId,
    mul: FnId,
    div: FnId,
    modulo: FnId,
}

/// Selects one of the operations in [`Terms`].
type Pick = fn(&Terms) -> FnId;

/// Returns the optimized `main!` as text. The program exits with the result of
/// `observed`.
fn reduced(observed: impl FnOnce(&mut Builder<'_>, &Terms) -> Atom) -> String {
    let rendered = reduced_program(observed).render();
    let (_, main) = rendered.split_once("main!(v0: Host)").expect("an entry");
    main.to_owned()
}

/// Returns the optimized program that [`reduced`] prints.
#[expect(
    clippy::too_many_lines,
    reason = "the host, the constants and the operations `observed` may use"
)]
fn reduced_program(observed: impl FnOnce(&mut Builder<'_>, &Terms) -> Atom) -> Program {
    let mut library = fixture::Library::new();
    let two = library.number(2);
    let nat = library.nat;
    let (add, sub, mul) = (library.add, library.sub, library.mul);
    let (div, modulo) = (library.div, library.modulo);
    let p = &mut library.program;
    let host = p.declare_type("Host");
    p.define_type(host, &[constructor("Host", &[])]);
    let never = p.declare_type("Never");
    p.define_type(never, &[]);
    let exit = p.declare("exit!", &[host, nat], never);
    let input = p.declare("read_byte!", &[host], nat);
    let main = p.declare("main!", &[host], never);
    p.define(main, |b, args| {
        let n = b.call(input, &[args[0]]);
        let two = b.known(two);
        let four = b.call(mul, &[two, two]);
        let sixteen = b.call(mul, &[four, four]);
        let two_fifty_six = b.call(mul, &[sixteen, sixteen]);
        let six = b.call(add, &[four, two]);
        let ten = b.call(add, &[four, six]);
        let terms = Terms {
            n,
            four,
            sixteen,
            two_fifty_six,
            ten,
            add,
            sub,
            mul,
            div,
            modulo,
        };
        let status = observed(b, &terms);
        b.call(exit, &[args[0], status])
    });
    p.set_entry(main);
    let mut program = library.program;
    validate(&program).unwrap();
    schedule(&mut program);
    program
}

/// A field only has the values that some construction gave it.
#[test]
fn bounds_fields_by_constructed_values() {
    let mut program = Program::default();
    let order = program.declare_type("Order");
    program.define_type(
        order,
        &[
            constructor("Lt", &[]),
            constructor("Eq", &[]),
            constructor("Gt", &[]),
        ],
    );
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[order, nat])]);
    let outcome = program.declare("outcome", &[pair], order);
    program.define(outcome, |b, args| {
        b.match_(args[0], pair, |_, _, fields| fields[0])
    });
    let count = program.declare("count", &[pair], nat);
    program.define(count, |b, args| {
        b.match_(args[0], pair, |_, _, fields| fields[1])
    });
    let (gt, zero) = (program.ctor_at(order, 2), program.ctor_at(nat, 0));
    let pair_ctor = program.ctor_at(pair, 0);
    let main = program.declare("main", &[], order);
    program.define(main, |b, _| {
        let fields = [b.con(gt, &[]), b.con(zero, &[])];
        let observed = b.con(pair_ctor, &fields);
        b.call(count, &[observed]);
        b.call(outcome, &[observed])
    });
    program.set_entry(main);
    let facts = program.analyze();
    assert_eq!(facts.result_bounds(outcome), Bounds::at(2));
    assert_eq!(facts.result_bounds(count), Bounds::at(0));
    assert_eq!(facts.field_bounds(&program, pair_ctor, 0), Bounds::at(2));
}

/// The fields of a value passed to the entry can have any value of their type.
/// A type of three constructors without fields still limits its tag to three
/// values.
#[test]
fn bounds_external_fields_by_type() {
    let mut program = Program::default();
    let order = program.declare_type("Order");
    program.define_type(
        order,
        &[
            constructor("Lt", &[]),
            constructor("Eq", &[]),
            constructor("Gt", &[]),
        ],
    );
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let pair = program.declare_type("Pair");
    program.define_type(pair, &[constructor("Pair", &[order, nat])]);
    let pair_ctor = program.ctor_at(pair, 0);
    let main = program.declare_named("main", &[parameter("handed", pair)], order);
    program.define(main, |b, args| {
        b.match_(args[0], pair, |_, _, fields| fields[0])
    });
    program.set_entry(main);
    let facts = program.analyze();
    assert_eq!(facts.result_bounds(main), Bounds::new(0, Some(2)));
    assert_eq!(facts.field_bounds(&program, pair_ctor, 1), Bounds::ANY);
}

/// Each iteration lowers the smallest possible argument by one. Widening
/// replaces that lower bound with zero, so the analysis finishes and keeps the
/// upper bound of 300.
#[test]
fn keeps_zero_as_countdown_lower_bound() {
    let mut program = Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let zero = program.ctor_at(nat, 0);
    let start = program.intern_number(nat, 300).unwrap();
    let down = program.declare("down", &[nat], nat);
    program.define(down, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(zero, &[])
            } else {
                b.call(down, &[fields[0]])
            }
        })
    });
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let start = b.known(start);
        b.call(down, &[start])
    });
    program.set_entry(main);
    let facts = program.analyze();
    assert_eq!(facts.parameter_bounds(down), [Bounds::new(0, Some(300))]);
    assert_eq!(facts.result_bounds(main), Bounds::at(0));
}

/// The result of `walk` when its count is zero.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AtZero {
    ReturnState,
    CallItself,
}

/// Returns the result bounds of two callers, `walk(count, 1)` and
/// `walk(count, 2)`. `walk` calls itself with the count's predecessor and the
/// same state.
fn walked_apart(at_zero: AtZero) -> [Bounds; 2] {
    let mut library = fixture::Library::new();
    let (nat, zero) = (library.nat, library.zero);
    let states = [1, 2].map(|state| library.number(state));
    let program = &mut library.program;
    let walk = program.declare("walk", &[nat, nat], nat);
    program.define(walk, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor != zero {
                b.call(walk, &[fields[0], args[1]])
            } else if at_zero == AtZero::CallItself {
                b.call(walk, args)
            } else {
                args[1]
            }
        })
    });
    let callers = states.map(|state| {
        let caller = program.declare("caller", &[nat], nat);
        program.define(caller, |b, args| {
            let state = b.known(state);
            b.call(walk, &[args[0], state])
        });
        caller
    });
    let main = program.declare("main", &[nat], nat);
    program.define(main, |b, args| {
        let [first, second] = callers.map(|caller| b.call(caller, &[args[0]]));
        b.call(library.add, &[first, second])
    });
    program.set_entry(main);
    let facts = program.analyze();
    callers.map(|caller| facts.result_bounds(caller))
}

#[test]
fn a_walk_returning_its_state_is_bounded_by_each_caller() {
    let bounds = walked_apart(AtZero::ReturnState);
    assert_eq!(bounds, [Bounds::at(1), Bounds::at(2)]);
}

/// Without a return, it is vacuously true that every return equals the state.
/// That must not give the callers bounds.
#[test]
fn a_walk_that_never_returns_has_no_bounds() {
    let bounds = walked_apart(AtZero::CallItself);
    assert_eq!(bounds, [Bounds::ANY; 2]);
}

/// The argument that a function passes to its own recursive call, or how it
/// calls itself.
#[derive(Clone, Copy, Debug)]
enum Recursion {
    OnRest,
    /// Subtraction stops at zero, so the argument may not be smaller.
    OnDifference,
    OnRestOfItsResult,
    ThroughAnother,
}

/// Returns whether a function that recurses this way is known to return, and
/// whether its caller is.
fn known_to_return(recursion: Recursion) -> [bool; 2] {
    let mut library = fixture::Library::new();
    let (nat, zero) = (library.nat, library.zero);
    let one = library.number(1);
    let program = &mut library.program;
    let walk = program.declare("walk", &[nat], nat);
    let other = program.declare("other", &[nat], nat);
    program.define(other, |b, args| b.call(walk, args));
    program.define(walk, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero && !matches!(recursion, Recursion::OnDifference) {
                return args[0];
            }
            match recursion {
                Recursion::OnRest => b.call(walk, &[fields[0]]),
                Recursion::OnDifference => {
                    let one = b.known(one);
                    let less = b.call(library.sub, &[args[0], one]);
                    b.call(walk, &[less])
                }
                Recursion::OnRestOfItsResult => {
                    let result = b.call(walk, &[fields[0]]);
                    b.call(walk, &[result])
                }
                Recursion::ThroughAnother => b.call(other, &[fields[0]]),
            }
        })
    });
    let main = program.declare("main", &[nat], nat);
    program.define(main, |b, args| b.call(walk, args));
    program.set_entry(main);
    let facts = program.analyze();
    [walk, main].map(|id| facts.returns(id))
}

#[test]
fn a_walk_of_a_smaller_count_each_time_returns() {
    assert_eq!(known_to_return(Recursion::OnRest), [true; 2]);
}

#[test]
fn a_walk_not_proven_to_pass_less_may_hang() {
    for recursion in [
        Recursion::OnDifference,
        Recursion::OnRestOfItsResult,
        Recursion::ThroughAnother,
    ] {
        assert_eq!(known_to_return(recursion), [false; 2], "{recursion:?}");
    }
}

/// The definitions are declared in the reverse of the order in which their
/// results are needed, so each round carries the bounds up one call.
///
/// The analysis must still finish with the exact result for a chain longer than
/// its limit on rounds.
#[test]
fn propagates_bounds_through_long_call_chains() {
    let mut program = Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let (zero, succ) = (program.ctor_at(nat, 0), program.ctor_at(nat, 1));
    let main = program.declare("main", &[], nat);
    let chain: Vec<FnId> = (0..48)
        .map(|at| program.declare(&format!("link{at}"), &[], nat))
        .collect();
    program.define(main, |b, _| b.call(chain[0], &[]));
    for pair in chain.windows(2) {
        program.define(pair[0], |b, _| b.call(pair[1], &[]));
    }
    program.define(chain[chain.len() - 1], |b, _| {
        let zero = b.con(zero, &[]);
        b.con(succ, &[zero])
    });
    program.set_entry(main);
    let facts = program.analyze();
    assert_eq!(facts.result_bounds(main), Bounds::at(1));
}

/// The count itself has no maximum, but its remainder by 256 is at most 255,
/// and so is the argument that the remainder is passed as. Widening the count
/// must not widen those.
#[test]
fn bounds_widened_remainder_by_divisor() {
    let mut library = fixture::Library::new();
    let (nat, zero, succ) = (library.nat, library.zero, library.succ);
    let divisor = library.number(256);
    let program = &mut library.program;
    let count = program.declare("count", &[nat], nat);
    program.define(count, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(zero, &[])
            } else {
                let rest = b.call(count, &[fields[0]]);
                b.con(succ, &[rest])
            }
        })
    });
    let sink = program.declare("sink", &[nat], nat);
    let main = program.declare("main", &[nat], nat);
    program.define(main, |b, args| {
        let counted = b.call(count, &[args[0]]);
        let divisor = b.known(divisor);
        let low = b.call(library.modulo, &[counted, divisor]);
        b.call(sink, &[low])
    });
    program.set_entry(main);
    let facts = program.analyze();
    let below = Bounds::new(0, Some(255));
    assert_eq!(facts.result_bounds(count), Bounds::ANY);
    assert_eq!(facts.result_bounds(library.modulo), below);
    assert_eq!(facts.parameter_bounds(sink), [below]);
}

/// One loop steps a field modulo 4096, and another copies the field into
/// itself.
///
/// If the field were widened to no maximum, the copy would keep it that way,
/// and narrowing couldn't undo it. It is widened to the next machine width
/// instead.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two loops over one field, written as their equations"
)]
fn widens_fields_to_the_modulus() {
    let mut library = fixture::Library::new();
    let (nat, zero_ctor) = (library.nat, library.zero);
    let (zero, one, modulus) = (library.number(0), library.number(1), library.number(4096));
    let program = &mut library.program;
    let boxed = program.declare_type("Box");
    program.define_type(boxed, &[constructor("Box", &[nat, nat])]);
    let make = program.ctor_at(boxed, 0);
    let spin = program.declare("spin", &[nat, boxed], boxed);
    program.define(spin, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero_ctor {
                return args[1];
            }
            b.match_(args[1], boxed, |b, _, observed| {
                let one = b.known(one);
                let modulus = b.known(modulus);
                let next = b.call(library.add, &[observed[0], one]);
                let next = b.call(library.modulo, &[next, modulus]);
                let stepped = b.con(make, &[next, observed[1]]);
                b.call(spin, &[fields[0], stepped])
            })
        })
    });
    let copy = program.declare("copy", &[nat, boxed], boxed);
    program.define(copy, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero_ctor {
                return args[1];
            }
            b.match_(args[1], boxed, |b, _, observed| {
                let again = b.con(make, &[observed[0], observed[1]]);
                b.call(copy, &[fields[0], again])
            })
        })
    });
    let main = program.declare("main", &[nat], boxed);
    program.define(main, |b, args| {
        let zero = b.known(zero);
        let start = b.con(make, &[zero, zero]);
        let stepped = b.call(spin, &[args[0], start]);
        b.call(copy, &[args[0], stepped])
    });
    program.set_entry(main);
    let facts = program.analyze();
    let observed = facts.field_bounds(program, make, 0);
    assert!(
        observed
            .high
            .is_some_and(|high| (4095..=u64::from(u16::MAX)).contains(&high)),
        "{observed:?}"
    );
}

/// How [`counted`] adds an element to its count.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// `Succ(count(rest))`.
    Succ,
    /// `1 + count(rest)`.
    OnePlus,
    /// `count(rest) + 1`.
    PlusOne,
    /// `element + count(rest)`, which is a sum of the elements.
    PlusElement,
    /// `Succ(Succ(count(rest)))`, which is twice the length.
    Twice,
    /// `Succ(count(rest))`, starting from one. This is the length plus one.
    FromOne,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SequenceOrder {
    ElementFirst,
    RestFirst,
}

fn counted_list(p: &mut Program, nat: TypeId, order: SequenceOrder) -> TypeId {
    let list = p.declare_type("List");
    let fields = if order == SequenceOrder::RestFirst {
        [list, nat]
    } else {
        [nat, list]
    };
    p.define_type(
        list,
        &[constructor("Cons", &fields), constructor("Nil", &[])],
    );
    list
}

/// Declares a list type and a function that counts its elements in the way
/// `step` says. The list's nonempty constructor comes first, and `order` is the
/// order of its fields.
fn counted(step: Step, order: SequenceOrder) -> (Program, FnId) {
    let mut library = fixture::Library::new();
    let one = library.number(1);
    let (nat, zero, succ, add) = (library.nat, library.zero, library.succ, library.add);
    let p = &mut library.program;
    let list = counted_list(p, nat, order);
    let nil = p.ctor_at(list, 1);
    let rest = usize::from(order == SequenceOrder::ElementFirst);
    let element = 1 - rest;
    let count = p.declare("count", &[list], nat);
    p.define(count, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                let zero = b.con(zero, &[]);
                return match step {
                    Step::FromOne => b.con(succ, &[zero]),
                    _ => zero,
                };
            }
            let counted = b.call(count, &[fields[rest]]);
            match step {
                Step::Succ | Step::FromOne => b.con(succ, &[counted]),
                Step::OnePlus => {
                    let one = b.known(one);
                    b.call(add, &[one, counted])
                }
                Step::PlusOne => {
                    let one = b.known(one);
                    b.call(add, &[counted, one])
                }
                Step::PlusElement => b.call(add, &[fields[element], counted]),
                Step::Twice => {
                    let stepped = b.con(succ, &[counted]);
                    b.con(succ, &[stepped])
                }
            }
        })
    });
    p.set_entry(count);
    (library.program, count)
}

/// A count of a list is recognized as its length for each way of adding one,
/// and for any order of constructors and fields.
#[test]
fn recognizes_list_length() {
    for step in [Step::Succ, Step::OnePlus, Step::PlusOne] {
        for order in [SequenceOrder::ElementFirst, SequenceOrder::RestFirst] {
            let rest_first = order == SequenceOrder::RestFirst;
            let (program, count) = counted(step, order);
            assert_eq!(
                program.analyze().sequence_operation(count),
                Some(SequenceOperation::Length),
                "{step:?}, rest first: {rest_first}"
            );
        }
    }
}

/// A function that adds the elements, counts two per element or starts from one
/// isn't a length.
#[test]
fn rejects_near_miss_lengths() {
    for step in [Step::PlusElement, Step::Twice, Step::FromOne] {
        let (program, count) = counted(step, SequenceOrder::ElementFirst);
        assert_eq!(
            program.analyze().sequence_operation(count),
            None,
            "{step:?}"
        );
    }
}

/// Declares `walk(list, total, index)` and calls it on a known list. It adds
/// each element times `index` to the total, and `index` grows by `step`.
fn counted_walk(step: u64) -> (Program, FnId) {
    let mut library = fixture::Library::new();
    let (nat, add, mul) = (library.nat, library.add, library.mul);
    let (zero, stepped) = (library.number(0), library.number(step));
    let program = &mut library.program;
    let list = program.declare_type("List");
    program.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let nil = program.ctor_at(list, 0);
    let walk = program.declare("walk", &[list, nat, nat], nat);
    program.define(walk, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                return args[1];
            }
            let scaled = b.call(mul, &[fields[0], args[2]]);
            let total = b.call(add, &[args[1], scaled]);
            let by = b.known(stepped);
            let next = b.call(add, &[args[2], by]);
            b.call(walk, &[fields[1], total, next])
        })
    });
    let known = program.intern_byte_spine(list, &[3, 1, 4, 1, 5]).unwrap();
    let main = program.declare("main", &[nat], nat);
    program.define(main, |b, args| {
        let known = b.known(known);
        let zero = b.known(zero);
        b.call(walk, &[known, args[0], zero])
    });
    program.set_entry(main);
    validate(program).unwrap();
    (library.program, walk)
}

/// An index that grows by one for each element of a list of five is at most
/// five, even though a loop's counter is widened.
#[test]
fn bounds_count_by_traversed_length() {
    let (program, walk) = counted_walk(1);
    let facts = program.analyze();
    assert_eq!(facts.parameter_bounds(walk)[2].high, Some(5));
    // If the index grows by two, the analysis finds no such bound.
    let (program, walk) = counted_walk(2);
    let facts = program.analyze();
    assert_ne!(facts.parameter_bounds(walk)[2].high, Some(5));
}

#[test]
fn keeps_operand_bounds_on_their_branch() {
    let mut lib = fixture::Library::new();
    let hundred = lib.number(100);
    let p = &mut lib.program;
    let entry = p.declare("guarded", &[lib.nat], lib.nat);
    p.define(entry, |b, args| {
        let limit = b.known(hundred);
        let small = b.call(lib.less_than, &[args[0], limit]);
        b.match_(small, lib.bool_, |b, ctor, _| {
            if ctor == lib.true_ {
                b.call(lib.mul, &[args[0], limit])
            } else {
                b.call(lib.add, &[args[0], limit])
            }
        });
        b.call(lib.sub, &[args[0], limit])
    });
    p.set_entry(entry);
    validate(p).unwrap();
    let facts = p.analyze();
    let calls: Vec<_> = (0..p.exprs_count())
        .filter_map(|at| {
            let id = ExprId::at(at);
            let (callee, _) = p.expr(id).call()?;
            let args = facts.argument_bounds(id);
            (!args.is_empty()).then(|| (callee, args[0]))
        })
        .collect();
    for (callee, low, high) in [
        (lib.mul, 0, Some(99)),
        (lib.add, 100, None),
        (lib.sub, 0, None),
    ] {
        assert!(calls.contains(&(callee, Bounds::new(low, high))));
    }
}

/// Declares a list reversal that puts the longer list in a box and immediately
/// takes it out again. Canonicalizing removes the box, which leaves the usual
/// reversal.
fn boxed_reversal() -> Program {
    let mut p = Program::default();
    let nat = p.declare_type("Nat");
    let list = p.declare_type("List");
    let boxed = p.declare_type("Box");
    p.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    p.define_type(
        list,
        &[constructor("Empty", &[]), constructor("Push", &[nat, list])],
    );
    p.define_type(boxed, &[constructor("Box", &[list])]);
    let empty = named_ctor(&p, list, "Empty");
    let push = named_ctor(&p, list, "Push");
    let box_ = named_ctor(&p, boxed, "Box");
    let reverse = p.declare("reverse_onto", &[list, list], list);
    p.define(reverse, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == empty {
                args[1]
            } else {
                let pushed = b.con(push, &[fields[0], args[1]]);
                let observed = b.con(box_, &[pushed]);
                b.match_(observed, boxed, |b, _, inside| {
                    b.call(reverse, &[fields[1], inside[0]])
                })
            }
        })
    });
    p.set_entry(reverse);
    p
}

#[test]
fn canonicalizes_before_recognizing_reversal() {
    let mut program = boxed_reversal();
    validate(&program).unwrap();
    let reverse = named(&program, "reverse_onto");
    assert_eq!(program.analyze().sequence_operation(reverse), None);
    canonical(&mut program);
    assert_eq!(
        program.analyze().sequence_operation(reverse),
        Some(SequenceOperation::ReverseOnto)
    );
}

/// A list built in a loop is no longer than the target's longest list.
///
/// A counter that grows by one for each element is therefore at most that
/// length plus its start. This bound is only used if the target's word has room
/// for it.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "a list grown without bound, a walk counting it, and the entry"
)]
fn bounds_dynamic_list_count_by_target() {
    let mut library = fixture::Library::new();
    let one = library.number(1);
    let (nat, zero, add) = (library.nat, library.zero, library.add);
    let p = &mut library.program;
    let list = p.declare_type("List");
    p.define_type(
        list,
        &[constructor("Cons", &[nat, list]), constructor("Nil", &[])],
    );
    let (cons, nil) = (p.ctor_at(list, 0), p.ctor_at(list, 1));
    let grow = p.declare("grow", &[nat, list], list);
    p.define(grow, |b, args| {
        b.match_(args[0], nat, |b, ctor, fields| {
            if ctor == zero {
                return args[1];
            }
            let longer = b.con(cons, &[fields[0], args[1]]);
            b.call(grow, &[fields[0], longer])
        })
    });
    let walk = p.declare("walk", &[list, nat], nat);
    p.define(walk, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                return args[1];
            }
            let one = b.known(one);
            let further = b.call(add, &[args[1], one]);
            b.call(walk, &[fields[1], further])
        })
    });
    let entry = p.declare("entry", &[nat], nat);
    p.define(entry, |b, args| {
        let empty = b.con(nil, &[]);
        let built = b.call(grow, &[args[0], empty]);
        let one = b.known(one);
        b.call(walk, &[built, one])
    });
    p.set_entry(entry);
    let assumed = Assumed {
        length: Some(Bounds::new(0, Some(1000))),
        // This bound tells the analysis that arithmetic on a length fits in a
        // word.
        forwarded_length_bound: Some(Bounds::new(0, Some(1000))),
        ..Assumed::default()
    };
    let facts = library.program.assuming(&assumed);
    assert_eq!(facts.parameter_bounds(walk)[1].high, Some(1001));
}

#[test]
fn a_checked_length_bounds_earlier_factors_only_on_return() {
    let mut lib = fixture::Library::new();
    let one = lib.number(1);
    let p = &mut lib.program;
    let check = p.declare(Intrinsic::AsLength.symbol(), &[lib.nat], lib.nat);
    let entry = p.declare("padded_square", &[lib.nat, lib.nat], lib.nat);
    p.define(entry, |b, args| {
        let one = b.known(one);
        let area = b.call(lib.mul, &[args[0], args[0]]);
        let padded = b.call(lib.add, &[area, one]);
        b.call(check, &[padded]);
        b.call(lib.sub, &[args[0], args[1]])
    });
    p.set_entry(entry);
    validate(p).unwrap();
    let assumed = Assumed {
        forwarded_length_bound: Some(Bounds::new(0, Some(100))),
        ..Assumed::default()
    };
    let facts = p.assuming(&assumed);
    assert_eq!(facts.parameter_bounds(lib.mul)[0].high, None);
    assert_eq!(facts.parameter_bounds(lib.sub)[0].high, Some(9));
    assert_eq!(facts.parameter_bounds(lib.sub)[1].high, None);
    assert_eq!(p.analyze().parameter_bounds(lib.sub)[0].high, None);
}

#[test]
fn a_square_guard_bounds_the_root_on_each_branch() {
    let mut lib = fixture::Library::new();
    let hundred = lib.number(100);
    let p = &mut lib.program;
    let entry = p.declare("fits", &[lib.nat], lib.nat);
    p.define(entry, |b, args| {
        let limit = b.known(hundred);
        let square = b.call(lib.mul, &[args[0], args[0]]);
        let fits = b.call(lib.less_than, &[square, limit]);
        b.match_(fits, lib.bool_, |b, ctor, _| {
            if ctor == lib.true_ {
                b.call(lib.add, &[args[0], limit])
            } else {
                b.call(lib.sub, &[args[0], limit])
            }
        })
    });
    p.set_entry(entry);
    validate(p).unwrap();
    let facts = p.analyze();
    assert_eq!(facts.parameter_bounds(lib.add)[0].high, Some(9));
    assert_eq!(facts.parameter_bounds(lib.sub)[0].low, 10);
}

#[test]
fn checking_a_rectangle_leaves_each_side_unbounded_when_the_other_can_be_zero() {
    let mut lib = fixture::Library::new();
    let p = &mut lib.program;
    let check = p.declare(Intrinsic::AsLength.symbol(), &[lib.nat], lib.nat);
    let entry = p.declare("rectangle", &[lib.nat, lib.nat], lib.nat);
    p.define(entry, |b, args| {
        let area = b.call(lib.mul, args);
        b.call(check, &[area]);
        b.call(lib.add, args)
    });
    p.set_entry(entry);
    validate(p).unwrap();
    let assumed = Assumed {
        forwarded_length_bound: Some(Bounds::new(0, Some(100))),
        ..Assumed::default()
    };
    let facts = p.assuming(&assumed);
    assert_eq!(facts.parameter_bounds(lib.add), &[Bounds::ANY; 2]);
}

/// A helper can hide the successor in the addition equation. It must be
/// safe to expand the entire helper, including bindings the result ignores.
#[test]
fn proves_addition_through_bounded_pure_helpers() {
    for (depth, effect, expected) in [
        (64, false, Some(Operation::Add)),
        (65, false, None),
        (1, true, None),
    ] {
        let fixture::Library {
            mut program,
            nat,
            zero,
            succ,
            ..
        } = fixture::Library::new();
        let external = program.declare("effect!", &[], nat);
        let mut step = program.declare("step", &[nat], nat);
        program.define(step, |b, args| {
            if effect {
                b.call(external, &[]);
            }
            b.con(succ, args)
        });
        for _ in 1..depth {
            let wrapper = program.declare("wrapper", &[nat], nat);
            program.define(wrapper, |b, args| b.call(step, args));
            step = wrapper;
        }
        let plus = program.declare("plus", &[nat, nat], nat);
        program.define(plus, |b, args| {
            b.match_(args[1], nat, |b, ctor, fields| {
                if ctor == zero {
                    return args[0];
                }
                let rest = b.call(plus, &[args[0], fields[0]]);
                b.call(step, &[rest])
            })
        });
        program.set_entry(plus);
        validate(&program).unwrap();
        assert_eq!(arithmetic::recognise(&program).operation(plus), expected);
    }
}

#[test]
fn charges_the_size_of_copied_equation_terms() {
    let fixture::Library {
        mut program,
        nat,
        add,
        zero,
        succ,
        ..
    } = fixture::Library::new();
    // Repeated uses cost one reference in the bit-operation domain.
    // The equation domain copies trees and must stop before they explode.
    for (count, expected) in [(2, Some(Operation::Add)), (12, None)] {
        let plus = program.declare("plus", &[nat, nat], nat);
        program.define(plus, |b, args| {
            b.match_(args[1], nat, |b, ctor, fields| {
                if ctor == zero {
                    return args[0];
                }
                let mut x = args[0];
                for _ in 0..count {
                    x = b.call(add, &[x, x]);
                }
                let rest = b.call(plus, &[args[0], fields[0]]);
                b.con(succ, &[rest])
            })
        });
        program.set_entry(plus);
        validate(&program).unwrap();
        assert_eq!(arithmetic::recognise(&program).operation(plus), expected);
    }
}
