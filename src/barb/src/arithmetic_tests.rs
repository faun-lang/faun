use super::budget::Budget;
use super::constant::OwnedConstant;
use super::evaluate::{CannotFold, Evaluator};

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

/// The fixture's arithmetic, with an entry answering zero so the
/// program validates.
fn library() -> Program {
    let mut library = fixture::Library::new();
    let zero = library.number(0);
    let main = library.program.declare("main", &[], library.nat);
    library.program.define(main, |b, _| b.known(zero));
    library.program.set_entry(main);
    library.program
}

/// Which clause of the arithmetic [`variant`] writes wrongly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Miss {
    Nothing,
    Div,
    Mod,
    Sub,
    Mul,
    Equals,
}

/// The fixture's arithmetic written again: renamed, with the number type
/// called `Count`, its successor and `Bool`'s `True` declared first and
/// addition called `plus`, and with the clause `miss` names written wrongly.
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

/// The constructor of `owner` called `name`, wherever it was declared.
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
    let operations = arithmetic::recognise(&program);
    let unknown = vec![None; program.functions().len()];
    for name in ["add", "sub", "mul", "div", "mod", "equals", "less_than"] {
        let id = named(&program, name);
        let ty = program.params(id)[0];
        for a in 0..12 {
            for b in 0..8 {
                let args = vec![Ok(number(&program, ty, a)), Ok(number(&program, ty, b))];
                let body = program.function(id).body().unwrap();
                let baseline = Evaluator {
                    program: &program,
                    operations: &unknown,
                }
                .body(body, args.clone(), &mut budget(1_000_000))
                .unwrap_or_else(|reason| panic!("baseline {name}({a}, {b}): {reason:?}"));
                // Evaluate a call so the recognized fast path is exercised at
                // the root too, including zero-divisor and comparison cases.
                let mut caller = program.clone();
                let test = caller.declare("test", &[ty, ty], caller.function(id).result);
                caller.define(test, |builder, args| builder.call(id, args));
                let mut ops = operations.clone();
                ops.push(None);
                let fast = Evaluator {
                    program: &caller,
                    operations: &ops,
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
    let operations = arithmetic::recognise(&program);
    assert_eq!(operations[id.index()], None);
    let result = Evaluator {
        program: &program,
        operations: &operations,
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
    // Longer than the round limit: moving the snapshot to a whole round
    // would lose precision here. Each walk reads the current result table.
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
                    let a = Bounds {
                        low: a0,
                        high: Some(a1),
                    };
                    let b = Bounds {
                        low: b0,
                        high: Some(b1),
                    };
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
    let positive = Bounds {
        low: 1,
        high: Some(49),
    };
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
        Bounds {
            low: u64::MAX,
            high: None
        }
    );
    assert_eq!(
        Bounds::at(2).power(Bounds {
            low: 20,
            high: Some(23)
        }),
        Bounds {
            low: 1 << 20,
            high: Some(1 << 23)
        }
    );
    assert_eq!(Bounds::at(0).power(Bounds::ANY).low, 0);
    assert_eq!(Bounds::ANY.power(Bounds::at(0)).high, None);
    assert_eq!(Bounds::at(1).power(Bounds::ANY), Bounds::at(1));
}

/// A sum taken modulo a power of two is evaluated modulo that power of two
/// throughout, which is how a number counting without a last step says a
/// machine word.
#[test]
fn reduces_sums_modulo_powers_of_two() {
    // One side reduced, added to itself, and that reduced: both sides being
    // the same side, one remainder of it does for both.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.n]);
        b.call(t.modulo, &[sum, t.two_fifty_six])
    });
    assert_eq!(observed.matches("mod(").count(), 2, "{observed}");
    assert!(observed.contains("add(v"), "{observed}");

    // A side known before the program runs, and under the modulus, is
    // already every bit of itself the modulus keeps. Only the count takes a
    // remainder of its own; the constant is added as it stands, and wrapping
    // it in one would have the tier below reading a number widened to the
    // modulus and narrowed straight back.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.four]);
        b.call(t.modulo, &[sum, t.two_fifty_six])
    });
    assert_eq!(observed.matches("mod(").count(), 2, "{observed}");
    assert!(observed.contains("add(v"), "{observed}");

    // Under it is what buys that, not being known: one as big as the modulus
    // loses something to it, so it takes a remainder like anything else.
    // Here that remainder is zero, which adds nothing, and the count's
    // remainder taken again is the same remainder: what is left is that.
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.sixteen]);
        b.call(t.modulo, &[sum, t.sixteen])
    });
    assert_eq!(observed.matches("mod(").count(), 1, "{observed}");
    assert!(!observed.contains("add("), "{observed}");
}

/// A sum of sums and products modulo a power of two is evaluated modulo
/// it all the way down in one walk, so a second walk finds nothing left to
/// push inside, where it once went one sum further down each time.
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
    // The count's remainder, once for all three reads of it, then one for
    // each sum and product.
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

/// Not by anything else. Reducing each side first leaves three divisions
/// where there was one, and divides nothing away.
#[test]
fn keeps_sums_under_other_moduli() {
    let observed = reduced(|b, t| {
        let sum = b.call(t.add, &[t.n, t.n]);
        b.call(t.modulo, &[sum, t.ten])
    });
    assert_eq!(observed.matches("mod(").count(), 1, "{observed}");
}

/// And not truncated subtraction, which stops at zero rather than
/// carrying through a remainder, nor the division or remainder themselves.
#[test]
fn reduces_only_congruent_operations() {
    // Two different values, so that nothing collapses for being the same.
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

/// A constant added and then taken away is one offset: what is added
/// beyond what is taken, or what is taken beyond what was added.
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

/// Taking away first stops at zero, so adding after is no offset.
#[test]
fn keeps_a_difference_added_to() {
    let observed = reduced(|b, t| {
        let less = b.call(t.sub, &[t.n, t.four]);
        b.call(t.add, &[less, t.sixteen])
    });
    assert!(observed.contains("sub("), "{observed}");
    assert!(observed.contains("add("), "{observed}");
}

/// What `main!` evaluates of the count it was passed, and the arithmetic
/// it may use: the count `n`, the constants it names, and the operations.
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

/// Which of the operations in [`Terms`] to use.
type Pick = fn(&Terms) -> FnId;

/// `main!` as the optimizer leaves it, for a program exiting with what
/// `observed` evaluates of the count it was passed.
fn reduced(observed: impl FnOnce(&mut Builder<'_>, &Terms) -> Atom) -> String {
    let rendered = reduced_program(observed).render();
    let (_, main) = rendered.split_once("main!(v0: Host)").expect("an entry");
    main.to_owned()
}

/// The program [`reduced`] renders, as the optimizer leaves it.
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

/// A field holds what was built into it: reading one back answers no more
/// than the values some construction put there.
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

/// A value passed in at the entry was built out of sight, so its fields
/// could hold anything -- except that a field whose type is a run of bare
/// tags is still one of them: the type says that much alone.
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
    assert_eq!(
        facts.result_bounds(main),
        Bounds {
            low: 0,
            high: Some(2)
        }
    );
    assert_eq!(facts.field_bounds(&program, pair_ctor, 1), Bounds::ANY);
}

/// A recursion counting down from a large constant lowers what its argument
/// can be by one each time round. Past widening that is given up as zero,
/// so the walk settles instead of forgetting everything it knew.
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
    assert_eq!(
        facts.parameter_bounds(down),
        [Bounds {
            low: 0,
            high: Some(300)
        }]
    );
    assert_eq!(facts.result_bounds(main), Bounds::at(0));
}

/// What a walk does at zero.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AtZero {
    ReturnState,
    CallItself,
}

/// The bounds of `walk(count, 1)` and `walk(count, 2)`, where `walk` calls
/// itself for each successor.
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

/// Every return equals the state only because there is no return.
#[test]
fn a_walk_that_never_returns_has_no_bounds() {
    let bounds = walked_apart(AtZero::CallItself);
    assert_eq!(bounds, [Bounds::ANY; 2]);
}

/// How a definition of a count calls itself.
#[derive(Clone, Copy, Debug)]
enum Recursion {
    OnRest,
    /// Subtraction stops at zero, so this need not pass less.
    OnDifference,
    OnRestOfItsResult,
    ThroughAnother,
}

/// Whether a definition calling itself so is known to return, and whether
/// its caller is.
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

/// A call chain walked against the order its definitions are declared in
/// carries what the deepest answers up one call each time round, so a chain
/// longer than any fixed number of rounds still settles, rather than
/// forgetting everything the walk knew.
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

/// A count with no last step is given no greatest bound, but its remainder
/// by 256 is still below 256, and so is what that remainder is passed to:
/// widening the count must not widen them with it.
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
    let below = Bounds {
        low: 0,
        high: Some(255),
    };
    assert_eq!(facts.result_bounds(count), Bounds::ANY);
    assert_eq!(facts.result_bounds(library.modulo), below);
    assert_eq!(facts.parameter_bounds(sink), [below]);
}

/// A field that grows round a loop, kept below a width by a remainder, and
/// copied into itself round another loop. Widening it to no bound would be
/// for good: narrowing cannot take back what a field copied into itself
/// holds. Widened to the next machine width instead, it stays bounded.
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
    // spin(n, Box(v, w)) steps v modulo 4096, n times.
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
    // copy(n, Box(v, w)) builds the same box again, n times.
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

/// How a step of a list is counted, for [`counted`].
#[derive(Clone, Copy, Debug)]
enum Step {
    /// `Succ(count(rest))`.
    Succ,
    /// `1 + count(rest)`.
    OnePlus,
    /// `count(rest) + 1`.
    PlusOne,
    /// `element + count(rest)`: a sum, not a count.
    PlusElement,
    /// `Succ(Succ(count(rest)))`: twice the length.
    Twice,
    /// `Succ(count(rest))`, but from one: the length and one more.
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

/// A list declared step first, its rest before its element when
/// `order`, and a count of it stepping as `step` says.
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

/// A count of a list is its length however the step adds its one, whichever
/// constructor comes first and wherever the rest is; nothing reads a name.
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

/// A walk that adds its elements, counts two per step or starts from one
/// is not a length, however close it comes.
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

/// `walk(list, total, index)` over a known list: the total plus each
/// element times where it is, stepping the index by `step` each time round.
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

/// An index stepped by one beside a walk down a known list of five is
/// never more than five, whatever widening makes of a count iterating.
#[test]
fn bounds_count_by_traversed_length() {
    let (program, walk) = counted_walk(1);
    let facts = program.analyze();
    assert_eq!(facts.parameter_bounds(walk)[2].high, Some(5));
    // Stepped by two, the sum is not kept, and nothing bounds it.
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
            let Expr::Call(callee, _) = p.expr(id) else {
                return None;
            };
            let args = facts.argument_bounds(id);
            (!args.is_empty()).then(|| (callee, args[0]))
        })
        .collect();
    for (callee, low, high) in [
        (lib.mul, 0, Some(99)),
        (lib.add, 100, None),
        (lib.sub, 0, None),
    ] {
        assert!(calls.contains(&(callee, Bounds { low, high })));
    }
}

/// Reversal onto a sequence whose step puts the pushed list in a box and
/// takes it straight out again before continuing: a match canonicalizing
/// decides, so the step is the usual one.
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

/// A list built a push at a time, however many, is no longer than any list
/// can be; so a count taken up a step for each element of it, walking it,
/// is no more than that and where it started. Only where a word holds that
/// with room to spare: elsewhere such a count is held as a natural is.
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
        length: Some(Bounds {
            low: 0,
            high: Some(1000),
        }),
        // A word holds what is evaluated of such a length.
        forwarded_length_bound: Some(Bounds {
            low: 0,
            high: Some(1000),
        }),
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
    let check = p.declare(AS_LENGTH, &[lib.nat], lib.nat);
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
        forwarded_length_bound: Some(Bounds {
            low: 0,
            high: Some(100),
        }),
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
    let check = p.declare(AS_LENGTH, &[lib.nat], lib.nat);
    let entry = p.declare("rectangle", &[lib.nat, lib.nat], lib.nat);
    p.define(entry, |b, args| {
        let area = b.call(lib.mul, args);
        b.call(check, &[area]);
        b.call(lib.add, args)
    });
    p.set_entry(entry);
    validate(p).unwrap();
    let assumed = Assumed {
        forwarded_length_bound: Some(Bounds {
            low: 0,
            high: Some(100),
        }),
        ..Assumed::default()
    };
    let facts = p.assuming(&assumed);
    assert_eq!(facts.parameter_bounds(lib.add), &[Bounds::ANY; 2]);
}
