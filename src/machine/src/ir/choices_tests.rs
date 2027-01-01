use super::evaluate::{Config, RejectHost, evaluate};
use super::*;
use num_bigint::BigUint;

fn selects(p: &Program) -> usize {
    p.ops
        .iter()
        .filter(|op| matches!(op, Op::Select { .. }))
        .count()
}

fn returned(p: &Program, args: &[u64]) -> Vec<BigUint> {
    let args: Vec<_> = args.iter().map(|&arg| BigUint::from(arg)).collect();
    let evaluation = evaluate(p, p.entry(), &args, Config::default(), &mut RejectHost)
        .unwrap_or_else(|error| panic!("{error}"));
    evaluation.returned().expect("a return").to_vec()
}

/// Loads the byte at `at` of a table. A branch on a loaded byte counts as
/// unpredictable.
fn loaded(b: &mut Builder, table: DataId, at: ValueId) -> ValueId {
    let start = b.address_of(table);
    let start = b.convert(Class::Word, start);
    let address = b.binary(Binary::Add, start, at);
    let address = b.convert(Class::Address, address);
    let byte = b.load(Width::Byte, address, Offset::Bytes(0));
    b.convert(Class::fixed(8), byte)
}

fn every_byte() -> Vec<u8> {
    (0..=255).collect()
}

/// Puts `body` in a loop that runs once, because branches outside loops are
/// never replaced by a choice.
fn looped(b: &mut Builder, class: Class, body: impl FnOnce(&mut Builder) -> ValueId) -> ValueId {
    b.loop_(&[], &[class], |b, _| {
        let value = body(b);
        b.break_(&[value]);
    })[0]
}

/// Returns `x + 1` if the loaded byte `x` is below `limit`, and otherwise `x`.
/// The sum has a class that only holds it if the test is true, but a choice
/// computes it in both cases.
fn bumped(limit: u64, place: Place) -> Program {
    let byte = Class::fixed(8);
    let (mut p, main) = Program::new_with_params("main", &[("at", Class::Word)]);
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let body = |b: &mut Builder| {
            let x = loaded(b, table, args[0]);
            let limit = b.constant(byte, limit);
            let below = b.compare(Relation::Less, x, limit);
            let chosen = b.if_(
                below,
                &[byte],
                |b| {
                    let one = b.constant(byte, 1);
                    let sum = b.binary_at(byte, Binary::Add, x, one);
                    b.yield_(&[sum]);
                },
                |b| b.yield_(&[x]),
            );
            b.convert(Class::Word, chosen[0])
        };
        let chosen = match place {
            Place::InLoop => looped(b, Class::Word, body),
            Place::Alone => body(b),
        };
        b.ret(&[chosen]);
    });
    p
}

#[derive(Clone, Copy)]
enum Place {
    InLoop,
    Alone,
}

#[test]
fn chooses_between_cheap_arms_at_classes_that_hold_them() {
    let p = bumped(255, Place::InLoop);
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    let chosen = choose(&p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(selects(&chosen), 1);
    for x in [0, 7, 254, 255] {
        assert_eq!(returned(&chosen, &[x]), returned(&p, &[x]), "{x}");
    }
}

#[test]
fn keeps_a_branch_outside_any_loop() {
    let program = bumped(255, Place::Alone);
    assert!(choose_if_needed(&program).is_none());
    assert_eq!(selects(&choose(&program)), 0);
}

/// A loop that counts the odd bytes of a table has two `Continue` exits, which
/// only differ in the count.
#[test]
fn chooses_between_continues_that_differ_in_values() {
    let (mut p, main) = Program::new_with_params("main", &[("n", Class::fixed(8))]);
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let zero = b.constant(Class::fixed(8), 0);
        let counted = b.loop_(&[args[0], zero], &[Class::fixed(8)], |b, state| {
            let (left, count) = (state[0], state[1]);
            let done = b.compare(Relation::Equal, left, zero);
            b.exit_if(done, |b| b.break_(&[count]));
            let one = b.constant(Class::fixed(8), 1);
            let next = b.binary(Binary::Sub, left, one);
            let at = b.convert(Class::Word, left);
            let byte = loaded(b, table, at);
            let one_bit = b.constant(Class::fixed(8), 1);
            let odd = b.binary(Binary::And, byte, one_bit);
            let odd = b.convert(Class::fixed(1), odd);
            b.if_(
                odd,
                &[],
                |b| {
                    let bumped = b.binary(Binary::Add, count, one);
                    b.continue_(&[next, bumped]);
                },
                |b| b.continue_(&[next, count]),
            );
        });
        let counted = b.convert(Class::Word, counted[0]);
        b.ret(&[counted]);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    let chosen = choose(&p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(selects(&chosen), 1);
    for n in [0, 1, 9, 200] {
        assert_eq!(returned(&chosen, &[n]), returned(&p, &[n]), "{n}");
    }
}

/// A call may never return. A choice would also make the call if the other arm
/// is taken.
#[test]
fn keeps_the_branch_around_work_that_may_not_finish() {
    let (mut p, main) = Program::new_with_params("main", &[("x", Class::Word)]);
    let table = p.global(&every_byte());
    let spin = p.declare("spin", &[Class::Word], &[Class::Word]);
    p.define(spin, |b, args| {
        let result = b.loop_(&[args[0]], &[Class::Word], |b, state| {
            b.continue_(&[state[0]]);
        });
        b.ret(&result);
    });
    p.define(main, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let byte = loaded(b, table, args[0]);
        let byte = b.convert(Class::Word, byte);
        let is_zero = b.compare(Relation::Equal, byte, zero);
        let chosen = looped(b, Class::Word, |b| {
            b.if_(
                is_zero,
                &[Class::Word],
                |b| b.yield_(&[zero]),
                |b| {
                    let never = b.call(spin, &[args[0]]);
                    b.yield_(&never);
                },
            )[0]
        });
        b.ret(&[chosen]);
    });
    let chosen = choose(&p);
    assert_eq!(selects(&chosen), 0);
    assert_eq!(returned(&chosen, &[0]), vec![BigUint::from(0u8)]);
}

/// The test guards the address, and loading it without the test may fault.
#[test]
fn keeps_the_branch_around_a_load() {
    let (mut p, main) = Program::new_with_params("main", &[("at", Class::Address)]);
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let zero = b.constant(Class::Word, 0);
        let flag = loaded(b, table, zero);
        let flag = b.convert(Class::Word, flag);
        let null = b.compare(Relation::Equal, flag, zero);
        let chosen = looped(b, Class::Word, |b| {
            b.if_(
                null,
                &[Class::Word],
                |b| b.yield_(&[zero]),
                |b| {
                    let loaded = b.load(Width::Word, args[0], Offset::Bytes(0));
                    b.yield_(&[loaded]);
                },
            )[0]
        });
        b.ret(&[chosen]);
    });
    assert_eq!(selects(&choose(&p)), 0);
}

/// A test of a parameter counts as predictable, so the branch stays.
#[test]
fn keeps_a_branch_on_what_was_not_loaded() {
    let byte = Class::fixed(8);
    let (mut p, main) = Program::new_with_params("main", &[("x", byte)]);
    p.define(main, |b, args| {
        let limit = b.constant(byte, 200);
        let below = b.compare(Relation::Less, args[0], limit);
        let chosen = looped(b, byte, |b| {
            b.if_(
                below,
                &[byte],
                |b| b.yield_(&[args[0]]),
                |b| b.yield_(&[limit]),
            )[0]
        });
        let chosen = b.convert(Class::Word, chosen);
        b.ret(&[chosen]);
    });
    assert_eq!(selects(&choose(&p)), 0);
}

#[test]
fn chooses_both_limits_of_a_loaded_byte() {
    let (mut p, main) = Program::new_with_params("main", &[("at", Class::Word)]);
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let result = looped(b, Class::Word, |b| {
            let x = loaded(b, table, args[0]);
            let low = b.constant(Class::fixed(8), 40);
            let high = b.constant(Class::fixed(8), 180);
            let below = b.compare(Relation::Less, x, low);
            let raised = b.if_(
                below,
                &[Class::fixed(8)],
                |b| b.yield_(&[low]),
                |b| b.yield_(&[x]),
            )[0];
            let inside = b.compare(Relation::Less, raised, high);
            let capped = b.if_(
                inside,
                &[Class::fixed(8)],
                |b| b.yield_(&[raised]),
                |b| b.yield_(&[high]),
            )[0];
            b.convert(Class::Word, capped)
        });
        b.ret(&[result]);
    });
    let chosen = choose(&p);
    validate(&chosen).unwrap();
    assert_eq!(selects(&chosen), 2);
    for x in 0..=255 {
        assert_eq!(returned(&chosen, &[x]), returned(&p, &[x]));
    }
}

#[test]
fn selects_a_full_word_product_but_keeps_division_guarded() {
    for op in [Binary::Mul, Binary::Div] {
        let (mut p, main) = Program::new_with_params("main", &[("at", Class::Word)]);
        let table = p.global(&every_byte());
        p.bind_word(WordWidth::new(64)).unwrap();
        let class = Class::fixed(64);
        p.define(main, |b, args| {
            let result = looped(b, Class::Word, |b| {
                let x = loaded(b, table, args[0]);
                let zero = b.constant(Class::fixed(8), 0);
                let positive = b.compare(Relation::Less, zero, x);
                let x = b.convert(class, x);
                let large = b.constant(class, u64::MAX);
                let chosen = b.if_(
                    positive,
                    &[class],
                    |b| {
                        let y = b.binary_at(class, op, large, x);
                        b.yield_(&[y]);
                    },
                    |b| b.yield_(&[x]),
                );
                b.convert(Class::Word, chosen[0])
            });
            b.ret(&[result]);
        });
        let chosen = choose(&p);
        validate(&chosen).unwrap();
        assert_eq!(selects(&chosen), usize::from(op == Binary::Mul));
        for x in [0, 2, 255] {
            assert_eq!(returned(&chosen, &[x]), returned(&p, &[x]));
        }
    }
}

#[test]
fn chooses_limits_after_a_guarded_read_without_speculating_the_load() {
    let byte = Class::fixed(8);
    let (mut p, main) = Program::new_with_params("main", &[("at", Class::Word)]);
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let result = looped(b, byte, |b| {
            let end = b.constant(Class::Word, 256);
            let inside = b.compare(Relation::Less, args[0], end);
            let zero = b.constant(byte, 0);
            let value = b.if_(
                inside,
                &[byte],
                |b| {
                    let read = loaded(b, table, args[0]);
                    b.yield_(&[read]);
                },
                |b| b.yield_(&[zero]),
            )[0];
            let high = b.constant(byte, 180);
            let below = b.compare(Relation::Less, value, high);
            b.if_(
                below,
                &[byte],
                |b| b.yield_(&[value]),
                |b| b.yield_(&[high]),
            )[0]
        });
        let result = b.convert(Class::Word, result);
        b.ret(&[result]);
    });
    let chosen = choose(&p);
    validate(&chosen).unwrap();
    assert_eq!(selects(&chosen), 1);
    for at in [0, 42, 255, 256, 1000] {
        assert_eq!(returned(&chosen, &[at]), returned(&p, &[at]));
    }
}

fn branches(p: &Program) -> usize {
    p.bodies()
        .flat_map(|body| p.walk_within(body))
        .filter(|(op, _)| matches!(op, Op::If { .. }))
        .count()
}

/// Builds a loop that loads the byte at the program's argument and returns
/// `body` of it.
fn of_a_byte(body: impl FnOnce(&mut Builder, ValueId) -> ValueId) -> Program {
    let (mut p, main) = Program::new_with_params("main", &[("at", Class::Word)]);
    p.bind_word(WordWidth::new(64)).unwrap();
    let table = p.global(&every_byte());
    p.define(main, |b, args| {
        let result = looped(b, Class::Word, |b| {
            let x = loaded(b, table, args[0]);
            let result = body(b, x);
            b.convert(Class::Word, result)
        });
        b.ret(&[result]);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    p
}

/// Checks that choosing removes every branch in `p`, and that the result stays
/// the same for every byte.
fn assert_chosen(p: &Program, choices: usize) {
    let chosen = choose(p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(selects(&chosen), choices);
    assert_eq!(branches(&chosen), 0);
    for x in 0..=255 {
        assert_eq!(returned(&chosen, &[x]), returned(p, &[x]), "{x}");
    }
}

/// The distance of a byte from 128. For each difference, there are inputs that
/// only the other arm handles, where it would be negative or stop at zero.
#[test]
fn chooses_between_differences_only_one_of_which_fits() {
    let byte = Class::fixed(8);
    let above_zero = Class::Bounded(barb::Bounds::new(1, Some(127)));
    for (op, class) in [
        (Binary::Sub, byte),
        (Binary::Monus, byte),
        (Binary::Monus, above_zero),
    ] {
        let p = of_a_byte(|b, x| {
            let middle = b.constant(byte, 128);
            let more = b.compare(Relation::Less, middle, x);
            b.if_(
                more,
                &[byte],
                |b| {
                    let over = b.binary_at(class, op, x, middle);
                    b.yield_(&[over]);
                },
                |b| {
                    let under = b.binary_at(byte, Binary::Sub, middle, x);
                    b.yield_(&[under]);
                },
            )[0]
        });
        assert_chosen(&p, 1);
    }
}

/// A conversion to the narrower class that the test proves keeps the low bits.
#[test]
fn chooses_a_number_the_test_narrowed() {
    let byte = Class::fixed(8);
    let p = of_a_byte(|b, x| {
        let limit = b.constant(byte, 128);
        let below = b.compare(Relation::Less, x, limit);
        let low = Class::Bounded(barb::Bounds::new(0, Some(127)));
        b.if_(
            below,
            &[low],
            |b| {
                let kept = b.convert(low, x);
                b.yield_(&[kept]);
            },
            |b| {
                let seven = b.constant(low, 7);
                b.yield_(&[seven]);
            },
        )[0]
    });
    assert_chosen(&p, 1);
}

#[test]
fn chooses_a_branch_whose_arm_held_a_choice() {
    let byte = Class::fixed(8);
    let p = of_a_byte(|b, x| {
        let [low, high] = [48, 117].map(|limit| b.constant(byte, limit));
        let below = b.compare(Relation::Less, x, low);
        b.if_(
            below,
            &[byte],
            |b| {
                let nine = b.constant(byte, 9);
                b.yield_(&[nine]);
            },
            |b| {
                let above = b.compare(Relation::Less, high, x);
                let inner = b.if_(
                    above,
                    &[byte],
                    |b| {
                        let nine = b.constant(byte, 9);
                        b.yield_(&[nine]);
                    },
                    |b| {
                        let five = b.constant(byte, 5);
                        b.yield_(&[five]);
                    },
                );
                b.yield_(&inner);
            },
        )[0]
    });
    assert_chosen(&p, 2);
}

/// An arm with more than a few operations costs more than a wrong prediction.
#[test]
fn keeps_the_branch_around_a_long_arm() {
    for (steps, choices) in [(4, 1), (5, 0)] {
        let p = of_a_byte(|b, x| {
            let x = b.convert(Class::Word, x);
            let limit = b.constant(Class::Word, 128);
            let below = b.compare(Relation::Less, x, limit);
            b.if_(
                below,
                &[Class::Word],
                |b| {
                    let mut sum = x;
                    for _ in 0..steps {
                        sum = b.binary(Binary::Mul, sum, x);
                    }
                    b.yield_(&[sum]);
                },
                |b| b.yield_(&[x]),
            )[0]
        });
        assert_eq!(selects(&choose(&p)), choices, "{steps} operations");
    }
}

/// Reads `value` in a branch that is never replaced by a choice, because its
/// arm divides.
fn tested_later(b: &mut Builder, value: ValueId) -> ValueId {
    let ten = b.constant(b.class(value), 10);
    let small = b.compare(Relation::Less, value, ten);
    let [value, ten] = [value, ten].map(|number| b.convert(Class::Word, number));
    b.if_(
        small,
        &[Class::Word],
        |b| b.yield_(&[value]),
        |b| {
            let tenth = b.binary(Binary::Div, value, ten);
            b.yield_(&[tenth]);
        },
    )[0]
}

/// If a later branch tests the result, a distance between two numbers is still
/// chosen. A choice between other values isn't, because a processor may
/// predict the later branch from the first one.
#[test]
fn chooses_a_distance_that_a_later_branch_tests() {
    let byte = Class::fixed(8);
    for (is_distance, choices) in [(true, 1), (false, 0)] {
        let p = of_a_byte(|b, x| {
            let middle = b.constant(byte, 128);
            let more = b.compare(Relation::Less, middle, x);
            let far = b.if_(
                more,
                &[byte],
                |b| {
                    let over = b.binary(Binary::Sub, x, middle);
                    b.yield_(&[over]);
                },
                |b| {
                    let other = if is_distance { x } else { middle };
                    let under = b.binary(Binary::Sub, middle, other);
                    b.yield_(&[under]);
                },
            )[0];
            tested_later(b, far)
        });
        let chosen = choose(&p);
        validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(
            (selects(&chosen), branches(&chosen)),
            (choices, 2 - choices)
        );
        for x in 0..=255 {
            assert_eq!(returned(&chosen, &[x]), returned(&p, &[x]), "{x}");
        }
    }
}

/// A distance between numbers that weren't loaded counts as predictable.
#[test]
fn keeps_the_branch_of_a_distance_between_parameters() {
    let byte = Class::fixed(8);
    let (mut p, main) = Program::new_with_params("main", &[("x", byte), ("y", byte)]);
    p.define(main, |b, args| {
        let (x, y) = (args[0], args[1]);
        let less = b.compare(Relation::Less, x, y);
        let far = looped(b, byte, |b| {
            b.if_(
                less,
                &[byte],
                |b| {
                    let under = b.binary(Binary::Sub, y, x);
                    b.yield_(&[under]);
                },
                |b| {
                    let over = b.binary(Binary::Sub, x, y);
                    b.yield_(&[over]);
                },
            )[0]
        });
        let far = b.convert(Class::Word, far);
        b.ret(&[far]);
    });
    assert!(choose_if_needed(&p).is_none());
}

/// The number only fits in the arm's class if the arm is taken. For other
/// inputs, the choice must not drop the bits that don't fit.
#[test]
fn chooses_a_number_that_fits_only_where_its_arm_is_taken() {
    let digit = Class::fixed(4);
    let p = of_a_byte(|b, x| {
        let x = b.convert(Class::Word, x);
        let doubled = b.binary(Binary::Add, x, x);
        let limit = b.constant(Class::Word, 16);
        let below = b.compare(Relation::Less, doubled, limit);
        b.if_(
            below,
            &[digit],
            |b| {
                let kept = b.fit_word(digit, doubled);
                let one = b.constant(digit, 1);
                let odd = b.binary(Binary::Or, kept, one);
                b.yield_(&[odd]);
            },
            |b| {
                let most = b.constant(digit, 15);
                b.yield_(&[most]);
            },
        )[0]
    });
    assert_chosen(&p, 1);
}

/// A choice in an arm can test a word that only fits in a bit if the arm is taken.
#[test]
fn chooses_by_a_bit_that_fits_only_where_its_arm_is_taken() {
    let byte = Class::fixed(8);
    for class in [byte, Class::Word] {
        let p = of_a_byte(|b, x| {
            let limit = b.constant(byte, 2);
            let below = b.compare(Relation::Less, x, limit);
            b.if_(
                below,
                &[class],
                |b| {
                    let word = b.convert(Class::Word, x);
                    let doubled = b.binary(Binary::Add, word, word);
                    let halved = b.shift(Class::Word, Direction::Down, doubled, 1);
                    let bit = b.fit_word(Class::fixed(1), halved);
                    let [nine, five] = [9, 5].map(|number| b.constant(class, number));
                    let inner = b.select_at(class, bit, nine, five);
                    b.yield_(&[inner]);
                },
                |b| {
                    let seven = b.constant(class, 7);
                    b.yield_(&[seven]);
                },
            )[0]
        });
        assert_chosen(&p, 2);
    }
}

/// The sum of two loaded floats counts as unpredictable too.
#[test]
fn chooses_between_floats_computed_from_what_was_loaded() {
    use barb::float::{Float, Format, Operation};
    let single = Class::fixed(32);
    let format = Format::Binary32;
    let operation = Operation::Add;
    let p = of_a_byte(|b, x| {
        let x = b.convert(single, x);
        let sum = b.float(Float { format, operation }, &[x, x]);
        let limit = b.constant(single, 100);
        let within = b.compare(Relation::FloatNotAbove(format), sum, limit);
        b.if_(
            within,
            &[single],
            |b| b.yield_(&[sum]),
            |b| b.yield_(&[limit]),
        )[0]
    });
    assert_chosen(&p, 1);
}
