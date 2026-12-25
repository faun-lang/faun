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

/// The byte at `at` of a table of every byte, which no processor predicts.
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

/// What `body` computes, within a loop that runs once: a branch outside
/// any loop is never chosen.
fn looped(b: &mut Builder, class: Class, body: impl FnOnce(&mut Builder) -> ValueId) -> ValueId {
    b.loop_(&[], &[class], |b, _| {
        let value = body(b);
        b.break_(&[value]);
    })[0]
}

/// `x + 1` where `x`, a byte loaded from a table, is below `limit`, else
/// `x`: an arm whose sum is narrowed by the test it would run without.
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

/// Counting the odd bytes of a table leaves each iteration by one of two
/// continues that differ only in the count.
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

/// A call may not finish, so an arm that makes one runs only where the
/// branch takes it: choosing would run it on the other path too.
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

/// Loading may fault where the test guarded the address.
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

/// A test of a parameter is one a processor predicts, so the branch stays.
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

/// Loads the byte at the program's argument and answers what `body` makes
/// of it, in a loop.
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

/// Choosing leaves no branch in `p` and the same answer for every byte.
fn assert_chosen(p: &Program, choices: usize) {
    let chosen = choose(p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(selects(&chosen), choices);
    assert_eq!(branches(&chosen), 0);
    for x in 0..=255 {
        assert_eq!(returned(&chosen, &[x]), returned(p, &[x]), "{x}");
    }
}

/// How far a byte is from 128: each arm's difference falls below zero, or
/// stops there, where the other is taken.
#[test]
fn chooses_between_differences_only_one_of_which_fits() {
    let byte = Class::fixed(8);
    let above_zero = Class::Bounded(barb::Bounds {
        low: 1,
        high: Some(127),
    });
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

/// A conversion to a class the test narrowed keeps its low bits.
#[test]
fn chooses_a_number_the_test_narrowed() {
    let byte = Class::fixed(8);
    let p = of_a_byte(|b, x| {
        let limit = b.constant(byte, 128);
        let below = b.compare(Relation::Less, x, limit);
        let low = Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(127),
        });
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

/// An arm of more than a few operations costs more than a misprediction
/// saves.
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

/// Reads `value` in a branch that stays one: its arm divides.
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

/// Tested again, a distance is chosen and what says more about either number
/// is not: there the later branch may follow from the one before it.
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

/// A distance of numbers that were not loaded is one a processor predicts.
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

/// Only the arm taken knows that a number fits, so the other path must not
/// lose the bits the arm's class has no place for.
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

/// The sum of two loaded floats is as hard to predict as either.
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

/// What one arm of a merge writes, and what the other does differently.
#[derive(Clone, Copy)]
enum Arms {
    Alike,
    /// The second arm stores its byte twice.
    OneStoresMore,
    /// The second arm stores a word where the first stores a byte.
    Widths,
}

/// Store `value` at the place in `into` where `fits`.
fn store_where(
    b: &mut Builder,
    fits: ValueId,
    (width, into, place): (Width, DataId, ValueId),
    value: ValueId,
) {
    b.if_(
        fits,
        &[],
        |b| {
            let start = b.address_of(into);
            let start = b.convert(Class::Word, start);
            let address = b.binary(Binary::Add, start, place);
            let address = b.convert(Class::Address, address);
            let value = b.convert(Class::Word, value);
            b.store(width, address, Offset::Bytes(0), value);
            b.yield_(&[]);
        },
        |b| b.yield_(&[]),
    );
}

/// The bytes 3, 5, 9 and 2, 4, 8 merged into a buffer of six, then the byte at
/// `at` of it. An arm checks its place in the buffer, stores there, and
/// continues with the run it took from one shorter.
#[expect(clippy::too_many_lines, reason = "one loop, written whole")]
fn merge(arms: Arms) -> Program {
    let word = Class::Word;
    let (mut p, main) = Program::new_with_params("main", &[("at", word)]);
    let from = p.global(&[3, 5, 9, 255, 2, 4, 8, 255]);
    let into = p.global(&[0; 16]);
    p.define(main, |b, args| {
        let [zero, one, four, six] = [0, 1, 4, 6].map(|n| b.constant(word, n));
        b.loop_(&[zero, four], &[], |b, state| {
            let (left, right) = (state[0], state[1]);
            let sum = b.binary(Binary::Add, left, right);
            let place = b.binary(Binary::Sub, sum, four);
            let done = b.compare(Relation::Equal, place, six);
            b.exit_if(done, |b| b.break_(&[]));
            let lower = loaded(b, from, left);
            let upper = loaded(b, from, right);
            let takes_right = b.compare(Relation::Less, upper, lower);
            let store = |b: &mut Builder, width, value| {
                let fits = b.compare(Relation::Less, place, six);
                store_where(b, fits, (width, into, place), value);
            };
            b.if_(
                takes_right,
                &[],
                |b| {
                    store(b, Width::Byte, upper);
                    let next = b.binary(Binary::Add, right, one);
                    b.continue_(&[left, next]);
                },
                |b| {
                    match arms {
                        Arms::Alike => store(b, Width::Byte, lower),
                        Arms::Widths => store(b, Width::Bits16, lower),
                        Arms::OneStoresMore => {
                            store(b, Width::Byte, lower);
                            store(b, Width::Byte, lower);
                        }
                    }
                    let next = b.binary(Binary::Add, left, one);
                    b.continue_(&[next, right]);
                },
            );
        });
        let merged = loaded(b, into, args[0]);
        let merged = b.convert(word, merged);
        b.ret(&[merged]);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    p
}

fn stores(p: &Program) -> usize {
    let is_store = |op: &&Op| matches!(op, Op::Store { .. });
    p.ops.iter().filter(is_store).count()
}

#[test]
fn writes_once_what_both_arms_of_a_merge_do() {
    let p = merge(Arms::Alike);
    let chosen = choose(&p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!((stores(&p), stores(&chosen)), (2, 1));
    assert_eq!(selects(&chosen), 3);
    for (at, byte) in (0..).zip([2_u8, 3, 4, 5, 8, 9]) {
        assert_eq!(returned(&chosen, &[at]), [byte.into()], "{at}");
    }
}

#[test]
fn keeps_the_branch_between_arms_that_store_differently() {
    for arms in [Arms::OneStoresMore, Arms::Widths] {
        assert!(choose_if_needed(&merge(arms)).is_none());
    }
}

/// The least of two loaded bytes, in a function that `calls` itself first.
fn least_of_two(calls: bool) -> Program {
    let word = Class::Word;
    let (mut p, main) = Program::new_with_params("main", &[("at", word)]);
    let table = p.global(&every_byte());
    let walk = p.declare("walk", &[word], &[word]);
    p.define(walk, |b, args| {
        let done = b.compare(Relation::Less, args[0], args[0]);
        b.exit_if(done, |b| {
            let answer = b.constant(word, 0);
            if calls {
                let answer = b.call(walk, &[answer]);
                b.ret(&answer);
            } else {
                b.ret(&[answer]);
            }
        });
        let one = b.constant(word, 1);
        let next = b.binary(Binary::Add, args[0], one);
        let [left, right] = [args[0], next].map(|at| loaded(b, table, at));
        let is_less = b.compare(Relation::Less, left, right);
        let least = b.if_(
            is_less,
            &[Class::fixed(8)],
            |b| b.yield_(&[left]),
            |b| b.yield_(&[right]),
        );
        let least = b.convert(word, least[0]);
        b.ret(&[least]);
    });
    p.define(main, |b, args| {
        let answer = b.call(walk, &[args[0]]);
        b.ret(&answer);
    });
    validate(&p).unwrap_or_else(|error| panic!("{error}"));
    p
}

#[test]
fn chooses_in_a_function_that_calls_itself() {
    let p = least_of_two(true);
    let chosen = choose(&p);
    validate(&chosen).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(selects(&chosen), 1);
    assert_eq!(returned(&chosen, &[7]), returned(&p, &[7]));
    assert!(choose_if_needed(&least_of_two(false)).is_none());
}
