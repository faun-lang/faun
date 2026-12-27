use super::test_support::returned;
use super::{Binary, Builder, Class, Offset, Op, Program, Width, common::common, validate};

fn checked(source: &Program) -> Program {
    let result = common(source.clone());
    let outcomes: Vec<_> = [source, &result]
        .into_iter()
        .map(|p| {
            validate(p).unwrap();
            returned(p, p.entry())
        })
        .collect();
    assert_eq!(outcomes[0], outcomes[1]);
    result
}

fn count(p: &Program, predicate: impl Fn(&Op) -> bool) -> usize {
    p.every(p.function(p.entry()).body().unwrap())
        .filter(|op| predicate(op))
        .count()
}

#[test]
fn shares_identical_element_address_computations() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let start = b.constant(Class::Word, 9);
        let stride = b.constant(Class::Word, 56);
        let first = b.binary(Binary::Mul, start, stride);
        let first = b.binary(Binary::Add, first, stride);
        let stride = b.constant(Class::Word, 56);
        let second = b.binary(Binary::Mul, start, stride);
        let second = b.binary(Binary::Add, second, stride);
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(
        count(&optimized, |op| matches!(
            op,
            Op::Binary {
                op: Binary::Mul,
                ..
            }
        )),
        1
    );
    assert_eq!(
        count(&optimized, |op| matches!(
            op,
            Op::Binary {
                op: Binary::Add,
                ..
            }
        )),
        2
    );
    assert_eq!(
        count(&optimized, |op| matches!(op, Op::Constant { value: 56 })),
        2
    );
}

#[test]
fn confines_local_values_to_their_branches() {
    for condition in [0, 1] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let value = b.constant(Class::Word, 9);
            let condition = b.constant(Class::Word, condition);
            let chosen = b.if_(
                condition,
                &[Class::Word],
                |b| {
                    let squared = b.binary(Binary::Mul, value, value);
                    b.yield_(&[squared]);
                },
                |b| {
                    let squared = b.binary(Binary::Mul, value, value);
                    b.yield_(&[squared]);
                },
            )[0];
            let squared = b.binary(Binary::Mul, value, value);
            let sum = b.binary(Binary::Add, chosen, squared);
            b.ret(&[sum]);
        });
        let optimized = checked(&p);
        assert_eq!(
            count(&optimized, |op| matches!(
                op,
                Op::Binary {
                    op: Binary::Mul,
                    ..
                }
            )),
            3
        );
    }
}

/// Two values packed in one word each read that word. Nothing writes memory
/// between the two reads, so the first one can serve both.
#[test]
fn shares_a_load_nothing_writes_between() {
    let (mut p, main) = Program::new("main");
    let data = p.global(&[3, 0, 0, 0, 0, 0, 0, 0]);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let first = b.load(Width::Word, address, Offset::Bytes(0));
        let address = b.address_of(data);
        let second = b.load(Width::Word, address, Offset::Bytes(0));
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Load { .. })), 1);
    assert_eq!(returned(&optimized, optimized.entry()), [6u8.into()]);
}

#[test]
fn keeps_loads_distinct_across_stores() {
    let (mut p, main) = Program::new("main");
    let data = p.global(&[0; 8]);
    p.define(main, |b, _| {
        let address = b.address_of(data);
        let one = b.constant(Class::Word, 1);
        let two = b.constant(Class::Word, 2);
        b.store(Width::Word, address, Offset::Bytes(0), one);
        let first = b.load(Width::Word, address, Offset::Bytes(0));
        b.store(Width::Word, address, Offset::Bytes(0), two);
        let second = b.load(Width::Word, address, Offset::Bytes(0));
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Load { .. })), 2);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Store { .. })), 2);
}

#[test]
fn keeps_identical_calls_distinct() {
    let (mut p, main) = Program::new("main");
    let opaque = p.declare("opaque", &[Class::Word], &[Class::Word]);
    p.define(opaque, |b, args| b.ret(&[args[0]]));
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 42);
        let first = b.call_one(opaque, &[value]);
        let second = b.call_one(opaque, &[value]);
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Call { .. })), 2);
}

#[test]
fn distinguishes_expressions_by_width() {
    let (mut p, main) = Program::new("main");
    let opaque = p.declare("opaque", &[Class::Word], &[Class::Word]);
    p.define(opaque, |b, args| b.ret(&[args[0]]));
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 300);
        let value = b.call_one(opaque, &[value]);
        let byte = b.convert(Class::fixed(8), value);
        let short = b.convert(Class::fixed(16), value);
        let byte = b.convert(Class::Word, byte);
        let short = b.convert(Class::Word, short);
        let sum = b.binary(Binary::Add, byte, short);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Convert { .. })), 4);
}

#[test]
fn distinguishes_float_operand_order() {
    use barb::float::{Float, Format, Operation};
    let subtract = Float {
        format: Format::Binary64,
        operation: Operation::Sub,
    };
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let a = b.constant(Class::fixed(64), 1.0f64.to_bits());
        let c = b.constant(Class::fixed(64), 2.0f64.to_bits());
        let first = b.float(subtract, &[a, c]);
        let repeated = b.float(subtract, &[a, c]);
        let reversed = b.float(subtract, &[c, a]);
        let sum = b.binary(Binary::Xor, first, repeated);
        let sum = b.binary(Binary::Xor, sum, reversed);
        let sum = b.convert(Class::Word, sum);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Float { .. })), 2);
}

/// Counts the instructions left after sharing `3 * 5 - n` for each `n` in
/// `subtracted`.
fn fused_products(subtracted: [f64; 2]) -> usize {
    use barb::float::{Float, Format, Operation};
    let fused = Float {
        format: Format::Binary64,
        operation: Operation::MulSub,
    };
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let [left, right] = [3.0f64, 5.0].map(|n| b.constant(Class::fixed(64), n.to_bits()));
        let [first, second] = subtracted.map(|n| {
            let subtracted = b.constant(Class::fixed(64), n.to_bits());
            b.float(fused, &[left, right, subtracted])
        });
        let both = b.binary(Binary::Xor, first, second);
        let both = b.convert(Class::Word, both);
        b.ret(&[both]);
    });
    count(&checked(&p), |op| matches!(op, Op::Float { .. }))
}

#[test]
fn shares_a_fused_product_only_with_an_equal_third_operand() {
    assert_eq!(fused_products([1.0, 1.0]), 1);
    assert_eq!(fused_products([1.0, 2.0]), 2);
}

/// Computes `value OP value` three times: before a branch, in its first arm,
/// and after it.
fn repeated_around_a_branch(op: Binary) -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 9);
        let first = b.binary(op, value, value);
        let chosen = b.if_(
            first,
            &[Class::Word],
            |b| {
                let inside = b.binary(op, value, value);
                b.yield_(&[inside]);
            },
            |b| b.yield_(&[value]),
        )[0];
        let after = b.binary(op, value, value);
        let both = b.binary(Binary::Xor, chosen, after);
        b.ret(&[both]);
    });
    p
}

fn count_binary(p: &Program, wanted: Binary) -> usize {
    count(p, |op| matches!(*op, Op::Binary { op, .. } if op == wanted))
}

/// Keeping a sum across a branch takes a register, but one instruction can
/// compute it again.
#[test]
fn computes_a_sum_again_past_a_branch() {
    let optimized = checked(&repeated_around_a_branch(Binary::Add));
    assert_eq!(count_binary(&optimized, Binary::Add), 3);
}

/// The arm reads the first sum anyway, so it is already in a register there.
#[test]
fn shares_a_sum_with_the_region_around_that_reads_it() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 9);
        let first = b.binary(Binary::Add, value, value);
        let chosen = b.if_(
            first,
            &[Class::Word],
            |b| {
                let inside = b.binary(Binary::Add, value, value);
                let both = b.binary(Binary::Xor, inside, first);
                b.yield_(&[both]);
            },
            |b| b.yield_(&[value]),
        )[0];
        b.ret(&[chosen]);
    });
    let optimized = checked(&p);
    assert_eq!(count_binary(&optimized, Binary::Add), 1);
}

#[test]
fn shares_a_product_with_the_region_around() {
    let optimized = checked(&repeated_around_a_branch(Binary::Mul));
    assert_eq!(count_binary(&optimized, Binary::Mul), 1);
}

/// The address of an element is `(value + offset) * stride`. The arm computes
/// the sum again, but the product of the two equal sums is still recognized as
/// the same number.
#[test]
fn shares_a_product_of_a_sum_computed_again() {
    let products = |offset| {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let value = b.constant(Class::Word, 9);
            let stride = b.constant(Class::Word, 56);
            let element = |b: &mut Builder<'_>, offset| {
                let offset = b.constant(Class::Word, offset);
                let at = b.binary(Binary::Add, value, offset);
                b.binary(Binary::Mul, at, stride)
            };
            let first = element(b, 1);
            let chosen = b.if_(
                first,
                &[Class::Word],
                |b| {
                    let inside = element(b, offset);
                    b.yield_(&[inside]);
                },
                |b| b.yield_(&[value]),
            )[0];
            b.ret(&[chosen]);
        });
        count_binary(&checked(&p), Binary::Mul)
    };
    assert_eq!(products(1), 1);
    assert_eq!(products(2), 2);
}

#[test]
fn shares_comparisons_with_equal_natural_constants() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let value = b.constant(Class::Word, 9);
        let wide = b.convert(Class::Natural, value);
        let limit = b.constant(Class::Natural, 1 << 47);
        let first = b.compare(super::Relation::Less, wide, limit);
        let limit = b.constant(Class::Natural, 1 << 47);
        let second = b.compare(super::Relation::Less, wide, limit);
        let sum = b.binary(Binary::Add, first, second);
        b.ret(&[sum]);
    });
    let optimized = checked(&p);
    assert_eq!(count(&optimized, |op| matches!(op, Op::Compare { .. })), 1);
}

#[test]
fn redirects_calls_and_returns_without_renumbering_survivors() {
    let (mut p, main) = Program::new("main");
    let identity = p.declare("identity", &[Class::Word], &[Class::Word]);
    p.define(identity, |b, args| b.ret(&[args[0]]));
    p.define(main, |b, _| {
        let x = b.constant(Class::Word, 4);
        let first = b.binary(Binary::Mul, x, x);
        let repeated = b.binary(Binary::Mul, x, x);
        let result = b.call_one(identity, &[repeated]);
        let _ = b.binary(Binary::Add, first, result);
        b.ret(&[repeated]);
    });
    let root = p.function(main).body().unwrap();
    let optimized = checked(&p);
    let (_, product) = p.walk(root).nth(1).unwrap();
    let (Op::Call { args, .. }, result) = optimized.walk(root).nth(2).unwrap() else {
        panic!("expected the call immediately after the product");
    };
    assert_eq!(result, p.walk(root).nth(3).unwrap().1);
    assert_eq!(optimized.values(*args), product);
    assert_eq!(
        optimized.values(optimized.region(root).terminator.unwrap().values),
        product
    );
}

#[test]
fn clearing_a_full_table_in_one_arm_keeps_its_values_local() {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let x = b.constant(Class::Word, 1);
        let test = b.binary(Binary::Mul, x, x);
        let result = b.if_(
            test,
            &[Class::Word],
            |b| {
                let mut product = test;
                for _ in 1..super::common::MAX_EXPRESSIONS {
                    product = b.binary(Binary::Mul, product, x);
                }
                let local = b.binary(Binary::Mul, x, test);
                b.yield_(&[local]);
            },
            |b| {
                let other = b.binary(Binary::Mul, x, test);
                b.yield_(&[other]);
            },
        );
        b.ret(&result);
    });
    validate(&common(p)).unwrap();
}

#[test]
fn shares_swapped_operands_only_for_commutative_operations() {
    for (op, expected) in [(Binary::Mul, 1), (Binary::Xor, 1), (Binary::Monus, 2)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let x = b.constant(Class::Word, 7);
            let y = b.constant(Class::Word, 3);
            let first = b.binary(op, x, y);
            let second = b.binary(op, y, x);
            let sum = b.binary(Binary::Add, first, second);
            b.ret(&[sum]);
        });
        assert_eq!(count_binary(&checked(&p), op), expected);
    }
    for (relation, expected) in [(super::Relation::Equal, 1), (super::Relation::Less, 2)] {
        let (mut p, main) = Program::new("main");
        p.define(main, |b, _| {
            let x = b.constant(Class::Word, 7);
            let y = b.constant(Class::Word, 3);
            let first = b.compare(relation, x, y);
            let second = b.compare(relation, y, x);
            let sum = b.binary(Binary::Add, first, second);
            b.ret(&[sum]);
        });
        assert_eq!(
            count(&checked(&p), |o| matches!(o, Op::Compare { .. })),
            expected
        );
    }
}
