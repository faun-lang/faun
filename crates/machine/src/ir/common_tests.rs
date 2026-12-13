use super::test_support::returned;
use super::{Binary, Class, Offset, Op, Program, Width, common::common, validate};

fn checked(source: &Program) -> Program {
    let result = common(source);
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

/// `first = value OP value`, a branch whose first arm computes the same
/// again, then the same once more after the branch.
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

/// Holding a sum across a branch costs a register for what one
/// instruction computes again.
#[test]
fn computes_a_sum_again_past_a_branch() {
    let optimized = checked(&repeated_around_a_branch(Binary::Add));
    assert_eq!(count_binary(&optimized, Binary::Add), 3);
}

#[test]
fn shares_a_product_with_the_region_around() {
    let optimized = checked(&repeated_around_a_branch(Binary::Mul));
    assert_eq!(count_binary(&optimized, Binary::Mul), 1);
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
