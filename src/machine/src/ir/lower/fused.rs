//! The operations a fused multiply-add computes, where some processors of a
//! target have one and others do not, or none does: `fma` and a product's
//! error.

use barb::float::{Float, Operation};

use super::{Binary, Class, FunctionId, Relation, ValueId, met};
use crate::ir::Builder;
use crate::ir::model::Direction;

/// How a target without a fused multiply-add computes a recognized
/// operation that needs one.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fallback {
    /// The definition, which runs where nothing faster is exact.
    pub(super) body: FunctionId,
    /// What answers whether the processor has the instruction, where some
    /// processors of the target do.
    pub(super) available: Option<FunctionId>,
    /// The target's routines for floats wider than its word, by operation.
    pub(super) wide: Option<WideRoutines>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct WideRoutines {
    pub(super) add: FunctionId,
    pub(super) sub: FunctionId,
    pub(super) mul: FunctionId,
}

/// Whether Barb proved a product's factors in the range where Dekker's
/// product is exact, with the product where the program computed it, or
/// lowering tests them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Split {
    Proven { product: Option<ValueId> },
    Tested,
}

/// `float` on `args`: the instruction where the processor has it, and
/// otherwise `fallback`'s way.
pub(super) fn fused(
    b: &mut Builder,
    float: Float,
    args: &[ValueId],
    fallback: Fallback,
    split: Split,
) -> ValueId {
    let class = Class::fixed(float.format.bits());
    let operands = Operands::new(b, args);
    // Asking the processor costs a load, a test and a branch, more than
    // Dekker's product saves over a fused multiply-subtract.
    let Some(available) = fallback.available.filter(|_| split == Split::Tested) else {
        return without(b, float, &operands, fallback, split);
    };
    let available = b.call(available, &[])[0];
    b.if_(
        available,
        &[class],
        |b| {
            let fused = b.float(float, args);
            b.yield_(&[fused]);
        },
        |b| {
            let answer = without(b, float, &operands, fallback, split);
            b.yield_(&[answer]);
        },
    )[0]
}

/// `float` without the instruction: a product's error is Dekker's product
/// where that is exact, and anything else is its definition.
fn without(
    b: &mut Builder,
    float: Float,
    operands: &Operands,
    fallback: Fallback,
    split: Split,
) -> ValueId {
    let args = &operands.values[..];
    let (Operation::ProductError, &[x, y]) = (float.operation, args) else {
        return called(b, float, args, fallback.body);
    };
    if let Split::Proven { product } = split {
        return dekker(b, float, operands, product, fallback.wide);
    }
    let class = Class::fixed(float.format.bits());
    let outside = outside_dekker(b, x, y);
    b.if_(
        outside,
        &[class],
        |b| {
            let answer = called(b, float, args, fallback.body);
            b.yield_(&[answer]);
        },
        |b| {
            let answer = dekker(b, float, operands, None, fallback.wide);
            b.yield_(&[answer]);
        },
    )[0]
}

/// A call's operands, and the patterns of those that are constants, which
/// are read where the call is: a branch sees only its own constants.
struct Operands {
    values: Vec<ValueId>,
    patterns: Vec<Option<u64>>,
}

impl Operands {
    fn new(b: &Builder, args: &[ValueId]) -> Self {
        Self {
            values: args.to_vec(),
            patterns: args.iter().map(|&arg| b.known_number(arg)).collect(),
        }
    }
}

/// Veltkamp's split of a binary64 `a` into halves whose products are exact.
fn veltkamp(a: f64) -> (f64, f64) {
    let c = f64::from_bits(SPLITTER) * a;
    let high = c - (c - a);
    (high, a - high)
}

/// `2^27 + 1`.
const SPLITTER: u64 = 0x41a0_0000_0200_0000;

fn called(b: &mut Builder, float: Float, args: &[ValueId], body: FunctionId) -> ValueId {
    let class = Class::fixed(float.format.bits());
    let required = b.parameter_classes(body).to_vec();
    let args: Vec<_> = args
        .iter()
        .zip(&required)
        .map(|(&arg, &required)| met(b, arg, required))
        .collect();
    let answer = b.call(body, &args)[0];
    met(b, answer, class)
}

/// One where the binary64 factors `x` and `y` are outside the range where
/// Dekker's product is exact, as `F64.product_error`'s definition tests it:
/// a field less one past 2017, or the sum of the fields less 1076 past
/// 1991. Each difference wraps below its least value.
///
/// The fields are reckoned in 32 bits, which hold them and their sum, so a
/// 32-bit target needs no pairs of words.
fn outside_dekker(b: &mut Builder, x: ValueId, y: ValueId) -> ValueId {
    let narrow = Class::fixed(32);
    let field = |b: &mut Builder, value| {
        let top = b.shift(Class::fixed(64), Direction::Down, value, 52);
        let top = b.convert(Class::fixed(12), top);
        let top = b.convert(narrow, top);
        let mask = b.constant(narrow, 0x7ff);
        b.binary(Binary::And, top, mask)
    };
    let past = |b: &mut Builder, value, less: u64, most: u64| {
        let less = b.constant(narrow, less);
        let difference = b.binary(Binary::Sub, value, less);
        let most = b.constant(narrow, most);
        b.compare(Relation::Less, most, difference)
    };
    let (fx, fy) = (field(b, x), field(b, y));
    let sum = b.binary(Binary::Add, fx, fy);
    let outside = past(b, fx, 1, 2017);
    let next = past(b, fy, 1, 2017);
    let outside = b.binary(Binary::Or, outside, next);
    let next = past(b, sum, 1076, 1991);
    b.binary(Binary::Or, outside, next)
}

/// `x * y - x * y` with the second product rounded, exactly, by Veltkamp's
/// split of each factor and Dekker's product, in the order of
/// `F64.product_error`'s definition.
fn dekker(
    b: &mut Builder,
    float: Float,
    operands: &Operands,
    product: Option<ValueId>,
    wide: Option<WideRoutines>,
) -> ValueId {
    let (&[x, y], &[x_pattern, y_pattern]) = (&operands.values[..], &operands.patterns[..]) else {
        panic!("a product's error has two operands");
    };
    let op = |b: &mut Builder, operation, left, right| match wide {
        Some(routines) => {
            let routine = match operation {
                Operation::Add => routines.add,
                Operation::Sub => routines.sub,
                _ => routines.mul,
            };
            b.call(routine, &[left, right])[0]
        }
        None => b.float(Float { operation, ..float }, &[left, right]),
    };
    let class = Class::fixed(64);
    let split = |b: &mut Builder, value, pattern: Option<u64>| {
        if let Some(pattern) = pattern {
            let (high, low) = veltkamp(f64::from_bits(pattern));
            return (
                b.constant(class, high.to_bits()),
                b.constant(class, low.to_bits()),
            );
        }
        let splitter = b.constant(class, SPLITTER);
        let c = op(b, Operation::Mul, splitter, value);
        let gap = op(b, Operation::Sub, c, value);
        let high = op(b, Operation::Sub, c, gap);
        (high, op(b, Operation::Sub, value, high))
    };
    let product = product.unwrap_or_else(|| op(b, Operation::Mul, x, y));
    let (xh, xl) = split(b, x, x_pattern);
    let (yh, yl) = split(b, y, y_pattern);
    let high = op(b, Operation::Mul, xh, yh);
    let error = op(b, Operation::Sub, high, product);
    let cross = op(b, Operation::Mul, xh, yl);
    let error = op(b, Operation::Add, error, cross);
    let cross = op(b, Operation::Mul, xl, yh);
    let error = op(b, Operation::Add, error, cross);
    let low = op(b, Operation::Mul, xl, yl);
    op(b, Operation::Add, error, low)
}
