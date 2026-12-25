//! Lowers `fma` and the error of a product.
//!
//! Both use a fused multiply-add instruction. Some targets have it on every
//! processor, some only on some processors, and some don't have it.

use barb::float::{Float, Operation};

use super::{Binary, Class, FunctionId, Relation, ValueId, met};
use crate::ir::Builder;
use crate::ir::model::Direction;

/// The way to compute an operation that needs a fused multiply-add on a target
/// that may lack one.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fallback {
    /// The library's own definition, used if nothing faster is exact.
    pub(super) body: FunctionId,
    /// A function that returns whether the processor has the instruction, if
    /// only some processors of the target do.
    pub(super) available: Option<FunctionId>,
    /// The target's routines for floats wider than its word.
    pub(super) wide: Option<WideRoutines>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct WideRoutines {
    pub(super) add: FunctionId,
    pub(super) sub: FunctionId,
    pub(super) mul: FunctionId,
}

/// Whether Dekker's product is known to be exact for the factors.
///
/// `Proven` means that Barb proved them to be in range, and has the product if
/// the program computed it. `Tested` means that the range is tested at run
/// time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Split {
    Proven { product: Option<ValueId> },
    Tested,
}

/// Writes `float` on `args`, with the instruction if the processor has it.
pub(super) fn fused(
    b: &mut Builder,
    float: Float,
    args: &[ValueId],
    fallback: Fallback,
    split: Split,
) -> ValueId {
    let class = Class::fixed(float.format.bits());
    let operands = Operands::new(b, args);
    // Testing for the instruction takes a load, a test and a branch. That costs
    // more than the instruction saves over Dekker's product.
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

/// Writes `float` without the instruction. The error of a product uses Dekker's
/// product where that is exact, and everything else calls the definition.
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

/// The operands of a call, and the bits of those that are constants. The bits
/// are looked up before any branch is written, because code inside a branch can
/// only look up the constants of that branch.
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

/// Returns one if Dekker's product may not be exact for the binary64 factors
/// `x` and `y`. The test is the same as in the definition of
/// `F64.product_error`.
///
/// The factors are out of range if either exponent field minus 1 is above 2017,
/// or if the sum of the fields minus 1076 is above 1991. The subtractions wrap,
/// so a value that is too low fails too. They use 32 bits, which hold the sum,
/// so a 32-bit target needs no pairs of words.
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

/// Writes `x * y` minus its rounded value, which this computes exactly.
///
/// It uses Veltkamp's split of each factor and Dekker's product, in the order
/// of the definition of `F64.product_error`.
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
